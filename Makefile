# Development tasks. `make` lists them; CI runs the same targets.
#
# After any change:     make check
# After changing src/:  make check translate extracted

SHELL := /bin/bash
.DEFAULT_GOAL := help
# Targets share build directories, and hax must not run while Lean builds.
.NOTPARALLEL:

# Most tasks use the first cargo on the PATH. Those that need another toolchain or
# target, Kani, hax or Lean put rustup's cargo and elan's lake before it.
CARGO_HOME ?= $(HOME)/.cargo
ELAN_HOME ?= $(HOME)/.elan
WITH_RUSTUP := PATH="$(CARGO_HOME)/bin:$(ELAN_HOME)/bin:$$PATH"

MSRV := $(shell sed -n 's/^rust-version = "\(.*\)"/\1/p' Cargo.toml).0
KANI_VERSION := $(shell sed -n 's/.*"kani_version": "\(.*\)".*/\1/p' verification/inventory.json)
CARGO_FUZZ_VERSION := 0.13.2
BARE_METAL := riscv32imac-unknown-none-elf
CORTEX_M0 := thumbv6m-none-eabi
PYTHON ?= python3 -B

# Features to build with, as `make test FEATURES=serde`. All of them if not
# given, none if empty.
ifeq ($(origin FEATURES),undefined)
FEATURE_FLAGS := --all-features
else
FEATURE_FLAGS := --features '$(FEATURES)'
endif

##@ Everyday

.PHONY: help
help: ## List the tasks
	@awk 'BEGIN {FS = ":.*## "} \
		/^##@ / {printf "\n%s\n", substr($$0, 5)} \
		/^[a-z0-9-]+:.*## / {printf "  %-16s %s\n", $$1, $$2}' $(firstword $(MAKEFILE_LIST))

.PHONY: check
check: fmt-check lint test examples doc scripts ## Everything a pull request needs, short of proofs and extra tools

.PHONY: fmt
fmt: ## Format the library, the fuzz targets and the Cortex-M0 programs
	cargo fmt
	cargo fmt --manifest-path fuzz/Cargo.toml
	cargo fmt --manifest-path tools/mcu/Cargo.toml

.PHONY: fmt-check
fmt-check: ## Check the formatting of the same
	cargo fmt --check
	cargo fmt --manifest-path fuzz/Cargo.toml --check
	cargo fmt --manifest-path tools/mcu/Cargo.toml --check

.PHONY: lint
lint: ## Clippy, with warnings as errors [FEATURES]
	cargo clippy --locked --all-targets $(FEATURE_FLAGS) -- -D warnings

.PHONY: test
test: ## Unit, integration and documentation tests [FEATURES]
	cargo test --locked $(FEATURE_FLAGS)

.PHONY: examples
examples: ## Run every program in examples/ [FEATURES]
	set -e; for example in $(basename $(notdir $(wildcard examples/*.rs))); do \
		cargo run --locked --quiet $(FEATURE_FLAGS) --example $$example; \
	done

.PHONY: doc
doc: ## Build the documentation, with warnings as errors [FEATURES]
	RUSTDOCFLAGS='-D warnings' cargo doc --locked --no-deps $(FEATURE_FLAGS)

.PHONY: scripts
scripts: ## Check the generated tables and pages, and test the Kani audit
	$(PYTHON) verification/generate_fixed_tables.py --check
	$(PYTHON) verification/check_fixed_model.py
	$(PYTHON) verification/extracted/definitions.py --check
	$(PYTHON) -m unittest discover -s verification -p 'test_*.py'

.PHONY: tables
tables: ## Regenerate the fixed-point tables and test vectors
	$(PYTHON) verification/generate_fixed_tables.py

.PHONY: bench
bench: ## Run the benchmarks
	cargo bench --locked

##@ Builds and packaging

.PHONY: msrv
msrv: ## Check the library on the oldest supported Rust
	$(WITH_RUSTUP) cargo +$(MSRV) check --locked --all-features

.PHONY: bare-metal
bare-metal: ## Build for a target without std
	$(WITH_RUSTUP) cargo build --locked --target $(BARE_METAL) --release

.PHONY: soft-float
soft-float: ## Check that a Cortex-M0+ build calls no soft-float routine
	$(WITH_RUSTUP) tools/mcu/check_soft_float.sh

.PHONY: package
package: ## Build the published package and run its own tests
	cargo package --locked --allow-dirty
	cd target/package/$$(cargo pkgid | sed 's/.*[#@]/deco-core-/') && cargo test --locked --all-features

.PHONY: coverage
coverage: ## Line coverage, at least 95% (cargo-llvm-cov)
	mkdir -p target
	$(WITH_RUSTUP) cargo llvm-cov --locked --all-features --workspace --lcov --output-path target/lcov.info --fail-under-lines 95
	@awk -F: '/^LF:/{f+=$$2} /^LH:/{h+=$$2} END{printf "%d of %d lines covered\n", h, f}' target/lcov.info

.PHONY: audit
audit: ## Look for security advisories (cargo-audit)
	$(WITH_RUSTUP) cargo audit --deny warnings
	$(WITH_RUSTUP) cargo audit --deny warnings --file fuzz/Cargo.lock

##@ Fuzzing (nightly Rust, cargo-fuzz)

FUZZ_TARGETS ?= validation dive_sequence planner persistence
FUZZ_SECONDS ?= 60
# More flags for cargo-fuzz, such as `--target`.
FUZZ_FLAGS ?=

.PHONY: fuzz
fuzz: ## Run the fuzz targets [FUZZ_TARGETS, FUZZ_SECONDS, FUZZ_FLAGS]
	$(WITH_RUSTUP) cargo +nightly fetch --manifest-path fuzz/Cargo.toml --locked
	set -e; for target in $(FUZZ_TARGETS); do \
		mkdir -p "fuzz/corpus/$$target"; \
		cp "fuzz/seeds/$$target/"* "fuzz/corpus/$$target/"; \
		$(WITH_RUSTUP) CARGO_NET_OFFLINE=true cargo +nightly fuzz run "$$target" $(FUZZ_FLAGS) -- \
			-max_total_time=$(FUZZ_SECONDS) -timeout=10 -rss_limit_mb=2048 -max_len=4096; \
	done

.PHONY: fuzz-seeds
fuzz-seeds: ## Regenerate the seed inputs
	$(PYTHON) fuzz/generate_seeds.py

##@ Proofs

# One slice of the Kani proofs, as `make kani KANI_SHARD=1/4`. All if not given.
KANI_SHARD ?=

.PHONY: kani
kani: ## Prove the Kani contracts [KANI_SHARD]
	$(WITH_RUSTUP) $(PYTHON) verification/run_kani.py $(if $(KANI_SHARD),--shard $(KANI_SHARD))

.PHONY: lean-deps
lean-deps: ## Fetch what the specification's proofs build on
	cd verification/lean && $(WITH_RUSTUP) lake exe cache get $$(cat cache-modules.txt)

.PHONY: lean
lean: ## Build the specification's proofs and audit their axioms
	cd verification/lean && $(WITH_RUSTUP) lake build
	cd verification/lean && $(WITH_RUSTUP) $(PYTHON) check_axioms.py

.PHONY: translate
translate: ## Translate src/ to Lean again, and rewrite DEFINITIONS.md (cargo-hax)
	$(WITH_RUSTUP) $(PYTHON) verification/extracted/extract.py
	$(PYTHON) verification/extracted/definitions.py

.PHONY: extracted-deps
extracted-deps: ## Fetch what the translation's proofs build on
	cd verification/extracted && $(WITH_RUSTUP) lake exe cache get

.PHONY: extracted
extracted: ## Build the proofs about the translation and audit their axioms
	cd verification/extracted && $(WITH_RUSTUP) lake build
	cd verification/extracted && $(WITH_RUSTUP) lake env lean Audit.lean

##@ Tools

.PHONY: setup
setup: ## Install the Rust toolchains and cargo tools the tasks use
	$(WITH_RUSTUP) rustup toolchain install stable --profile default --component llvm-tools --target $(BARE_METAL) --target $(CORTEX_M0)
	$(WITH_RUSTUP) rustup toolchain install $(MSRV) nightly --profile minimal
	$(WITH_RUSTUP) cargo install --locked cargo-llvm-cov cargo-audit
	$(WITH_RUSTUP) cargo install --locked cargo-fuzz --version $(CARGO_FUZZ_VERSION)
	$(MAKE) setup-kani
	@echo 'The Lean tasks also need elan and cargo-hax: see verification/extracted/README.md.'

.PHONY: setup-kani
setup-kani: ## Install the pinned Kani
	$(WITH_RUSTUP) cargo install --locked kani-verifier --version $(KANI_VERSION)
	$(WITH_RUSTUP) cargo kani setup

.PHONY: tools
tools: ## Show which of the tools are installed
	@export $(WITH_RUSTUP); report() { printf '%-16s %s\n' "$$1" "$$("$${@:2}" 2>/dev/null | head -n 1 | grep . || echo missing)"; }; \
	report rustc rustc --version; \
	report "Rust $(MSRV)" rustup run $(MSRV) rustc --version; \
	report "Rust nightly" rustup run nightly rustc --version; \
	report cargo-llvm-cov cargo llvm-cov --version; \
	report cargo-audit cargo audit --version; \
	report cargo-fuzz cargo fuzz --version; \
	report Kani cargo kani --version; \
	report cargo-hax cargo hax --version; \
	report Lean lake --version; \
	report Python $(firstword $(PYTHON)) --version
