# Fuzz testing

Four coverage-guided libFuzzer targets exercise `deco-core` through its public
APIs. AddressSanitizer, debug assertions and overflow checks are enabled by
`cargo-fuzz`. The harness uses `std`; the library is built with `serde`. The independent
workspace and lockfile keep these dependencies and nightly tooling out of the
library's Rust 1.85 build and published package.

| Target | Inputs and assertions |
|---|---|
| `validation` | Raw integer steps over the whole range of each type for constructors and updates; domain checks, in-range successful state, and unchanged state after errors. |
| `dive_sequence` | Up to 32 holds, transits, surface intervals, gas changes, gradient-factor changes, restarts and NDL queries, by depth and by pressure, on open circuit and on a rebreather loop, with intervals on any gas or at another pressure, moves between sites, OTU resets and supersaturation readouts; in-range state, atomic failures and identical continuation after restoration. |
| `planner` | Loaded models, gas lists, ordinary and extreme settings, and output capacities from 0 to 32; consistent summaries, stop/time consistency, selected gases, output bounds and unchanged live state. Iteration budgets are capped at 1024. |
| `persistence` | Arbitrary JSON, valid serialized models, corrupted JSON and modified snapshot metadata; checked deserialization, exact round-trips and identical continuation. |

Expected validation and planning errors are normal outcomes. Panics, sanitizer
failures, timeouts and violated assertions fail a run. Fuzzing checks numerical
and API properties; the existing reference tests check agreement with published
model results.

## Run locally

Install nightly Rust, a C++ compiler, and the same cargo-fuzz version used in CI:

```sh
rustup toolchain install nightly
cargo install cargo-fuzz --version 0.13.2 --locked
cargo +nightly fetch --manifest-path fuzz/Cargo.toml --locked

# Run from the repository root. Start with the checked-in regression seeds.
target=planner
mkdir -p "fuzz/corpus/$target"
cp "fuzz/seeds/$target/"* "fuzz/corpus/$target/"
CARGO_NET_OFFLINE=true cargo +nightly fuzz run "$target" -- \
  -max_total_time=60 -timeout=10 -rss_limit_mb=2048 -max_len=4096
```

Replace `planner` with another target. Increase `-max_total_time` for a longer
campaign. Inputs are capped at 4096 bytes and each individual case at 10 seconds.
The generated corpus, artifacts and build outputs are ignored by Git.

`seeds/` contains checked-in air/trimix profiles, planner boundary cases,
the ends of each range, and valid/invalid JSON state. Regenerate these fixtures with
`python3 fuzz/generate_seeds.py`. The script documents the binary layouts, which
are decoded by `src/lib.rs` and each target. Keep any additional regression
seeds alongside them; the generator does not delete extra files.

## Reproduce a failure

The fuzzer prints the failing input's path under `fuzz/artifacts/<target>/`.
Replay and minimize it with:

```sh
cargo +nightly fuzz run planner fuzz/artifacts/planner/crash-<hash>
cargo +nightly fuzz tmin planner fuzz/artifacts/planner/crash-<hash>
```

Check whether the failure is in the library or in the harness's assertion.
For a confirmed library bug, add a deterministic regression test to `tests/`,
fix the bug, and retain the minimized input in `fuzz/seeds/<target>/`.

## GitHub Actions

The **Fuzz** workflow runs each target for 60 seconds on pull requests and pushes
to `main`. **Run workflow** offers 60, 300 or 900 seconds per target. Jobs run
independently, restore previously discovered corpus inputs, and add the seed
fixtures before each run. Each job has a 30-minute overall timeout.

CI explicitly installs and selects `x86_64-unknown-linux-gnu`. Prebuilt
`cargo-fuzz` binaries may default to their own musl build target, whose static
libc is incompatible with AddressSanitizer. Local source installations normally
default to the local platform; use `--target` if a prebuilt tool selects another.

Failures fail CI and upload reproducer inputs. Every run also uploads its corpus
for seven days; successful jobs cache it for future runs. These jobs require no
secrets. The deterministic test suite continues to provide the Coveralls report
and enforce the 95% line-coverage minimum.
