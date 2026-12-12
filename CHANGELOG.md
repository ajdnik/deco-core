# Changelog

All notable changes to this crate are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and the crate adheres
to [Semantic Versioning](https://semver.org/).

## [0.2.0] - Unreleased

### Breaking

- Implementation modules (`gas`, `plan`, `model`, `oxygen`, `tissue`, `units`,
  `environment`, `gradient`, `ccr`, `error`) are private. Every item has one
  canonical path at the crate root. `tables` stays public for the raw
  coefficient tables; `GasTable` is now only at `deco_core::tables::GasTable`.
- `Error`, `GasError` and `PlanError` are `#[non_exhaustive]` and live together
  in one module.
- `plan_ascent` is now the method `DecoModel::plan_ascent`. It returns
  `AscentSummary<'_>`, whose `stops` field is the filled part of the output
  buffer; `stop_count` and `AscentSummary::stops(&buffer)` are removed.
- `AscentConfig` fields are private. Build it with
  `AscentConfig::default().with_*(..)` and read it with same-named getters.
  `AscentSummary` and `Stop` are `#[non_exhaustive]`.
- `Error::InvalidInput` carries a `Field` enum instead of `&'static str`.
  Gradient factors above 1 report `Field::GfLow` or `Field::GfHigh`, and a
  zero-length move between depths reports `Field::Duration`.
- `From<GasError> for Error` produces the new `Error::Gas(GasError)` instead
  of `InvalidInput("gas")`.
- The `std` feature is removed. The error types implement `core::error::Error`
  unconditionally.
- Minimum supported Rust version raised from 1.70 to 1.85; edition 2024.
- `AscentConfig::validate` rejects `max_iterations` above the new
  `MAX_PLAN_ITERATIONS` (100 000), so one planning call has a fixed
  worst-case cost.

### Added

- `deco_core::prelude` for a single glob import.
- `AscentConfig::with_max_iterations`, `with_stop_interval`, `with_ascent_rate`,
  `with_max_ppo2`, `with_last_stop` and `with_gas_switch_tolerance`.
- `cns_limit_minutes` and `CNS_HALF_TIME_MINUTES` re-exported at the crate root.
- `Field`, naming the input an `Error::InvalidInput` refers to.
- `Error::Gas`; `Error::source()` returns the `GasError`, and
  `PlanError::source()` returns the wrapped `Error` for `Calculation`.
- `Display` for `Bar`, `Meters` and `Minutes` (`"21 m"`, `"1.4 bar"`,
  `"12 min"`), honouring width and precision flags.
- `PartialEq` for `tables::GasTable`.
- Criterion benchmarks for per-sample calls and a full plan (`cargo bench`).
- Automated Power of 10 checks. Clippy lints in `Cargo.toml` cover rules 2,
  4, 5 and 7 (`too_many_lines` at 60, `unused_results`, `map_err_ignore`, no
  `unwrap`/`expect`/`panic` in library code, assertion messages).
  `tests/power_of_ten.rs` checks the rest from the source: no recursion
  (rule 1), a `// bound:` comment on every `loop`/`while` (rule 2), an
  assertion in every function over 15 lines (rule 5), allowlisted macros
  (rule 8) and no `dyn`/`fn` pointer types outside an allowlist (rule 9).
- `MAX_PLAN_ITERATIONS`.
- `# Errors` documentation on every fallible public function, and
  `#[must_use]` on pure queries and value-returning methods.

### Fixed

- `DecoModel::restore` (and every update) accepted a state whose tissue
  tensions were finite but so large that the ceiling, converted to a depth,
  overflowed to infinity. Validation now also requires a finite ceiling
  depth. Found by the `persistence` fuzz target; also present in 0.1.

### Changed

- Planning is split into a 59-line driver and small single-purpose helpers,
  with `debug_assert!` checks on its invariants. Behaviour and error
  precedence are unchanged. Loop state stays in local variables rather than a
  struct of references; the latter made three Kani planner proofs time out.
- A compartment value that is NaN, or an out-of-range compartment index (not
  reachable through the public API), now makes the ceiling NaN, which every
  validation boundary rejects. Before, a NaN ceiling was skipped when finding
  the controlling compartment, and a bad index read as zero tension. Both
  would have understated the decompression obligation.
- Stricter lints: `missing_docs` is denied, and clippy's
  `arithmetic_side_effects`, `cast_lossless`, `must_use_candidate`,
  `return_self_not_must_use` and `missing_errors_doc` are enabled; CI treats
  warnings as errors.
- Unit tests sit beside the private helpers they cover (`math`, `tissue`,
  `plan`, `error`).
- `#[inline]` is kept only on small public functions, where it enables
  cross-crate inlining.
- Lints moved from crate attributes to `[lints]` in `Cargo.toml`; the
  `build.rs` check-cfg shim is gone.
- The published package contains only the library sources, example, README,
  license and changelog. Proofs, Lean sources and tooling stay in the
  repository.
- Documentation moved to the [wiki](https://github.com/ajdnik/deco-core/wiki).
  Its pages live in `docs/` and are published by the `Sync Wiki` workflow; the
  README keeps installation and a quick start. Validation and
  formal-verification notes are on the wiki's
  [Validation](https://github.com/ajdnik/deco-core/wiki/validation) page.
- Rust examples in `docs/` and the README are compiled and run as doctests.

## [0.1.0]

Initial release.
