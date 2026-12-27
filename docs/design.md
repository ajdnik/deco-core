What the crate guarantees, and how each guarantee is enforced.

## Overview

deco-core is built to survive on a dive computer, not just in a test harness.
That means a microcontroller with no heap, no operating system, and a diver
depending on the device not to reset or hang.

## Guarantees

| Property | How |
|---|---|
| `no_std` | Always, with no dependency unless `serde` is on. Verified by building for `riscv32imac-unknown-none-elf`. |
| No floating point | A test rejects `f32` and `f64` in the source outside the `float` feature. CI builds for `thumbv6m-none-eabi` (Cortex-M0+) and fails if a soft-float routine is called. |
| No allocation | No `alloc` dependency. The planner writes into a slice you own. |
| No `unsafe` | `unsafe_code = "forbid"` in `[lints]`. |
| Panic-free paths | Checked accessors and explicit validation errors. Clippy's `indexing_slicing` and `arithmetic_side_effects` lints are on. |
| Bounded work | Every loop has a fixed bound; planning is capped at `MAX_PLAN_ITERATIONS`. |
| Restartable | `ModelSnapshot` preserves tissues, oxygen clocks, settings and the gradient reference. |
| Planning is pure | `DecoModel::plan_ascent` takes `&self` and works on a copy, so a planner cannot corrupt the state the diver is relying on. |

## State is plain data

`DecoModel`, `Tissues`, `OxygenExposure` and `ModelSnapshot` are all `Copy`,
hold no references and own no resources. Copying a model is how the library
itself probes the future: the planner and the no-decompression search both work
on a copy and discard it.

## Atomic updates

Every state-changing method validates its inputs, computes the new state on a
copy, validates the result, and only then commits. If anything fails the model
is unchanged.

```rust
use deco_core::prelude::*;

fn main() {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let before = model;

    // A negative depth is rejected, and nothing changes.
    let result = model.record(Meters::new(-1), Minutes::new(1), Gas::AIR);
    assert!(result.is_err());
    assert_eq!(model, before);
}
```

## Errors, not panics

Invalid input and numerical failure are reported as values. See
[`Error`](crate::Error). Library code is linted against `unwrap`, `expect`, `panic!`,
`unreachable!`, slice indexing and unchecked arithmetic.

`debug_assert!` checks document internal invariants. They are compiled out of
release builds and exercised by the tests and fuzzers.

## Bounded work

No call can run unboundedly:

- The ceiling search is a fixed 31-step bisection per compartment.
- The no-decompression search tries a fixed 32 bottom times out to its
  horizon, then bisects between two of them down to the millisecond, in at
  most 63 steps.
- A travel leg is shortened at most 64 times when the ceiling on arrival would
  be deeper than the arrival depth, and the plan fails if that is not enough.
  Its end is chosen from a pass over the gas list for each gas in it.
- The planner spends one unit of an iteration budget per travel leg and per
  stop-length trial, each a bounded amount of work. With oxygen breaks a
  trial of `m` minutes is recorded in at most `m` periods, since a period is
  at least a minute, and `m` is capped by `max_stop_minutes`.
  A stop's length is found by doubling and then halving a whole-minute
  bracket, at most 32 trials per stop. The budget defaults to 10 000 and
  cannot exceed `MAX_PLAN_ITERATIONS` (100 000). A single stop is capped at
  `AscentConfig::max_stop_minutes`, 600 by default and at most
  `MAX_STOP_MINUTES` (14 days).
- A step that could change nothing is an error, not a step, so a caller who
  steps the planner is never left in a loop. The proofs give the most steps a
  plan can take: 2 585 from 160 m or less with the default settings.

Exhausting a budget is a computational failure (`PlanError::BudgetExceeded`,
`PlanError::StopTooLong`), not a physiological conclusion.

## Power of 10

The library follows the NASA/JPL *Power of 10* rules for safety-critical code
where they apply to Rust. Clippy lints enforce the rules that have one. The rest
are checked from the source by `tests/power_of_ten.rs`:

| Rule | Check |
|---|---|
| 1. Simple control flow | No recursion. |
| 2. Bounded loops | Every `loop`/`while` carries a `// bound:` comment naming its bound. |
| 4. Short functions | `too_many_lines` at 60 lines. |
| 5. Assertions | Every function over 15 lines asserts something; assertions carry messages. |
| 7. Check return values | `unused_results`, `map_err_ignore`, no `unwrap`/`expect`/`panic`. |
| 8. Limited preprocessor | Only allowlisted macros. |
| 9. Restricted indirection | No `dyn` or function pointer types outside an allowlist. |

## No floating point

The library computes in integers, so a result does not depend on the target, the
compiler's flags or a math library, and a processor without an FPU needs no
soft-float routines. The `float` feature adds conversions to and from `f64` for
hosts that want them; the model never uses them. The constants of the math core are generated, and CI checks
them. How far the arithmetic can be from the real-number model is proved; see
[Validation](crate::guide::validation).

## One path per item

Implementation modules are private. Every public item has one canonical path at
the crate root, with the most common ones gathered in `deco_core::prelude`.
`deco_core::tables` is the only public code module, for the raw coefficient
tables. `deco_core::guide` holds these pages and exists only in the
documentation.

Error enums, `Field`, `Stop`, `AscentSummary`, `AscentTotals` and `AscentStep` are
`#[non_exhaustive]`, and so are `Ndl` and `Variant`, so new variants and fields can be added without a breaking release.

## Related

- [Validation](crate::guide::validation) — tests, fuzzing and formal verification
- [`Error`](crate::Error) — the error types
