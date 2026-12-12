<p align="center">
  <img src="assets/logo.png" alt="deco-core logo" width="240">
</p>

<h1 align="center">deco-core</h1>

<p align="center">
  <a href="https://github.com/ajdnik/deco-core/actions/workflows/ci.yml"><img src="https://github.com/ajdnik/deco-core/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="https://coveralls.io/github/ajdnik/deco-core?branch=main"><img src="https://coveralls.io/repos/github/ajdnik/deco-core/badge.svg?branch=main" alt="Coverage Status"></a>
</p>

Bühlmann ZH-L16 with Gradient Factors, as a `no_std`, allocation-free Rust
library.

> [!CAUTION]
> **Not certified for use as life support.** Decompression algorithms in real
> dive computers are developed, validated and certified by qualified
> professionals against experimental data and the standards governing
> life-support equipment. This crate is none of those things. It is a careful,
> tested implementation of a published model, written to be read and reasoned
> about. **Do not plan or conduct a dive with it.**

## What it does

ZH-L16 models the body as 16 theoretical compartments, each absorbing and
releasing inert gas at its own fixed rate. Every compartment has a limit on how
much it may hold at a given ambient pressure — its M-value — and the shallowest
depth at which no compartment exceeds its limit is the diver's *ceiling*.
Gradient Factors shrink those limits to a tunable fraction.

- Nitrogen and helium, blended M-values for trimix
- ZH-L16A and ZH-L16C coefficient sets
- Haldane's equation for constant depth, **Schreiner's** for ascents and descents
- Gradient Factors with a sliding deep-to-shallow reference
- Decompression schedules: stop depths, stop times and time-to-surface
- Automatic decompression gas selection by maximum operating depth
- No-decompression limits
- CNS oxygen clock and OTU tracking
- Salt and fresh water, altitude via the barometric formula
- Closed-circuit rebreather loop gas from a setpoint and diluent

## Design

Built to survive on a dive computer, not just in a test harness.

| Property | How |
|---|---|
| `no_std` | Always. `libm` supplies the transcendentals. Verified by building for `riscv32imac-unknown-none-elf`. |
| No allocation | No `alloc` dependency. The planner writes into a slice you own. |
| No `unsafe` | `#![forbid(unsafe_code)]`. |
| Panic-free paths | Checked accessors and explicit validation errors. `clippy::indexing_slicing` is on. |
| Restartable | `ModelSnapshot` preserves tissues, oxygen clocks, settings and the gradient reference. |
| Planning is pure | `plan_ascent` takes `&DecoModel` and works on a copy, so a planner cannot corrupt the state the diver is relying on. |

## Usage

```toml
[dependencies]
deco-core = "0.1"
```

```rust
use deco_core::{
    plan_ascent, AscentConfig, DecoModel, Environment, Gas, GradientFactors,
    Meters, Minutes, Stop, Variant,
};

let mut model = DecoModel::new(
    Environment::SEA_LEVEL_SALT,
    Variant::C,
    GradientFactors::new(0.40, 0.85).unwrap(),
);

model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR).unwrap();
assert!(model.in_decompression());

let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
let mut stops = [Stop::default(); 16];
let plan = plan_ascent(
    &model,
    Meters::new(40.0),
    &gases,
    &AscentConfig::default(),
    &mut stops,
)?;

for stop in &stops[..plan.stop_count] {
    println!("{:>4.0} m for {:>3.0} min", stop.depth.get(), stop.duration.get());
}
# Ok::<(), deco_core::PlanError>(())
```

A fuller worked dive, including gas planning and what conservatism costs:

```sh
cargo run --example plan_trimix_dive
```

### Real-time vs planning

A dive computer calls `record` every sample tick with the depth it just measured
and reads `ceiling` and `no_decompression_limit`. Sampling every second or two
makes the constant-pressure assumption in Haldane's equation harmless.

A planner projecting an ascent that has not happened yet should use
`record_transit`, which integrates properly across a changing pressure with
Schreiner's equation. `plan_ascent` does this for you.

## Features

| Feature | Effect |
|---|---|
| *(none)* | `no_std`, allocation-free. The default. |
| `std` | Adds `std::error::Error` impls. Nothing else changes. |
| `serde` | `Serialize`/`Deserialize` on the persistable state types. |

## Notes on the coefficients

Two decisions worth knowing about, both pinned by tests so they cannot be
"fixed" by accident:

**ZH-L16C compartment 4.** Every `b` in the published tables reproduces the
closed form `b = 1.005 - halftime^(-1/2)` to four decimal places, with one
exception: compartment 4 is published as `0.7825` where the formula gives
`0.7725`. That digit has propagated through the published tables and every major
implementation, Subsurface included. This crate ships the published value,
because agreeing with the schedules real computers produce matters more here
than agreeing with the regression.

**MOD uses a flat 1 bar, plus a tolerance.** Maximum operating depth is
conventionally reckoned against 1 bar rather than the true atmospheric pressure
of the site. That alone is not enough to make the numbers divers actually use
come out: it lands oxygen on exactly 6 m only if the water model is also the
conventional 10 m per bar. Feed it a physically derived seawater density and
oxygen's MOD is 5.94 m, which is correct and pushes the last stop to 3 m.
`AscentConfig::gas_switch_tolerance` closes that last 1%, defaulting to 10% of
a stop increment. Subsurface needs the same allowance and applies it as a
rounding rule.

The CNS and OTU clocks are charged against true ambient pressure throughout,
with no convention and no tolerance, because those are physiological limits
rather than planning conventions.

**ZH-L16B is not included.** It exists for generating printed tables, where
rounding supplies its own conservatism, and it is not the set Bühlmann intended
for a computer. It is also the variant with the least consistent agreement
between published sources.

## Validation

Two independent references, both encoded as tests.

### Against Subsurface

[Subsurface](https://github.com/subsurface/subsurface) is the most widely used
open-source dive planner and its Bühlmann implementation has far more
real-world exposure than this one. `tests/subsurface_parity.rs` compares against
the expectations Subsurface asserts in its own `tests/testplan.cpp`, with its
environment model matched exactly: salinity 10300 (9.897 m per bar, not the
conventional 10.0) and an integer 1013 mbar surface pressure.

Its `testMetric` profile — 79 m for a 30 minute bottom phase on 15/45 trimix
with EAN36 and oxygen, GF 100/100, ZH-L16C — asserts a 109 minute runtime:

| | runtime |
|---|---|
| Subsurface `testMetric` | 109 min |
| deco-core, same setup | 109.6 min |

Gas switch depths (33 m to EAN36, 6 m to oxygen), the recreational NDL
boundaries, and both coefficient tables match as well.

Building this comparison found two real bugs:

- The planner surfaced through a live ceiling whenever `last_stop` was deeper
  than `stop_interval`. It waited only until the ceiling cleared the *next*
  increment, but from the last stop the next move is the surface, so the whole
  remaining obligation has to be discharged there. It was cutting 17 minutes
  off the runtime.
- Gas selection needed a switch tolerance. With a physically derived seawater
  density, oxygen's MOD is 5.94 m, so an exact comparison rejects it at the 6 m
  stop and pushes the last stop to 3 m. Subsurface hits the identical problem
  and solves it with a rounding fudge, commented in `core/dive.cpp` as *"we give
  a bit of fudge to all to switch to o2 at 6m"*. `AscentConfig::gas_switch_tolerance`
  is the same allowance made explicit.

### Against the article

`tests/parity.rs` reproduces figures published in
[Algorithms of SCUBA Diving](https://rokajdnik.com/algorithms-of-scuba-diving/),
computed independently from a separate implementation: tissue loading, ceilings,
NDLs, MODs, OTU, CNS, trimix, gradient factors and rebreather loop gas.

Coefficient tables are additionally cross-checked against the closed-form
regression, which pins the two places the published tables deliberately depart
from it.

```sh
cargo test
cargo clippy --all-targets
cargo build --target riscv32imac-unknown-none-elf --release   # no_std proof
```

CI collects coverage with all features enabled using
[cargo-llvm-cov](https://github.com/taiki-e/cargo-llvm-cov) and reports it to
[Coveralls](https://coveralls.io/github/ajdnik/deco-core) using the
`COVERALLS_REPO_TOKEN` repository secret. Fork pull requests and Dependabot runs
still collect coverage but skip the upload because repository secrets are unavailable.
Doctests run in the test jobs but are not included in the coverage report.
The coverage job fails if overall line coverage falls below 95%.

To generate the same LCOV report locally:

```sh
rustup component add llvm-tools-preview
cargo install cargo-llvm-cov --locked
cargo llvm-cov --locked --all-features --workspace --lcov --output-path target/lcov.info --fail-under-lines 95
```

### Fuzz testing

The **Fuzz** GitHub Actions workflow runs four coverage-guided fuzz targets for
60 seconds each on pull requests and pushes to `main`. They exercise input
validation, dive sequences, ascent planning, and persistence. Manual runs can
extend each target to 15 minutes. Failures retain reproducer inputs as artifacts.

See the [fuzz testing guide](https://github.com/ajdnik/deco-core/tree/main/fuzz)
for local setup, seed inputs, and failure reproduction. Fuzzing uses an independent
nightly workspace; the library's Rust 1.70 and `no_std` builds remain unchanged.

## License

MIT

## Migrating to checked APIs

Domain constructors now return `Result`. Gradient factors use fractions, such as
`GradientFactors::new(0.40, 0.85)?`; percentage inputs are rejected. Model recording,
surface intervals, tissue updates, oxygen accumulation and rebreather queries also
return `Result`. Propagate errors with `?`: failed updates leave state unchanged.
Unit wrappers remain unrestricted quantities; operations validate their domains.

```rust
# use deco_core::*;
# fn example() -> Result<(), Error> {
let environment = Environment::new(Bar::STANDARD_ATMOSPHERE, 10.0)?;
let mut model = DecoModel::new(environment, Variant::C, GradientFactors::new(0.4, 0.85)?);
model.record(Meters::new(30.0), Minutes::new(20.0), Gas::AIR)?;
let saved = model.snapshot(); // Serialize this complete value when serde is enabled.
let restored = DecoModel::restore(saved)?;
assert_eq!(model, restored);
# Ok(())
# }
```

`from_parts` has been replaced by versioned `snapshot`/`restore`. Partial legacy
state lacks the gradient reference and cannot promise identical continuation.
Deserialization validates domain values, and restoration validates snapshot metadata.
Corrupted tissue tensions are rejected rather than replaced with zero.

`no_decompression_limit` returns `Result<Ndl, Error>`: match `Limit`,
`AlreadyInDecompression`, or `BeyondHorizon`. The latter is not unlimited time.
Compartment queries return `Option` for out-of-range indices. `Gas::new_unchecked`
is no longer public; use `Gas::new` or predefined constants.

`is_breathable_at` and `best_gas_for_depth` are now `is_within_mod` and
`richest_gas_within_mod`. These check an upper MOD convention, not minimum oxygen
pressure or physiological breathability. The corresponding planner error is
`NoGasWithinMod`.

Validate editable `AscentConfig` values with `config.validate()?`; the planner
also validates them automatically. `max_iterations` defaults to 10000 and bounds
outer iterations plus one-minute holds. Budget exhaustion and the 600-minute
per-stop cap are computational failures, not physiological conclusions.

On successful planning, `summary.stops(&buffer)` gives the written prefix (or
`None` for an undersized buffer). On any error, discard buffer contents; they may
contain only part of a schedule. Planning never changes the input model.

To retain Rust 1.70 compatibility, gas fraction calculations, coefficient-table
accessors and seconds conversions are ordinary functions rather than `const fn`.
The lockfile pins compatible procedural-macro dependencies for CI.

### Formal verification

Kani checks constructor contracts, scalar validation, compartment access bounds,
checked stop-buffer prefixes, arbitrary-state rejection and rollback contracts,
accepted tissue invariants, snapshot field preservation, and bounded planner
control flow under an explicit ceiling abstraction. A separate numerical harness
proves Haldane interval containment at one, two, and four half-times for finite
input tensions in 0–16 bar through the actual scalar calculation, without
numerical stubs. Additional proofs cover table normalization, equilibrium, and
a tiny-duration cancellation regression. Stationary transits reuse the stable
constant-depth calculation. Equilibrium and interval containment are proved for
arbitrary finite decay factors in [0,1]. Exponential range proofs connect this
to every finite nonnegative duration and all published half-times. These are
scalar range guarantees, not numerical accuracy or whole-model correctness proofs.
Representative moving Schreiner ramps also have range proofs and independent
high-precision regression tests. Planner proofs cover first-update error
propagation and the actual budget/600-minute-cap guards.
See the verification guide for the pinned verifier and required proof flags. The separate **Formal verification** workflow runs
these proofs on pushes and pull requests. See [the proof inventory and roadmap](verification/README.md)
for installation, exact bounds, trusted dependencies, and remaining work. These
proofs do not establish numerical or physiological correctness of the full model.


### Mathematical specification

A separate [Lean specification](verification/lean/README.md) proves 16
real-number properties of Haldane and Schreiner kinetics: initial conditions,
the uptake differential equation, equilibrium, half-time behavior, segment
composition, and general pressure bounds for rising and falling ramps. Lean
and mathlib are pinned, and CI checks the proofs and their axiom dependencies.
Nine additional theorems derive a [conditional Haldane error bound](verification/lean/ROUNDING.md).
Eleven [binary64 rounding theorems](verification/lean/BINARY64.md) derive the
interpolation residual bounds and division budget, including subnormals, from
nearest-rounding semantics. Six additional [exp2 accuracy theorems](verification/lean/EXP2.md)
cover the near-zero and underflow regions. Seven polynomial certificates bound
the real approximation using libm's exact coefficients. Further theorems
certify all 256 table entries and their real-arithmetic composition with that
polynomial; the table checks run as exact rational kernel computation. The rounded
table/polynomial core, argument reduction and subnormal scaling are proved under
the nearest-rounding contracts, giving `|exp2(x) - 2^x| <= 2^x/10^12 + 2^-1075` on
the central region and a Haldane bound with no exp2 error premise. The connection
to Rust execution is tested bit for bit (`tests/exp2_model`) but not proved, so
the total accuracy guarantee is still conditional.

The [gradient/ceiling specification](verification/lean/GRADIENT_CEILING.md) adds
17 theorems for interpolation, blending, and constant-GF ceiling algebra. The
[oxygen specification](verification/lean/OXYGEN.md) adds eight theorems for
accumulation and CNS recovery. These real-number results do not yet establish
whole-model floating-point correctness or planner safety.
