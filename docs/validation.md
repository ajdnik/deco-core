# Validation

> Reference tests, fuzzing, Kani proofs and the Lean specification

## Reference tests

Two independent references, both encoded as tests.

### Against Subsurface

[Subsurface](https://github.com/subsurface/subsurface) is the most widely used
open-source dive planner and its Bühlmann implementation has far more
real-world exposure than this one. `tests/it/subsurface_parity.rs` compares against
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

`tests/it/parity.rs` reproduces figures published in
[Algorithms of SCUBA Diving](https://rokajdnik.com/algorithms-of-scuba-diving/),
computed independently from a separate implementation: tissue loading, ceilings,
NDLs, MODs, OTU, CNS, trimix, gradient factors and rebreather loop gas.

Coefficient tables are additionally cross-checked against the closed-form
regression, which pins the two places the published tables deliberately depart
from it.

## Running the checks

```sh
cargo test
cargo clippy --all-targets
cargo build --target riscv32imac-unknown-none-elf --release   # no_std proof
```

## Coverage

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

## Fuzz testing

The **Fuzz** GitHub Actions workflow runs four coverage-guided fuzz targets for
60 seconds each on pull requests and pushes to `main`. They exercise input
validation, dive sequences, ascent planning, and persistence. Manual runs can
extend each target to 15 minutes. Failures retain reproducer inputs as artifacts.

See the [fuzz testing guide](https://github.com/ajdnik/deco-core/tree/main/fuzz)
for local setup, seed inputs, and failure reproduction. Fuzzing uses an independent
nightly workspace; the library's Rust 1.85 and `no_std` builds remain unchanged.

## Formal verification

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
The separate **Formal verification** workflow runs
these proofs on pushes and pull requests. See [the verification guide, proof inventory and roadmap](https://github.com/ajdnik/deco-core/blob/main/verification/README.md)
for the pinned verifier, required proof flags, exact bounds, trusted dependencies, and remaining work. These
proofs do not establish numerical or physiological correctness of the full model.

## Mathematical specification

A separate [Lean specification](https://github.com/ajdnik/deco-core/blob/main/verification/lean/README.md) proves 16
real-number properties of Haldane and Schreiner kinetics: initial conditions,
the uptake differential equation, equilibrium, half-time behavior, segment
composition, and general pressure bounds for rising and falling ramps. Lean
and mathlib are pinned, and CI checks the proofs and their axiom dependencies.
Nine additional theorems derive a [conditional Haldane error bound](https://github.com/ajdnik/deco-core/blob/main/verification/lean/ROUNDING.md).
Eleven [binary64 rounding theorems](https://github.com/ajdnik/deco-core/blob/main/verification/lean/BINARY64.md) derive the
interpolation residual bounds and division budget, including subnormals, from
nearest-rounding semantics. Six additional [exp2 accuracy theorems](https://github.com/ajdnik/deco-core/blob/main/verification/lean/EXP2.md)
cover the near-zero and underflow regions. Seven polynomial certificates bound
the real approximation using libm's exact coefficients. Further theorems
certify all 256 table entries and their real-arithmetic composition with that
polynomial; the table checks run as exact rational kernel computation. The rounded
table/polynomial core, argument reduction and subnormal scaling are proved under
the nearest-rounding contracts, giving `|exp2(x) - 2^x| <= 2^x/10^12 + 2^-1075` on
the central region and a Haldane bound with no exp2 error premise. The connection
to Rust execution is tested bit for bit (`tests/exp2_model`) but not proved, so
the total accuracy guarantee is still conditional.

The [gradient/ceiling specification](https://github.com/ajdnik/deco-core/blob/main/verification/lean/GRADIENT_CEILING.md) adds
17 theorems for interpolation, blending, and constant-GF ceiling algebra. The
[oxygen specification](https://github.com/ajdnik/deco-core/blob/main/verification/lean/OXYGEN.md) adds eight theorems for
accumulation and CNS recovery. These real-number results do not yet establish
whole-model floating-point correctness or planner safety.
