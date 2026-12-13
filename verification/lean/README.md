# Mathematical and binary64 specifications

This standalone Lean 4 project covers compartment kinetics, binary64 rounding,
gradient factors, coefficient blending, oxygen clocks, rebreather loops and the
planner's stop search.
It has **122 kernel-checked public theorems** (16 kinetics, nine error-accounting,
11 binary64 contracts, six exp2-region accuracy theorems, seven polynomial
approximation certificates, 13 table/certificate/composition theorems, three
polynomial-evaluation rounding contracts, ten exp2 reduction/scaling and central
Haldane theorems, 17 gradient/ceiling theorems, eight oxygen-clock theorems, ten
on the CNS limit past its table, six on rebreather loops, and six on the stop
search). The specification does not claim that
the Rust floating-point implementation equals the real-number model.

## Build and audit

Install [elan](https://github.com/leanprover/elan), then from this directory:

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Algebra.Order.Floor.Ring Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Tactic.IntervalCases
lake build
python3 check_axioms.py
```

Lean and mathlib are pinned to v4.19.0; `lake-manifest.json` locks the dependency
commits. This deliberately uses a fixed release, not a floating latest version.
The independent `Mathematical specification` CI job runs the same build and audit.
The local build and audit passed; the hosted job has not yet been observed.
Warnings are errors. There are no `sorry` placeholders or custom axioms. The audit
requires every public theorem to depend only on `propext`, `Classical.choice`, and
`Quot.sound`, Lean's standard logical axioms used by mathlib's real analysis.

If the native cache executable fails with a macOS `__DATA_CONST` linker error,
after the failed attempt has built the cache modules, run the downloader through
Lean's interpreter:

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Algebra.Order.Floor.Ring Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Tactic.IntervalCases
```

The local run used that workaround. The workaround changes dependency download
execution, not proof checking. Compiled dependencies live in ignored `.lake/`.

## Definitions and assumptions

All quantities are real numbers: pressures in bar, times in minutes, and decay
rate `k` in inverse minutes. `decayRate h = log(2)/h` is positive for half-time
`h > 0`. Physical interpretation uses `k > 0` and nonnegative time.

For initial tissue tension `P`, inspired pressure `A`, and linear ramp rate `R`:

```text
H(P,A,k,t)   = A + (P-A) exp(-kt)
S(P,A,R,k,t) = A + R(t-1/k) - (A-P-R/k) exp(-kt)
Inspired pressure during the ramp: A + R t
```

`Kinetics.lean` is the authoritative specification. Rate `R` can be positive,
negative, or zero. The Schreiner ODE theorem requires `k ≠ 0`; the bound theorem
uses `k > 0`. Lean defines division by zero, but this totalization is not used to
justify physical behavior at zero decay rate.

## Proven properties

- Both expressions return the initial tension at time zero.
- Haldane preserves equilibrium and remains between initial and inspired tension
  for `k >= 0`, `t >= 0`.
- Both expressions satisfy `dP/dt = k (inspired(t) - P(t))` under their stated
  hypotheses. This proves the differential equation, not a separate uniqueness
  theorem.
- Schreiner at zero ramp rate equals Haldane.
- Positive half-times give positive decay rates; exactly one half-time gives the
  arithmetic midpoint between initial and inspired tensions.
- Splitting an exposure leaves the real result unchanged. For Schreiner, the
  second segment starts at inspired pressure `A + R t`, not the original `A`.
- Schreiner stays in any interval containing the initial tension and both ramp
  endpoints, for every `k > 0`, `t >= 0`, and either sign of `R`.

The general Schreiner bound uses a convex decomposition. For `x = kt > 0`,
`e = exp(-x)`, and `q = (1-e)/x`, the three weights are `e`, `q-e`, and `1-q`.
The proof establishes their nonnegativity and that they sum to one; the weighted
values are the initial tension, starting inspired pressure, and ending inspired
pressure. This is general real-number reasoning, not bounded enumeration.

## Conditional numerical error bound

[ROUNDING.md](ROUNDING.md) documents the nine new error-accounting theorems,
their explicit hypotheses, and the exact-rational numerical diagnostics.
[BINARY64.md](BINARY64.md) describes the 11 additional theorems deriving the
interpolation residuals and division budget from binary64 nearest-rounding
semantics, including subnormals. Encoding boundary checks compile with the default
target.
[EXP2.md](EXP2.md) adds explicit approximation-error budgets for the near-zero
and underflow regions and composes them with Haldane. It also documents a checked
real-polynomial approximation bound, all 256 table-entry bounds, and their
real-arithmetic composition using libm's exact binary64 literals. The rounded
table/polynomial core, argument reduction and scaling are proved under the
nearest-rounding contracts, closing the central region and its Haldane
composition. The formal Rust connection remains open (tested in `tests/exp2_model`).

[GRADIENT_CEILING.md](GRADIENT_CEILING.md) specifies GF interpolation, blended
coefficients, and the constant-GF ceiling inequality. Sliding-GF bisection and
floating-point coefficient blending remain open.

[LOOP.md](LOOP.md) specifies the inert gas a rebreather loop delivers and why a
loop depth change integrates exactly. [HOLD_SEARCH.md](HOLD_SEARCH.md)
specifies the arithmetic of the planner's stop search.
[OXYGEN.md](OXYGEN.md) specifies accumulation, the pressure threshold, CNS
recovery bounds, the 90-minute half-time and segment composition. Nonlinear libm
accuracy and floating-point refinement of these clocks remain open.

## Relationship to Rust

`haldane` corresponds algebraically to `tissue::haldane_tension`; the stable Rust
interpolation branches are algebraically equivalent over the reals. `schreiner`
uses the expression extracted into `tissue::schreiner_tension`. Rust's `LN_2`,
division, `exp`/`exp2`, pressure conversions, and all intermediate rounding are
not exact reals. No verified extraction or refinement link has been supplied.

The earlier symbolic Schreiner Kani timeouts remain unresolved. These Lean
proofs do not discharge them. The [conditional forward-error bound](ROUNDING.md) now separates arithmetic,
division, and libm errors. The binary64 semantic model now discharges the
interpolation residual hypotheses and supplies the division budget. Next
obligations are certified libm accuracy, a formal Rust/spec correspondence,
model-wide composition, oxygen/ceiling/GF
specifications, and (where needed) uniqueness and asymptotic convergence proofs.
