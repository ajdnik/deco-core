# Mathematical and fixed-point specifications

For a one-page summary of what is verified and on what it rests, see
[../OVERVIEW.md](../OVERVIEW.md).

This standalone Lean 4 project covers compartment kinetics, gradient
factors, coefficient blending, oxygen clocks, rebreather loops and the
planner's stop search.
It has **337 kernel-checked public theorems**; each topic's document below
lists its own. It specifies the model over the real numbers, and bounds how far
the library's fixed-point arithmetic is from it.

## Build and audit

Install [elan](https://github.com/leanprover/elan), then from this directory.
`cache-modules.txt` lists the mathlib modules to download; CI reads the same file.

```sh
lake exe cache get $(cat cache-modules.txt)
lake build
python3 check_axioms.py
```

Lean and mathlib are pinned to v4.36.0; `lake-manifest.json` locks the dependency
commits. This deliberately uses a fixed release, not a floating latest version.

Fixed-point proofs work with literal powers such as `2^64`, which Lean unfolds
deeper than its default limit allows; the files that need it raise `maxRecDepth`.
`lakefile.toml` turns off the `constructorNameAsVariable` linter, which fails on
those powers; it only checks variable names.

The independent `Mathematical specification` CI job runs the same build and audit.
The repository ruleset requires its `lean` job to pass before a merge to `main`.
Warnings are errors, so a `sorry` fails the build. There are no custom axioms.
`Audit.lean` walks the Lean environment and requires every theorem declared in a
`DecoSpec` module (public, private, and the lemmas Lean generates) to depend only
on `propext`, `Classical.choice`, and `Quot.sound`, Lean's standard logical axioms
used by mathlib's real analysis. Nothing is listed by hand, so a new theorem
cannot be left out. `check_axioms.py` runs it and checks the public count above.
Shared helper lemmas live in `DecoSpec/Basic.lean`.

If the native cache executable fails with a macOS `__DATA_CONST` linker error,
after the failed attempt has built the cache modules, run the downloader through
Lean's interpreter:

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get $(cat cache-modules.txt)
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

## The other documents

[FIXED.md](FIXED.md) models the library's integer arithmetic operation by
operation, from the 64-bit products to a dive given as a list of segments, and
bounds how far the reported ceiling can be from the real model's.

[GRADIENT_CEILING.md](GRADIENT_CEILING.md) specifies GF interpolation, blended
coefficients, the constant-GF ceiling inequality, the sliding-GF ceiling
bisection, the GF reference, and why waiting at a stop does not raise the ceiling.

[LOOP.md](LOOP.md) specifies the inert gas a rebreather loop delivers, its
continuity, and why a loop depth change integrates exactly.
[HOLD_SEARCH.md](HOLD_SEARCH.md) specifies the planner's stop search and proves
it finds the first clearing minute within a logarithmic number of trials, and
that the planner loop ends within a number of steps linear in the depth.
[OXYGEN.md](OXYGEN.md) specifies accumulation, the pressure threshold, CNS
recovery bounds, the 90-minute half-time and segment composition, and bounds both
fixed-point clocks over a dive.

## Relationship to Rust

The definitions in the `Fixed*` files are the Rust code's integer operations, in
the same order, over integers that do not wrap. For the arithmetic kernels, the
model's ceiling, the oxygen clocks, stays and moves on open circuit or a loop, and
the planner's stop search, [`../extracted`](../extracted/README.md) proves it about a translation of the
Rust source; for the rest the correspondence is by reading.
`../check_fixed_model.py` checks the
constants and the published coefficients against the Rust source, and the kernels'
definitions against the Rust test vectors; CI runs it with the proofs.

Next obligations are a proved Rust-to-Lean link and (where needed) uniqueness and
asymptotic convergence proofs.
