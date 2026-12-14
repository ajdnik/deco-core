# Conditional Haldane forward-error bound

`DecoSpec/Rounding.lean` adds nine checked theorems connecting an explicit
operation-residual model to the real Haldane equation in `Kinetics.lean`.
This is a **conditional mathematical bound**, not an unconditional accuracy
guarantee for the Rust library. [BINARY64.md](BINARY64.md) now supplies checked
nearest-rounding contracts that discharge its interpolation residual assumptions
and instantiate its division budget at the semantic-model level.

## Result

For initial/inspired tensions in [0,16] bar, let:

- `argument` be the computed value of `-duration / half_time`;
- `computed` be the decay value returned by `libm::exp2(argument)`;
- `divError` bound the absolute difference between `argument` and the real quotient;
- `libError` bound the absolute difference between `computed` and
  `exp(argument * log(2))`;
- each interpolation operation's absolute residual be at most `2^-48`.

Provided `argument <= 0`, `computed` is in [0,1], duration is nonnegative, and
half-time is positive, `haldane_forward_error` establishes:

```text
|modeled rounded output - real Haldane output|
    <= 16 * (libError + log(2) * divError) + 10^-13 bar
```

Inputs are interpreted as their exact real values; sensor error and input
quantization relative to some external physical measurement are not included.
The constant 16 comes from the maximum endpoint tension difference. It is a
proof-domain bound, not an operating recommendation.

## Operation-level model

`roundedInterpolation` follows the branch on the computed decay `d` used in Rust.
Residuals are signed; hypotheses bound their absolute values. All terms below
are exact reals, and inputs are numerically expressed in bar:

```text
d <= 0.5:
    inspired + ((initial - inspired + es) * d + em) + ea

d > 0.5:
    initial + ((inspired - initial + es) * (1 - d + ec) + em) + ea
```

`es` is the subtraction residual, `ec` the complement residual (unused in the
lower branch), `em` the multiplication residual, and `ea` the final addition
residual. The complement residual is retained explicitly; the proof does not
assume a separate exact-subtraction theorem.

For arbitrary nonnegative arithmetic budget `eps` and decay error `delta`, the
branch bounds are:

```text
lower: 16 * delta + (5/2) * eps
upper: 16 * delta + (37/2) * eps + eps^2
```

The upper expression bounds both branches. Substituting `eps = 2^-48` makes its
arithmetic contribution less than `10^-13`; that rational inequality is checked
by Lean. **The substitution is conditional on the residual hypotheses.**
The new `Binary64.lean` theorems discharge these residual hypotheses from
finite binary64 nearest-rounding semantics. The formal correspondence to actual
Rust execution remains open; see [BINARY64.md](BINARY64.md).

`nonpositive_exp_lipschitz` proves that real exp is 1-Lipschitz on nonpositive
arguments. Consequently, the base-two exponential's argument error contributes
at most `log(2) * divError`. A triangle inequality then adds `libError`. This
step does not assume libm is correctly rounded.

## What is checked, and what remains

Checked by Lean:

- Exact sensitivity to a change in decay factor.
- Both branch error decompositions and their combined bound.
- Connection to the real Haldane specification.
- The numeric arithmetic-budget inequality.
- Nonpositive-exp sensitivity and separation of division/libm error sources.

Existing Kani proofs establish range properties for production inputs, including
finite nonpositive exponents and decay in [0,1]. Those are useful premises, but
range preservation alone gives no small `libError`.

Still required for an unconditional Rust accuracy theorem:

1. A formal correspondence between Rust binary64 execution and the new finite-value
   nearest-rounding semantics. Field decoding and universal arithmetic residual
   bounds, including subnormals, are now proved in Lean; compiler execution is not.
2. A certified error bound for the pinned libm exp2 implementation and target.
   This is now proved under the nearest-rounding model for every finite,
   nonpositive argument; see [EXP2.md](EXP2.md).
3. Composition with the actual Rust kernel. Semantic-model composition is now
   checked by `binary64_haldane_forward_error`.

Explicit libm error budgets for the near-zero, central table/polynomial and
underflow regions are proved in [EXP2.md](EXP2.md), and joined into one bound by
`binary64_haldane_error`.
Do not treat the `10^-13` arithmetic term as a bound on total library error.

## Exact-rational diagnostics

From the repository root:

```sh
python3 verification/check_rounding_contracts.py
```

The deterministic checker uses Python binary64 operations and exact rational
references for every intermediate result. It checks 9,488 interpolation cases
(including signed zeros, subnormals, extreme endpoint differences, and values
next to the branch boundary), plus 8,512 division cases using all published
half-times. The division check uses the standard round-to-nearest budget
`2^-53 * |exact quotient| + 2^-1075`, now proved under the nearest-rounding
contract in `Binary64.lean`.

All sampled checks passed. They are numerical diagnostics for the hypotheses,
not universal proofs, direct Rust execution tests, or libm error measurements.
CI runs them alongside the Lean build and axiom audit.
