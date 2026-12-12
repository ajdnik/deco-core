# Gradient factors and ceiling specifications

`DecoSpec/GradientCeiling.lean` adds 17 public real-number theorems. They specify
the implemented GF interpolation policy, tension-weighted coefficients, and the
algebra of a constant-GF ceiling. They do not prove the floating-point bisection
search correct or assign physiological meaning to a numerical bound.

## Gradient factors

`gradientFactor` uses the real expression

```text
low + (high - low) * clamp((first - pressure) / (first - surface), 0, 1)
```

when `first > surface`, and returns `high` otherwise. Theorems prove:

- The clamp lies in `[0,1]`.
- The result lies between the two GF endpoints, even when `low > high`.
- Surface and first-stop endpoints are exact for a positive span.
- A zero or reversed reference span returns `high`.
- When `low <= high`, increasing ambient pressure cannot increase the GF.

The Rust implementation now uses the same stable `math::lerp` as Haldane
(`lerp(low, high, fraction)` for GF, `lerp(inspired, initial, decay)` for Haldane).
The branch arithmetic for Haldane is unchanged. This corrects cancellation in
the old GF expression: `low = 1`, `high = f64::from_bits(1)` previously returned
zero at the surface. Both an unrestricted GF endpoint Kani harness and a concrete
regression test failed before the change; the regression and endpoint proof pass
with the shared helper. Equality is numerical; these are not signed-zero
bit-preservation guarantees.

Three unstubbed GF harnesses separately check all finite GF endpoint values in
`[0,1]` at fixed reference pressures, the full finite nonnegative pressure domain
for GF 0/1 normalization, and the zero/reversed-span fallback. The normalization
proof includes overflowing quotients that are clamped to an endpoint. The four
existing interpolation partitions now directly verify the shared helper over
endpoints in `[0,16]`, encompassing GF endpoints.

`math::lerp` now carries a Kani function contract (finite endpoints in `[0,16]`,
weight in `[0,1]` implies a finite result between the endpoints, exact at weights
0 and 1). Four `proof_for_contract` partitions (endpoint order by weight half)
jointly prove it. `gradient_factor_is_contained` then uses `stub_verified(lerp)`
to check, for every accepted GF pair and every finite nonnegative pressure, first
stop and surface, that `GradientFactors::at` is finite and between GF low and high.
Kani checks the contract precondition at the call site, so this also proves the
clamped fraction is a valid weight. The composition is mechanical, not prose.

## Blending and constant-GF ceilings

The blend specification follows the production zero-total fallback. For
nonnegative nitrogen and helium tensions, the result lies between the two
coefficients. In particular, positive gas-specific `b` coefficients produce a
positive blended `b` in real arithmetic.

With `allowed(P) = P + gf * (a + P/b - P)`, the slope is
`D = 1 - gf + gf/b`. For `b > 0` and `gf` in `[0,1]`, Lean proves `D > 0` and

```text
(tension - gf*a)/D <= P    iff    tension <= allowed(P).
```

With the published `b <= 1` the slope is in fact at least one
(`ceilingSlope_ge_one`), so the implementation's near-zero denominator guard
is unreachable in exact arithmetic and kept only as a defensive check.

Allowed tension is monotone in ambient pressure under those conditions. It is
monotone in GF when the raw allowance `a + P/b - P` is nonnegative; that
precondition is explicit rather than assumed for arbitrary real inputs.

The normalized blend identity and both pure-gas identities are also checked in
Lean. The implementation normalizes the helium weight before calling the shared
interpolation helper, and returns the original coefficient directly for pure-gas
states. This avoids underflow of coefficient/tension products and overflow of
their sum. Regression tests cover the least subnormal, smallest normal, ordinary
and largest finite pure-gas tensions, plus subnormal and maximum-total mixtures.

Three additional unstubbed Kani harnesses check exact pure-gas results for every
positive finite tension, bounded normalization for every finite nonnegative gas
pair with finite total, and the published coefficient domains (`a` in `(0,2]`,
`b` in `[0.4,1]`). General interpolation containment is independently proved by
the existing four partitions. `blend_is_contained` composes the verified `lerp`
contract with the actual blend for arbitrary finite nonnegative tensions and
coefficients in `[0,16]`; the call-site precondition proves the normalized helium
weight lies in `[0,1]`. This is a containment contract, not yet a Rust-to-real
error bound.

## Remaining work

The constant-GF theorem holds `gf` fixed. The production ascent ceiling can use
a pressure-dependent GF and a bounded bisection search; it needs separate
root/bracket invariants, floating-point error analysis, and conservative rounding
arguments. The blend range theorem likewise needs a floating-point refinement
covering tiny and extreme gas tensions. Oxygen accumulation/recovery and
whole-model preservation remain separate obligations.
