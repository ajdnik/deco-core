# Gradient factors and ceiling specifications

`DecoSpec/GradientCeiling.lean` adds 17 public real-number theorems. They specify
the implemented GF interpolation policy, tension-weighted coefficients, and the
algebra of a constant-GF ceiling. `DecoSpec/CeilingSearch.lean` (15 theorems)
covers the sliding-GF ceiling and the bisection that computes it, and
`DecoSpec/StopCeiling.lean` (10) shows waiting at a stop does not raise it. None
of these covers floating-point rounding or assigns physiological meaning to a
numerical bound.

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

## The sliding-GF ceiling search

`compartment_ceiling` in `src/model.rs` bisects `[0, tension]` thirty times for
the lowest pressure at which the compartment is within its allowance, with the
gradient factor sliding from GF Low at the reference to GF High at the surface
(`slidingAllowed`). Over the reals:

- The allowance is **not** monotone in pressure in general
  (`slidingAllowed_not_monotone`). With a shallow reference and a wide GF
  spread, a stop just below the surface can allow less than the surface.
- On the sliding stretch it is a downward-curving quadratic
  (`slidingAllowed_chord`): it lies above the chord between any two points.
- The planner keeps the reference at or below every compartment's GF Low
  ceiling (`refresh_gradient_reference`), so the reference pressure itself is
  within the allowance (`reference_covers`). With that and the curvature, the
  safe pressures are upward closed (`slidingAllowed_upward_closed`):
  everything deeper than a safe pressure is safe, so "the ceiling" is well
  defined. This needs `0 <= GF Low <= GF High <= 1` and `0 < b <= 1`.
- The bisection keeps a safe upper end and an unsafe (or zero) lower end, and
  halves the bracket each step (`ceilingBisect_spec`). So the computed ceiling
  is safe, everything deeper is safe, and no safe pressure from zero up is more
  than `tension / 2^30` shallower: under a nanobar
  (`compartmentCeiling_spec`). The starting upper end, the tension itself, is
  safe whenever `a >= 0` (`slidingAllowed_at_tension`).

`DecoSpec/Reference.lean` (5 theorems) models `refresh_gradient_reference`
step by step and proves the covering condition holds after every refresh,
whatever the reference was before (`refreshReference_covers`): the reference
is either cleared, at least the deepest GF Low ceiling, or left at a pressure
past the surface that already is. It also proves the reference only deepens or
clears (`refreshReference_deepens`, the Rust `debug_assert`). So the ceiling
guarantees hold for every compartment ceiling the model computes after an
update (`refreshed_compartmentCeiling_spec`). A reference restored from a
snapshot is taken as given until the next update refreshes it.

## Waiting at a stop

`DecoSpec/StopCeiling.lean` proves the property the stop search assumes
(see [HOLD_SEARCH.md](HOLD_SEARCH.md)), in the case where it holds:

- An off-gassing compartment's tension only falls (`haldane_antitone_offgas`).
- A lower tension never raises the computed ceiling by more than the
  resolution (`compartmentCeiling_settles`).
- Clearing the reference, which the model does once the diver could surface,
  never raises it by more than the resolution either (`clearedReference_lenient`).
- So with every compartment off-gassing or at equilibrium, coefficients fixed
  and the reference unchanged or cleared, the model's ceiling at any later time
  of a stop is at most its earlier value plus `M / 2^30` for tensions up to `M`
  (`stopCeiling_settles`). A stop clear by more than that stays clear
  (`stop_stays_clear`).

Not covered: compartments still taking on gas, and mixes whose
helium/nitrogen proportions in the tissue shift during the stop, which moves
the blended `a` and `b`. Empirically neither seems to matter. A sweep of 7,866
stops (trimix bottom mixes from 21/35 to 10/70, 40 to 90 m, 10 to 45 minutes,
with and without decompression gases, four GF settings, holding minute by
minute) never saw the ceiling rise during a hold, including the 6,917 stops
where some compartment was still on-gassing. That is test evidence, not a
proof. `tests/it/stop_ceiling.rs` keeps a smaller version of that sweep, on air,
nitrox and trimix, as a regression test: it fails if the ceiling ever rises
during a hold by more than the bisection resolution the proof allows.

## Remaining work

Floating-point refinement of the ceiling bisection and of the blend, covering
tiny and extreme gas tensions. Oxygen accumulation/recovery and whole-model
preservation remain separate obligations.
