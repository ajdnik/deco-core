# Gradient factors and ceiling specifications

`DecoSpec/GradientCeiling.lean` adds 17 public real-number theorems. They specify
the implemented GF interpolation policy, tension-weighted coefficients, and the
algebra of a constant-GF ceiling. `DecoSpec/CeilingSearch.lean` (15 theorems)
covers the sliding-GF ceiling and the bisection that computes it, and
`DecoSpec/StopCeiling.lean` (10) shows waiting at a stop does not raise it.
`DecoSpec/Reference.lean` (5) covers the GF reference,
`DecoSpec/CeilingRounding.lean` (19) the ceiling under binary64 rounding,
`DecoSpec/BlendRounding.lean` (3) the coefficient blend, and
`DecoSpec/EndToEnd.lean` (6) the chain from a tissue update to the reported
ceiling. None of these assigns physiological meaning to a numerical bound.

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

## The ceiling under binary64 rounding

`DecoSpec/CeilingRounding.lean` (19 theorems) models `compartment_ceiling` as it
runs in f64: every subtraction, division, multiplication and addition in
`GradientFactors::at`, `math::lerp`, `m_value_internal` and `allowed_tension`,
and the bisection's `(lo + hi) / 2.0`, each rounded to nearest
(`RoundsNearestOn`, as in [BINARY64.md](BINARY64.md)). On the model's domain
(pressures and tensions up to 16 bar, a surface of at least half a bar,
`0 <= a <= 2`, `2/5 <= b <= 1`, `0 <= GF Low <= GF High <= 1`):

- The computed gradient factor is within `2^-37` of the real one
  (`fpGradientFactor_error`). Near the surface the span from reference to
  surface can be tiny, but there the subtractions are exact
  (`binary64_sterbenz`), so the division alone rounds; further down the span
  is over half a bar. Outside the sliding stretch the computed fraction clamps
  to exactly 0 or 1, as the real one does (`rnd_monotone`).
- The computed allowance is within `2^-31` bar of the real one at every
  pressure the bisection can evaluate (`fpAllowed_error`).
- Rounded midpoints stay inside the bracket, which narrows to
  `tension / 2^n + 2^-45` (`fpMidpoint_spec`, `fpBisect_invariant`).
- So rounding admits at most `2^-31` bar (under half a nanobar) of extra
  supersaturation: at the computed ceiling, and at every deeper pressure, the
  compartment's real allowance falls short of its tension by at most that
  (`fpCompartmentCeiling_spec`). If the reference covers the compartment with
  that much to spare, every pressure the real model allows with the same
  margin is within `tension / 2^30 + 2^-45` of the computed ceiling.

The blended `a` and `b` are taken as the values the blend computed here; the
blend's own rounding is covered below. A formal link between Rust's f64
operations and the rounding model is not; the binary64 work elsewhere in the
specification has the same boundary.

## The blend under rounding

`DecoSpec/BlendRounding.lean` (3 theorems) models `blend` in `src/tissue.rs`:
the rounded total, the rounded helium weight, and `math::lerp`.

- The rounded total of two nonnegative tensions has relative error at most
  `2^-52`, including when it is subnormal, where it is exact
  (`rnd_sum_relative`).
- The helium tension is a representable lower bound on that total, so the
  computed weight stays in `[0, 1]`, and the computed blend is within `2^-43`
  of the real `blendedCoefficient` (`fpBlend_error`). Pure-gas and empty
  compartments match exactly.
- When each tension moves by `δ` and both totals are at least `τ`, the real
  blend moves by at most `|aHe - aN| · 3δ/τ` (`blendedCoefficient_close`).

## From a tissue update to the reported ceiling

`DecoSpec/EndToEnd.lean` (6 theorems) chains the rounded Haldane update, the
rounded total and blend, and the rounded bisection, against the real model on
the real tensions with the real blend:

- If the computed tensions are within `δ` of the real ones, then at the
  ceiling the model computes, and at every deeper pressure up to 16 bar, the
  real allowance falls short of the real tension by at most `2^-30 + 4900 δ`
  bar (`fpCeiling_safe_of_close`).
- One rounded Haldane update of up to 10,000 minutes is within `10^-10` bar of
  the real one (`binary64_haldane_update_close`).
- So after one update at constant depth, the real model is short of its
  allowance by at most `5 · 10^-7` bar at and below the reported ceiling
  (`fpCeiling_after_update`): rounding never lets the model report a ceiling
  more than half a microbar of supersaturation too shallow.

Inputs: per-gas pressures up to 7.5 bar, a real total tension of at least a
quarter bar (true of any compartment that has breathed air), the published
coefficients (`a` in `[1/5, 9/5]`, `b` in `[21/50, 49/50]`; the tables span
`[0.2327, 1.7424]` and `[0.4245, 0.9653]`), and a reference covering the
computed state. Taken from Kani, as elsewhere: computed tensions are
nonnegative (the `containment_*` harnesses) and the computed decay is at most
one (`exp2_nonpositive_polynomial_range`). Inspired pressures are taken as
given, and the GF reference refresh itself is real-number arithmetic
(`Reference.lean`), not rounded.

## Remaining work

Rounding in the inspired-pressure computation and the reference refresh,
updates other than constant depth (Schreiner ramps, loops), and composing
updates over a whole dive. Oxygen accumulation (`powf`) and whole-model
preservation remain separate obligations.
