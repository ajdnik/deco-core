# Gradient factors and ceiling specifications

`DecoSpec/GradientCeiling.lean` adds 17 public real-number theorems. They specify
the implemented GF interpolation policy, tension-weighted coefficients, and the
algebra of a constant-GF ceiling. `DecoSpec/CeilingSearch.lean` (15 theorems)
covers the sliding-GF ceiling and the bisection that computes it, and
`DecoSpec/StopCeiling.lean` (10) shows waiting at a stop does not raise it.
`DecoSpec/Reference.lean` (5) covers the GF reference,
`DecoSpec/CeilingRounding.lean` (19) the ceiling under binary64 rounding,
`DecoSpec/BlendRounding.lean` (3) the coefficient blend,
`DecoSpec/EndToEnd.lean` (6) the chain from a tissue update to the reported
ceiling, and `DecoSpec/ReferenceRounding.lean` (3) and
`DecoSpec/DiveRounding.lean` (10) the reference refresh, inspired pressures and
a whole dive, `DecoSpec/SchreinerRounding.lean` (13) depth changes,
`DecoSpec/DiveModel.lean` (9) and `DecoSpec/DiveRun.lean` (4) a dive as a
list of segments, including rebreather loop holds and depth changes, with
`DecoSpec/LoopRamp.lean` (4), `DecoSpec/LoopIntegral.lean` (11) and
`DecoSpec/LoopLeg.lean` (28) for the loop's depth changes. None of these assigns physiological meaning to a numerical bound.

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

`DecoSpec/EndToEnd.lean` (10 theorems) chains the rounded Haldane update, the
rounded total and blend, and the rounded bisection, against the real model on
the real tensions with the real blend:

- If the computed tensions are within `δ` of the real ones, then at the
  ceiling the model computes, and at every deeper pressure up to 16 bar, the
  real allowance falls short of the real tension by at most `2^-30 + 140 δ`
  bar (`fpCeiling_safe_of_close`).
- One rounded Haldane update at constant depth, of any finite length, is
  within `1/(4·10^12)` bar of the real one (`binary64_haldane_update_close`).
  Most of that is the interpolation's own arithmetic; libm's exp2 contributes
  `2^-47` relative, and the rounded exponent `-t/h` moves the decay by at most
  `4 · 2^-53` however long the segment, because a long segment's large
  exponent error is matched by a correspondingly small decay
  (`division_decay_sharp`).
- So after one update, the real model is short of its allowance by at most
  `10^-9` bar at and below the reported ceiling
  (`fpCeiling_after_update`).

Inputs: per-gas pressures up to 7.5 bar, a real total tension of at least a
quarter bar (true of any compartment that has breathed air), the published
coefficients (`a` in `[1/5, 9/5]`, `b` in `[21/50, 49/50]`; the tables span
`[0.2327, 1.7424]` and `[0.4245, 0.9653]`), a compartment's helium and nitrogen
coefficients differing by at most `1/2` in `a` and `1/10` in `b` (every
published pair does: at most `0.4825` and `0.0808`;
`check_rounding_contracts.py` checks both against `src/tables.rs`), and a
reference covering the
computed state to within `2^-31` bar. Taken from Kani, as elsewhere: computed
tensions are nonnegative (the `containment_*` harnesses) and the computed decay
is at most one (`exp2_nonpositive_polynomial_range`).

## A whole dive

`DecoSpec/ReferenceRounding.lean` (3 theorems) and `DecoSpec/DiveRounding.lean`
(10) remove the remaining inputs taken as given and extend the bound from one
update to a dive of many:

- The GF reference refresh rounds its closed-form GF Low ceilings
  `(T - low·a) / (1 - low + low/b)`; each is within `2^-39` bar of the real one
  (`fpGfLowCeiling_error`). The denominator is at least one and the allowance
  at GF Low rises at most 3.5 times as fast as pressure, so the refreshed
  reference covers every compartment to within `2^-37` bar
  (`fpRefreshReference_covers`), inside the `2^-31` slack the rounded ceiling
  search tolerates.
- Ambient pressure from depth, the nitrogen fraction `1 - (o2 + he)` and the
  inspired pressure `fraction · (ambient - 0.0627)` are rounded too; the result
  is within `2^-41` bar of the real one, including the error in the binary64
  value of 0.0627 (`fpInspired_error`).
- A Haldane update is a weighted average of the starting tension and the
  inspired pressure, so it never amplifies a difference in either
  (`haldane_close`). Each rounded update adds at most `1/(4·10^12)` bar, so
  after `N` segments the computed tension is within `2^-41 + N/(4·10^12)` of
  the real one (`tension_error_accumulates`).
- So for a dive of `N ≤ 3·10^6` constant-depth segments of any length, at the
  ceiling the model reports and at every deeper pressure up to 16 bar, the real
  model on the real tensions is short of its allowance by at most
  `2^-30 + 140 (2^-41 + N/(4·10^12))` bar (`fpDive_ceiling`), with the
  reference the model refreshes in f64. That is under `4·10^-8` bar for a
  planned dive of a thousand segments (`dive_error_budget`) and two microbar
  for ten hours sampled every second (`dive_error_budget_per_second`).

The error grows with the number of segments, not their length: each rounded
update adds its own small error. The `140` is the allowance's sensitivity to
`b` (at most `16/(2/5)^2 = 100` up to 16 bar) times the blend's sensitivity to
tensions (at most `1/10 · 3/(6/25)` per unit of tension error), plus the
smaller terms for `a` and the total; it is a worst case over pressures up to
16 bar. Taken from
Kani, as before: computed tensions stay in `[0, 7.5]` and each computed decay is
at most one.

## Depth changes

`DecoSpec/SchreinerRounding.lean` (13 theorems) covers transits. The Schreiner
kernel computes its decay as `exp2(-t/h)`, as the Haldane kernel does, so the
same exp2 certificate covers both (`binary64_decay_error`).

- The rounded kernel, `A + R(t - 1/k) - (A - P - R/k) e` with `k = LN_2 / h`,
  is within `(16 + 2W) δe + (W + 16)/2^45` bar of the real Schreiner solution,
  where `W ≥ |R| h` and `δe` is the decay's error (`fpSchreiner_error`). The
  expression cancels terms of size `|R|/k`, so the bound grows with the ramp's
  steepness: it is stated, not hidden. Rust's `LN_2` is libm's `exp2P1`, whose
  distance from `ln 2` is already certified. With the exp2 decay, one transit
  is within `(W + 16)/2^44` bar (`binary64_schreiner_update_close`).
- The rounded rate `fraction · (end - start) / t` is off by at most `2^-40 / t`;
  the water vapour subtracted from both ends cancels exactly (`fpRate_error`).
- A real transit is `A (1 - E) + P E + R (t - (1 - E)/k)`, and the rate's
  coefficient lies in `[0, t]`. So it never amplifies a difference in its
  starting tension or inspired pressure, and a rate error costs at most the
  duration times it (`schreiner_close`).
- Each kind of segment therefore moves the difference between computed and real
  tensions by at most the larger of it and the inspired pressure's `2^-41`,
  plus its own budget: `1/(4·10^12)` for a constant-depth segment
  (`constant_step_close`) and `(W + 16)/2^44 + 2^-40` for a transit
  (`transit_step_close`), which is at most `1/(8·10^9)` bar for ramps up to
  3 bar a minute (`transit_budget`).
- For a dive of both kinds of segment whose budgets sum to at most
  `δ - 2^-41 ≤ 2^-20`, at the ceiling the model reports, and at every deeper
  pressure up to 16 bar, the real model is short of its allowance by at most
  `2^-30 + 140 δ` bar (`fpDive_ceiling_steps`). A thousand constant-depth
  segments and a hundred transits come to about `2·10^-6` bar.

Transits are at least `2^-40` minutes long and at most `2^40`. As a transit's
duration approaches zero for a fixed pressure change its rate, and with it the
bound, grows without limit; the model keeps such transits finite but they are
not covered here. Rebreather loop legs use the same kernel on an equivalent gas
built from the setpoint; they are covered as segments below.

## A dive as a list of segments

`DecoSpec/DiveModel.lean` and `DecoSpec/DiveRun.lean` state the dive the way the
library's API takes it: a list of segments, each a stay at a depth, a move between two
depths, or a hold or depth change on a rebreather loop, on a gas, for a
duration. The real
model and the model as Rust computes it are both folds over the list, path for
path, including the stay path a move takes when its two computed ambient
pressures coincide. libm's exp2 is a function meeting the certificate and
Kani's upper bound of one.

- One segment of any kind returns a binary64 value, moves the difference
  between computed and real tensions by at most the larger of it and `2^-41`
  plus the segment's budget, and keeps the real tension in `[0, 7.4]`
  (`step_close`). The budgets are `1/(4·10^12)` bar for a stay,
  `(W0 + 656)/2^44 + 2^-40` for a move no steeper than `W0`,
  `1/(4·10^12) + 2^-37` for a loop hold, and
  `3 ((W0 + 5137)/2^44 + 2^-37 + 25·2^-47) + 2^-40 + 2^-37` for a loop depth
  change. `W0` is at most `2^20 - 8192`, and the incoming difference at most
  `1/40` bar.
- By induction over the list, the computed tensions are binary64 values in
  `[0, 7.5]` and within `2^-41 + Σ budget` of the real ones (`run_close`).
- So for both inert gases of a compartment, at the ceiling the model reports
  after the dive, and at every deeper pressure up to 16 bar, the real model is
  short of its allowance by at most `2^-30 + 140 (2^-41 + Σ budget)` bar
  (`fpDive_model_ceiling`).

What this derives that `fpDive_ceiling_steps` assumed: the per-segment error
inequality, that each computed tension is a binary64 value, and its range.
What it still assumes about the computed run is that the model accepted every
update (`AcceptedRun`): the model's validation rejects any update that would
leave a negative tension.

A loop hold breathes oxygen, the plain diluent, or the diluent's inert gas in
its own proportions at the ambient pressure less the setpoint. The computed
regime agrees with the real one, and the computed inspired pressure is within
`2^-37` bar of the real one (`loop_inspired_close`), for setpoints of 0.1 to 3
bar and diluents of at most half oxygen with either 5% or more oxygen or none,
at any depth. Within about `5·2^-47` bar of a boundary where the loop changes
character, rounding can pick the regime on the other side. The regimes meet
continuously at each boundary, with slopes of at most one, so the formula of a
regime taken up to `ε` bar outside its range is within `ε` bar of the real
inspired pressure (`loop_regime_gap`). Just past the shallow boundary the
computed driving pressure stays at least the computed water vapour, because the
computed ambient is a binary64 value past the rounded boundary
(`fpInspired_error_near`).

### Depth changes on the loop

A depth change on the loop is modelled as `ramp_loop_unchecked` runs it: a hold
when the computed span is zero, otherwise cut at every computed boundary
strictly inside the leg (`fpLoopRamp`), each piece running at the leg's pace as
a transit on the equivalent gas at the regime of its rounded midpoint
(`fpLoopPiece`). The real leg breathes the loop's inspired pressure along the
linear depth change, the exact solution of the tissue equation
`P(T) = x e^(-kT) + ∫ k e^(-k(T-s)) I(s) ds` (`tensionRun`), which is
continuous across the boundaries. No cutting is assumed of it.

`DecoSpec/LoopIntegral.lean` states that solution: for a linear input it is the
Schreiner equation (`tensionRun_linear`); a run splits at any time
(`tensionRun_split`); two runs whose inputs stay within `ε` end within the
larger of `ε` and their starting difference (`tensionRun_close`); and a run
whose input is affine between two breakpoints, played `c` times as slowly, ends
within `30 M |c - 1|` of the original (`tensionRun_rescale`).

`DecoSpec/LoopLeg.lean` bounds the computed leg against the real one, for legs
whose ends are each at least `2^-30` bar from both boundaries (`LoopClear`),
spanning at least `2^-16` bar at no more than 128 bar a minute, for at most
`2^38` minutes, crossing boundaries or not (`loopLeg_close`):

- Rust's walk over the boundaries is the chain of pieces through the
  boundaries ahead (`loopRamp_fold`), and every pair of consecutive breakpoints
  is at least `2^-31` bar apart with no computed boundary between them
  (`chain_legPair`).
- On a piece, the regime taken at the rounded midpoint is a regime whose range
  each point of the piece is within `9·2^-47` bar of (`piece_regime_slack`,
  `loop_drive_any`), so its line is within that of the real inspired pressure
  (`piece_form`). The real inspired pressure is a minimum and maximum of lines
  (`realLoopAt_eq_minmax`), so it rises with the ambient pressure no faster than
  it (`realLoopAt_mono_lip`).
- Each piece's rounded transit is within `(W + 5136)/2^44 + 2^-37` of the real
  Schreiner update on its line, even when its driving pressure starts just
  below water vapour on a computed boundary (`loopPiece_close`).
- The pieces' durations sum to the pace times the distance to within `2^-50`
  (`chainDur_close`), so a computed point is within `16·2^-47` bar of where the
  real leg is at the same time on the computed clock (`leg_position`). Each
  piece then adds at most `(W0 + 5137)/2^44 + 2^-37 + 25·2^-47`
  (`loopChain_step`, `loopChain_close`).
- The computed clock runs within `2^-48` of the real one; the real inspired
  pressure is affine between the times the real leg crosses the boundaries
  (`realLeg_rescale`), which costs at most `2^-40`.

## Remaining work

Rebreather loop legs whose ends lie within `2^-30` bar of a boundary where the
loop changes character, or faster than 128 bar a minute: there a computed piece
can be too short or too quick for the rate's rounding analysis.
Oxygen accumulation (`powf`) remains a separate obligation.
