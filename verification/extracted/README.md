# The Rust code, translated to Lean

[hax](https://github.com/pereq-dev/hax) translates `src/` to Lean, using
[Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas). This package holds the result
and links it to the definitions in [`../lean`](../lean), which the error bounds
are proved about. [DEFINITIONS.md](DEFINITIONS.md) shows each definition beside
the Rust code it stands for, for review.

## What is linked

Each theorem says that the translated function returns without a panic for every
input the table does not exclude, and that its result is the one the definition
gives.

| Rust | Definition in `DecoSpec` | Theorem |
| --- | --- | --- |
| `mul_wide` | The two words of the exact product | `mul_wide_spec` |
| `mul_fraction` | `mulFraction` | `mul_fraction_spec` |
| `scale` | `scaleFx` | `scale_spec` |
| `divide_wide` | `divideWide` | `divide_wide_spec` |
| `divide_mixed` | `divideMixed` | `divide_mixed_spec` |
| `share` | `shareFx` | `share_spec` |
| `portion` | `portionFx`, for a share of at most one | `portion_spec` |
| `to_share` | `toShare` | `to_share_spec` |
| `divide_by_share` | `divideByShare`, held at `i64::MAX` | `divide_by_share_spec` |
| `decay_series` | `decaySeries` | `decay_series_spec` |
| `uptake` | `uptakeFx` | `uptake_spec` |
| `HalfTime::uptake` | `uptakeOf` | `half_time_uptake_spec` |
| `ramp_series` | `rampSeries` | `ramp_series_spec` |
| `HalfTime::ramp_uptake` | `rampOf` | `half_time_ramp_uptake_spec` |
| `log2` | `log2Fx`, and `None` for zero | `log2_spec` |
| `exp2` | `exp2Fx` | `exp2_spec` |
| `haldane_tension` | `fxStep`, with the pressure held, for a duration above zero | `haldane_spec` |
| `schreiner_tension` | `fxStep`, for a duration above zero | `schreiner_spec` |
| `load_all` | `fxStep` in each compartment | `load_all_spec` |
| `inspired` | `inspiredFx`, for each inert gas | `inspired_spec` |
| `Variant::nitrogen`, `Variant::helium` | The published figures, to the nearest step | `nitrogen_spec`, `helium_spec` |
| `Tissues::constant_depth_unchecked` | `fxStep` in all 32 tensions | `constant_depth_spec` |
| `Tissues::transit_unchecked` | `fxStep` in all 32 tensions | `transit_spec` |
| `blend` | `blendFx` | `blend_spec` |
| `blended_a_internal`, `blended_b_internal` | `blendFx` of the published figures | `blended_a_spec`, `blended_b_spec` |
| `tension_internal` | The two tensions added | `tension_spec` |
| `steps_down`, `steps_up` | `fineDown`, `fineUp` | `steps_down_spec`, `steps_up_spec` |
| `FactorLine::new`, then `FactorLine::at` | `factorFx` | `factor_line_new_spec`, `factor_line_at_spec` |
| `compartment_ceiling` | `ceilingFx` | `compartment_ceiling_spec` |
| `quotient` | `quotientFx`, for a divisor above zero | `quotient_spec` |
| `mul_shift` | The product over `2^32`, to the nearest step, for a shift of 32 and a product under `2^63` | `mul_shift_spec` |
| `cns_limit_minutes` | `limitFx cnsNodes`, from half a bar | `cns_limit_minutes_spec` |
| `cns_clock_limit_minutes` | `cnsClockLimitFx`, from half a bar | `cns_clock_limit_spec` |
| `otu_dose` | `otuDoseFx`, for a pressure above zero | `otu_dose_spec` |
| `OxygenExposure::decay_cns_unchecked` | `cnsRecoveryFx` | `decay_cns_spec` |
| `OxygenExposure::expose_unchecked` | `cnsStepFx` and `otuStepFx` | `expose_spec` |
| `OxygenExposure::accumulate` | The same without recovery; a negative input is refused and changes nothing | `accumulate_spec` |
| `Environment::ambient_at` | `ambientFx`, held at `i64::MAX`, for a depth not above the surface | `ambient_at_spec` |
| `owes_at_surface` | Some tension is over `surfaceAllowedFx` | `owes_spec` |
| `refresh_gradient_reference` | `refreshFx` | `refresh_spec` |
| `DecoModel::ceiling_pressure` | The highest `ceilingFx` of the 16 compartments | `ceiling_spec` |
| `charge_slices` | `cnsStepFx` and `otuStepFx` over `sliceExposures` | `charge_slices_spec` |
| `DecoModel::validate` | Passes exactly when no tension or clock is below zero and no compartment is over 16 bar | `validate_spec` |
| `DecoModel::record` | `segmentFx` and `segmentExposures` of a stay | `record_spec` |
| `DecoModel::record_transit` | `segmentFx` and `segmentExposures` of a move, for a duration up to `2^50` ms | `record_transit_spec` |
| `DecoModel::record_pressure`, `record_transit_pressure` | `fxStep`, and for the second `sliceExposures`, for a duration up to `2^50` ms | `record_pressure_spec`, `record_transit_pressure_spec` |
| `DecoModel::surface_interval`, `surface_interval_on`, `surface_interval_at` | `Rested`: a stay at one pressure, then no gradient reference | `surface_interval_spec`, `surface_interval_on_spec`, `surface_interval_at_spec` |
| `Fraction::from_ppm`, `from_permille`, `from_percent`, `from_bits` | `ShareValid`: at most one | `from_ppm_valid`, `from_permille_valid`, `from_percent_valid`, `from_bits_valid` |
| `Gas::new`, `Gas::from_percent`, and the named gases | `GasValid`, or an error | `gas_new_spec`, `gas_from_percent_valid`, `air_spec`, `named_gases_valid` |
| `GradientFactors::new`, `from_percent`, and the named pairs | `FactorsValid`, or an error above 100% | `factors_new_valid`, `factors_from_percent_valid`, `named_factors_valid` |
| `Rebreather::new`, `set_setpoint` | `LoopValid`, or an error | `rebreather_new_spec`, `set_setpoint_spec` |
| `Environment::new` | Passes exactly for `SiteValid` sites | `environment_new_spec` |
| `Environment::fresh_at_altitude`, and the named sites | `SiteValid`; the first may return an error | `fresh_at_altitude_spec`, `named_sites_valid` |
| `DecoModel::new`, `arrived_from` | `ModelBuilt`; the second may return an error | `model_new_spec`, `arrived_from_spec` |
| `DecoModel::set_environment` | `ModelBuilt` at the new site, with the same tissues and clocks, and never an error | `set_environment_spec` |
| `DecoModel::restore` | Passes exactly for a version 2 snapshot of a `ModelBuilt` model | `restore_spec` |
| `DecoModel::snapshot`, then `restore` | The same model | `restore_snapshot` |
| `DecoModel::set_gradient_factors`, `reset_otu`, `reset_gradient_reference` | `ModelBuilt` | `set_gradient_factors_built`, `reset_otu_built`, `reset_gradient_reference_built` |
| `Rebreather::drive_at` | `loopDrive`, for each inert gas, up to 16 bar | `drive_spec` |
| `Rebreather::loop_ppo2` | `loopPpo2Fx` | `loop_ppo2_spec` |
| `leg_pressure_at` | `legPressure` | `leg_pressure_spec` |
| `leg_time_at`, then `max` | `cutTime`, for a duration up to `2^50` ms | `leg_time_spec` |
| `hold_loop_unchecked` | `loopHold` | `loop_hold_spec` |
| `loop_piece_unchecked` | `loopPiece` | `loop_piece_spec` |
| `ramp_loop_unchecked` | `loopRamp` and `loopLegExposures` | `loop_ramp_spec` |
| `DecoModel::record_loop`, `record_loop_pressure` | `segmentFx` and `segmentExposures` of a stay on the loop | `record_loop_spec`, `record_loop_pressure_spec` |
| `DecoModel::record_loop_transit`, `record_loop_transit_pressure` | `segmentFx` and `segmentExposures` of a move on the loop, for a duration up to `2^50` ms | `record_loop_transit_spec`, `record_loop_transit_pressure_spec` |
| `DecoModel::ceiling` | `ceilingOf`: the ceiling pressure's depth, rounded to the deeper side | `ceiling_depth_spec`, `ceilingOf_safe` |
| `Rebreather::loop_gas` | `loopGasFx`, for a pressure the model accepts | `loop_gas_spec` |
| `next_trial` | `nextTrial` | `next_trial_spec` |
| `HoldSearch::advance` | `HoldSearch.advance` | `advance_spec` |
| `DecoModel::record_stop`, `record_on` | `segmentFx` and `segmentExposures` over `stopSegments` | `record_on_spec` |
| `DecoModel::ceiling_after_on` | `ceilingOf` after those segments | `ceiling_after_on_spec` |
| `AscentPlanner::settle` | `Settled` | `settle_spec` |
| `AscentPlanner::try_hold` | `Tried`: one `HoldSearch.advance` | `try_hold_spec` |
| `next_stop_depth`, `stop_depth_above` | `nextStopFx`, the multiple of the interval below or above | `next_stop_depth_spec`, `stop_depth_above_spec` |
| `next_target`, `next_up` | `targetFx`, `nextUpFx` | `next_target_spec`, `next_up_spec` |
| `time_for` | `timeForFx`, for up to 17 km | `time_for_spec` |
| `AscentConfig::ascent_rate_at`, `setpoint_at` | `rateAt`, `setpointAt` | `ascent_rate_at_spec`, `setpoint_at_spec` |
| `Gas::max_operating_depth` | `operatingDepthFx`, and `None` without oxygen | `operating_depth_spec` |
| `usable_gas`, `travel_gas` | `chooseFx`: the richest gas that may be breathed over the range, or why there is none | `usable_gas_spec`, `travel_gas_spec`, `bestGas_spec` |
| `breaks_at` | `breakGasFx`: the leanest gas for a break | `breaks_at_spec` |
| `leg_end` | `legEndFx`: the first depth on the way up where the gas or the rate changes | `leg_end_spec`, `lastBefore_spec` |
| `plan_leg` | `LegPlanned` | `plan_leg_spec` |
| `AscentPlanner::travel` | `Travelled` | `travel_spec` |
| `AscentPlanner::travel_loop` | `LoopTravelled` | `travel_loop_spec` |
| `AscentPlanner::step`, `LoopAscentPlanner::step` | `StepTaken` | `step_spec`, `loop_step_spec` |
| `AscentConfig::validate` | Passes exactly for `ConfigAccepted` settings | `validate_config_spec` |
| `return_to_ceiling` | `Returned` | `return_to_ceiling_spec` |
| `check_loop_oxygen` | `LoopBreathable` at the start and at each change of setpoint above it | `check_loop_oxygen_spec` |
| `DecoModel::ascent_planner` | `Started`, or an error | `ascent_planner_spec` |
| `DecoModel::loop_ascent_planner` | `LoopStarted`, or an error | `loop_ascent_planner_spec` |
| `write_stop`, `written_prefix`, `spend_iteration` | One stop written, the stops written so far, and one unit of the budget | `write_stop_spec`, `written_prefix_spec`, `spend_iteration_eq` |
| `AscentPlanner::run` | `Plans` and `Reported`: the plan the calls of `step` give | `run_spec` |
| `DecoModel::plan_ascent` | The same, from `ascent_planner` | `plan_ascent_spec` |
| `DecoModel::plan_loop_ascent` | The same, from `loop_ascent_planner` | `plan_loop_ascent_spec` |
| Calling `step` again and again | `EndsWithin`: over within `callsNeeded` calls | `ascent_planner_ends`, `loop_ascent_planner_ends` |
| `max_iterations` of `callsNeeded` or more | Never runs out | `plan_ascent_ends`, `plan_loop_ascent_ends` |
| `sample_time` | Within the horizon, and the last sample is the horizon | `sample_time_spec` |
| `owes_after`, `owes_at_equilibrium` | `OwesStop` after a stay (`HeldAt`), and after an endless one (`SettledAt`) | `owes_after_spec`, `owes_settled_spec` |
| `first_owing_sample`, `last_clean_time` | A time that owes nothing and a later one that does; then the same a millisecond apart | `first_owing_spec`, `last_clean_spec` |
| `DecoModel::no_decompression_limit`, `loop_no_decompression_limit`, and their `_within` versions | `NoStopAt` | `no_decompression_limit_spec`, `loop_no_decompression_limit_spec`, `no_decompression_limit_within_spec`, `loop_no_decompression_limit_within_spec` |
| The same four with `_pressure` | `NoStopUnder` | `no_decompression_limit_pressure_spec`, `loop_no_decompression_limit_pressure_spec`, `no_decompression_limit_pressure_within_spec`, `loop_no_decompression_limit_pressure_within_spec` |
| `DecoModel::permits_altitude` | The ceiling is no deeper than `atmospheric_pressure` there | `permits_altitude_spec` |
| `last_blocked_sample`, `first_clear_wait` | A wait that is refused and a later one that is not, with the horizon clear; then the same a millisecond apart | `last_blocked_spec`, `first_clear_spec` |
| `DecoModel::time_to_altitude`, `time_to_altitude_within` | `WaitForAltitude` | `time_to_altitude_spec`, `time_to_altitude_within_spec` |
| `DiveConfig::validate` | Passes exactly for `DiveAccepted` settings | `dive_config_spec` |
| `check_supply` | `SupplyAllowed` | `check_supply_spec` |
| `go_to` | `Moved`: one level, with what is breathed on the way there and at it within the limits | `go_to_spec` |
| `DecoModel::plan_dive` | `DivePlanned`: `Dived` through the levels in order, and then `plan_ascent` | `plan_dive_spec` |
| `DecoModel::plan_loop_dive` | The same, and then `plan_loop_ascent` | `plan_loop_dive_spec` |
| `gas_used` | Returns for any input, and is `gasUsedFx` up to 3·10^8 L | `gas_used_returns`, `gas_used_spec` |
| `Stretch::charge` | `Charged`: adds what the stretch `Costs` to its gas | `charge_spec` |
| `charge_levels` | `LevelCosts`, with the levels `Dived` | `charge_levels_spec` |
| `charge_ascent` | `AscentCosts`: the legs and stops that `step` takes | `charge_ascent_spec` |
| `DecoModel::dive_gas` | `GasCounted`: the sums over the whole dive, for each gas | `dive_gas_spec` |
| `dive_gas` and `plan_dive` | Both follow the same dive | `dive_gas_plan` |
| `Gas::density` | `densityFx`, up to `2^17` bar | `density_spec`, `densityFx_error` |
| `Gas::equivalent_narcotic_depth` | `narcoticDepthFx` | `equivalent_narcotic_depth_spec`, `onAirFx_error` |
| `share_within` | `shareWithinFx`: never over the limit, and at most two steps under | `share_within_spec`, `shareWithinFx_spec` |
| `Gas::best_mix` | `bestMixFx`, exactly for `Sensible` inputs; `WithinBoth` and `NoneBetter` | `best_mix_spec` |
| `gas_used` | `gasUsedFx`, up to 3·10⁸ L | `gas_used_spec`, `gasUsedFx_error` |

The two `HalfTime` methods are for a `HalfTime` that `from_millis` made, whatever
number it was given (`from_millis_spec`).

The tissue rows are for tensions up to `2^20` bar either side of zero, ambient
pressures up to half that, and a mix whose oxygen and helium are at most the
whole. The model's own limit is 16 bar. Beyond these ranges the code saturates,
and the definitions do not. A negative duration counts as zero.

The blend rows are for the same tensions. The ceiling rows are for tensions up to
16 bar, reference, surface and `a` under 32 bar less one search step, gradient
factors of at most one, and `b` over a third. `blended_b_spec` proves the last for
every mix.

`expose_spec` excludes nothing: it holds for every pressure, duration and state.
`accumulate_spec` is for clocks that are not negative, which `validate` checks.

The `record` rows are the public calls. They return `Ok` with the model after the
segment, or an error with the model untouched, and the theorems say when each
happens. They start from a `ModelValid` model, and leave one: what `validate`
checks, a site as `Environment::new` allows, gradient factors of at most one, and
a reference between zero and 16 bar. `owesFx`, `surfaceAllowedFx` and `ceilingPressureFx` are defined here,
because `DecoSpec` works one compartment at a time or takes the answer as given.

`Constructors.lean` proves that the public API makes nothing else. `ModelBuilt` is
`ModelValid`, a site as `Environment::new` makes it, and a reference no shallower than
the surface. `DecoModel::new`, `arrived_from` and `restore` return such a model or an
error, and every public call that changes one keeps it so: for the calls that record,
that is `Recorded.built`, `Outcome.built` and `Outcome.rested_built`. The rows ask for
gases, gradient factors and sites as their own constructors make them, which is proved
too. The `Default` implementations return named constants, and deserialising calls the
constructors; that much is by reading, because neither is translated.
`atmospheric_pressure` is shown to return for every altitude, but not that its result
is the pressure there.

The loop rows are for a `LoopValid` rebreather, as `Rebreather::new` makes one: a
setpoint above zero and at most 16 bar, and a diluent that is a gas. The code
holds the pressure where the loop becomes plain diluent at `i64::MAX`, and
`deepCutFx` does not. No pressure the model accepts can tell the two apart.

`AfterDive.computed` chains the segments of a dive, on open circuit or the loop:
the tensions are `runDive` of `segmentFx`, and the clocks are `runExposures` over
all the exposures. The error bounds in `DecoSpec` are about these two.

The planner rows end in `step_spec`. From a `PlannerValid` planner, `step` returns
without a panic, does what `StepTaken` says, and leaves a `PlannerValid` planner no
deeper than before, so the theorem covers every call of a plan. `PlannerValid` asks
for a valid model, a depth between the surface and 17 km, times that are not
negative, a search as the planner starts and steps it, and settings that
`AscentConfig::validate` accepts. Both constructors return such a planner, so nothing
about it is left to reading. They ask nothing of the settings, because they check
them. They ask for `StartValid`, which every `ModelBuilt` model is
(`ModelBuilt.start`), so it holds for any model the public API gives.

`plan_ascent` and `plan_loop_ascent` start a planner and call `step` until it is done.
`plan_ascent_spec` says that `plan_ascent` never panics, and that it
returns what calling `step` again and again returns, until the planner surfaces, a call
fails, `max_iterations` calls are spent or the buffer is full. The stops are in the
buffer in order, the rest of the buffer is untouched, and the summary has those stops
and the planner's totals. An error leaves the stops written before it in the buffer.
The theorem asks for `StartValid` too.

A leg ends between the ceiling's stop and the diver, and no shallower than where the
gas, the rate or the setpoint changes. If it goes up, the ceiling on arrival is no
deeper than its end (`arrival` in `LegTaken`). `settle_leg` and `settle_loop_leg` try 64
depths for that and then return an error, so the theorem holds for every leg taken. It
does not say that 64 is enough, and with stops micrometres apart it may not be.

The planner ends. Within `callsNeeded` calls, `step` surfaces the diver or returns an
error: at most `2 * searchFuel + 3` calls at each stop depth above the start, and as
many at the start. With stops 3 m apart, the default 600-minute cap and a start at 160 m
or less that is 2,585 calls (`callsNeeded_default`), and the default budget is 10,000.
Nothing is assumed of the tissues, unlike in `PlannerLoop.lean` in `DecoSpec`, which
models the same machine. The search ends whatever its trials show. A leg up ends at a
stop depth (`stop` in `LegTaken`). A leg that goes nowhere starts a stop or is an error,
and a stop as long as its search found lets the diver leave.

On open circuit the theorem asks for `SettledGas`. It holds for a start at a stop depth
or above the ceiling (`Started.settledGas`). For a start between two stops it asks that
the best gas there can still be breathed one stop up, or that `gas_switch_minutes` is
zero. Otherwise the time for a gas switch could, as far as is proved, be held there
again and again. A loop needs none of this.

`StepTaken` leaves one thing open. When a call returns an error, the theorems do not say
which one, except in the gas choice and the stop search. So `plan_ascent_ends` says that
an error comes from a call of `step` or a full buffer. That no call returns
`BudgetExceeded` is by reading.

The no-stop rows say what each answer means. `Ndl::Limit` is a time that owes no stop
when one millisecond more does. `BeyondHorizon` means that staying for the whole horizon
owes none, and `Unlimited` that an endless stay owes none either. None of them says that
no shorter time owes a stop: the search tries 32 times on the way, and one that comes
and goes between two of them would be missed. An error means that an input was refused
or that a trial failed the model's own check.

`time_to_altitude` is the same kind of search. An altitude is permitted after the wait it
reports and at the horizon, and is refused a millisecond before the wait is over. `None`
means that it is refused at the horizon. The theorems take the pressure at an altitude as
`atmospheric_pressure` gives it.

A planned dive is its levels and then an ascent. `Dived` records each level as
`record_transit` and `record` do, so the theorems on those say what the model holds, and
the ascent is `plan_ascent`'s answer for that model. The model a plan returns is the
planner's once it has surfaced (`Surfaces`). When a plan fails, the theorems do not say
with which error.

`dive_gas` follows that same dive and adds up what `gas_used` gives for each stretch of it,
at the pressure halfway. Nothing is left out or counted twice: a leg ends where `step`
leaves the diver, and its time is the time `step` adds. `Costs` is stated with `gas_used`
itself, and `Costs.volume` says what that comes to for up to 4,294 L/min, 37 hours and
16 bar.

A best mix is within both of its limits, and two steps of `2^-31` more oxygen, or two less
helium, would be over one. The `_error` theorems say how far rounding can take a density,
a pressure on air or a volume from the exact formula. The densities of the pure gases are
taken from BS 8547 and are not something Lean can check.

The definitions the planner rows name, such as `depthOver`, `loopGasFx`,
`stopPeriods` and everything in `Route.lean` and `Gases.lean`, are made here,
because `DecoSpec` has none for them. [DEFINITIONS.md](DEFINITIONS.md) sets them
beside the Rust code.

They are in `DecoModel/Verification/`: `Kernels.lean`, `Division.lean`,
`Uptake.lean`, `Ramp.lean`, `Exponential.lean`, `Units.lean`, `Tables.lean`,
`Tissue.lean`, `Blend.lean`, `Ceiling.lean`, `Oxygen.lean`, `Reference.lean`,
`Slices.lean`, `Model.lean`, `Loop.lean`, `Depth.lean`, `Stops.lean`,
`Route.lean`, `Settings.lean`, `Gases.lean`, `Travel.lean`, `Planner.lean`,
`Start.lean`, `Plan.lean`, `Ends.lean`, `Constructors.lean`,
`NoStop.lean`, `Altitude.lean`, `Mixes.lean`, `Dives.lean` and `DiveGas.lean`.
`Library.lean` says what the library functions they call return.

**For every other function the match is still by reading.** The links also rest on
hax, Charon, Aeneas and their models of the Rust library, which are trusted.

## What is translated

`fixed::log2` and `exp2`, `compartment_ceiling`, `OxygenExposure::accumulate`,
`DecoModel::record`, `record_transit`, `record_loop_transit` and `ceiling`,
`AscentPlanner::step`, `AscentConfig::validate`, `DecoModel::plan_ascent`,
`plan_loop_ascent`, `ascent_planner`, `loop_ascent_planner`, the constructors of
`Fraction`, `Gas`, `GradientFactors`, `Rebreather`, `Environment` and `DecoModel`, the
other calls that change a model, the no-stop limits, the wait before an altitude, and everything
they call. The list is in [`hax.toml`](../../hax.toml).

That a function is translated does not say that anything is proved about it. The
table above has what is.

## Files

| Path | Written by |
| --- | --- |
| `DecoModel/Extraction/` | `extract.py`. Do not edit |
| `DecoModel/Assumptions/FunsExternal.lean` | Hand. Library models, **trusted** |
| `DecoModel/Verification/` | Hand. The links |
| `Audit.lean` | Hand. Fails on `sorry` or a non-standard axiom |

## Repairs to the generated code

`extract.py` changes what the tools produce in three ways. It stops if either
of the first two finds nothing to change.

- Fields of type `gas.Gas` get the full name `_root_.deco_core.gas.Gas`. In a
  structure with a field called `gas`, the short name means the field.
- `max`, `min` and `clamp` are removed from the `Ord` instances. hax's `Ord`
  structure has no such fields; calls use the models in `Assumptions/`.
- Line numbers are dropped from the comments, so that an edit elsewhere in
  `src/` does not show up here.

## Running it

After a change to `src/`, with cargo-hax 0.5.1, rustup's cargo and elan on
`PATH`:

```sh
make translate        # extract.py, then definitions.py
make extracted-deps   # once, or after a change of versions
make extracted        # lake build, then Audit.lean
```

CI does the same on every pull request, and fails if the committed translation is
not what the source gives.
