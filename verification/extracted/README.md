# The Rust code, translated to Lean

[hax](https://github.com/pereq-dev/hax) translates `src/` to Lean, using
[Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas). This package holds the result
and links it to the definitions in [`../lean`](../lean), which the error bounds
are proved about.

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
a reference between zero and 16 bar. That the constructors make such a model is
by reading. `owesFx`, `surfaceAllowedFx` and `ceilingPressureFx` are defined here,
because `DecoSpec` works one compartment at a time or takes the answer as given.

The loop rows are for a `LoopValid` rebreather, as `Rebreather::new` makes one: a
setpoint above zero and at most 16 bar, and a diluent that is a gas. The code
holds the pressure where the loop becomes plain diluent at `i64::MAX`, and
`deepCutFx` does not. No pressure the model accepts can tell the two apart.

`AfterDive.computed` chains the segments of a dive, on open circuit or the loop:
the tensions are `runDive` of `segmentFx`, and the clocks are `runExposures` over
all the exposures. The error bounds in `DecoSpec` are about these two.

The planner rows are the half of `AscentPlanner::step` that holds a stop. They are
for a depth not above the surface, stops of up to 20,160 minutes, breaks of a
minute or more, and a search as the planner starts and steps it (`SearchValid`).
The limits are what `AscentConfig::validate` checks, which is by reading.
`depthOver`, `loopGasFx`, `stopPeriods`, `Settled` and `Tried` are defined here,
because `DecoSpec` has no such definitions. Travelling between stops, and so
`AscentPlanner::step` as a whole, is not linked.

They are in `DecoModel/Verification/`: `Kernels.lean`, `Division.lean`,
`Uptake.lean`, `Ramp.lean`, `Exponential.lean`, `Units.lean`, `Tables.lean`,
`Tissue.lean`, `Blend.lean`, `Ceiling.lean`, `Oxygen.lean`, `Reference.lean`,
`Slices.lean`, `Model.lean`, `Loop.lean`, `Depth.lean` and `Stops.lean`.
`Library.lean` says what the library functions they call return.

**For every other function the match is still by reading.** The links also rest on
hax, Charon, Aeneas and their models of the Rust library, which are trusted.

## What is translated

`fixed::log2` and `exp2`, `compartment_ceiling`, `OxygenExposure::accumulate`,
`DecoModel::record`, `record_transit`, `record_loop_transit` and `ceiling`,
`AscentPlanner::step`, and everything they call. The list is in
[`hax.toml`](../../hax.toml).

`plan_ascent` and `AscentConfig::validate` are not: Aeneas does not support
returning early from inside their loops.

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
# From the repository root
python3 verification/extracted/extract.py

# From verification/extracted
lake exe cache get
lake build
lake env lean Audit.lean
```

CI does the same on every pull request, and fails if the committed translation is
not what the source gives.
