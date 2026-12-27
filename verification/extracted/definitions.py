#!/usr/bin/env python3
"""Write DEFINITIONS.md: each hand-written Lean definition beside its Rust code.

The code on the page is copied from the sources, so it cannot drift from them.
With --check nothing is written, and the run fails if the page is out of date.
Either way it fails if a definition under DecoModel/Verification is neither on
the page nor in PROOF_ONLY, or if a name on the page no longer exists.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
LINKS = HERE / "DecoModel" / "Verification"
SPEC = HERE.parent / "lean" / "DecoSpec"
PAGE = HERE / "DEFINITIONS.md"

# Definitions that only carry a proof along, with why they need no review: the
# theorems that matter do not mention them.
PROOF_ONLY = {
    "LineFor": "a `FactorLine` built from given settings",
    "remaining": "a reversed iterator, as a list",
    "pending": "an array iterator, as a list",
    "ahead": "a slice iterator, as a list",
    "inspiredMax": "a bound on inspired pressure",
    "Loaded": "`Stepped` before the reference is refreshed",
    "Within": "a bound on tensions",
    "RunTo": "the state inside the loop over a leg's cuts",
    "SameCut": "a cut held at `i64::MAX`",
    "nodeValues": "a table entry as numbers",
    "entryValues": "a table entry as numbers",
    "Narrowing": "a search as the planner starts and steps it",
    "trialsLeft": "the most trials a search has left",
    "Cleared": "the ceiling lets the diver go to the next stop up",
    "workHere": "the calls left at one depth",
    "planRank": "the calls left in all",
    "Paced": "what a planner keeps for `planRank` to go down",
    "Bounded": "tensions up to 128 bar",
    "maxBelow": "a maximum, as a loop builds it up",
    "GivesPpo2": "a closure that computes an oxygen pressure",
    "Moderate": "a pressure up to `2^20` bar either side of zero",
    "HalfTimeValid": "a `HalfTime` that `from_millis` made",
    "StepKept": "what a step leaves alone",
    "Cost": "a stretch with its volume",
    "Underway": "the state inside the loop over a dive's levels",
    "Compartment": "a row of the translated tables that matches the figures",
}

INTRO = """\
# The hand-written definitions and the Rust code

The theorems in this package say that the translated Rust code does what some
Lean definitions say. Lean checks the proofs. It cannot check that the
definitions say what they should, so that part needs a reader. This page puts
each definition beside the Rust code it stands for.

`definitions.py` writes this page from the sources. To change it, edit that
script and run `python3 verification/extracted/definitions.py`. CI fails if the
page is out of date.

## How to review a definition

There are three kinds, and each needs a different question.

| Kind | What it is | Ask |
| --- | --- | --- |
| **Calculation** | A formula for what a function returns | Is this the right formula? The theorem already says the code computes it, so compare it with the documentation or the published model, not only with the code. |
| **Condition** | What a theorem assumes, or what a check passes | Is it true of every value a caller can have? One that is too strict makes a theorem say less than it seems to. |
| **Outcome** | What a call may return and leave behind | Does it rule out everything that would be wrong? One that is too loose lets a bug through. |

The conditions and outcomes matter most. A wrong calculation tends to break its
proof, or an error bound in `../lean`. A loose outcome breaks nothing.

## Reading the numbers

Lean works on the stored integers.

| Rust | One step | So |
| --- | --- | --- |
| `Bar` | `2^-40` bar | `2 ^ 44` is 16 bar, `2 ^ 40` is 1 bar |
| `Fraction` | `2^-31` | `2 ^ 31` is the whole |
| `Meters` | 1 micrometre | `1000000` is 1 m |
| `Minutes` | 1 millisecond | `60000` is 1 minute |
| `Scalar` | `2^-40` | `2 ^ 40` is 1 |
| A 64-bit fraction | `2^-64` | `2 ^ 64 - 1` is the largest |

- `x.val` is the number stored in `x`. `ℤ` and `ℕ` are integers and natural
  numbers without a largest value, so nothing in a definition overflows.
- `min … (2 ^ 63 - 1)` is where the code saturates at `i64::MAX`.
- `/` on integers rounds down, and for a negative number away from zero. `tdiv`
  rounds towards zero, as Rust does.
- `m.tissues.n2` and the like are the fields of the translated Rust structs.
- `∃ e, outcome = .Err e` means *some* error. The theorems mostly do not say
  which.
"""

C, K, O = "Calculation", "Condition", "Outcome"

# (section, introduction, [(kind, Lean names, Rust items, note)])
SECTIONS = [
    ("Valid values", "What the constructors make and the other theorems start from. "
     "`Constructors.lean` proves that the public API makes nothing else.", [
        (K, ["ShareValid"], ["units.rs::Fraction::from_ppm", "units.rs::Fraction::from_bits"],
         "A `Fraction` is at most the whole. The code stops there for any input."),
        (K, ["GasValid"], ["gas.rs::Gas::new"],
         "Oxygen and helium together are at most the whole. `Gas::new` accepts one step more, "
         "from rounding, and takes it off the helium."),
        (K, ["FactorsValid"], ["gradient.rs::GradientFactors::from_percent"],
         "Both factors are at most one. Low may be above high, as in the code."),
        (K, ["LoopValid"], ["ccr.rs::Rebreather::new"],
         "The setpoint limits are those of `error::pressure`."),
        (K, ["SiteValid", "EnvironmentValid"], ["environment.rs::Environment::new"],
         "`SiteValid` is what the constructor passes, exactly. `EnvironmentValid` is looser: it is "
         "all that the theorems about the model need, and `SiteValid.valid` proves that it follows."),
        (K, ["Holds"], ["model.rs::DecoModel::validate", "tissue.rs::Tissues::check_pair",
                        "oxygen.rs::OxygenExposure::validate"],
         "What the model's own check passes: `validate_spec` proves it is exactly this."),
        (K, ["ModelValid", "ModelBuilt"], ["model.rs::struct DecoModel"],
         "`ModelValid` is what the theorems about recording assume. `ModelBuilt` is what the public "
         "API makes and keeps, and adds that the gradient reference is no shallower than the surface."),
        (O, ["modelOf"], ["model.rs::DecoModel::snapshot", "model.rs::DecoModel::restore"],
         "The model with a snapshot's fields. `restore` returns it exactly when it is `ModelBuilt` "
         "and the version is 2."),
    ]),
    ("Arithmetic", "The kernels in `src/fixed.rs`. Kani and the unit tests check these too.", [
        (C, ["mulFraction"], ["fixed.rs::mul_fraction"], "The high word of the product: rounds down."),
        (C, ["scaleFx"], ["fixed.rs::scale"],
         "Rounds to nearest. The code adds the top bit of the low word; Lean adds a half and rounds "
         "down, which is the same."),
        (C, ["divideWide", "divideMixed", "mixedShift"], ["fixed.rs::divide_wide", "fixed.rs::divide_mixed"],
         "The code divides one digit at a time. Lean states the quotient."),
        (C, ["shareFx"], ["fixed.rs::share"], "The largest fraction stands for one."),
        (C, ["portionFx"], ["fixed.rs::portion"], "The whole is a case of its own, so it is exact."),
        (C, ["toShare", "divideByShare"], ["fixed.rs::to_share", "fixed.rs::divide_by_share"],
         "The code holds the quotient at `i64::MAX`. The definition does not, so the theorem does."),
        (C, ["decaySeries", "uptakeWithin", "uptakeFx", "uptakeOf", "reciprocal", "horner"],
         ["fixed.rs::decay_series", "fixed.rs::uptake", "fixed.rs::HalfTime::uptake"],
         "`1 - 2^(-t / h)`: whole half-times halve what is left, and a series does the rest."),
        (C, ["rampSeries", "rampOf", "lagMillis"], ["fixed.rs::ramp_series", "fixed.rs::HalfTime::ramp_uptake"],
         "The second factor of Schreiner's equation, `1 - (1 - e^(-y)) / y`."),
        (C, ["log2Fx", "logSearch", "logProbe", "logSeries"], ["fixed.rs::log2"], "Zero gives `None` in the code, and is excluded here."),
        (C, ["exp2Fx", "powerFx"], ["fixed.rs::exp2"], "Saturates at the largest `u64`."),
        (C, ["quotientFx"], ["fixed.rs::quotient"], "Used to charge the CNS clock: time over limit."),
    ]),
    ("Pressure and depth", "", [
        (C, ["ambientFx", "waterPressureFx"], ["environment.rs::Environment::ambient_at", "environment.rs::water_pressure"],
         "Depth over metres per bar, to the nearest step, on top of the surface pressure."),
        (C, ["waterDepthFx"], ["environment.rs::water_depth"], "The other way, to the nearest micrometre."),
        (C, ["depthOver", "ceilingAtFx"], ["environment.rs::Environment::ceiling_at"],
         "Rounds to the deeper side, so the pressure at the depth is never less than the ceiling: "
         "`ceilingOf_safe`."),
        (C, ["vapourFx", "inspiredFx", "gasShare", "nitrogenShare"], ["tissue.rs::inspired"],
         "Each inert gas's share of the ambient pressure less water vapour, 0.0627 bar."),
        (C, ["openPpo2Fx"], ["gas.rs::Gas::ppo2"], "Without water vapour, as the convention is."),
    ]),
    ("Tissues and ceilings", "", [
        (C, ["fxStep"], ["tissue.rs::haldane_tension", "tissue.rs::schreiner_tension"],
         "One tension after `t` milliseconds, with the inspired pressure going from `A` to `E`. "
         "Both Rust functions are this; for Haldane's, `A = E`."),
        (C, ["Figures", "nitrogenC", "nitrogenB", "nitrogenA", "heliumC", "heliumA", "nitrogenFigures", "heliumFigures",
             "Figures.millis", "Figures.aFx", "Figures.bFx"],
         ["tables.rs::Variant::nitrogen", "tables.rs::Variant::helium"],
         "The published coefficients. **Check these against Bühlmann's tables**, not against the code. "
         "Half-times are in hundredths of a minute, so times 600 is milliseconds."),
        (C, ["entryAt", "totalFx", "blendFx", "blendedAFx", "blendedBFx"],
         ["tissue.rs::Tissues::blend", "tissue.rs::Tissues::blended_a_internal", "tissue.rs::Tissues::blended_b_internal"],
         "`entryAt a i` is entry `i` of an array of 16. The coefficients are weighed by the two tensions."),
        (C, ["factorFx", "fineDown", "fineUp", "timesFx"], ["ceiling.rs::FactorLine::new", "ceiling.rs::FactorLine::at"],
         "The gradient factor on the line from GF Low at the reference to GF High at the surface."),
        (C, ["allowedFx", "halveFx", "ceilingFx"], ["ceiling.rs::compartment_ceiling", "ceiling.rs::halve"],
         "Halving finds the shallowest pressure whose allowance covers the tension, to `2^-27` bar, "
         "on the deeper side."),
        (C, ["ceilingPressureFx", "ceilingPressureOf", "ceilingOf"],
         ["model.rs::DecoModel::ceiling_pressure", "model.rs::DecoModel::ceiling"],
         "The deepest of the 16 ceilings, as a pressure and as a depth."),
        (C, ["referenceValue", "referenceFx"], ["model.rs::DecoModel::effective_reference"],
         "The surface pressure stands in where there is no reference."),
        (C, ["surfaceAllowedFx", "owesFx"], ["model.rs::DecoModel::owes_at_surface"],
         "Whether some compartment holds more than GF High allows at the surface."),
        (C, ["gfLowCeilingFx", "deepestFx", "refreshFx"], ["model.rs::DecoModel::refresh_gradient_reference"],
         "The reference only gets deeper while decompression is owed, and is dropped once none is."),
    ]),
    ("Oxygen clocks", "", [
        (C, ["limitFx", "tableFx", "millibarFx", "cnsNodes"], ["oxygen.rs::cns_limit_minutes", "oxygen.rs::interpolate"],
         "**Check `cnsNodes` against the NOAA table.** The entries are millibar and minutes."),
        (C, ["cnsClockLimitFx", "continuationFx"], ["oxygen.rs::cns_clock_limit_minutes"],
         "Past the end of the table, at 1.6 bar, the limit goes on falling, down to one second."),
        (C, ["cnsRecoveryFx"], ["oxygen.rs::OxygenExposure::decay_cns_unchecked"], "A 90 minute half-time."),
        (C, ["otuDoseFx", "otuRateFx"], ["oxygen.rs::otu_dose"], "The usual power law with exponent 0.83."),
        (C, ["cnsStepFx", "otuStepFx", "satAdd", "oxygenFloorFx"], ["oxygen.rs::OxygenExposure::expose_unchecked"],
         "At or under half a bar the CNS clock recovers and the OTU count stays."),
        (C, ["slicesFx", "sliceExposures"], ["model.rs::oxygen_slices", "model.rs::charge_slices"],
         "A move is charged in slices of 0.05 bar, each at the oxygen pressure in its middle."),
    ]),
    ("The loop", "", [
        (C, ["loopPpo2Fx"], ["ccr.rs::Rebreather::loop_ppo2"],
         "The setpoint, but no more than the ambient pressure and no less than the diluent gives."),
        (C, ["shallowCutFx", "deepCutFx"], ["ccr.rs::Rebreather::oxygen_only_below", "ccr.rs::Rebreather::diluent_only_above"],
         "Where the loop is all oxygen, and where it is plain diluent."),
        (C, ["loopDrive", "heliumShare"], ["ccr.rs::Rebreather::drive_at", "ccr.rs::Rebreather::helium_share"],
         "The pressure to take off for oxygen, and each inert gas's share of the rest."),
        (C, ["loopGasFx"], ["ccr.rs::Rebreather::loop_gas_internal"], "The mix a loop stop reports."),
        (C, ["loopHold", "loopPiece"], ["model.rs::DecoModel::hold_loop_unchecked", "model.rs::DecoModel::loop_piece_unchecked"],
         "A piece uses one line for its whole length, picked at its middle."),
        (C, ["legPressure", "cutTime"], ["model.rs::leg_pressure_at", "model.rs::leg_time_at"],
         "A cut is at the whole millisecond on its deep side."),
        (C, ["loopCut", "loopRamp", "loopCutExposures", "loopLegExposures"], ["model.rs::DecoModel::ramp_loop_unchecked"],
         "The leg is cut at the two boundaries it crosses. The first two are for a tension, the others "
         "for the clocks."),
    ]),
    ("Recording a dive", "What the calls that change a model do.", [
        (C, ["Segment", "segmentFx", "Exposure", "segmentExposures"],
         ["model.rs::DecoModel::record_unchecked", "model.rs::DecoModel::record_transit_unchecked"],
         "One stay or move, on a gas or a loop: what it does to a tension, and the oxygen it is charged "
         "for. The field `real` is only for the error bounds."),
        (O, ["Stepped", "AfterSegment"], ["model.rs::DecoModel::hold_unchecked", "model.rs::DecoModel::ramp_unchecked"],
         "Every field of the model after a segment. Nothing is left out: the struct has these six."),
        (K, ["Accepted"], ["error.rs::pressure"], "The pressure at the depth is one the model takes."),
        (O, ["Recorded", "Outcome"], ["model.rs::DecoModel::record", "model.rs::DecoModel::record_transit"],
         "Either `Ok` and the model after the segment, or an error and the model as it was. `Refused` is "
         "given in each theorem, such as `record_spec`: look at it there. An error for any other reason "
         "is ruled out, except that the new model fails its own check."),
        (O, ["Rested"], ["model.rs::DecoModel::surface_interval_at"], "A stay, and then no gradient reference."),
        (O, ["runDive", "runExposures", "AfterDive"], ["model.rs::DecoModel::record"],
         "Several segments, one call at a time."),
    ]),
    ("Settings", "", [
        (K, ["ConfigAccepted"], ["plan.rs::AscentConfig::validate", "plan.rs::stop_setting"],
         "`validate_config_spec` proves that `validate` passes exactly these. 8500000000 is "
         "`MAX_STOP_DEPTH`, 8.5 km; 20160 is `MAX_STOP_MINUTES`, two weeks."),
        (K, ["ConfigValid"], ["plan.rs::AscentConfig::validate"],
         "What the planner's theorems use. It follows from `ConfigAccepted`."),
        (C, ["zonesOf", "setpointsOf"], ["plan.rs::AscentConfig::zones", "plan.rs::AscentConfig::setpoints"],
         "The entries in use, at most three."),
        (C, ["takeOver", "inForce", "rateAt"], ["plan.rs::AscentConfig::ascent_rate_at"],
         "The entry that starts the least far below the diver is in force. The first one wins a tie."),
        (C, ["changeDepth", "setpointAt", "loopAt"],
         ["plan.rs::AscentConfig::setpoint_change_depth", "plan.rs::AscentConfig::setpoint_at"],
         "A change starts at the stop at or above the depth asked for."),
    ]),
    ("Stops and legs", "", [
        (C, ["nextStopFx"], ["plan.rs::next_stop_depth", "plan.rs::stop_depth_above"],
         "A ceiling rounds to the deeper stop."),
        (C, ["stopFx", "targetFx"], ["plan.rs::stop_at_or_below", "plan.rs::next_target"],
         "No stop is shallower than the last one, and no leg goes down."),
        (C, ["nextUpFx"], ["plan.rs::next_up"],
         "From the last stop the next move is the surface. The code's `NoProgress` error is not here: "
         "`next_up_spec` proves that it cannot happen from below the surface."),
        (C, ["timeForFx"], ["plan.rs::time_for"], "To the nearest millisecond, and never none."),
        (C, ["lastBefore", "rateEnd"], ["plan.rs::rate_change_between", "plan.rs::rate_change_at"],
         "The deepest candidate between the diver and the end of the leg where something changes."),
        (C, ["switchFx", "hypoxicFx", "changeDepths", "GasChanges", "legEndFx"],
         ["plan.rs::leg_end", "plan.rs::gas_change_at", "plan.rs::switch_depth", "plan.rs::hypoxic_depth"],
         "Where some gas comes within its limit or stops being breathable, and the choice does change."),
        (C, ["loopEndFx"], ["plan.rs::AscentPlanner::travel_loop"], "The same for a change of setpoint."),
    ]),
    ("Choosing a gas", "", [
        (C, ["operatingDepthFx"], ["gas.rs::Gas::max_operating_depth"],
         "Against a surface of 1 bar, whatever the site, as the convention is."),
        (K, ["WithinLimit", "Breathable", "Usable"], ["gas.rs::Gas::is_within_mod", "plan.rs::usable_gas"],
         "`2 ^ 12` is `PRESSURE_SLACK`. The limit is judged at the deep end and the least oxygen at the "
         "shallow end."),
        (C, ["richer", "bestGas", "chooseFx"], ["plan.rs::usable_gas", "plan.rs::travel_gas"],
         "The most oxygen, and the first in the list on a tie."),
        (C, ["leaner", "breakGasFx"], ["plan.rs::breaks_at"],
         "The least oxygen, among gases leaner than the stop's."),
        (K, ["LoopBreathable"], ["plan.rs::check_loop_oxygen"],
         "Checked at the start and where each setpoint change begins."),
    ]),
    ("Holding a stop", "", [
        (C, ["nextTrial", "bisectTrial", "HoldSearch", "HoldSearch.init", "HoldSearch.advance", "searchOf"],
         ["plan.rs::next_trial", "plan.rs::HoldSearch::advance"],
         "Trials double until one clears, then the gap is halved."),
        (K, ["SearchValid"], ["plan.rs::struct HoldSearch"], "What a search keeps between two trials."),
        (C, ["stopPeriods", "breakSum", "breakTime", "stopSegments"], ["model.rs::DecoModel::record_stop"],
         "A stop with breaks starts on the stop gas and alternates."),
        (K, ["BreathValid"], ["model.rs::enum Breath"], "Both periods of a break are a minute or more."),
        (O, ["StopsShort", "StopRecorded"], ["model.rs::DecoModel::record_on"],
         "`StopsShort` says why recording a stop can fail part of the way. The model is then untouched."),
        (O, ["StopGas", "breakGasOf", "Settled"], ["plan.rs::AscentPlanner::settle"],
         "The stop that is reported, field by field, and the planner after it."),
        (O, ["Tried"], ["plan.rs::AscentPlanner::try_hold"],
         "One trial. A stop is settled on the first length that clears, with one minute less shown not to."),
    ]),
    ("The planner", "", [
        (K, ["PlannerValid"], ["plan.rs::struct AscentPlanner"],
         "What every planner is between two calls. The constructors make one and `step` keeps it. "
         "`2 ^ 34` micrometres is 17 km."),
        (O, ["LegPlanned"], ["plan.rs::plan_leg", "plan.rs::settle_leg"],
         "Where a leg may end, its time and its gas. That the ceiling on arrival is no deeper than the "
         "end is `arrival` in `LegTaken`."),
        (C, ["OnStop"], ["plan.rs::next_stop_depth"],
         "The depths a leg up may end at: `stop` in `LegTaken`."),
        (O, ["LegTaken", "arrivedAt", "SurfacedAt", "StopBreath", "TravelledOn", "Travelled"], ["plan.rs::AscentPlanner::travel", "plan.rs::totals"],
         "One leg, and then one of four things: the diver surfaces, has to hold, may go on, or settles a "
         "stop that only a gas switch asks for. `SurfacedAt` does say that no ceiling is left. "
         "`arrival` leaves out a leg of no length: a diver who starts above the ceiling stays there."),
        (O, ["LoopTravelled"], ["plan.rs::AscentPlanner::travel_loop", "plan.rs::settle_loop_leg"],
         "The same on a loop, without gases."),
        (O, ["StepTaken"], ["plan.rs::AscentPlanner::step"],
         "In the travel phase any error is allowed, as long as the planner is unchanged. A leg of no length "
         "where no stop is needed is one."),
        (K, ["StartValid"], ["model.rs::DecoModel::new"], "Every `ModelBuilt` model is one: `ModelBuilt.start`."),
        (O, ["Returned", "Started"], ["plan.rs::return_to_ceiling", "plan.rs::DecoModel::ascent_planner"],
         "A diver above the ceiling goes down to the stop it asks for. When there is an error, the theorem "
         "does not say why."),
        (O, ["LoopReturned", "LoopStarted"], ["plan.rs::DecoModel::loop_ascent_planner"], "The same on a loop."),
        (O, ["Plans", "Reported"], ["plan.rs::AscentPlanner::run"],
         "The plan is what calling `step` again and again gives. `Plans` lists every way it can end."),
        (O, ["GoesOn", "EndsWithin", "stopsAbove", "callsPerStop", "callsNeeded"], ["plan.rs::enum AscentStep", "plan.rs::check_progress"],
         "The planner is over within `callsNeeded` calls of `step`. `searchFuel` is the most trials one "
         "stop takes."),
        (K, ["SettledGas"], ["plan.rs::travel_gas"],
         "What that asks of the start, on open circuit only. It holds at every stop depth."),
    ]),
    ("No-stop limits", "", [
        (K, ["SupplyValid"], ["model.rs::enum Supply"], "A gas, or a loop, as its own constructor makes it."),
        (C, ["supplyDrive", "breathedFx", "supplyPpo2Fx"], ["model.rs::Supply::drive_at"],
         "The inert gas and the oxygen a diver breathes at one pressure. On a loop they are what the rows "
         "under The loop say."),
        (O, ["HeldAt"], ["model.rs::DecoModel::owes_after"],
         "The model after a stay. Only `Stepped` says what the tissues and clocks are."),
        (O, ["SettledAt"], ["model.rs::DecoModel::owes_at_equilibrium"],
         "The model after an endless stay: every tension is the pressure breathed."),
        (C, ["OwesStop"], ["model.rs::DecoModel::in_decompression"], "The ceiling is deeper than the surface."),
        (O, ["Owing", "CheckFails"], ["model.rs::DecoModel::owes_after"],
         "`Stepped` fixes every tension, clock and reference, so there is only one model to speak of."),
        (O, ["saturationTime", "NoStop", "NoStopAt", "NoStopUnder"],
         ["model.rs::DecoModel::no_stop_limit", "model.rs::DecoModel::first_owing_sample",
          "model.rs::DecoModel::last_clean_time"],
         "A limit owes no stop, and one millisecond more does. **It does not say that no shorter time owes "
         "one**: the search tries 32 times on the way, and could step over a stop that comes and goes."),
    ]),
    ("The wait before an altitude", "", [
        (O, ["RestedFor"], ["model.rs::DecoModel::surface_interval"],
         "A stay at the surface on air, and then no gradient reference. `450971566` is 21% oxygen."),
        (O, ["Blocked"], ["model.rs::DecoModel::blocked_after"],
         "`Rested` fixes every tension, so there is only one model to speak of."),
        (O, ["WaitFor", "WaitForAltitude"],
         ["model.rs::DecoModel::time_to_altitude_within", "model.rs::DecoModel::last_blocked_sample",
          "model.rs::DecoModel::first_clear_wait"],
         "The altitude is permitted after the wait and at the horizon, and a millisecond less is not "
         "enough. **It does not say that it is permitted all the time in between.**"),
    ]),
    ("The gas helpers", "", [
        (C, ["mixWeight", "densityFx"], ["gas.rs::Gas::density"],
         "Rounded to a tenth of a g/m³ and then down to a whole one."),
        (C, ["flatPressureFx"], ["gas.rs::Gas::best_mix"],
         "Depths count from a flat 1 bar, as for `max_operating_depth`."),
        (C, ["airNitrogen", "onAirFx", "narcoticDepthFx"],
         ["gas.rs::Gas::equivalent_narcotic_depth"],
         "`450971566` is 21% oxygen, so `airNitrogen` is 79%."),
        (C, ["shareWithinFx"], ["gas.rs::share_within"], "The quotient can be a step over, so one is taken off."),
        (C, ["notHeliumFx", "bestMixFx"], ["gas.rs::Gas::best_mix"], "The oxygen and the helium."),
        (O, ["Sensible"], ["gas.rs::Gas::best_mix"], "There is a mix exactly for these inputs."),
        (O, ["WithinBoth", "NoneBetter"], ["gas.rs::Gas::best_mix"],
         "What the documentation promises. `p` is the pressure at depth, and `air` the one where "
         "air is as narcotic as allowed."),
        (C, ["perMinuteFx", "gasUsedFx"], ["gas.rs::gas_used"],
         "Rounded once for a minute and once for the whole time."),
    ]),
    ("Planning a whole dive", "", [
        (K, ["limitsOf", "DiveAccepted"],
         ["plan.rs::AscentConfig::at_levels", "dive.rs::DiveConfig::validate"],
         "The ascent's settings have to be good for the ascent and, with the other oxygen limit, for "
         "the levels."),
        (K, ["SupplyAllowed"], ["dive.rs::check_supply"], ""),
        (C, ["onTheWay", "travelTime"], ["dive.rs::DecoModel::go_to"],
         "What is breathed between two levels, and how long that takes."),
        (C, ["travelSegment", "staySegment"],
         ["dive.rs::DecoModel::record_travel", "dive.rs::DecoModel::record_stay"],
         "`move` and `stay` are open circuit, and the other two are the loop."),
        (O, ["Took", "Moved"], ["dive.rs::DecoModel::go_to"],
         "**The heart of it:** the checks, the travel, the ceiling on arrival and the stay, in that order."),
        (K, ["openStay", "loopStay", "surfaceBefore"],
         ["dive.rs::Stay::open", "dive.rs::Stay::on_loop", "dive.rs::Stay::before"], ""),
        (O, ["Dived", "bottomTime"], ["dive.rs::DecoModel::plan_dive"],
         "Each level starts from the one before it. The times add up to the bottom time."),
        (O, ["Leads", "Surfaces"], ["plan.rs::AscentPlanner::run"],
         "`run` leaves the planner that has just surfaced, and `after` is its model."),
        (O, ["DivePlanned"], ["dive.rs::DecoModel::plan_dive", "dive.rs::DecoModel::plan_loop_dive"],
         "`ascend` is the answer of `plan_ascent` or `plan_loop_ascent`, and `surfaced` ties `after` to "
         "the same planner."),
    ]),
    ("The gas for a whole dive", "", [
        (O, ["Costs"], ["dive.rs::Stretch::charge", "gas.rs::gas_used"],
         "`gas_used` at the pressure halfway along the stretch."),
        (O, ["usedOf", "Charged"], ["dive.rs::Stretch::charge", "dive.rs::listed_at"],
         "`idxOf` is where a gas first comes in the list."),
        (C, ["LevelCost"], ["dive.rs::DecoModel::charge_level"], ""),
        (O, ["LevelCosts"], ["dive.rs::DecoModel::charge_levels"], ""),
        (C, ["WayBackCost"], ["plan.rs::AscentPlanner::way_back"],
         "Only for a diver whose ceiling is below the last level."),
        (O, ["LegCost"], ["plan.rs::AscentPlanner::next_leg"],
         "**The heart of it:** the leg that is counted is the leg `step` takes."),
        (C, ["StopCost"], ["dive.rs::charge_stop"], ""),
        (O, ["AscentCosts"], ["dive.rs::charge_ascent"], ""),
        (O, ["GasCounted"], ["dive.rs::DecoModel::dive_gas"],
         "The bottom rate counts for the levels, and the ascent rate for everything after them."),
    ]),
]

LEAN_START = re.compile(
    r"^(?:noncomputable )?(?:def|structure|inductive|abbrev) ([\w.]+)", re.M)


def lean_definitions(folder):
    """Every definition in a folder: name -> [(file, line, text)]."""
    found = {}
    for path in sorted(folder.glob("*.lean")):
        text = path.read_text()
        offset = 0
        for block in text.split("\n\n"):
            for name in LEAN_START.findall(block):
                start = block.find("/--")
                first = LEAN_START.search(block).start()
                begin = start if 0 <= start < first else first
                line = text.count("\n", 0, offset + begin) + 1
                found.setdefault(name, []).append((path, line, block[begin:].strip("\n")))
            offset += len(block) + 2
    return found


def close(text, start):
    """The index after the brace that closes the first one from `start`."""
    depth = 0
    for match in re.compile(r'//[^\n]*|"(?:\\.|[^"\\])*"|[{}]').finditer(text, start):
        if match[0] == "{":
            depth += 1
        elif match[0] == "}":
            depth -= 1
            if depth == 0:
                return match.end()
    raise SystemExit("unbalanced braces")


def rust_item(reference):
    """A function or type of the Rust source, without its documentation."""
    file, *names = reference.split("::")
    path = ROOT / "src" / file
    text = path.read_text()
    if len(names) == 1 and " " in names[0]:
        spans, pattern = [(0, len(text))], rf"^ *(?:pub(?:\(crate\))? )?{names[0]}\b"
    else:
        pattern = rf"^ *(?:pub(?:\(crate\))? )?(?:const )?fn {names[-1]}\b"
        if len(names) == 1:
            spans = [(0, len(text))]
        else:
            impls = re.finditer(rf"^impl(?:<[^>]*>)? {names[0]}\b[^{{]*{{", text, re.M)
            spans = [(m.start(), close(text, m.start())) for m in impls]
    for low, high in spans:
        match = re.compile(pattern, re.M).search(text, low, high)
        if match:
            body = text[match.start():close(text, match.start())]
            indent = len(body) - len(body.lstrip(" "))
            body = re.sub(rf"^ {{{indent}}}", "", body, flags=re.M)
            return path, text.count("\n", 0, match.start()) + 1, body
    raise SystemExit(f"definitions.py: {reference} is not in the Rust source")


def link(path):
    if path.is_relative_to(HERE):
        return path.relative_to(HERE).as_posix()
    if path.is_relative_to(HERE.parent):
        return "../" + path.relative_to(HERE.parent).as_posix()
    return "../../" + path.relative_to(ROOT).as_posix()


def page():
    links, spec = lean_definitions(LINKS), lean_definitions(SPEC)
    named = {n for _, _, entries in SECTIONS for _, names, _, _ in entries for n in names}
    missing = sorted(set(links) - named - set(PROOF_ONLY))
    if missing:
        raise SystemExit("definitions.py: put these on the page or in PROOF_ONLY: " + ", ".join(missing))
    stale = sorted(set(PROOF_ONLY) - set(links))
    if stale:
        raise SystemExit("definitions.py: PROOF_ONLY names what is gone: " + ", ".join(stale))

    out = [INTRO, "## Contents\n"]
    for title, _, entries in SECTIONS:
        out.append(f"- [{title}](#{title.lower().replace(' ', '-')}): "
                   + ", ".join(f"`{names[-1]}`" for _, names, _, _ in entries))
    out.append("- [Left out](#left-out)\n")
    for title, text, entries in SECTIONS:
        out.append(f"## {title}\n")
        if text:
            out.append(text + "\n")
        for kind, names, items, note in entries:
            rust = [rust_item(item) for item in items]
            out.append("### " + ", ".join(f"`{n}`" for n in names) + "\n")
            out.append(f"**{kind}.** {note}\n")
            blocks, seen = [], set()
            for name in names:
                where = links.get(name) or spec.get(name)
                if not where:
                    raise SystemExit(f"definitions.py: there is no Lean definition {name}")
                if len(where) > 1:
                    raise SystemExit(f"definitions.py: {name} is defined more than once")
                path, _, body = where[0]
                if (path, body) not in seen:
                    seen.add((path, body))
                    blocks.append((path, body))
            files = dict.fromkeys(path for path, _ in blocks)
            out.append("Lean, in " + ", ".join(f"[`{p.name}`]({link(p)})" for p in files) + ":\n")
            out.append("```lean\n" + "\n\n".join(body for _, body in blocks) + "\n```\n")
            files = dict.fromkeys(path for path, _, _ in rust)
            out.append("Rust, in " + ", ".join(f"[`{p.name}`]({link(p)})" for p in files) + ":\n")
            out.append("```rust\n" + "\n\n".join(body for _, _, body in rust) + "\n```\n")
    out.append("## Left out\n")
    out.append("These definitions only carry a proof from one step to the next. The theorems about the\n"
               "public calls do not rest on what they say.\n")
    out.append("| Definition | What it is |\n| --- | --- |")
    out.extend(f"| `{name}` | {why[0].upper() + why[1:] if why[0] != '`' else why} |"
               for name, why in sorted(PROOF_ONLY.items(), key=lambda kv: kv[0].lower()))
    out.append("\nThe error bounds in [`../lean`](../lean) have definitions of their own, about real numbers.\n"
               "[FIXED.md](../lean/FIXED.md) introduces them.")
    return "\n".join(out) + "\n"


def main():
    text = page()
    if "--check" in sys.argv[1:]:
        if not PAGE.exists() or PAGE.read_text() != text:
            raise SystemExit("DEFINITIONS.md is out of date: run python3 verification/extracted/definitions.py")
        print(f"DEFINITIONS.md is up to date: {text.count('```lean')} groups of definitions.")
    else:
        PAGE.write_text(text)
        print(f"Wrote {PAGE.relative_to(ROOT)}: {text.count('```lean')} groups, {text.count(chr(10))} lines.")


if __name__ == "__main__":
    main()
