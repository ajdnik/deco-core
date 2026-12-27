//! Bounded control-flow proofs with an explicit two-state ceiling abstraction.
#![allow(dead_code)] // Kani resolves stub references outside ordinary Rust calls.
use super::*;

#[kani::proof]
#[kani::unwind(5)]
fn planner_config_contract() {
    let config = AscentConfig {
        max_iterations: kani::any(),
        max_stop_minutes: kani::any(),
        stop_interval: kani::any(),
        ascent_rate: kani::any(),
        max_ppo2: kani::any(),
        last_stop: kani::any(),
        gas_switch_tolerance: kani::any(),
        surfacing_rate: kani::any(),
        rate_zones: [
            crate::plan::RateZone {
                depth: kani::any(),
                rate: kani::any(),
            },
            crate::plan::RateZone {
                depth: kani::any(),
                rate: kani::any(),
            },
            crate::plan::RateZone {
                depth: kani::any(),
                rate: kani::any(),
            },
        ],
        rate_zone_count: kani::any(),
        min_ppo2: kani::any(),
        gas_switch_minutes: kani::any(),
        require_below_ceiling: kani::any(),
        setpoint_changes: [
            crate::plan::SetpointChange {
                depth: kani::any(),
                setpoint: kani::any(),
            },
            crate::plan::SetpointChange {
                depth: kani::any(),
                setpoint: kani::any(),
            },
            crate::plan::SetpointChange {
                depth: kani::any(),
                setpoint: kani::any(),
            },
        ],
        setpoint_change_count: kani::any(),
        break_on_minutes: kani::any(),
        break_off_minutes: kani::any(),
        break_above_ppo2: kani::any(),
    };
    let positive = |v: i64| v > 0;
    let stop = |d: Meters| d > Meters::ZERO && d <= crate::MAX_STOP_DEPTH;
    let pressure = |p: Bar| p > Bar::ZERO && p <= Bar::MAX;
    let valid = config.max_iterations > 0
        && config.max_iterations <= MAX_PLAN_ITERATIONS
        && config.max_stop_minutes > 0
        && config.max_stop_minutes <= crate::MAX_STOP_MINUTES
        && stop(config.stop_interval)
        && positive(config.ascent_rate.0)
        && pressure(config.max_ppo2)
        && stop(config.last_stop)
        && config.gas_switch_tolerance >= Meters::ZERO
        && config.surfacing_rate.is_none_or(|rate| positive(rate.0))
        && (config.break_on_minutes == 0) == (config.break_off_minutes == 0)
        && positive(config.break_above_ppo2.0)
        && config.setpoint_change_count <= 3
        && config
            .setpoint_changes
            .iter()
            .enumerate()
            .all(|(index, change)| {
                index >= usize::from(config.setpoint_change_count)
                    || (positive(change.depth.0) && pressure(change.setpoint))
            })
        && config.rate_zone_count <= 3
        && config.rate_zones.iter().enumerate().all(|(index, zone)| {
            index >= usize::from(config.rate_zone_count)
                || (positive(zone.depth.0) && positive(zone.rate.0))
        })
        && config.min_ppo2 >= Bar::ZERO
        && config.min_ppo2 <= config.max_ppo2
        && config.gas_switch_minutes <= config.max_stop_minutes;
    let result = config.validate();
    assert_eq!(result.is_ok(), valid);
    kani::cover!(result.is_ok());
    kani::cover!(result.is_err());
}

fn accepted_model(_: &DecoModel) -> Result<(), Error> {
    Ok(())
}

// Moderate GF is the pending state; RAW is the cleared state. These are only
// proof markers: no claim is made that changing GF clears real tissue loading.
fn abstract_ceiling(model: &DecoModel) -> Meters {
    if model.gradient_factors() == GradientFactors::RAW {
        Meters::ZERO
    } else {
        Meters::new(3)
    }
}
fn abstract_in_decompression(model: &DecoModel) -> bool {
    abstract_ceiling(model) > Meters::ZERO
}
fn abstract_transit(
    model: &mut DecoModel,
    from: Meters,
    to: Meters,
    duration: Minutes,
    _: Gas,
) -> Result<(), Error> {
    assert!(from >= to);
    assert!(duration >= Minutes::ZERO);
    // A surface transit must not leave the abstract ceiling outstanding.
    if to == Meters::ZERO {
        assert_eq!(abstract_ceiling(model), Meters::ZERO);
    }
    Ok(())
}
fn clearing_hold(
    model: &mut DecoModel,
    depth: Meters,
    duration: Minutes,
    _: Gas,
) -> Result<(), Error> {
    assert_eq!(depth, Meters::new(6));
    assert_eq!(duration, Minutes::new(1));
    model.set_gradient_factors(GradientFactors::RAW);
    Ok(())
}

// What a trial hold finds: the ceiling one hold later, without the copy of the
// model the real `ceiling_after_on` makes. Symbolic execution of that copy inside
// the search loop is what the planner proofs cannot afford.
fn clears_after_any_hold(
    _: &DecoModel,
    depth: Meters,
    duration: Minutes,
    _: crate::model::Breath,
) -> Result<Meters, Error> {
    assert_eq!(depth, Meters::new(6));
    assert!(duration >= Minutes::new(1));
    Ok(Meters::ZERO)
}
// The ceiling on arriving at the end of a travel leg: never deeper than the
// arrival depth, so the leg is taken as planned.
fn arrives_below_ceiling(
    _: &DecoModel,
    from: Meters,
    to: Meters,
    duration: Minutes,
    _: Gas,
) -> Result<Meters, Error> {
    assert!(from >= to);
    assert!(duration >= Minutes::ZERO);
    Ok(Meters::ZERO)
}
fn never_clears(
    _: &DecoModel,
    _: Meters,
    duration: Minutes,
    _: crate::model::Breath,
) -> Result<Meters, Error> {
    assert!(duration >= Minutes::new(1));
    Ok(Meters::new(3))
}

// One step of the stop-length search, from every state the search can be in:
// nothing longer than `lo` has failed to clear, nothing shorter than `hi` has
// cleared, and the trial lies between them.
#[kani::proof]
fn hold_search_step_narrows_or_settles() {
    let lo: u32 = kani::any();
    let trial: u32 = kani::any();
    let hi: Option<u32> = kani::any();
    let max_stop: u32 = kani::any();
    let cleared: bool = kani::any();
    kani::assume(lo < trial && trial <= max_stop);
    kani::assume(hi.is_none_or(|hi| trial < hi && hi <= max_stop));
    let mut search = crate::plan::HoldSearch { lo, hi, trial };
    let result = search.advance(cleared, max_stop);
    let new_hi = if cleared { Some(trial) } else { hi };
    let new_lo = if cleared { lo } else { trial };
    match (result, new_hi) {
        // Nothing has cleared and the cap is reached.
        (Err(error), None) => {
            assert_eq!(error, PlanError::StopTooLong);
            assert_eq!(trial, max_stop);
        }
        // Still doubling: a strictly longer trial under the cap.
        (Ok(None), None) => {
            assert!(search.lo == trial && search.hi.is_none());
            assert!(search.trial > trial && search.trial <= max_stop);
        }
        // Bisecting: the next trial is strictly inside a narrower bracket.
        (Ok(None), Some(top)) => {
            assert!(search.lo == new_lo && search.hi == Some(top));
            assert!(new_lo < search.trial && search.trial < top);
            assert!(hi.is_none_or(|old| top - new_lo < old - lo));
        }
        // Settled: the hold clears and one minute less was tried and did not.
        (Ok(Some(minutes)), Some(top)) => {
            assert!(minutes == top && top - new_lo == 1 && top <= max_stop);
        }
        _ => panic!("a cleared trial always leaves a bracket"),
    }
    kani::cover!(result == Err(PlanError::StopTooLong));
    kani::cover!(result == Ok(None) && search.hi.is_none());
    kani::cover!(result == Ok(None) && search.hi.is_some());
    kani::cover!(matches!(result, Ok(Some(_))));
}

// The whole planner in the 6 m last-stop scenario, where one minute clears the
// stop. The budget and the room for stops are fixed in each harness: left free,
// they make every step's state symbolic and the proof times out.
fn last_stop_plan(
    budget: u32,
    room: usize,
) -> (Result<(usize, Minutes, Minutes), PlanError>, [Stop; 2]) {
    let model = surface_model();
    let before = model.snapshot();
    let config = AscentConfig {
        max_iterations: budget,
        last_stop: Meters::new(6),
        ..AscentConfig::default()
    };
    let mut buffer = [UNTOUCHED; 2];
    let out = buffer.get_mut(..room).unwrap();
    let result = model
        .plan_ascent(Meters::new(6), &[Gas::AIR], &config, out)
        // Release the buffer borrow: keep only the summary's values.
        .map(|plan| (plan.stops.len(), plan.stop_time, plan.time_to_surface));
    same_state(before, model.snapshot());
    (result, buffer)
}

const UNTOUCHED: Stop = Stop {
    depth: Meters::new(99),
    duration: Minutes::new(99),
    gas: Gas::OXYGEN,
    break_minutes: Minutes::ZERO,
    break_gas: None,
};

fn one_minute_on_air(stop: Stop) -> bool {
    stop.depth == Meters::new(6) && stop.duration == Minutes::new(1) && stop.gas == Gas::AIR
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::ceiling_after_on, clears_after_any_hold)]
#[kani::stub(DecoModel::record, clearing_hold)]
fn planner_writes_the_last_stop_and_surfaces() {
    let (result, buffer) = last_stop_plan(3, 1);
    assert_eq!(result, Ok((1, Minutes::new(1), Minutes::from_secs(96))));
    assert!(one_minute_on_air(buffer[0]));
    assert_eq!(buffer[1], UNTOUCHED);
    kani::cover!(result.is_ok());
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::ceiling_after_on, clears_after_any_hold)]
#[kani::stub(DecoModel::record, clearing_hold)]
fn planner_without_room_reports_the_buffer() {
    // The buffer is checked before the budget that would run out next.
    let (result, buffer) = last_stop_plan(2, 0);
    assert_eq!(result, Err(PlanError::BufferTooSmall));
    assert_eq!(buffer, [UNTOUCHED; 2]);
    kani::cover!(result.is_err());
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::ceiling_after_on, clears_after_any_hold)]
#[kani::stub(DecoModel::record, clearing_hold)]
fn planner_out_of_budget_keeps_the_stops_written() {
    let (result, buffer) = last_stop_plan(2, 2);
    assert_eq!(result, Err(PlanError::BudgetExceeded));
    assert!(one_minute_on_air(buffer[0]));
    assert_eq!(buffer[1], UNTOUCHED);
    kani::cover!(result.is_err());
}

// The whole planner against a ceiling that never clears.
fn endless_stop(budget: u32) -> Result<usize, PlanError> {
    let model = surface_model();
    let before = model.snapshot();
    let config = AscentConfig {
        max_iterations: budget,
        last_stop: Meters::new(6),
        ..AscentConfig::default()
    };
    let mut buffer = [Stop::default(); 2];
    let result = model
        .plan_ascent(Meters::new(6), &[Gas::AIR], &config, &mut buffer)
        // Release the buffer borrow: keep only the outcome.
        .map(|plan| plan.stops.len());
    same_state(before, model.snapshot());
    assert_eq!(buffer, [Stop::default(); 2]);
    result
}

// One travel step plus trials of 1, 2, 4, ... 512 and 600 minutes takes 12
// units; the cap is then reported without spending another.
#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::ceiling_after_on, never_clears)]
fn planner_reports_a_stop_past_the_cap() {
    let result = endless_stop(12);
    assert_eq!(result, Err(PlanError::StopTooLong));
    kani::cover!(result.is_err());
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::ceiling_after_on, never_clears)]
fn planner_persistent_ceiling_exhausts_budget() {
    let result = endless_stop(11);
    assert_eq!(result, Err(PlanError::BudgetExceeded));
    kani::cover!(result.is_err());
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, unreachable_validate)]
fn planner_rejects_invalid_depth_before_model_work() {
    let model: DecoModel = kani::any();
    let before = model.snapshot();
    let depth: Meters = kani::any();
    kani::assume(depth < Meters::ZERO);
    let mut buffer = [Stop::default(); 2];
    let result = model.plan_ascent(depth, &[Gas::AIR], &AscentConfig::default(), &mut buffer);
    assert_eq!(
        result,
        Err(PlanError::Calculation(Error::InvalidInput(
            Field::StartingDepth
        )))
    );
    assert_eq!(buffer, [Stop::default(); 2]);
    same_state(before, model.snapshot());
    kani::cover!(depth == Meters::from_bits(-1));
    kani::cover!(depth == Meters::from_bits(i64::MIN));
}

fn failed_transit(
    model: &mut DecoModel,
    _: Meters,
    _: Meters,
    _: Minutes,
    _: Gas,
) -> Result<(), Error> {
    *model = kani::any();
    Err(Error::NumericalFailure)
}
fn failed_hold(model: &mut DecoModel, _: Meters, _: Minutes, _: Gas) -> Result<(), Error> {
    *model = kani::any();
    Err(Error::NumericalFailure)
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, failed_transit)]
#[kani::stub(DecoModel::record, clearing_hold)]
fn planner_transit_failure_is_propagated() {
    let model = surface_model();
    let before = model.snapshot();
    let len: usize = kani::any();
    kani::assume(len <= 2);
    let mut buffer = [Stop::default(); 2];
    let config = AscentConfig {
        max_iterations: 2,
        last_stop: Meters::new(6),
        ..AscentConfig::default()
    };
    assert_eq!(
        model.plan_ascent(
            Meters::new(6),
            &[Gas::AIR],
            &config,
            buffer.get_mut(..len).unwrap()
        ),
        Err(PlanError::Calculation(Error::NumericalFailure))
    );
    same_state(before, model.snapshot());
    assert_eq!(buffer, [Stop::default(); 2]);
    kani::cover!(len == 0);
    kani::cover!(len == 2);
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::record, failed_hold)]
fn planner_hold_failure_is_propagated() {
    let model = surface_model();
    let before = model.snapshot();
    let len: usize = kani::any();
    kani::assume(len <= 2);
    let mut buffer = [Stop::default(); 2];
    let config = AscentConfig {
        max_iterations: 2,
        last_stop: Meters::new(6),
        ..AscentConfig::default()
    };
    assert_eq!(
        model.plan_ascent(
            Meters::new(6),
            &[Gas::AIR],
            &config,
            buffer.get_mut(..len).unwrap()
        ),
        Err(PlanError::Calculation(Error::NumericalFailure))
    );
    same_state(before, model.snapshot());
    assert_eq!(buffer, [Stop::default(); 2]);
    kani::cover!(len == 0);
    kani::cover!(len == 2);
}

#[kani::proof]
fn planner_iteration_budget_contract() {
    let original: u32 = kani::any();
    let mut budget = original;
    let result = crate::plan::spend_iteration(&mut budget);
    if original == 0 {
        assert_eq!(result, Err(PlanError::BudgetExceeded));
        assert_eq!(budget, original);
    } else {
        assert_eq!(result, Ok(()));
        assert_eq!(budget, original - 1);
    }
    kani::cover!(original == 0);
    kani::cover!(original == u32::MAX);
}

#[kani::proof]
fn planner_hold_trials_grow_to_the_cap() {
    let minutes: u32 = kani::any();
    let max_stop: u32 = kani::any();
    let result = crate::plan::next_trial(minutes, max_stop);
    if minutes >= max_stop {
        assert_eq!(result, Err(PlanError::StopTooLong));
    } else {
        let next = result.unwrap();
        assert!(next > minutes && next <= max_stop);
        // Doubling, unless the cap or the first minute intervenes.
        assert!(next == max_stop || next == 1 || u64::from(next) == 2 * u64::from(minutes));
    }
    kani::cover!(minutes == 599 && max_stop == 600);
    kani::cover!(minutes == 600 && max_stop == 600);
    kani::cover!(minutes == 0 && max_stop == u32::MAX);
}

// The step planner under the same abstraction as the whole-planner harnesses:
// the 6 m last-stop scenario, taken a step at a time.
#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::record, clearing_hold)]
fn stepper_last_stop_travels_holds_and_surfaces() {
    let model = surface_model();
    let before = model.snapshot();
    let config = AscentConfig {
        last_stop: Meters::new(6),
        ..AscentConfig::default()
    };
    let gases = [Gas::AIR];
    let mut planner = model
        .ascent_planner(Meters::new(6), &gases, &config)
        .unwrap();
    assert_eq!(planner.depth(), Meters::new(6));

    // Arrive at the stop the diver is already on; the ceiling is pending.
    assert_eq!(planner.step(&gases), Ok(AscentStep::Working));
    // One trial clears it: a one-minute stop on air.
    let stop = Stop {
        depth: Meters::new(6),
        duration: Minutes::new(1),
        gas: Gas::AIR,
        ..Stop::default()
    };
    assert_eq!(planner.step(&gases), Ok(AscentStep::Stop(stop)));
    // Then the surface.
    let surfaced = planner.step(&gases);
    let Ok(AscentStep::Surfaced(totals)) = surfaced else {
        panic!("the third step surfaces");
    };
    assert_eq!(totals.stop_time, Minutes::new(1));
    assert_eq!(totals.time_to_surface, Minutes::from_secs(96));
    assert!(!totals.started_above_ceiling);
    assert_eq!(planner.depth(), Meters::ZERO);
    // That a finished planner goes on giving the same answer is left to the
    // integration tests: stepping it again here sends this proof from seconds
    // to a timeout.
    // The model the plan was started from is untouched.
    same_state(before, model.snapshot());
    kani::cover!(totals.stop_time == Minutes::new(1));
}

// A step that fails changes nothing, whichever update fails.
#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, failed_transit)]
#[kani::stub(DecoModel::record, clearing_hold)]
fn stepper_failed_transit_changes_nothing() {
    let model = surface_model();
    let config = AscentConfig {
        last_stop: Meters::new(6),
        ..AscentConfig::default()
    };
    let gases = [Gas::AIR];
    let mut planner = model
        .ascent_planner(Meters::new(6), &gases, &config)
        .unwrap();
    let before = planner;
    let failed = Err(PlanError::Calculation(Error::NumericalFailure));
    assert_eq!(planner.step(&gases), failed);
    assert!(planner == before);
    assert_eq!(planner.step(&gases), failed);
    assert!(planner == before);
    kani::cover!(planner.depth() == Meters::new(6));
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::record, failed_hold)]
fn stepper_failed_hold_changes_nothing() {
    let model = surface_model();
    let config = AscentConfig {
        last_stop: Meters::new(6),
        ..AscentConfig::default()
    };
    let gases = [Gas::AIR];
    let mut planner = model
        .ascent_planner(Meters::new(6), &gases, &config)
        .unwrap();
    assert_eq!(planner.step(&gases), Ok(AscentStep::Working));
    let before = planner;
    let failed = Err(PlanError::Calculation(Error::NumericalFailure));
    assert_eq!(planner.step(&gases), failed);
    assert!(planner == before);
    kani::cover!(planner.depth() == Meters::new(6));
}

// Ascent rate and setpoint lookups: for any depth the answer is one of the
// values configured, the deep value below every zone, and the zones in the
// order of their depths.
#[kani::proof]
#[kani::unwind(5)]
fn zone_lookups_return_a_configured_value() {
    let [one, three, six, nine] = [1, 3, 6, 9].map(Meters::new);
    let config = AscentConfig::default()
        .with_ascent_rate(nine)
        .with_ascent_rate_above(Meters::new(21), six)
        .with_ascent_rate_above(nine, three)
        .with_surfacing_rate(one)
        .with_setpoint_from(Meters::new(21), Bar::from_millibar(1300))
        .with_setpoint_from(six, Bar::from_millibar(1600));
    let depth: Meters = kani::any();
    kani::assume(depth >= Meters::ZERO);

    let rate = config.ascent_rate_at(depth);
    assert!(rate == nine || rate == six || rate == three || rate == one);
    assert!((rate == nine) == (depth > Meters::new(21)));
    assert!((rate == one) == (depth <= three));
    assert!((rate == three) == (depth > three && depth <= nine));

    let [deep, held, last] = [1000, 1300, 1600].map(Bar::from_millibar);
    let setpoint = config.setpoint_at(depth, deep);
    assert!(setpoint == deep || setpoint == held || setpoint == last);
    assert!((setpoint == deep) == (depth > Meters::new(21)));
    assert!((setpoint == last) == (depth <= six));

    kani::cover!(rate == nine);
    kani::cover!(rate == six);
    kani::cover!(rate == three);
    kani::cover!(rate == one);
    kani::cover!(setpoint == held);
}
