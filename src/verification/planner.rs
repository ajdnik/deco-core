//! Bounded control-flow proofs with an explicit two-state ceiling abstraction.
#![allow(dead_code)] // Kani resolves stub references outside ordinary Rust calls.
use super::*;

#[kani::proof]
#[kani::unwind(5)]
fn planner_config_contract() {
    let config = AscentConfig {
        max_iterations: kani::any(),
        max_stop_minutes: kani::any(),
        stop_interval: Meters::new(float()),
        ascent_rate: float(),
        max_ppo2: Bar::new(float()),
        last_stop: Meters::new(float()),
        gas_switch_tolerance: Meters::new(float()),
        surfacing_rate: kani::any(),
        rate_zones: [
            crate::plan::RateZone {
                depth: Meters::new(float()),
                rate: float(),
            },
            crate::plan::RateZone {
                depth: Meters::new(float()),
                rate: float(),
            },
            crate::plan::RateZone {
                depth: Meters::new(float()),
                rate: float(),
            },
        ],
        rate_zone_count: kani::any(),
        min_ppo2: Bar::new(float()),
        gas_switch_minutes: kani::any(),
        require_below_ceiling: kani::any(),
        setpoint_changes: [
            crate::plan::SetpointChange {
                depth: Meters::new(float()),
                setpoint: Bar::new(float()),
            },
            crate::plan::SetpointChange {
                depth: Meters::new(float()),
                setpoint: Bar::new(float()),
            },
            crate::plan::SetpointChange {
                depth: Meters::new(float()),
                setpoint: Bar::new(float()),
            },
        ],
        setpoint_change_count: kani::any(),
        break_on_minutes: kani::any(),
        break_off_minutes: kani::any(),
        break_above_ppo2: Bar::new(float()),
    };
    let positive = |v: f64| v.is_finite() && v > 0.0;
    let tolerance = config.gas_switch_tolerance.get();
    let least = config.min_ppo2.get();
    let valid = config.max_iterations > 0
        && config.max_iterations <= MAX_PLAN_ITERATIONS
        && config.max_stop_minutes > 0
        && config.max_stop_minutes <= crate::MAX_STOP_MINUTES
        && positive(config.stop_interval.get())
        && positive(config.ascent_rate)
        && positive(config.max_ppo2.get())
        && positive(config.last_stop.get())
        && tolerance.is_finite()
        && tolerance >= 0.0
        && config.surfacing_rate.is_none_or(positive)
        && (config.break_on_minutes == 0) == (config.break_off_minutes == 0)
        && positive(config.break_above_ppo2.get())
        && config.setpoint_change_count <= 3
        && config
            .setpoint_changes
            .iter()
            .enumerate()
            .all(|(index, change)| {
                index >= usize::from(config.setpoint_change_count)
                    || (positive(change.depth.get()) && positive(change.setpoint.get()))
            })
        && config.rate_zone_count <= 3
        && config.rate_zones.iter().enumerate().all(|(index, zone)| {
            index >= usize::from(config.rate_zone_count)
                || (positive(zone.depth.get()) && positive(zone.rate))
        })
        && least.is_finite()
        && least >= 0.0
        && least <= config.max_ppo2.get()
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
        Meters::new(3.0)
    }
}
fn abstract_in_decompression(model: &DecoModel) -> bool {
    abstract_ceiling(model).get() > 0.0
}
fn abstract_transit(
    model: &mut DecoModel,
    from: Meters,
    to: Meters,
    duration: Minutes,
    _: Gas,
) -> Result<(), Error> {
    assert!(from >= to);
    assert!(duration.get() >= 0.0);
    // A surface transit must not leave the abstract ceiling outstanding.
    if to.get() == 0.0 {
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
    assert_eq!(depth, Meters::new(6.0));
    assert_eq!(duration, Minutes::new(1.0));
    model.set_gradient_factors(GradientFactors::RAW);
    Ok(())
}

// What a trial hold finds: the ceiling one hold later, without the copy of the
// model the real `ceiling_after` makes. Symbolic execution of that copy inside
// the search loop is what the planner proofs cannot afford.
fn clears_after_any_hold(
    _: &DecoModel,
    depth: Meters,
    duration: Minutes,
    _: Gas,
) -> Result<Meters, Error> {
    assert_eq!(depth, Meters::new(6.0));
    assert!(duration.get() >= 1.0);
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
    assert!(duration.get() >= 0.0);
    Ok(Meters::ZERO)
}
fn never_clears(_: &DecoModel, _: Meters, duration: Minutes, _: Gas) -> Result<Meters, Error> {
    assert!(duration.get() >= 1.0);
    Ok(Meters::new(3.0))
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

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::ceiling_after, clears_after_any_hold)]
#[kani::stub(DecoModel::record, clearing_hold)]
fn planner_last_stop_buffer_and_summary() {
    let model = surface_model();
    let before = model.snapshot();
    let budget: u32 = kani::any();
    kani::assume((1..=4).contains(&budget));
    let len: usize = kani::any();
    kani::assume(len <= 2);
    let config = AscentConfig {
        max_iterations: budget,
        last_stop: Meters::new(6.0),
        ..AscentConfig::default()
    };
    let sentinel = Stop {
        depth: Meters::new(99.0),
        duration: Minutes::new(99.0),
        gas: Gas::OXYGEN,
        ..Stop::default()
    };
    let mut buffer = [sentinel; 2];
    let result = model
        .plan_ascent(
            Meters::new(6.0),
            &[Gas::AIR],
            &config,
            buffer.get_mut(..len).unwrap(),
        )
        // Release the buffer borrow: keep only the summary's values.
        .map(|summary| {
            (
                summary.stops.len(),
                summary.stop_time,
                summary.time_to_surface,
            )
        });
    same_state(before, model.snapshot());
    if budget == 1 {
        assert_eq!(result, Err(PlanError::BudgetExceeded));
        assert_eq!(buffer, [sentinel; 2]);
    } else if len == 0 {
        assert_eq!(result, Err(PlanError::BufferTooSmall));
        assert_eq!(buffer, [sentinel; 2]);
    } else {
        let stop = buffer.first().unwrap();
        assert_eq!(
            *stop,
            Stop {
                depth: Meters::new(6.0),
                duration: Minutes::new(1.0),
                gas: Gas::AIR,
                ..Stop::default()
            }
        );
        assert_eq!(*buffer.last().unwrap(), sentinel);
        if budget == 2 {
            assert_eq!(result, Err(PlanError::BudgetExceeded));
        } else {
            let (stop_count, stop_time, time_to_surface) = result.unwrap();
            assert_eq!(stop_count, 1);
            assert_eq!(stop_time, Minutes::new(1.0));
            assert_eq!(time_to_surface, Minutes::new(1.6));
        }
    }
    kani::cover!(result.is_ok());
    kani::cover!(result == Err(PlanError::BufferTooSmall));
    kani::cover!(result == Err(PlanError::BudgetExceeded));
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::ceiling_after_transit, arrives_below_ceiling)]
#[kani::stub(DecoModel::ceiling_after, never_clears)]
fn planner_persistent_ceiling_exhausts_budget() {
    let model = surface_model();
    let before = model.snapshot();
    let budget: u32 = kani::any();
    kani::assume((1..=4).contains(&budget));
    let config = AscentConfig {
        max_iterations: budget,
        last_stop: Meters::new(6.0),
        ..AscentConfig::default()
    };
    let mut buffer = [Stop::default(); 2];
    assert_eq!(
        model.plan_ascent(Meters::new(6.0), &[Gas::AIR], &config, &mut buffer),
        Err(PlanError::BudgetExceeded)
    );
    assert_eq!(buffer, [Stop::default(); 2]);
    same_state(before, model.snapshot());
    kani::cover!(budget == 4);
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, unreachable_validate)]
fn planner_rejects_invalid_depth_before_model_work() {
    let model: DecoModel = kani::any();
    let before = model.snapshot();
    let depth = float();
    kani::assume(!depth.is_finite() || depth < 0.0);
    let mut buffer = [Stop::default(); 2];
    let result = model.plan_ascent(
        Meters::new(depth),
        &[Gas::AIR],
        &AscentConfig::default(),
        &mut buffer,
    );
    assert_eq!(
        result,
        Err(PlanError::Calculation(Error::InvalidInput(
            Field::StartingDepth
        )))
    );
    assert_eq!(buffer, [Stop::default(); 2]);
    same_state(before, model.snapshot());
    kani::cover!(depth.is_nan());
    kani::cover!(depth < 0.0);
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
        last_stop: Meters::new(6.0),
        ..AscentConfig::default()
    };
    assert_eq!(
        model.plan_ascent(
            Meters::new(6.0),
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
        last_stop: Meters::new(6.0),
        ..AscentConfig::default()
    };
    assert_eq!(
        model.plan_ascent(
            Meters::new(6.0),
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
#[kani::stub(DecoModel::ceiling_after, never_clears)]
fn planner_stop_cap_and_budget_precedence() {
    let model = surface_model();
    let before = model.snapshot();
    let cap_reachable: bool = kani::any();
    // One outer iteration plus trials of 1, 2, 4, ... 512 and 600 minutes
    // consumes 12 units; the cap is then reported without spending another.
    let budget = if cap_reachable { 12 } else { 11 };
    let config = AscentConfig {
        max_iterations: budget,
        last_stop: Meters::new(6.0),
        ..AscentConfig::default()
    };
    let mut buffer = [Stop::default(); 2];
    let result = model
        .plan_ascent(Meters::new(6.0), &[Gas::AIR], &config, &mut buffer)
        // Release the buffer borrow: keep only the outcome.
        .map(|summary| summary.stops.len());
    assert_eq!(
        result,
        Err(if cap_reachable {
            PlanError::StopTooLong
        } else {
            PlanError::BudgetExceeded
        })
    );
    same_state(before, model.snapshot());
    assert_eq!(buffer, [Stop::default(); 2]);
    kani::cover!(result == Err(PlanError::StopTooLong));
    kani::cover!(result == Err(PlanError::BudgetExceeded));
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
        last_stop: Meters::new(6.0),
        ..AscentConfig::default()
    };
    let gases = [Gas::AIR];
    let mut planner = model
        .ascent_planner(Meters::new(6.0), &gases, &config)
        .unwrap();
    assert_eq!(planner.depth(), Meters::new(6.0));

    // Arrive at the stop the diver is already on; the ceiling is pending.
    assert_eq!(planner.step(&gases), Ok(AscentStep::Working));
    // One trial clears it: a one-minute stop on air.
    let stop = Stop {
        depth: Meters::new(6.0),
        duration: Minutes::new(1.0),
        gas: Gas::AIR,
        ..Stop::default()
    };
    assert_eq!(planner.step(&gases), Ok(AscentStep::Stop(stop)));
    // Then the surface.
    let surfaced = planner.step(&gases);
    let Ok(AscentStep::Surfaced(totals)) = surfaced else {
        panic!("the third step surfaces");
    };
    assert_eq!(totals.stop_time, Minutes::new(1.0));
    assert_eq!(totals.time_to_surface, Minutes::new(1.6));
    assert!(!totals.started_above_ceiling);
    assert_eq!(planner.depth(), Meters::ZERO);
    // That a finished planner goes on giving the same answer is left to the
    // integration tests: stepping it again here sends this proof from seconds
    // to a timeout.
    // The model the plan was started from is untouched.
    same_state(before, model.snapshot());
    kani::cover!(totals.stop_time == Minutes::new(1.0));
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
        last_stop: Meters::new(6.0),
        ..AscentConfig::default()
    };
    let gases = [Gas::AIR];
    let mut planner = model
        .ascent_planner(Meters::new(6.0), &gases, &config)
        .unwrap();
    let before = planner;
    let failed = Err(PlanError::Calculation(Error::NumericalFailure));
    assert_eq!(planner.step(&gases), failed);
    assert!(planner == before);
    assert_eq!(planner.step(&gases), failed);
    assert!(planner == before);
    kani::cover!(planner.depth() == Meters::new(6.0));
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
        last_stop: Meters::new(6.0),
        ..AscentConfig::default()
    };
    let gases = [Gas::AIR];
    let mut planner = model
        .ascent_planner(Meters::new(6.0), &gases, &config)
        .unwrap();
    assert_eq!(planner.step(&gases), Ok(AscentStep::Working));
    let before = planner;
    let failed = Err(PlanError::Calculation(Error::NumericalFailure));
    assert_eq!(planner.step(&gases), failed);
    assert!(planner == before);
    kani::cover!(planner.depth() == Meters::new(6.0));
}

// Ascent rate and setpoint lookups: for any depth the answer is one of the
// values configured, the deep value below every zone, and the zones in the
// order of their depths.
#[kani::proof]
#[kani::unwind(5)]
fn zone_lookups_return_a_configured_value() {
    let config = AscentConfig::default()
        .with_ascent_rate(9.0)
        .with_ascent_rate_above(Meters::new(21.0), 6.0)
        .with_ascent_rate_above(Meters::new(9.0), 3.0)
        .with_surfacing_rate(1.0)
        .with_setpoint_from(Meters::new(21.0), Bar::new(1.3))
        .with_setpoint_from(Meters::new(6.0), Bar::new(1.6));
    let depth = float();
    kani::assume(depth.is_finite() && depth >= 0.0);
    let at = Meters::new(depth);

    let rate = config.ascent_rate_at(at);
    assert!(rate == 9.0 || rate == 6.0 || rate == 3.0 || rate == 1.0);
    assert!((rate == 9.0) == (depth > 21.0));
    assert!((rate == 1.0) == (depth <= 3.0));
    assert!((rate == 3.0) == (depth > 3.0 && depth <= 9.0));

    let deep = Bar::new(1.0);
    let setpoint = config.setpoint_at(at, deep).get();
    assert!(setpoint == 1.0 || setpoint == 1.3 || setpoint == 1.6);
    assert!((setpoint == 1.0) == (depth > 21.0));
    assert!((setpoint == 1.6) == (depth <= 6.0));

    kani::cover!(rate == 9.0);
    kani::cover!(rate == 6.0);
    kani::cover!(rate == 3.0);
    kani::cover!(rate == 1.0);
    kani::cover!(setpoint == 1.3);
}
