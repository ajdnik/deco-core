//! Bounded control-flow proofs with an explicit two-state ceiling abstraction.
#![allow(dead_code)] // Kani resolves stub references outside ordinary Rust calls.
use super::*;

#[kani::proof]
fn planner_config_contract() {
    let config = AscentConfig {
        max_iterations: kani::any(),
        stop_interval: Meters::new(float()),
        ascent_rate: float(),
        max_ppo2: Bar::new(float()),
        last_stop: Meters::new(float()),
        gas_switch_tolerance: Meters::new(float()),
    };
    let positive = |v: f64| v.is_finite() && v > 0.0;
    let tolerance = config.gas_switch_tolerance.get();
    let valid = config.max_iterations > 0
        && config.max_iterations <= MAX_PLAN_ITERATIONS
        && positive(config.stop_interval.get())
        && positive(config.ascent_rate)
        && positive(config.max_ppo2.get())
        && positive(config.last_stop.get())
        && tolerance.is_finite()
        && tolerance >= 0.0;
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
fn persistent_hold(_: &mut DecoModel, _: Meters, _: Minutes, _: Gas) -> Result<(), Error> {
    Ok(())
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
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
                gas: Gas::AIR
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
#[kani::stub(DecoModel::record, persistent_hold)]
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

// Full-loop experiment timed out; the shared guard is proved below.
#[cfg(kani_expensive)]
#[kani::proof]
#[kani::unwind(602)]
#[kani::stub(DecoModel::validate, accepted_model)]
#[kani::stub(DecoModel::ceiling, abstract_ceiling)]
#[kani::stub(DecoModel::in_decompression, abstract_in_decompression)]
#[kani::stub(DecoModel::record_transit, abstract_transit)]
#[kani::stub(DecoModel::record, persistent_hold)]
fn planner_stop_cap_and_budget_precedence() {
    let model = surface_model();
    let before = model.snapshot();
    let cap_reachable: bool = kani::any();
    // One outer iteration plus 600 one-minute holds consumes 601 units.
    let budget = if cap_reachable { 601 } else { 600 };
    let config = AscentConfig {
        max_iterations: budget,
        last_stop: Meters::new(6.0),
        ..AscentConfig::default()
    };
    let mut buffer = [Stop::default(); 2];
    let result = model.plan_ascent(Meters::new(6.0), &[Gas::AIR], &config, &mut buffer);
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
fn planner_hold_cap_precedes_budget() {
    let minutes: u32 = kani::any();
    let original: u32 = kani::any();
    let mut budget = original;
    let result = crate::plan::check_hold_budget(minutes, &mut budget);
    if minutes >= 600 {
        assert_eq!(result, Err(PlanError::StopTooLong));
        assert_eq!(budget, original);
    } else if original == 0 {
        assert_eq!(result, Err(PlanError::BudgetExceeded));
        assert_eq!(budget, original);
    } else {
        assert_eq!(result, Ok(()));
        assert_eq!(budget, original - 1);
    }
    kani::cover!(minutes == 599 && original == 0);
    kani::cover!(minutes == 600 && original == 0);
    kani::cover!(minutes == 599 && original == 1);
}
