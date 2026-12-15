//! Every public update of `DecoModel` is atomic: it works on a copy, validates
//! the copy, and commits only what the validator accepted.
//!
//! The numerical work behind each update is replaced by a stub free to leave the
//! copy in any state, and the validator by one that accepts exactly the states
//! carrying a marker. So these harnesses say nothing about the numbers; they
//! show the update's plumbing: an error leaves the model bit for bit as it was,
//! and a success leaves it either untouched or in a state the validator
//! accepted. Inputs are arbitrary bit patterns and the starting state is
//! arbitrary, valid or not, at a sea-level saltwater site.
#![allow(dead_code)] // Kani resolves stub references outside ordinary Rust calls.

use super::{float, same_state};
use crate::*;

/// The validator's verdict: only states with these gradient factors pass.
fn marked(model: &DecoModel) -> bool {
    model.gradient_factors() == GradientFactors::MODERATE
}

fn marked_valid(model: &DecoModel) -> Result<(), Error> {
    if marked(model) {
        Ok(())
    } else {
        Err(Error::NumericalFailure)
    }
}

fn scramble_hold(model: &mut DecoModel, _: Bar, _: Minutes, _: Gas) {
    *model = kani::any();
}

fn scramble_ramp(model: &mut DecoModel, _: Bar, _: Bar, _: Minutes, _: Gas) {
    *model = kani::any();
}

fn scramble_loop_hold(model: &mut DecoModel, _: Bar, _: Minutes, _: &Rebreather) {
    *model = kani::any();
}

fn scramble_loop_ramp(model: &mut DecoModel, _: Bar, _: Bar, _: Minutes, _: &Rebreather) {
    *model = kani::any();
}

// The real refresh never leaves a reference shallower than the surface, and
// `set_environment` asserts as much; clearing it keeps that and scrambles the rest.
fn scramble_refresh(model: &mut DecoModel) {
    *model = kani::any();
    model.reset_gradient_reference();
}

/// The update's result against the state it started from.
fn atomic(before: DecoModel, after: DecoModel, result: Result<(), Error>) {
    match result {
        Err(_) => same_state(before.snapshot(), after.snapshot()),
        Ok(()) => {
            if !marked(&after) {
                same_state(before.snapshot(), after.snapshot());
            }
        }
    }
    kani::cover!(result.is_ok() && marked(&after));
    kani::cover!(result.is_err());
}

fn loop_unit() -> Rebreather {
    Rebreather::new(Bar::new(1.3), Gas::AIR).unwrap()
}

/// One harness per public update, with the stubs it needs.
macro_rules! atomic_update {
    ($name:ident, |$model:ident| $call:expr) => {
        #[kani::proof]
        #[kani::stub(DecoModel::validate, marked_valid)]
        #[kani::stub(DecoModel::hold_unchecked, scramble_hold)]
        #[kani::stub(DecoModel::ramp_unchecked, scramble_ramp)]
        #[kani::stub(DecoModel::hold_loop_unchecked, scramble_loop_hold)]
        #[kani::stub(DecoModel::ramp_loop_unchecked, scramble_loop_ramp)]
        #[kani::stub(DecoModel::refresh_gradient_reference, scramble_refresh)]
        fn $name() {
            let before: DecoModel = kani::any();
            // Any loading, oxygen clocks, factors and reference, at a real site:
            // an arbitrary site's zero density would turn depths into NaN.
            kani::assume(before.environment() == &Environment::SEA_LEVEL_SALT);
            let mut $model = before;
            let result = $call;
            atomic(before, $model, result);
        }
    };
}

atomic_update!(record_is_atomic, |m| m.record(
    Meters::new(float()),
    Minutes::new(float()),
    Gas::AIR
));
atomic_update!(record_pressure_is_atomic, |m| m.record_pressure(
    Bar::new(float()),
    Minutes::new(float()),
    Gas::AIR
));
atomic_update!(record_transit_is_atomic, |m| m.record_transit(
    Meters::new(float()),
    Meters::new(float()),
    Minutes::new(float()),
    Gas::AIR
));
atomic_update!(record_transit_pressure_is_atomic, |m| m
    .record_transit_pressure(
        Bar::new(float()),
        Bar::new(float()),
        Minutes::new(float()),
        Gas::AIR
    ));
atomic_update!(surface_interval_is_atomic, |m| m
    .surface_interval(Minutes::new(float())));
atomic_update!(surface_interval_on_is_atomic, |m| m
    .surface_interval_on(Minutes::new(float()), Gas::OXYGEN));
atomic_update!(surface_interval_at_is_atomic, |m| m.surface_interval_at(
    Bar::new(float()),
    Minutes::new(float()),
    Gas::AIR
));
atomic_update!(record_loop_is_atomic, |m| m.record_loop(
    Meters::new(float()),
    Minutes::new(float()),
    &loop_unit()
));
atomic_update!(record_loop_pressure_is_atomic, |m| m.record_loop_pressure(
    Bar::new(float()),
    Minutes::new(float()),
    &loop_unit()
));
atomic_update!(record_loop_transit_is_atomic, |m| m.record_loop_transit(
    Meters::new(float()),
    Meters::new(float()),
    Minutes::new(float()),
    &loop_unit()
));
atomic_update!(record_loop_transit_pressure_is_atomic, |m| m
    .record_loop_transit_pressure(
        Bar::new(float()),
        Bar::new(float()),
        Minutes::new(float()),
        &loop_unit()
    ));
atomic_update!(set_environment_is_atomic, |m| m
    .set_environment(kani::any()));
