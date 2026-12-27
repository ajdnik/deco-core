//! Implementation proofs. See verification/README.md for scope and assumptions.
use crate::*;

/// The pressure of any depth at any site: whatever the conversion gives.
fn any_ambient(_: &Environment, _: Meters) -> Bar {
    kani::any()
}

#[kani::proof]
fn gas_constructor_contract() {
    let o2: Fraction = kani::any();
    let he: Fraction = kani::any();
    let whole = u64::from(Fraction::ONE.to_bits());
    let sum = u64::from(o2.to_bits()) + u64::from(he.to_bits());
    let result = Gas::new(o2, he);
    assert_eq!(result.is_ok(), sum <= whole + 1);
    if let Ok(gas) = result {
        assert_eq!(gas.o2(), o2);
        let excess = u32::from(sum > whole);
        assert_eq!(gas.he().to_bits(), he.to_bits() - excess);
        let parts = [gas.o2(), gas.he(), gas.n2()];
        let total: u64 = parts.iter().map(|part| u64::from(part.to_bits())).sum();
        assert_eq!(total, whole);
    }
    kani::cover!(result.is_ok());
    kani::cover!(result.is_ok() && sum > whole, "a step of rounding");
    kani::cover!(result.is_err());
}

#[kani::proof]
fn gradient_constructor_contract() {
    let low: u32 = kani::any();
    let high: u32 = kani::any();
    let result = GradientFactors::from_percent(low, high);
    assert_eq!(result.is_ok(), low <= 100 && high <= 100);
    if let Ok(gf) = result {
        assert_eq!(gf.low(), Fraction::from_percent(low));
        assert_eq!(gf.high(), Fraction::from_percent(high));
        kani::cover!(low > high);
    }
    kani::cover!(result.is_ok());
    kani::cover!(result.is_err());
}

#[kani::proof]
fn scalar_validation_contract() {
    let x: i64 = kani::any();
    assert_eq!(crate::error::nonnegative(x, Field::Depth).is_ok(), x >= 0);
    assert_eq!(crate::error::positive(x, Field::Depth).is_ok(), x > 0);
    let in_range = x > 0 && x <= Bar::MAX.to_bits();
    let pressure = crate::error::pressure(Bar::from_bits(x), Field::Depth);
    assert_eq!(pressure.is_ok(), in_range);
    kani::cover!(x == 0, "zero");
    kani::cover!(x == i64::MIN, "lowest");
    kani::cover!(x == i64::MAX, "highest");
    kani::cover!(x == Bar::MAX.to_bits(), "highest pressure");
}

#[kani::proof]
#[kani::unwind(17)]
fn tissue_accessor_bounds() {
    let tissues =
        Tissues::from_tensions([Bar::ZERO; COMPARTMENTS], [Bar::ZERO; COMPARTMENTS]).unwrap();
    let index: usize = kani::any();
    assert_eq!(tissues.tension(index).is_some(), index < COMPARTMENTS);
    if let Some(tension) = tissues.tension(index) {
        assert_eq!(tension, Bar::ZERO);
    }
    kani::cover!(index == COMPARTMENTS);
    kani::cover!(index == usize::MAX);
}

#[kani::proof]
fn written_prefix_bounds() {
    let buffer = [Stop::default(); 4];
    let len: usize = kani::any();
    kani::assume(len <= buffer.len());
    let input = buffer.get(..len).unwrap();
    let written: usize = kani::any();
    // The planner only ever passes a count it has written, so at most `len`.
    kani::assume(written <= len);
    let prefix = crate::plan::written_prefix(input, written);
    assert_eq!(prefix.len(), written);
    assert_eq!(prefix.as_ptr(), input.as_ptr());
    kani::cover!(written == len);
    kani::cover!(written < len);
}

fn surface_model() -> DecoModel {
    DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    )
}

fn same_state(before: ModelSnapshot, after: ModelSnapshot) {
    assert_eq!(before, after);
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::record_unchecked, unreachable_record)]
fn rejected_record_preserves_state() {
    let mut model: DecoModel = kani::any();
    let before = model.snapshot();
    let depth: Meters = kani::any();
    let duration: Minutes = kani::any();
    kani::assume(depth < Meters::ZERO || duration < Minutes::ZERO);
    assert!(model.record(depth, duration, Gas::AIR).is_err());
    same_state(before, model.snapshot());
    kani::cover!(depth < Meters::ZERO);
    kani::cover!(depth == Meters::new(10) && duration < Minutes::ZERO);
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::record_transit_unchecked, unreachable_transit)]
fn rejected_transit_preserves_state() {
    let mut model: DecoModel = kani::any();
    let before = model.snapshot();
    let from: Meters = kani::any();
    let to: Meters = kani::any();
    let duration: Minutes = kani::any();
    kani::assume(
        from < Meters::ZERO
            || to < Meters::ZERO
            || duration < Minutes::ZERO
            || (duration == Minutes::ZERO && from != to),
    );
    assert!(model.record_transit(from, to, duration, Gas::AIR).is_err());
    same_state(before, model.snapshot());
    kani::cover!(from == Meters::ZERO && to > from && duration == Minutes::ZERO);
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::surface_interval_unchecked, unreachable_surface)]
fn rejected_surface_interval_preserves_state() {
    let mut model: DecoModel = kani::any();
    let before = model.snapshot();
    let duration: Minutes = kani::any();
    kani::assume(duration < Minutes::ZERO);
    assert!(model.surface_interval(duration).is_err());
    same_state(before, model.snapshot());
    kani::cover!(duration == Minutes::from_bits(i64::MIN));
    kani::cover!(duration == Minutes::from_bits(-1));
}

#[kani::proof]
#[kani::stub(DecoModel::validate, unreachable_validate)]
fn snapshot_rejects_unknown_version() {
    let mut snapshot = surface_model().snapshot();
    snapshot.version = kani::any();
    kani::assume(snapshot.version != 2);
    assert_eq!(DecoModel::restore(snapshot), Err(Error::UnsupportedVersion));
    kani::cover!(snapshot.version == 1);
    kani::cover!(snapshot.version == u32::MAX);
}

#[kani::proof]
#[kani::stub(DecoModel::validate, unreachable_validate)]
fn snapshot_rejects_invalid_reference() {
    let mut snapshot = surface_model().snapshot();
    let pressure: Bar = kani::any();
    kani::assume(pressure < snapshot.environment.surface_pressure() || pressure > Bar::MAX);
    snapshot.gradient_reference = Some(pressure);
    assert!(DecoModel::restore(snapshot).is_err());
    kani::cover!(pressure > Bar::MAX);
    kani::cover!(pressure == Bar::from_millibar(1000));
}

#[kani::proof]
#[kani::unwind(65)]
fn surface_snapshot_roundtrip() {
    let before = surface_model().snapshot();
    let restored = DecoModel::restore(before).unwrap();
    same_state(before, restored.snapshot());
}

// These rejecting stubs assert that validation must return before reaching the
// numerical kernel. They cannot make a reachable numerical path succeed.
fn unreachable_record(_: &mut DecoModel, _: Meters, _: Minutes, _: Gas) {
    panic!("rejected record reached numerical update");
}
fn unreachable_transit(_: &mut DecoModel, _: Meters, _: Meters, _: Minutes, _: Gas) {
    panic!("rejected transit reached numerical update");
}
fn unreachable_surface(_: &mut DecoModel, _: Minutes) {
    panic!("rejected surface interval reached numerical update");
}
fn unreachable_validate(_: &DecoModel) -> Result<(), Error> {
    panic!("invalid snapshot metadata reached model validation");
}

// Over-approximate each numerical kernel by any representable resulting state.
// This proves transactional control flow, not correctness of those kernels.
#[allow(dead_code)]
fn arbitrary_record(model: &mut DecoModel, _: Meters, _: Minutes, _: Gas) {
    *model = kani::any();
}
#[allow(dead_code)]
fn arbitrary_transit(model: &mut DecoModel, _: Meters, _: Meters, _: Minutes, _: Gas) {
    *model = kani::any();
}
#[allow(dead_code)]
fn arbitrary_surface(model: &mut DecoModel, _: Minutes) {
    *model = kani::any();
}
#[allow(dead_code)]
fn failed_validation(_: &DecoModel) -> Result<(), Error> {
    Err(Error::NumericalFailure)
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(Environment::ambient_at, any_ambient)]
#[kani::stub(DecoModel::record_unchecked, arbitrary_record)]
#[kani::stub(DecoModel::validate, failed_validation)]
fn record_validation_failure_is_atomic() {
    let mut model: DecoModel = kani::any();
    let before = model.snapshot();
    let depth: Meters = kani::any();
    let duration: Minutes = kani::any();
    kani::assume(duration > Minutes::ZERO);
    let result = model.record(depth, duration, Gas::AIR);
    assert!(result.is_err());
    same_state(before, model.snapshot());
    kani::cover!(result == Err(Error::NumericalFailure));
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(Environment::ambient_at, any_ambient)]
#[kani::stub(DecoModel::record_transit_unchecked, arbitrary_transit)]
#[kani::stub(DecoModel::validate, failed_validation)]
fn transit_validation_failure_is_atomic() {
    let mut model: DecoModel = kani::any();
    let before = model.snapshot();
    let from: Meters = kani::any();
    let to: Meters = kani::any();
    let duration: Minutes = kani::any();
    kani::assume(duration > Minutes::ZERO);
    let result = model.record_transit(from, to, duration, Gas::AIR);
    assert!(result.is_err());
    same_state(before, model.snapshot());
    kani::cover!(result == Err(Error::NumericalFailure));
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::surface_interval_unchecked, arbitrary_surface)]
#[kani::stub(DecoModel::validate, failed_validation)]
fn surface_validation_failure_is_atomic() {
    let mut model: DecoModel = kani::any();
    let before = model.snapshot();
    let duration: Minutes = kani::any();
    kani::assume(duration > Minutes::ZERO);
    assert_eq!(
        model.surface_interval(duration),
        Err(Error::NumericalFailure)
    );
    same_state(before, model.snapshot());
    kani::cover!(
        duration == Minutes::new(1),
        "candidate validation failure after valid duration"
    );
}

#[allow(dead_code)]
fn arbitrary_validation(_: &DecoModel) -> Result<(), Error> {
    if kani::any() {
        Ok(())
    } else {
        Err(Error::NumericalFailure)
    }
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::validate, arbitrary_validation)]
fn accepted_snapshot_preserves_fields() {
    let input: ModelSnapshot = kani::any();
    if let Ok(model) = DecoModel::restore(input) {
        same_state(input, model.snapshot());
        kani::cover!(input.gradient_reference.is_some());
        kani::cover!(input.gradient_reference.is_none());
    }
}

#[kani::proof]
#[kani::unwind(17)]
fn accepted_tissues_have_valid_tensions() {
    let n2: [Bar; COMPARTMENTS] = kani::any();
    let he: [Bar; COMPARTMENTS] = kani::any();
    let result = Tissues::from_tensions(n2, he);
    if let Ok(tissues) = result {
        for (&n, &h) in tissues.nitrogen().iter().zip(tissues.helium()) {
            assert!(n >= Bar::ZERO && h >= Bar::ZERO);
            assert!(n.to_bits() <= Bar::MAX.to_bits() - h.to_bits());
        }
    }
    kani::cover!(result.is_ok());
    kani::cover!(result.is_err());
}

mod planner;

mod blending;
mod gases;
mod gradient;
mod model_state;
mod numerical;
mod oxygen;
