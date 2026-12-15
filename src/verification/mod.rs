//! Implementation proofs. See verification/README.md for scope and assumptions.
use crate::*;

// Bit-pattern inputs include NaNs, infinities, subnormals, and signed zero.
fn float() -> f64 {
    f64::from_bits(kani::any())
}

#[kani::proof]
fn gas_constructor_contract() {
    let o2 = float();
    let he = float();
    let result = Gas::new(o2, he);
    let valid = o2.is_finite() && he.is_finite() && o2 >= 0.0 && he >= 0.0 && o2 + he <= 1.0;
    assert_eq!(result.is_ok(), valid);
    if let Ok(gas) = result {
        assert_eq!(gas.o2().to_bits(), o2.to_bits());
        assert_eq!(gas.he().to_bits(), he.to_bits());
    }
    kani::cover!(result.is_ok());
    kani::cover!(result.is_err());
}

#[kani::proof]
fn gradient_constructor_contract() {
    let low = float();
    let high = float();
    let result = GradientFactors::new(low, high);
    let valid = low.is_finite()
        && high.is_finite()
        && (0.0..=1.0).contains(&low)
        && (0.0..=1.0).contains(&high);
    assert_eq!(result.is_ok(), valid);
    if let Ok(gf) = result {
        assert_eq!(gf.low().to_bits(), low.to_bits());
        assert_eq!(gf.high().to_bits(), high.to_bits());
        kani::cover!(low > high);
    }
    kani::cover!(result.is_ok());
    kani::cover!(result.is_err());
}

#[kani::proof]
fn scalar_validation_contract() {
    let x = float();
    assert_eq!(
        crate::error::nonnegative(x, Field::Depth).is_ok(),
        x.is_finite() && x >= 0.0
    );
    assert_eq!(
        crate::error::positive(x, Field::Depth).is_ok(),
        x.is_finite() && x > 0.0
    );
    kani::cover!(x.to_bits() == 0, "positive zero");
    kani::cover!(x.to_bits() == (1_u64 << 63), "negative zero");
    kani::cover!(x > 0.0 && x.is_subnormal(), "positive subnormal");
    kani::cover!(x < 0.0 && x.is_subnormal(), "negative subnormal");
    kani::cover!(x.is_nan(), "NaN rejected");
    kani::cover!(x.is_infinite(), "infinity rejected");
}

#[kani::proof]
#[kani::unwind(17)]
fn tissue_accessor_bounds() {
    let tissues = Tissues::from_tensions([0.0; COMPARTMENTS], [0.0; COMPARTMENTS]).unwrap();
    let index: usize = kani::any();
    assert_eq!(tissues.tension(index).is_some(), index < COMPARTMENTS);
    if let Some(tension) = tissues.tension(index) {
        assert_eq!(tension, 0.0);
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

// Compare fields by bits: raw symbolic states may contain NaNs and signed zero.
fn same_state(before: ModelSnapshot, after: ModelSnapshot) {
    assert_eq!(before.version, after.version);
    assert_eq!(before.variant, after.variant);
    for (a, b) in before
        .tissues
        .nitrogen()
        .iter()
        .chain(before.tissues.helium())
        .zip(
            after
                .tissues
                .nitrogen()
                .iter()
                .chain(after.tissues.helium()),
        )
    {
        assert_eq!(a.to_bits(), b.to_bits());
    }
    assert!(before.oxygen.same_bits(&after.oxygen));
    assert_eq!(
        before.environment.surface_pressure().get().to_bits(),
        after.environment.surface_pressure().get().to_bits()
    );
    assert_eq!(
        before.environment.meters_per_bar().to_bits(),
        after.environment.meters_per_bar().to_bits()
    );
    assert_eq!(
        before.gradient_factors.low().to_bits(),
        after.gradient_factors.low().to_bits()
    );
    assert_eq!(
        before.gradient_factors.high().to_bits(),
        after.gradient_factors.high().to_bits()
    );
    assert_eq!(
        before.gradient_reference.map(|p| p.get().to_bits()),
        after.gradient_reference.map(|p| p.get().to_bits())
    );
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::record_unchecked, unreachable_record)]
fn rejected_record_preserves_state() {
    let mut model: DecoModel = kani::any();
    let before = model.snapshot();
    let depth = float();
    let duration = float();
    kani::assume(!depth.is_finite() || depth < 0.0 || !duration.is_finite() || duration < 0.0);
    assert!(
        model
            .record(Meters::new(depth), Minutes::new(duration), Gas::AIR)
            .is_err()
    );
    same_state(before, model.snapshot());
    kani::cover!(depth.is_nan());
    kani::cover!(depth == 10.0 && duration < 0.0);
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::record_transit_unchecked, unreachable_transit)]
fn rejected_transit_preserves_state() {
    let mut model: DecoModel = kani::any();
    let before = model.snapshot();
    let from = float();
    let to = float();
    let duration = float();
    kani::assume(
        !from.is_finite()
            || from < 0.0
            || !to.is_finite()
            || to < 0.0
            || !duration.is_finite()
            || duration < 0.0
            || (duration == 0.0 && from != to),
    );
    assert!(
        model
            .record_transit(
                Meters::new(from),
                Meters::new(to),
                Minutes::new(duration),
                Gas::AIR
            )
            .is_err()
    );
    same_state(before, model.snapshot());
    kani::cover!(from == 0.0 && to == 10.0 && duration == 0.0);
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::surface_interval_unchecked, unreachable_surface)]
fn rejected_surface_interval_preserves_state() {
    let mut model: DecoModel = kani::any();
    let before = model.snapshot();
    let duration = float();
    kani::assume(!duration.is_finite() || duration < 0.0);
    assert!(model.surface_interval(Minutes::new(duration)).is_err());
    same_state(before, model.snapshot());
    kani::cover!(duration.is_nan());
    kani::cover!(duration < 0.0);
}

#[kani::proof]
#[kani::stub(DecoModel::validate, unreachable_validate)]
fn snapshot_rejects_unknown_version() {
    let mut snapshot = surface_model().snapshot();
    snapshot.version = kani::any();
    kani::assume(snapshot.version != 1);
    assert_eq!(DecoModel::restore(snapshot), Err(Error::UnsupportedVersion));
    kani::cover!(snapshot.version == 0);
    kani::cover!(snapshot.version == u32::MAX);
}

#[kani::proof]
#[kani::stub(DecoModel::validate, unreachable_validate)]
fn snapshot_rejects_invalid_reference() {
    let mut snapshot = surface_model().snapshot();
    let pressure = float();
    kani::assume(!pressure.is_finite() || pressure < snapshot.environment.surface_pressure().get());
    snapshot.gradient_reference = Some(Bar::new(pressure));
    assert!(DecoModel::restore(snapshot).is_err());
    kani::cover!(pressure.is_nan());
    kani::cover!(pressure == 1.0);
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
#[kani::stub(DecoModel::record_unchecked, arbitrary_record)]
#[kani::stub(DecoModel::validate, failed_validation)]
fn record_validation_failure_is_atomic() {
    let mut model: DecoModel = kani::any();
    let env = model.environment();
    kani::assume(
        env.surface_pressure().is_finite()
            && env.surface_pressure().get() > Bar::WATER_VAPOUR.get(),
    );
    kani::assume(env.meters_per_bar().is_finite() && env.meters_per_bar() > 0.0);
    let before = model.snapshot();
    let depth = Meters::new(float());
    let duration = float();
    kani::assume(duration.is_finite() && duration > 0.0);
    let result = model.record(depth, Minutes::new(duration), Gas::AIR);
    assert!(result.is_err());
    same_state(before, model.snapshot());
    kani::cover!(result == Err(Error::NumericalFailure));
}

#[kani::proof]
#[kani::unwind(33)]
#[kani::stub(DecoModel::record_transit_unchecked, arbitrary_transit)]
#[kani::stub(DecoModel::validate, failed_validation)]
fn transit_validation_failure_is_atomic() {
    let mut model: DecoModel = kani::any();
    let env = model.environment();
    kani::assume(
        env.surface_pressure().is_finite()
            && env.surface_pressure().get() > Bar::WATER_VAPOUR.get(),
    );
    kani::assume(env.meters_per_bar().is_finite() && env.meters_per_bar() > 0.0);
    let before = model.snapshot();
    let from = Meters::new(float());
    let to = Meters::new(float());
    let duration = float();
    kani::assume(duration.is_finite() && duration > 0.0);
    let result = model.record_transit(from, to, Minutes::new(duration), Gas::AIR);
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
    let duration = float();
    kani::assume(duration.is_finite() && duration > 0.0);
    assert_eq!(
        model.surface_interval(Minutes::new(duration)),
        Err(Error::NumericalFailure)
    );
    same_state(before, model.snapshot());
    kani::cover!(
        duration == 1.0,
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
    let n2: [f64; COMPARTMENTS] = kani::any();
    let he: [f64; COMPARTMENTS] = kani::any();
    let result = Tissues::from_tensions(n2, he);
    if let Ok(tissues) = result {
        for (&n, &h) in tissues.nitrogen().iter().zip(tissues.helium()) {
            assert!(n.is_finite() && n >= 0.0);
            assert!(h.is_finite() && h >= 0.0);
            assert!((n + h).is_finite() && n + h >= 0.0);
        }
    }
    kani::cover!(result.is_ok());
    kani::cover!(result.is_err());
}

mod planner;

mod blending;
mod gradient;
mod model_state;
mod numerical;
mod oxygen;
