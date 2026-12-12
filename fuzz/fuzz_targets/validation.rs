#![no_main]

use deco_core::*;
use deco_core_fuzz::{Input, assert_gas, assert_model, assert_oxygen, assert_tissues};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut input = Input::new(data);
    let a = input.float();
    let b = input.float();
    let c = input.float();
    let gas = Gas::new(a, b);
    assert_eq!(
        gas.is_ok(),
        a.is_finite() && b.is_finite() && a >= 0.0 && b >= 0.0 && a + b <= 1.0
    );
    if let Ok(gas) = gas {
        assert_gas(gas);
    }
    assert_eq!(
        GradientFactors::new(a, b).is_ok(),
        a.is_finite() && b.is_finite() && (0.0..=1.0).contains(&a) && (0.0..=1.0).contains(&b)
    );
    assert_eq!(
        Environment::new(Bar::new(a), b).is_ok(),
        a.is_finite() && a > Bar::WATER_VAPOUR.get() && b.is_finite() && b > 0.0
    );

    let gas = input.gas();
    let initial = Tissues::equilibrated(Bar::STANDARD_ATMOSPHERE, Gas::AIR).unwrap();
    let mut tissues = initial;
    if tissues
        .constant_depth(Bar::new(a), gas, Minutes::new(b), Variant::C)
        .is_err()
    {
        assert_eq!(tissues, initial);
    }
    assert_tissues(&tissues);
    let before = tissues;
    if tissues
        .transit(Bar::new(a), Bar::new(b), gas, Minutes::new(c), Variant::C)
        .is_err()
    {
        assert_eq!(tissues, before);
    }
    assert_tissues(&tissues);
    if let Ok(tissues) = Tissues::from_tensions([a; 16], [b; 16]) {
        assert_tissues(&tissues);
    }

    let mut oxygen = OxygenExposure::new();
    oxygen
        .accumulate(Bar::new(1.0), Minutes::new(30.0))
        .unwrap();
    let before = oxygen;
    if oxygen.accumulate(Bar::new(a), Minutes::new(b)).is_err() {
        assert_eq!(oxygen, before);
    }
    assert_oxygen(&oxygen);
    let before = oxygen;
    if oxygen.decay_cns(Minutes::new(c)).is_err() {
        assert_eq!(oxygen, before);
    }
    assert_oxygen(&oxygen);

    let mut rebreather = Rebreather::new(Bar::new(1.3), gas).unwrap();
    let before = rebreather;
    if rebreather.set_setpoint(Bar::new(a)).is_err() {
        assert_eq!(rebreather, before);
    }
    if let Ok(loop_gas) = rebreather.loop_gas(Bar::new(b)) {
        assert_gas(loop_gas);
    }
    assert_eq!(
        rebreather.can_hold_setpoint(Bar::new(b)).is_ok(),
        b.is_finite() && b > 0.0
    );

    let mut model = DecoModel::new(
        Environment::default(),
        Variant::C,
        GradientFactors::default(),
    );
    let before = model;
    if model.record(Meters::new(a), Minutes::new(b), gas).is_err() {
        assert_eq!(model, before);
    }
    assert_model(&model);
    let before = model;
    if model
        .record_transit(Meters::new(a), Meters::new(b), Minutes::new(c), gas)
        .is_err()
    {
        assert_eq!(model, before);
    }
    assert_model(&model);
    let before = model;
    if model.surface_interval(Minutes::new(c)).is_err() {
        assert_eq!(model, before);
    }
    assert_model(&model);
});
