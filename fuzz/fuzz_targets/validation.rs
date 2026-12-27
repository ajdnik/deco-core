#![no_main]

use deco_core::*;
use deco_core_fuzz::{Input, assert_gas, assert_model, assert_oxygen, assert_tissues};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut input = Input::new(data);
    // Each value serves as the raw steps of whatever is under test.
    let a = input.raw();
    let b = input.raw();
    let c = input.raw();
    let (bar_a, bar_b) = (Bar::from_bits(a), Bar::from_bits(b));
    let (meters_a, meters_b) = (Meters::from_bits(a), Meters::from_bits(b));
    let (minutes_b, minutes_c) = (Minutes::from_bits(b), Minutes::from_bits(c));
    let in_range = |pressure: Bar| pressure > Bar::ZERO && pressure <= Bar::MAX;

    let (part_a, part_b) = (Fraction::from_bits(a as u32), Fraction::from_bits(b as u32));
    let gas = Gas::new(part_a, part_b);
    // One step over the whole is two shares that were each rounded.
    assert_eq!(
        gas.is_ok(),
        u64::from(part_a.to_bits()) + u64::from(part_b.to_bits())
            <= u64::from(Fraction::ONE.to_bits()) + 1
    );
    if let Ok(gas) = gas {
        assert_gas(gas);
    }
    let (percent_a, percent_b) = (a as u32, b as u32);
    assert_eq!(
        GradientFactors::from_percent(percent_a, percent_b).is_ok(),
        percent_a <= 100 && percent_b <= 100
    );
    assert_eq!(
        Environment::new(bar_a, meters_b).is_ok(),
        in_range(bar_a)
            && bar_a > Bar::WATER_VAPOUR
            && (Meters::new(1)..=Meters::new(100)).contains(&meters_b)
    );

    let gas = input.gas();
    for narcotic in [Narcotic::Nitrogen, Narcotic::NitrogenAndOxygen] {
        assert!(gas.equivalent_narcotic_depth(meters_a, narcotic, meters_b) >= Meters::ZERO);
        // Any mix it gives is a gas, and a sensible one is within its limits.
        let water = Meters::from_mm(9000 + (c & 0x7ff));
        let (depth, target) = (
            Meters::from_bits(a & 0xfff_ffff),
            Meters::from_bits(b & 0x3ff_ffff),
        );
        let limit = Bar::from_millibar(1 + (c & 0x7ff));
        if let Some(mix) = Gas::best_mix(meters_a, bar_b, meters_b, narcotic, water) {
            assert_gas(mix);
        }
        let mix = Gas::best_mix(depth, limit, target, narcotic, water).unwrap();
        assert_gas(mix);
        assert!(mix.is_within_mod(depth, limit, water, Meters::ZERO));
        assert!(mix.equivalent_narcotic_depth(depth, narcotic, water) <= target);
    }
    assert!(gas.density(bar_a) <= Gas::OXYGEN.density(bar_a));
    assert!(gas_used(Liters::from_bits(a), bar_b, minutes_c) >= Liters::ZERO);
    let initial = Tissues::equilibrated(Bar::STANDARD_ATMOSPHERE, Gas::AIR).unwrap();
    let mut tissues = initial;
    if tissues
        .constant_depth(bar_a, gas, minutes_b, Variant::C)
        .is_err()
    {
        assert_eq!(tissues, initial);
    }
    assert_tissues(&tissues);
    let before = tissues;
    if tissues
        .transit(bar_a, bar_b, gas, minutes_c, Variant::C)
        .is_err()
    {
        assert_eq!(tissues, before);
    }
    assert_tissues(&tissues);
    if let Ok(tissues) = Tissues::from_tensions([bar_a; 16], [bar_b; 16]) {
        assert_tissues(&tissues);
    }

    let mut oxygen = OxygenExposure::new();
    oxygen
        .accumulate(Bar::from_millibar(1000), Minutes::new(30))
        .unwrap();
    let before = oxygen;
    if oxygen.accumulate(bar_a, minutes_b).is_err() {
        assert_eq!(oxygen, before);
    }
    assert_oxygen(&oxygen);
    let before = oxygen;
    if oxygen.decay_cns(minutes_c).is_err() {
        assert_eq!(oxygen, before);
    }
    assert_oxygen(&oxygen);

    let mut rebreather = Rebreather::new(Bar::from_millibar(1300), gas).unwrap();
    let before = rebreather;
    if rebreather.set_setpoint(bar_a).is_err() {
        assert_eq!(rebreather, before);
    }
    if let Ok(loop_gas) = rebreather.loop_gas(bar_b) {
        assert_gas(loop_gas);
    }
    assert_eq!(rebreather.can_hold_setpoint(bar_b).is_ok(), in_range(bar_b));

    let mut model = DecoModel::new(
        Environment::default(),
        Variant::C,
        GradientFactors::default(),
    );
    let before = model;
    if model.record(meters_a, minutes_b, gas).is_err() {
        assert_eq!(model, before);
    }
    assert_model(&model);
    let before = model;
    if model
        .record_transit(meters_a, meters_b, minutes_c, gas)
        .is_err()
    {
        assert_eq!(model, before);
    }
    assert_model(&model);
    let before = model;
    if model.surface_interval(minutes_c).is_err() {
        assert_eq!(model, before);
    }
    assert_model(&model);
});
