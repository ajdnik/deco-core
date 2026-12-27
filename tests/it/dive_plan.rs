//! `plan_dive` against the calls it stands for, made one by one.
use deco_core::*;

const SURFACE: Meters = Meters::ZERO;

/// 32% oxygen.
fn ean32() -> Gas {
    Gas::from_percent(32, 0).unwrap()
}

fn model() -> DecoModel {
    DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    )
}

fn level(depth: i64, minutes: i64, gas: Gas) -> Level {
    Level::new(Meters::new(depth), Minutes::new(minutes), gas)
}

/// The error a plan on air and EAN50 fails with.
fn refused(model: &DecoModel, levels: &[Level], config: &DiveConfig) -> PlanError {
    let mut stops = [Stop::default(); 32];
    model
        .plan_dive(levels, &[Gas::AIR, Gas::EAN50], config, &mut stops)
        .unwrap_err()
}

#[test]
fn a_dive_is_its_levels_and_then_an_ascent() {
    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let levels = [
        level(50, 20, Gas::AIR),
        level(30, 10, ean32()),
        level(36, 5, Gas::AIR),
    ];
    let live = model();
    let mut stops = [Stop::default(); 32];
    let dive = live
        .plan_dive(&levels, &gases, &DiveConfig::default(), &mut stops)
        .unwrap();

    // 20 m/min down and 10 m/min up. EAN32 is not breathed below 30 m.
    let mut diver = live;
    let at = |depth| Meters::new(depth);
    diver
        .record_transit(SURFACE, at(50), Minutes::from_millis(150_000), Gas::AIR)
        .unwrap();
    diver
        .record(at(50), Minutes::from_millis(1_050_000), Gas::AIR)
        .unwrap();
    diver
        .record_transit(at(50), at(30), Minutes::new(2), Gas::AIR)
        .unwrap();
    diver.record(at(30), Minutes::new(8), ean32()).unwrap();
    diver
        .record_transit(at(30), at(36), Minutes::from_millis(18_000), Gas::AIR)
        .unwrap();
    diver
        .record(at(36), Minutes::from_millis(282_000), Gas::AIR)
        .unwrap();
    let mut expected = [Stop::default(); 32];
    let ascent = diver
        .plan_ascent(at(36), &gases, &AscentConfig::default(), &mut expected)
        .unwrap();
    assert_eq!(dive.ascent, ascent);
    assert_eq!(dive.bottom_time, Minutes::new(35));
    assert_eq!(dive.run_time, Minutes::new(35) + ascent.time_to_surface);
    assert_eq!(live, model(), "the live model is untouched");
}

#[test]
fn the_model_after_a_dive_is_a_diver_at_the_surface() {
    let gases = [Gas::AIR];
    let levels = [level(30, 30, Gas::AIR)];
    let config = DiveConfig::default();
    let mut stops = [Stop::default(); 32];
    let first = model()
        .plan_dive(&levels, &gases, &config, &mut stops)
        .unwrap();
    let mut after = first.after;
    assert!(!after.in_decompression());
    assert!(after.oxygen().cns_percent() > model().oxygen().cns_percent());
    // The same dive an hour later takes longer.
    let time = first.ascent.time_to_surface;
    after.surface_interval(Minutes::new(60)).unwrap();
    let mut stops = [Stop::default(); 32];
    let second = after
        .plan_dive(&levels, &gases, &config, &mut stops)
        .unwrap();
    assert!(second.ascent.time_to_surface > time);
}

#[test]
fn a_loop_dive_is_its_levels_and_then_a_loop_ascent() {
    let diluent = Gas::from_percent(18, 45).unwrap();
    let low = Rebreather::new(Bar::from_millibar(700), diluent).unwrap();
    let high = Rebreather::new(Bar::from_millibar(1300), diluent).unwrap();
    let (deep, shallow) = (Meters::new(60), Meters::new(40));
    let levels = [
        LoopLevel::new(deep, Minutes::new(3), low),
        LoopLevel::new(deep, Minutes::new(17), high),
        LoopLevel::new(shallow, Minutes::new(10), low),
    ];
    // A setpoint change for the ascent is not one for the levels.
    let ascent =
        AscentConfig::default().with_setpoint_from(Meters::new(6), Bar::from_millibar(1000));
    let config = DiveConfig::default().with_ascent(ascent);
    let mut stops = [Stop::default(); 32];
    let dive = model()
        .plan_loop_dive(&levels, &config, &mut stops)
        .unwrap();

    let mut diver = model();
    diver
        .record_loop_transit(SURFACE, deep, Minutes::new(3), &low)
        .unwrap();
    diver.record_loop(deep, Minutes::new(17), &high).unwrap();
    // The old setpoint until the diver is there.
    diver
        .record_loop_transit(deep, shallow, Minutes::new(2), &high)
        .unwrap();
    diver.record_loop(shallow, Minutes::new(8), &low).unwrap();
    let mut expected = [Stop::default(); 32];
    let plan = diver
        .plan_loop_ascent(shallow, &low, &ascent, &mut expected)
        .unwrap();
    assert_eq!(dive.ascent, plan);
    assert_eq!(dive.bottom_time, Minutes::new(30));
}

#[test]
fn a_gas_is_checked_wherever_it_is_breathed() {
    let config = DiveConfig::default();
    let bottom = Gas::from_percent(10, 60).unwrap();
    // Too little oxygen at the surface, and fine from a travel gas at 30 m.
    let straight = [level(80, 15, bottom)];
    assert_eq!(
        refused(&model(), &straight, &config),
        PlanError::NoBreathableGas
    );
    let staged = [level(30, 2, ean32()), level(80, 15, bottom)];
    let gases = [bottom, Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let mut stops = [Stop::default(); 32];
    assert!(
        model()
            .plan_dive(&staged, &gases, &config, &mut stops)
            .is_ok()
    );
    // Too much oxygen at the level: 1.44 bar, over the working limit only.
    let rich = [level(35, 10, ean32())];
    assert_eq!(refused(&model(), &rich, &config), PlanError::NoGasWithinMod);
    let relaxed = config.with_max_ppo2(MAX_PPO2_DECO);
    assert!(
        model()
            .plan_dive(&rich, &[ean32()], &relaxed, &mut stops)
            .is_ok()
    );
    // A loop is held to the same limit.
    let ccr = Rebreather::new(Bar::from_millibar(1500), Gas::AIR).unwrap();
    let on_loop = [LoopLevel::new(Meters::new(30), Minutes::new(10), ccr)];
    let result = model().plan_loop_dive(&on_loop, &config, &mut stops);
    assert_eq!(result.unwrap_err(), PlanError::NoGasWithinMod);
}

#[test]
fn a_level_must_be_reached_in_time_and_below_the_ceiling() {
    let config = DiveConfig::default();
    let duration = PlanError::Calculation(Error::InvalidInput(Field::Duration));
    // Two minutes to 40 m is just enough at 20 m/min.
    let mut stops = [Stop::default(); 32];
    let bounce = [level(40, 2, Gas::AIR)];
    assert!(
        model()
            .plan_dive(&bounce, &[Gas::AIR], &config, &mut stops)
            .is_ok()
    );
    let slow = config.with_descent_rate(Meters::new(19));
    assert_eq!(refused(&model(), &bounce, &slow), duration);
    assert_eq!(
        refused(&model(), &[level(0, 0, Gas::AIR)], &config),
        duration
    );
    assert_eq!(
        refused(&model(), &[level(-1, 5, Gas::AIR)], &config),
        PlanError::Calculation(Error::InvalidInput(Field::Depth))
    );
    assert_eq!(
        refused(&model(), &[level(200, 500, Gas::AIR)], &config),
        PlanError::Calculation(Error::InvalidInput(Field::Depth))
    );
    let skipped = [level(50, 30, Gas::AIR), level(3, 10, Gas::AIR)];
    assert_eq!(
        refused(&model(), &skipped, &config),
        PlanError::AboveCeiling
    );
}

#[test]
fn settings_and_lists_are_checked_first() {
    let config = DiveConfig::default();
    let field = |field| PlanError::Calculation(Error::InvalidInput(field));
    let levels = [level(30, 20, Gas::AIR)];
    let still = config.with_descent_rate(Meters::ZERO);
    assert_eq!(
        refused(&model(), &levels, &still),
        field(Field::DescentRate)
    );
    let none = config.with_max_ppo2(Bar::ZERO);
    assert_eq!(refused(&model(), &levels, &none), field(Field::MaxPpo2));
    // The least oxygen allowed is above the most.
    let crossed = config.with_max_ppo2(Bar::from_millibar(100));
    assert_eq!(refused(&model(), &levels, &crossed), field(Field::MinPpo2));
    let ascent = config.ascent().with_ascent_rate(Meters::ZERO);
    assert_eq!(
        refused(&model(), &levels, &config.with_ascent(ascent)),
        field(Field::AscentRate)
    );
    assert_eq!(refused(&model(), &[], &config), PlanError::NoLevels);
    assert!(!PlanError::NoLevels.to_string().is_empty());
    let mut stops = [Stop::default(); 1];
    assert_eq!(
        model()
            .plan_loop_dive(&[], &config, &mut stops)
            .unwrap_err(),
        PlanError::NoLevels
    );
    assert_eq!(config.max_ppo2(), MAX_PPO2_WORKING);
    assert_eq!(config.descent_rate(), Meters::new(20));
}
