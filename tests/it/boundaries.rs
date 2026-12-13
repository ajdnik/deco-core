use crate::common::*;
use deco_core::*;

#[test]
fn rebreather_setpoint_changes_are_atomic_and_affect_loop_gas() {
    let diluent = Gas::trimix(0.20, 0.40).unwrap();
    let mut loop_ = Rebreather::new(Bar::new(1.2), diluent).unwrap();
    assert_eq!(loop_.diluent(), diluent);
    assert_eq!(loop_.setpoint(), Bar::new(1.2));
    let gas = loop_.loop_gas(Bar::new(4.0)).unwrap();
    approx(gas.o2(), 0.30);
    approx(gas.he(), 0.35);
    approx(gas.n2(), 0.35);
    loop_.set_setpoint(Bar::new(1.6)).unwrap();
    assert_eq!(loop_.setpoint(), Bar::new(1.6));
    assert_eq!(loop_.diluent(), diluent);
    approx(loop_.loop_gas(Bar::new(4.0)).unwrap().o2(), 0.40);
    let before = loop_;
    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            loop_.set_setpoint(Bar::new(bad)),
            Err(Error::InvalidInput(Field::Setpoint))
        );
        assert_eq!(loop_, before);
        assert_eq!(
            loop_.loop_gas(Bar::new(bad)),
            Err(Error::InvalidInput(Field::AmbientPressure))
        );
        assert_eq!(
            loop_.can_hold_setpoint(Bar::new(bad)),
            Err(Error::InvalidInput(Field::AmbientPressure))
        );
    }
}

#[test]
fn gradient_surface_endpoint_preserves_small_high_values() {
    for high in [f64::from_bits(1), 1e-20] {
        let gf = GradientFactors::new(1.0, high).unwrap();
        assert_eq!(gf.at(Bar::new(1.0), Bar::new(4.0), Bar::new(1.0)), high);
        assert_eq!(gf.at(Bar::new(0.0), Bar::new(4.0), Bar::new(1.0)), high);
    }
}

#[test]
fn rebreather_clamps_at_surface_and_diluent_limits() {
    let diluent = Gas::trimix(0.20, 0.40).unwrap();
    let loop_ = Rebreather::new(Bar::new(1.0), diluent).unwrap();
    for (ambient, can_hold, oxygen) in [
        (0.8, false, 1.0),
        (1.0, true, 1.0),
        (5.0, true, 0.2),
        (6.0, false, 0.2),
    ] {
        assert_eq!(loop_.can_hold_setpoint(Bar::new(ambient)), Ok(can_hold));
        approx(loop_.loop_gas(Bar::new(ambient)).unwrap().o2(), oxygen);
    }
    let pure_oxygen = Rebreather::new(Bar::new(1.0), Gas::OXYGEN).unwrap();
    for ambient in [0.8, 1.0, 5.0] {
        assert_eq!(pure_oxygen.loop_gas(Bar::new(ambient)), Ok(Gas::OXYGEN));
        assert_eq!(
            pure_oxygen.can_hold_setpoint(Bar::new(ambient)),
            Ok(ambient == 1.0)
        );
    }
}

#[test]
fn density_and_site_conversions_preserve_pressure_and_depth() {
    approx(meters_per_bar_from_density(1000.0), 10.197162129779283);
    approx(meters_per_bar_from_density(1030.0), 9.900157407552703);
    for env in [
        Environment::SEA_LEVEL_SALT,
        Environment::SEA_LEVEL_FRESH,
        Environment::fresh_at_altitude(Meters::new(2400.0)).unwrap(),
    ] {
        for depth in [-2.0, 0.0, 10.0, 100.0] {
            approx(
                env.depth_at(env.ambient_at(Meters::new(depth))).get(),
                depth,
            );
        }
        assert_eq!(env.ambient_at(Meters::ZERO), env.surface_pressure());
    }
    assert_eq!(atmospheric_pressure(Meters::new(50_000.0)), Bar::ZERO);
    assert_eq!(
        Environment::fresh_at_altitude(Meters::new(50_000.0)),
        Err(Error::InvalidInput(Field::SurfacePressure))
    );
    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            Environment::new(Bar::STANDARD_ATMOSPHERE, bad),
            Err(Error::InvalidInput(Field::MetersPerBar))
        );
    }
}

#[test]
fn mod_selection_handles_oxygen_free_mixes_and_equal_richness() {
    assert_eq!(Gas::default(), Gas::AIR);
    let helium = Gas::new(0.0, 1.0).unwrap();
    assert_eq!(helium.max_operating_depth(MAX_PPO2_DECO, 10.0), None);
    assert!(helium.is_within_mod(Meters::new(100.0), MAX_PPO2_DECO, 10.0, Meters::ZERO));
    let env = Environment::default();
    assert_eq!(
        richest_gas_within_mod(&[], Meters::ZERO, MAX_PPO2_DECO, Meters::ZERO, &env),
        None
    );
    assert_eq!(
        richest_gas_within_mod(
            &[Gas::OXYGEN],
            Meters::new(10.0),
            MAX_PPO2_DECO,
            Meters::ZERO,
            &env
        ),
        None
    );
    let trimix = Gas::trimix(0.21, 0.35).unwrap();
    // Equal oxygen fractions keep the first gas, including when a leaner gas follows.
    assert_eq!(
        richest_gas_within_mod(
            &[trimix, Gas::AIR, helium],
            Meters::new(30.0),
            MAX_PPO2_DECO,
            Meters::ZERO,
            &env
        ),
        Some(trimix)
    );
}

#[test]
fn gradient_factors_interpolate_and_clamp_at_both_ends() {
    let gf = GradientFactors::new(0.4, 0.8).unwrap();
    assert_eq!(gf.low(), 0.4);
    assert_eq!(gf.high(), 0.8);
    for (pressure, expected) in [(0.5, 0.8), (1.0, 0.8), (2.0, 0.6), (3.0, 0.4), (4.0, 0.4)] {
        approx(
            gf.at(Bar::new(pressure), Bar::new(3.0), Bar::new(1.0)),
            expected,
        );
    }
    for reference in [0.5, 1.0] {
        assert_eq!(
            gf.at(Bar::new(2.0), Bar::new(reference), Bar::new(1.0)),
            0.8
        );
    }
    for (low, high) in [
        (-0.1, 0.8),
        (0.4, -0.1),
        (1.1, 0.8),
        (0.4, 1.1),
        (f64::NAN, 0.8),
        (0.4, f64::INFINITY),
    ] {
        assert!(GradientFactors::new(low, high).is_err());
    }
}

#[test]
fn changing_gradient_factors_keeps_the_deep_reference_until_reset() {
    let mut model = loaded();
    let before = model.snapshot();
    let reference = before.gradient_reference.unwrap();
    assert_eq!(model.variant(), Variant::C);
    assert_eq!(model.gradient_factors(), GradientFactors::MODERATE);
    model.set_gradient_factors(GradientFactors::CONSERVATIVE);
    assert_eq!(model.gradient_factors(), GradientFactors::CONSERVATIVE);
    assert_eq!(model.snapshot().gradient_reference, Some(reference));
    assert_eq!(model.tissues(), &before.tissues);
    assert_eq!(model.oxygen(), &before.oxygen);
    approx(model.gradient_factor_at(reference), 0.3);
    approx(
        model.gradient_factor_at(model.environment().surface_pressure()),
        0.7,
    );
    model.reset_gradient_reference();
    assert_eq!(model.snapshot().gradient_reference, None);
    approx(model.gradient_factor_at(reference), 0.7);
}

#[test]
fn zero_length_surface_interval_and_transit_preserve_the_snapshot() {
    let mut model = loaded();
    let before = model.snapshot();
    model.surface_interval(Minutes::ZERO).unwrap();
    model
        .record_transit(
            Meters::new(40.0),
            Meters::new(40.0),
            Minutes::ZERO,
            Gas::AIR,
        )
        .unwrap();
    assert_eq!(model.snapshot(), before);
    let mut invalid = before;
    invalid.gradient_reference = Some(Bar::new(0.5));
    assert_eq!(
        DecoModel::restore(invalid),
        Err(Error::InvalidInput(Field::GradientReference))
    );
}

#[test]
fn oxygen_thresholds_interpolation_and_recovery() {
    use deco_core::cns_limit_minutes;
    for p in [-1.0, 0.49, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(cns_limit_minutes(Bar::new(p)), None);
    }
    for (p, minutes) in [
        (0.5, 720.0),
        (0.55, 720.0),
        (0.65, 645.0),
        (1.45, 135.0),
        (1.6, 45.0),
        (2.0, 45.0),
    ] {
        approx(cns_limit_minutes(Bar::new(p)).unwrap().get(), minutes);
    }
    let mut oxygen = OxygenExposure::new();
    oxygen
        .accumulate(Bar::new(1.0), Minutes::new(30.0))
        .unwrap();
    approx(oxygen.cns_percent(), 10.0);
    approx(oxygen.otu(), 30.0);
    let before = oxygen;
    oxygen.accumulate(Bar::new(1.6), Minutes::ZERO).unwrap();
    oxygen
        .accumulate(Bar::new(0.5), Minutes::new(30.0))
        .unwrap();
    oxygen.decay_cns(Minutes::ZERO).unwrap();
    assert_eq!(oxygen, before);
    for bad in [-1.0, f64::NAN, f64::INFINITY] {
        assert!(oxygen.accumulate(Bar::new(bad), Minutes::new(1.0)).is_err());
        assert!(oxygen.accumulate(Bar::new(1.0), Minutes::new(bad)).is_err());
        assert!(oxygen.decay_cns(Minutes::new(bad)).is_err());
        assert_eq!(oxygen, before);
    }
    oxygen.decay_cns(Minutes::new(180.0)).unwrap();
    approx(oxygen.cns_percent(), 2.5);
    assert_eq!(oxygen.otu(), before.otu());
}

#[test]
fn errors_explain_the_failure_to_callers() {
    for (error, message) in [
        (Error::InvalidInput(Field::Depth), "invalid depth"),
        (Error::NumericalFailure, "numerical calculation failed"),
        (Error::UnsupportedVersion, "unsupported snapshot version"),
    ] {
        assert_eq!(error.to_string(), message);
        let wrapped = PlanError::from(error);
        assert_eq!(wrapped, PlanError::Calculation(error));
        assert_eq!(wrapped.to_string(), message);
    }
    assert_eq!(
        GasError::ImpossibleMix.to_string(),
        "gas fractions do not sum to a usable mix"
    );
    assert_eq!(
        GasError::NotFinite.to_string(),
        "gas fraction was not a finite number"
    );
    for (error, message) in [
        (
            PlanError::AboveCeiling,
            "starting depth is above the ceiling",
        ),
        (
            PlanError::BudgetExceeded,
            "planner iteration budget exhausted",
        ),
        (PlanError::NoProgress, "planner made no progress"),
        (
            PlanError::BufferTooSmall,
            "output buffer too small for this schedule",
        ),
        (
            PlanError::NoGasWithinMod,
            "no gas meets upper MOD limit at some ascent depth",
        ),
        (
            PlanError::NoBreathableGas,
            "no gas meets minimum oxygen pressure at some ascent depth",
        ),
        (
            PlanError::StopTooLong,
            "stop exceeded the maximum permitted length",
        ),
        (PlanError::NoGases, "no gases supplied"),
    ] {
        assert_eq!(error.to_string(), message);
    }
}

#[test]
fn errors_support_standard_error_trait_objects() {
    let errors: [&dyn core::error::Error; 3] = [
        &Error::NumericalFailure,
        &GasError::ImpossibleMix,
        &PlanError::NoGases,
    ];
    for error in errors {
        assert!(error.source().is_none());
        assert!(!error.to_string().is_empty());
    }
    let wrapped = PlanError::Calculation(Error::NumericalFailure);
    let source = core::error::Error::source(&wrapped).expect("calculation errors expose a source");
    assert_eq!(source.to_string(), "numerical calculation failed");
    assert_eq!(
        Error::from(GasError::NotFinite),
        Error::Gas(GasError::NotFinite)
    );
}
