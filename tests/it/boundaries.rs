use crate::common::*;
use deco_core::*;

#[test]
fn rebreather_setpoint_changes_are_atomic_and_affect_loop_gas() {
    let diluent = mix(0.20, 0.40).unwrap();
    let mut loop_ = Rebreather::new(bar(1.2), diluent).unwrap();
    assert_eq!(loop_.diluent(), diluent);
    assert_eq!(loop_.setpoint(), bar(1.2));
    let gas = loop_.loop_gas(bar(4.0)).unwrap();
    approx(gas.o2().to_f64(), 0.30);
    approx(gas.he().to_f64(), 0.35);
    approx(gas.n2().to_f64(), 0.35);
    loop_.set_setpoint(bar(1.6)).unwrap();
    assert_eq!(loop_.setpoint(), bar(1.6));
    assert_eq!(loop_.diluent(), diluent);
    approx(loop_.loop_gas(bar(4.0)).unwrap().o2().to_f64(), 0.40);
    let before = loop_;
    for bad in [0.0, -1.0, 16.1] {
        assert_eq!(
            loop_.set_setpoint(bar(bad)),
            Err(Error::InvalidInput(Field::Setpoint))
        );
        assert_eq!(loop_, before);
        assert_eq!(
            loop_.loop_gas(bar(bad)),
            Err(Error::InvalidInput(Field::AmbientPressure))
        );
        assert_eq!(
            loop_.can_hold_setpoint(bar(bad)),
            Err(Error::InvalidInput(Field::AmbientPressure))
        );
    }
}

#[test]
fn gradient_surface_endpoint_preserves_small_high_values() {
    for high in [Fraction::from_bits(1), Fraction::from_ppm(1)] {
        let gf = GradientFactors::new(Fraction::ONE, high);
        assert_eq!(gf.at(bar(1.0), bar(4.0), bar(1.0)), high);
        assert_eq!(gf.at(bar(0.0), bar(4.0), bar(1.0)), high);
    }
}

#[test]
fn rebreather_clamps_at_surface_and_diluent_limits() {
    let diluent = mix(0.20, 0.40).unwrap();
    let loop_ = Rebreather::new(bar(1.0), diluent).unwrap();
    for (ambient, can_hold, oxygen) in [
        (0.8, false, 1.0),
        (1.0, true, 1.0),
        (5.0, true, 0.2),
        (6.0, false, 0.2),
    ] {
        assert_eq!(loop_.can_hold_setpoint(bar(ambient)), Ok(can_hold));
        approx(loop_.loop_gas(bar(ambient)).unwrap().o2().to_f64(), oxygen);
    }
    let pure_oxygen = Rebreather::new(bar(1.0), Gas::OXYGEN).unwrap();
    for ambient in [0.8, 1.0, 5.0] {
        assert_eq!(pure_oxygen.loop_gas(bar(ambient)), Ok(Gas::OXYGEN));
        assert_eq!(
            pure_oxygen.can_hold_setpoint(bar(ambient)),
            Ok(ambient == 1.0)
        );
    }
}

#[test]
fn density_and_site_conversions_preserve_pressure_and_depth() {
    close(
        meters_per_bar_from_density(1_000_000).to_f64(),
        10.197162129779283,
        5e-7,
    );
    close(
        meters_per_bar_from_density(1_030_000).to_f64(),
        9.900157407552703,
        5e-7,
    );
    assert_eq!(meters_per_bar_from_density(0), Meters::ZERO);
    for env in [
        Environment::SEA_LEVEL_SALT,
        Environment::SEA_LEVEL_FRESH,
        Environment::fresh_at_altitude(m(2400.0)).unwrap(),
    ] {
        for depth in [-2.0, 0.0, 10.0, 100.0] {
            assert_eq!(env.depth_at(env.ambient_at(m(depth))), m(depth));
        }
        assert_eq!(env.ambient_at(Meters::ZERO), env.surface_pressure());
    }
    assert_eq!(atmospheric_pressure(m(50_000.0)), Bar::ZERO);
    assert_eq!(
        Environment::fresh_at_altitude(m(50_000.0)),
        Err(Error::InvalidInput(Field::SurfacePressure))
    );
    for bad in [0.0, -1.0, 0.9, 100.1] {
        assert_eq!(
            Environment::new(Bar::STANDARD_ATMOSPHERE, m(bad)),
            Err(Error::InvalidInput(Field::MetersPerBar))
        );
    }
}

#[test]
fn mod_selection_handles_oxygen_free_mixes_and_equal_richness() {
    assert_eq!(Gas::from_percent(60, 41), Err(GasError::ImpossibleMix));
    assert_eq!(Gas::default(), Gas::AIR);
    let helium = mix(0.0, 1.0).unwrap();
    assert_eq!(helium.max_operating_depth(MAX_PPO2_DECO, m(10.0)), None);
    assert!(helium.is_within_mod(m(100.0), MAX_PPO2_DECO, m(10.0), Meters::ZERO));
    let env = Environment::default();
    assert_eq!(
        richest_gas_within_mod(&[], Meters::ZERO, MAX_PPO2_DECO, Meters::ZERO, &env),
        None
    );
    assert_eq!(
        richest_gas_within_mod(&[Gas::OXYGEN], m(10.0), MAX_PPO2_DECO, Meters::ZERO, &env),
        None
    );
    let trimix = mix(0.21, 0.35).unwrap();
    // Equal oxygen fractions keep the first gas, including when a leaner gas follows.
    assert_eq!(
        richest_gas_within_mod(
            &[trimix, Gas::AIR, helium],
            m(30.0),
            MAX_PPO2_DECO,
            Meters::ZERO,
            &env
        ),
        Some(trimix)
    );
}

#[test]
fn gradient_factors_interpolate_and_clamp_at_both_ends() {
    let gf = factors(0.4, 0.8);
    assert_eq!((gf.low(), gf.high()), (share(0.4), share(0.8)));
    for (pressure, expected) in [(0.5, 0.8), (1.0, 0.8), (2.0, 0.6), (3.0, 0.4), (4.0, 0.4)] {
        approx(gf.at(bar(pressure), bar(3.0), bar(1.0)).to_f64(), expected);
    }
    for reference in [0.5, 1.0] {
        assert_eq!(gf.at(bar(2.0), bar(reference), bar(1.0)), share(0.8));
    }
    for (low, high, field) in [(101, 80, Field::GfLow), (40, 101, Field::GfHigh)] {
        assert_eq!(
            GradientFactors::from_percent(low, high),
            Err(Error::InvalidInput(field))
        );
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
    approx(model.gradient_factor_at(reference).to_f64(), 0.3);
    approx(
        model
            .gradient_factor_at(model.environment().surface_pressure())
            .to_f64(),
        0.7,
    );
    model.reset_gradient_reference();
    assert_eq!(model.snapshot().gradient_reference, None);
    approx(model.gradient_factor_at(reference).to_f64(), 0.7);
}

#[test]
fn zero_length_surface_interval_and_transit_preserve_the_snapshot() {
    let mut model = loaded();
    let before = model.snapshot();
    model.surface_interval(Minutes::ZERO).unwrap();
    model
        .record_transit(m(40.0), m(40.0), Minutes::ZERO, Gas::AIR)
        .unwrap();
    assert_eq!(model.snapshot(), before);
    let mut invalid = before;
    invalid.gradient_reference = Some(bar(0.5));
    assert_eq!(
        DecoModel::restore(invalid),
        Err(Error::InvalidInput(Field::GradientReference))
    );
}

#[test]
fn oxygen_thresholds_interpolation_and_recovery() {
    use deco_core::cns_limit_minutes;
    for p in [-1.0, 0.49] {
        assert_eq!(cns_limit_minutes(bar(p)), None);
    }
    for (p, minutes) in [
        (0.5, 720.0),
        (0.55, 720.0),
        (0.65, 645.0),
        (1.45, 135.0),
        (1.6, 45.0),
        (2.0, 45.0),
    ] {
        approx(cns_limit_minutes(bar(p)).unwrap().to_f64(), minutes);
    }
    let mut oxygen = OxygenExposure::new();
    oxygen.accumulate(bar(1.0), mins(30.0)).unwrap();
    approx(oxygen.cns_percent().to_f64(), 10.0);
    approx(oxygen.otu().to_f64(), 30.0);
    let before = oxygen;
    oxygen.accumulate(bar(1.6), Minutes::ZERO).unwrap();
    oxygen.accumulate(bar(0.5), mins(30.0)).unwrap();
    oxygen.decay_cns(Minutes::ZERO).unwrap();
    assert_eq!(oxygen, before);
    for bad in [-1.0, -0.001] {
        assert!(oxygen.accumulate(bar(bad), mins(1.0)).is_err());
        assert!(oxygen.accumulate(bar(1.0), mins(bad)).is_err());
        assert!(oxygen.decay_cns(mins(bad)).is_err());
        assert_eq!(oxygen, before);
    }
    oxygen.decay_cns(mins(180.0)).unwrap();
    approx(oxygen.cns_percent().to_f64(), 2.5);
    assert_eq!(oxygen.otu().to_f64(), before.otu().to_f64());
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
        Error::from(GasError::ImpossibleMix),
        Error::Gas(GasError::ImpossibleMix)
    );
}
