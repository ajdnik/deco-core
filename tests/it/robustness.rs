use crate::common::*;
use deco_core::*;
#[test]
fn invalid_updates_are_atomic() {
    let mut model = loaded();
    let before = model;
    for value in [-1.0, -0.001] {
        assert!(model.record(m(value), mins(1.0), Gas::AIR).is_err());
        assert!(model.record(m(10.0), mins(value), Gas::AIR).is_err());
        assert!(model.surface_interval(mins(value)).is_err());
        assert_eq!(model, before);
    }
    assert!(
        model
            .record_transit(Meters::ZERO, m(1.0), Minutes::ZERO, Gas::AIR)
            .is_err()
    );
    assert_eq!(model, before);
    model.record(Meters::ZERO, Minutes::ZERO, Gas::AIR).unwrap();
    assert_eq!(model, before);
}
#[test]
fn checked_boundaries() {
    assert!(GradientFactors::from_percent(101, 85).is_err());
    assert!(GradientFactors::from_percent(40, 101).is_err());
    assert!(Environment::new(Bar::ZERO, m(10.0)).is_err());
    assert!(Environment::new(bar(16.1), m(10.0)).is_err());
    assert!(Environment::new(Bar::STANDARD_ATMOSPHERE, m(100.1)).is_err());
    assert!(Rebreather::new(bar(16.1), Gas::AIR).is_err());
    assert!(tensions([8.1; 16], [8.1; 16]).is_err());
    // Too deep for the pressures the model is specified over.
    assert_eq!(
        loaded().record(m(160.0), mins(1.0), Gas::AIR),
        Err(Error::InvalidInput(Field::Depth))
    );
    assert_eq!(loaded().tissues().tension(16).map(Bar::to_f64), None);
    assert_eq!(
        loaded()
            .tissues()
            .m_value(usize::MAX, Bar::STANDARD_ATMOSPHERE, Variant::C),
        None
    );
    let mut o = OxygenExposure::new();
    assert!(o.accumulate(bar(-1.0), mins(1.0)).is_err());
    assert_eq!(o, OxygenExposure::new());
    // The clocks stop at the top of their range instead of wrapping.
    for _ in 0..2 {
        o.accumulate(Bar::MAX, Minutes::from_millis(i64::MAX))
            .unwrap();
        assert_eq!(o.cns_percent(), Scalar::from_bits(i64::MAX));
        assert_eq!(o.otu(), Scalar::from_bits(i64::MAX));
    }
    // So a search over days on a rich gas at depth still gets its answer.
    let limit = surface_model().no_decompression_limit(m(60.0), nitrox(0.6).unwrap());
    assert!(matches!(limit, Ok(Ndl::Limit(_))), "{limit:?}");
    // And a plan from too deep says so.
    assert_eq!(
        loaded().plan_ascent(m(160.0), &[Gas::AIR], &AscentConfig::default(), &mut []),
        Err(PlanError::Calculation(Error::InvalidInput(
            Field::StartingDepth
        )))
    );
}
#[test]
fn snapshot_preserves_continuation() {
    let mut original = loaded();
    original
        .record_transit(m(40.0), m(18.0), mins(2.2), Gas::AIR)
        .unwrap();
    let mut restored = DecoModel::restore(original.snapshot()).unwrap();
    assert_eq!(original, restored);
    for model in [&mut original, &mut restored] {
        model.record(m(18.0), mins(5.0), Gas::EAN50).unwrap();
    }
    assert_eq!(original, restored);
    let mut a = [Stop::default(); 32];
    let mut b = a;
    assert_eq!(
        original.plan_ascent(m(18.0), &[Gas::AIR], &AscentConfig::default(), &mut a),
        restored.plan_ascent(m(18.0), &[Gas::AIR], &AscentConfig::default(), &mut b)
    );
    assert_eq!(a, b);
    let mut snapshot = original.snapshot();
    snapshot.version = 1;
    assert_eq!(DecoModel::restore(snapshot), Err(Error::UnsupportedVersion));
    snapshot.version = 2;
    snapshot.gradient_reference = Some(bar(16.1));
    assert!(DecoModel::restore(snapshot).is_err());
}
#[test]
fn planner_checks_start_and_budget() {
    let model = loaded();
    let mut out = [Stop::default(); 32];
    assert_eq!(
        model.plan_ascent(
            Meters::ZERO,
            &[Gas::AIR],
            &AscentConfig::default().with_require_below_ceiling(true),
            &mut out
        ),
        Err(PlanError::AboveCeiling)
    );
    let mut config = AscentConfig::default().with_max_iterations(1);
    assert_eq!(
        model.plan_ascent(m(40.0), &[Gas::AIR], &config, &mut out),
        Err(PlanError::BudgetExceeded)
    );
    config = config.with_ascent_rate(Meters::ZERO);
    assert!(matches!(
        model.plan_ascent(m(40.0), &[Gas::AIR], &config, &mut out),
        Err(PlanError::Calculation(_))
    ));
    // The rounded first stop is deeper than this starting position.
    let depth = model.ceiling();
    let result = model
        .plan_ascent(depth, &[Gas::AIR], &AscentConfig::default(), &mut out)
        .unwrap();
    assert!(result.stop_time.to_f64() > 0.0);
    assert!(!result.stops.is_empty());
    assert!(result.stops.iter().all(|stop| stop.duration.to_f64() > 0.0));
}
#[test]
fn ndl_distinguishes_horizon_from_obligation() {
    assert_eq!(
        loaded().no_decompression_limit(m(40.0), Gas::AIR).unwrap(),
        Ndl::AlreadyInDecompression
    );
    let model = DecoModel::new(
        Environment::default(),
        Variant::C,
        GradientFactors::default(),
    );
    assert_eq!(
        model
            .no_decompression_limit(Meters::ZERO, Gas::AIR)
            .unwrap(),
        Ndl::Unlimited
    );
    let hour = mins(60.0);
    assert_eq!(
        model
            .no_decompression_limit_within(Meters::ZERO, Gas::AIR, hour)
            .unwrap(),
        Ndl::BeyondHorizon(hour)
    );
}
#[test]
fn generated_profiles_have_bounded_results() {
    // Deterministic generated inputs keep this test dependency-free and reproducible.
    let mut seed = 42u32;
    for _ in 0..100 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let depth = m(5.0 + f64::from(seed % 400) / 10.0);
        let mut model = DecoModel::new(
            Environment::default(),
            Variant::C,
            GradientFactors::default(),
        );
        model
            .record(depth, mins(f64::from(seed % 60)), Gas::AIR)
            .unwrap();
        let before = model;
        let mut out = [Stop::default(); 32];
        let config = AscentConfig::default().with_max_iterations(1000);
        match model.plan_ascent(
            depth,
            &[Gas::AIR, Gas::EAN50, Gas::OXYGEN],
            &config,
            &mut out,
        ) {
            Ok(summary) => {
                assert!(summary.stop_time <= summary.time_to_surface);
                for stop in summary.stops {
                    assert!(stop.depth > Meters::ZERO && stop.depth <= depth);
                    assert!(stop.duration > Minutes::ZERO);
                }
            }
            Err(e) => assert!(matches!(
                e,
                PlanError::BudgetExceeded | PlanError::StopTooLong
            )),
        }
        assert_eq!(model, before);
    }
}
#[cfg(feature = "serde")]
#[test]
fn deserialization_cannot_bypass_validation() {
    use serde::Deserialize;
    use serde::de::value::{Error as DeError, MapDeserializer};
    // Raw steps: 2^31 is the whole.
    const ONE: i64 = 1 << 31;
    let gas = MapDeserializer::<_, DeError>::new([("o2", ONE), ("he", ONE / 2)].into_iter());
    assert!(Gas::deserialize(gas).is_err());
    let gf = MapDeserializer::<_, DeError>::new([("low", ONE + 1), ("high", ONE)].into_iter());
    assert!(GradientFactors::deserialize(gf).is_err());
    let oxygen =
        MapDeserializer::<_, DeError>::new([("cns_fraction", -1i64), ("otu", 0)].into_iter());
    assert!(OxygenExposure::deserialize(oxygen).is_err());
    let low = i64::from(GradientFactors::MODERATE.low().to_bits());
    let high = i64::from(GradientFactors::MODERATE.high().to_bits());
    let gf = MapDeserializer::<_, DeError>::new([("low", low), ("high", high)].into_iter());
    assert_eq!(
        GradientFactors::deserialize(gf).unwrap(),
        GradientFactors::MODERATE
    );
}

#[cfg(feature = "serde")]
#[test]
fn every_validated_state_type_round_trips_and_rejects_corruption() {
    use serde::{Serialize, de::DeserializeOwned};
    fn round_trip<T: Serialize + DeserializeOwned + PartialEq + core::fmt::Debug>(value: &T) {
        let json = serde_json::to_string(value).unwrap();
        assert_eq!(&serde_json::from_str::<T>(&json).unwrap(), value, "{json}");
    }
    let model = loaded();
    round_trip(model.environment());
    round_trip(model.tissues());
    round_trip(model.oxygen());
    round_trip(&Rebreather::new(bar(1.3), mix(0.18, 0.45).unwrap()).unwrap());

    assert!(
        serde_json::from_str::<Environment>(
            r#"{"surface_pressure":1000,"meters_per_bar":10000000}"#
        )
        .is_err()
    );
    assert!(
        serde_json::from_str::<Rebreather>(r#"{"setpoint":-1,"diluent":{"o2":450971566,"he":0}}"#)
            .is_err()
    );
    let mut tissues = serde_json::to_value(model.tissues()).unwrap();
    tissues["n2"][0] = serde_json::json!(-1);
    assert!(serde_json::from_value::<Tissues>(tissues).is_err());
}

/// A tension over the accepted range cannot be restored through a snapshot.
#[test]
fn stored_tensions_over_the_range_are_rejected() {
    let model = loaded();
    let mut helium = *model.tissues().helium();
    helium[9] = Bar::MAX;
    assert_eq!(
        Tissues::from_tensions(*model.tissues().nitrogen(), helium),
        Err(Error::InvalidInput(Field::TotalTension))
    );
}
