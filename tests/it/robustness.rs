use crate::common::*;
use deco_core::*;
#[test]
fn invalid_updates_are_atomic() {
    let mut m = loaded();
    let before = m;
    for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -1.0] {
        assert!(
            m.record(Meters::new(value), Minutes::new(1.0), Gas::AIR)
                .is_err()
        );
        assert!(
            m.record(Meters::new(10.0), Minutes::new(value), Gas::AIR)
                .is_err()
        );
        assert!(m.surface_interval(Minutes::new(value)).is_err());
        assert_eq!(m, before);
    }
    assert!(
        m.record_transit(Meters::ZERO, Meters::new(1.0), Minutes::ZERO, Gas::AIR)
            .is_err()
    );
    assert_eq!(m, before);
    m.record(Meters::ZERO, Minutes::ZERO, Gas::AIR).unwrap();
    assert_eq!(m, before);
}
#[test]
fn checked_boundaries() {
    assert!(GradientFactors::new(40.0, 85.0).is_err());
    assert!(Environment::new(Bar::ZERO, 10.0).is_err());
    assert!(Environment::new(Bar::STANDARD_ATMOSPHERE, f64::INFINITY).is_err());
    assert!(Rebreather::new(Bar::new(f64::NAN), Gas::AIR).is_err());
    assert!(Tissues::from_tensions([f64::MAX; 16], [f64::MAX; 16]).is_err());
    assert_eq!(loaded().tissues().tension(16), None);
    assert_eq!(
        loaded()
            .tissues()
            .m_value(usize::MAX, Bar::STANDARD_ATMOSPHERE, Variant::C),
        None
    );
    let mut o = OxygenExposure::new();
    assert!(
        o.accumulate(Bar::new(f64::MAX), Minutes::new(f64::MAX))
            .is_err()
    );
    assert_eq!(o, OxygenExposure::new());
}
#[test]
fn snapshot_preserves_continuation() {
    let mut original = loaded();
    original
        .record_transit(
            Meters::new(40.0),
            Meters::new(18.0),
            Minutes::new(2.2),
            Gas::AIR,
        )
        .unwrap();
    let mut restored = DecoModel::restore(original.snapshot()).unwrap();
    assert_eq!(original, restored);
    for m in [&mut original, &mut restored] {
        m.record(Meters::new(18.0), Minutes::new(5.0), Gas::EAN50)
            .unwrap();
    }
    assert_eq!(original, restored);
    let mut a = [Stop::default(); 32];
    let mut b = a;
    assert_eq!(
        original.plan_ascent(
            Meters::new(18.0),
            &[Gas::AIR],
            &AscentConfig::default(),
            &mut a
        ),
        restored.plan_ascent(
            Meters::new(18.0),
            &[Gas::AIR],
            &AscentConfig::default(),
            &mut b
        )
    );
    assert_eq!(a, b);
    let mut snapshot = original.snapshot();
    snapshot.version = 2;
    assert_eq!(DecoModel::restore(snapshot), Err(Error::UnsupportedVersion));
    snapshot.version = 1;
    snapshot.gradient_reference = Some(Bar::new(f64::NAN));
    assert!(DecoModel::restore(snapshot).is_err());
}
#[test]
fn planner_checks_start_and_budget() {
    let m = loaded();
    let mut out = [Stop::default(); 32];
    assert_eq!(
        m.plan_ascent(
            Meters::ZERO,
            &[Gas::AIR],
            &AscentConfig::default().with_require_below_ceiling(true),
            &mut out
        ),
        Err(PlanError::AboveCeiling)
    );
    let mut config = AscentConfig::default().with_max_iterations(1);
    assert_eq!(
        m.plan_ascent(Meters::new(40.0), &[Gas::AIR], &config, &mut out),
        Err(PlanError::BudgetExceeded)
    );
    config = config.with_ascent_rate(f64::INFINITY);
    assert!(matches!(
        m.plan_ascent(Meters::new(40.0), &[Gas::AIR], &config, &mut out),
        Err(PlanError::Calculation(_))
    ));
    // The rounded first stop is deeper than this starting position.
    let depth = m.ceiling();
    let result = m
        .plan_ascent(depth, &[Gas::AIR], &AscentConfig::default(), &mut out)
        .unwrap();
    assert!(result.stop_time.get() > 0.0);
    assert!(!result.stops.is_empty());
    assert!(result.stops.iter().all(|stop| stop.duration.get() > 0.0));
}
#[test]
fn ndl_distinguishes_horizon_from_obligation() {
    assert_eq!(
        loaded()
            .no_decompression_limit(Meters::new(40.0), Gas::AIR)
            .unwrap(),
        Ndl::AlreadyInDecompression
    );
    let m = DecoModel::new(
        Environment::default(),
        Variant::C,
        GradientFactors::default(),
    );
    assert_eq!(
        m.no_decompression_limit(Meters::ZERO, Gas::AIR).unwrap(),
        Ndl::Unlimited
    );
    let hour = Minutes::new(60.0);
    assert_eq!(
        m.no_decompression_limit_within(Meters::ZERO, Gas::AIR, hour)
            .unwrap(),
        Ndl::BeyondHorizon(hour)
    );
}
#[test]
fn generated_profiles_have_finite_bounded_results() {
    // Deterministic generated inputs keep this test dependency-free and reproducible.
    let mut seed = 42u32;
    for _ in 0..100 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let depth = Meters::new(5.0 + f64::from(seed % 400) / 10.0);
        let mut m = DecoModel::new(
            Environment::default(),
            Variant::C,
            GradientFactors::default(),
        );
        m.record(depth, Minutes::new(f64::from(seed % 60)), Gas::AIR)
            .unwrap();
        let before = m;
        let mut out = [Stop::default(); 32];
        let config = AscentConfig::default().with_max_iterations(1000);
        match m.plan_ascent(
            depth,
            &[Gas::AIR, Gas::EAN50, Gas::OXYGEN],
            &config,
            &mut out,
        ) {
            Ok(summary) => {
                assert!(summary.time_to_surface.is_finite());
                assert!(summary.stop_time.is_finite());
                for stop in summary.stops {
                    assert!(stop.depth.is_finite());
                    assert!(stop.duration.is_finite());
                }
            }
            Err(e) => assert!(matches!(
                e,
                PlanError::BudgetExceeded | PlanError::StopTooLong
            )),
        }
        assert_eq!(m, before);
    }
}
#[cfg(feature = "serde")]
#[test]
fn deserialization_cannot_bypass_validation() {
    use serde::Deserialize;
    use serde::de::value::{Error as DeError, MapDeserializer};
    let gas = MapDeserializer::<_, DeError>::new([("o2", 2.0), ("he", 0.0)].into_iter());
    assert!(Gas::deserialize(gas).is_err());
    let gf = MapDeserializer::<_, DeError>::new([("low", f64::NAN), ("high", 0.85)].into_iter());
    assert!(GradientFactors::deserialize(gf).is_err());
    let oxygen =
        MapDeserializer::<_, DeError>::new([("cns_fraction", -1.0), ("otu", 0.0)].into_iter());
    assert!(OxygenExposure::deserialize(oxygen).is_err());
    let gf = MapDeserializer::<_, DeError>::new([("low", 0.4), ("high", 0.85)].into_iter());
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
    round_trip(&Rebreather::new(Bar::new(1.3), Gas::trimix(0.18, 0.45).unwrap()).unwrap());

    assert!(
        serde_json::from_str::<Environment>(r#"{"surface_pressure":0.01,"meters_per_bar":10.0}"#)
            .is_err()
    );
    assert!(
        serde_json::from_str::<Rebreather>(r#"{"setpoint":-1.0,"diluent":{"o2":0.21,"he":0.0}}"#)
            .is_err()
    );
    let mut tissues = serde_json::to_value(model.tissues()).unwrap();
    tissues["n2"][0] = serde_json::json!(-1.0);
    assert!(serde_json::from_value::<Tissues>(tissues).is_err());
}

/// Fuzzer find: a finite helium tension near `f64::MAX` gave a finite ceiling
/// pressure whose depth overflowed to infinity, and `restore` accepted it.
#[test]
fn restore_rejects_state_whose_ceiling_depth_overflows() {
    let model = loaded();
    let mut helium = *model.tissues().helium();
    helium[9] = 4.551_770_361_7e307;
    let mut snapshot = model.snapshot();
    snapshot.tissues = Tissues::from_tensions(*model.tissues().nitrogen(), helium).unwrap();
    assert_eq!(DecoModel::restore(snapshot), Err(Error::NumericalFailure));
}
