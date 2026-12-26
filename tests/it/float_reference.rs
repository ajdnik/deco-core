//! The fixed-point model against `deco-core` 0.3.1, the last release that
//! computed in `f64`, driven the way a dive computer drives it.

use crate::common::*;
use deco_core::{AscentConfig, DecoModel, Environment, Gas, GradientFactors, Stop, Variant};
use deco_core_f64 as float;

/// Rounding must not build up over a long dive sampled every second.
#[test]
fn ten_hours_of_one_second_samples_do_not_drift() {
    let trimix = mix(0.18, 0.45).unwrap();
    let trimix_f64 = float::Gas::trimix(trimix.o2().to_f64(), trimix.he().to_f64()).unwrap();
    let mut ours = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let mut theirs = float::DecoModel::new(
        float::Environment::new(
            float::Bar::new(ours.environment().surface_pressure().to_f64()),
            ours.environment().meters_per_bar().to_f64(),
        )
        .unwrap(),
        float::Variant::C,
        float::GradientFactors::MODERATE,
    );
    let second = secs(1.0);
    let mut worst = 0.0_f64;
    for sample in 0..36_000_u32 {
        // Wandering between 5 m and 65 m, in the whole centimetres a sensor
        // reports.
        let phase = f64::from(sample) / 900.0;
        let depth = m(((35.0 + 30.0 * phase.sin()) * 100.0).round() / 100.0);
        ours.record(depth, second, trimix).unwrap();
        theirs
            .record(
                float::Meters::new(depth.to_f64()),
                float::Minutes::new(second.to_f64()),
                trimix_f64,
            )
            .unwrap();
        let tissues = ours.tissues();
        for (ours, theirs) in tissues.nitrogen().iter().chain(tissues.helium()).zip(
            theirs
                .tissues()
                .nitrogen()
                .iter()
                .chain(theirs.tissues().helium()),
        ) {
            worst = worst.max((ours.to_f64() - theirs).abs());
        }
    }
    println!("worst difference: {worst:e} bar");
    assert!(worst <= 1e-8, "{worst:e} bar apart");
    let (cns, otu) = (ours.oxygen().cns_percent(), ours.oxygen().otu());
    close(cns.to_f64(), theirs.oxygen().cns_percent(), 1e-6);
    close(otu.to_f64(), theirs.oxygen().otu(), 1e-6);
}

/// Schedules over a grid of dives, stop for stop.
#[test]
fn schedules_match_the_floating_point_release() {
    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let (mut compared, mut differing) = (0, 0);
    for depth in (18..=60).step_by(3) {
        for minutes in (5..=60).step_by(5) {
            for (low, high) in [(30, 85), (50, 80), (100, 100)] {
                let mut ours = DecoModel::new(
                    Environment::SEA_LEVEL_SALT,
                    Variant::C,
                    GradientFactors::from_percent(low, high).unwrap(),
                );
                let mut theirs = float::DecoModel::new(
                    float::Environment::new(
                        float::Bar::new(ours.environment().surface_pressure().to_f64()),
                        ours.environment().meters_per_bar().to_f64(),
                    )
                    .unwrap(),
                    float::Variant::C,
                    float::GradientFactors::new(f64::from(low) / 100.0, f64::from(high) / 100.0)
                        .unwrap(),
                );
                let (from, time) = (f64::from(depth), f64::from(minutes));
                ours.record(m(from), mins(time), Gas::AIR).unwrap();
                theirs
                    .record(
                        float::Meters::new(from),
                        float::Minutes::new(time),
                        float::Gas::AIR,
                    )
                    .unwrap();
                let mut a = [Stop::default(); 32];
                let mut b = [float::Stop::default(); 32];
                let a = ours
                    .plan_ascent(m(from), &gases, &AscentConfig::default(), &mut a)
                    .unwrap();
                let b = theirs
                    .plan_ascent(
                        float::Meters::new(from),
                        &[float::Gas::AIR, float::Gas::EAN50, float::Gas::OXYGEN],
                        &float::AscentConfig::default(),
                        &mut b,
                    )
                    .unwrap();
                compared += 1;
                let same = a.stops.len() == b.stops.len()
                    && a.stops.iter().zip(b.stops).all(|(a, b)| {
                        a.depth.to_f64() == b.depth.get()
                            && (a.duration.to_f64() - b.duration.get()).abs() < 1e-3
                    });
                if !same {
                    differing += 1;
                    println!("{depth} m, {minutes} min, GF {low}/{high}:");
                    println!("  {:?}\n  {:?}", a.stops, b.stops);
                }
            }
        }
    }
    assert_eq!(differing, 0, "of {compared} schedules");
}
