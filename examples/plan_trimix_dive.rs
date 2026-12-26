//! Plan a 45 m trimix dive with decompression gases, the way planning software
//! would, then replay the descent and bottom phase the way a dive computer
//! would and watch the numbers move.
//!
//! Run with:
//!
//! ```text
//! cargo run --example plan_trimix_dive
//! ```

// Demonstration code: panicking on a broken invariant is the right failure.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    unused_results
)]

use deco_core::{
    AscentConfig, DecoModel, Environment, Gas, GradientFactors, MAX_PPO2_DECO, MAX_PPO2_WORKING,
    Meters, Minutes, Ndl, SALT_WATER_M_PER_BAR, Stop, Variant,
};

fn main() {
    let bottom_mix = Gas::from_percent(21, 35).expect("valid mix");
    let gases = [bottom_mix, Gas::EAN50, Gas::OXYGEN];
    let bottom = Meters::new(45);

    print_gas_plan(&gases);
    let model = dive(bottom, bottom_mix);
    print_schedule(&model, bottom, &gases);
    compare_conservatism(&model, bottom, &gases);
}

/// Where each gas may be breathed while working and while resting at a stop.
fn print_gas_plan(gases: &[Gas]) {
    println!("gas plan");
    for gas in gases {
        let working = gas
            .max_operating_depth(MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR)
            .map_or("any depth".into(), |d| format!("{d:.1}"));
        let deco = gas
            .max_operating_depth(MAX_PPO2_DECO, SALT_WATER_M_PER_BAR)
            .map_or("any depth".into(), |d| format!("{d:.1}"));
        println!(
            "  {:>3}/{:<3}  MOD {working:>9} working, {deco:>9} at a stop",
            gas.o2().as_percent(),
            gas.he().as_percent(),
        );
    }
}

/// Descend at 20 m/min, then spend 20 minutes on the bottom, the way a dive
/// computer would see it: one sample at a time.
fn dive(bottom: Meters, bottom_mix: Gas) -> DecoModel {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );

    model
        .record_transit(Meters::ZERO, bottom, Minutes::from_secs(135), bottom_mix)
        .unwrap();
    match model.no_decompression_limit(bottom, bottom_mix).unwrap() {
        Ndl::Limit(time) => println!("\nno-decompression limit on arrival: {time:.0}"),
        other => println!("\nno-decompression limit on arrival: {other:?}"),
    }

    for minute in 1..=20 {
        model.record(bottom, Minutes::new(1), bottom_mix).unwrap();
        if minute % 5 == 0 {
            println!(
                "  {minute:>2} min: ceiling {:>5.1}   CNS {:>4.0}%   OTU {:>4.0}",
                model.ceiling(),
                model.oxygen().cns_percent(),
                model.oxygen().otu(),
            );
        }
    }
    model
}

/// Plan the way up. This does not touch the live model.
fn print_schedule(model: &DecoModel, bottom: Meters, gases: &[Gas]) {
    let mut stops = [Stop::default(); 24];
    let plan = model
        .plan_ascent(bottom, gases, &AscentConfig::default(), &mut stops)
        .expect("schedule fits the buffer");

    println!("\nascent schedule");
    for stop in plan.stops {
        println!(
            "  {:>4.0}  {:>3.0}  on {}/{}",
            stop.depth,
            stop.duration,
            stop.gas.o2().as_percent(),
            stop.gas.he().as_percent(),
        );
    }
    println!(
        "  stop time {:.0}, time to surface {:.0}",
        plan.stop_time, plan.time_to_surface
    );
}

/// What conservatism costs: the same dive at other gradient factors.
fn compare_conservatism(model: &DecoModel, bottom: Meters, gases: &[Gas]) {
    println!("\nthe same dive at other settings");
    for (name, gf) in [
        ("100/100", GradientFactors::RAW),
        (" 40/85", GradientFactors::MODERATE),
        (" 30/70", GradientFactors::CONSERVATIVE),
    ] {
        let mut variant = *model;
        variant.set_gradient_factors(gf);
        let mut buf = [Stop::default(); 24];
        match variant.plan_ascent(bottom, gases, &AscentConfig::default(), &mut buf) {
            Ok(p) => println!(
                "  GF {name}: {:>2} stops, {:>3.0} hanging, TTS {:>3.0}",
                p.stops.len(),
                p.stop_time,
                p.time_to_surface
            ),
            Err(e) => println!("  GF {name}: {e}"),
        }
    }
}
