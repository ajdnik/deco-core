//! Plan a 45 m trimix dive with decompression gases, the way planning software
//! would, then replay the descent and bottom phase the way a dive computer
//! would and watch the numbers move.
//!
//! Run with:
//!
//! ```text
//! cargo run --example plan_trimix_dive
//! ```

use deco_core::{
    plan_ascent, AscentConfig, DecoModel, Environment, Gas, GradientFactors, Meters, Minutes, Stop,
    Variant, MAX_PPO2_DECO, MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR,
};

fn main() {
    let bottom_mix = Gas::trimix(0.21, 0.35).expect("valid mix");
    let gases = [bottom_mix, Gas::EAN50, Gas::OXYGEN];

    println!("gas plan");
    for gas in gases {
        let working = gas
            .max_operating_depth(MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR)
            .map(|d| d.get())
            .unwrap_or(f64::INFINITY);
        let deco = gas
            .max_operating_depth(MAX_PPO2_DECO, SALT_WATER_M_PER_BAR)
            .map(|d| d.get())
            .unwrap_or(f64::INFINITY);
        println!(
            "  {:>3.0}/{:<3.0}  MOD {:>5.1} m working, {:>5.1} m at a stop",
            gas.o2() * 100.0,
            gas.he() * 100.0,
            working,
            deco,
        );
    }

    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::new(0.40, 0.85).unwrap(),
    );

    // Descend at 20 m/min, then 20 minutes on the bottom.
    let bottom = Meters::new(45.0);
    model
        .record_transit(Meters::ZERO, bottom, Minutes::new(2.25), bottom_mix)
        .unwrap();
    println!(
        "\nno-decompression limit on arrival: {:.0} min",
        model
            .no_decompression_limit(bottom, bottom_mix)
            .map(|m| match m {
                deco_core::Ndl::Limit(m) | deco_core::Ndl::BeyondHorizon(m) => m.get(),
                deco_core::Ndl::AlreadyInDecompression => 0.0,
            })
            .unwrap_or(0.0)
    );

    for minute in 1..=20 {
        model.record(bottom, Minutes::new(1.0), bottom_mix).unwrap();
        if minute % 5 == 0 {
            println!(
                "  {minute:>2} min: ceiling {:>5.1} m   CNS {:>4.0}%   OTU {:>4.0}",
                model.ceiling().get(),
                model.oxygen().cns_percent(),
                model.oxygen().otu(),
            );
        }
    }

    // Plan the way up. This does not touch the live model.
    let mut stops = [Stop::default(); 24];
    let plan = plan_ascent(&model, bottom, &gases, &AscentConfig::default(), &mut stops)
        .expect("schedule fits the buffer");

    println!("\nascent schedule");
    for stop in stops.get(..plan.stop_count).unwrap_or(&[]) {
        println!(
            "  {:>4.0} m  {:>3.0} min  on {:.0}/{:.0}",
            stop.depth.get(),
            stop.duration.get(),
            stop.gas.o2() * 100.0,
            stop.gas.he() * 100.0,
        );
    }
    println!(
        "  stop time {:.0} min, time to surface {:.0} min",
        plan.stop_time.get(),
        plan.time_to_surface.get()
    );

    // What conservatism costs.
    println!("\nthe same dive at other settings");
    for (name, gf) in [
        ("100/100", GradientFactors::RAW),
        (" 40/85", GradientFactors::MODERATE),
        (" 30/70", GradientFactors::CONSERVATIVE),
    ] {
        let mut variant = model;
        variant.set_gradient_factors(gf);
        let mut buf = [Stop::default(); 24];
        match plan_ascent(&variant, bottom, &gases, &AscentConfig::default(), &mut buf) {
            Ok(p) => println!(
                "  GF {name}: {:>2} stops, {:>3.0} min hanging, TTS {:>3.0} min",
                p.stop_count,
                p.stop_time.get(),
                p.time_to_surface.get()
            ),
            Err(e) => println!("  GF {name}: {e}"),
        }
    }
}
