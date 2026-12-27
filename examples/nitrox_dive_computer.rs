//! A dive on EAN32 the way a dive computer sees it: the no-stop time runs down,
//! the diver stays too long, and the display changes over to a ceiling and a
//! time to surface. Then the way up, a surface interval and the next dive.
//!
//! Run with:
//!
//! ```text
//! cargo run --example nitrox_dive_computer
//! ```

// Demonstration code: panicking on a broken invariant is the right failure.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::arithmetic_side_effects,
    unused_results
)]

use deco_core::{
    AscentConfig, DecoModel, Environment, Gas, GradientFactors, MAX_PPO2_WORKING, Meters, Minutes,
    Ndl, SALT_WATER_M_PER_BAR, Stop, Variant,
};

const BOTTOM: Meters = Meters::new(30);
const MINUTE: Minutes = Minutes::new(1);

fn main() {
    let nitrox = Gas::from_percent(32, 0).expect("valid mix");
    let limit = nitrox
        .max_operating_depth(MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR)
        .expect("the mix has oxygen");
    assert!(BOTTOM < limit, "the mix is too rich for this dive");
    println!("EAN32, good to {limit:.1}\n");

    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );

    println!("down to {BOTTOM:.0}, and stay");
    travel(&mut model, Meters::ZERO, BOTTOM, nitrox);
    for minute in 1..=40 {
        model.record(BOTTOM, MINUTE, nitrox).unwrap();
        if minute % 5 == 0 {
            print!("  {minute:>3} min  ");
            display(&model, BOTTOM, nitrox);
        }
    }

    println!("\nup, following the plan");
    ascend(&mut model, nitrox);

    println!("\nan hour at the surface");
    let twenty = Meters::new(20);
    let fresh = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.surface_interval(Minutes::new(60)).unwrap();
    print!("  next dive to {twenty:.0}: ");
    display(&model, twenty, nitrox);
    print!("  for a fresh diver: ");
    display(&fresh, twenty, nitrox);
}

/// What the screen shows: the no-stop time while there is one, and the ceiling
/// and the time to the surface once there is not.
fn display(model: &DecoModel, depth: Meters, gas: Gas) {
    match model.no_decompression_limit(depth, gas).unwrap() {
        Ndl::Limit(time) => println!("{time:.0} of no-stop time"),
        Ndl::Unlimited => println!("no limit at this depth"),
        Ndl::AlreadyInDecompression => {
            let mut stops = [Stop::default(); 16];
            let plan = model
                .plan_ascent(depth, &[gas], &AscentConfig::default(), &mut stops)
                .expect("schedule fits the buffer");
            println!(
                "DECO  ceiling {:.1}, {:.0} to the surface",
                model.ceiling(),
                plan.time_to_surface
            );
        }
        // Never take an answer that is not known for unlimited time.
        other => println!("no no-stop time known: {other:?}"),
    }
}

/// Make each stop of the plan, and check the diver against the live ceiling.
fn ascend(model: &mut DecoModel, gas: Gas) {
    let mut stops = [Stop::default(); 16];
    // Planning works on a copy, so the live model can be moved along the plan.
    let plan = model
        .plan_ascent(BOTTOM, &[gas], &AscentConfig::default(), &mut stops)
        .expect("schedule fits the buffer");

    let mut depth = BOTTOM;
    for stop in plan.stops {
        travel(model, depth, stop.depth, gas);
        depth = stop.depth;
        assert!(model.ceiling() <= depth, "the plan respects the ceiling");
        model.record(depth, stop.duration, gas).unwrap();
        println!(
            "  {depth:>3.0} for {:>2.0}, then the ceiling is {:.1}",
            stop.duration,
            model.ceiling()
        );
    }
    travel(model, depth, Meters::ZERO, gas);
    assert!(!model.in_decompression(), "every stop was made");
    println!(
        "  at the surface after {:.0}, CNS {:.0}%",
        plan.time_to_surface,
        model.oxygen().cns_percent()
    );
}

/// Change depth at 10 m/min, which is also the planner's default on the way up.
fn travel(model: &mut DecoModel, from: Meters, to: Meters, gas: Gas) {
    // Ten metres a minute is 6 ms for each millimetre.
    let time = Minutes::from_millis((to.as_mm() - from.as_mm()).abs() * 6);
    model.record_transit(from, to, time, gas).unwrap();
}
