//! A 60 m trimix dive on a closed-circuit rebreather: the setpoint, what the
//! loop holds on the way up, and what it costs to bail out to open circuit.
//!
//! Run with:
//!
//! ```text
//! cargo run --example rebreather_dive
//! ```

// Demonstration code: panicking on a broken invariant is the right failure.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    unused_results
)]

use deco_core::{
    AscentConfig, AscentSummary, Bar, DecoModel, DiveConfig, Environment, Gas, GradientFactors,
    LoopLevel, Meters, Minutes, Ndl, Rebreather, Stop, Variant,
};

const BOTTOM: Meters = Meters::new(60);
/// Down at 20 m/min.
const DESCENT: Minutes = Minutes::new(3);
/// The descent and 25 minutes on the bottom.
const BOTTOM_TIME: Minutes = Minutes::new(28);

fn main() {
    let diluent = Gas::from_percent(18, 45).expect("valid mix");
    let ccr = Rebreather::new(Bar::from_millibar(1300), diluent).expect("valid setpoint");
    let fresh = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );

    print_loop(&ccr);
    print_no_stop_times(&fresh, &ccr);
    print_plan(&fresh, &ccr);
    print_bailout(&fresh, &ccr);
}

/// The setpoint holds the oxygen pressure, so the mix in the loop changes with
/// depth.
fn print_loop(ccr: &Rebreather) {
    println!("what the loop holds at a setpoint of 1.3 bar");
    for depth in [60, 40, 20, 6] {
        let depth = Meters::new(depth);
        let ambient = Environment::SEA_LEVEL_SALT.ambient_at(depth);
        println!("  {depth:>3.0}  {}", mix(ccr.loop_gas(ambient).unwrap()));
    }
}

/// How long before the way up needs a stop, on the loop and on its diluent.
fn print_no_stop_times(model: &DecoModel, ccr: &Rebreather) {
    let depth = Meters::new(30);
    println!("\nno-stop time at {depth:.0}");
    for (name, limit) in [
        ("loop", model.loop_no_decompression_limit(depth, ccr)),
        (
            "diluent",
            model.no_decompression_limit(depth, ccr.diluent()),
        ),
    ] {
        match limit.unwrap() {
            Ndl::Limit(time) => println!("  {name:<8} {time:.0}"),
            other => println!("  {name:<8} {other:?}"),
        }
    }
}

/// The whole dive in one call, with the setpoint raised to 1.6 bar from 6 m.
fn print_plan(model: &DecoModel, ccr: &Rebreather) {
    let ascent =
        AscentConfig::default().with_setpoint_from(Meters::new(6), Bar::from_millibar(1600));
    let config = DiveConfig::default().with_ascent(ascent);
    let levels = [LoopLevel::new(BOTTOM, BOTTOM_TIME, *ccr)];
    let mut stops = [Stop::default(); 24];
    let dive = model
        .plan_loop_dive(&levels, &config, &mut stops)
        .expect("schedule fits the buffer");

    println!("\non the loop, {BOTTOM_TIME:.0} to the end of the bottom time");
    print_ascent(&dive.ascent);
    println!(
        "  {:.0} in all, CNS {:.0}%",
        dive.run_time,
        dive.after.oxygen().cns_percent()
    );
}

/// The loop fails at the end of the bottom time. The tissues do not care how
/// they were loaded, so the way out is an open-circuit plan on the same model.
fn print_bailout(fresh: &DecoModel, ccr: &Rebreather) {
    let mut model = *fresh;
    let on_the_bottom = Minutes::new(25);
    model
        .record_loop_transit(Meters::ZERO, BOTTOM, DESCENT, ccr)
        .unwrap();
    model.record_loop(BOTTOM, on_the_bottom, ccr).unwrap();

    let carried = [ccr.diluent(), Gas::EAN50, Gas::OXYGEN];
    let mut stops = [Stop::default(); 24];
    let plan = model
        .plan_ascent(BOTTOM, &carried, &AscentConfig::default(), &mut stops)
        .expect("schedule fits the buffer");

    println!("\nbailing out from there to open circuit");
    print_ascent(&plan);
}

fn print_ascent(plan: &AscentSummary) {
    for stop in plan.stops {
        println!(
            "  {:>3.0}  {:>3.0}  on {}",
            stop.depth,
            stop.duration,
            mix(stop.gas)
        );
    }
    println!("  {:.0} to the surface", plan.time_to_surface);
}

/// A gas as divers write it: oxygen, then helium.
fn mix(gas: Gas) -> String {
    format!("{}/{}", gas.o2().as_percent(), gas.he().as_percent())
}
