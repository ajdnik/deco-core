//! Exposures far longer than the six hours the search limits used to allow.

use crate::common::*;
use deco_core::*;

/// A planner configuration with the per-stop cap lifted as far as it goes.
fn long_config() -> AscentConfig {
    AscentConfig::default().with_max_stop_minutes(MAX_STOP_MINUTES)
}

/// Replay `stops` minute by minute from `model` and check that the diver never
/// leaves a stop while the ceiling is deeper than the next one, and never
/// could have left a minute sooner.
fn assert_schedule_is_tight(mut model: DecoModel, from: Meters, stops: &[Stop], gas: Gas) {
    let rate = AscentConfig::default().ascent_rate();
    let mut depth = from;
    for (index, stop) in stops.iter().enumerate() {
        let leg = Minutes::new((depth.get() - stop.depth.get()) / rate);
        model.record_transit(depth, stop.depth, leg, gas).unwrap();
        depth = stop.depth;
        let next = stops.get(index + 1).map_or(Meters::ZERO, |s| s.depth);
        let mut early = model;
        early
            .record(depth, stop.duration - Minutes::new(1.0), stop.gas)
            .unwrap();
        assert!(
            early.ceiling() > next,
            "stop at {depth} could have ended a minute sooner"
        );
        model.record(depth, stop.duration, stop.gas).unwrap();
        assert!(model.ceiling() <= next, "left {depth} through the ceiling");
    }
}

#[test]
fn day_long_and_multi_day_exposures_plan_to_the_surface() {
    let heliox = Gas::trimix(0.18, 0.45).unwrap();
    for (depth, hours, gas) in [
        (20.0, 24.0, Gas::AIR),
        (30.0, 24.0, Gas::AIR),
        (30.0, 72.0, Gas::AIR),
        (30.0, 24.0, heliox),
        (30.0, 72.0, heliox),
    ] {
        let depth = Meters::new(depth);
        let mut model = surface_model();
        model
            .record(depth, Minutes::new(hours * 60.0), gas)
            .unwrap();
        let before = model;
        let mut out = [Stop::default(); 32];
        let plan = model
            .plan_ascent(depth, &[gas], &long_config(), &mut out)
            .unwrap();
        assert_eq!(model, before);
        assert!(plan.stop_time.is_finite() && plan.time_to_surface > plan.stop_time);
        assert!(!plan.stops.is_empty());
        assert_schedule_is_tight(model, depth, plan.stops, gas);
    }
}

#[test]
fn the_default_stop_cap_still_refuses_a_stop_over_ten_hours() {
    let depth = Meters::new(30.0);
    let mut model = surface_model();
    model
        .record(depth, Minutes::new(72.0 * 60.0), Gas::AIR)
        .unwrap();
    let mut out = [Stop::default(); 32];
    assert_eq!(
        model.plan_ascent(depth, &[Gas::AIR], &AscentConfig::default(), &mut out),
        Err(PlanError::StopTooLong)
    );
    let plan = model
        .plan_ascent(depth, &[Gas::AIR], &long_config(), &mut out)
        .unwrap();
    assert!(
        plan.stops
            .iter()
            .any(|stop| stop.duration > Minutes::new(600.0))
    );
}

#[test]
fn a_long_schedule_costs_few_iterations() {
    let depth = Meters::new(30.0);
    let mut model = surface_model();
    model
        .record(depth, Minutes::new(72.0 * 60.0), Gas::AIR)
        .unwrap();
    let mut out = [Stop::default(); 32];
    let config = long_config().with_max_iterations(500);
    let plan = model
        .plan_ascent(depth, &[Gas::AIR], &config, &mut out)
        .unwrap();
    // Thousands of minutes of stops, inside a budget of a few hundred.
    assert!(plan.stop_time > Minutes::new(1000.0));
}

#[test]
fn shallow_depths_have_no_limit_and_deeper_ones_a_long_one() {
    let model = surface_model();
    assert_eq!(
        model
            .no_decompression_limit(Meters::new(6.0), Gas::AIR)
            .unwrap(),
        Ndl::Unlimited
    );
    // Found by bisection on the equilibrium state: the shallowest depth at
    // which a saturated diver owes a stop. Just below it the limit is long.
    let (mut clean, mut owing) = (6.0, 12.0);
    for _ in 0..40 {
        let mid = (clean + owing) / 2.0;
        match model
            .no_decompression_limit(Meters::new(mid), Gas::AIR)
            .unwrap()
        {
            Ndl::Unlimited => clean = mid,
            Ndl::Limit(_) | Ndl::BeyondHorizon(_) => owing = mid,
            Ndl::AlreadyInDecompression => panic!("a surface model owes nothing"),
        }
    }
    assert!(owing - clean < 1e-6);
    let Ndl::Limit(limit) = model
        .no_decompression_limit(Meters::new(clean + 0.5), Gas::AIR)
        .unwrap()
    else {
        panic!("half a metre past the saturation depth has a finite limit");
    };
    assert!(limit > Minutes::new(360.0), "limit was {limit}");

    // The limit is where the obligation starts.
    let mut probe = model;
    let depth = Meters::new(clean + 0.5);
    probe
        .record(depth, limit - Minutes::new(0.01), Gas::AIR)
        .unwrap();
    assert!(!probe.in_decompression());
    probe.record(depth, Minutes::new(0.02), Gas::AIR).unwrap();
    assert!(probe.in_decompression());
}

#[test]
fn a_bounded_search_reports_its_own_horizon() {
    let model = surface_model();
    let depth = Meters::new(30.0);
    let Ndl::Limit(full) = model.no_decompression_limit(depth, Gas::AIR).unwrap() else {
        panic!("30 m on air has a limit");
    };
    let Ndl::Limit(bounded) = model
        .no_decompression_limit_within(depth, Gas::AIR, Minutes::new(99.0))
        .unwrap()
    else {
        panic!("the limit is inside 99 minutes");
    };
    close(bounded.get(), full.get(), 1e-6);
    let short = Minutes::new(5.0);
    assert_eq!(
        model
            .no_decompression_limit_within(depth, Gas::AIR, short)
            .unwrap(),
        Ndl::BeyondHorizon(short)
    );
    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            model.no_decompression_limit_within(depth, Gas::AIR, Minutes::new(bad)),
            Err(Error::InvalidInput(Field::Duration))
        );
    }
}

#[test]
fn a_transient_obligation_after_a_gas_change_is_found() {
    // Four days at 5.5 m on air leaves every compartment holding nitrogen just
    // inside its limit. Moved to heliox at 9 m, helium enters each compartment
    // faster than the nitrogen leaves, so total tension rises before it falls.
    let heliox = Gas::trimix(0.21, 0.79).unwrap();
    let depth = Meters::new(9.0);
    let mut model = surface_model();
    model
        .record(Meters::new(5.5), Minutes::new(4.0 * 24.0 * 60.0), Gas::AIR)
        .unwrap();
    assert!(!model.in_decompression());

    // Nothing is owed at the far end of the search, where the old search
    // looked, so only sampling in between can see the obligation.
    let mut at_horizon = model;
    at_horizon
        .record(depth, Minutes::new(6350.0), heliox)
        .unwrap();
    assert!(!at_horizon.in_decompression());

    let Ndl::Limit(limit) = model.no_decompression_limit(depth, heliox).unwrap() else {
        panic!("the transient obligation was missed");
    };
    let mut probe = model;
    probe
        .record(depth, limit - Minutes::new(0.01), heliox)
        .unwrap();
    assert!(!probe.in_decompression());
    probe.record(depth, Minutes::new(0.02), heliox).unwrap();
    assert!(probe.in_decompression());
}
