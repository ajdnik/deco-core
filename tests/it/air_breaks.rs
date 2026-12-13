//! Breaks from a rich stop gas onto a lean one.

use crate::common::*;
use deco_core::*;

/// A long trimix dive: enough decompression for oxygen stops well past a
/// break period.
fn deep_dive() -> (DecoModel, Gas) {
    let bottom = Gas::trimix(0.18, 0.45).unwrap();
    let mut model = surface_model();
    let depth = Meters::new(60.0);
    model
        .record_transit(Meters::ZERO, depth, Minutes::new(3.0), bottom)
        .unwrap();
    model.record(depth, Minutes::new(30.0), bottom).unwrap();
    (model, bottom)
}

/// Hold a stop as the planner describes it: so long on the stop gas, so long
/// on the break gas, in turn. Returns the minutes spent on the break gas.
fn hold(model: &mut DecoModel, stop: &Stop, minutes: f64, on: f64, off: f64) -> f64 {
    let Some(break_gas) = stop.break_gas else {
        model
            .record(stop.depth, Minutes::new(minutes), stop.gas)
            .unwrap();
        return 0.0;
    };
    let (mut remaining, mut on_break, mut broken) = (minutes, false, 0.0);
    while remaining > 0.0 {
        let (period, gas) = if on_break {
            (off, break_gas)
        } else {
            (on, stop.gas)
        };
        let spent = period.min(remaining);
        model.record(stop.depth, Minutes::new(spent), gas).unwrap();
        if on_break {
            broken += spent;
        }
        remaining -= spent;
        on_break = !on_break;
    }
    broken
}

#[test]
fn long_oxygen_stops_are_broken_up_and_come_out_longer() {
    let (model, bottom) = deep_dive();
    let gases = [bottom, Gas::EAN50, Gas::OXYGEN];
    let from = Meters::new(60.0);
    let plain = AscentConfig::default();
    assert_eq!(plain.oxygen_breaks(), None);
    let broken = plain.with_oxygen_breaks(12, 6);
    assert_eq!(broken.oxygen_breaks(), Some((12, 6)));
    assert_eq!(broken.break_above_ppo2(), Bar::new(1.3));

    let (mut a, mut b) = ([Stop::default(); 32], [Stop::default(); 32]);
    let without = model.plan_ascent(from, &gases, &plain, &mut a).unwrap();
    let with = model.plan_ascent(from, &gases, &broken, &mut b).unwrap();

    // Without the setting no stop carries a break.
    assert!(
        without
            .stops
            .iter()
            .all(|s| s.break_minutes == Minutes::ZERO && s.break_gas.is_none())
    );

    // With it, oxygen stops longer than twelve minutes do, on the leanest gas
    // usable there, which is the bottom mix.
    let long_oxygen: Vec<&Stop> = with
        .stops
        .iter()
        .filter(|s| s.gas == Gas::OXYGEN && s.duration > Minutes::new(12.0))
        .collect();
    assert!(!long_oxygen.is_empty(), "the dive needs a long oxygen stop");
    for stop in &long_oxygen {
        assert_eq!(stop.break_gas, Some(bottom));
        assert!(stop.break_minutes > Minutes::ZERO && stop.break_minutes < stop.duration);
    }
    // Shorter stops, and stops on leaner gases, have none.
    for stop in with.stops {
        if stop.duration <= Minutes::new(12.0) || stop.gas != Gas::OXYGEN {
            assert_eq!((stop.break_minutes, stop.break_gas), (Minutes::ZERO, None));
        }
    }
    // Still one stop per depth, shallower each time.
    assert!(
        with.stops
            .windows(2)
            .all(|pair| pair[0].depth > pair[1].depth)
    );

    // Break time clears inert gas more slowly, so the ascent is longer.
    assert!(with.time_to_surface > without.time_to_surface);
    let total: f64 = with.stops.iter().map(|s| s.duration.get()).sum();
    close(with.stop_time.get(), total, 1e-9);
}

#[test]
fn a_broken_stop_replays_period_by_period() {
    let (model, bottom) = deep_dive();
    let gases = [bottom, Gas::EAN50, Gas::OXYGEN];
    let from = Meters::new(60.0);
    let (on, off) = (12, 6);
    let config = AscentConfig::default().with_oxygen_breaks(on, off);
    let mut out = [Stop::default(); 32];
    let plan = model.plan_ascent(from, &gases, &config, &mut out).unwrap();
    let (on, off) = (f64::from(on), f64::from(off));

    let by_depth = |depth: f64| {
        if depth <= 6.0 {
            Gas::OXYGEN
        } else if depth <= 21.0 {
            Gas::EAN50
        } else {
            bottom
        }
    };
    let mut diver = model;
    let mut depth = 60.0;
    let mut waypoints: Vec<f64> = plan.stops.iter().map(|s| s.depth.get()).collect();
    waypoints.extend([21.0, 6.0, 0.0]);
    waypoints.sort_by(|a, b| b.total_cmp(a));
    waypoints.dedup();
    for next in waypoints {
        let leg = Minutes::new((depth - next) / 10.0);
        diver
            .record_transit(Meters::new(depth), Meters::new(next), leg, by_depth(depth))
            .unwrap();
        depth = next;
        assert!(diver.ceiling().get() <= next + 1e-6);
        let Some((index, stop)) = plan
            .stops
            .iter()
            .enumerate()
            .find(|(_, s)| s.depth.get() == next)
        else {
            continue;
        };
        let after = plan.stops.get(index + 1).map_or(Meters::ZERO, |s| s.depth);
        // A minute less, taken the same way, does not clear the stop.
        let mut early = diver;
        hold(&mut early, stop, stop.duration.get() - 1.0, on, off);
        assert!(early.ceiling() > after, "stop at {next} m is a minute long");
        // The whole stop does, and spends the reported time on the break gas.
        let broken = hold(&mut diver, stop, stop.duration.get(), on, off);
        assert!(
            diver.ceiling() <= after,
            "left {next} m through the ceiling"
        );
        close(broken, stop.break_minutes.get(), 1e-9);
    }
    assert!(!diver.in_decompression());
}

#[test]
fn breaks_hold_down_the_oxygen_exposure() {
    // The same stop, with and without breaks: 30 minutes at 6 m.
    let mut straight = surface_model();
    let mut broken = straight;
    let depth = Meters::new(6.0);
    straight
        .record(depth, Minutes::new(30.0), Gas::OXYGEN)
        .unwrap();
    for (minutes, gas) in [(12.0, Gas::OXYGEN), (6.0, Gas::AIR), (12.0, Gas::OXYGEN)] {
        broken.record(depth, Minutes::new(minutes), gas).unwrap();
    }
    assert!(broken.oxygen().cns_percent() < straight.oxygen().cns_percent());
    assert!(broken.oxygen().otu() < straight.oxygen().otu());

    // And across a whole planned ascent, the oxygen stops charge less per
    // minute spent at them.
    let (model, bottom) = deep_dive();
    let gases = [bottom, Gas::EAN50, Gas::OXYGEN];
    let config = AscentConfig::default().with_oxygen_breaks(12, 6);
    let mut out = [Stop::default(); 32];
    let plan = model
        .plan_ascent(Meters::new(60.0), &gases, &config, &mut out)
        .unwrap();
    let last = plan.stops.last().unwrap();
    let mut with = surface_model();
    let mut without = with;
    hold(&mut with, last, last.duration.get(), 12.0, 6.0);
    without.record(last.depth, last.duration, last.gas).unwrap();
    assert!(with.oxygen().cns_percent() < without.oxygen().cns_percent());
}

#[test]
fn breaks_need_a_leaner_gas_and_a_rich_enough_stop() {
    let (model, bottom) = deep_dive();
    let from = Meters::new(60.0);
    let config = AscentConfig::default().with_oxygen_breaks(12, 6);
    let mut out = [Stop::default(); 32];
    let none = |plan: &AscentSummary<'_>| plan.stops.iter().all(|s| s.break_gas.is_none());

    // A threshold no stop gas reaches: no breaks anywhere.
    let high = config.with_break_above_ppo2(Bar::new(1.7));
    let gases = [bottom, Gas::EAN50, Gas::OXYGEN];
    assert!(none(
        &model.plan_ascent(from, &gases, &high, &mut out).unwrap()
    ));

    // A lower one reaches EAN50's deepest stops too, where it delivers 1.5 bar
    // and more.
    let low = config.with_break_above_ppo2(Bar::new(1.0));
    let plan = model.plan_ascent(from, &gases, &low, &mut out).unwrap();
    assert!(plan.stops.iter().any(|s| s.break_gas == Some(bottom)));

    // One gas all the way: nothing leaner to break onto.
    let plan = model
        .plan_ascent(from, &[bottom], &config, &mut out)
        .unwrap();
    assert!(none(&plan));

    // The break gas has to be breathable at the stop. A hypoxic bottom mix is
    // not at 6 m and above, so the next leanest usable gas is taken.
    let hypoxic = Gas::trimix(0.08, 0.60).unwrap();
    let mut deep = surface_model();
    deep.record(Meters::new(60.0), Minutes::new(30.0), hypoxic)
        .unwrap();
    let carried = [hypoxic, Gas::EAN50, Gas::OXYGEN];
    let plan = deep.plan_ascent(from, &carried, &config, &mut out).unwrap();
    let breaks: Vec<Gas> = plan.stops.iter().filter_map(|s| s.break_gas).collect();
    assert!(!breaks.is_empty());
    assert!(breaks.iter().all(|gas| *gas == Gas::EAN50));
}

#[test]
fn break_settings_are_validated() {
    let config = AscentConfig::default();
    assert_eq!(config.with_oxygen_breaks(0, 0).validate(), Ok(()));
    assert_eq!(config.with_oxygen_breaks(0, 0).oxygen_breaks(), None);
    assert_eq!(config.with_oxygen_breaks(20, 5).validate(), Ok(()));
    for (on, off) in [(12, 0), (0, 6)] {
        assert_eq!(
            config.with_oxygen_breaks(on, off).validate(),
            Err(Error::InvalidInput(Field::OxygenBreak))
        );
    }
    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            config.with_break_above_ppo2(Bar::new(bad)).validate(),
            Err(Error::InvalidInput(Field::OxygenBreak))
        );
    }
}

#[test]
fn the_stepped_planner_takes_the_same_breaks() {
    let (model, bottom) = deep_dive();
    let gases = [bottom, Gas::EAN50, Gas::OXYGEN];
    let from = Meters::new(60.0);
    for config in [
        AscentConfig::default().with_oxygen_breaks(12, 6),
        AscentConfig::default()
            .with_oxygen_breaks(20, 5)
            .with_gas_switch_minutes(2)
            .with_last_stop(Meters::new(6.0)),
    ] {
        let mut out = [Stop::default(); 32];
        let plan = model.plan_ascent(from, &gases, &config, &mut out).unwrap();
        assert!(plan.stops.iter().any(|s| s.break_gas.is_some()));
        let mut planner = model.ascent_planner(from, &gases, &config).unwrap();
        let mut stops = Vec::new();
        let totals = loop {
            assert!(stops.len() < 64);
            match planner.step(&gases).unwrap() {
                AscentStep::Stop(stop) => stops.push(stop),
                AscentStep::Surfaced(totals) => break totals,
                _ => {}
            }
        };
        assert_eq!(plan.stops, &stops[..]);
        assert_eq!(plan.time_to_surface, totals.time_to_surface);
    }
}

#[test]
fn a_loop_ascent_takes_no_breaks() {
    let ccr = Rebreather::new(Bar::new(1.3), Gas::trimix(0.10, 0.50).unwrap()).unwrap();
    let mut model = surface_model();
    let depth = Meters::new(60.0);
    model.record_loop(depth, Minutes::new(30.0), &ccr).unwrap();
    let config = AscentConfig::default().with_oxygen_breaks(12, 6);
    let mut out = [Stop::default(); 32];
    let plan = model
        .plan_loop_ascent(depth, &ccr, &config, &mut out)
        .unwrap();
    assert!(plan.stops.iter().any(|s| s.duration > Minutes::new(12.0)));
    assert!(
        plan.stops
            .iter()
            .all(|s| s.break_gas.is_none() && s.break_minutes == Minutes::ZERO)
    );
}
