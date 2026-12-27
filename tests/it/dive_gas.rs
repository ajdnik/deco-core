//! `dive_gas` against a dive added up by hand and against the plan itself.
use deco_core::*;

fn model() -> DecoModel {
    DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    )
}

fn level(depth: i64, minutes: i64, gas: Gas) -> Level {
    Level::new(Meters::new(depth), Minutes::new(minutes), gas)
}

const RATES: BreathingRates = BreathingRates::new(Liters::new(20), Liters::new(15));

/// Litres as a number, for comparing with a sum worked out here.
fn liters(value: Liters) -> f64 {
    value.as_ml() as f64 / 1000.0
}

#[test]
fn a_no_stop_dive_adds_up() {
    let mut used = [Liters::new(-7); 3];
    let gases = [Gas::EAN50, Gas::AIR];
    model()
        .dive_gas(
            &[level(20, 10, Gas::AIR)],
            &gases,
            &DiveConfig::default(),
            &RATES,
            &mut used,
        )
        .unwrap();
    let ambient = |depth: f64| {
        let env = Environment::SEA_LEVEL_SALT;
        let bar = |pressure: Bar| pressure.to_bits() as f64 / 2f64.powi(40);
        bar(env.surface_pressure()) + depth * 1e6 / env.meters_per_bar().to_bits() as f64
    };
    // One minute down at 20 m/min, nine there, and two up at 10 m/min. The
    // planner stops at nothing, but it does breathe EAN50 where it can.
    let bottom = 20.0 * (ambient(10.0) + 9.0 * ambient(20.0));
    let ascent = 15.0 * 2.0 * ambient(10.0);
    assert_eq!(used[2], Liters::new(-7), "past the list is left alone");
    let total = liters(used[0]) + liters(used[1]);
    assert!((total - bottom - ascent).abs() < 0.02, "{total}");
    assert!((liters(used[0]) - ascent).abs() < 0.02, "{used:?}");
}

#[test]
fn a_deco_dive_adds_up_to_its_plan() {
    let trimix = Gas::from_percent(18, 45).unwrap();
    let travel = Gas::from_percent(32, 0).unwrap();
    let levels = [level(30, 3, travel), level(60, 35, trimix)];
    let gases = [trimix, travel, Gas::EAN50, Gas::OXYGEN];
    let ascent = AscentConfig::default().with_oxygen_breaks(12, 6);
    let config = DiveConfig::default().with_ascent(ascent);
    let mut stops = [Stop::default(); 32];
    let dive = model()
        .plan_dive(&levels, &gases, &config, &mut stops)
        .unwrap();
    // On the stops alone, by gas.
    let env = Environment::SEA_LEVEL_SALT;
    let mut stopped = [Liters::ZERO; 4];
    let mut add = |gas: Gas, depth: Meters, time: Minutes| {
        let at = gases.iter().position(|listed| *listed == gas).unwrap();
        stopped[at] += gas_used(RATES.ascent, env.ambient_at(depth), time);
    };
    for stop in dive.ascent.stops {
        add(stop.gas, stop.depth, stop.duration - stop.break_minutes);
        if let Some(gas) = stop.break_gas {
            add(gas, stop.depth, stop.break_minutes);
        }
    }
    let nothing = BreathingRates::new(Liters::ZERO, RATES.ascent);
    let mut used = [Liters::ZERO; 4];
    model()
        .dive_gas(&levels, &gases, &config, &nothing, &mut used)
        .unwrap();
    // The rest is travel: no more than its time at the deepest pressure.
    let travelled = dive.ascent.time_to_surface - dive.ascent.stop_time;
    let most = gas_used(RATES.ascent, env.ambient_at(Meters::new(60)), travelled);
    let extra: f64 = (0..4).map(|i| liters(used[i]) - liters(stopped[i])).sum();
    assert!((0..4).all(|i| used[i] >= stopped[i]));
    assert!(extra > 0.0 && extra < liters(most), "{extra}");
    assert!(
        dive.ascent
            .stops
            .iter()
            .any(|stop| stop.break_gas.is_some())
    );
}

#[test]
fn the_way_back_down_to_a_ceiling_is_counted() {
    // Off air and onto heliox at the ceiling: helium comes in faster than
    // nitrogen goes out, and the ceiling gets deeper while the diver waits.
    let heliox = Gas::from_percent(30, 70).unwrap();
    let gases = [Gas::AIR, heliox];
    let config = DiveConfig::default();
    let mut stops = [Stop::default(); 32];
    let mut found = 0;
    for depth in 215..240 {
        let waiting = Level::new(Meters::from_cm(depth * 10), Minutes::new(8), heliox);
        let levels = [level(50, 40, Gas::AIR), waiting];
        let Ok(dive) = model().plan_dive(&levels, &gases, &config, &mut stops) else {
            continue;
        };
        if !dive.ascent.started_above_ceiling {
            continue;
        }
        found += 1;
        let nothing = BreathingRates::new(Liters::ZERO, RATES.ascent);
        let mut used = [Liters::ZERO; 2];
        model()
            .dive_gas(&levels, &gases, &config, &nothing, &mut used)
            .unwrap();
        // On the stops alone, and then with all the travel at the first stop.
        let env = Environment::SEA_LEVEL_SALT;
        let cost = |depth, time| liters(gas_used(RATES.ascent, env.ambient_at(depth), time));
        let stopped: f64 = dive
            .ascent
            .stops
            .iter()
            .map(|stop| cost(stop.depth, stop.duration))
            .sum();
        let travelled = dive.ascent.time_to_surface - dive.ascent.stop_time;
        let total = liters(used[0]) + liters(used[1]);
        let most = stopped + cost(dive.ascent.stops[0].depth, travelled) + 0.01;
        // The surface is the least the travel can have cost.
        let least = stopped + cost(Meters::ZERO, travelled) - 0.01;
        assert!(total > least && total < most, "{least} {total} {most}");
    }
    assert!(found > 0, "no dive here ends above its ceiling");
}

#[test]
fn lists_that_do_not_fit_are_refused() {
    let levels = [level(20, 10, Gas::AIR)];
    let config = DiveConfig::default();
    let run = |levels: &[Level], gases: &[Gas], used: &mut [Liters]| {
        model()
            .dive_gas(levels, gases, &config, &RATES, used)
            .unwrap_err()
    };
    let mut used = [Liters::ZERO; 2];
    assert_eq!(
        run(&levels, &[Gas::EAN50], &mut used),
        PlanError::GasNotListed
    );
    assert_eq!(
        run(&levels, &[Gas::AIR; 3], &mut used),
        PlanError::BufferTooSmall
    );
    assert_eq!(run(&[], &[Gas::AIR], &mut used), PlanError::NoLevels);
    assert!(!PlanError::GasNotListed.to_string().is_empty());
}
