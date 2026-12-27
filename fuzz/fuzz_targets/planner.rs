#![no_main]

use deco_core::*;
use deco_core_fuzz::{Input, assert_model};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut input = Input::new(data);
    let mut model = input.model();
    let bottom = input.depth();
    let duration = input.duration();
    let bottom_gas = input.gas();
    model.record(bottom, duration, bottom_gas).unwrap();
    let from = if input.byte().is_multiple_of(2) {
        bottom
    } else {
        input.meters(bottom, Meters::new(120))
    };
    // Arguments evaluate in order, so input bytes are consumed as before.
    let config = AscentConfig::default()
        // Bound work even when the remaining configuration is pathological.
        .with_max_iterations(u32::from(input.word() % 1025))
        .with_stop_interval(input.meters(Meters::new(3), Meters::new(12)))
        .with_ascent_rate(input.meters(Meters::new(10), Meters::new(30)))
        .with_max_ppo2(input.bar(Bar::from_millibar(1600), Bar::from_millibar(2000)))
        .with_last_stop(input.meters(Meters::new(3), Meters::new(12)))
        .with_gas_switch_tolerance(input.meters(Meters::from_cm(30), Meters::new(1)));
    let mut gases = Vec::new();
    for _ in 0..input.byte() % 7 {
        gases.push(input.gas());
    }
    let capacity = usize::from(input.byte() % 33);
    // Later settings are read last, and a zero byte keeps the default, so the
    // checked-in seeds, which end before this point, mean what they did.
    let mut config = config;
    if !input.byte().is_multiple_of(4) {
        config = config.with_surfacing_rate(input.meters(Meters::new(3), Meters::new(30)));
    }
    match input.byte() % 4 {
        0 => {}
        1 => config = config.with_min_ppo2(Bar::ZERO),
        _ => {
            config =
                config.with_min_ppo2(input.bar(Bar::from_millibar(160), Bar::from_millibar(2000)))
        }
    }
    config = config
        .with_gas_switch_minutes(u32::from(input.byte() % 8))
        .with_require_below_ceiling(!input.byte().is_multiple_of(2));
    // Oxygen breaks: a zero byte asks for none.
    if !input.byte().is_multiple_of(3) {
        config =
            config.with_oxygen_breaks(u32::from(input.byte() % 30), u32::from(input.byte() % 30));
    }
    // Ascent rate zones: a zero byte asks for none. Four is one too many.
    let mut zones = Vec::new();
    for _ in 0..input.byte() % 5 {
        let zone = (
            input.meters(Meters::new(21), Meters::new(60)),
            input.meters(Meters::new(6), Meters::new(30)),
        );
        config = config.with_ascent_rate_above(zone.0, zone.1);
        zones.push(zone.0);
    }
    let mut sentinel = Stop::default();
    sentinel.depth = Meters::new(-1);
    sentinel.duration = Minutes::new(-1);
    let mut out = [sentinel; 32];
    let before = model;
    let (head, tail) = out.split_at_mut(capacity);
    let result = model.plan_ascent(from, &gases, &config, head);
    assert_model(&model);
    assert_eq!(model, before);
    // Both successful and failed calls must respect the caller's slice boundary.
    assert!(tail.iter().all(|stop| *stop == sentinel));
    let mut written = None;
    if config.validate().is_err() || from < Meters::ZERO || gases.is_empty() {
        assert!(result.is_err());
    } else if from < model.ceiling() && config.require_below_ceiling() {
        assert_eq!(result.as_ref().err(), Some(&PlanError::AboveCeiling));
    }
    if let Ok(summary) = result {
        assert!(summary.stops.len() <= capacity);
        assert!(summary.stop_time >= Minutes::ZERO);
        assert!(summary.time_to_surface >= summary.stop_time);
        assert_eq!(summary.started_above_ceiling, from < model.ceiling());
        let stops = summary.stops;
        // A diver who started above the ceiling is first taken back down.
        let mut previous = if summary.started_above_ceiling {
            Meters::from_bits(i64::MAX)
        } else {
            from
        };
        let mut stopped = Minutes::ZERO;
        for stop in stops {
            assert!(stop.depth > Meters::ZERO && stop.depth <= previous);
            assert!(
                (Minutes::new(1)..=Minutes::new(i64::from(config.max_stop_minutes())))
                    .contains(&stop.duration)
            );
            assert_eq!(stop.duration.as_millis() % 60_000, 0);
            assert!(gases.contains(&stop.gas));
            assert!(stop.gas.is_within_mod(
                stop.depth,
                config.max_ppo2(),
                model.environment().meters_per_bar(),
                config.gas_switch_tolerance()
            ));
            let ambient = model.environment().ambient_at(stop.depth);
            assert!(stop.gas.ppo2(ambient) + ROUNDING >= config.min_ppo2());
            // Breaks are part of the stop, on a leaner gas from the list.
            assert!(stop.break_minutes >= Minutes::ZERO && stop.break_minutes < stop.duration);
            assert_eq!(stop.break_gas.is_some(), stop.break_minutes > Minutes::ZERO);
            if let Some(break_gas) = stop.break_gas {
                assert!(config.oxygen_breaks().is_some());
                assert!(gases.contains(&break_gas) && break_gas.o2() < stop.gas.o2());
            }
            previous = stop.depth;
            stopped += stop.duration;
        }
        assert_eq!(summary.stop_time, stopped);
        if !summary.started_above_ceiling {
            // Each stretch of water is taken at the rate in force where it
            // starts. The rate can only change at these depths.
            let mut cuts: Vec<Meters> = zones
                .iter()
                .map(|depth| next_stop_depth(*depth, config.stop_interval()))
                .chain([config.last_stop(), Meters::ZERO])
                .filter(|cut| *cut < from)
                .collect();
            cuts.sort();
            // Every leg is a whole number of milliseconds and at least one, so
            // each may be one out; and time stops at the end of its range.
            let legs = legs(&model, from, &gases, &config) as f64;
            let (mut at, mut travel) = (from, 0.0);
            for cut in cuts.into_iter().rev() {
                let rate = config.ascent_rate_at(at).to_bits() as f64;
                travel += (at - cut).to_bits() as f64 / rate * 60_000.0;
                at = cut;
            }
            let expected = (stopped.as_millis() as f64 + travel).min(i64::MAX as f64);
            let error = (summary.time_to_surface.as_millis() as f64 - expected).abs();
            assert!(
                error <= legs + 1e-8 * expected,
                "{error} ms over {legs} legs"
            );
        }
        written = Some(summary.stops.len());
    }
    // The step-at-a-time planner must come to the same answer. It has no
    // buffer and no budget, so those two failures have no counterpart.
    let whole = result.map(|summary| {
        (
            summary.stops.to_vec(),
            summary.time_to_surface,
            summary.stop_time,
            summary.started_above_ceiling,
        )
    });
    if !matches!(
        whole,
        Err(PlanError::BufferTooSmall | PlanError::BudgetExceeded)
    ) {
        assert_eq!(whole, stepped(&model, from, &gases, &config));
    }
    assert_eq!(model, before);
    // A loop ascent from the same state, when the input asks for one. A zero
    // byte skips it, so the checked-in seeds are unaffected.
    if !input.byte().is_multiple_of(2) {
        loop_ascent(&mut input, &model, from, &config);
        assert_eq!(model, before);
    }
    if !input.byte().is_multiple_of(2) {
        whole_dive(&mut input, &model, &gases, &config);
        assert_eq!(model, before);
    }
    // Entries past the returned stops are untouched.
    if let Some(written) = written {
        assert!(out[written..capacity].iter().all(|stop| *stop == sentinel));
    }
});

/// How many legs the ascent has. A leg can also end at a stop depth where the
/// ceiling turns out to need no stop, so the stops do not say.
fn legs(model: &DecoModel, from: Meters, gases: &[Gas], config: &AscentConfig) -> usize {
    let mut planner = model.ascent_planner(from, gases, config).unwrap();
    let mut legs = 0;
    for _ in 0..config.max_iterations() {
        let before = planner.depth();
        let step = planner.step(gases).unwrap();
        legs += usize::from(planner.depth() < before);
        if matches!(step, AscentStep::Surfaced(_)) {
            return legs;
        }
    }
    panic!("the stepped plan outlasted the budget");
}

/// The planner's own allowance for a gas fraction's rounding, and as much again
/// for rounding it here: under a hundredth of a microbar.
const ROUNDING: Bar = Bar::from_bits(1 << 13);

type Outcome = Result<(Vec<Stop>, Minutes, Minutes, bool), PlanError>;

/// Drive an `AscentPlanner` to the end, within the configured budget.
fn stepped(model: &DecoModel, from: Meters, gases: &[Gas], config: &AscentConfig) -> Outcome {
    let mut planner = model.ascent_planner(from, gases, config)?;
    let mut stops = Vec::new();
    for _ in 0..config.max_iterations() {
        let before = planner;
        match planner.step(gases) {
            Ok(AscentStep::Working) => {}
            Ok(AscentStep::Stop(stop)) => stops.push(stop),
            Ok(AscentStep::Surfaced(totals)) => {
                return Ok((
                    stops,
                    totals.time_to_surface,
                    totals.stop_time,
                    totals.started_above_ceiling,
                ));
            }
            Ok(_) => unreachable!("no other step kinds exist"),
            Err(error) => {
                // A failed step changes nothing.
                assert_eq!(planner, before);
                return Err(error);
            }
        }
    }
    // `plan_ascent` succeeded or failed inside this many steps.
    panic!("the stepped plan outlasted the budget");
}

/// Plan the ascent on a rebreather loop, in one call and a step at a time.
fn loop_ascent(input: &mut Input, model: &DecoModel, from: Meters, config: &AscentConfig) {
    let diluent = input.gas();
    let Ok(ccr) = Rebreather::new(
        input.bar(Bar::from_millibar(1300), Bar::from_millibar(2000)),
        diluent,
    ) else {
        return;
    };
    // Setpoint changes on the way up: a zero byte asks for none.
    let mut config = *config;
    let mut changes = Vec::new();
    for _ in 0..input.byte() % 5 {
        let change = (
            input.meters(Meters::new(6), Meters::new(60)),
            input.bar(Bar::from_millibar(1600), Bar::from_millibar(2000)),
        );
        config = config.with_setpoint_from(change.0, change.1);
        changes.push(change);
    }
    let config = &config;
    let mut out = [Stop::default(); 32];
    let whole = model
        .plan_loop_ascent(from, &ccr, config, &mut out)
        .map(|summary| {
            (
                summary.stops.to_vec(),
                summary.time_to_surface,
                summary.stop_time,
                summary.started_above_ceiling,
            )
        });
    if let Ok((stops, time_to_surface, stop_time, _)) = &whole {
        assert!(time_to_surface >= stop_time && *stop_time >= Minutes::ZERO);
        assert!(stops.windows(2).all(|pair| pair[0].depth > pair[1].depth));
        for stop in stops {
            assert!(stop.depth > Meters::ZERO && stop.duration >= Minutes::new(1));
            assert!(stop.duration <= Minutes::new(i64::from(config.max_stop_minutes())));
            // The stop reports the loop at the setpoint in force there.
            let ambient = model.environment().ambient_at(stop.depth);
            let setpoint = config.setpoint_at(stop.depth, ccr.setpoint());
            let held = Rebreather::new(setpoint, ccr.diluent()).unwrap();
            assert_eq!(Ok(stop.gas), held.loop_gas(ambient));
            assert!(held.loop_gas(ambient).unwrap().ppo2(ambient) <= config.max_ppo2() + ROUNDING);
        }
    }
    if matches!(
        whole,
        Err(PlanError::BufferTooSmall | PlanError::BudgetExceeded)
    ) {
        return;
    }
    let stepped = (|| {
        let mut planner = model.loop_ascent_planner(from, &ccr, config)?;
        let mut stops = Vec::new();
        for _ in 0..config.max_iterations() {
            let before = planner;
            match planner.step() {
                Ok(AscentStep::Working) => {}
                Ok(AscentStep::Stop(stop)) => stops.push(stop),
                Ok(AscentStep::Surfaced(totals)) => {
                    return Ok((
                        stops,
                        totals.time_to_surface,
                        totals.stop_time,
                        totals.started_above_ceiling,
                    ));
                }
                Ok(_) => unreachable!("no other step kinds exist"),
                Err(error) => {
                    assert_eq!(planner, before);
                    return Err(error);
                }
            }
        }
        panic!("the stepped loop plan outlasted the budget");
    })();
    assert_eq!(whole, stepped);
}

/// Plan a whole dive, and make the calls it stands for one by one.
fn whole_dive(input: &mut Input, model: &DecoModel, gases: &[Gas], ascent: &AscentConfig) {
    let rate = input.meters(Meters::new(20), Meters::new(60));
    let config = DiveConfig::default()
        .with_ascent(*ascent)
        .with_descent_rate(rate)
        .with_max_ppo2(input.bar(Bar::from_millibar(1400), Bar::from_millibar(3000)));
    let mut levels = Vec::new();
    for _ in 0..input.byte() % 4 {
        let mut gas = input.gas();
        // Mostly from the list, as `dive_gas` needs.
        if let Some(listed) = gases.get(usize::from(input.byte() % 6)) {
            gas = *listed;
        }
        levels.push(Level::new(input.depth(), input.duration(), gas));
    }
    let mut out = [Stop::default(); 32];
    let Ok(dive) = model.plan_dive(&levels, gases, &config, &mut out) else {
        return;
    };
    let time = |distance: Meters, rate: Meters| {
        let ms = (i128::from(distance.to_bits()) * 60_000 + i128::from(rate.to_bits() / 2))
            / i128::from(rate.to_bits());
        let least = i64::from(distance > Meters::ZERO);
        Minutes::from_millis((ms as i64).max(least))
    };
    let mut diver = *model;
    let (mut at, mut gas) = (Meters::ZERO, levels[0].gas);
    let mut bottom_time = Minutes::ZERO;
    for level in &levels {
        let down = level.depth > at;
        let travel = if down {
            gas = level.gas;
            time(level.depth - at, rate)
        } else {
            time(at - level.depth, ascent.ascent_rate())
        };
        diver.record_transit(at, level.depth, travel, gas).unwrap();
        assert!(diver.ceiling() <= level.depth);
        diver
            .record(level.depth, level.duration - travel, level.gas)
            .unwrap();
        (at, gas) = (level.depth, level.gas);
        bottom_time += level.duration;
        let ambient = model.environment().ambient_at(level.depth);
        assert!(gas.ppo2(ambient) + ROUNDING >= ascent.min_ppo2());
    }
    let mut expected = [Stop::default(); 32];
    let plan = diver.plan_ascent(at, gases, ascent, &mut expected).unwrap();
    assert_eq!(dive.ascent, plan);
    assert_eq!(dive.bottom_time, bottom_time);
    assert_eq!(dive.run_time, bottom_time + plan.time_to_surface);
    assert_model(&dive.after);
    assert!(!dive.after.in_decompression());
    gas_for_dive(input, model, &levels, gases, &config, &dive);
}

/// What a planned dive uses: no less than its stops take, and no more than its
/// whole time at the deepest pressure. A gas that is not breathed counts zero.
fn gas_for_dive(
    input: &mut Input,
    model: &DecoModel,
    levels: &[Level],
    gases: &[Gas],
    config: &DiveConfig,
    dive: &DiveSummary,
) {
    let rate = Liters::from_ml(i64::from(input.byte()) * 200);
    let rates = BreathingRates::new(rate, rate);
    let mut used = vec![Liters::from_ml(-1); gases.len() + 1];
    let result = model.dive_gas(levels, gases, config, &rates, &mut used);
    if levels.iter().any(|level| !gases.contains(&level.gas)) {
        assert_eq!(result, Err(PlanError::GasNotListed));
        return;
    }
    result.expect("the plan worked out");
    assert_eq!(used.pop(), Some(Liters::from_ml(-1)));
    let ml = |value: Liters| i128::from(value.as_ml());
    let total: i128 = used.iter().map(|gas| ml(*gas)).sum();
    let at = |depth: Meters, time: Minutes| {
        ml(gas_used(rate, model.environment().ambient_at(depth), time))
    };
    let stops = dive.ascent.stops.iter();
    let least: i128 = stops.map(|stop| at(stop.depth, stop.duration)).sum();
    let deepest = levels.iter().map(|level| level.depth).max();
    let deepest = dive
        .ascent
        .stops
        .iter()
        .map(|stop| stop.depth)
        .fold(deepest.unwrap_or(Meters::ZERO), Meters::max);
    // Each stretch is rounded, and shown in whole millilitres.
    let slack = 1000;
    assert!(total + slack >= least, "{total} {least}");
    assert!(total <= at(deepest, dive.run_time) + slack, "{total}");
}
