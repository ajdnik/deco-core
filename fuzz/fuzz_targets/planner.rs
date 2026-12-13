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
        Meters::new(input.setting(bottom.get(), 120.0))
    };
    // Arguments evaluate in order, so input bytes are consumed as before.
    let config = AscentConfig::default()
        // Bound work even when the remaining configuration is pathological.
        .with_max_iterations(u32::from(input.word() % 1025))
        .with_stop_interval(Meters::new(input.setting(3.0, 12.0)))
        .with_ascent_rate(input.setting(10.0, 30.0))
        .with_max_ppo2(Bar::new(input.setting(1.6, 2.0)))
        .with_last_stop(Meters::new(input.setting(3.0, 12.0)))
        .with_gas_switch_tolerance(Meters::new(input.setting(0.3, 1.0)));
    let mut gases = Vec::new();
    for _ in 0..input.byte() % 7 {
        gases.push(input.gas());
    }
    let capacity = usize::from(input.byte() % 33);
    // Later settings are read last, and a zero byte keeps the default, so the
    // checked-in seeds, which end before this point, mean what they did.
    let mut config = config;
    if !input.byte().is_multiple_of(4) {
        config = config.with_surfacing_rate(input.setting(3.0, 30.0));
    }
    match input.byte() % 4 {
        0 => {}
        1 => config = config.with_min_ppo2(Bar::ZERO),
        _ => config = config.with_min_ppo2(Bar::new(input.setting(0.16, 2.0))),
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
        let zone = (input.setting(21.0, 60.0), input.setting(6.0, 30.0));
        config = config.with_ascent_rate_above(Meters::new(zone.0), zone.1);
        zones.push(zone.0);
    }
    let mut sentinel = Stop::default();
    sentinel.depth = Meters::new(-1.0);
    sentinel.duration = Minutes::new(-1.0);
    let mut out = [sentinel; 32];
    let before = model;
    let (head, tail) = out.split_at_mut(capacity);
    let result = model.plan_ascent(from, &gases, &config, head);
    assert_model(&model);
    assert_eq!(model, before);
    // Both successful and failed calls must respect the caller's slice boundary.
    assert!(tail.iter().all(|stop| *stop == sentinel));
    let mut written = None;
    if config.validate().is_err() || !from.is_finite() || from.get() < 0.0 || gases.is_empty() {
        assert!(result.is_err());
    } else if from < model.ceiling() && config.require_below_ceiling() {
        assert_eq!(result.as_ref().err(), Some(&PlanError::AboveCeiling));
    }
    if let Ok(summary) = result {
        assert!(summary.stops.len() <= capacity);
        assert!(summary.time_to_surface.is_finite() && summary.time_to_surface.get() >= 0.0);
        assert!(summary.stop_time.is_finite() && summary.stop_time.get() >= 0.0);
        assert!(summary.time_to_surface >= summary.stop_time);
        assert_eq!(summary.started_above_ceiling, from < model.ceiling());
        let stops = summary.stops;
        // A diver who started above the ceiling is first taken back down.
        let mut previous = if summary.started_above_ceiling {
            Meters::new(f64::INFINITY)
        } else {
            from
        };
        let mut minutes = 0.0;
        for stop in stops {
            assert!(stop.depth.is_finite() && stop.depth.get() > 0.0 && stop.depth <= previous);
            assert!(
                stop.duration.is_finite()
                    && (1.0..=f64::from(config.max_stop_minutes())).contains(&stop.duration.get())
            );
            assert_eq!(stop.duration.get().fract(), 0.0);
            assert!(gases.contains(&stop.gas));
            assert!(stop.gas.is_within_mod(
                stop.depth,
                config.max_ppo2(),
                model.environment().meters_per_bar(),
                config.gas_switch_tolerance()
            ));
            let ambient = model.environment().ambient_at(stop.depth);
            assert!(stop.gas.ppo2(ambient).get() + 1e-9 >= config.min_ppo2().get());
            // Breaks are part of the stop, on a leaner gas from the list.
            assert!(stop.break_minutes.get() >= 0.0 && stop.break_minutes < stop.duration);
            assert_eq!(stop.break_gas.is_some(), stop.break_minutes.get() > 0.0);
            if let Some(break_gas) = stop.break_gas {
                assert!(config.oxygen_breaks().is_some());
                assert!(gases.contains(&break_gas) && break_gas.o2() < stop.gas.o2());
            }
            previous = stop.depth;
            minutes += stop.duration.get();
        }
        assert_eq!(summary.stop_time.get(), minutes);
        if !summary.started_above_ceiling {
            // Each stretch of water is taken at the rate in force where it
            // starts. The rate can only change at these depths.
            let mut cuts: Vec<f64> = zones
                .iter()
                .map(|depth| next_stop_depth(Meters::new(*depth), config.stop_interval()).get())
                .chain([config.last_stop().get(), 0.0])
                .filter(|cut| *cut < from.get())
                .collect();
            cuts.sort_by(|a, b| b.total_cmp(a));
            let (mut at, mut travel) = (from.get(), 0.0);
            for cut in cuts {
                travel += (at - cut) / config.ascent_rate_at(Meters::new(at));
                at = cut;
            }
            let expected = minutes + travel;
            let error = (summary.time_to_surface.get() - expected).abs();
            assert!(error <= 1e-8 * expected.abs().max(1.0));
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
    // Entries past the returned stops are untouched.
    if let Some(written) = written {
        assert!(out[written..capacity].iter().all(|stop| *stop == sentinel));
    }
});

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
    let Ok(ccr) = Rebreather::new(Bar::new(input.setting(1.3, 2.0)), diluent) else {
        return;
    };
    // Setpoint changes on the way up: a zero byte asks for none.
    let mut config = *config;
    let mut changes = Vec::new();
    for _ in 0..input.byte() % 5 {
        let change = (
            Meters::new(input.setting(6.0, 60.0)),
            Bar::new(input.setting(1.6, 2.0)),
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
        assert!(time_to_surface.is_finite() && stop_time.is_finite());
        assert!(time_to_surface >= stop_time && stop_time.get() >= 0.0);
        assert!(stops.windows(2).all(|pair| pair[0].depth > pair[1].depth));
        for stop in stops {
            assert!(stop.depth.get() > 0.0 && stop.duration.get() >= 1.0);
            assert!(stop.duration.get() <= f64::from(config.max_stop_minutes()));
            // The stop reports the loop at the setpoint in force there.
            let ambient = model.environment().ambient_at(stop.depth);
            let setpoint = config.setpoint_at(stop.depth, ccr.setpoint());
            let held = Rebreather::new(setpoint, ccr.diluent()).unwrap();
            assert_eq!(Ok(stop.gas), held.loop_gas(ambient));
            assert!(
                held.loop_gas(ambient).unwrap().ppo2(ambient).get()
                    <= config.max_ppo2().get() + 1e-9
            );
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
