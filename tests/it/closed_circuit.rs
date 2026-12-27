//! Rebreather loops: how they load the tissues, and ascents made on them.

use crate::common::*;
use deco_core::*;

const WATER_VAPOUR: f64 = 0.0627;

fn air_loop() -> Rebreather {
    Rebreather::new(bar(1.3), Gas::AIR).unwrap()
}

fn trimix_loop() -> Rebreather {
    Rebreather::new(bar(1.3), mix(0.10, 0.50).unwrap()).unwrap()
}

/// A model held on the loop at `depth` long enough to reach equilibrium.
fn saturated_on(ccr: &Rebreather, depth: f64) -> DecoModel {
    let mut model = surface_model();
    model.record_loop(m(depth), mins(100_000.0), ccr).unwrap();
    model
}

#[test]
fn the_loop_delivers_what_is_left_after_vapour_and_the_setpoint() {
    let env = Environment::SEA_LEVEL_SALT;
    // 30 m on an air diluent: the setpoint is held, and the tissues settle at
    // ambient less water vapour less 1.3 bar of oxygen, all of it nitrogen.
    let ambient = env.ambient_at(m(30.0)).to_f64();
    let model = saturated_on(&air_loop(), 30.0);
    for i in 0..COMPARTMENTS {
        close(
            model.tissues().nitrogen()[i].to_f64(),
            ambient - WATER_VAPOUR - 1.3,
            1e-9,
        );
        assert_eq!(model.tissues().helium()[i].to_f64(), 0.0);
    }

    // A trimix diluent splits the same inert pressure in its own ratio.
    let model = saturated_on(&trimix_loop(), 60.0);
    let inert = env.ambient_at(m(60.0)).to_f64() - WATER_VAPOUR - 1.3;
    close(
        model.tissues().helium()[0].to_f64(),
        inert * 0.50 / 0.90,
        1e-9,
    );
    close(
        model.tissues().nitrogen()[0].to_f64(),
        inert * 0.40 / 0.90,
        1e-9,
    );

    // At the surface 1.3 bar cannot be reached: the loop is oxygen and the
    // tissues wash out completely.
    let model = saturated_on(&air_loop(), 0.0);
    assert!(
        model
            .tissues()
            .nitrogen()
            .iter()
            .all(|n2| n2.to_f64() < 1e-9)
    );

    // Past 52 m an air diluent alone delivers 1.3 bar: the loop is air.
    let deep = saturated_on(&air_loop(), 70.0);
    let mut on_air = surface_model();
    on_air.record(m(70.0), mins(100_000.0), Gas::AIR).unwrap();
    for i in 0..COMPARTMENTS {
        close(
            deep.tissues().nitrogen()[i].to_f64(),
            on_air.tissues().nitrogen()[i].to_f64(),
            1e-9,
        );
    }
}

#[test]
fn the_three_loop_regimes_meet_without_a_step() {
    let ccr = air_loop();
    let inspired = |ambient: f64| {
        let mut model = surface_model();
        model
            .record_loop_pressure(bar(ambient), mins(100_000.0), &ccr)
            .unwrap();
        model.tissues().nitrogen()[0].to_f64()
    };
    // Oxygen only up to setpoint plus vapour; diluent only from 1.3 / 0.21
    // plus vapour.
    for edge in [1.3 + WATER_VAPOUR, 1.3 / 0.21 + WATER_VAPOUR] {
        let (below, above) = (inspired(edge - 1e-7), inspired(edge + 1e-7));
        assert!(
            (below - above).abs() < 1e-6,
            "step at {edge}: {below} to {above}"
        );
    }
    // And inspired nitrogen never falls as the diver goes deeper.
    let mut previous = 0.0;
    for tenth in 10..120 {
        let now = inspired(f64::from(tenth) / 10.0);
        assert!(now >= previous - 1e-12);
        previous = now;
    }
}

#[test]
fn a_loop_transit_matches_the_same_leg_taken_in_tiny_holds() {
    // Surface to 70 m on an air diluent crosses both changes of regime.
    for (ccr, bottom) in [(air_loop(), 70.0), (trimix_loop(), 90.0)] {
        for (from, to) in [(0.0, bottom), (bottom, 0.0), (20.0, 40.0)] {
            let minutes = 6.0;
            let mut exact = loaded();
            exact
                .record_loop_transit(m(from), m(to), mins(minutes), &ccr)
                .unwrap();

            let pieces = 20_000;
            let mut stepped = loaded();
            for i in 0..pieces {
                let mid = from + (to - from) * (f64::from(i) + 0.5) / f64::from(pieces);
                stepped
                    .record_loop(m(mid), mins(minutes / f64::from(pieces)), &ccr)
                    .unwrap();
            }
            for i in 0..COMPARTMENTS {
                close(
                    exact.tissues().nitrogen()[i].to_f64(),
                    stepped.tissues().nitrogen()[i].to_f64(),
                    1e-6,
                );
                close(
                    exact.tissues().helium()[i].to_f64(),
                    stepped.tissues().helium()[i].to_f64(),
                    1e-6,
                );
            }
            // Oxygen on a leg is charged at the mean of its two ends, as it is
            // on open circuit, so the clocks agree closely but not exactly.
            close(
                exact.oxygen().otu().to_f64(),
                stepped.oxygen().otu().to_f64(),
                0.05,
            );
            close(
                exact.oxygen().cns_percent().to_f64(),
                stepped.oxygen().cns_percent().to_f64(),
                0.1,
            );
        }
    }
}

#[test]
fn the_oxygen_clocks_run_at_the_setpoint() {
    let mut model = surface_model();
    model.record_loop(m(30.0), mins(60.0), &air_loop()).unwrap();
    // NOAA allows 180 minutes at 1.3 bar.
    close(
        model.oxygen().cns_percent().to_f64(),
        100.0 * 60.0 / 180.0,
        1e-9,
    );
    close(
        model.oxygen().otu().to_f64(),
        60.0 * ((1.3_f64 - 0.5) / 0.5).powf(0.83),
        1e-8, // the rate is held to 32 fractional bits
    );
}

#[test]
fn the_dedicated_loop_path_loads_a_little_less_than_recording_the_loop_gas() {
    // Recording the loop gas as a cylinder mix takes water vapour off the
    // inert fraction as well as off the oxygen: (1 - sp / P) * (P - wv). The
    // loop path takes it off once: P - wv - sp. The difference is sp * wv / P.
    let ccr = air_loop();
    let depth = m(30.0);
    let ambient = Environment::SEA_LEVEL_SALT.ambient_at(depth);
    let on_loop = saturated_on(&ccr, 30.0);
    let mut as_gas = surface_model();
    as_gas
        .record(depth, mins(100_000.0), ccr.loop_gas(ambient).unwrap())
        .unwrap();
    let difference =
        as_gas.tissues().nitrogen()[0].to_f64() - on_loop.tissues().nitrogen()[0].to_f64();
    close(difference, 1.3 * WATER_VAPOUR / ambient.to_f64(), 1e-9);
}

/// A depth the model cannot reach is refused the same way on the loop as on open
/// circuit, and time that does not pass is accepted at any depth.
#[test]
fn loop_and_open_circuit_refuse_the_same_depths() {
    let ccr = air_loop();
    let mut model = loaded();
    let before = model;
    let minute = mins(1.0);
    let (ten, too_deep, negative) = (m(10.0), m(1000.0), m(-1.0));
    let too_deep_error = Err(Error::InvalidInput(Field::Depth));
    assert_eq!(model.record_loop(too_deep, minute, &ccr), too_deep_error);

    for time in [mins(-1.0), Minutes::ZERO, minute] {
        for from in [negative, ten, too_deep] {
            let open = { model }.record(from, time, Gas::AIR);
            assert_eq!({ model }.record_loop(from, time, &ccr), open);
            for to in [negative, ten, too_deep] {
                let open = { model }.record_transit(from, to, time, Gas::AIR);
                let on_loop = { model }.record_loop_transit(from, to, time, &ccr);
                assert_eq!(on_loop, open, "{from:?} to {to:?} over {time:?}");
            }
        }
    }
    assert_eq!(model, before);
}

#[test]
fn loop_updates_validate_and_are_atomic() {
    let ccr = air_loop();
    let mut model = loaded();
    let before = model;
    let minute = mins(1.0);
    let ten = m(10.0);
    assert_eq!(
        model.record_loop(m(-1.0), minute, &ccr),
        Err(Error::InvalidInput(Field::Depth))
    );
    assert_eq!(
        model.record_loop(ten, mins(-1.0), &ccr),
        Err(Error::InvalidInput(Field::Duration))
    );
    assert_eq!(
        model.record_loop_pressure(Bar::ZERO, minute, &ccr),
        Err(Error::InvalidInput(Field::AmbientPressure))
    );
    assert_eq!(
        model.record_loop_transit(m(-1.0), ten, minute, &ccr),
        Err(Error::InvalidInput(Field::FromDepth))
    );
    assert_eq!(
        model.record_loop_transit(ten, m(-1.0), minute, &ccr),
        Err(Error::InvalidInput(Field::ToDepth))
    );
    assert_eq!(
        model.record_loop_transit_pressure(Bar::ZERO, bar(2.0), minute, &ccr),
        Err(Error::InvalidInput(Field::StartingPressure))
    );
    assert_eq!(
        model.record_loop_transit_pressure(bar(2.0), bar(-1.0), minute, &ccr),
        Err(Error::InvalidInput(Field::EndingPressure))
    );
    assert_eq!(
        model.record_loop_transit(ten, m(20.0), Minutes::ZERO, &ccr),
        Err(Error::InvalidInput(Field::Duration))
    );
    assert_eq!(
        model.record_loop_transit(ten, ten, mins(-1.0), &ccr),
        Err(Error::InvalidInput(Field::Duration))
    );
    // No time passes: nothing happens.
    assert_eq!(model.record_loop(ten, Minutes::ZERO, &ccr), Ok(()));
    assert_eq!(
        model.record_loop_transit(ten, ten, Minutes::ZERO, &ccr),
        Ok(())
    );
    let two = bar(2.0);
    assert_eq!(model.record_loop_pressure(two, Minutes::ZERO, &ccr), Ok(()));
    assert_eq!(
        model.record_loop_transit_pressure(two, two, Minutes::ZERO, &ccr),
        Ok(())
    );
    assert_eq!(
        model.record_loop_transit_pressure(two, bar(3.0), Minutes::ZERO, &ccr),
        Err(Error::InvalidInput(Field::Duration))
    );
    assert_eq!(model, before);

    // A leg that goes nowhere is a hold.
    let mut held = model;
    held.record_loop(ten, minute, &ccr).unwrap();
    model.record_loop_transit(ten, ten, minute, &ccr).unwrap();
    assert_eq!(model, held);

    // A diluent with no oxygen never delivers the setpoint on its own, so the
    // loop holds the setpoint however deep it goes.
    let anoxic = Rebreather::new(bar(1.3), mix(0.0, 0.5).unwrap()).unwrap();
    let deep = saturated_on(&anoxic, 140.0);
    let inert = Environment::SEA_LEVEL_SALT.ambient_at(m(140.0)).to_f64() - WATER_VAPOUR - 1.3;
    close(deep.tissues().helium()[0].to_f64(), inert / 2.0, 1e-9);
    close(deep.tissues().nitrogen()[0].to_f64(), inert / 2.0, 1e-9);

    // An oxygen diluent is an oxygen loop at any depth.
    let oxygen = Rebreather::new(bar(1.3), Gas::OXYGEN).unwrap();
    let washed = saturated_on(&oxygen, 6.0);
    assert!(
        washed
            .tissues()
            .nitrogen()
            .iter()
            .all(|n2| n2.to_f64() < 1e-9)
    );
}

/// A dive to `depth` on `ccr`: three minutes down, `minutes` on the bottom.
fn loop_dive(ccr: &Rebreather, depth: f64, minutes: f64) -> DecoModel {
    let mut model = surface_model();
    let depth = m(depth);
    model
        .record_loop_transit(Meters::ZERO, depth, mins(3.0), ccr)
        .unwrap();
    model.record_loop(depth, mins(minutes), ccr).unwrap();
    model
}

#[test]
fn a_loop_ascent_clears_every_stop_and_no_sooner() {
    let ccr = trimix_loop();
    let env = Environment::SEA_LEVEL_SALT;
    for config in [
        AscentConfig::default(),
        AscentConfig::default()
            .with_last_stop(m(6.0))
            .with_surfacing_rate(m(3.0)),
    ] {
        let mut model = loop_dive(&ccr, 60.0, 25.0);
        let before = model;
        let from = m(60.0);
        let mut out = [Stop::default(); 32];
        let plan = model
            .plan_loop_ascent(from, &ccr, &config, &mut out)
            .unwrap();
        assert_eq!(model, before);
        assert!(plan.stops.len() > 3 && !plan.started_above_ceiling);
        assert!(
            plan.stops
                .windows(2)
                .all(|pair| pair[0].depth > pair[1].depth)
        );

        // Replay it on the loop.
        let mut depth = from;
        let mut travel = 0.0;
        let mut ascend = |model: &mut DecoModel, depth: &mut Meters, to: Meters| {
            let last = config.last_stop();
            let mut legs = vec![to];
            if last < *depth && last > to {
                legs.insert(0, last);
            }
            for next in legs {
                let rate = if *depth <= last {
                    config.surfacing_rate()
                } else {
                    config.ascent_rate()
                };
                let leg = mins((depth.to_f64() - next.to_f64()) / rate.to_f64());
                model.record_loop_transit(*depth, next, leg, &ccr).unwrap();
                travel += leg.to_f64();
                *depth = next;
                assert!(model.ceiling().to_f64() <= next.to_f64() + 1e-6);
            }
        };
        for (index, stop) in plan.stops.iter().enumerate() {
            ascend(&mut model, &mut depth, stop.depth);
            // The stop reports what the loop holds there.
            assert_eq!(stop.gas, ccr.loop_gas(env.ambient_at(stop.depth)).unwrap());
            let next = plan.stops.get(index + 1).map_or(Meters::ZERO, |s| s.depth);
            let mut early = model;
            early
                .record_loop(stop.depth, stop.duration - mins(1.0), &ccr)
                .unwrap();
            assert!(
                early.ceiling() > next,
                "stop at {} is a minute long",
                stop.depth
            );
            model.record_loop(stop.depth, stop.duration, &ccr).unwrap();
            assert!(model.ceiling() <= next);
        }
        ascend(&mut model, &mut depth, Meters::ZERO);
        assert!(!model.in_decompression());
        close(
            plan.time_to_surface.to_f64(),
            plan.stop_time.to_f64() + travel,
            1e-9,
        );
    }
}

#[test]
fn staying_on_the_loop_beats_bailing_out_onto_the_diluent() {
    let diluent = mix(0.18, 0.45).unwrap();
    let ccr = Rebreather::new(bar(1.3), diluent).unwrap();
    let model = loop_dive(&ccr, 50.0, 30.0);
    let from = m(50.0);
    let config = AscentConfig::default();
    let mut out = [Stop::default(); 32];
    let on_loop = model
        .plan_loop_ascent(from, &ccr, &config, &mut out)
        .unwrap()
        .time_to_surface;
    // Open circuit on the diluent alone: far less oxygen all the way up.
    let diluent_only = model
        .plan_ascent(from, &[diluent], &config, &mut out)
        .unwrap()
        .time_to_surface;
    assert!(on_loop < diluent_only);
    // With decompression gases the bailout is a workable plan.
    let bailout = model
        .plan_ascent(from, &[diluent, Gas::EAN50, Gas::OXYGEN], &config, &mut out)
        .unwrap();
    assert!(bailout.time_to_surface < diluent_only);
    assert_eq!(bailout.stops.last().unwrap().gas, Gas::OXYGEN);
}

#[test]
fn a_stepped_loop_plan_is_the_one_call_plan() {
    let ccr = trimix_loop();
    let model = loop_dive(&ccr, 70.0, 20.0);
    let from = m(70.0);
    let config = AscentConfig::default();
    let mut out = [Stop::default(); 32];
    let plan = model
        .plan_loop_ascent(from, &ccr, &config, &mut out)
        .unwrap();

    let mut planner = model.loop_ascent_planner(from, &ccr, &config).unwrap();
    let mut stops = Vec::new();
    let totals = loop {
        assert!(stops.len() < 64);
        match planner.step().unwrap() {
            AscentStep::Stop(stop) => stops.push(stop),
            AscentStep::Surfaced(totals) => break totals,
            _ => {}
        }
    };
    assert_eq!(plan.stops, &stops[..]);
    assert_eq!(plan.time_to_surface, totals.time_to_surface);
    assert_eq!(plan.stop_time, totals.stop_time);
    assert_eq!(planner.depth(), Meters::ZERO);
}

#[test]
fn a_loop_plan_checks_the_loop_and_its_limits() {
    let ccr = trimix_loop();
    let model = loop_dive(&ccr, 60.0, 25.0);
    let from = m(60.0);
    let config = AscentConfig::default();
    let mut out = [Stop::default(); 32];
    let plan = |from: Meters, ccr: &Rebreather, config: &AscentConfig, out: &mut [Stop]| {
        model
            .plan_loop_ascent(from, ccr, config, out)
            .map(|plan| plan.stops.len())
    };

    // A setpoint the configuration calls hypoxic, or one past its limit.
    let lean = Rebreather::new(bar(0.12), Gas::AIR).unwrap();
    assert_eq!(
        plan(from, &lean, &config, &mut out),
        Err(PlanError::NoBreathableGas)
    );
    let rich = Rebreather::new(bar(1.7), Gas::AIR).unwrap();
    assert_eq!(
        plan(from, &rich, &config, &mut out),
        Err(PlanError::NoGasWithinMod)
    );
    // An air diluent at 70 m delivers 1.68 bar on its own.
    let air_at_depth = plan(m(70.0), &air_loop(), &config, &mut out);
    assert_eq!(air_at_depth, Err(PlanError::NoGasWithinMod));

    // The same request checks as `plan_ascent` makes.
    assert_eq!(
        plan(m(-1.0), &ccr, &config, &mut out),
        Err(PlanError::Calculation(Error::InvalidInput(
            Field::StartingDepth
        )))
    );
    assert_eq!(
        plan(from, &ccr, &config.with_max_iterations(0), &mut out),
        Err(PlanError::Calculation(Error::InvalidInput(
            Field::MaxIterations
        )))
    );
    assert_eq!(
        plan(from, &ccr, &config.with_max_iterations(2), &mut out),
        Err(PlanError::BudgetExceeded)
    );
    assert_eq!(
        plan(from, &ccr, &config, &mut out[..1]),
        Err(PlanError::BufferTooSmall)
    );
    assert_eq!(
        plan(from, &ccr, &config.with_max_stop_minutes(1), &mut out),
        Err(PlanError::StopTooLong)
    );

    // Above the ceiling: refused when asked, otherwise planned from the first
    // stop, reached on the loop.
    let strict = config.with_require_below_ceiling(true);
    assert_eq!(
        plan(Meters::ZERO, &ccr, &strict, &mut out),
        Err(PlanError::AboveCeiling)
    );
    let returned = model
        .plan_loop_ascent(Meters::ZERO, &ccr, &config, &mut out)
        .unwrap();
    assert!(returned.started_above_ceiling && !returned.stops.is_empty());

    // No obligation: straight up.
    let fresh = surface_model();
    let direct = fresh
        .plan_loop_ascent(m(10.0), &air_loop(), &config, &mut [])
        .unwrap();
    assert_eq!(direct.time_to_surface, mins(1.0));
}

#[test]
fn a_loop_ascent_follows_the_surfacing_rate_and_a_deepening_ceiling() {
    // No stops: 7 m at 10 m/min, then the last 3 m at 3 m/min.
    let slow = AscentConfig::default().with_surfacing_rate(m(3.0));
    let direct = surface_model()
        .plan_loop_ascent(m(10.0), &air_loop(), &slow, &mut [])
        .unwrap();
    close(direct.time_to_surface.to_f64(), 0.7 + 1.0, 1e-9);

    // A short deep dive on a low setpoint and a very slow ascent: the ceiling
    // on arrival is deeper than the one the diver left the bottom with.
    let ccr = Rebreather::new(bar(0.7), Gas::AIR).unwrap();
    let mut model = DecoModel::new(Environment::SEA_LEVEL_SALT, Variant::C, factors(0.85, 0.85));
    let from = m(60.0);
    model
        .record_loop_transit(Meters::ZERO, from, mins(3.0), &ccr)
        .unwrap();
    model.record_loop(from, mins(5.0), &ccr).unwrap();
    let rate = 1.0;
    let planned_from_the_bottom = next_stop_depth(model.ceiling(), m(3.0));
    let mut naive = model;
    let leg = mins((60.0 - planned_from_the_bottom.to_f64()) / rate);
    naive
        .record_loop_transit(from, planned_from_the_bottom, leg, &ccr)
        .unwrap();
    assert!(
        naive.ceiling() > planned_from_the_bottom,
        "the scenario needs a ceiling that deepens during the ascent"
    );

    let config = AscentConfig::default().with_ascent_rate(m(rate));
    let mut out = [Stop::default(); 32];
    let plan = model
        .plan_loop_ascent(from, &ccr, &config, &mut out)
        .unwrap();
    let first = plan.stops.first().unwrap();
    assert!(first.depth > planned_from_the_bottom);
    let mut arrived = model;
    let leg = mins((60.0 - first.depth.to_f64()) / rate);
    arrived
        .record_loop_transit(from, first.depth, leg, &ccr)
        .unwrap();
    assert!(arrived.ceiling() <= first.depth);
}

#[test]
fn the_setpoint_can_be_raised_on_the_way_up() {
    let diluent = mix(0.10, 0.50).unwrap();
    let deep = Rebreather::new(bar(1.3), diluent).unwrap();
    let rich = Rebreather::new(bar(1.6), diluent).unwrap();
    let env = Environment::SEA_LEVEL_SALT;
    let model = loop_dive(&deep, 60.0, 25.0);
    let from = m(60.0);
    let single = AscentConfig::default();
    let raised = single.with_setpoint_from(m(6.0), bar(1.6));
    assert_eq!(raised.validate(), Ok(()));

    let (mut a, mut b) = ([Stop::default(); 32], [Stop::default(); 32]);
    let at_one = model
        .plan_loop_ascent(from, &deep, &single, &mut a)
        .unwrap();
    let plan = model
        .plan_loop_ascent(from, &deep, &raised, &mut b)
        .unwrap();
    assert!(plan.time_to_surface < at_one.time_to_surface);

    // Stops report the loop at the setpoint in force at their depth.
    let loop_at = |depth: Meters| {
        if depth <= m(6.0) { rich } else { deep }
    };
    for stop in plan.stops {
        let ambient = env.ambient_at(stop.depth);
        assert_eq!(stop.gas, loop_at(stop.depth).loop_gas(ambient).unwrap());
    }
    // Deeper than the change the two plans are the same.
    for (ours, theirs) in plan.stops.iter().zip(at_one.stops) {
        if ours.depth > m(6.0) {
            assert_eq!(ours, theirs);
        }
    }

    // Replay: each leg on the setpoint in force where it starts, cut at 6 m.
    let mut diver = model;
    let mut depth = from;
    let mut waypoints: Vec<f64> = plan.stops.iter().map(|s| s.depth.to_f64()).collect();
    waypoints.extend([6.0, 0.0]);
    waypoints.sort_by(|a, b| b.total_cmp(a));
    waypoints.dedup();
    for next in waypoints {
        let next = m(next);
        let leg = mins((depth.to_f64() - next.to_f64()) / 10.0);
        diver
            .record_loop_transit(depth, next, leg, &loop_at(depth))
            .unwrap();
        depth = next;
        assert!(diver.ceiling().to_f64() <= next.to_f64() + 1e-6);
        let Some((index, stop)) = plan.stops.iter().enumerate().find(|(_, s)| s.depth == next)
        else {
            continue;
        };
        let after = plan.stops.get(index + 1).map_or(Meters::ZERO, |s| s.depth);
        let mut early = diver;
        early
            .record_loop(next, stop.duration - mins(1.0), &loop_at(next))
            .unwrap();
        assert!(early.ceiling() > after, "stop at {next} is a minute long");
        diver
            .record_loop(next, stop.duration, &loop_at(next))
            .unwrap();
        assert!(diver.ceiling() <= after);
    }
    assert!(!diver.in_decompression());

    // The stepped planner agrees.
    let mut planner = model.loop_ascent_planner(from, &deep, &raised).unwrap();
    let mut stops = Vec::new();
    let totals = loop {
        assert!(stops.len() < 64);
        match planner.step().unwrap() {
            AscentStep::Stop(stop) => stops.push(stop),
            AscentStep::Surfaced(totals) => break totals,
            _ => {}
        }
    };
    assert_eq!(plan.stops, &stops[..]);
    assert_eq!(plan.time_to_surface, totals.time_to_surface);
}

#[test]
fn setpoint_changes_apply_from_a_stop_depth_and_in_any_order() {
    let deep = bar(1.0);
    let config = AscentConfig::default()
        .with_setpoint_from(m(21.0), bar(1.3))
        .with_setpoint_from(m(6.0), bar(1.6));
    let reversed = AscentConfig::default()
        .with_setpoint_from(m(6.0), bar(1.6))
        .with_setpoint_from(m(21.0), bar(1.3));
    for (depth, setpoint) in [
        (40.0, 1.0),
        (21.1, 1.0),
        (21.0, 1.3),
        (6.1, 1.3),
        (6.0, 1.6),
        (0.0, 1.6),
    ] {
        let depth = m(depth);
        assert_eq!(config.setpoint_at(depth, deep), bar(setpoint), "at {depth}");
        assert_eq!(reversed.setpoint_at(depth, deep), bar(setpoint));
    }
    // Given off the stop grid, a change waits for the stop above: the richer
    // setpoint is never run deeper than asked.
    let off_grid = AscentConfig::default().with_setpoint_from(m(5.0), bar(1.6));
    assert_eq!(off_grid.setpoint_at(m(5.0), deep), deep);
    assert_eq!(off_grid.setpoint_at(m(3.0), deep), bar(1.6));

    // With no stops owed, a leg still ends where the setpoint changes, so the
    // rest of the way up is taken on the new one.
    let ccr = Rebreather::new(deep, Gas::AIR).unwrap();
    let fresh = surface_model();
    let from = m(30.0);
    let mut planner = fresh.loop_ascent_planner(from, &ccr, &config).unwrap();
    let mut waypoints = Vec::new();
    for _ in 0..8 {
        let step = planner.step().unwrap();
        waypoints.push(planner.depth().to_f64());
        if matches!(step, AscentStep::Surfaced(_)) {
            break;
        }
    }
    assert_eq!(waypoints, [21.0, 6.0, 0.0]);
    // A change to the setpoint already in force is no change: a loop at 1.3
    // bar is cut only at 6 m.
    let mut same = fresh
        .loop_ascent_planner(from, &air_loop(), &config)
        .unwrap();
    assert!(matches!(same.step().unwrap(), AscentStep::Working));
    assert_eq!(same.depth(), m(6.0));
    // One setpoint all the way: one leg.
    let mut single = fresh
        .loop_ascent_planner(from, &ccr, &AscentConfig::default())
        .unwrap();
    assert!(matches!(single.step().unwrap(), AscentStep::Surfaced(_)));

    // An open-circuit plan takes no notice.
    let model = loaded();
    let (mut a, mut b) = ([Stop::default(); 16], [Stop::default(); 16]);
    let from = m(40.0);
    let plain = model
        .plan_ascent(from, &[Gas::AIR], &AscentConfig::default(), &mut a)
        .unwrap();
    let with = model
        .plan_ascent(from, &[Gas::AIR], &config, &mut b)
        .unwrap();
    assert_eq!(plain, with);
}

#[test]
fn each_setpoint_is_checked_where_it_is_run_deepest() {
    let ccr = trimix_loop();
    let model = loop_dive(&ccr, 60.0, 25.0);
    let from = m(60.0);
    let config = AscentConfig::default();
    let mut out = [Stop::default(); 32];
    let plan = |config: &AscentConfig, out: &mut [Stop]| {
        model
            .plan_loop_ascent(from, &ccr, config, out)
            .map(|plan| plan.stops.len())
    };
    let change = |depth: f64, setpoint: f64| config.with_setpoint_from(m(depth), bar(setpoint));

    // 1.6 bar from 6 m is at the limit there, and allowed.
    assert!(plan(&change(6.0, 1.6), &mut out).is_ok());
    // From 9 m it is over the limit at 9 m.
    assert_eq!(
        plan(&change(9.0, 1.7), &mut out),
        Err(PlanError::NoGasWithinMod)
    );
    // A change to a setpoint the configuration calls hypoxic.
    assert_eq!(
        plan(&change(6.0, 0.1), &mut out),
        Err(PlanError::NoBreathableGas)
    );
    // A change given deeper than the start is in force from the start, and
    // is checked there.
    assert_eq!(
        plan(&change(90.0, 1.7), &mut out),
        Err(PlanError::NoGasWithinMod)
    );
    assert!(plan(&change(90.0, 1.5), &mut out).is_ok());

    // Bad changes, and a fourth.
    for (depth, setpoint) in [(0.0, 1.3), (-1.0, 1.3), (6.0, 0.0), (6.0, 16.1)] {
        assert_eq!(
            change(depth, setpoint).validate(),
            Err(Error::InvalidInput(Field::SetpointChange))
        );
    }
    let three = change(30.0, 1.1)
        .with_setpoint_from(m(21.0), bar(1.3))
        .with_setpoint_from(m(6.0), bar(1.6));
    assert_eq!(three.validate(), Ok(()));
    assert_eq!(
        three.with_setpoint_from(m(3.0), bar(1.6)).validate(),
        Err(Error::InvalidInput(Field::SetpointChange))
    );
}
