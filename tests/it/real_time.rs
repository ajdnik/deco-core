//! The calls a dive computer makes: pressure samples, supersaturation
//! readouts, a plan worked out a step at a time, and a gradient reference that
//! follows the dive.

use crate::common::*;
use deco_core::*;

#[test]
fn recording_by_pressure_matches_recording_by_depth() {
    let env = Environment::SEA_LEVEL_SALT;
    let trimix = Gas::trimix(0.18, 0.45).unwrap();
    let mut by_depth = surface_model();
    let mut by_pressure = by_depth;

    let (top, bottom) = (Meters::ZERO, Meters::new(45.0));
    by_depth
        .record_transit(top, bottom, Minutes::new(3.0), trimix)
        .unwrap();
    by_pressure
        .record_transit_pressure(
            env.ambient_at(top),
            env.ambient_at(bottom),
            Minutes::new(3.0),
            trimix,
        )
        .unwrap();
    assert_eq!(by_depth, by_pressure);

    by_depth.record(bottom, Minutes::new(20.0), trimix).unwrap();
    by_pressure
        .record_pressure(env.ambient_at(bottom), Minutes::new(20.0), trimix)
        .unwrap();
    assert_eq!(by_depth, by_pressure);
    assert!(by_pressure.in_decompression());
}

#[test]
fn pressure_updates_validate_and_are_atomic() {
    let mut model = loaded();
    let before = model;
    let minute = Minutes::new(1.0);
    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        let bad = Bar::new(bad);
        let good = Bar::new(2.0);
        assert_eq!(
            model.record_pressure(bad, minute, Gas::AIR),
            Err(Error::InvalidInput(Field::AmbientPressure))
        );
        assert_eq!(
            model.record_transit_pressure(bad, good, minute, Gas::AIR),
            Err(Error::InvalidInput(Field::StartingPressure))
        );
        assert_eq!(
            model.record_transit_pressure(good, bad, minute, Gas::AIR),
            Err(Error::InvalidInput(Field::EndingPressure))
        );
    }
    for bad in [-1.0, f64::NAN, f64::INFINITY] {
        let bad = Minutes::new(bad);
        let at = Bar::new(2.0);
        assert_eq!(
            model.record_pressure(at, bad, Gas::AIR),
            Err(Error::InvalidInput(Field::Duration))
        );
        assert_eq!(
            model.record_transit_pressure(at, at, bad, Gas::AIR),
            Err(Error::InvalidInput(Field::Duration))
        );
    }
    // No time passes: nothing happens, unless the pressure was meant to change.
    let (a, b) = (Bar::new(2.0), Bar::new(3.0));
    assert_eq!(model.record_pressure(a, Minutes::ZERO, Gas::AIR), Ok(()));
    assert_eq!(
        model.record_transit_pressure(a, a, Minutes::ZERO, Gas::AIR),
        Ok(())
    );
    assert_eq!(
        model.record_transit_pressure(a, b, Minutes::ZERO, Gas::AIR),
        Err(Error::InvalidInput(Field::Duration))
    );
    assert_eq!(model, before);
}

#[test]
fn a_pressure_below_the_surface_off_gasses_faster() {
    // An hour in an airliner cabin against an hour at sea level.
    let cabin = atmospheric_pressure(Meters::new(2400.0));
    let mut flown = loaded();
    let mut grounded = flown;
    flown
        .record_pressure(cabin, Minutes::new(60.0), Gas::AIR)
        .unwrap();
    grounded
        .record(Meters::ZERO, Minutes::new(60.0), Gas::AIR)
        .unwrap();
    for i in 0..COMPARTMENTS {
        assert!(flown.tissues().nitrogen()[i] < grounded.tissues().nitrogen()[i]);
    }
}

#[test]
fn supersaturation_reads_zero_on_the_bottom_and_rises_on_the_way_up() {
    let model = loaded();
    let env = *model.environment();
    let at = |depth: f64| model.supersaturation(env.ambient_at(Meters::new(depth)));

    // At 40 m nothing is supersaturated; shallower, more and more is.
    assert_eq!(at(40.0), 0.0);
    let readings = [at(30.0), at(20.0), at(10.0), at(0.0)];
    assert!(readings.windows(2).all(|pair| pair[0] <= pair[1]));
    assert!(readings[3] > readings[0]);
    assert_eq!(model.surface_supersaturation(), at(0.0));

    // Owing decompression is the same thing as reading above GF High at the
    // surface.
    let high = model.gradient_factors().high();
    assert!(model.in_decompression() && model.surface_supersaturation() > high);
    let fresh = surface_model();
    assert!(!fresh.in_decompression() && fresh.surface_supersaturation() < high);
    assert_eq!(fresh.surface_supersaturation(), 0.0);

    // On the raw limits, one compartment sits exactly on its M-value at the
    // raw ceiling: a reading of 1.0.
    let mut raw = raw_model();
    raw.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    let ceiling = raw.ceiling_pressure();
    close(raw.supersaturation(ceiling), 1.0, 1e-6);

    for bad in [0.0, -1.0, f64::NAN] {
        assert!(model.supersaturation(Bar::new(bad)).is_nan());
    }
}

/// Run a plan a step at a time, collecting what `plan_ascent` would return.
fn stepped(
    model: &DecoModel,
    from: Meters,
    gases: &[Gas],
    config: &AscentConfig,
) -> Result<(Vec<Stop>, AscentTotals, u32), PlanError> {
    let mut planner = model.ascent_planner(from, gases, config)?;
    let mut stops = Vec::new();
    let mut steps = 0;
    loop {
        steps += 1;
        assert!(steps <= MAX_PLAN_ITERATIONS, "the plan did not finish");
        match planner.step(gases)? {
            AscentStep::Working => {}
            AscentStep::Stop(stop) => {
                assert_eq!(stop.depth, planner.depth());
                stops.push(stop);
            }
            AscentStep::Surfaced(totals) => {
                assert_eq!(planner.depth(), Meters::ZERO);
                // Finished planners keep saying so.
                assert_eq!(planner.step(gases), Ok(AscentStep::Surfaced(totals)));
                return Ok((stops, totals, steps));
            }
            other => panic!("unexpected step {other:?}"),
        }
    }
}

#[test]
fn a_stepped_plan_is_the_one_call_plan() {
    let trimix = Gas::trimix(0.18, 0.45).unwrap();
    let hypoxic = Gas::trimix(0.10, 0.50).unwrap();
    let gas_lists: [&[Gas]; 5] = [
        &[Gas::AIR],
        &[Gas::AIR, Gas::EAN50, Gas::OXYGEN],
        &[trimix, Gas::EAN50, Gas::OXYGEN],
        &[hypoxic, Gas::EAN50],
        &[hypoxic],
    ];
    let configs = [
        AscentConfig::default(),
        AscentConfig::default()
            .with_last_stop(Meters::new(6.0))
            .with_surfacing_rate(3.0)
            .with_gas_switch_minutes(2),
        AscentConfig::default()
            .with_ascent_rate(1.0)
            .with_require_below_ceiling(true),
        AscentConfig::default()
            .with_max_stop_minutes(3)
            .with_min_ppo2(Bar::ZERO),
    ];
    // Deterministic generated dives, as in the robustness tests.
    let mut seed = 7u32;
    let (mut compared, mut succeeded, mut failed) = (0, 0, 0);
    for _ in 0..150 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let depth = Meters::new(6.0 + f64::from(seed % 900) / 10.0);
        let minutes = Minutes::new(1.0 + f64::from((seed >> 10) % 60));
        let gases = gas_lists[(seed >> 16) as usize % gas_lists.len()];
        let config = &configs[(seed >> 20) as usize % configs.len()];
        // Some plans start above the ceiling, some at the bottom.
        let from = if (seed >> 24) % 4 == 0 {
            Meters::new(depth.get() / 3.0)
        } else {
            depth
        };
        let mut model = surface_model();
        model.record(depth, minutes, gases[0]).unwrap();
        let before = model;

        let mut buffer = [Stop::default(); 64];
        let whole = model.plan_ascent(from, gases, config, &mut buffer);
        let pieces = stepped(&model, from, gases, config);
        assert_eq!(model, before);
        match (whole, pieces) {
            (Ok(plan), Ok((stops, totals, steps))) => {
                assert_eq!(plan.stops, &stops[..]);
                assert_eq!(plan.time_to_surface, totals.time_to_surface);
                assert_eq!(plan.stop_time, totals.stop_time);
                assert_eq!(plan.started_above_ceiling, totals.started_above_ceiling);
                assert!(steps <= config.max_iterations());
                succeeded += 1;
            }
            (Err(whole), Err(pieces)) => {
                assert_eq!(whole, pieces);
                failed += 1;
            }
            (whole, pieces) => panic!("plan_ascent gave {whole:?}, stepping gave {pieces:?}"),
        }
        compared += 1;
    }
    assert_eq!(compared, 150);
    assert!(
        succeeded > 60 && failed > 10,
        "{succeeded} plans, {failed} errors"
    );
}

#[test]
fn a_failed_step_leaves_the_planner_as_it_was() {
    // A stop that cannot clear inside the cap: the search fails, repeatedly
    // and identically, and the planner does not move.
    let model = loaded();
    let config = AscentConfig::default().with_max_stop_minutes(1);
    let gases = [Gas::AIR];
    let mut planner = model
        .ascent_planner(Meters::new(40.0), &gases, &config)
        .unwrap();
    let mut failure = None;
    for _ in 0..200 {
        let before = planner;
        if let Err(error) = planner.step(&gases) {
            assert_eq!(planner, before);
            assert_eq!(planner.step(&gases), Err(error));
            assert_eq!(planner, before);
            failure = Some(error);
            break;
        }
    }
    assert_eq!(failure, Some(PlanError::StopTooLong));

    // The start is checked like `plan_ascent`'s.
    let strict = AscentConfig::default().with_require_below_ceiling(true);
    let start = |from: f64, gases: &[Gas], config: &AscentConfig| {
        model
            .ascent_planner(Meters::new(from), gases, config)
            .map(|planner| planner.depth())
    };
    assert_eq!(start(0.0, &gases, &strict), Err(PlanError::AboveCeiling));
    assert_eq!(start(40.0, &[], &config), Err(PlanError::NoGases));
    assert_eq!(
        start(-1.0, &gases, &config),
        Err(PlanError::Calculation(Error::InvalidInput(
            Field::StartingDepth
        )))
    );
    assert_eq!(
        start(40.0, &gases, &config.with_max_iterations(0)),
        Err(PlanError::Calculation(Error::InvalidInput(
            Field::MaxIterations
        )))
    );
    assert_eq!(start(40.0, &gases, &config), Ok(Meters::new(40.0)));
}

#[test]
fn the_gradient_reference_is_dropped_once_the_diver_could_surface() {
    let mut model = loaded();
    assert!(model.in_decompression());
    let first = model.snapshot().gradient_reference.expect("an anchor");

    // Decompress on the schedule the planner gives.
    let from = Meters::new(40.0);
    let mut out = [Stop::default(); 16];
    let plan = model
        .plan_ascent(from, &[Gas::AIR], &AscentConfig::default(), &mut out)
        .unwrap();
    let mut depth = from;
    for stop in plan.stops {
        let leg = Minutes::new((depth.get() - stop.depth.get()) / 10.0);
        model
            .record_transit(depth, stop.depth, leg, Gas::AIR)
            .unwrap();
        // The anchor holds for as long as anything is owed.
        assert_eq!(model.snapshot().gradient_reference, Some(first));
        model.record(stop.depth, stop.duration, Gas::AIR).unwrap();
        depth = stop.depth;
    }
    // The last stop has cleared: nothing is owed, and the anchor has gone
    // while the diver is still in the water.
    assert!(!model.in_decompression());
    assert_eq!(model.snapshot().gradient_reference, None);

    // A second, shallower obligation later in the dive gets its own anchor,
    // not the one left over from the deep part.
    model
        .record(Meters::new(25.0), Minutes::new(60.0), Gas::AIR)
        .unwrap();
    assert!(model.in_decompression());
    let second = model.snapshot().gradient_reference.expect("a new anchor");
    assert!(second < first, "second anchor {second}, first {first}");
}

#[test]
fn no_reference_is_held_before_decompression_is_owed() {
    // Long enough at 30 m that GF Low alone would ask for a stop, but short of
    // owing one: the reference stays empty, and GF High governs.
    let mut model = surface_model();
    let depth = Meters::new(30.0);
    model.record(depth, Minutes::new(10.0), Gas::AIR).unwrap();
    assert!(!model.in_decompression());
    assert_eq!(model.snapshot().gradient_reference, None);
    let high = model.gradient_factors().high();
    let ambient = model.environment().ambient_at(depth);
    assert_eq!(model.gradient_factor_at(ambient), high);

    // Once a stop is owed there is one, and it is where the ceiling is: at
    // the anchor GF Low applies, which is what put the ceiling there.
    model.record(depth, Minutes::new(20.0), Gas::AIR).unwrap();
    assert!(model.in_decompression());
    let reference = model.snapshot().gradient_reference.expect("an anchor");
    close(reference.get(), model.ceiling_pressure().get(), 1e-6);
}
