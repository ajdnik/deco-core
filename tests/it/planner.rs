use crate::common::*;
use deco_core::*;

#[test]
fn direct_ascent_needs_no_stop_buffer_and_preserves_the_model() {
    let model = surface_model();
    let before = model.snapshot();
    let config = AscentConfig::default();
    let summary = model
        .plan_ascent(m(10.0), &[Gas::AIR], &config, &mut [])
        .unwrap();
    assert_eq!(summary.stops.len(), 0);
    assert_eq!(summary.stop_time, Minutes::ZERO);
    assert_eq!(summary.time_to_surface, mins(1.0));
    assert_eq!(model.snapshot(), before);
    let at_surface = model
        .plan_ascent(Meters::ZERO, &[Gas::AIR], &config, &mut [])
        .unwrap();
    assert_eq!(at_surface.time_to_surface, Minutes::ZERO);
    assert_eq!(at_surface.stops.len(), 0);
}

#[test]
fn planner_reports_unusable_gases_and_invalid_start_depths() {
    let model = surface_model();
    let before = model.snapshot();
    let config = AscentConfig::default();
    assert_eq!(
        model.plan_ascent(m(10.0), &[Gas::OXYGEN], &config, &mut []),
        Err(PlanError::NoGasWithinMod)
    );
    for bad in [-1.0, -0.001] {
        assert_eq!(
            model.plan_ascent(m(bad), &[Gas::AIR], &config, &mut []),
            Err(PlanError::Calculation(Error::InvalidInput(
                Field::StartingDepth
            )))
        );
    }
    assert_eq!(model.snapshot(), before);
}

#[test]
fn each_editable_planner_setting_is_validated() {
    let defaults = AscentConfig::default();
    assert_eq!(defaults.validate(), Ok(()));
    for bad in [0.0, -1.0] {
        for (config, field) in [
            (defaults.with_stop_interval(m(bad)), Field::StopInterval),
            (defaults.with_ascent_rate(m(bad)), Field::AscentRate),
            (defaults.with_max_ppo2(bar(bad)), Field::MaxPpo2),
            (defaults.with_last_stop(m(bad)), Field::LastStop),
        ] {
            assert_eq!(config.validate(), Err(Error::InvalidInput(field)));
            assert_eq!(
                surface_model().plan_ascent(Meters::ZERO, &[Gas::AIR], &config, &mut []),
                Err(PlanError::Calculation(Error::InvalidInput(field)))
            );
        }
    }
    let deepest = defaults
        .with_stop_interval(MAX_STOP_DEPTH)
        .with_last_stop(MAX_STOP_DEPTH)
        .with_max_ppo2(Bar::MAX);
    assert_eq!(deepest.validate(), Ok(()));
    let too_deep = MAX_STOP_DEPTH + Meters::from_bits(1);
    for (config, field) in [
        (defaults.with_stop_interval(too_deep), Field::StopInterval),
        (defaults.with_last_stop(too_deep), Field::LastStop),
        (defaults.with_max_ppo2(bar(16.001)), Field::MaxPpo2),
    ] {
        assert_eq!(config.validate(), Err(Error::InvalidInput(field)));
        assert_eq!(
            surface_model().plan_ascent(Meters::ZERO, &[Gas::AIR], &config, &mut []),
            Err(PlanError::Calculation(Error::InvalidInput(field)))
        );
    }
    for bad in [-1.0, -0.001] {
        let config = defaults.with_gas_switch_tolerance(m(bad));
        assert_eq!(
            config.validate(),
            Err(Error::InvalidInput(Field::GasSwitchTolerance))
        );
    }
    assert_eq!(
        defaults.with_gas_switch_tolerance(Meters::ZERO).validate(),
        Ok(())
    );
    assert_eq!(
        defaults.with_max_iterations(MAX_PLAN_ITERATIONS).validate(),
        Ok(())
    );
    assert_eq!(
        defaults
            .with_max_iterations(MAX_PLAN_ITERATIONS + 1)
            .validate(),
        Err(Error::InvalidInput(Field::MaxIterations))
    );
    assert_eq!(defaults.max_stop_minutes(), 600);
    let longest = defaults.with_max_stop_minutes(MAX_STOP_MINUTES);
    assert_eq!(longest.max_stop_minutes(), MAX_STOP_MINUTES);
    assert_eq!(longest.validate(), Ok(()));
    for bad in [0, MAX_STOP_MINUTES + 1] {
        assert_eq!(
            defaults.with_max_stop_minutes(bad).validate(),
            Err(Error::InvalidInput(Field::MaxStop))
        );
    }
    let no_budget = defaults.with_max_iterations(0);
    assert_eq!(
        no_budget.validate(),
        Err(Error::InvalidInput(Field::MaxIterations))
    );
    assert_eq!(
        surface_model().plan_ascent(Meters::ZERO, &[Gas::AIR], &no_budget, &mut []),
        Err(PlanError::Calculation(Error::InvalidInput(
            Field::MaxIterations
        )))
    );
}

#[test]
fn stop_rounding_handles_grid_edges_and_unusable_intervals() {
    for (depth, expected) in [
        (-1.0, 0.0),
        (0.0, 0.0),
        (0.1, 3.0),
        (3.0, 3.0),
        (3.0001, 6.0),
        (5.9, 6.0),
    ] {
        assert_eq!(next_stop_depth(m(depth), m(3.0)), m(expected));
    }
    // The end of the range is still rounded to the deeper side.
    let largest = Meters::from_bits(i64::MAX);
    assert_eq!(next_stop_depth(m(1.0), largest), largest);
    assert_eq!(next_stop_depth(largest, m(3.0)), largest);
    for interval in [0.0, -3.0] {
        assert_eq!(next_stop_depth(m(4.5), m(interval)), m(4.5));
        assert_eq!(next_stop_depth(m(-1.0), m(interval)), Meters::ZERO);
    }
}

#[test]
fn pathological_schedules_terminate_without_changing_live_state() {
    let mut snapshot = surface_model().snapshot();
    snapshot.environment = Environment::new(bar(1.0), m(10.0)).unwrap();
    snapshot.tissues = tensions([5.0; 16], [0.0; 16]).unwrap();
    snapshot.gradient_factors = factors(0.0, 0.0);
    let model = DecoModel::restore(snapshot).unwrap();
    let nitrogen = mix(0.0, 0.0).unwrap();
    let mut out = [Stop::default(); 32];
    // Pure nitrogen keeps the arithmetic simple; turn the breathability check off.
    let anoxic = AscentConfig::default().with_min_ppo2(Bar::ZERO);

    // At zero GF the next step requires a tension below the inspired nitrogen
    // at this stop. Waiting cannot clear it; the per-stop cap must terminate it.
    assert_eq!(
        model.plan_ascent(m(40.0), &[nitrogen], &anoxic, &mut out),
        Err(PlanError::StopTooLong)
    );

    // The smallest step there is still moves the diver, so the schedule ends by
    // filling the buffer.
    let tiny_steps = anoxic.with_stop_interval(m(1e-6)).with_last_stop(m(1e-6));
    assert_eq!(
        model.plan_ascent(m(40.0), &[nitrogen], &tiny_steps, &mut out),
        Err(PlanError::BufferTooSmall)
    );

    assert_eq!(model.snapshot(), snapshot);
}

#[test]
fn a_deeper_last_stop_is_respected_when_the_ceiling_is_shallow() {
    let mut model = surface_model();
    model.record(m(30.0), mins(25.0), Gas::AIR).unwrap();
    let config = AscentConfig::default().with_last_stop(m(12.0));
    assert!(model.ceiling().to_f64() > 0.0 && model.ceiling() < config.last_stop());
    let mut out = [Stop::default(); 32];
    let summary = model
        .plan_ascent(m(30.0), &[Gas::AIR, Gas::EAN50], &config, &mut out)
        .unwrap();
    assert!(!summary.stops.is_empty());
    let stops = summary.stops;
    assert!(stops.iter().all(|stop| stop.depth >= config.last_stop()));
    assert_eq!(stops.last().unwrap().depth, config.last_stop());
}

#[test]
fn ascent_config_getters_return_what_the_builders_set() {
    let config = AscentConfig::default()
        .with_max_iterations(1234)
        .with_stop_interval(m(2.0))
        .with_ascent_rate(m(9.0))
        .with_max_ppo2(bar(1.5))
        .with_last_stop(m(4.0))
        .with_gas_switch_tolerance(m(0.5));
    assert_eq!(config.max_iterations(), 1234);
    assert_eq!(config.stop_interval(), m(2.0));
    assert_eq!(config.ascent_rate(), m(9.0));
    assert_eq!(config.max_ppo2(), bar(1.5));
    assert_eq!(config.last_stop(), m(4.0));
    assert_eq!(config.gas_switch_tolerance(), m(0.5));
    assert!(config.validate().is_ok());
}

/// How long the planner takes over a leg: to the nearest millisecond. The legs
/// here are all far longer than one.
fn leg_time(from: Meters, to: Meters, rate: Meters) -> Minutes {
    let (distance, rate) = ((from - to).as_mm() * 60_000, rate.as_mm());
    Minutes::from_millis((distance + rate / 2) / rate)
}

/// Settings with stops `spacing` apart and an ascent at `rate` a minute.
fn close_stops(spacing: Meters, rate: Meters) -> AscentConfig {
    AscentConfig::default()
        .with_stop_interval(spacing)
        .with_last_stop(spacing)
        .with_ascent_rate(rate)
}

#[test]
fn no_leg_ends_above_the_ceiling_with_stops_close_together() {
    // Eight tries were not enough to settle some leg of each of these.
    let dives = [
        ((52, 1), (19, 5), (23, 56), (76, 5_390)),
        ((70, 1), (19, 56), (41, 70), (173, 30)),
    ];
    for ((depth, minutes), (o2, he), (low, high), (spacing, rate)) in dives {
        let gas = Gas::from_percent(o2, he).unwrap();
        let factors = GradientFactors::from_percent(low, high).unwrap();
        let mut model = DecoModel::new(Environment::SEA_LEVEL_SALT, Variant::C, factors);
        let mut depth = Meters::new(depth);
        model.record(depth, Minutes::new(minutes), gas).unwrap();
        let config = close_stops(Meters::from_mm(spacing), Meters::from_mm(rate));

        let mut planner = model.ascent_planner(depth, &[gas], &config).unwrap();
        for _ in 0..10_000 {
            let step = planner.step(&[gas]).unwrap();
            let to = planner.depth();
            if to < depth {
                let time = leg_time(depth, to, config.ascent_rate());
                model.record_transit(depth, to, time, gas).unwrap();
                assert!(
                    model.ceiling() <= to,
                    "at {to:?} under a ceiling of {:?}",
                    model.ceiling()
                );
                depth = to;
            }
            match step {
                AscentStep::Stop(stop) => model.record(depth, stop.duration, gas).unwrap(),
                AscentStep::Surfaced(_) => break,
                _ => {}
            }
        }
        assert_eq!(depth, Meters::ZERO);
    }
}

#[test]
fn no_loop_leg_ends_above_the_ceiling_with_stops_close_together() {
    let dives = [
        ((78, 2), (14, 16), 1248, (55, 94), (300, 10_020)),
        ((50, 2), (10, 21), 838, (11, 58), (261, 5_490)),
    ];
    for ((depth, minutes), (o2, he), setpoint, (low, high), (spacing, rate)) in dives {
        let diluent = Gas::from_percent(o2, he).unwrap();
        let ccr = Rebreather::new(Bar::from_millibar(setpoint), diluent).unwrap();
        let factors = GradientFactors::from_percent(low, high).unwrap();
        let mut model = DecoModel::new(Environment::SEA_LEVEL_SALT, Variant::C, factors);
        let mut depth = Meters::new(depth);
        // The bottom time is on the diluent, as open circuit.
        model.record(depth, Minutes::new(minutes), diluent).unwrap();
        let config = close_stops(Meters::from_mm(spacing), Meters::from_mm(rate));

        let mut planner = model.loop_ascent_planner(depth, &ccr, &config).unwrap();
        for _ in 0..10_000 {
            let step = planner.step().unwrap();
            let to = planner.depth();
            if to < depth {
                let time = leg_time(depth, to, config.ascent_rate());
                model.record_loop_transit(depth, to, time, &ccr).unwrap();
                assert!(
                    model.ceiling() <= to,
                    "at {to:?} under a ceiling of {:?}",
                    model.ceiling()
                );
                depth = to;
            }
            match step {
                AscentStep::Stop(stop) => model.record_loop(depth, stop.duration, &ccr).unwrap(),
                AscentStep::Surfaced(_) => break,
                _ => {}
            }
        }
        assert_eq!(depth, Meters::ZERO);
    }
}

#[test]
fn a_leg_that_never_settles_is_an_error() {
    // Stops micrometres apart, and a ceiling that moves about as fast as the
    // diver: each try ends a little deeper than the one before.
    let site = Environment::SEA_LEVEL_SALT;
    let gas = Gas::from_percent(10, 45).unwrap();
    let factors = GradientFactors::from_percent(55, 91).unwrap();
    let mut model = DecoModel::new(site, Variant::C, factors);
    model.record(m(63.0), mins(3.0), gas).unwrap();
    let config = close_stops(m(0.000_001), Meters::from_mm(10));
    let mut planner = model.ascent_planner(m(63.0), &[gas], &config).unwrap();
    assert_eq!(planner.step(&[gas]), Err(PlanError::NoProgress));
    assert_eq!(planner.depth(), m(63.0));

    let diluent = Gas::from_percent(14, 60).unwrap();
    let ccr = Rebreather::new(Bar::from_millibar(1061), diluent).unwrap();
    let factors = GradientFactors::from_percent(11, 80).unwrap();
    let mut model = DecoModel::new(site, Variant::C, factors);
    model.record(m(20.0), mins(4.0), diluent).unwrap();
    model.record(m(62.0), mins(1.0), diluent).unwrap();
    let config = close_stops(m(0.000_003), Meters::from_mm(1891));
    let mut planner = model.loop_ascent_planner(m(62.0), &ccr, &config).unwrap();
    assert_eq!(planner.step(), Err(PlanError::NoProgress));
    assert_eq!(planner.depth(), m(62.0));
}

#[test]
fn a_leg_that_goes_nowhere_is_an_error() {
    // The ceiling is just above the only stop, but would be below it on
    // arrival. No stop is needed and no leg can be taken.
    let site = Environment::SEA_LEVEL_SALT;
    let mut stops = [Stop::default(); 8];
    let gas = Gas::from_percent(7, 74).unwrap();
    let factors = GradientFactors::from_percent(10, 30).unwrap();
    let mut model = DecoModel::new(site, Variant::C, factors);
    model.record(m(42.0), secs(207.0), gas).unwrap();
    assert!(model.ceiling() < m(21.0));
    let config = close_stops(m(21.0), Meters::from_mm(1_400));
    let plan = model.plan_ascent(m(42.0), &[gas], &config, &mut stops);
    assert_eq!(plan, Err(PlanError::NoProgress));
    let mut planner = model.ascent_planner(m(42.0), &[gas], &config).unwrap();
    assert_eq!(planner.step(&[gas]), Err(PlanError::NoProgress));
    assert_eq!(planner.depth(), m(42.0));

    let diluent = Gas::from_percent(18, 80).unwrap();
    let ccr = Rebreather::new(Bar::from_millibar(411), diluent).unwrap();
    let factors = GradientFactors::from_percent(5, 38).unwrap();
    let mut model = DecoModel::new(site, Variant::C, factors);
    model.record(m(44.0), secs(188.0), diluent).unwrap();
    assert!(model.ceiling() < m(22.0));
    let config = close_stops(m(22.0), Meters::from_mm(7_700));
    let plan = model.plan_loop_ascent(m(44.0), &ccr, &config, &mut stops);
    assert_eq!(plan, Err(PlanError::NoProgress));
    let mut planner = model.loop_ascent_planner(m(44.0), &ccr, &config).unwrap();
    assert_eq!(planner.step(), Err(PlanError::NoProgress));
    assert_eq!(planner.depth(), m(44.0));
}
