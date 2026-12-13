use crate::common::*;
use deco_core::*;

#[test]
fn direct_ascent_needs_no_stop_buffer_and_preserves_the_model() {
    let model = surface_model();
    let before = model.snapshot();
    let config = AscentConfig::default();
    let summary = model
        .plan_ascent(Meters::new(10.0), &[Gas::AIR], &config, &mut [])
        .unwrap();
    assert_eq!(summary.stops.len(), 0);
    assert_eq!(summary.stop_time, Minutes::ZERO);
    assert_eq!(summary.time_to_surface, Minutes::new(1.0));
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
        model.plan_ascent(Meters::new(10.0), &[Gas::OXYGEN], &config, &mut []),
        Err(PlanError::NoGasWithinMod)
    );
    for bad in [-1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            model.plan_ascent(Meters::new(bad), &[Gas::AIR], &config, &mut []),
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
    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        for (config, field) in [
            (
                defaults.with_stop_interval(Meters::new(bad)),
                Field::StopInterval,
            ),
            (defaults.with_ascent_rate(bad), Field::AscentRate),
            (defaults.with_max_ppo2(Bar::new(bad)), Field::MaxPpo2),
            (defaults.with_last_stop(Meters::new(bad)), Field::LastStop),
        ] {
            assert_eq!(config.validate(), Err(Error::InvalidInput(field)));
            assert_eq!(
                surface_model().plan_ascent(Meters::ZERO, &[Gas::AIR], &config, &mut []),
                Err(PlanError::Calculation(Error::InvalidInput(field)))
            );
        }
    }
    for bad in [-1.0, f64::NAN, f64::INFINITY] {
        let config = defaults.with_gas_switch_tolerance(Meters::new(bad));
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
        assert_eq!(
            next_stop_depth(Meters::new(depth), Meters::new(3.0)),
            Meters::new(expected)
        );
    }
    for interval in [0.0, -3.0, f64::NAN] {
        assert_eq!(
            next_stop_depth(Meters::new(4.5), Meters::new(interval)),
            Meters::new(4.5)
        );
        assert_eq!(
            next_stop_depth(Meters::new(-1.0), Meters::new(interval)),
            Meters::ZERO
        );
    }
}

#[test]
fn pathological_schedules_terminate_without_changing_live_state() {
    let mut snapshot = surface_model().snapshot();
    snapshot.environment = Environment::new(Bar::new(1.0), 10.0).unwrap();
    snapshot.tissues = Tissues::from_tensions([5.0; 16], [0.0; 16]).unwrap();
    snapshot.gradient_factors = GradientFactors::new(0.0, 0.0).unwrap();
    let model = DecoModel::restore(snapshot).unwrap();
    let nitrogen = Gas::new(0.0, 0.0).unwrap();
    let mut out = [Stop::default(); 32];
    // Pure nitrogen keeps the arithmetic simple; turn the breathability check off.
    let anoxic = AscentConfig::default().with_min_ppo2(Bar::ZERO);

    // At zero GF the next step requires a tension below the inspired nitrogen
    // at this stop. Waiting cannot clear it; the per-stop cap must terminate it.
    assert_eq!(
        model.plan_ascent(Meters::new(40.0), &[nitrogen], &anoxic, &mut out),
        Err(PlanError::StopTooLong)
    );

    // A positive but sub-ULP step cannot move the next depth in floating point.
    let tiny_steps = anoxic
        .with_stop_interval(Meters::new(1e-20))
        .with_last_stop(Meters::new(1e-20));
    assert_eq!(
        model.plan_ascent(Meters::new(40.0), &[nitrogen], &tiny_steps, &mut out),
        Err(PlanError::NoProgress)
    );

    let overflowing_grid = anoxic.with_stop_interval(Meters::new(f64::MIN_POSITIVE));
    assert_eq!(
        model.plan_ascent(Meters::new(40.0), &[nitrogen], &overflowing_grid, &mut out),
        Err(PlanError::Calculation(Error::NumericalFailure))
    );
    assert_eq!(model.snapshot(), snapshot);
}

#[test]
fn a_deeper_last_stop_is_respected_when_the_ceiling_is_shallow() {
    let mut model = surface_model();
    model
        .record(Meters::new(30.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    let config = AscentConfig::default().with_last_stop(Meters::new(12.0));
    assert!(model.ceiling().get() > 0.0 && model.ceiling() < config.last_stop());
    let mut out = [Stop::default(); 32];
    let summary = model
        .plan_ascent(
            Meters::new(30.0),
            &[Gas::AIR, Gas::EAN50],
            &config,
            &mut out,
        )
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
        .with_stop_interval(Meters::new(2.0))
        .with_ascent_rate(9.0)
        .with_max_ppo2(Bar::new(1.5))
        .with_last_stop(Meters::new(4.0))
        .with_gas_switch_tolerance(Meters::new(0.5));
    assert_eq!(config.max_iterations(), 1234);
    assert_eq!(config.stop_interval(), Meters::new(2.0));
    assert_eq!(config.ascent_rate(), 9.0);
    assert_eq!(config.max_ppo2(), Bar::new(1.5));
    assert_eq!(config.last_stop(), Meters::new(4.0));
    assert_eq!(config.gas_switch_tolerance(), Meters::new(0.5));
    assert!(config.validate().is_ok());
}
