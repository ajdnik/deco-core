use deco_core::*;

fn surface_model() -> DecoModel {
    DecoModel::new(
        Environment::default(),
        Variant::C,
        GradientFactors::default(),
    )
}

#[test]
fn direct_ascent_needs_no_stop_buffer_and_preserves_the_model() {
    let model = surface_model();
    let before = model.snapshot();
    let config = AscentConfig::default();
    let summary = plan_ascent(&model, Meters::new(10.0), &[Gas::AIR], &config, &mut []).unwrap();
    assert_eq!(summary.stop_count, 0);
    assert_eq!(summary.stop_time, Minutes::ZERO);
    assert_eq!(summary.time_to_surface, Minutes::new(1.0));
    assert_eq!(summary.stops(&[]), Some([].as_slice()));
    assert_eq!(model.snapshot(), before);
    let at_surface = plan_ascent(&model, Meters::ZERO, &[Gas::AIR], &config, &mut []).unwrap();
    assert_eq!(at_surface.time_to_surface, Minutes::ZERO);
    assert_eq!(at_surface.stop_count, 0);
}

#[test]
fn planner_reports_unusable_gases_and_invalid_start_depths() {
    let model = surface_model();
    let before = model.snapshot();
    let config = AscentConfig::default();
    assert_eq!(
        plan_ascent(&model, Meters::new(10.0), &[Gas::OXYGEN], &config, &mut []),
        Err(PlanError::NoGasWithinMod)
    );
    for bad in [-1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            plan_ascent(&model, Meters::new(bad), &[Gas::AIR], &config, &mut []),
            Err(PlanError::Calculation(Error::InvalidInput(
                "starting depth"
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
                AscentConfig {
                    stop_interval: Meters::new(bad),
                    ..defaults
                },
                "stop interval",
            ),
            (
                AscentConfig {
                    ascent_rate: bad,
                    ..defaults
                },
                "ascent rate",
            ),
            (
                AscentConfig {
                    max_ppo2: Bar::new(bad),
                    ..defaults
                },
                "maximum oxygen pressure",
            ),
            (
                AscentConfig {
                    last_stop: Meters::new(bad),
                    ..defaults
                },
                "last stop",
            ),
        ] {
            assert_eq!(config.validate(), Err(Error::InvalidInput(field)));
            assert_eq!(
                plan_ascent(
                    &surface_model(),
                    Meters::ZERO,
                    &[Gas::AIR],
                    &config,
                    &mut []
                ),
                Err(PlanError::Calculation(Error::InvalidInput(field)))
            );
        }
    }
    for bad in [-1.0, f64::NAN, f64::INFINITY] {
        let config = AscentConfig {
            gas_switch_tolerance: Meters::new(bad),
            ..defaults
        };
        assert_eq!(
            config.validate(),
            Err(Error::InvalidInput("gas switch tolerance"))
        );
    }
    assert_eq!(
        AscentConfig {
            gas_switch_tolerance: Meters::ZERO,
            ..defaults
        }
        .validate(),
        Ok(())
    );
    let no_budget = AscentConfig {
        max_iterations: 0,
        ..defaults
    };
    assert_eq!(
        no_budget.validate(),
        Err(Error::InvalidInput("iteration budget"))
    );
    assert_eq!(
        plan_ascent(
            &surface_model(),
            Meters::ZERO,
            &[Gas::AIR],
            &no_budget,
            &mut []
        ),
        Err(PlanError::Calculation(Error::InvalidInput(
            "iteration budget"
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

    // At zero GF the next step requires a tension below the inspired nitrogen
    // at this stop. Waiting cannot clear it; the per-stop cap must terminate it.
    assert_eq!(
        plan_ascent(
            &model,
            Meters::new(40.0),
            &[nitrogen],
            &AscentConfig::default(),
            &mut out
        ),
        Err(PlanError::StopTooLong)
    );

    // A positive but sub-ULP step cannot move the next depth in floating point.
    let tiny_steps = AscentConfig {
        stop_interval: Meters::new(1e-20),
        last_stop: Meters::new(1e-20),
        ..AscentConfig::default()
    };
    assert_eq!(
        plan_ascent(
            &model,
            Meters::new(40.0),
            &[nitrogen],
            &tiny_steps,
            &mut out
        ),
        Err(PlanError::NoProgress)
    );

    let overflowing_grid = AscentConfig {
        stop_interval: Meters::new(f64::MIN_POSITIVE),
        ..AscentConfig::default()
    };
    assert_eq!(
        plan_ascent(
            &model,
            Meters::new(40.0),
            &[nitrogen],
            &overflowing_grid,
            &mut out
        ),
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
    let config = AscentConfig {
        last_stop: Meters::new(12.0),
        ..AscentConfig::default()
    };
    assert!(model.ceiling().get() > 0.0 && model.ceiling() < config.last_stop);
    let mut out = [Stop::default(); 32];
    let summary = plan_ascent(
        &model,
        Meters::new(30.0),
        &[Gas::AIR, Gas::EAN50],
        &config,
        &mut out,
    )
    .unwrap();
    assert!(summary.stop_count > 0);
    let stops = summary.stops(&out).unwrap();
    assert!(stops.iter().all(|stop| stop.depth >= config.last_stop));
    assert_eq!(stops.last().unwrap().depth, config.last_stop);
}
