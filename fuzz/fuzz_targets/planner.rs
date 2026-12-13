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
    }
    if let Ok(summary) = result {
        assert!(summary.stops.len() <= capacity);
        assert!(summary.time_to_surface.is_finite() && summary.time_to_surface.get() >= 0.0);
        assert!(summary.stop_time.is_finite() && summary.stop_time.get() >= 0.0);
        assert!(summary.time_to_surface >= summary.stop_time);
        let stops = summary.stops;
        let mut previous = from;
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
            previous = stop.depth;
            minutes += stop.duration.get();
        }
        assert_eq!(summary.stop_time.get(), minutes);
        let expected = minutes + from.get() / config.ascent_rate();
        assert!((summary.time_to_surface.get() - expected).abs() <= 1e-8 * expected.abs().max(1.0));
        written = Some(summary.stops.len());
    }
    // Entries past the returned stops are untouched.
    if let Some(written) = written {
        assert!(out[written..capacity].iter().all(|stop| *stop == sentinel));
    }
});
