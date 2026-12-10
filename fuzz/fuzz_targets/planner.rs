#![no_main]

use deco_core::*;
use deco_core_fuzz::{assert_model, Input};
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
    let config = AscentConfig {
        // Bound work even when the remaining configuration is pathological.
        max_iterations: u32::from(input.word() % 1025),
        stop_interval: Meters::new(input.setting(3.0, 12.0)),
        ascent_rate: input.setting(10.0, 30.0),
        max_ppo2: Bar::new(input.setting(1.6, 2.0)),
        last_stop: Meters::new(input.setting(3.0, 12.0)),
        gas_switch_tolerance: Meters::new(input.setting(0.3, 1.0)),
    };
    let mut gases = Vec::new();
    for _ in 0..input.byte() % 7 {
        gases.push(input.gas());
    }
    let capacity = usize::from(input.byte() % 33);
    let sentinel = Stop {
        depth: Meters::new(-1.0),
        duration: Minutes::new(-1.0),
        gas: Gas::AIR,
    };
    let mut out = [sentinel; 32];
    let before = model;
    let result = plan_ascent(&model, from, &gases, &config, &mut out[..capacity]);
    assert_eq!(model, before);
    assert_model(&model);
    // Both successful and failed calls must respect the caller's slice boundary.
    assert!(out[capacity..].iter().all(|stop| *stop == sentinel));
    if config.validate().is_err() || !from.is_finite() || from.get() < 0.0 || gases.is_empty() {
        assert!(result.is_err());
    }
    if let Ok(summary) = result {
        assert!(summary.stop_count <= capacity);
        assert!(summary.time_to_surface.is_finite() && summary.time_to_surface.get() >= 0.0);
        assert!(summary.stop_time.is_finite() && summary.stop_time.get() >= 0.0);
        assert!(summary.time_to_surface >= summary.stop_time);
        let stops = summary.stops(&out[..capacity]).unwrap();
        let mut previous = from;
        let mut minutes = 0.0;
        for stop in stops {
            assert!(stop.depth.is_finite() && stop.depth.get() > 0.0 && stop.depth <= previous);
            assert!(stop.duration.is_finite() && (1.0..=600.0).contains(&stop.duration.get()));
            assert_eq!(stop.duration.get().fract(), 0.0);
            assert!(gases.contains(&stop.gas));
            assert!(stop.gas.is_within_mod(
                stop.depth,
                config.max_ppo2,
                model.environment().meters_per_bar(),
                config.gas_switch_tolerance
            ));
            previous = stop.depth;
            minutes += stop.duration.get();
        }
        assert_eq!(summary.stop_time.get(), minutes);
        let expected = minutes + from.get() / config.ascent_rate;
        assert!((summary.time_to_surface.get() - expected).abs() <= 1e-8 * expected.abs().max(1.0));
        assert!(out[summary.stop_count..]
            .iter()
            .all(|stop| *stop == sentinel));
    }
});
