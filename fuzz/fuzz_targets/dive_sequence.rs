#![no_main]

use deco_core::*;
use deco_core_fuzz::{Input, assert_model};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut input = Input::new(data);
    let mut model = input.model();
    let mut restored = DecoModel::restore(model.snapshot()).unwrap();
    let mut depth = Meters::ZERO;
    for _ in 0..32 {
        if input.is_empty() {
            break;
        }
        let operation = input.byte() % 7;
        let next_depth = input.depth();
        let duration = input.duration();
        let gas = input.gas();
        let raw_depth = if operation == 5 { input.float() } else { 0.0 };
        let raw_duration = if operation == 5 { input.float() } else { 0.0 };
        let before = model;
        let apply = |model: &mut DecoModel| -> Result<(), Error> {
            match operation {
                0 => model.record(next_depth, duration, gas),
                1 => model.record_transit(depth, next_depth, duration, gas),
                2 => model.surface_interval(duration),
                3 => {
                    model.set_gradient_factors(
                        GradientFactors::new(next_depth.get() / 120.0, duration.get() / 180.0)
                            .unwrap(),
                    );
                    Ok(())
                }
                4 => {
                    *model = DecoModel::restore(model.snapshot())?;
                    Ok(())
                }
                5 => model.record(Meters::new(raw_depth), Minutes::new(raw_duration), gas),
                _ => {
                    // NDL probes must never change the live model.
                    match model.no_decompression_limit(next_depth, gas)? {
                        Ndl::Limit(t) | Ndl::BeyondHorizon(t) => {
                            assert!(t.is_finite() && (0.0..=6350.0).contains(&t.get()))
                        }
                        Ndl::Unlimited => assert!(!model.in_decompression()),
                        Ndl::AlreadyInDecompression => assert!(model.in_decompression()),
                    }
                    Ok(())
                }
            }
        };
        let result = apply(&mut model);
        assert_eq!(result, apply(&mut restored));
        assert_eq!(model, restored);
        if result.is_err() || operation == 6 {
            assert_eq!(model, before);
        }
        if result.is_ok() {
            match operation {
                0 | 1 => depth = next_depth,
                2 => depth = Meters::ZERO,
                _ => {}
            }
        }
        assert_model(&model);
        // Simulate a restart between every pair of commands.
        restored = DecoModel::restore(model.snapshot()).unwrap();
    }
});
