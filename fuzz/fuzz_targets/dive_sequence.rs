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
        // Operations 0 to 6 keep their numbers, so the older seeds mean what
        // they did.
        let operation = input.byte() % 16;
        let next_depth = input.depth();
        let duration = input.duration();
        let gas = input.gas();
        let raw_depth = if operation == 5 { input.raw() } else { 0 };
        let raw_duration = if operation == 5 { input.raw() } else { 0 };
        let before = model;
        // A loop on the chosen gas as diluent, and pressures for the depths.
        let ccr = Rebreather::new(Bar::from_millibar(1300), gas).unwrap();
        let apply = |model: &mut DecoModel| -> Result<(), Error> {
            let env = *model.environment();
            let (here, there) = (env.ambient_at(depth), env.ambient_at(next_depth));
            match operation {
                0 => model.record(next_depth, duration, gas),
                1 => model.record_transit(depth, next_depth, duration, gas),
                2 => model.surface_interval(duration),
                3 => {
                    model.set_gradient_factors(
                        // The deepest depth and the longest time are the whole.
                        GradientFactors::new(
                            Fraction::from_ppm((next_depth.as_mm() * 25 / 3) as u32),
                            Fraction::from_ppm((duration.as_millis() * 5 / 54) as u32),
                        ),
                    );
                    Ok(())
                }
                4 => {
                    *model = DecoModel::restore(model.snapshot())?;
                    Ok(())
                }
                5 => model.record(
                    Meters::from_bits(raw_depth),
                    Minutes::from_bits(raw_duration),
                    gas,
                ),
                7 => model.record_pressure(there, duration, gas),
                8 => model.record_transit_pressure(here, there, duration, gas),
                9 => model.record_loop(next_depth, duration, &ccr),
                10 => model.record_loop_transit(depth, next_depth, duration, &ccr),
                11 => model.surface_interval_on(duration, gas),
                // Out of the water somewhere between 0.5 and 1.1 bar.
                12 => {
                    let ambient = Bar::from_millibar(500 + next_depth.as_mm() / 200);
                    model.surface_interval_at(ambient, duration, gas)
                }
                // Another site: a surface pressure from 0.6 to 1.2 bar.
                13 => {
                    let surface = Bar::from_millibar(600 + next_depth.as_mm() / 200);
                    model.set_environment(Environment::new(surface, Meters::from_cm(1020))?)
                }
                14 => {
                    model.reset_otu();
                    assert_eq!(model.oxygen().otu(), Scalar::ZERO);
                    Ok(())
                }
                15 => {
                    // Readouts must never change the live model.
                    let now = model.supersaturation(there);
                    let surfaced = model.surface_supersaturation();
                    assert!(now.unwrap() >= Scalar::ZERO);
                    assert!(surfaced >= Scalar::ZERO);
                    // Up to 6550 m, and the wait reported is long enough.
                    let altitude = Meters::from_mm(next_depth.as_mm() * 50);
                    if let Some(wait) = model.time_to_altitude(altitude)? {
                        let mut rested = *model;
                        rested.surface_interval(wait)?;
                        assert!(rested.permits_altitude(altitude));
                    }
                    Ok(())
                }
                _ => {
                    // NDL probes must never change the live model.
                    let limit = model.no_decompression_limit(next_depth, gas)?;
                    assert_eq!(Ok(limit), model.no_decompression_limit_pressure(there, gas));
                    for limit in [limit, model.loop_no_decompression_limit(next_depth, &ccr)?] {
                        match limit {
                            Ndl::Limit(t) | Ndl::BeyondHorizon(t) => {
                                assert!((Minutes::ZERO..=Minutes::new(6350)).contains(&t))
                            }
                            Ndl::Unlimited => assert!(!model.in_decompression()),
                            Ndl::AlreadyInDecompression => assert!(model.in_decompression()),
                            other => panic!("unknown outcome {other:?}"),
                        }
                    }
                    Ok(())
                }
            }
        };
        let result = apply(&mut model);
        assert_eq!(result, apply(&mut restored));
        assert_eq!(model, restored);
        if result.is_err() || operation == 6 || operation == 15 {
            assert_eq!(model, before);
        }
        if result.is_ok() {
            match operation {
                0 | 1 | 7..=10 => depth = next_depth,
                2 | 11 | 12 => depth = Meters::ZERO,
                _ => {}
            }
        }
        assert_model(&model);
        // Simulate a restart between every pair of commands.
        restored = DecoModel::restore(model.snapshot()).unwrap();
    }
});
