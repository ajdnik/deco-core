use crate::common::*;
use deco_core::*;

#[test]
fn equilibrium_uses_dry_gas_pressure_in_every_compartment() {
    let gas = mix(0.20, 0.40).unwrap();
    let pressure = bar(1.0 + Bar::WATER_VAPOUR.to_f64());
    let tissues = Tissues::equilibrated(pressure, gas).unwrap();
    for i in 0..16 {
        approx(tissues.nitrogen()[i].to_f64(), 0.40);
        approx(tissues.helium()[i].to_f64(), 0.40);
        approx(tissues.tension(i).map(Bar::to_f64).unwrap(), 0.80);
    }
    for pressure in [0.0, Bar::WATER_VAPOUR.to_f64(), -1.0, 16.1] {
        assert_eq!(
            Tissues::equilibrated(bar(pressure), gas),
            Err(Error::InvalidInput(Field::SurfacePressure))
        );
    }
}

#[test]
fn each_inert_gas_moves_halfway_to_equilibrium_in_its_half_time() {
    let ambient = bar(4.0 + Bar::WATER_VAPOUR.to_f64());
    for variant in [Variant::A, Variant::C] {
        for (gas, table, helium) in [
            (mix(0.0, 0.0).unwrap(), n2_table(variant), false),
            (mix(0.0, 1.0).unwrap(), he_table(variant), true),
        ] {
            for (i, &half_time) in table.half_times.iter().enumerate() {
                let mut tissues = tensions([0.0; 16], [0.0; 16]).unwrap();
                tissues
                    .constant_depth(ambient, gas, mins(half_time), variant)
                    .unwrap();
                approx(tissues.tension(i).map(Bar::to_f64).unwrap(), 2.0);
                let absent_gas = if helium {
                    tissues.nitrogen()
                } else {
                    tissues.helium()
                };
                assert_eq!(absent_gas, &[Bar::ZERO; 16]);

                tissues
                    .constant_depth(ambient, Gas::OXYGEN, mins(half_time), variant)
                    .unwrap();
                approx(tissues.tension(i).map(Bar::to_f64).unwrap(), 1.0);
            }
        }
    }
}

#[test]
fn pure_gas_blends_preserve_coefficients_at_extreme_tensions() {
    for variant in [Variant::A, Variant::C] {
        for tension in [1e-12, 1.0, 16.0] {
            for helium in [false, true] {
                let (n2, he, table) = if helium {
                    ([0.0; 16], [tension; 16], he_table(variant))
                } else {
                    ([tension; 16], [0.0; 16], n2_table(variant))
                };
                let tissues = tensions(n2, he).unwrap();
                for i in 0..16 {
                    approx(tissues.blended_a(i, variant).unwrap().to_f64(), table.a[i]);
                    approx(tissues.blended_b(i, variant).unwrap().to_f64(), table.b[i]);
                }
            }
        }
    }
}

#[test]
fn mixed_gas_blends_stay_between_coefficients_at_extreme_tensions() {
    for variant in [Variant::A, Variant::C] {
        for tension in [1e-12, 8.0] {
            let tissues = tensions([tension; 16], [tension; 16]).unwrap();
            for i in 0..16 {
                for (value, n2, he) in [
                    (
                        tissues.blended_a(i, variant).unwrap().to_f64(),
                        n2_table(variant).a[i],
                        he_table(variant).a[i],
                    ),
                    (
                        tissues.blended_b(i, variant).unwrap().to_f64(),
                        n2_table(variant).b[i],
                        he_table(variant).b[i],
                    ),
                ] {
                    assert!(value >= n2.min(he) - 1e-9 && value <= n2.max(he) + 1e-9);
                }
            }
        }
    }
}

#[test]
fn transit_agrees_with_constant_pressure_and_subdivided_travel() {
    let gas = mix(0.20, 0.40).unwrap();
    for variant in [Variant::A, Variant::C] {
        let initial = Tissues::equilibrated(Bar::STANDARD_ATMOSPHERE, Gas::AIR).unwrap();
        let mut constant = initial;
        constant
            .constant_depth(bar(4.0), gas, mins(10.0), variant)
            .unwrap();
        let mut stationary = initial;
        stationary
            .transit(bar(4.0), bar(4.0), gas, mins(10.0), variant)
            .unwrap();
        for i in 0..16 {
            approx(
                stationary.nitrogen()[i].to_f64(),
                constant.nitrogen()[i].to_f64(),
            );
            approx(
                stationary.helium()[i].to_f64(),
                constant.helium()[i].to_f64(),
            );
        }

        // A linear ramp integrated in one piece must match the same ramp in two pieces.
        for (from, to) in [(1.0, 5.0), (5.0, 1.0)] {
            let mut whole = initial;
            whole
                .transit(bar(from), bar(to), gas, mins(4.0), variant)
                .unwrap();
            let mut split = initial;
            split
                .transit(bar(from), bar(3.0), gas, mins(2.0), variant)
                .unwrap();
            split
                .transit(bar(3.0), bar(to), gas, mins(2.0), variant)
                .unwrap();
            for i in 0..16 {
                approx(whole.nitrogen()[i].to_f64(), split.nitrogen()[i].to_f64());
                approx(whole.helium()[i].to_f64(), split.helium()[i].to_f64());
            }
        }
    }
}

#[test]
fn rejected_tissue_updates_preserve_both_gases() {
    let initial = Tissues::equilibrated(Bar::STANDARD_ATMOSPHERE, Gas::AIR).unwrap();
    let mut tissues = initial;
    for bad in [-1.0, -0.001] {
        assert_eq!(
            tissues.constant_depth(bar(4.0), Gas::AIR, mins(bad), Variant::C),
            Err(Error::InvalidInput(Field::Duration))
        );
        assert_eq!(
            tissues.transit(bar(1.0), bar(4.0), Gas::AIR, mins(bad), Variant::C),
            Err(Error::InvalidInput(Field::Duration))
        );
        assert_eq!(tissues, initial);
    }
    for bad in [0.0, Bar::WATER_VAPOUR.to_f64(), 16.1] {
        assert_eq!(
            tissues.constant_depth(bar(bad), Gas::AIR, mins(1.0), Variant::C),
            Err(Error::InvalidInput(Field::AmbientPressure))
        );
        for (from, to) in [(bar(bad), bar(4.0)), (bar(4.0), bar(bad))] {
            assert_eq!(
                tissues.transit(from, to, Gas::AIR, mins(1.0), Variant::C),
                Err(Error::InvalidInput(Field::AmbientPressure))
            );
            assert_eq!(tissues, initial);
        }
    }
    assert_eq!(
        tissues.transit(bar(1.0), bar(4.0), Gas::AIR, Minutes::ZERO, Variant::C),
        Err(Error::InvalidInput(Field::Duration))
    );
    assert_eq!(tissues, initial);
    tissues
        .constant_depth(bar(4.0), Gas::AIR, Minutes::ZERO, Variant::C)
        .unwrap();
    tissues
        .transit(bar(4.0), bar(4.0), Gas::AIR, Minutes::ZERO, Variant::C)
        .unwrap();
    assert_eq!(tissues, initial);
}

#[test]
fn restored_tensions_reject_corruption_in_either_gas() {
    for bad in [-1.0, -0.001] {
        let mut corrupted = [1.0; 16];
        corrupted[15] = bad;
        assert_eq!(
            tensions(corrupted, [0.0; 16]),
            Err(Error::InvalidInput(Field::NitrogenTension))
        );
        assert_eq!(
            tensions([0.0; 16], corrupted),
            Err(Error::InvalidInput(Field::HeliumTension))
        );
    }
    assert_eq!(
        tensions([8.1; 16], [8.1; 16]),
        Err(Error::InvalidInput(Field::TotalTension))
    );
}

#[test]
fn blended_coefficients_and_ceilings_agree_at_the_m_value() {
    let tissues = tensions([3.0; 16], [1.0; 16]).unwrap();
    let empty = tensions([0.0; 16], [0.0; 16]).unwrap();
    for variant in [Variant::A, Variant::C] {
        let mut highest = f64::NEG_INFINITY;
        for i in 0..16 {
            let a = tissues.blended_a(i, variant).unwrap().to_f64();
            let b = tissues.blended_b(i, variant).unwrap().to_f64();
            approx(
                a,
                0.75 * n2_table(variant).a[i] + 0.25 * he_table(variant).a[i],
            );
            approx(
                b,
                0.75 * n2_table(variant).b[i] + 0.25 * he_table(variant).b[i],
            );
            let ceiling = tissues.ceiling_pressure(i, variant).unwrap();
            approx(tissues.m_value(i, ceiling, variant).unwrap().to_f64(), 4.0);
            highest = highest.max(ceiling.to_f64());
            assert_eq!(empty.blended_a(i, variant), Some(variant.nitrogen().a[i]));
            assert_eq!(empty.blended_b(i, variant), Some(variant.nitrogen().b[i]));
        }
        approx(tissues.controlling_pressure(variant).to_f64(), highest);
        for i in [16, usize::MAX] {
            assert_eq!(tissues.tension(i).map(Bar::to_f64), None);
            assert_eq!(tissues.blended_a(i, variant), None);
            assert_eq!(tissues.blended_b(i, variant), None);
            assert_eq!(tissues.ceiling_pressure(i, variant), None);
            assert_eq!(tissues.m_value(i, Bar::STANDARD_ATMOSPHERE, variant), None);
        }
    }
}

#[test]
fn tiny_positive_uptake_does_not_erase_existing_tension() {
    let initial = 1e-12;
    let mut tissues = tensions([initial; COMPARTMENTS], [0.0; COMPARTMENTS]).unwrap();
    tissues
        .constant_depth(
            bar(1.0 + Bar::WATER_VAPOUR.to_f64()),
            mix(0.0, 0.0).unwrap(),
            Minutes::from_millis(1),
            Variant::C,
        )
        .unwrap();
    for &tension in tissues.nitrogen() {
        assert!(
            tension >= bar(initial),
            "uptake lowered tissue tension to {tension}"
        );
    }
}

#[test]
fn stationary_transit_matches_constant_depth_for_tiny_exposures() {
    for variant in [Variant::A, Variant::C] {
        for gas in [mix(0.0, 0.0).unwrap(), mix(0.0, 1.0).unwrap()] {
            let initial = tensions([1e-12; COMPARTMENTS], [1e-12; COMPARTMENTS]).unwrap();
            let pressure = bar(1.0 + Bar::WATER_VAPOUR.to_f64());
            let mut constant = initial;
            let mut stationary = initial;
            constant
                .constant_depth(pressure, gas, Minutes::from_millis(1), variant)
                .unwrap();
            stationary
                .transit(pressure, pressure, gas, Minutes::from_millis(1), variant)
                .unwrap();
            for (&a, &b) in constant
                .nitrogen()
                .iter()
                .chain(constant.helium())
                .zip(stationary.nitrogen().iter().chain(stationary.helium()))
            {
                assert_eq!(a.to_bits(), b.to_bits());
            }
        }
    }
}

#[test]
fn maximum_finite_duration_reaches_inspired_tensions() {
    let ambient = bar(4.0);
    let gas = mix(0.20, 0.40).unwrap();
    let dry = ambient.to_f64() - Bar::WATER_VAPOUR.to_f64();
    for variant in [Variant::A, Variant::C] {
        let mut tissues = tensions([1.0; COMPARTMENTS], [0.0; COMPARTMENTS]).unwrap();
        tissues
            .constant_depth(ambient, gas, Minutes::from_millis(i64::MAX), variant)
            .unwrap();
        for (&n, &h) in tissues.nitrogen().iter().zip(tissues.helium()) {
            approx(n.to_f64(), dry * gas.n2().to_f64());
            approx(h.to_f64(), dry * gas.he().to_f64());
        }
    }
}

#[test]
fn moving_transit_matches_high_precision_reference() {
    // Independent 100-digit Decimal evaluation of the real Schreiner equation
    // (ln(2)/4), rounded once to f64. These are accuracy tests, not proofs.
    let cases = [
        (0.0, 1.0, 2.0, 4.0, 0.7786524795555183),
        (3.0, 2.0, 1.0, 4.0, 2.221347520444482),
        (1.0, 1.0, 4.0, 1.0, 1.2455445675865247),
        (2.0, 4.0, 1.0, 1.0, 2.072662601906046),
        (1.0, 1.0, 2.0, 0.01, 1.0008659337205483),
    ];
    let gas = mix(0.0, 0.0).unwrap();
    for (initial, start, end, duration, expected) in cases {
        let mut tissues = tensions([initial; COMPARTMENTS], [0.0; COMPARTMENTS]).unwrap();
        tissues
            .transit(
                bar(start + Bar::WATER_VAPOUR.to_f64()),
                bar(end + Bar::WATER_VAPOUR.to_f64()),
                gas,
                mins(duration),
                Variant::A,
            )
            .unwrap();
        let actual = tissues.nitrogen()[0].to_f64();
        assert!(
            (actual - expected).abs() <= 1e-11,
            "{start}->{end} in {duration}: {actual} vs {expected}"
        );
    }
}
