use deco_core::*;

fn close(actual: f64, expected: f64) {
    assert!(
        (actual - expected).abs() < 1e-10,
        "expected {expected}, got {actual}"
    );
}

#[test]
fn equilibrium_uses_dry_gas_pressure_in_every_compartment() {
    let gas = Gas::trimix(0.20, 0.40).unwrap();
    let pressure = Bar::new(1.0 + Bar::WATER_VAPOUR.get());
    let tissues = Tissues::equilibrated(pressure, gas).unwrap();
    for i in 0..16 {
        close(tissues.nitrogen()[i], 0.40);
        close(tissues.helium()[i], 0.40);
        close(tissues.tension(i).unwrap(), 0.80);
    }
    for pressure in [0.0, Bar::WATER_VAPOUR.get(), -1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            Tissues::equilibrated(Bar::new(pressure), gas),
            Err(Error::InvalidInput("surface pressure"))
        );
    }
}

#[test]
fn each_inert_gas_moves_halfway_to_equilibrium_in_its_half_time() {
    let ambient = Bar::new(4.0 + Bar::WATER_VAPOUR.get());
    for variant in [Variant::A, Variant::C] {
        for (gas, table, helium) in [
            (Gas::new(0.0, 0.0).unwrap(), variant.nitrogen(), false),
            (Gas::new(0.0, 1.0).unwrap(), variant.helium(), true),
        ] {
            for (i, &half_time) in table.half_times.iter().enumerate() {
                let mut tissues = Tissues::from_tensions([0.0; 16], [0.0; 16]).unwrap();
                tissues
                    .constant_depth(ambient, gas, Minutes::new(half_time), variant)
                    .unwrap();
                close(tissues.tension(i).unwrap(), 2.0);
                let absent_gas = if helium {
                    tissues.nitrogen()
                } else {
                    tissues.helium()
                };
                assert_eq!(absent_gas, &[0.0; 16]);

                tissues
                    .constant_depth(ambient, Gas::OXYGEN, Minutes::new(half_time), variant)
                    .unwrap();
                close(tissues.tension(i).unwrap(), 1.0);
            }
        }
    }
}

#[test]
fn pure_gas_blends_preserve_coefficients_at_extreme_tensions() {
    for variant in [Variant::A, Variant::C] {
        for tension in [f64::from_bits(1), f64::MIN_POSITIVE, 1.0, f64::MAX] {
            for helium in [false, true] {
                let (n2, he, table) = if helium {
                    ([0.0; 16], [tension; 16], variant.helium())
                } else {
                    ([tension; 16], [0.0; 16], variant.nitrogen())
                };
                let tissues = Tissues::from_tensions(n2, he).unwrap();
                for i in 0..16 {
                    assert_eq!(tissues.blended_a(i, variant).unwrap(), table.a[i]);
                    assert_eq!(tissues.blended_b(i, variant).unwrap(), table.b[i]);
                }
            }
        }
    }
}

#[test]
fn mixed_gas_blends_stay_between_coefficients_at_extreme_tensions() {
    for variant in [Variant::A, Variant::C] {
        for tension in [f64::from_bits(1), f64::MAX / 2.0] {
            let tissues = Tissues::from_tensions([tension; 16], [tension; 16]).unwrap();
            for i in 0..16 {
                for (value, n2, he) in [
                    (
                        tissues.blended_a(i, variant).unwrap(),
                        variant.nitrogen().a[i],
                        variant.helium().a[i],
                    ),
                    (
                        tissues.blended_b(i, variant).unwrap(),
                        variant.nitrogen().b[i],
                        variant.helium().b[i],
                    ),
                ] {
                    assert!(value.is_finite() && value >= n2.min(he) && value <= n2.max(he));
                }
            }
        }
    }
}

#[test]
fn transit_agrees_with_constant_pressure_and_subdivided_travel() {
    let gas = Gas::trimix(0.20, 0.40).unwrap();
    for variant in [Variant::A, Variant::C] {
        let initial = Tissues::equilibrated(Bar::STANDARD_ATMOSPHERE, Gas::AIR).unwrap();
        let mut constant = initial;
        constant
            .constant_depth(Bar::new(4.0), gas, Minutes::new(10.0), variant)
            .unwrap();
        let mut stationary = initial;
        stationary
            .transit(
                Bar::new(4.0),
                Bar::new(4.0),
                gas,
                Minutes::new(10.0),
                variant,
            )
            .unwrap();
        for i in 0..16 {
            close(stationary.nitrogen()[i], constant.nitrogen()[i]);
            close(stationary.helium()[i], constant.helium()[i]);
        }

        // A linear ramp integrated in one piece must match the same ramp in two pieces.
        for (from, to) in [(1.0, 5.0), (5.0, 1.0)] {
            let mut whole = initial;
            whole
                .transit(
                    Bar::new(from),
                    Bar::new(to),
                    gas,
                    Minutes::new(4.0),
                    variant,
                )
                .unwrap();
            let mut split = initial;
            split
                .transit(
                    Bar::new(from),
                    Bar::new(3.0),
                    gas,
                    Minutes::new(2.0),
                    variant,
                )
                .unwrap();
            split
                .transit(Bar::new(3.0), Bar::new(to), gas, Minutes::new(2.0), variant)
                .unwrap();
            for i in 0..16 {
                close(whole.nitrogen()[i], split.nitrogen()[i]);
                close(whole.helium()[i], split.helium()[i]);
            }
        }
    }
}

#[test]
fn rejected_tissue_updates_preserve_both_gases() {
    let initial = Tissues::equilibrated(Bar::STANDARD_ATMOSPHERE, Gas::AIR).unwrap();
    let mut tissues = initial;
    for bad in [-1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            tissues.constant_depth(Bar::new(4.0), Gas::AIR, Minutes::new(bad), Variant::C),
            Err(Error::InvalidInput("duration"))
        );
        assert_eq!(
            tissues.transit(
                Bar::new(1.0),
                Bar::new(4.0),
                Gas::AIR,
                Minutes::new(bad),
                Variant::C
            ),
            Err(Error::InvalidInput("duration"))
        );
        assert_eq!(tissues, initial);
    }
    for bad in [0.0, Bar::WATER_VAPOUR.get(), f64::NAN, f64::INFINITY] {
        assert_eq!(
            tissues.constant_depth(Bar::new(bad), Gas::AIR, Minutes::new(1.0), Variant::C),
            Err(Error::InvalidInput("pressure"))
        );
        for (from, to) in [
            (Bar::new(bad), Bar::new(4.0)),
            (Bar::new(4.0), Bar::new(bad)),
        ] {
            assert_eq!(
                tissues.transit(from, to, Gas::AIR, Minutes::new(1.0), Variant::C),
                Err(Error::InvalidInput("pressure"))
            );
            assert_eq!(tissues, initial);
        }
    }
    assert_eq!(
        tissues.transit(
            Bar::new(1.0),
            Bar::new(4.0),
            Gas::AIR,
            Minutes::ZERO,
            Variant::C
        ),
        Err(Error::InvalidInput("zero-duration movement"))
    );
    assert_eq!(tissues, initial);
    tissues
        .constant_depth(Bar::new(4.0), Gas::AIR, Minutes::ZERO, Variant::C)
        .unwrap();
    tissues
        .transit(
            Bar::new(4.0),
            Bar::new(4.0),
            Gas::AIR,
            Minutes::ZERO,
            Variant::C,
        )
        .unwrap();
    assert_eq!(tissues, initial);

    // Finite inputs can still overflow the Schreiner calculation.
    assert_eq!(
        tissues.transit(
            Bar::new(1.0),
            Bar::new(f64::MAX),
            Gas::AIR,
            Minutes::new(f64::MIN_POSITIVE),
            Variant::C
        ),
        Err(Error::NumericalFailure)
    );
    assert_eq!(tissues, initial);
}

#[test]
fn restored_tensions_reject_corruption_in_either_gas() {
    for bad in [-1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let mut corrupted = [1.0; 16];
        corrupted[15] = bad;
        assert_eq!(
            Tissues::from_tensions(corrupted, [0.0; 16]),
            Err(Error::InvalidInput("nitrogen tension"))
        );
        assert_eq!(
            Tissues::from_tensions([0.0; 16], corrupted),
            Err(Error::InvalidInput("helium tension"))
        );
    }
    assert_eq!(
        Tissues::from_tensions([f64::MAX; 16], [f64::MAX; 16]),
        Err(Error::InvalidInput("total tension"))
    );
}

#[test]
fn blended_coefficients_and_ceilings_agree_at_the_m_value() {
    let tissues = Tissues::from_tensions([3.0; 16], [1.0; 16]).unwrap();
    let empty = Tissues::from_tensions([0.0; 16], [0.0; 16]).unwrap();
    for variant in [Variant::A, Variant::C] {
        let mut highest = f64::NEG_INFINITY;
        for i in 0..16 {
            let a = tissues.blended_a(i, variant).unwrap();
            let b = tissues.blended_b(i, variant).unwrap();
            close(
                a,
                0.75 * variant.nitrogen().a[i] + 0.25 * variant.helium().a[i],
            );
            close(
                b,
                0.75 * variant.nitrogen().b[i] + 0.25 * variant.helium().b[i],
            );
            let ceiling = tissues.ceiling_pressure(i, variant).unwrap();
            close(tissues.m_value(i, ceiling, variant).unwrap().get(), 4.0);
            highest = highest.max(ceiling.get());
            assert_eq!(empty.blended_a(i, variant), Some(variant.nitrogen().a[i]));
            assert_eq!(empty.blended_b(i, variant), Some(variant.nitrogen().b[i]));
        }
        close(tissues.controlling_pressure(variant).get(), highest);
        for i in [16, usize::MAX] {
            assert_eq!(tissues.tension(i), None);
            assert_eq!(tissues.blended_a(i, variant), None);
            assert_eq!(tissues.blended_b(i, variant), None);
            assert_eq!(tissues.ceiling_pressure(i, variant), None);
            assert_eq!(tissues.m_value(i, Bar::STANDARD_ATMOSPHERE, variant), None);
        }
    }
}

#[test]
fn tiny_positive_uptake_does_not_erase_existing_tension() {
    let initial = 1e-20;
    let mut tissues = Tissues::from_tensions([initial; COMPARTMENTS], [0.0; COMPARTMENTS]).unwrap();
    tissues
        .constant_depth(
            Bar::new(1.0 + Bar::WATER_VAPOUR.get()),
            Gas::new(0.0, 0.0).unwrap(),
            Minutes::new(1e-300),
            Variant::C,
        )
        .unwrap();
    for &tension in tissues.nitrogen() {
        assert!(
            tension >= initial,
            "uptake lowered tissue tension to {tension}"
        );
    }
}

#[test]
fn stationary_transit_matches_constant_depth_for_tiny_exposures() {
    for variant in [Variant::A, Variant::C] {
        for gas in [Gas::new(0.0, 0.0).unwrap(), Gas::new(0.0, 1.0).unwrap()] {
            let initial =
                Tissues::from_tensions([1e-20; COMPARTMENTS], [1e-20; COMPARTMENTS]).unwrap();
            let pressure = Bar::new(1.0 + Bar::WATER_VAPOUR.get());
            let mut constant = initial;
            let mut stationary = initial;
            constant
                .constant_depth(pressure, gas, Minutes::new(1e-300), variant)
                .unwrap();
            stationary
                .transit(pressure, pressure, gas, Minutes::new(1e-300), variant)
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
    let ambient = Bar::new(4.0);
    let gas = Gas::trimix(0.20, 0.40).unwrap();
    let dry = ambient.get() - Bar::WATER_VAPOUR.get();
    for variant in [Variant::A, Variant::C] {
        let mut tissues = Tissues::from_tensions([1.0; COMPARTMENTS], [0.0; COMPARTMENTS]).unwrap();
        tissues
            .constant_depth(ambient, gas, Minutes::new(f64::MAX), variant)
            .unwrap();
        for (&n, &h) in tissues.nitrogen().iter().zip(tissues.helium()) {
            assert_eq!(n, dry * gas.n2());
            assert_eq!(h, dry * gas.he());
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
    let gas = Gas::new(0.0, 0.0).unwrap();
    for (initial, start, end, duration, expected) in cases {
        let mut tissues =
            Tissues::from_tensions([initial; COMPARTMENTS], [0.0; COMPARTMENTS]).unwrap();
        tissues
            .transit(
                Bar::new(start + Bar::WATER_VAPOUR.get()),
                Bar::new(end + Bar::WATER_VAPOUR.get()),
                gas,
                Minutes::new(duration),
                Variant::A,
            )
            .unwrap();
        let actual = tissues.nitrogen()[0];
        assert!(
            (actual - expected).abs() <= 1e-12,
            "{start}->{end} in {duration}: {actual} vs {expected}"
        );
    }
}
