//! Density, narcotic depth, best mix and consumption.

use crate::common::*;
use deco_core::{
    Bar, Fraction, Gas, Liters, MAX_PPO2_DECO, MAX_PPO2_WORKING, Meters, Minutes, Narcotic,
    SALT_WATER_M_PER_BAR, gas_used,
};

const WATER: Meters = SALT_WATER_M_PER_BAR;

/// Depth in metres, percent of oxygen and helium, density in hundredths of a
/// g/L, and equivalent narcotic depth with nitrogen alone narcotic. From "BSAC
/// Open Circuit Gas density table for dive gases at 1.4 bar PO2", v5, 2020.
const BSAC: [(i64, u32, u32, u32, i64); 40] = [
    (35, 31, 0, 580, 29),
    (35, 31, 12, 523, 22),
    (40, 28, 0, 642, 36),
    (40, 28, 23, 520, 21),
    (45, 25, 15, 616, 32),
    (45, 25, 31, 523, 20),
    (50, 23, 23, 619, 31),
    (50, 23, 39, 517, 19),
    (55, 21, 30, 620, 30),
    (55, 21, 45, 517, 18),
    (60, 20, 36, 622, 29),
    (60, 20, 50, 518, 17),
    (65, 18, 42, 616, 27),
    (65, 18, 54, 521, 16),
    (70, 17, 46, 622, 27),
    (70, 17, 58, 521, 15),
    (75, 16, 50, 624, 26),
    (75, 16, 61, 525, 14),
    (80, 15, 54, 621, 25),
    (80, 15, 65, 516, 12),
    (85, 14, 58, 613, 23),
    (85, 14, 67, 523, 12),
    (90, 14, 60, 624, 23),
    (90, 14, 70, 518, 10),
    (95, 13, 63, 620, 22),
    (95, 13, 72, 520, 10),
    (100, 12, 65, 625, 21),
    (100, 12, 74, 520, 9),
    (105, 12, 68, 617, 19),
    (105, 12, 76, 519, 7),
    (110, 11, 70, 616, 18),
    (110, 11, 78, 514, 6),
    (115, 11, 72, 615, 17),
    (115, 11, 79, 522, 6),
    (120, 10, 73, 624, 17),
    (120, 10, 80, 527, 5),
    (125, 10, 75, 619, 15),
    (125, 10, 82, 519, 3),
    (130, 10, 77, 612, 13),
    (130, 10, 83, 523, 2),
];

#[test]
fn density_and_narcotic_depth_match_the_bsac_table() {
    for (depth, o2, he, density, end) in BSAC {
        let what = format!("{o2}/{he} at {depth} m");
        let ambient = Bar::from_millibar(1000 + 100 * depth);
        let mix = Gas::from_percent(o2, he).unwrap();
        assert_eq!((mix.density(ambient) + 5) / 10, density, "{what}");

        // The table works its narcotic depths out before rounding the mix.
        let shown = mix.equivalent_narcotic_depth(Meters::new(depth), Narcotic::Nitrogen, WATER);
        let apart = (shown.as_mm() - 1000 * end).abs();
        assert!(apart < 1500, "{what}: {shown:.1}");
    }
}

#[test]
fn a_density_is_zero_for_no_pressure_and_saturates() {
    assert_eq!(Gas::OXYGEN.density(Bar::ZERO), 0);
    assert_eq!(Gas::OXYGEN.density(Bar::from_millibar(-1000)), 0);
    assert_eq!(Gas::OXYGEN.density(Bar::from_millibar(1000)), 1410);
    assert!(Gas::OXYGEN.density(Bar::from_bits(i64::MAX)) > 800_000_000);
}

#[test]
fn air_is_as_narcotic_as_itself() {
    for depth in 0..=150 {
        let depth = Meters::new(depth);
        for narcotic in [Narcotic::Nitrogen, Narcotic::NitrogenAndOxygen] {
            let end = Gas::AIR.equivalent_narcotic_depth(depth, narcotic, WATER);
            assert_eq!(end, depth);
        }
        // Nitrox helps only if oxygen does not count.
        let end = |narcotic| Gas::EAN50.equivalent_narcotic_depth(depth, narcotic, WATER);
        assert_eq!(end(Narcotic::NitrogenAndOxygen), depth);
        assert!(end(Narcotic::Nitrogen) < depth || depth == Meters::ZERO);
    }
    let heliox = Gas::from_percent(21, 79).unwrap();
    let end = heliox.equivalent_narcotic_depth(m(100.0), Narcotic::Nitrogen, WATER);
    assert_eq!(end, Meters::ZERO);
}

#[test]
fn the_best_mix_is_within_both_limits_and_close_to_them() {
    let water = [WATER, Meters::from_cm(1020), Meters::from_mm(9900)];
    for (depth, limit) in (0..=150).step_by(3).flat_map(|depth| {
        [MAX_PPO2_WORKING, MAX_PPO2_DECO, Bar::from_millibar(500)].map(|limit| (depth, limit))
    }) {
        let depth = Meters::new(depth);
        for target in [0, 18, 30, 39, 200].map(Meters::new) {
            for (narcotic, water) in [Narcotic::Nitrogen, Narcotic::NitrogenAndOxygen]
                .into_iter()
                .flat_map(|narcotic| water.map(|water| (narcotic, water)))
            {
                let mix = Gas::best_mix(depth, limit, target, narcotic, water).unwrap();
                assert!(mix.is_within_mod(depth, limit, water, Meters::ZERO));
                let end = mix.equivalent_narcotic_depth(depth, narcotic, water);
                assert!(end <= target, "{depth} {target} {narcotic:?} {end}");

                // A thousandth of a percent less helium, or more oxygen, is too much.
                let step = Fraction::from_ppm(10);
                if mix.he() > step {
                    let he = Fraction::from_bits(mix.he().to_bits() - step.to_bits());
                    let less = Gas::new(mix.o2(), he).unwrap();
                    assert!(less.equivalent_narcotic_depth(depth, narcotic, water) > target);
                }
                let o2 = Fraction::from_bits(mix.o2().to_bits() + step.to_bits());
                if mix.he() == Fraction::ZERO && depth > Meters::ZERO && mix.o2() < Fraction::ONE {
                    let more = Gas::new(o2, Fraction::ZERO).unwrap();
                    assert!(!more.is_within_mod(depth, limit, water, Meters::ZERO));
                }
            }
        }
    }
}

#[test]
fn a_best_mix_matches_the_bsac_example() {
    // "At a depth of 100 metres and a PO2 of 1.4 bar", an END of 30 m gives
    // 12 / 58, at 7.0 g/L.
    let depth = Meters::new(100);
    let mix = Gas::best_mix(depth, MAX_PPO2_WORKING, m(30.0), Narcotic::Nitrogen, WATER).unwrap();
    assert_eq!(mix.o2().as_ppm() / 1000, 127);
    // Rounded up, as a helium share should be.
    assert!((mix.he().as_ppm() as f64 / 1e4 - 58.5).abs() < 0.1);
    let density = mix.density(Bar::from_millibar(11_000));
    assert!((6900..7050).contains(&density), "{density}");
}

#[test]
fn oxygen_gives_way_when_it_is_narcotic() {
    // At 10 m, 1.6 bar allows 80% oxygen. An END of 0 m allows only half of
    // the mix to be anything but helium.
    let mix = Gas::best_mix(
        m(10.0),
        MAX_PPO2_DECO,
        Meters::ZERO,
        Narcotic::NitrogenAndOxygen,
        WATER,
    );
    let mix = mix.unwrap();
    assert_eq!((mix.o2().as_percent(), mix.he().as_percent()), (50, 50));
    assert_eq!(mix.n2(), Fraction::ZERO);
}

#[test]
fn a_best_mix_needs_inputs_that_make_sense() {
    let mix = |depth, limit, target, water| {
        Gas::best_mix(m(depth), limit, m(target), Narcotic::Nitrogen, water)
    };
    let limit = MAX_PPO2_WORKING;
    assert!(mix(30.0, limit, 30.0, WATER).is_some());
    assert_eq!(mix(-1.0, limit, 30.0, WATER), None);
    assert_eq!(mix(30.0, limit, -1.0, WATER), None);
    assert_eq!(mix(30.0, Bar::ZERO, 30.0, WATER), None);
    assert_eq!(mix(30.0, limit, 30.0, Meters::ZERO), None);
}

#[test]
fn consumption_is_rate_times_pressure_times_time() {
    let used = |rate, millibar, secs| {
        gas_used(rate, Bar::from_millibar(millibar), Minutes::from_secs(secs))
    };
    assert_eq!(used(Liters::new(20), 4000, 600), Liters::new(800));
    assert_eq!(used(Liters::new(15), 1000, 60), Liters::new(15));
    assert_eq!(used(Liters::from_ml(12_500), 2500, 90).as_ml(), 46_875);
    assert_eq!(
        format!("{:.1}", used(Liters::new(20), 4000, 600)),
        "800.0 L"
    );

    // Nothing for nothing.
    assert_eq!(used(Liters::new(20), 4000, 0), Liters::ZERO);
    assert_eq!(used(Liters::new(20), -4000, 60), Liters::ZERO);
    assert_eq!(used(Liters::new(-20), 4000, 60), Liters::ZERO);
    assert_eq!(used(Liters::new(20), 4000, -60), Liters::ZERO);

    let most = Liters::from_bits(i64::MAX);
    assert_eq!(gas_used(most, Bar::MAX, Minutes::new(60)), most);
    assert_eq!(
        gas_used(most, Bar::from_millibar(1000), Minutes::new(1)),
        most
    );
}
