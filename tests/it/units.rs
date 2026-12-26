use crate::common::*;
use deco_core::{Bar, Fraction, Meters, Minutes, Scalar};

// Every newtype must preserve the same arithmetic semantics.
macro_rules! check_quantity {
    ($name:ident, $quantity:ty) => {
        #[test]
        fn $name() {
            type Quantity = $quantity;
            let of = |value| Quantity::from_f64(value).unwrap();
            let (a, b) = (of(12.0), of(3.0));
            assert_eq!(a + b, of(15.0));
            assert_eq!(a - b, of(9.0));
            assert_eq!(-b, of(-3.0));
            assert_eq!(b * 4, a);
            let mut accumulated = a;
            accumulated += b;
            assert_eq!(accumulated, of(15.0));
            accumulated -= a;
            assert_eq!(accumulated, b);
            assert_eq!((a.max(b), a.min(b)), (a, b));

            assert_eq!(a.non_negative(), a);
            for value in [-3.0, -0.0, 0.0] {
                assert_eq!(of(value).non_negative(), Quantity::ZERO);
            }
            assert_eq!(Quantity::default(), Quantity::ZERO);

            // The ends of the range hold instead of wrapping.
            let (top, bottom) = (Quantity::from_bits(i64::MAX), Quantity::from_bits(i64::MIN));
            assert_eq!(top + a, top);
            assert_eq!(bottom - a, bottom);
            assert_eq!(-bottom, top);
            assert_eq!(top * 2, top);

            assert_eq!(of(1.5).to_f64(), 1.5);
            assert_eq!(Quantity::from_bits(a.to_bits()), a);
            for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 1e300] {
                assert_eq!(Quantity::from_f64(value), None);
            }
        }
    };
}

check_quantity!(pressure_arithmetic, Bar);
check_quantity!(depth_arithmetic, Meters);
check_quantity!(duration_arithmetic, Minutes);
check_quantity!(scalar_arithmetic, Scalar);

#[test]
fn durations_convert_exactly() {
    assert_eq!(Minutes::from_secs(90), mins(1.5));
    assert_eq!(Minutes::from_secs(-60), Minutes::new(-1));
    assert_eq!(Minutes::from_millis(500), secs(0.5));
    assert_eq!(Minutes::new(2).as_secs(), 120);
    assert_eq!(Minutes::from_millis(1999).as_secs(), 1);
    assert_eq!(Minutes::new(2).as_millis(), 120_000);
}

#[test]
fn feet_are_exact_and_distances_convert() {
    assert_eq!(Meters::from_mm(3048), m(3.048));
    assert_eq!(Meters::from_mm(-3048), m(-3.048));
    assert_eq!(Meters::from_cm(150), m(1.5));
    assert_eq!(Meters::new(7).as_mm(), 7000);
}

#[test]
fn pressures_round_to_the_nearest_step() {
    for microbar in [-1_013_250, -1, 0, 1, 62_700, 1_013_250, 16_000_000] {
        assert_eq!(Bar::from_microbar(microbar).as_microbar(), microbar);
        assert_eq!(Bar::from_microbar(microbar), bar(microbar as f64 / 1e6));
    }
    assert_eq!(Bar::from_millibar(1400), Bar::from_microbar(1_400_000));
    assert_eq!(Bar::from_millibar(i64::MAX), Bar::from_bits(i64::MAX));
}

#[test]
fn scalars_round_to_whole_numbers_and_millionths() {
    let value = Scalar::from_f64(2.5).unwrap();
    assert_eq!((value.round(), value.as_millionths()), (3, 2_500_000));
    assert_eq!(Scalar::new(7).round(), 7);
}

#[test]
fn fractions_saturate_and_round_trip() {
    assert_eq!(Fraction::from_percent(100), Fraction::ONE);
    assert_eq!(Fraction::from_percent(250), Fraction::ONE);
    assert_eq!(Fraction::from_permille(u32::MAX), Fraction::ONE);
    assert_eq!(Fraction::from_bits(u32::MAX), Fraction::ONE);
    assert_eq!(Fraction::from_percent(21), share(0.21));
    assert_eq!(Fraction::from_permille(318).as_ppm(), 318_000);
    assert_eq!(Fraction::from_percent(25).complement(), share(0.75));
    for percent in 0..=100 {
        assert_eq!(Fraction::from_percent(percent).as_percent(), percent);
    }
    for outside in [-0.1, 1.1, f64::NAN] {
        assert_eq!(Fraction::from_f64(outside), None);
    }
}

#[test]
fn units_display_with_their_symbol_and_honour_format_flags() {
    assert_eq!(m(21.0).to_string(), "21 m");
    assert_eq!(m(-0.25).to_string(), "-0.25 m");
    assert_eq!(format!("{:.1}", bar(1.4)), "1.4 bar");
    assert_eq!(bar(1.01325).to_string(), "1.01325 bar");
    assert_eq!(format!("{:.0}", mins(12.4)), "12 min");
    assert_eq!(format!("{:.0}", mins(12.5)), "13 min");
    assert_eq!(format!("{:.2}", mins(-0.001)), "0.00 min");
    assert_eq!(format!("{:>5.1}", m(6.0)), "  6.0 m");
    assert_eq!(format!("{:.1}", m(9.96)), "10.0 m");
    assert_eq!(share(0.21).to_string(), "0.21");
    assert_eq!(Scalar::from_f64(1.25).unwrap().to_string(), "1.25");
    let largest = Meters::from_bits(i64::MAX).to_string();
    assert_eq!(largest, "9223372036854.775807 m");
}
