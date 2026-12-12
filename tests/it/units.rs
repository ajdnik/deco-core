use deco_core::{Bar, Meters, Minutes};

// Every newtype must preserve the same arithmetic and sensor-input semantics.
macro_rules! check_quantity {
    ($name:ident, $quantity:ty) => {
        #[test]
        fn $name() {
            type Quantity = $quantity;
            let a = Quantity::new(12.0);
            let b = Quantity::new(3.0);
            assert_eq!(a + b, Quantity::new(15.0));
            assert_eq!(a - b, Quantity::new(9.0));
            assert_eq!(-b, Quantity::new(-3.0));
            assert_eq!(b * 4.0, a);
            assert_eq!(a / 4.0, b);
            assert_eq!(a / b, 4.0);
            let mut accumulated = a;
            accumulated += b;
            assert_eq!(accumulated, Quantity::new(15.0));
            accumulated -= a;
            assert_eq!(accumulated, b);

            assert_eq!(a.max(b), a);
            assert_eq!(b.max(a), a);
            assert_eq!(a.min(b), b);
            assert_eq!(b.min(a), b);
            assert_eq!(a.max(a), a);
            assert_eq!(a.min(a), a);
            assert_eq!(Quantity::new(f64::NAN).max(b), b);
            assert_eq!(Quantity::new(f64::NAN).min(b), b);
            assert!(a.max(Quantity::new(f64::NAN)).get().is_nan());
            assert!(a.min(Quantity::new(f64::NAN)).get().is_nan());

            assert_eq!(a.non_negative(), a);
            for value in [-3.0, -0.0, 0.0, f64::NAN, f64::NEG_INFINITY] {
                assert_eq!(Quantity::new(value).non_negative(), Quantity::ZERO);
            }
            assert!(a.is_finite());
            for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
                assert!(!Quantity::new(value).is_finite());
            }
            assert_eq!(Quantity::default(), Quantity::ZERO);
        }
    };
}

check_quantity!(pressure_arithmetic, Bar);
check_quantity!(depth_arithmetic, Meters);
check_quantity!(duration_arithmetic, Minutes);

#[test]
fn seconds_convert_without_losing_fractional_samples() {
    for (seconds, minutes) in [(0.0, 0.0), (0.5, 1.0 / 120.0), (90.0, 1.5), (-60.0, -1.0)] {
        assert_eq!(Minutes::from_secs(seconds), Minutes::new(minutes));
        assert_eq!(Minutes::new(minutes).as_secs(), seconds);
    }
}

#[test]
fn units_display_with_their_symbol_and_honour_format_flags() {
    assert_eq!(Meters::new(21.0).to_string(), "21 m");
    assert_eq!(format!("{:.1}", Bar::new(1.4)), "1.4 bar");
    assert_eq!(format!("{:.0}", Minutes::new(12.4)), "12 min");
    assert_eq!(format!("{:>5.1}", Meters::new(6.0)), "  6.0 m");
}
