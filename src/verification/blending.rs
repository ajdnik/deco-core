//! Contracts of the tension-weighted coefficients.
use crate::{Bar, COMPARTMENTS, Fraction, Variant, tissue::blend};

fn any_share(_: u64, _: u64) -> u64 {
    kani::any()
}

/// A coefficient: at most 16 bar, or a fraction of one.
fn coefficient() -> i64 {
    let value: i64 = kani::any();
    kani::assume((0..=Bar::MAX.to_bits()).contains(&value));
    value
}

#[kani::proof]
fn pure_gas_blend_is_exact() {
    let tension: Bar = kani::any();
    kani::assume(tension > Bar::ZERO);
    let (for_n2, for_he) = (coefficient(), coefficient());
    assert_eq!(blend(tension, Bar::ZERO, for_n2, for_he), for_n2);
    assert_eq!(blend(Bar::ZERO, tension, for_n2, for_he), for_he);
    assert_eq!(blend(Bar::ZERO, Bar::ZERO, for_n2, for_he), for_n2);
    kani::cover!(tension == Bar::from_bits(1), "smallest tension");
    kani::cover!(for_n2 > for_he, "reversed coefficients");
}

#[kani::proof]
fn published_coefficients_are_positive_bounded() {
    let variant: Variant = kani::any();
    let helium: bool = kani::any();
    let index: usize = kani::any();
    kani::assume(index < COMPARTMENTS);
    let table = if helium {
        variant.helium()
    } else {
        variant.nitrogen()
    };
    let (a, b) = (table.a[index], table.b[index]);
    assert!(a > Bar::ZERO && a <= Bar::from_millibar(2000));
    assert!(b >= Fraction::from_percent(40) && b <= Fraction::ONE);
    kani::cover!(helium && index == 0, "fastest helium compartment");
    kani::cover!(!helium && index == 15, "slowest nitrogen compartment");
}

/// Containment for arbitrary coefficients and tensions, composed with the
/// verified contract of `scale`; the weight itself may be anything.
#[kani::proof]
#[kani::stub(crate::fixed::share, any_share)]
#[kani::stub_verified(crate::fixed::scale)]
fn blend_is_contained() {
    let (n2, he): (Bar, Bar) = kani::any();
    let (for_n2, for_he) = (coefficient(), coefficient());
    let result = blend(n2, he, for_n2, for_he);
    assert!(result >= for_n2.min(for_he) && result <= for_n2.max(for_he));
    kani::cover!(n2 > Bar::ZERO && he > Bar::ZERO, "mixed gas");
    kani::cover!(for_n2 > for_he, "reversed coefficients");
}
