//! Scalar implementation contracts for stable tension-weighted coefficients.
use super::float;
use crate::{COMPARTMENTS, Variant, tissue::blend};

#[kani::proof]
fn pure_gas_blend_is_exact() {
    let tension = float();
    let a_n2 = float();
    let a_he = float();
    kani::assume(tension.is_finite() && tension > 0.0);
    kani::assume(a_n2.is_finite() && (0.0..=16.0).contains(&a_n2));
    kani::assume(a_he.is_finite() && (0.0..=16.0).contains(&a_he));
    assert_eq!(blend(tension, 0.0, a_n2, a_he), a_n2);
    assert_eq!(blend(0.0, tension, a_n2, a_he), a_he);
    assert_eq!(blend(0.0, 0.0, a_n2, a_he), a_n2);
    kani::cover!(tension.is_subnormal(), "subnormal pure-gas tension");
    kani::cover!(tension == f64::MAX, "maximum pure-gas tension");
    kani::cover!(a_n2 > a_he, "reversed coefficients");
}

#[kani::proof]
fn blend_normalized_weight_is_bounded() {
    let n2 = float();
    let he = float();
    kani::assume(n2.is_finite() && n2 >= 0.0);
    kani::assume(he.is_finite() && he >= 0.0);
    kani::assume((n2 + he).is_finite());
    let weight = blend(n2, he, 0.0, 1.0);
    assert!(weight.is_finite() && (0.0..=1.0).contains(&weight));
    kani::cover!(n2 == 0.0 && he == 0.0, "zero-total fallback");
    kani::cover!(n2.is_subnormal() && he.is_subnormal(), "subnormal mixture");
    kani::cover!(
        n2 == f64::MAX / 2.0 && he == f64::MAX / 2.0,
        "maximum-total mixture"
    );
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
    let a = table.a[index];
    let b = table.b[index];
    assert!(a.is_finite() && a > 0.0 && a <= 2.0);
    assert!(b.is_finite() && (0.4..=1.0).contains(&b));
    kani::cover!(helium && index == 0, "fastest helium compartment");
    kani::cover!(!helium && variant == Variant::A, "nitrogen A coefficients");
    kani::cover!(
        !helium && variant == Variant::C && index == 15,
        "slowest nitrogen C compartment"
    );
}

/// End-to-end containment for arbitrary in-domain coefficients and gas tensions,
/// composed with the separately verified `lerp` contract. The contract's
/// precondition also checks that the normalized helium weight lies in [0, 1].
#[kani::proof]
#[kani::stub_verified(crate::math::lerp)]
fn blend_is_contained() {
    let n2 = float();
    let he = float();
    let a_n2 = float();
    let a_he = float();
    kani::assume(n2.is_finite() && n2 >= 0.0);
    kani::assume(he.is_finite() && he >= 0.0);
    kani::assume((n2 + he).is_finite());
    kani::assume(a_n2.is_finite() && (0.0..=16.0).contains(&a_n2));
    kani::assume(a_he.is_finite() && (0.0..=16.0).contains(&a_he));
    let result = blend(n2, he, a_n2, a_he);
    assert!(result.is_finite());
    assert!(result >= a_n2.min(a_he) && result <= a_n2.max(a_he));
    kani::cover!(n2 > 0.0 && he > 0.0, "mixed gas");
    kani::cover!(n2.is_subnormal() && he.is_subnormal(), "subnormal mixture");
    kani::cover!(a_n2 > a_he, "reversed coefficients");
}
