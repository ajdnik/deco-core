//! Gradient-factor contracts execute the actual interpolation implementation.
use super::float;
use crate::{Bar, GradientFactors};

#[kani::proof]
fn gradient_endpoints_are_exact() {
    let low = float();
    let high = float();
    kani::assume(low.is_finite() && (0.0..=1.0).contains(&low));
    kani::assume(high.is_finite() && (0.0..=1.0).contains(&high));
    let gf = GradientFactors::new(low, high).unwrap();
    let surface = Bar::new(1.0);
    let first = Bar::new(4.0);
    assert_eq!(gf.at(surface, first, surface), high);
    assert_eq!(gf.at(first, first, surface), low);
    assert_eq!(gf.at(Bar::new(0.0), first, surface), high);
    assert_eq!(gf.at(Bar::new(5.0), first, surface), low);
    kani::cover!(low > high, "reversed gradient factors");
    kani::cover!(high.is_subnormal(), "subnormal surface gradient factor");
    kani::cover!(low == high, "constant gradient factor");
}

#[kani::proof]
fn gradient_fraction_is_bounded() {
    let pressure = float();
    let first = float();
    let surface = float();
    kani::assume(pressure.is_finite() && pressure >= 0.0);
    kani::assume(first.is_finite() && first >= 0.0);
    kani::assume(surface.is_finite() && surface >= 0.0);
    let gf = GradientFactors::new(0.0, 1.0).unwrap();
    let result = gf.at(Bar::new(pressure), Bar::new(first), Bar::new(surface));
    assert!(result.is_finite() && (0.0..=1.0).contains(&result));
    kani::cover!(surface < pressure && pressure < first, "interior pressure");
    kani::cover!(first == surface, "zero reference span");
    kani::cover!(
        pressure == f64::MAX && first == f64::MIN_POSITIVE && surface == 0.0,
        "overflowing negative quotient clamps to low"
    );
}

#[kani::proof]
fn gradient_no_span_uses_high() {
    let low = float();
    let high = float();
    let first = float();
    let surface = float();
    let pressure = float();
    kani::assume(low.is_finite() && (0.0..=1.0).contains(&low));
    kani::assume(high.is_finite() && (0.0..=1.0).contains(&high));
    kani::assume(first.is_finite() && first >= 0.0);
    kani::assume(surface.is_finite() && surface >= first);
    let gf = GradientFactors::new(low, high).unwrap();
    assert_eq!(
        gf.at(Bar::new(pressure), Bar::new(first), Bar::new(surface)),
        high
    );
    kani::cover!(first < surface, "reversed reference span");
    kani::cover!(first == surface, "zero reference span");
    kani::cover!(pressure.is_nan(), "unused query pressure");
}

/// End-to-end containment for arbitrary GF pairs and reference pressures,
/// composed with the separately verified `lerp` contract.
#[kani::proof]
#[kani::stub_verified(crate::math::lerp)]
fn gradient_factor_is_contained() {
    let low = float();
    let high = float();
    let pressure = float();
    let first = float();
    let surface = float();
    kani::assume(pressure.is_finite() && pressure >= 0.0);
    kani::assume(first.is_finite() && first >= 0.0);
    kani::assume(surface.is_finite() && surface >= 0.0);
    let Ok(gf) = GradientFactors::new(low, high) else {
        return;
    };
    let result = gf.at(Bar::new(pressure), Bar::new(first), Bar::new(surface));
    assert!(result.is_finite());
    assert!(result >= low.min(high) && result <= low.max(high));
    kani::cover!(low > high, "reversed gradient factors");
    kani::cover!(surface < pressure && pressure < first, "interior pressure");
    kani::cover!(first <= surface, "no reference span");
}
