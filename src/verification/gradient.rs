//! Gradient-factor contracts execute the actual interpolation implementation.
use crate::ceiling::FactorLine;
use crate::{Bar, Fraction, GradientFactors};

fn any_share(_: u64, _: u64) -> u64 {
    kani::any()
}

#[kani::proof]
fn gradient_endpoints_are_exact() {
    let gf: GradientFactors = kani::any();
    let surface = Bar::from_millibar(1000);
    let first = Bar::from_millibar(4000);
    assert_eq!(gf.at(surface, first, surface), gf.high());
    assert_eq!(gf.at(first, first, surface), gf.low());
    assert_eq!(gf.at(Bar::ZERO, first, surface), gf.high());
    assert_eq!(gf.at(Bar::from_millibar(5000), first, surface), gf.low());
    kani::cover!(gf.low() > gf.high(), "reversed gradient factors");
    kani::cover!(gf.low() == gf.high(), "constant gradient factor");
}

#[kani::proof]
fn gradient_no_span_uses_high() {
    let gf: GradientFactors = kani::any();
    let first: Bar = kani::any();
    let surface: Bar = kani::any();
    kani::assume(surface >= first);
    let pressure: Bar = kani::any();
    assert_eq!(gf.at(pressure, first, surface), gf.high());
    kani::cover!(first < surface, "reversed reference span");
    kani::cover!(first == surface, "zero reference span");
    kani::cover!(pressure > surface, "deeper than the surface");
}

/// Containment for arbitrary factors and pressures, composed with the verified
/// contract of `scale`; the share along the line may be anything.
#[kani::proof]
#[kani::stub(crate::fixed::share, any_share)]
#[kani::stub_verified(crate::fixed::scale)]
fn gradient_factor_is_contained() {
    let gf: GradientFactors = kani::any();
    let (pressure, first, surface): (Bar, Bar, Bar) = kani::any();
    let result = gf.at(pressure, first, surface);
    let (low, high) = (gf.low(), gf.high());
    assert!(result >= low.min(high) && result <= low.max(high));
    kani::cover!(low > high, "reversed gradient factors");
    kani::cover!(surface < pressure && pressure < first, "interior pressure");
    kani::cover!(first <= surface, "no reference span");
}

fn any_product(_: u32, _: u32) -> u32 {
    kani::any()
}

/// The prepared line the ceiling search uses, whatever its span and however
/// far along it the pressure is.
#[kani::proof]
#[kani::stub(crate::ceiling::times, any_product)]
#[kani::solver(kissat)]
fn factor_line_is_contained() {
    let line: FactorLine = kani::any();
    let (low, high) = line.settings();
    let result = line.at(kani::any());
    assert!(result >= low.min(high).to_bits() && result <= low.max(high).to_bits());
    kani::cover!(low > high, "reversed gradient factors");
    kani::cover!(low < high && result > low.to_bits(), "along the line");
}

/// Without a reference deeper than the surface the prepared line is GF High at
/// every pressure, as `GradientFactors::at` is.
#[kani::proof]
fn factor_line_no_span_uses_high() {
    let gf: GradientFactors = kani::any();
    let (reference, surface): (Bar, Bar) = kani::any();
    kani::assume(surface >= reference);
    let line = FactorLine::new(gf, reference, surface);
    assert_eq!(line.at(kani::any()), gf.high().to_bits());
    kani::cover!(reference < surface);
    kani::cover!(reference == surface);
}
