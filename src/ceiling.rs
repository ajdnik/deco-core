//! The search for the shallowest pressure a compartment allows.
//!
//! Works in 32 bits with 27 of them fractional, which holds twice the highest
//! pressure the model accepts to better than a hundredth of a microbar. Every
//! rounding makes the allowance smaller or the tension larger, so the answer
//! errs towards the deeper side.

use crate::fixed::divide_by_share;
use crate::gradient::GradientFactors;
use crate::units::{BITS, Bar, Fraction};

/// Fractional bits of a pressure in the search.
const FINE: u32 = 27;

/// Bits dropped from a [`Bar`].
const DROPPED: u32 = BITS - FINE;

/// Halvings that take a tension of at most [`Bar::MAX`] down to one step.
pub(crate) const ITERATIONS: u32 = 31;

const _: () = assert!(
    Bar::MAX.to_bits() >> DROPPED <= 1 << ITERATIONS,
    "the search must reach one step from any tension the model accepts"
);

/// A pressure in search steps, rounded down.
fn steps_down(pressure: Bar) -> u32 {
    u32::try_from(pressure.0.max(0) >> DROPPED).unwrap_or(u32::MAX)
}

/// A pressure in search steps, rounded up.
pub(crate) fn steps_up(pressure: Bar) -> u32 {
    steps_down(pressure + Bar((1 << DROPPED) - 1))
}

/// `a * b` for a `b` with 31 fractional bits, rounded down.
pub(crate) fn times(a: u32, b: u32) -> u32 {
    // Callers keep the product under 32 whole units.
    (u64::from(a).wrapping_mul(u64::from(b)) >> 31) as u32
}

/// The gradient factor as a function of pressure, prepared so that evaluating
/// it takes no division.
#[derive(Debug, Clone, Copy)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub(crate) struct FactorLine {
    surface: u32,
    reference: u32,
    /// `2^63 / (span << shift)`, where the shift brings the span to 32 bits.
    reciprocal: u32,
    shift: u32,
    low: Fraction,
    high: Fraction,
}

impl FactorLine {
    /// GF Low at `reference` and deeper, GF High at `surface` and shallower,
    /// and a straight line between. With the reference at the surface or above
    /// it there is no deep end, and GF High governs throughout.
    pub(crate) fn new(factors: GradientFactors, reference: Bar, surface: Bar) -> Self {
        let low = if reference > surface {
            factors.low()
        } else {
            factors.high()
        };
        let (surface, reference) = (steps_down(surface), steps_up(reference));
        let span = reference.saturating_sub(surface).max(1);
        let shift = span.leading_zeros();
        let reciprocal = (1_u64 << 63)
            .checked_div(u64::from(span << shift))
            .and_then(|value| u32::try_from(value).ok())
            .unwrap_or(u32::MAX);
        debug_assert!(
            reciprocal >= 1 << 31,
            "the shifted span has its top bit set"
        );
        FactorLine {
            surface,
            reference,
            reciprocal,
            shift,
            low,
            high: factors.high(),
        }
    }

    /// The settings at the two ends, for a line as `new` leaves it: a shift
    /// under the width of the span.
    #[cfg(kani)]
    pub(crate) fn settings(&self) -> (Fraction, Fraction) {
        kani::assume(self.shift < u32::BITS);
        (self.low, self.high)
    }

    /// The factor in force at `pressure`, with 31 fractional bits.
    pub(crate) fn at(&self, pressure: u32) -> u32 {
        let (low, high) = (self.low.to_bits(), self.high.to_bits());
        if pressure <= self.surface {
            return high;
        }
        let risen = self.reference.saturating_sub(pressure);
        // Below the span, so the shifted value still fits 32 bits.
        let along = times(risen << self.shift, self.reciprocal);
        // `along` has 32 fractional bits.
        let part = |change: u32| (u64::from(change).wrapping_mul(u64::from(along)) >> 32) as u32;
        let factor = if high >= low {
            low.wrapping_add(part(high.wrapping_sub(low)))
        } else {
            low.wrapping_sub(part(low.wrapping_sub(high)))
        };
        debug_assert!(
            factor >= low.min(high) && factor <= low.max(high),
            "the factor lies between the two settings"
        );
        factor
    }
}

/// Halfway between two ends, rounded down.
fn middle(lo: u32, hi: u32) -> u32 {
    lo.wrapping_add(hi.wrapping_sub(lo) >> 1)
}

/// The half of a bracket the answer is in: the deeper one when the middle is
/// too shallow.
pub(crate) fn halve(lo: u32, hi: u32, too_shallow: bool) -> (u32, u32) {
    if too_shallow {
        (middle(lo, hi), hi)
    } else {
        (lo, middle(lo, hi))
    }
}

/// Lowest pressure at which a compartment holding `tension` is within its
/// allowance, given its M-value line `a + pressure / b`.
///
/// The allowance need not rise with pressure under a sliding gradient factor,
/// but the safe pressures are still everything from some point down, because
/// the reference is kept at or below each compartment's GF Low ceiling. So the
/// answer is safe, and everything deeper is safe.
pub(crate) fn compartment_ceiling(line: &FactorLine, tension: Bar, a: Bar, b: Fraction) -> Bar {
    let tension = steps_up(tension);
    let intercept = steps_down(a);
    // The M-value's slope less one. Published `b` is over 0.4, so it is
    // under two and fits.
    let slope = divide_by_share(1 << 31, b).saturating_sub(1 << 31);
    let slope = u32::try_from(slope).unwrap_or(0);
    // A compartment never needs more pressure than the gas it is holding.
    let (mut lo, mut hi) = (0_u32, tension);
    for _ in 0..ITERATIONS {
        let mid = middle(lo, hi);
        let room = intercept.saturating_add(times(mid, slope));
        let allowed = mid.saturating_add(times(room, line.at(mid)));
        (lo, hi) = halve(lo, hi, allowed < tension);
    }
    debug_assert!(lo <= hi && hi <= tension, "the bracket only closes");
    Bar(i64::from(hi) << DROPPED)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_factor_line_matches_the_exact_one() {
        let (surface, reference) = (Bar::STANDARD_ATMOSPHERE, Bar::from_millibar(4200));
        for (low, high) in [(30, 85), (90, 40), (0, 100), (70, 70)] {
            let factors = GradientFactors::from_percent(low, high).unwrap();
            let line = FactorLine::new(factors, reference, surface);
            for millibar in (0..5000).step_by(7) {
                let pressure = Bar::from_millibar(millibar);
                let exact = factors.at(pressure, reference, surface).to_bits();
                let got = line.at(steps_down(pressure));
                assert!(got.abs_diff(exact) < 64, "{pressure}: {got} for {exact}");
            }
        }
    }

    #[test]
    fn without_a_reference_gf_high_governs_at_every_pressure() {
        let surface = Bar::STANDARD_ATMOSPHERE;
        let factors = GradientFactors::from_percent(30, 85).unwrap();
        for reference in [Bar::ZERO, surface] {
            let line = FactorLine::new(factors, reference, surface);
            for millibar in (0..5000).step_by(7) {
                let pressure = steps_down(Bar::from_millibar(millibar));
                assert_eq!(line.at(pressure), factors.high().to_bits());
            }
        }
    }

    #[test]
    fn a_raw_ceiling_matches_the_closed_form() {
        let surface = Bar::STANDARD_ATMOSPHERE;
        let line = FactorLine::new(GradientFactors::RAW, surface, surface);
        let (a, b) = (Bar::from_millibar(500), Fraction::from_percent(80));
        for millibar in (500..16_000).step_by(83) {
            let tension = Bar::from_millibar(millibar);
            let exact = Bar(crate::fixed::portion((tension - a).0, b));
            let got = compartment_ceiling(&line, tension, a, b);
            let over = (got - exact).to_bits();
            // Deeper than the truth, by at most a few steps.
            assert!((0..5 << DROPPED).contains(&over), "{tension}: {over}");
        }
    }

    #[test]
    fn nothing_dissolved_needs_no_pressure() {
        let surface = Bar::STANDARD_ATMOSPHERE;
        let line = FactorLine::new(GradientFactors::MODERATE, surface, surface);
        let ceiling = compartment_ceiling(&line, Bar::ZERO, Bar::ZERO, Fraction::ONE);
        assert_eq!(ceiling, Bar::ZERO);
    }
}
