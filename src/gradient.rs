//! Gradient Factors: how much of the M-value the model is allowed to spend.
//!
//! Bühlmann's raw M-values tolerate tissue tension right up to the theoretical
//! edge of bubble formation, with nothing held in reserve. A Gradient Factor
//! shrinks that allowance to a fraction, and lets the fraction slide from the
//! first stop to the surface:
//!
//! ```text
//! M_gf(P) = P + GF(P) * (M(P) - P)
//! ```
//!
//! At `GF = 1.0` this is the raw M-value. At `GF = 0.0` it collapses to ambient
//! pressure, tolerating no supersaturation at all.
//!
//! # A word on GF Low
//!
//! A low `low` pushes the first stop deeper. That was the intent when Erik
//! Baker introduced the idea, to make a dissolved gas model behave more like
//! the bubble models that were popular at the time. The evidence has not been
//! kind to that half of it: a 2011 US Navy Experimental Diving Unit trial
//! comparing schedules of equal total length found that moving stop time deeper
//! produced *more* decompression sickness, not less. Recommended `low` values
//! have drifted upward since. This crate does not pick for you.

use crate::error::Field;
use crate::fixed::{scale, share};
use crate::units::{Bar, Fraction};

/// A GF Low / GF High pair, each a fraction of the M-value gradient.
///
/// GF Low applies at the first, deepest stop and GF High at the surface; the
/// factor in force slides linearly between them. See the
/// [gradient factors guide](crate::guide::gradient_factors).
///
/// ```
/// use deco_core::GradientFactors;
///
/// let gf = GradientFactors::from_percent(40, 85)?;
/// assert_eq!(gf, GradientFactors::MODERATE);
///
/// // Past the M-value is refused.
/// assert!(GradientFactors::from_percent(40, 120).is_err());
/// # Ok::<(), deco_core::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct GradientFactors {
    low: Fraction,
    high: Fraction,
}

impl GradientFactors {
    /// Raw Bühlmann, 100/100. No conservatism whatsoever.
    ///
    /// This is the least conservative thing the crate can produce and is
    /// intended for comparison, not for diving.
    pub const RAW: GradientFactors = GradientFactors {
        low: Fraction::ONE,
        high: Fraction::ONE,
    };

    /// A widely used moderate setting, 40/85.
    pub const MODERATE: GradientFactors = GradientFactors {
        low: Fraction::from_percent(40),
        high: Fraction::from_percent(85),
    };

    /// A conservative setting, 30/70.
    pub const CONSERVATIVE: GradientFactors = GradientFactors {
        low: Fraction::from_percent(30),
        high: Fraction::from_percent(70),
    };

    /// Build a pair from two fractions.
    #[must_use]
    pub const fn new(low: Fraction, high: Fraction) -> Self {
        Self { low, high }
    }

    /// Build a pair from percentages, the way they are usually quoted.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if either factor is over 100.
    pub fn from_percent(low: u32, high: u32) -> Result<Self, crate::Error> {
        if low > 100 {
            return Err(crate::Error::InvalidInput(Field::GfLow));
        }
        if high > 100 {
            return Err(crate::Error::InvalidInput(Field::GfHigh));
        }
        Ok(Self::new(
            Fraction::from_percent(low),
            Fraction::from_percent(high),
        ))
    }

    /// GF Low, applied at the first stop.
    #[inline]
    #[must_use]
    pub const fn low(&self) -> Fraction {
        self.low
    }

    /// GF High, applied at the surface.
    #[inline]
    #[must_use]
    pub const fn high(&self) -> Fraction {
        self.high
    }

    /// The gradient factor in force at `pressure`, interpolated linearly
    /// between the first stop and the surface.
    ///
    /// Above the first stop (deeper than it) this returns `low`; at or shallower
    /// than the surface it returns `high`.
    #[must_use]
    pub fn at(&self, pressure: Bar, first_stop: Bar, surface: Bar) -> Fraction {
        if first_stop <= surface || pressure <= surface {
            // Without a first stop there is no deep end to interpolate from,
            // and GF High governs the whole ascent.
            return self.high;
        }
        let risen = (first_stop - pressure).non_negative();
        let along = share(
            risen.0.unsigned_abs(),
            (first_stop - surface).0.unsigned_abs(),
        );
        let (low, high) = (
            i64::from(self.low.to_bits()),
            i64::from(self.high.to_bits()),
        );
        let factor = low.saturating_add(scale(high.saturating_sub(low), along));
        debug_assert!(
            factor >= low.min(high) && factor <= low.max(high),
            "the factor lies between the two settings"
        );
        Fraction::from_bits(u32::try_from(factor).unwrap_or(0))
    }
}

impl Default for GradientFactors {
    /// 40/85, a common middle-of-the-road setting.
    fn default() -> Self {
        GradientFactors::MODERATE
    }
}
