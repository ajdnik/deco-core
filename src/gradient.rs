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
use crate::math::clamp;
use crate::units::Bar;

/// A GF Low / GF High pair, as fractions in `0.0..=1.0`.
///
/// GF Low applies at the first, deepest stop and GF High at the surface; the
/// factor in force slides linearly between them. See the
/// [gradient factors guide](crate::guide::gradient_factors).
///
/// ```
/// use deco_core::GradientFactors;
///
/// let gf = GradientFactors::new(0.40, 0.85)?;
/// assert_eq!(gf, GradientFactors::MODERATE);
///
/// // Percentages are rejected: factors are fractions.
/// assert!(GradientFactors::new(40.0, 85.0).is_err());
/// # Ok::<(), deco_core::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawGradientFactors"))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct GradientFactors {
    low: f64,
    high: f64,
}

impl GradientFactors {
    /// Raw Bühlmann, 100/100. No conservatism whatsoever.
    ///
    /// This is the least conservative thing the crate can produce and is
    /// intended for comparison, not for diving.
    pub const RAW: GradientFactors = GradientFactors {
        low: 1.0,
        high: 1.0,
    };

    /// A widely used moderate setting, 40/85.
    pub const MODERATE: GradientFactors = GradientFactors {
        low: 0.40,
        high: 0.85,
    };

    /// A conservative setting, 30/70.
    pub const CONSERVATIVE: GradientFactors = GradientFactors {
        low: 0.30,
        high: 0.70,
    };

    /// Build a pair from two fractions in `0.0..=1.0`.
    ///
    /// Rejects non-finite values and fractions outside the unit interval.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if either factor is not finite or lies outside
    /// `[0, 1]`.
    pub fn new(low: f64, high: f64) -> Result<Self, crate::Error> {
        crate::error::nonnegative(low, Field::GfLow)?;
        crate::error::nonnegative(high, Field::GfHigh)?;
        if low > 1.0 {
            return Err(crate::Error::InvalidInput(Field::GfLow));
        }
        if high > 1.0 {
            return Err(crate::Error::InvalidInput(Field::GfHigh));
        }
        Ok(Self { low, high })
    }

    /// GF Low, applied at the first stop.
    #[inline]
    #[must_use]
    pub const fn low(&self) -> f64 {
        self.low
    }

    /// GF High, applied at the surface.
    #[inline]
    #[must_use]
    pub const fn high(&self) -> f64 {
        self.high
    }

    /// The gradient factor in force at `pressure`, interpolated linearly
    /// between the first stop and the surface.
    ///
    /// Above the first stop (deeper than it) this returns `low`; at or shallower
    /// than the surface it returns `high`.
    #[must_use]
    pub fn at(&self, pressure: Bar, first_stop: Bar, surface: Bar) -> f64 {
        let span = first_stop.get() - surface.get();
        if !crate::math::is_positive(span) {
            // No deco obligation was ever established, so there is no deep end
            // to interpolate from. GF High governs the whole ascent.
            return self.high;
        }
        let fraction = clamp((first_stop.get() - pressure.get()) / span, 0.0, 1.0);
        debug_assert!((0.0..=1.0).contains(&fraction), "clamp maps NaN to 0");
        crate::math::lerp(self.low, self.high, fraction)
    }
}

impl Default for GradientFactors {
    /// 40/85, a common middle-of-the-road setting.
    fn default() -> Self {
        GradientFactors::MODERATE
    }
}

#[cfg(feature = "serde")]
#[derive(serde::Deserialize)]
struct RawGradientFactors {
    low: f64,
    high: f64,
}
#[cfg(feature = "serde")]
impl TryFrom<RawGradientFactors> for GradientFactors {
    type Error = crate::Error;
    fn try_from(raw: RawGradientFactors) -> Result<Self, Self::Error> {
        Self::new(raw.low, raw.high)
    }
}
