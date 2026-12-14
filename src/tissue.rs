//! The 16 theoretical compartments and the two equations that drive them.

use crate::error::Field;
use crate::gas::Gas;
use crate::math::{self, LN_2};
use crate::tables::{COMPARTMENTS, GasTable, Variant};
use crate::units::{Bar, Minutes};

/// Inert gas loading of the 16 compartments.
///
/// This stores inert gas loading only. Use [`crate::ModelSnapshot`] to persist
/// the complete model, including its gradient reference and oxygen clocks.
///
/// Tensions are absolute partial pressures in bar. Compartments are indexed
/// from 0, fastest first; per-compartment queries return `None` for an index
/// of [`COMPARTMENTS`] or more.
///
/// [`DecoModel`](crate::DecoModel) is the type most programs should drive.
/// Updating `Tissues` directly bypasses oxygen tracking and the gradient
/// reference. See the [model guide](crate::guide::model) for the formulas.
///
/// ```
/// use deco_core::{Bar, Gas, Minutes, Tissues, Variant};
///
/// let mut tissues = Tissues::equilibrated(Bar::STANDARD_ATMOSPHERE, Gas::AIR)?;
/// let start = tissues.nitrogen()[0];
///
/// // 5 minutes at 4 bar is one half-time for ZH-L16C compartment 1.
/// tissues.constant_depth(Bar::new(4.0), Gas::AIR, Minutes::new(5.0), Variant::C)?;
///
/// let inspired = 0.79 * (4.0 - Bar::WATER_VAPOUR.get());
/// let halfway = start + (inspired - start) / 2.0;
/// assert!((tissues.nitrogen()[0] - halfway).abs() < 1e-9);
/// # Ok::<(), deco_core::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawTissues"))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct Tissues {
    n2: [f64; COMPARTMENTS],
    he: [f64; COMPARTMENTS],
}

impl Tissues {
    /// A diver who has been breathing `gas` at `surface_pressure` long enough
    /// to be at equilibrium.
    ///
    /// For air at sea level every compartment starts at about 0.75 bar of
    /// nitrogen, which is where a human being sits all the time.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `surface_pressure` does not exceed water vapour
    /// pressure; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the result is not a valid state.
    pub fn equilibrated(surface_pressure: Bar, gas: Gas) -> Result<Self, crate::Error> {
        crate::error::positive(
            surface_pressure.get() - Bar::WATER_VAPOUR.get(),
            Field::SurfacePressure,
        )?;
        let value = Self::equilibrated_internal(surface_pressure, gas);
        value.validate()?;
        Ok(value)
    }
    pub(crate) fn equilibrated_internal(surface_pressure: Bar, gas: Gas) -> Self {
        let breathable = surface_pressure.get() - Bar::WATER_VAPOUR.get();
        Tissues {
            n2: [gas.n2() * breathable; COMPARTMENTS],
            he: [gas.he() * breathable; COMPARTMENTS],
        }
    }

    /// Restore finite, nonnegative tissue tensions; corrupted values are rejected.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) naming the first negative or non-finite tension.
    pub fn from_tensions(
        n2: [f64; COMPARTMENTS],
        he: [f64; COMPARTMENTS],
    ) -> Result<Self, crate::Error> {
        for (&n, &h) in n2.iter().zip(he.iter()) {
            crate::error::nonnegative(n, Field::NitrogenTension)?;
            crate::error::nonnegative(h, Field::HeliumTension)?;
            crate::error::nonnegative(n + h, Field::TotalTension)?;
        }
        Ok(Self { n2, he })
    }
    pub(crate) fn validate(&self) -> Result<(), crate::Error> {
        Self::from_tensions(self.n2, self.he).map(|_| ())
    }

    /// Nitrogen tensions, fastest compartment first.
    #[inline]
    #[must_use]
    pub const fn nitrogen(&self) -> &[f64; COMPARTMENTS] {
        &self.n2
    }

    /// Helium tensions, fastest compartment first.
    #[inline]
    #[must_use]
    pub const fn helium(&self) -> &[f64; COMPARTMENTS] {
        &self.he
    }

    /// Total inert gas tension in one compartment.
    #[inline]
    #[must_use]
    pub fn tension(&self, i: usize) -> Option<f64> {
        if i < COMPARTMENTS {
            Some(self.tension_internal(i))
        } else {
            None
        }
    }
    pub(crate) fn tension_internal(&self, i: usize) -> f64 {
        compartment(&self.n2, i) + compartment(&self.he, i)
    }

    /// Spend `duration` at a fixed ambient pressure, breathing `gas`.
    ///
    /// This is Haldane's equation, one exponential per gas per compartment:
    ///
    /// ```text
    /// P(t) = P_alv + (P_0 - P_alv) * 2^(-t / halftime)
    /// ```
    ///
    /// It assumes inspired pressure is constant across the whole interval,
    /// which is true at a stop and on the bottom. For a depth change use
    /// [`Tissues::transit`], or call this often enough that the error does not
    /// matter, which is what a computer sampling every second or two is doing.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative or non-finite duration or an ambient
    /// pressure at or below water vapour pressure; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if
    /// the update would produce invalid tensions. On error the tissues are
    /// unchanged.
    pub fn constant_depth(
        &mut self,
        ambient: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        crate::error::positive(
            ambient.get() - Bar::WATER_VAPOUR.get(),
            Field::AmbientPressure,
        )?;
        debug_assert!(
            ambient > Bar::WATER_VAPOUR,
            "breathable pressure was checked above"
        );
        let mut next = *self;
        next.constant_depth_unchecked(ambient, gas, duration, variant);
        crate::error::computed(next.validate())?;
        *self = next;
        Ok(())
    }

    // p10-exempt(rule5): kernel proved by the Kani harnesses in verification::numerical.
    pub(crate) fn constant_depth_unchecked(
        &mut self,
        ambient: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) {
        let t = duration.get();
        if !crate::math::is_positive(t) {
            return;
        }
        let breathable = ambient.get() - Bar::WATER_VAPOUR.get();
        let p_n2 = gas.n2() * breathable;
        let p_he = gas.he() * breathable;

        decay_all(&mut self.n2, variant.nitrogen(), p_n2, t);
        decay_all(&mut self.he, variant.helium(), p_he, t);
    }

    /// Move between two ambient pressures at a constant rate over `duration`,
    /// breathing `gas`.
    ///
    /// This is the Schreiner equation, Haldane's integrated across a linearly
    /// changing inspired pressure instead of a step:
    ///
    /// ```text
    /// P(t) = P_alv0 + R(t - 1/k) - (P_alv0 - P_0 - R/k) * e^(-kt)
    /// ```
    ///
    /// where `R` is the rate the inspired inert gas pressure changes at and
    /// `k = ln2 / halftime`. With `R = 0` it collapses back to Haldane's
    /// equation.
    ///
    /// Using this for ascents and descents is the difference between a planner
    /// that charges a travel leg at the wrong pressure and one that does not.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative or non-finite duration or pressures
    /// at or below water vapour pressure; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the
    /// update would produce invalid tensions. On error the tissues are unchanged.
    pub fn transit(
        &mut self,
        from: Bar,
        to: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        crate::error::positive(from.get() - Bar::WATER_VAPOUR.get(), Field::AmbientPressure)?;
        crate::error::positive(to.get() - Bar::WATER_VAPOUR.get(), Field::AmbientPressure)?;
        if duration.get() == 0.0 && from != to {
            return Err(crate::Error::InvalidInput(Field::Duration));
        }
        debug_assert!(
            from > Bar::WATER_VAPOUR && to > Bar::WATER_VAPOUR,
            "breathable pressures were checked above"
        );
        let mut next = *self;
        next.transit_unchecked(from, to, gas, duration, variant);
        crate::error::computed(next.validate())?;
        *self = next;
        Ok(())
    }

    // p10-exempt(rule5): kernel proved by the Kani harnesses in verification::numerical.
    pub(crate) fn transit_unchecked(
        &mut self,
        from: Bar,
        to: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) {
        let t = duration.get();
        if !crate::math::is_positive(t) {
            return;
        }
        if from == to {
            // Schreiner reduces to Haldane at constant pressure. Reuse its
            // stable expression rather than losing small tensions to cancellation.
            self.constant_depth_unchecked(from, gas, duration, variant);
            return;
        }
        let start = from.get() - Bar::WATER_VAPOUR.get();
        let end = to.get() - Bar::WATER_VAPOUR.get();

        let p_n2 = gas.n2() * start;
        let p_he = gas.he() * start;
        let rate_n2 = gas.n2() * (end - start) / t;
        let rate_he = gas.he() * (end - start) / t;

        schreiner_all(&mut self.n2, variant.nitrogen(), p_n2, rate_n2, t);
        schreiner_all(&mut self.he, variant.helium(), p_he, rate_he, t);
    }

    /// Blended `a` coefficient for one compartment, weighted by how much of
    /// each gas it is currently holding.
    ///
    /// A compartment does not get two ceilings. It gets one, from a single
    /// M-value line whose coefficients are the nitrogen and helium ones mixed
    /// in proportion to the tensions present.
    #[inline]
    #[must_use]
    pub fn blended_a(&self, i: usize, variant: Variant) -> Option<f64> {
        if i < COMPARTMENTS {
            Some(self.blended_a_internal(i, variant))
        } else {
            None
        }
    }
    pub(crate) fn blended_a_internal(&self, i: usize, variant: Variant) -> f64 {
        blend(
            compartment(&self.n2, i),
            compartment(&self.he, i),
            compartment(&variant.nitrogen().a, i),
            compartment(&variant.helium().a, i),
        )
    }

    /// Blended `b` coefficient for one compartment.
    #[inline]
    #[must_use]
    pub fn blended_b(&self, i: usize, variant: Variant) -> Option<f64> {
        if i < COMPARTMENTS {
            Some(self.blended_b_internal(i, variant))
        } else {
            None
        }
    }
    pub(crate) fn blended_b_internal(&self, i: usize, variant: Variant) -> f64 {
        blend(
            compartment(&self.n2, i),
            compartment(&self.he, i),
            compartment(&variant.nitrogen().b, i),
            compartment(&variant.helium().b, i),
        )
    }

    /// The M-value of one compartment at a given ambient pressure: the most
    /// inert gas it may hold there before bubbling risk becomes unacceptable.
    #[inline]
    #[must_use]
    pub fn m_value(&self, i: usize, ambient: Bar, variant: Variant) -> Option<Bar> {
        if i < COMPARTMENTS {
            Some(self.m_value_internal(i, ambient, variant))
        } else {
            None
        }
    }
    pub(crate) fn m_value_internal(&self, i: usize, ambient: Bar, variant: Variant) -> Bar {
        let b = self.blended_b_internal(i, variant);
        if b <= 0.0 {
            return Bar::new(f64::INFINITY);
        }
        Bar::new(self.blended_a_internal(i, variant) + ambient.get() / b)
    }

    /// The lowest ambient pressure at which one compartment would still sit on
    /// or below its raw M-value. Its own ceiling, expressed as a pressure.
    #[inline]
    #[must_use]
    pub fn ceiling_pressure(&self, i: usize, variant: Variant) -> Option<Bar> {
        if i < COMPARTMENTS {
            Some(self.ceiling_pressure_internal(i, variant))
        } else {
            None
        }
    }
    pub(crate) fn ceiling_pressure_internal(&self, i: usize, variant: Variant) -> Bar {
        Bar::new(
            (self.tension_internal(i) - self.blended_a_internal(i, variant))
                * self.blended_b_internal(i, variant),
        )
    }

    /// The controlling compartment's ceiling pressure: the highest across all
    /// 16, since that is the one closest to its limit.
    ///
    /// May be below surface pressure, which simply means no compartment is
    /// constraining the ascent.
    #[must_use]
    pub fn controlling_pressure(&self, variant: Variant) -> Bar {
        let mut worst = f64::NEG_INFINITY;
        for i in 0..COMPARTMENTS {
            worst = math::max_or_nan(worst, self.ceiling_pressure_internal(i, variant).get());
        }
        Bar::new(worst)
    }
}

/// One compartment's entry from a per-compartment array.
///
/// Every caller has already bounds-checked `i`. If that ever stops being true
/// the result is NaN, which propagates into a non-finite ceiling that every
/// validation boundary rejects, rather than a plausible-looking value that
/// would understate the decompression obligation.
fn compartment(values: &[f64; COMPARTMENTS], i: usize) -> f64 {
    debug_assert!(
        i < COMPARTMENTS,
        "compartment index is checked by the caller"
    );
    values.get(i).copied().unwrap_or(f64::NAN)
}

/// Weighted blend of two coefficients by the tension of each gas.
pub(crate) fn blend(n2: f64, he: f64, a_n2: f64, a_he: f64) -> f64 {
    let total = n2 + he;
    if total <= 0.0 {
        // No inert gas present at all. Fall back to the nitrogen coefficient
        // rather than dividing by zero.
        return a_n2;
    }
    // Preserve pure-gas coefficients exactly, including subnormal tensions.
    if he == 0.0 {
        return a_n2;
    }
    if n2 == 0.0 {
        return a_he;
    }
    // Multiplying a coefficient by a tension before dividing can underflow or
    // overflow even when both tensions and their sum are valid. Normalize first.
    math::lerp(a_n2, a_he, he / total)
}

/// Scalar Haldane kernel, shared with the numerical verification harnesses.
pub(crate) fn haldane_tension(initial: f64, inspired: f64, duration: f64, half_time: f64) -> f64 {
    let decay = math::exp2(-duration / half_time);
    math::lerp(inspired, initial, decay)
}

/// Haldane decay across every compartment for one gas.
fn decay_all(tensions: &mut [f64; COMPARTMENTS], table: &GasTable, p_alv: f64, t: f64) {
    for (tension, &half_time) in tensions.iter_mut().zip(table.half_times.iter()) {
        *tension = haldane_tension(*tension, p_alv, t, half_time);
    }
}

/// Scalar moving-pressure kernel, shared with numerical verification.
///
/// The decay `e^(-kt)` is computed as `2^(-t/halftime)`, as the Haldane kernel
/// does, so one certified exponential (`exp2`) serves both.
pub(crate) fn schreiner_tension(
    initial: f64,
    inspired_start: f64,
    rate: f64,
    duration: f64,
    half_time: f64,
) -> f64 {
    let k = LN_2 / half_time;
    let e = math::exp2(-duration / half_time);
    inspired_start + rate * (duration - 1.0 / k) - (inspired_start - initial - rate / k) * e
}

/// Schreiner integration across every compartment for one gas.
fn schreiner_all(
    tensions: &mut [f64; COMPARTMENTS],
    table: &GasTable,
    p_alv0: f64,
    rate: f64,
    t: f64,
) {
    for (tension, &half_time) in tensions.iter_mut().zip(table.half_times.iter()) {
        *tension = schreiner_tension(*tension, p_alv0, rate, t, half_time);
    }
}

#[cfg(feature = "serde")]
#[derive(serde::Deserialize)]
struct RawTissues {
    n2: [f64; COMPARTMENTS],
    he: [f64; COMPARTMENTS],
}
#[cfg(feature = "serde")]
impl TryFrom<RawTissues> for Tissues {
    type Error = crate::Error;
    fn try_from(raw: RawTissues) -> Result<Self, Self::Error> {
        Self::from_tensions(raw.n2, raw.he)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compartment_reads_in_range_entries() {
        let mut values = [0.0; COMPARTMENTS];
        if let Some(last) = values.last_mut() {
            *last = 2.5;
        }
        assert_eq!(compartment(&values, COMPARTMENTS - 1), 2.5);
        assert_eq!(compartment(&values, 0), 0.0);
    }

    #[test]
    #[cfg(not(debug_assertions))]
    fn compartment_out_of_range_is_nan_in_release() {
        assert!(compartment(&[1.0; COMPARTMENTS], COMPARTMENTS).is_nan());
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "compartment index is checked by the caller")]
    fn compartment_out_of_range_asserts_in_debug() {
        let _ = compartment(&[1.0; COMPARTMENTS], COMPARTMENTS);
    }

    #[test]
    fn blend_returns_pure_gas_coefficients_exactly() {
        assert_eq!(blend(1.0, 0.0, 0.5, 0.9), 0.5);
        assert_eq!(blend(0.0, 1.0, 0.5, 0.9), 0.9);
        // No inert gas at all falls back to nitrogen.
        assert_eq!(blend(0.0, 0.0, 0.5, 0.9), 0.5);
    }

    #[test]
    fn blend_weights_by_tension() {
        let mixed = blend(1.0, 3.0, 0.4, 0.8);
        assert!((mixed - 0.7).abs() < 1e-12);
    }

    #[test]
    fn haldane_moves_halfway_in_one_half_time() {
        let t = haldane_tension(0.0, 2.0, 5.0, 5.0);
        assert!((t - 1.0).abs() < 1e-12);
        // Zero time changes nothing.
        assert_eq!(haldane_tension(0.7, 2.0, 0.0, 5.0), 0.7);
    }

    #[test]
    fn schreiner_with_zero_rate_matches_haldane() {
        let haldane = haldane_tension(0.75, 3.2, 12.0, 8.0);
        let schreiner = schreiner_tension(0.75, 3.2, 0.0, 12.0, 8.0);
        assert!((haldane - schreiner).abs() < 1e-12);
    }
}
