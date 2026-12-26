//! The 16 theoretical compartments and the two equations that drive them.

use crate::error::Field;
use crate::fixed::{HalfTime, divide_by_share, portion, scale, share};
use crate::gas::Gas;
use crate::tables::{COMPARTMENTS, GasTable, Variant};
use crate::units::{Bar, Fraction, Minutes};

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
/// tissues.constant_depth(Bar::from_millibar(4000), Gas::AIR, Minutes::new(5), Variant::C)?;
///
/// // 79% of 4 bar less water vapour, in microbar.
/// let inspired = (4_000_000 - 62_700) * 79 / 100;
/// let halfway = (start.as_microbar() + inspired) / 2;
/// assert!((tissues.nitrogen()[0].as_microbar() - halfway).abs() <= 1);
/// # Ok::<(), deco_core::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawTissues"))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct Tissues {
    n2: [Bar; COMPARTMENTS],
    he: [Bar; COMPARTMENTS],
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
        breathable(surface_pressure, Field::SurfacePressure)?;
        let value = Self::equilibrated_internal(surface_pressure, gas);
        value.validate()?;
        Ok(value)
    }
    pub(crate) fn equilibrated_internal(surface_pressure: Bar, gas: Gas) -> Self {
        let (n2, he) = inspired(surface_pressure, gas);
        Tissues {
            n2: [n2; COMPARTMENTS],
            he: [he; COMPARTMENTS],
        }
    }

    /// Restore stored tissue tensions; corrupted values are rejected.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) naming the first tension that is negative, or adds up to more than
    /// [`Bar::MAX`] in its compartment.
    pub fn from_tensions(
        n2: [Bar; COMPARTMENTS],
        he: [Bar; COMPARTMENTS],
    ) -> Result<Self, crate::Error> {
        Self::check_tensions(&n2, &he)?;
        Ok(Self { n2, he })
    }

    /// The first compartment's error, if any tension is out of range.
    fn check_tensions(
        n2: &[Bar; COMPARTMENTS],
        he: &[Bar; COMPARTMENTS],
    ) -> Result<(), crate::Error> {
        let mut outcome = Ok(());
        for i in 0..COMPARTMENTS {
            let n = n2.get(i).copied().unwrap_or(Bar::ZERO);
            let h = he.get(i).copied().unwrap_or(Bar::ZERO);
            outcome = Self::check_pair(n, h);
            if outcome.is_err() {
                break;
            }
        }
        outcome
    }

    /// Whether one compartment's two tensions are in range.
    fn check_pair(n: Bar, h: Bar) -> Result<(), crate::Error> {
        crate::error::nonnegative(n.0, Field::NitrogenTension)?;
        crate::error::nonnegative(h.0, Field::HeliumTension)?;
        if n + h > Bar::MAX {
            return Err(crate::Error::InvalidInput(Field::TotalTension));
        }
        Ok(())
    }
    pub(crate) fn validate(&self) -> Result<(), crate::Error> {
        Self::from_tensions(self.n2, self.he).map(|_| ())
    }

    /// Nitrogen tensions, fastest compartment first.
    #[inline]
    #[must_use]
    pub const fn nitrogen(&self) -> &[Bar; COMPARTMENTS] {
        &self.n2
    }

    /// Helium tensions, fastest compartment first.
    #[inline]
    #[must_use]
    pub const fn helium(&self) -> &[Bar; COMPARTMENTS] {
        &self.he
    }

    /// Total inert gas tension in one compartment.
    #[inline]
    #[must_use]
    pub fn tension(&self, i: usize) -> Option<Bar> {
        if i < COMPARTMENTS {
            Some(self.tension_internal(i))
        } else {
            None
        }
    }
    pub(crate) fn tension_internal(&self, i: usize) -> Bar {
        entry(&self.n2, i, Bar::MAX) + entry(&self.he, i, Bar::MAX)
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
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative duration or an ambient
    /// pressure at or below water vapour pressure or above [`Bar::MAX`]; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if
    /// the update would produce invalid tensions. On error the tissues are
    /// unchanged.
    pub fn constant_depth(
        &mut self,
        ambient: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(duration.0, Field::Duration)?;
        breathable(ambient, Field::AmbientPressure)?;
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
        let (n2, he) = inspired(ambient, gas);
        load_all(&mut self.n2, variant.nitrogen(), n2, n2, duration);
        load_all(&mut self.he, variant.helium(), he, he, duration);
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
    /// equation. It is computed as the Haldane step towards the starting
    /// pressure plus a share of the change, which is the same thing without
    /// the large terms that nearly cancel on a short leg.
    ///
    /// Using this for ascents and descents is the difference between a planner
    /// that charges a travel leg at the wrong pressure and one that does not.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative duration or pressures
    /// at or below water vapour pressure or above [`Bar::MAX`]; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the
    /// update would produce invalid tensions. On error the tissues are unchanged.
    pub fn transit(
        &mut self,
        from: Bar,
        to: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(duration.0, Field::Duration)?;
        breathable(from, Field::AmbientPressure)?;
        breathable(to, Field::AmbientPressure)?;
        if duration == Minutes::ZERO && from != to {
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
        let (n2_start, he_start) = inspired(from, gas);
        let (n2_end, he_end) = inspired(to, gas);
        load_all(&mut self.n2, variant.nitrogen(), n2_start, n2_end, duration);
        load_all(&mut self.he, variant.helium(), he_start, he_end, duration);
    }

    /// Blended `a` coefficient for one compartment, weighted by how much of
    /// each gas it is currently holding.
    ///
    /// A compartment does not get two ceilings. It gets one, from a single
    /// M-value line whose coefficients are the nitrogen and helium ones mixed
    /// in proportion to the tensions present.
    #[inline]
    #[must_use]
    pub fn blended_a(&self, i: usize, variant: Variant) -> Option<Bar> {
        if i < COMPARTMENTS {
            Some(self.blended_a_internal(i, variant))
        } else {
            None
        }
    }
    pub(crate) fn blended_a_internal(&self, i: usize, variant: Variant) -> Bar {
        // A missing entry reads as the strictest coefficient.
        let a_n2 = entry(&variant.nitrogen().a, i, Bar::ZERO);
        let a_he = entry(&variant.helium().a, i, Bar::ZERO);
        Bar(self.blend(i, a_n2.0, a_he.0))
    }

    /// Blended `b` coefficient for one compartment.
    #[inline]
    #[must_use]
    pub fn blended_b(&self, i: usize, variant: Variant) -> Option<Fraction> {
        if i < COMPARTMENTS {
            Some(self.blended_b_internal(i, variant))
        } else {
            None
        }
    }
    pub(crate) fn blended_b_internal(&self, i: usize, variant: Variant) -> Fraction {
        let b_n2 = entry(&variant.nitrogen().b, i, Fraction::ONE);
        let b_he = entry(&variant.helium().b, i, Fraction::ONE);
        let mixed = self.blend(i, i64::from(b_n2.to_bits()), i64::from(b_he.to_bits()));
        Fraction::from_bits(u32::try_from(mixed).unwrap_or(u32::MAX))
    }

    /// Weighted blend of two coefficients by the tension of each gas in a
    /// compartment.
    fn blend(&self, i: usize, for_n2: i64, for_he: i64) -> i64 {
        let n2 = entry(&self.n2, i, Bar::ZERO);
        let he = entry(&self.he, i, Bar::ZERO);
        blend(n2, he, for_n2, for_he)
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
        let slope_part = divide_by_share(ambient.0, self.blended_b_internal(i, variant));
        self.blended_a_internal(i, variant) + Bar(slope_part)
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
        let above = self.tension_internal(i) - self.blended_a_internal(i, variant);
        Bar(portion(above.0, self.blended_b_internal(i, variant)))
    }

    /// The controlling compartment's ceiling pressure: the highest across all
    /// 16, since that is the one closest to its limit.
    ///
    /// May be below surface pressure, which simply means no compartment is
    /// constraining the ascent.
    #[must_use]
    pub fn controlling_pressure(&self, variant: Variant) -> Bar {
        let mut worst = self.ceiling_pressure_internal(0, variant);
        for i in 1..COMPARTMENTS {
            worst = worst.max(self.ceiling_pressure_internal(i, variant));
        }
        worst
    }
}

/// Check that a pressure is in range and leaves room for a breathing gas.
fn breathable(ambient: Bar, field: Field) -> Result<(), crate::Error> {
    crate::error::pressure(ambient, field)?;
    crate::error::positive((ambient - Bar::WATER_VAPOUR).0, field)
}

/// Inspired nitrogen and helium pressures at an ambient pressure.
fn inspired(ambient: Bar, gas: Gas) -> (Bar, Bar) {
    let breathable = (ambient - Bar::WATER_VAPOUR).0;
    let n2 = Bar(portion(breathable, gas.n2()));
    (n2, Bar(portion(breathable, gas.he())))
}

/// One compartment's entry from a per-compartment array.
///
/// Every caller has already bounds-checked `i`. If that ever stops being true
/// the result is `strictest`, which overstates the decompression obligation
/// rather than understating it.
fn entry<T: Copy>(values: &[T; COMPARTMENTS], i: usize, strictest: T) -> T {
    debug_assert!(
        i < COMPARTMENTS,
        "compartment index is checked by the caller"
    );
    values.get(i).copied().unwrap_or(strictest)
}

/// Weighted blend of two coefficients by the tension of each gas.
pub(crate) fn blend(n2: Bar, he: Bar, for_n2: i64, for_he: i64) -> i64 {
    // Pure gases keep their coefficients exactly. With no inert gas at all,
    // fall back to the nitrogen one rather than dividing by zero.
    if he <= Bar::ZERO {
        return for_n2;
    }
    if n2 <= Bar::ZERO {
        return for_he;
    }
    let weight = share(he.0.unsigned_abs(), (n2 + he).0.unsigned_abs());
    let mixed = for_n2.saturating_add(scale(for_he.saturating_sub(for_n2), weight));
    debug_assert!(
        mixed >= for_n2.min(for_he) && mixed <= for_n2.max(for_he),
        "a blend lies between its parts"
    );
    mixed
}

/// The tension after `duration` at a steady inspired pressure.
pub(crate) fn haldane_tension(
    initial: Bar,
    inspired: Bar,
    duration: Minutes,
    half_time: HalfTime,
) -> Bar {
    let uptake = half_time.uptake(duration.elapsed());
    initial + Bar(scale((inspired - initial).0, uptake))
}

/// The tension after `duration` while the inspired pressure moves steadily
/// from `start` to `end`.
pub(crate) fn schreiner_tension(
    initial: Bar,
    start: Bar,
    end: Bar,
    duration: Minutes,
    half_time: HalfTime,
) -> Bar {
    let ramp = half_time.ramp_uptake(duration.elapsed());
    haldane_tension(initial, start, duration, half_time) + Bar(scale((end - start).0, ramp))
}

/// Load every compartment with one gas, whose inspired pressure goes from
/// `start` to `end` over `duration`.
#[expect(
    clippy::indexing_slicing,
    reason = "both arrays have one entry per compartment"
)]
// Not `expect`: whether this lint fires here depends on the clippy version.
#[allow(
    clippy::needless_range_loop,
    reason = "the Lean extraction has no model of `iter_mut`"
)]
fn load_all(
    tensions: &mut [Bar; COMPARTMENTS],
    table: &GasTable,
    start: Bar,
    end: Bar,
    duration: Minutes,
) {
    if duration <= Minutes::ZERO {
        return;
    }
    debug_assert!(COMPARTMENTS == table.kinetics.len(), "one entry each");
    for i in 0..COMPARTMENTS {
        let (tension, half_time) = (tensions[i], table.kinetics[i]);
        // Nothing in, nothing out: no helium for most dives.
        if tension == start && start == end {
            continue;
        }
        tensions[i] = if start == end {
            haldane_tension(tension, start, duration, half_time)
        } else {
            schreiner_tension(tension, start, end, duration, half_time)
        };
    }
}

#[cfg(feature = "serde")]
#[derive(serde::Deserialize)]
struct RawTissues {
    n2: [Bar; COMPARTMENTS],
    he: [Bar; COMPARTMENTS],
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

    const FIVE: HalfTime = HalfTime::from_millis(300_000);

    fn mbar(value: i64) -> Bar {
        Bar::from_millibar(value)
    }

    #[test]
    fn entry_reads_in_range_entries() {
        let mut values = [Bar::ZERO; COMPARTMENTS];
        if let Some(last) = values.last_mut() {
            *last = mbar(2500);
        }
        assert_eq!(entry(&values, COMPARTMENTS - 1, Bar::MAX), mbar(2500));
        assert_eq!(entry(&values, 0, Bar::MAX), Bar::ZERO);
    }

    #[test]
    #[cfg(not(debug_assertions))]
    fn entry_out_of_range_is_the_strictest_in_release() {
        assert_eq!(entry(&[0; COMPARTMENTS], COMPARTMENTS, 7), 7);
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "compartment index is checked by the caller")]
    fn entry_out_of_range_asserts_in_debug() {
        let _ = entry(&[0; COMPARTMENTS], COMPARTMENTS, 7);
    }

    #[test]
    fn blend_returns_pure_gas_coefficients_exactly() {
        assert_eq!(blend(mbar(1000), Bar::ZERO, 50, 90), 50);
        assert_eq!(blend(Bar::ZERO, mbar(1000), 50, 90), 90);
        assert_eq!(blend(Bar::ZERO, Bar::ZERO, 50, 90), 50);
    }

    #[test]
    fn blend_weights_by_tension() {
        assert_eq!(blend(mbar(1000), mbar(3000), 4000, 8000), 7000);
        assert_eq!(blend(mbar(1000), mbar(3000), 8000, 4000), 5000);
    }

    #[test]
    fn haldane_moves_halfway_in_one_half_time() {
        let half = haldane_tension(Bar::ZERO, mbar(2000), Minutes::new(5), FIVE);
        assert_eq!(half.as_microbar(), 1_000_000);
        let still = haldane_tension(mbar(700), mbar(2000), Minutes::ZERO, FIVE);
        assert_eq!(still, mbar(700));
    }

    #[test]
    fn schreiner_at_a_steady_pressure_matches_haldane() {
        let (start, inspired, time) = (mbar(750), mbar(3200), Minutes::new(12));
        assert_eq!(
            haldane_tension(start, inspired, time, FIVE),
            schreiner_tension(start, inspired, inspired, time, FIVE)
        );
    }
}
