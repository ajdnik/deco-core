//! The 16 theoretical compartments and the two equations that drive them.

use crate::gas::Gas;
use crate::math::{self, LN_2};
use crate::tables::{GasTable, Variant, COMPARTMENTS};
use crate::units::{Bar, Minutes};

/// Inert gas loading of the 16 compartments.
///
/// This stores inert gas loading only. Use [`crate::ModelSnapshot`] to persist
/// the complete model, including its gradient reference and oxygen clocks.
///
/// Tensions are absolute partial pressures in bar.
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
    pub fn equilibrated(surface_pressure: Bar, gas: Gas) -> Result<Self, crate::Error> {
        crate::error::positive(
            surface_pressure.get() - Bar::WATER_VAPOUR.get(),
            "surface pressure",
        )?;
        let value = Self::equilibrated_internal(surface_pressure, gas);
        value.validate()?;
        Ok(value)
    }
    pub(crate) fn equilibrated_internal(surface_pressure: Bar, gas: Gas) -> Self {
        let breathable = (surface_pressure - Bar::WATER_VAPOUR).get();
        Tissues {
            n2: [gas.n2() * breathable; COMPARTMENTS],
            he: [gas.he() * breathable; COMPARTMENTS],
        }
    }

    /// Restore finite, nonnegative tissue tensions; corrupted values are rejected.
    pub fn from_tensions(
        n2: [f64; COMPARTMENTS],
        he: [f64; COMPARTMENTS],
    ) -> Result<Self, crate::Error> {
        for (&n, &h) in n2.iter().zip(he.iter()) {
            crate::error::nonnegative(n, "nitrogen tension")?;
            crate::error::nonnegative(h, "helium tension")?;
            crate::error::nonnegative(n + h, "total tension")?;
        }
        Ok(Self { n2, he })
    }
    pub(crate) fn validate(&self) -> Result<(), crate::Error> {
        Self::from_tensions(self.n2, self.he).map(|_| ())
    }

    /// Nitrogen tensions, fastest compartment first.
    #[inline]
    pub const fn nitrogen(&self) -> &[f64; COMPARTMENTS] {
        &self.n2
    }

    /// Helium tensions, fastest compartment first.
    #[inline]
    pub const fn helium(&self) -> &[f64; COMPARTMENTS] {
        &self.he
    }

    /// Total inert gas tension in one compartment.
    #[inline]
    pub fn tension(&self, i: usize) -> Option<f64> {
        if i < COMPARTMENTS {
            Some(self.tension_internal(i))
        } else {
            None
        }
    }
    pub(crate) fn tension_internal(&self, i: usize) -> f64 {
        self.n2.get(i).copied().unwrap_or(0.0) + self.he.get(i).copied().unwrap_or(0.0)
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
    pub fn constant_depth(
        &mut self,
        ambient: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(duration.get(), "duration")?;
        crate::error::positive(ambient.get() - Bar::WATER_VAPOUR.get(), "pressure")?;
        let mut next = *self;
        next.constant_depth_unchecked(ambient, gas, duration, variant);
        next.validate()
            .map_err(|_| crate::Error::NumericalFailure)?;
        *self = next;
        Ok(())
    }

    pub(crate) fn constant_depth_unchecked(
        &mut self,
        ambient: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) -> &mut Self {
        let t = duration.get();
        if !crate::math::is_positive(t) {
            return self;
        }
        let breathable = (ambient - Bar::WATER_VAPOUR).get();
        let p_n2 = gas.n2() * breathable;
        let p_he = gas.he() * breathable;

        decay_all(&mut self.n2, variant.nitrogen(), p_n2, t);
        decay_all(&mut self.he, variant.helium(), p_he, t);
        self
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
    pub fn transit(
        &mut self,
        from: Bar,
        to: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(duration.get(), "duration")?;
        crate::error::positive(from.get() - Bar::WATER_VAPOUR.get(), "pressure")?;
        crate::error::positive(to.get() - Bar::WATER_VAPOUR.get(), "pressure")?;
        if duration.get() == 0.0 && from != to {
            return Err(crate::Error::InvalidInput("zero-duration movement"));
        }
        let mut next = *self;
        next.transit_unchecked(from, to, gas, duration, variant);
        next.validate()
            .map_err(|_| crate::Error::NumericalFailure)?;
        *self = next;
        Ok(())
    }

    pub(crate) fn transit_unchecked(
        &mut self,
        from: Bar,
        to: Bar,
        gas: Gas,
        duration: Minutes,
        variant: Variant,
    ) -> &mut Self {
        let t = duration.get();
        if !crate::math::is_positive(t) {
            return self;
        }
        if from == to {
            // Schreiner reduces to Haldane at constant pressure. Reuse its
            // stable expression rather than losing small tensions to cancellation.
            return self.constant_depth_unchecked(from, gas, duration, variant);
        }
        let start = (from - Bar::WATER_VAPOUR).get();
        let end = (to - Bar::WATER_VAPOUR).get();

        let p_n2 = gas.n2() * start;
        let p_he = gas.he() * start;
        let rate_n2 = gas.n2() * (end - start) / t;
        let rate_he = gas.he() * (end - start) / t;

        schreiner_all(&mut self.n2, variant.nitrogen(), p_n2, rate_n2, t);
        schreiner_all(&mut self.he, variant.helium(), p_he, rate_he, t);
        self
    }

    /// Blended `a` coefficient for one compartment, weighted by how much of
    /// each gas it is currently holding.
    ///
    /// A compartment does not get two ceilings. It gets one, from a single
    /// M-value line whose coefficients are the nitrogen and helium ones mixed
    /// in proportion to the tensions present.
    #[inline]
    pub fn blended_a(&self, i: usize, variant: Variant) -> Option<f64> {
        if i < COMPARTMENTS {
            Some(self.blended_a_internal(i, variant))
        } else {
            None
        }
    }
    pub(crate) fn blended_a_internal(&self, i: usize, variant: Variant) -> f64 {
        blend(
            self.n2.get(i).copied().unwrap_or(0.0),
            self.he.get(i).copied().unwrap_or(0.0),
            variant.nitrogen().a.get(i).copied().unwrap_or(0.0),
            variant.helium().a.get(i).copied().unwrap_or(0.0),
        )
    }

    /// Blended `b` coefficient for one compartment.
    #[inline]
    pub fn blended_b(&self, i: usize, variant: Variant) -> Option<f64> {
        if i < COMPARTMENTS {
            Some(self.blended_b_internal(i, variant))
        } else {
            None
        }
    }
    pub(crate) fn blended_b_internal(&self, i: usize, variant: Variant) -> f64 {
        blend(
            self.n2.get(i).copied().unwrap_or(0.0),
            self.he.get(i).copied().unwrap_or(0.0),
            variant.nitrogen().b.get(i).copied().unwrap_or(1.0),
            variant.helium().b.get(i).copied().unwrap_or(1.0),
        )
    }

    /// The M-value of one compartment at a given ambient pressure: the most
    /// inert gas it may hold there before bubbling risk becomes unacceptable.
    #[inline]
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
    pub fn controlling_pressure(&self, variant: Variant) -> Bar {
        let mut worst = f64::NEG_INFINITY;
        for i in 0..COMPARTMENTS {
            let p = self.ceiling_pressure_internal(i, variant).get();
            if p > worst {
                worst = p;
            }
        }
        Bar::new(worst)
    }
}

/// Weighted blend of two coefficients by the tension of each gas.
#[inline]
fn blend(n2: f64, he: f64, a_n2: f64, a_he: f64) -> f64 {
    let total = n2 + he;
    if total <= 0.0 {
        // No inert gas present at all. Fall back to the nitrogen coefficient
        // rather than dividing by zero.
        return a_n2;
    }
    (a_n2 * n2 + a_he * he) / total
}

/// Scalar Haldane kernel, shared with the numerical verification harnesses.
#[inline]
pub(crate) fn haldane_tension(initial: f64, inspired: f64, duration: f64, half_time: f64) -> f64 {
    let decay = math::exp2(-duration / half_time);
    interpolate_tension(initial, inspired, decay)
}

/// Stable interpolation given a remaining fraction in [0, 1].
#[inline]
pub(crate) fn interpolate_tension(initial: f64, inspired: f64, decay: f64) -> f64 {
    if decay > 0.5 {
        // Near the initial state, avoid subtracting the inspired pressure
        // back out of a nearly equal value (which can erase small tensions).
        initial + (inspired - initial) * (1.0 - decay)
    } else {
        inspired + (initial - inspired) * decay
    }
}

/// Haldane decay across every compartment for one gas.
#[inline]
fn decay_all(tensions: &mut [f64; COMPARTMENTS], table: &GasTable, p_alv: f64, t: f64) {
    for (tension, &half_time) in tensions.iter_mut().zip(table.half_times.iter()) {
        *tension = haldane_tension(*tension, p_alv, t, half_time);
    }
}

/// Scalar moving-pressure kernel, shared with numerical verification.
#[inline]
pub(crate) fn schreiner_tension(
    initial: f64,
    inspired_start: f64,
    rate: f64,
    duration: f64,
    half_time: f64,
) -> f64 {
    let k = LN_2 / half_time;
    let e = math::exp(-k * duration);
    inspired_start + rate * (duration - 1.0 / k) - (inspired_start - initial - rate / k) * e
}

/// Schreiner integration across every compartment for one gas.
#[inline]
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
