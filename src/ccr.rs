//! Closed-circuit rebreathers.
//!
//! On open circuit the oxygen fraction is fixed and its partial pressure climbs
//! with depth. A rebreather inverts that: a controller holds the partial
//! pressure at a setpoint by injecting oxygen, so it is the *fraction* that
//! changes with depth.
//!
//! Nothing in the decompression model needs to know about any of this. The loop
//! produces a [`Gas`] like any other, and [`crate::DecoModel::record`] cannot
//! tell whether the fractions came from a cylinder valve or a solenoid.

use crate::error::Field;
use crate::gas::Gas;
use crate::units::Bar;

/// A closed-circuit rebreather loop.
///
/// On open circuit the oxygen fraction is fixed and its partial pressure
/// climbs with depth. A rebreather inverts that: a controller holds the
/// partial pressure at a setpoint by injecting oxygen, so it is the *fraction*
/// that changes with depth.
///
/// Nothing in the decompression model needs to know about this. The loop
/// produces a [`Gas`] like any other: work out the loop gas at the current
/// depth each sample and record it.
///
/// ```
/// use deco_core::prelude::*;
/// use deco_core::Rebreather;
///
/// let mut model = DecoModel::new(
///     Environment::SEA_LEVEL_SALT,
///     Variant::C,
///     GradientFactors::MODERATE,
/// );
/// let ccr = Rebreather::new(Bar::new(1.3), Gas::AIR)?;
///
/// let depth = Meters::new(30.0);
/// let ambient = model.environment().ambient_at(depth);
/// let loop_gas = ccr.loop_gas(ambient)?;
/// model.record(depth, Minutes::new(1.0), loop_gas)?;
///
/// // The loop holds 1.3 bar of oxygen at 30 m.
/// assert!((loop_gas.ppo2(ambient).get() - 1.3).abs() < 1e-9);
/// # Ok::<(), Error>(())
/// ```
///
/// [`DecoModel::plan_ascent`](crate::DecoModel::plan_ascent) plans
/// open-circuit ascents from a list of fixed gases. To project a
/// closed-circuit ascent, step the model yourself, recomputing the loop gas at
/// each depth.
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawRebreather"))]
pub struct Rebreather {
    setpoint: Bar,
    diluent: Gas,
}

impl Rebreather {
    /// A loop running `diluent` at `setpoint`.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `setpoint` is not a finite positive pressure.
    #[inline]
    pub fn new(setpoint: Bar, diluent: Gas) -> Result<Self, crate::Error> {
        crate::error::positive(setpoint.get(), Field::Setpoint)?;
        Ok(Rebreather { setpoint, diluent })
    }

    /// The oxygen partial pressure the controller is holding.
    #[inline]
    #[must_use]
    pub const fn setpoint(&self) -> Bar {
        self.setpoint
    }

    /// The diluent in use.
    #[inline]
    #[must_use]
    pub const fn diluent(&self) -> Gas {
        self.diluent
    }

    /// Raise or lower the setpoint, which is what a diver does on ascent to
    /// speed up off-gassing.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `setpoint` is not a finite positive pressure.
    /// The loop is left unchanged.
    #[inline]
    pub fn set_setpoint(&mut self, setpoint: Bar) -> Result<(), crate::Error> {
        *self = Self::new(setpoint, self.diluent)?;
        Ok(())
    }

    /// The gas actually in the loop at a given ambient pressure.
    ///
    /// The oxygen fraction is `setpoint / ambient`, clamped at both ends:
    ///
    /// - Near the surface the setpoint can ask for more oxygen than exists, so
    ///   the fraction caps at pure O2. That is genuinely what a loop looks like
    ///   sitting at the surface.
    /// - At depth the fraction cannot fall below what the diluent already
    ///   contains, because there is nothing left to dilute with. When this
    ///   clamp engages the loop can no longer hold the setpoint, and the diver
    ///   has taken a diluent past its usable depth.
    ///
    /// Whatever is not oxygen is inert, split between nitrogen and helium in
    /// the diluent's own ratio.
    ///
    /// ```
    /// use deco_core::{Bar, Gas, Rebreather};
    ///
    /// let ccr = Rebreather::new(Bar::new(1.3), Gas::trimix(0.10, 0.50)?)?;
    ///
    /// // At the surface 1.3 bar is unreachable: the loop is pure oxygen.
    /// assert_eq!(ccr.loop_gas(Bar::new(1.0))?.o2(), 1.0);
    /// assert!(!ccr.can_hold_setpoint(Bar::new(1.0))?);
    ///
    /// // At 6.5 bar the loop is 20% oxygen, the rest in the diluent's He:N2 ratio.
    /// let deep = ccr.loop_gas(Bar::new(6.5))?;
    /// assert!((deep.o2() - 0.20).abs() < 1e-12);
    /// assert!((deep.he() / deep.n2() - 0.50 / 0.40).abs() < 1e-9);
    /// # Ok::<(), deco_core::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `ambient` is not a finite positive pressure;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the computed mix is not a valid gas.
    pub fn loop_gas(&self, ambient: Bar) -> Result<Gas, crate::Error> {
        crate::error::positive(ambient.get(), Field::AmbientPressure)?;
        let gas = self.loop_gas_internal(ambient);
        crate::error::computed(Gas::new(gas.o2(), gas.he()))
    }
    fn loop_gas_internal(&self, ambient: Bar) -> Gas {
        let ambient = ambient.get();
        if !crate::math::is_positive(ambient) {
            return self.diluent;
        }

        let diluent_o2 = self.diluent.o2();
        let mut fraction_o2 = self.setpoint.get() / ambient;
        if fraction_o2 > 1.0 {
            fraction_o2 = 1.0;
        }
        if fraction_o2 < diluent_o2 {
            fraction_o2 = diluent_o2;
        }

        let diluent_inert = self.diluent.inert();
        if diluent_inert <= 0.0 {
            // Pure oxygen diluent. The loop is pure oxygen regardless.
            return Gas::OXYGEN;
        }

        let inert = 1.0 - fraction_o2;
        let he = inert * (self.diluent.he() / diluent_inert);
        debug_assert!(
            crate::math::not_below(fraction_o2, diluent_o2)
                && crate::math::not_above(fraction_o2, 1.0),
            "loop oxygen stays between the diluent's and pure oxygen"
        );
        Gas::new_unchecked(fraction_o2, he)
    }

    /// Whether the loop can still hold its setpoint at this depth.
    ///
    /// False means either that ambient pressure is below the setpoint, so even
    /// pure oxygen falls short, or that the diluent's own oxygen partial
    /// pressure already exceeds the setpoint and the diver needs a leaner
    /// diluent for this depth.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `ambient` is not a finite positive pressure.
    pub fn can_hold_setpoint(&self, ambient: Bar) -> Result<bool, crate::Error> {
        crate::error::positive(ambient.get(), Field::AmbientPressure)?;
        Ok(self.setpoint <= ambient && self.diluent.ppo2(ambient).get() <= self.setpoint.get())
    }
}

#[cfg(feature = "serde")]
#[derive(serde::Deserialize)]
struct RawRebreather {
    setpoint: Bar,
    diluent: Gas,
}
#[cfg(feature = "serde")]
impl TryFrom<RawRebreather> for Rebreather {
    type Error = crate::Error;
    fn try_from(raw: RawRebreather) -> Result<Self, Self::Error> {
        Self::new(raw.setpoint, raw.diluent)
    }
}
