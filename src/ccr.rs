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

use crate::gas::Gas;
use crate::units::Bar;

/// A rebreather loop.
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawRebreather"))]
pub struct Rebreather {
    setpoint: Bar,
    diluent: Gas,
}

impl Rebreather {
    /// A loop running `diluent` at `setpoint`.
    #[inline]
    pub fn new(setpoint: Bar, diluent: Gas) -> Result<Self, crate::Error> {
        crate::error::positive(setpoint.get(), "setpoint")?;
        Ok(Rebreather { setpoint, diluent })
    }

    /// The oxygen partial pressure the controller is holding.
    #[inline]
    pub const fn setpoint(&self) -> Bar {
        self.setpoint
    }

    /// The diluent in use.
    #[inline]
    pub const fn diluent(&self) -> Gas {
        self.diluent
    }

    /// Raise or lower the setpoint, which is what a diver does on ascent to
    /// speed up off-gassing.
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
    pub fn loop_gas(&self, ambient: Bar) -> Result<Gas, crate::Error> {
        crate::error::positive(ambient.get(), "ambient pressure")?;
        let gas = self.loop_gas_internal(ambient);
        Gas::new(gas.o2(), gas.he()).map_err(|_| crate::Error::NumericalFailure)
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
        Gas::new_unchecked(fraction_o2, he)
    }

    /// Whether the loop can still hold its setpoint at this depth.
    ///
    /// False means the diluent's own oxygen fraction already exceeds the
    /// setpoint, and the diver needs a leaner diluent for this depth.
    pub fn can_hold_setpoint(&self, ambient: Bar) -> Result<bool, crate::Error> {
        crate::error::positive(ambient.get(), "ambient pressure")?;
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
