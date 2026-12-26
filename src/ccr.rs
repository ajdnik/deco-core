//! Closed-circuit rebreathers.
//!
//! On open circuit the oxygen fraction is fixed and its partial pressure climbs
//! with depth. A rebreather inverts that: a controller holds the partial
//! pressure at a setpoint by injecting oxygen, so it is the *fraction* that
//! changes with depth.
//!
//! [`Rebreather::loop_gas`] gives the mix in the loop at one pressure, as a
//! [`Gas`] like any other. To load the tissues, use
//! [`DecoModel::record_loop`](crate::DecoModel::record_loop) and
//! [`DecoModel::record_loop_transit`](crate::DecoModel::record_loop_transit),
//! which follow the loop through a depth change exactly, and
//! [`DecoModel::plan_loop_ascent`](crate::DecoModel::plan_loop_ascent) for a
//! schedule.

use crate::error::Field;
use crate::fixed::{divide_by_share, share, to_share};
use crate::gas::Gas;
use crate::units::{Bar, Fraction};

/// A closed-circuit rebreather loop.
///
/// On open circuit the oxygen fraction is fixed and its partial pressure
/// climbs with depth. A rebreather inverts that: a controller holds the
/// partial pressure at a setpoint by injecting oxygen, so it is the *fraction*
/// that changes with depth.
///
/// Record time on the loop with
/// [`DecoModel::record_loop`](crate::DecoModel::record_loop), and depth
/// changes with
/// [`DecoModel::record_loop_transit`](crate::DecoModel::record_loop_transit).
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
/// let ccr = Rebreather::new(Bar::from_millibar(1300), Gas::AIR)?;
///
/// let depth = Meters::new(30);
/// model.record_loop_transit(Meters::ZERO, depth, Minutes::from_secs(90), &ccr)?;
/// model.record_loop(depth, Minutes::new(20), &ccr)?;
///
/// // The loop holds 1.3 bar of oxygen at 30 m.
/// let ambient = model.environment().ambient_at(depth);
/// let loop_gas = ccr.loop_gas(ambient)?;
/// assert_eq!(loop_gas.ppo2(ambient).as_microbar(), 1_300_000);
/// # Ok::<(), Error>(())
/// ```
///
/// # Two ways to load the tissues
///
/// Recording [`Rebreather::loop_gas`] with
/// [`DecoModel::record`](crate::DecoModel::record) treats the loop as a
/// cylinder mix: water vapour comes off the whole breath, the oxygen's share
/// of it included, so the inert gas reaching the tissues is
/// `(1 - setpoint / ambient) * (ambient - water vapour)`. The loop methods
/// take the setpoint as the oxygen pressure in the lungs, which is what the
/// cells in a humid loop report, leaving `ambient - water vapour - setpoint`.
/// That is the convention of Baker's constant-ppO2 method and of Subsurface.
/// It loads `setpoint * water vapour / ambient` less inert gas, 0.02 bar at
/// 30 m on a 1.3 bar setpoint, and unlike the first it is linear in ambient
/// pressure, so a depth change can be integrated exactly. Use one or the other
/// throughout a dive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `setpoint` is not positive or is above [`Bar::MAX`].
    #[inline]
    pub fn new(setpoint: Bar, diluent: Gas) -> Result<Self, crate::Error> {
        crate::error::pressure(setpoint, Field::Setpoint)?;
        Ok(Rebreather { setpoint, diluent })
    }

    /// The same loop at another setpoint, which the caller has validated.
    pub(crate) const fn at_setpoint(&self, setpoint: Bar) -> Self {
        Rebreather {
            setpoint,
            diluent: self.diluent,
        }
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
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `setpoint` is not positive or is above [`Bar::MAX`].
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
    /// use deco_core::{Bar, Fraction, Gas, Rebreather};
    ///
    /// let ccr = Rebreather::new(Bar::from_millibar(1300), Gas::from_percent(10, 50)?)?;
    ///
    /// // At the surface 1.3 bar is unreachable: the loop is pure oxygen.
    /// assert_eq!(ccr.loop_gas(Bar::from_millibar(1000))?.o2(), Fraction::ONE);
    /// assert!(!ccr.can_hold_setpoint(Bar::from_millibar(1000))?);
    ///
    /// // At 6.5 bar the loop is 20% oxygen, the rest in the diluent's He:N2 ratio.
    /// let deep = ccr.loop_gas(Bar::from_millibar(6500))?;
    /// assert_eq!(deep.o2().as_ppm(), 200_000);
    /// assert_eq!(deep.he().as_ppm(), 444_444); // five ninths of 80%
    /// # Ok::<(), deco_core::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `ambient` is not positive or is above
    /// [`Bar::MAX`];
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the computed mix is not a valid gas.
    pub fn loop_gas(&self, ambient: Bar) -> Result<Gas, crate::Error> {
        crate::error::pressure(ambient, Field::AmbientPressure)?;
        let gas = self.loop_gas_internal(ambient);
        crate::error::computed(Gas::new(gas.o2(), gas.he()))
    }
    fn loop_gas_internal(&self, ambient: Bar) -> Gas {
        if ambient <= Bar::ZERO {
            return self.diluent;
        }
        let diluent_o2 = self.diluent.o2();
        let held = share(self.setpoint.0.unsigned_abs(), ambient.0.unsigned_abs());
        let fraction_o2 = to_share(held).max(diluent_o2);
        let diluent_inert = self.diluent.inert();
        if diluent_inert == Fraction::ZERO {
            return Gas::OXYGEN;
        }

        // What the oxygen leaves is split in the diluent's proportions.
        let inert = i64::from(fraction_o2.complement().to_bits());
        let he = crate::fixed::portion(inert, self.helium_share());
        debug_assert!(
            fraction_o2 >= diluent_o2 && he <= inert,
            "loop oxygen stays between the diluent's and pure oxygen"
        );
        Gas::new_unchecked(
            fraction_o2,
            Fraction::from_bits(u32::try_from(he).unwrap_or(0)),
        )
    }

    /// Helium's share of the diluent's inert gas. All of it for a diluent
    /// with no inert gas, which no caller asks about.
    fn helium_share(&self) -> Fraction {
        to_share(share(
            u64::from(self.diluent.he().to_bits()),
            u64::from(self.diluent.inert().to_bits()),
        ))
    }

    pub(crate) fn loop_ppo2(&self, ambient: Bar) -> Bar {
        if self.diluent.inert() == Fraction::ZERO {
            return ambient;
        }
        self.setpoint.min(ambient).max(self.diluent.ppo2(ambient))
    }

    /// Ambient pressure at or below which the lungs hold nothing but oxygen
    /// and water vapour, so no inert gas is inspired.
    pub(crate) fn oxygen_only_below(&self) -> Bar {
        self.setpoint + Bar::WATER_VAPOUR
    }

    /// Ambient pressure at or above which the diluent alone already delivers
    /// the setpoint, so the loop is plain diluent. Out of reach for a diluent
    /// with no oxygen.
    pub(crate) fn diluent_only_above(&self) -> Bar {
        Bar(divide_by_share(self.setpoint.0, self.diluent.o2())) + Bar::WATER_VAPOUR
    }

    /// How the loop loads the tissues at `ambient`, as an open-circuit
    /// equivalent: a pressure to take off the ambient pressure, and the gas to
    /// breathe at what is left.
    ///
    /// With the controller holding the setpoint, the lungs hold water vapour,
    /// the setpoint's worth of oxygen, and inert gas making up the rest in the
    /// diluent's ratio: `(ambient - water vapour - setpoint)`. That is the
    /// tissue equations' open-circuit form for an oxygen-free mix breathed at
    /// `ambient - setpoint`, and it is linear in ambient pressure, which is
    /// what lets a depth change on the loop be integrated exactly. Outside the
    /// band where the setpoint can be held the loop is pure oxygen or plain
    /// diluent, and the three pieces meet without a step.
    pub(crate) fn drive_at(&self, ambient: Bar) -> (Bar, Gas) {
        if self.diluent.inert() == Fraction::ZERO || ambient <= self.oxygen_only_below() {
            return (Bar::ZERO, Gas::OXYGEN);
        }
        if ambient >= self.diluent_only_above() {
            return (Bar::ZERO, self.diluent);
        }
        let gas = Gas::new_unchecked(Fraction::ZERO, self.helium_share());
        (self.setpoint, gas)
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
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `ambient` is not positive or is above [`Bar::MAX`].
    pub fn can_hold_setpoint(&self, ambient: Bar) -> Result<bool, crate::Error> {
        crate::error::pressure(ambient, Field::AmbientPressure)?;
        // The diluent's oxygen fraction is held to one step in 2^31, so its
        // pressure at the exact limit may come out that much over.
        let slack = Bar(ambient.0 >> 31);
        Ok(self.setpoint <= ambient && self.diluent.ppo2(ambient) <= self.setpoint + slack)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn loop_gas_falls_back_to_the_diluent_without_ambient_pressure() {
        // `loop_gas` rejects these before they get here; the internal fallback
        // keeps a non-positive pressure from producing a nonsense mix.
        let ccr = Rebreather {
            setpoint: Bar::from_millibar(1300),
            diluent: Gas::AIR,
        };
        assert_eq!(ccr.loop_gas_internal(Bar::ZERO), Gas::AIR);
        assert_eq!(ccr.loop_gas_internal(Bar::from_millibar(-1000)), Gas::AIR);
    }
}
