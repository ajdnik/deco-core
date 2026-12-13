//! Where the dive happens: how much atmosphere is overhead, and how heavy the
//! water is.
//!
//! Both matter. Every M-value is anchored to the surface pressure, so a dive in
//! a mountain lake is a different problem from the same profile at sea level.
//! And denser water adds a bar in fewer metres, so the same depth gauge reading
//! means a different ambient pressure in the sea than in a lake.

use crate::error::Field;
use crate::math;
use crate::units::{Bar, Meters};

/// Metres of seawater per bar. Derived from a density of about
/// 1020 kg/m³, and rounded to the 10 m every diver is taught.
pub const SALT_WATER_M_PER_BAR: f64 = 10.0;

/// Metres of fresh water per bar, from a density of 1000 kg/m³.
pub const FRESH_WATER_M_PER_BAR: f64 = 10.2;

/// Standard gravity, m/s².
const G: f64 = 9.80665;

/// Metres of a fluid needed to produce one bar, from its density in kg/m³.
///
/// `100_000 / (density * g)`. Fresh water gives 10.197, seawater at 1030 gives
/// 9.900.
#[inline]
#[must_use]
pub fn meters_per_bar_from_density(density_kg_m3: f64) -> f64 {
    100_000.0 / (density_kg_m3 * G)
}

/// Atmospheric pressure at altitude, by the standard barometric formula.
///
/// Returns 1.01325 bar at sea level and about 0.7563 bar at 2400 m, which is
/// roughly what an airliner cabin is pressurised to.
#[must_use]
pub fn atmospheric_pressure(altitude: Meters) -> Bar {
    let h = altitude.get();
    let base = 1.0 - 2.25577e-5 * h;
    if base <= 0.0 {
        // Above roughly 44 km the formula stops meaning anything.
        return Bar::new(0.0);
    }
    Bar::new(1.01325 * math::powf(base, 5.25588))
}

/// The dive site: how much atmosphere is overhead, and how heavy the water is.
///
/// Both matter. Every M-value is anchored to the surface pressure, so a dive
/// in a mountain lake is a different problem from the same profile at sea
/// level. And denser water adds a bar in fewer metres, so the same depth gauge
/// reading means a different ambient pressure in the sea than in a lake.
///
/// ```
/// use deco_core::{Bar, Environment, Meters, meters_per_bar_from_density};
///
/// // 1.01325 bar of atmosphere plus 3 bar of water.
/// let ambient = Environment::SEA_LEVEL_SALT.ambient_at(Meters::new(30.0));
/// assert!((ambient.get() - 4.01325).abs() < 1e-12);
///
/// // A lake at 2000 m.
/// let lake = Environment::fresh_at_altitude(Meters::new(2000.0))?;
/// assert!(lake.surface_pressure() < Bar::STANDARD_ATMOSPHERE);
///
/// // Seawater at a measured density, with a measured barometer reading.
/// let site = Environment::new(Bar::new(1.013), meters_per_bar_from_density(1030.0))?;
/// assert!((site.meters_per_bar() - 9.9).abs() < 0.01);
/// # Ok::<(), deco_core::Error>(())
/// ```
///
/// A model built with [`DecoModel::new`](crate::DecoModel::new) starts
/// equilibrated with the site's surface pressure. For a diver who has just
/// arrived from somewhere else, use
/// [`DecoModel::arrived_from`](crate::DecoModel::arrived_from), and to move a
/// loaded diver between sites,
/// [`DecoModel::set_environment`](crate::DecoModel::set_environment).
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawEnvironment"))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct Environment {
    surface_pressure: Bar,
    meters_per_bar: f64,
}

impl Environment {
    /// Sea level, salt water. The common case.
    pub const SEA_LEVEL_SALT: Environment = Environment {
        surface_pressure: Bar::STANDARD_ATMOSPHERE,
        meters_per_bar: SALT_WATER_M_PER_BAR,
    };

    /// Sea level, fresh water. A quarry or a lake at no meaningful altitude.
    pub const SEA_LEVEL_FRESH: Environment = Environment {
        surface_pressure: Bar::STANDARD_ATMOSPHERE,
        meters_per_bar: FRESH_WATER_M_PER_BAR,
    };

    /// An arbitrary site.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `surface_pressure` does not exceed water vapour
    /// pressure or `meters_per_bar` is not finite and positive.
    pub fn new(surface_pressure: Bar, meters_per_bar: f64) -> Result<Self, crate::Error> {
        crate::error::positive(
            surface_pressure.get() - Bar::WATER_VAPOUR.get(),
            Field::SurfacePressure,
        )?;
        crate::error::positive(meters_per_bar, Field::MetersPerBar)?;
        Ok(Environment {
            surface_pressure,
            meters_per_bar,
        })
    }

    /// A fresh water site at altitude, the mountain lake case.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if the altitude gives a surface pressure at or
    /// below water vapour pressure, or is not finite.
    pub fn fresh_at_altitude(altitude: Meters) -> Result<Self, crate::Error> {
        Self::new(atmospheric_pressure(altitude), FRESH_WATER_M_PER_BAR)
    }

    /// Surface pressure at this site.
    #[inline]
    #[must_use]
    pub const fn surface_pressure(&self) -> Bar {
        self.surface_pressure
    }

    /// Metres of this water per bar.
    #[inline]
    #[must_use]
    pub const fn meters_per_bar(&self) -> f64 {
        self.meters_per_bar
    }

    /// Absolute ambient pressure at a depth.
    #[inline]
    #[must_use]
    pub fn ambient_at(&self, depth: Meters) -> Bar {
        Bar::new(self.surface_pressure.get() + depth.get() / self.meters_per_bar)
    }

    /// The depth at which ambient pressure would equal `pressure`.
    ///
    /// Can return a negative depth, which means the pressure is lower than at
    /// this site's surface. That is meaningful: it is how far *above* the
    /// surface a diver could go, which is what flying after diving asks about.
    #[inline]
    #[must_use]
    pub fn depth_at(&self, pressure: Bar) -> Meters {
        Meters::new((pressure.get() - self.surface_pressure.get()) * self.meters_per_bar)
    }
}

impl Default for Environment {
    fn default() -> Self {
        Environment::SEA_LEVEL_SALT
    }
}

#[cfg(feature = "serde")]
#[derive(serde::Deserialize)]
struct RawEnvironment {
    surface_pressure: Bar,
    meters_per_bar: f64,
}
#[cfg(feature = "serde")]
impl TryFrom<RawEnvironment> for Environment {
    type Error = crate::Error;
    fn try_from(raw: RawEnvironment) -> Result<Self, Self::Error> {
        Self::new(raw.surface_pressure, raw.meters_per_bar)
    }
}
