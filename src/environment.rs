//! Where the dive happens: how much atmosphere is overhead, and how heavy the
//! water is.
//!
//! Both matter. Every M-value is anchored to the surface pressure, so a dive in
//! a mountain lake is a different problem from the same profile at sea level.
//! And denser water adds a bar in fewer metres, so the same depth gauge reading
//! means a different ambient pressure in the sea than in a lake.

use crate::error::Field;
use crate::fixed::{divide_wide, exp2, log2, mul_shift, scale};
use crate::fixed_tables::{ALTITUDE_EXPONENT_FRACTION, ALTITUDE_LOSS};
use crate::units::{BITS, Bar, Meters};

/// Metres of seawater per bar. Derived from a density of about
/// 1020 kg/m³, and rounded to the 10 m every diver is taught.
pub const SALT_WATER_M_PER_BAR: Meters = Meters::new(10);

/// Metres of fresh water per bar, from a density of 1000 kg/m³.
pub const FRESH_WATER_M_PER_BAR: Meters = Meters::from_cm(1020);

/// The least water per bar a site may have. Any real liquid is far above it.
const MIN_M_PER_BAR: Meters = Meters::new(1);

/// The most water per bar a site may have, which keeps every depth in range.
const MAX_M_PER_BAR: Meters = Meters::new(100);

/// Standard gravity, 9.80665 m/s², times 100 000.
const G_E5: u64 = 980_665;

/// Metres of a fluid needed to produce one bar, from its density in g/m³,
/// which is a thousandth of a kg/m³.
///
/// `100_000 / (density * g)`, with the density in kg/m³. Fresh water gives
/// 10.197, seawater at 1 030 000 gives 9.900. A density of zero gives a value
/// that [`Environment::new`] refuses.
#[must_use]
pub fn meters_per_bar_from_density(grams_per_m3: u32) -> Meters {
    // 1e5 / (g * 1e-3 * G_E5 * 1e-5), in micrometres. Below 2^52 underneath.
    let weight = u64::from(grams_per_m3).wrapping_mul(G_E5);
    let micrometers = 10_000_000_000_000_000_000_u64
        .checked_add(weight >> 1)
        .and_then(|top| top.checked_div(weight));
    Meters(micrometers.and_then(|m| i64::try_from(m).ok()).unwrap_or(0))
}

/// Atmospheric pressure at altitude, by the standard barometric formula.
///
/// Returns 1.01325 bar at sea level and about 0.7563 bar at 2400 m, which is
/// roughly what an airliner cabin is pressurised to. Altitudes may be below
/// sea level.
#[must_use]
pub fn atmospheric_pressure(altitude: Meters) -> Bar {
    // 1.01325 * (1 - 2.25577e-5 h)^5.25588
    let base = (1_i64 << 32).saturating_sub(scale(altitude.0, ALTITUDE_LOSS));
    // Above roughly 44 km the formula stops meaning anything.
    let log = u64::try_from(base).ok().and_then(log2);
    let Some(log) = log.filter(|log| *log > -(8_i64 << 56)) else {
        return Bar::ZERO;
    };
    let log = log.min(8 << 56);
    let power = log
        .saturating_mul(5)
        .saturating_add(scale(log, ALTITUDE_EXPONENT_FRACTION));
    let standard = Bar::STANDARD_ATMOSPHERE.0.unsigned_abs();
    Bar(i64::try_from(mul_shift(exp2(power), standard, 32)).unwrap_or(i64::MAX))
}

/// The depth of water that weighs `water`, rounded to nearest, or `up` to the
/// next micrometre so that the depth weighs at least that much.
pub(crate) fn water_depth(water: Bar, meters_per_bar: Meters, up: bool) -> Meters {
    let size = water.0.unsigned_abs();
    let per_bar = meters_per_bar.0.max(0).unsigned_abs();
    let nearest = i64::try_from(mul_shift(size, per_bar, BITS)).unwrap_or(i64::MAX);
    let depth = Meters(if water < Bar::ZERO {
        nearest.saturating_neg()
    } else {
        nearest
    });
    if up && water_pressure(depth, meters_per_bar) < water {
        return Meters(depth.0.saturating_add(1));
    }
    depth
}

/// The weight of `depth` of water, rounded to nearest.
pub(crate) fn water_pressure(depth: Meters, meters_per_bar: Meters) -> Bar {
    let size = depth.0.unsigned_abs();
    let per_bar = u32::try_from(meters_per_bar.0).unwrap_or(u32::MAX);
    // The quotient with one more bit, to round it.
    let doubled = divide_wide(size >> 23, size << 41, per_bar);
    let bits = i64::try_from((doubled >> 1).saturating_add(doubled & 1)).unwrap_or(i64::MAX);
    Bar(if depth < Meters::ZERO {
        bits.saturating_neg()
    } else {
        bits
    })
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
/// let ambient = Environment::SEA_LEVEL_SALT.ambient_at(Meters::new(30));
/// assert_eq!(ambient.as_microbar(), 4_013_250);
///
/// // A lake at 2000 m.
/// let lake = Environment::fresh_at_altitude(Meters::new(2000))?;
/// assert!(lake.surface_pressure() < Bar::STANDARD_ATMOSPHERE);
///
/// // Seawater at a measured density, with a measured barometer reading.
/// let site = Environment::new(Bar::from_millibar(1013), meters_per_bar_from_density(1_030_000))?;
/// assert_eq!(site.meters_per_bar().as_mm(), 9900);
/// # Ok::<(), deco_core::Error>(())
/// ```
///
/// A model built with [`DecoModel::new`](crate::DecoModel::new) starts
/// equilibrated with the site's surface pressure. For a diver who has just
/// arrived from somewhere else, use
/// [`DecoModel::arrived_from`](crate::DecoModel::arrived_from), and to move a
/// loaded diver between sites,
/// [`DecoModel::set_environment`](crate::DecoModel::set_environment).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawEnvironment"))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct Environment {
    surface_pressure: Bar,
    meters_per_bar: Meters,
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
    /// pressure or is above [`Bar::MAX`], or `meters_per_bar` is not between 1
    /// and 100 m.
    pub fn new(surface_pressure: Bar, meters_per_bar: Meters) -> Result<Self, crate::Error> {
        crate::error::pressure(surface_pressure, Field::SurfacePressure)?;
        if surface_pressure <= Bar::WATER_VAPOUR {
            return Err(crate::Error::InvalidInput(Field::SurfacePressure));
        }
        if meters_per_bar < MIN_M_PER_BAR || meters_per_bar > MAX_M_PER_BAR {
            return Err(crate::Error::InvalidInput(Field::MetersPerBar));
        }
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
    /// below water vapour pressure.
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
    pub const fn meters_per_bar(&self) -> Meters {
        self.meters_per_bar
    }

    /// Absolute ambient pressure at a depth.
    #[inline]
    #[must_use]
    pub fn ambient_at(&self, depth: Meters) -> Bar {
        self.surface_pressure + water_pressure(depth, self.meters_per_bar)
    }

    /// The depth at which ambient pressure would equal `pressure`.
    ///
    /// Can return a negative depth, which means the pressure is lower than at
    /// this site's surface. That is meaningful: it is how far *above* the
    /// surface a diver could go, which is what flying after diving asks about.
    #[inline]
    #[must_use]
    pub fn depth_at(&self, pressure: Bar) -> Meters {
        water_depth(pressure - self.surface_pressure, self.meters_per_bar, false)
    }
}

impl Environment {
    /// [`Environment::depth_at`] rounded towards the deeper side and clamped
    /// at the surface, for a ceiling.
    pub(crate) fn ceiling_at(&self, pressure: Bar) -> Meters {
        let water = (pressure - self.surface_pressure).non_negative();
        water_depth(water, self.meters_per_bar, true)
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
    meters_per_bar: Meters,
}
#[cfg(feature = "serde")]
impl TryFrom<RawEnvironment> for Environment {
    type Error = crate::Error;
    fn try_from(raw: RawEnvironment) -> Result<Self, Self::Error> {
        Self::new(raw.surface_pressure, raw.meters_per_bar)
    }
}
