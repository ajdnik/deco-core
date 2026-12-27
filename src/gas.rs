//! Breathing gas mixtures.

use crate::Environment;
use crate::environment::{water_depth, water_pressure};
use crate::error::GasError;
use crate::fixed::{divide_by_share, mul_shift, portion, share};
use crate::units::{BITS, Bar, Fraction, Liters, Meters, Minutes};

/// The surface pressure depths of a gas are reckoned against, by convention.
const FLAT_SURFACE: Bar = Bar::from_millibar(1000);

/// Densities of the pure gases at 1 bar and 0 °C, in units of 0.1 g/m³, from
/// BS 8547.
const OXYGEN_DENSITY: u64 = 14_102;
const NITROGEN_DENSITY: u64 = 12_346;
const HELIUM_DENSITY: u64 = 1764;

/// Which gases dull a diver, for a narcotic depth.
///
/// Helium does not. Nitrogen does, and authorities disagree about oxygen, so
/// the crate asks and does not choose.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub enum Narcotic {
    /// Nitrogen alone, as BSAC and BS 8547 reckon it. A mix is compared with
    /// the nitrogen in air.
    Nitrogen,
    /// Nitrogen and oxygen alike, as the NOAA diving manual and GUE reckon it.
    NitrogenAndOxygen,
}

/// A breathing gas, described the way divers label cylinders: by its oxygen and
/// helium fractions, with nitrogen making up the remainder.
///
/// `Gas::from_percent(21, 35)` is the mix a diver would call "21/35".
///
/// ```
/// use deco_core::{Fraction, Gas, GasError};
///
/// let ean32 = Gas::from_percent(32, 0)?;
/// let tx2135 = Gas::from_percent(21, 35)?;
///
/// assert_eq!(ean32.he(), Fraction::ZERO);
/// assert_eq!(tx2135.n2().as_ppm(), 440_000);
/// assert_eq!(Gas::from_percent(60, 50), Err(GasError::ImpossibleMix));
///
/// // An analyser reads to a tenth of a percent.
/// let analysed = Gas::new(Fraction::from_permille(318), Fraction::ZERO)?;
/// assert!(analysed.o2() < ean32.o2());
/// # Ok::<(), GasError>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawGas"))]
pub struct Gas {
    o2: Fraction,
    he: Fraction,
}

impl Gas {
    /// Air. The nitrogen fraction comes out as 0.79 rather than the true
    /// 0.7808, because diving convention lumps argon and the other trace gases
    /// in with nitrogen and models the result as a single inert gas.
    pub const AIR: Gas = Gas {
        o2: Fraction::from_percent(21),
        he: Fraction::ZERO,
    };

    /// Pure oxygen, the usual final decompression gas.
    pub const OXYGEN: Gas = Gas {
        o2: Fraction::ONE,
        he: Fraction::ZERO,
    };

    /// EAN50, a common decompression mix.
    pub const EAN50: Gas = Gas {
        o2: Fraction::from_percent(50),
        he: Fraction::ZERO,
    };

    /// A mix with the given oxygen and helium fractions.
    ///
    /// Two shares that make up the whole may add up to one step of
    /// [`Fraction`] more once each is rounded. That is accepted, and the step
    /// comes off the helium.
    ///
    /// # Errors
    ///
    /// [`GasError::ImpossibleMix`](crate::GasError::ImpossibleMix) for fractions summing above one.
    pub fn new(o2: Fraction, he: Fraction) -> Result<Self, GasError> {
        let room = o2.complement();
        // Two rounded shares that add up to the whole can exceed it by a step.
        if he.to_bits() > room.to_bits().saturating_add(1) {
            return Err(GasError::ImpossibleMix);
        }
        Ok(Gas {
            o2,
            he: he.min(room),
        })
    }

    /// A mix in whole percent, named the way a diver would say it: oxygen
    /// first, helium second. Nitrox has no helium.
    ///
    /// # Errors
    ///
    /// [`GasError::ImpossibleMix`](crate::GasError::ImpossibleMix) for percentages summing above 100.
    pub fn from_percent(o2: u32, he: u32) -> Result<Self, GasError> {
        if o2.saturating_add(he) > 100 {
            return Err(GasError::ImpossibleMix);
        }
        Self::new(Fraction::from_percent(o2), Fraction::from_percent(he))
    }

    /// Build a mix without validating it, from fractions already known to sum
    /// to at most one.
    pub(crate) const fn new_unchecked(o2: Fraction, he: Fraction) -> Self {
        Gas { o2, he }
    }

    /// Oxygen fraction.
    #[inline]
    #[must_use]
    pub const fn o2(self) -> Fraction {
        self.o2
    }

    /// Helium fraction.
    #[inline]
    #[must_use]
    pub const fn he(self) -> Fraction {
        self.he
    }

    /// Nitrogen fraction, whatever is left over.
    #[inline]
    #[must_use]
    pub fn n2(self) -> Fraction {
        let inert = self.inert().to_bits();
        Fraction::from_bits(inert.saturating_sub(self.he.to_bits()))
    }

    /// Total inert gas fraction, nitrogen plus helium.
    #[inline]
    #[must_use]
    pub fn inert(self) -> Fraction {
        self.o2.complement()
    }

    /// Partial pressure of oxygen at a given ambient pressure.
    ///
    /// Note this uses ambient pressure directly rather than subtracting water
    /// vapour, which is the convention every oxygen exposure limit is quoted
    /// against.
    #[inline]
    #[must_use]
    pub fn ppo2(self, ambient: Bar) -> Bar {
        Bar(portion(ambient.0, self.o2))
    }

    /// Maximum operating depth: the depth at which this mix reaches
    /// `max_ppo2`.
    ///
    /// MOD is conventionally reckoned against a flat 1 bar surface pressure
    /// rather than the true atmospheric pressure of the dive site, which is why
    /// this takes no [`Environment`]. Every agency's published table bakes that
    /// convention in.
    ///
    /// It only gets you exactly 6 m for oxygen at 1.6 bar if `meters_per_bar`
    /// is also the conventional 10 m. Pass a physically derived seawater
    /// density and the answer is 5.94 m, which is correct and inconvenient in
    /// equal measure. See the `tolerance` argument to
    /// [`Gas::is_within_mod`] for how gas selection copes.
    ///
    /// Returns `None` for a mix with no oxygen in it.
    ///
    /// ```
    /// use deco_core::{Gas, MAX_PPO2_DECO, MAX_PPO2_WORKING, Meters, SALT_WATER_M_PER_BAR};
    ///
    /// let working = Gas::EAN50.max_operating_depth(MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR);
    /// let deco = Gas::EAN50.max_operating_depth(MAX_PPO2_DECO, SALT_WATER_M_PER_BAR);
    ///
    /// // 18 m while working, 22 m while resting at a stop.
    /// assert!(working.is_some_and(|depth| depth == Meters::new(18)));
    /// assert!(deco.is_some_and(|depth| depth == Meters::new(22)));
    /// ```
    #[must_use]
    pub fn max_operating_depth(self, max_ppo2: Bar, meters_per_bar: Meters) -> Option<Meters> {
        if self.o2 == Fraction::ZERO {
            return None;
        }
        let ambient = Bar(divide_by_share(max_ppo2.0, self.o2));
        Some(water_depth(ambient - FLAT_SURFACE, meters_per_bar, false).non_negative())
    }

    /// Whether this mix meets the conventional upper MOD limit.
    /// This does not establish breathability or check minimum oxygen pressure.
    ///
    /// Judged against [`Gas::max_operating_depth`], so against the flat 1 bar
    /// convention rather than the true ambient pressure of the site. For the
    /// *actual* oxygen partial pressure a diver is exposed to, which is what
    /// the CNS and OTU clocks are charged against, use [`Gas::ppo2`] with a
    /// real ambient pressure.
    ///
    /// `tolerance` permits a switch a little past the computed limit. It is
    /// not sloppiness, it is how the 6 m oxygen stop survives contact with
    /// reality: with a physically derived seawater density oxygen's MOD lands
    /// at 5.94 m, so an exact comparison pushes the last stop to 3 m and adds
    /// a great deal of decompression. Subsurface solves the same problem by
    /// rounding switch depths up from 0.9 of a stop increment. Pass
    /// [`Meters::ZERO`] for a strict comparison.
    #[must_use]
    pub fn is_within_mod(
        self,
        depth: Meters,
        max_ppo2: Bar,
        meters_per_bar: Meters,
        tolerance: Meters,
    ) -> bool {
        match self.max_operating_depth(max_ppo2, meters_per_bar) {
            Some(mod_depth) => depth <= mod_depth + tolerance,
            // No oxygen at all, so no oxygen toxicity limit. Such a mix is
            // hypoxic and unbreathable for other reasons this crate does not
            // model.
            None => true,
        }
    }

    /// Density at an ambient pressure, in g/m³. A thousand is 1 g/L.
    ///
    /// Dense gas is hard work to breathe, and a diver who cannot keep up
    /// retains carbon dioxide. Anthony and Mitchell (2016) recommend staying
    /// under 5.2 g/L and never going above 6.2 g/L, whatever the oxygen and
    /// narcotic depth allow.
    ///
    /// The figure is for dry gas at 0 °C, as those limits and the published
    /// tables are. The densities of the pure gases are those of BS 8547.
    ///
    /// ```
    /// use deco_core::{Environment, Gas, Meters};
    ///
    /// let ambient = Environment::SEA_LEVEL_SALT.ambient_at(Meters::new(45));
    /// assert_eq!(Gas::AIR.density(ambient), 7010);
    ///
    /// let trimix = Gas::from_percent(21, 35)?;
    /// assert_eq!(trimix.density(ambient), 4968);
    /// # Ok::<(), deco_core::GasError>(())
    /// ```
    ///
    /// Zero for a pressure below zero. Saturates far beyond [`Bar::MAX`].
    #[must_use]
    pub fn density(self, ambient: Bar) -> u32 {
        // Tenths of a g/m³ per bar, in steps of 2^-31. Below 2^45.
        let part = |share: Fraction, density: u64| u64::from(share.to_bits()).wrapping_mul(density);
        let per_bar = part(self.o2, OXYGEN_DENSITY)
            .wrapping_add(part(self.n2(), NITROGEN_DENSITY))
            .wrapping_add(part(self.he, HELIUM_DENSITY));
        debug_assert!(per_bar < 1 << 45, "no mix is denser than oxygen");
        let steps = mul_shift(ambient.0.max(0).unsigned_abs(), per_bar, BITS);
        let tenths = steps.saturating_add(5 << 31) >> 31;
        u32::try_from(tenths / 10).unwrap_or(u32::MAX)
    }

    /// Equivalent narcotic depth: the depth at which air would be as narcotic
    /// as this mix is at `depth`.
    ///
    /// Reckoned against a flat 1 bar surface like
    /// [`Gas::max_operating_depth`], which is how the published tables have
    /// it. Zero for a mix less narcotic than air at the surface.
    ///
    /// ```
    /// use deco_core::{Gas, Meters, Narcotic, SALT_WATER_M_PER_BAR};
    ///
    /// let trimix = Gas::from_percent(20, 40)?;
    /// let end = |narcotic| {
    ///     trimix.equivalent_narcotic_depth(Meters::new(60), narcotic, SALT_WATER_M_PER_BAR)
    /// };
    /// // The textbook sum: (60 + 10) * (1 - 0.4) - 10.
    /// assert_eq!(end(Narcotic::NitrogenAndOxygen).as_mm(), 32_000);
    /// // 70 * 0.40 / 0.79 - 10.
    /// assert_eq!(end(Narcotic::Nitrogen).as_mm(), 25_443);
    /// # Ok::<(), deco_core::GasError>(())
    /// ```
    #[must_use]
    pub fn equivalent_narcotic_depth(
        self,
        depth: Meters,
        narcotic: Narcotic,
        meters_per_bar: Meters,
    ) -> Meters {
        let ambient = FLAT_SURFACE + water_pressure(depth, meters_per_bar);
        let on_air = match narcotic {
            Narcotic::Nitrogen => divide_by_share(portion(ambient.0, self.n2()), Gas::AIR.n2()),
            Narcotic::NitrogenAndOxygen => portion(ambient.0, self.he.complement()),
        };
        water_depth(Bar(on_air) - FLAT_SURFACE, meters_per_bar, false).non_negative()
    }

    /// The mix for a depth with the most oxygen `max_ppo2` allows, and the
    /// least helium that keeps the equivalent narcotic depth to
    /// `narcotic_depth`.
    ///
    /// If oxygen counts as narcotic, there may be less of it than `max_ppo2`
    /// allows. Both limits are reckoned as [`Gas::max_operating_depth`] and
    /// [`Gas::equivalent_narcotic_depth`] do, and the mix is within both.
    ///
    /// The fractions are exact, not ones a blender would fill. When rounding,
    /// round the oxygen down and the helium up. The mix says nothing of
    /// [density](Gas::density), and one for a deep dive has too little oxygen
    /// to breathe at the surface: see [`MIN_PPO2`](crate::MIN_PPO2).
    ///
    /// Returns `None` for a depth above the surface, or for an oxygen limit or
    /// a `meters_per_bar` that is not positive.
    ///
    /// ```
    /// use deco_core::{Gas, MAX_PPO2_WORKING, Meters, Narcotic, SALT_WATER_M_PER_BAR};
    ///
    /// let mix = Gas::best_mix(
    ///     Meters::new(60),
    ///     MAX_PPO2_WORKING,
    ///     Meters::new(30),
    ///     Narcotic::NitrogenAndOxygen,
    ///     SALT_WATER_M_PER_BAR,
    /// );
    /// let mix = mix.expect("a depth and limits that make sense");
    /// assert_eq!((mix.o2().as_percent(), mix.he().as_percent()), (20, 43));
    /// ```
    #[must_use]
    pub fn best_mix(
        depth: Meters,
        max_ppo2: Bar,
        narcotic_depth: Meters,
        narcotic: Narcotic,
        meters_per_bar: Meters,
    ) -> Option<Self> {
        if depth.min(narcotic_depth) < Meters::ZERO
            || max_ppo2 <= Bar::ZERO
            || meters_per_bar <= Meters::ZERO
        {
            return None;
        }
        let ambient = FLAT_SURFACE + water_pressure(depth, meters_per_bar);
        let on_air = FLAT_SURFACE + water_pressure(narcotic_depth, meters_per_bar);
        let o2 = share_within(max_ppo2, ambient);
        // Everything but the helium.
        let rest = match narcotic {
            Narcotic::Nitrogen => {
                let n2 = share_within(Bar(portion(on_air.0, Gas::AIR.n2())), ambient);
                Fraction::from_bits(o2.to_bits().saturating_add(n2.to_bits()))
            }
            Narcotic::NitrogenAndOxygen => share_within(on_air, ambient),
        };
        debug_assert!(rest <= Fraction::ONE, "a share is at most the whole");
        Some(Gas::new_unchecked(o2.min(rest), rest.complement()))
    }
}

/// The largest share of `ambient` that is no more than `limit`, or a step or
/// two less.
fn share_within(limit: Bar, ambient: Bar) -> Fraction {
    if limit >= ambient {
        return Fraction::ONE;
    }
    let part = share(
        limit.0.max(0).unsigned_abs(),
        ambient.0.max(0).unsigned_abs(),
    );
    // The quotient can be a step over.
    let steps = u32::try_from(part >> 33).unwrap_or(0);
    Fraction::from_bits(steps.saturating_sub(1))
}

/// The gas an open-circuit diver breathes in `duration` at `ambient`, in
/// litres at 1 bar.
///
/// `surface_rate` is what the diver breathes per minute at 1 bar: 15 to 20 L
/// for a relaxed diver, and far more for one who is working or frightened. For
/// a steady change of depth, use the pressure halfway.
///
/// This is an ideal gas, and says nothing of the pressure left in a cylinder:
/// a full one holds less than its size times its pressure. A plan needs a
/// reserve on top.
///
/// ```
/// use deco_core::{Bar, Liters, Minutes, gas_used};
///
/// // Twenty minutes at 45 m, at 20 L/min.
/// let used = gas_used(Liters::new(20), Bar::from_millibar(5500), Minutes::new(20));
/// assert_eq!(used, Liters::new(2200));
/// ```
///
/// Counts a rate, a pressure or a duration below zero as zero, and saturates.
#[must_use]
pub fn gas_used(surface_rate: Liters, ambient: Bar, duration: Minutes) -> Liters {
    let size = |value: i64| value.max(0).unsigned_abs();
    let per_minute = mul_shift(size(surface_rate.0), size(ambient.0), BITS);
    let used = per_minute
        .checked_mul(duration.elapsed())
        .map_or(u64::MAX, |total| total.saturating_add(30_000) / 60_000);
    Liters(i64::try_from(used).unwrap_or(i64::MAX))
}

impl Default for Gas {
    fn default() -> Self {
        Gas::AIR
    }
}

/// Pick the richest gas from `gases` that stays within `max_ppo2` at `depth`.
///
/// Selects by upper MOD only. This does not check minimum oxygen pressure
/// or establish physiological breathability.
///
/// Selection uses the same maximum operating depth convention as
/// [`Gas::is_within_mod`], so the switch depths it produces are the ones
/// divers are trained on: EAN50 from 21 m, oxygen from 6 m, under a 1.6 bar
/// limit.
///
/// Returns `None` if nothing in the set is usable at that depth.
///
/// ```
/// use deco_core::{Environment, Gas, MAX_PPO2_DECO, Meters, richest_gas_within_mod};
///
/// let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
/// let env = Environment::SEA_LEVEL_SALT;
/// let pick = |depth: i64| {
///     let (depth, tolerance) = (Meters::new(depth), Meters::from_cm(30));
///     richest_gas_within_mod(&gases, depth, MAX_PPO2_DECO, tolerance, &env)
/// };
///
/// assert_eq!(pick(30), Some(Gas::AIR));
/// assert_eq!(pick(21), Some(Gas::EAN50));
/// assert_eq!(pick(6), Some(Gas::OXYGEN));
/// ```
#[must_use]
pub fn richest_gas_within_mod(
    gases: &[Gas],
    depth: Meters,
    max_ppo2: Bar,
    tolerance: Meters,
    env: &Environment,
) -> Option<Gas> {
    let mpb = env.meters_per_bar();
    let mut best: Option<Gas> = None;
    for &gas in gases {
        if !gas.is_within_mod(depth, max_ppo2, mpb, tolerance) {
            continue;
        }
        match best {
            Some(current) if current.o2() >= gas.o2() => {}
            _ => best = Some(gas),
        }
    }
    debug_assert!(
        best.is_none_or(|choice| gases.contains(&choice)),
        "the choice comes from the caller's list"
    );
    best
}

#[cfg(feature = "serde")]
#[derive(serde::Deserialize)]
struct RawGas {
    o2: Fraction,
    he: Fraction,
}
#[cfg(feature = "serde")]
impl TryFrom<RawGas> for Gas {
    type Error = crate::Error;
    fn try_from(raw: RawGas) -> Result<Self, Self::Error> {
        Self::new(raw.o2, raw.he).map_err(crate::Error::Gas)
    }
}
