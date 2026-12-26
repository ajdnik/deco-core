//! Breathing gas mixtures.

use crate::Environment;
use crate::error::GasError;
use crate::fixed::{divide_by_share, portion};
use crate::units::{Bar, Fraction, Meters};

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
        let water = ambient - Bar::from_millibar(1000);
        Some(crate::environment::water_depth(water, meters_per_bar, false).non_negative())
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
