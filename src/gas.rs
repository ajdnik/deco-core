//! Breathing gas mixtures.

use crate::Environment;
use crate::error::GasError;
use crate::units::{Bar, Meters};

/// A breathing gas, described the way divers label cylinders: by its oxygen and
/// helium fractions, with nitrogen making up the remainder.
///
/// `Gas::trimix(0.21, 0.35)` is the mix a diver would call "21/35".
///
/// Fractions are fractions, not percentages: `Gas::nitrox(32.0)` is rejected.
///
/// ```
/// use deco_core::{Gas, GasError};
///
/// let ean32 = Gas::nitrox(0.32)?;
/// let tx2135 = Gas::trimix(0.21, 0.35)?;
///
/// assert_eq!(ean32.he(), 0.0);
/// assert!((tx2135.n2() - 0.44).abs() < 1e-12);
/// assert_eq!(Gas::nitrox(32.0), Err(GasError::ImpossibleMix));
/// # Ok::<(), GasError>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawGas"))]
pub struct Gas {
    o2: f64,
    he: f64,
}

impl Gas {
    /// Air. The nitrogen fraction comes out as 0.79 rather than the true
    /// 0.7808, because diving convention lumps argon and the other trace gases
    /// in with nitrogen and models the result as a single inert gas.
    pub const AIR: Gas = Gas { o2: 0.21, he: 0.0 };

    /// Pure oxygen, the usual final decompression gas.
    pub const OXYGEN: Gas = Gas { o2: 1.0, he: 0.0 };

    /// EAN50, a common decompression mix.
    pub const EAN50: Gas = Gas { o2: 0.50, he: 0.0 };

    /// A mix with the given oxygen and helium fractions.
    ///
    /// # Errors
    ///
    /// [`GasError::NotFinite`](crate::GasError::NotFinite) for a NaN or infinite fraction;
    /// [`GasError::ImpossibleMix`](crate::GasError::ImpossibleMix) for a negative fraction or fractions summing
    /// above 1.0.
    pub fn new(o2: f64, he: f64) -> Result<Self, GasError> {
        if !o2.is_finite() || !he.is_finite() {
            return Err(GasError::NotFinite);
        }
        if o2 < 0.0 || he < 0.0 || o2 + he > 1.0 {
            return Err(GasError::ImpossibleMix);
        }
        Ok(Gas { o2, he })
    }

    /// Nitrox: oxygen and nitrogen, no helium.
    ///
    /// # Errors
    ///
    /// As [`Gas::new`].
    pub fn nitrox(o2: f64) -> Result<Self, GasError> {
        Self::new(o2, 0.0)
    }

    /// Trimix, named the way a diver would say it: oxygen first, helium second.
    ///
    /// # Errors
    ///
    /// As [`Gas::new`].
    pub fn trimix(o2: f64, he: f64) -> Result<Self, GasError> {
        Self::new(o2, he)
    }

    /// Build a mix without validating it. Intended for `const` contexts where
    /// the fractions are literals you have already checked.
    ///
    /// Passing fractions that sum above 1.0 yields a negative nitrogen
    /// fraction, which will produce meaningless tissue loading rather than any
    /// kind of error.
    pub(crate) const fn new_unchecked(o2: f64, he: f64) -> Self {
        Gas { o2, he }
    }

    /// Oxygen fraction.
    #[inline]
    #[must_use]
    pub const fn o2(self) -> f64 {
        self.o2
    }

    /// Helium fraction.
    #[inline]
    #[must_use]
    pub const fn he(self) -> f64 {
        self.he
    }

    /// Nitrogen fraction, whatever is left over.
    #[inline]
    #[must_use]
    pub fn n2(self) -> f64 {
        1.0 - (self.o2 + self.he)
    }

    /// Total inert gas fraction, nitrogen plus helium.
    #[inline]
    #[must_use]
    pub fn inert(self) -> f64 {
        self.n2() + self.he
    }

    /// Partial pressure of oxygen at a given ambient pressure.
    ///
    /// Note this uses ambient pressure directly rather than subtracting water
    /// vapour, which is the convention every oxygen exposure limit is quoted
    /// against.
    #[inline]
    #[must_use]
    pub fn ppo2(self, ambient: Bar) -> Bar {
        Bar::new(self.o2 * ambient.get())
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
    /// is also the conventional 10.0. Pass a physically derived seawater
    /// density and the answer is 5.94 m, which is correct and inconvenient in
    /// equal measure. See the `tolerance` argument to
    /// [`Gas::is_within_mod`] for how gas selection copes.
    ///
    /// Returns `None` for a mix with no oxygen in it.
    ///
    /// ```
    /// use deco_core::{Gas, MAX_PPO2_DECO, MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR};
    ///
    /// let working = Gas::EAN50.max_operating_depth(MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR);
    /// let deco = Gas::EAN50.max_operating_depth(MAX_PPO2_DECO, SALT_WATER_M_PER_BAR);
    ///
    /// // 18 m while working, 22 m while resting at a stop.
    /// assert!(working.is_some_and(|depth| (depth.get() - 18.0).abs() < 1e-9));
    /// assert!(deco.is_some_and(|depth| (depth.get() - 22.0).abs() < 1e-9));
    /// ```
    #[must_use]
    pub fn max_operating_depth(self, max_ppo2: Bar, meters_per_bar: f64) -> Option<Meters> {
        if self.o2 <= 0.0 {
            return None;
        }
        let ambient = max_ppo2.get() / self.o2;
        Some(Meters::new((ambient - 1.0) * meters_per_bar).non_negative())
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
        meters_per_bar: f64,
        tolerance: Meters,
    ) -> bool {
        match self.max_operating_depth(max_ppo2, meters_per_bar) {
            // The 1e-9 additionally covers float representation of limits that
            // are exact in decimal.
            Some(mod_depth) => depth.get() <= mod_depth.get() + tolerance.get() + 1e-9,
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
/// let pick = |depth: f64| {
///     richest_gas_within_mod(&gases, Meters::new(depth), MAX_PPO2_DECO, Meters::new(0.3), &env)
/// };
///
/// assert_eq!(pick(30.0), Some(Gas::AIR));
/// assert_eq!(pick(21.0), Some(Gas::EAN50));
/// assert_eq!(pick(6.0), Some(Gas::OXYGEN));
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
    o2: f64,
    he: f64,
}
#[cfg(feature = "serde")]
impl TryFrom<RawGas> for Gas {
    type Error = crate::Error;
    fn try_from(raw: RawGas) -> Result<Self, Self::Error> {
        Self::new(raw.o2, raw.he).map_err(crate::Error::Gas)
    }
}
