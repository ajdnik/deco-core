//! Oxygen exposure, which is tracked separately from inert gas and constrains
//! a dive for entirely different reasons.
//!
//! Two clocks run at once:
//!
//! - **CNS**, the acute one. Above roughly 1.6 bar of oxygen the central
//!   nervous system can seize with little warning, which underwater is usually
//!   fatal. Tracked as a percentage of the NOAA single-exposure limit.
//! - **OTU**, the cumulative one. Long exposure well below the seizure
//!   threshold irritates the lungs. Tracked as a running unit count across a
//!   whole day or trip.

use crate::error::Field;
use crate::math::powf;
use crate::units::{Bar, Minutes};

/// The conventional working limit for oxygen partial pressure, 1.4 bar.
///
/// Used for the active part of a dive, where the diver is swimming.
pub const MAX_PPO2_WORKING: Bar = Bar::new(1.4);

/// The conventional limit at a decompression stop, 1.6 bar.
///
/// Higher than the working limit because a diver at a stop is stationary and
/// resting. This is the limit gas switch depths are computed against, and it is
/// what puts pure oxygen at exactly 6 m.
pub const MAX_PPO2_DECO: Bar = Bar::new(1.6);

/// The lowest oxygen partial pressure the planner will breathe by default,
/// 0.16 bar.
///
/// Below this a diver risks losing consciousness without warning. It is what
/// keeps a hypoxic bottom mix from being planned to the surface.
pub const MIN_PPO2: Bar = Bar::new(0.16);

/// NOAA single-exposure CNS limits: `(ppO2 in bar, minutes)`.
///
/// Below 0.5 bar no CNS exposure accumulates.
// The interpolation below needs the table to exist.
const _: () = assert!(!CNS_LIMITS.is_empty(), "the CNS table needs entries");

pub(crate) const CNS_LIMITS: [(f64, f64); 11] = [
    (0.6, 720.0),
    (0.7, 570.0),
    (0.8, 450.0),
    (0.9, 360.0),
    (1.0, 300.0),
    (1.1, 240.0),
    (1.2, 210.0),
    (1.3, 180.0),
    (1.4, 150.0),
    (1.5, 120.0),
    (1.6, 45.0),
];

/// Threshold below which neither clock accumulates.
pub(crate) const CNS_FLOOR: f64 = 0.5;

/// Maximum single exposure time at a given ppO2, interpolated between the NOAA
/// table entries.
///
/// Returns `None` below 0.5 bar, where no limit applies. Above 1.6 bar the
/// table runs out and the 1.6 figure is used, which understates the risk: past
/// that point tolerance falls off steeply and unpredictably, and no published
/// table is willing to name a number.
///
/// | ppO2 (bar) | 0.6 | 0.7 | 0.8 | 0.9 | 1.0 | 1.1 | 1.2 | 1.3 | 1.4 | 1.5 | 1.6 |
/// |---|---|---|---|---|---|---|---|---|---|---|---|
/// | Limit (min) | 720 | 570 | 450 | 360 | 300 | 240 | 210 | 180 | 150 | 120 | 45 |
///
/// ```
/// use deco_core::{Bar, Minutes, cns_limit_minutes};
///
/// assert_eq!(cns_limit_minutes(Bar::new(0.4)), None);
/// assert_eq!(cns_limit_minutes(Bar::new(1.4)), Some(Minutes::new(150.0)));
/// assert_eq!(cns_limit_minutes(Bar::new(2.0)), Some(Minutes::new(45.0)));
/// ```
#[must_use]
pub fn cns_limit_minutes(ppo2: Bar) -> Option<Minutes> {
    let p = ppo2.get();
    if !p.is_finite() || p < CNS_FLOOR {
        return None;
    }

    let &first = CNS_LIMITS.first()?;
    if p <= first.0 {
        return Some(Minutes::new(first.1));
    }

    let mut previous = first;
    for &(limit_p, limit_min) in CNS_LIMITS.iter().skip(1) {
        if p <= limit_p {
            let span = limit_p - previous.0;
            let t = if span > 0.0 {
                (p - previous.0) / span
            } else {
                0.0
            };
            // The loop only reaches here with previous.0 < p <= limit_p.
            debug_assert!(
                (0.0..=1.0).contains(&t),
                "interpolation stays in the bracket"
            );
            return Some(Minutes::new(previous.1 + (limit_min - previous.1) * t));
        }
        previous = (limit_p, limit_min);
    }

    // Beyond the end of the table.
    Some(Minutes::new(previous.1))
}

/// Running oxygen exposure, both clocks.
///
/// [`DecoModel`](crate::DecoModel) owns one and charges it on every update, at
/// the true ambient pressure. It also works on its own, for example to track a
/// daily OTU budget across several dives. See the
/// [oxygen toxicity guide](crate::guide::oxygen_toxicity).
///
/// ```
/// use deco_core::{Bar, Minutes, OxygenExposure};
///
/// let mut exposure = OxygenExposure::new();
///
/// // 30 minutes at 1.4 bar: 30 of the 150 minutes NOAA allows.
/// exposure.accumulate(Bar::new(1.4), Minutes::new(30.0))?;
/// assert!((exposure.cns_percent() - 20.0).abs() < 1e-9);
///
/// // One half-time at the surface halves the CNS clock and leaves OTU alone.
/// let otu = exposure.otu();
/// exposure.decay_cns(Minutes::new(90.0))?;
/// assert!((exposure.cns_percent() - 10.0).abs() < 1e-9);
/// assert_eq!(exposure.otu(), otu);
/// # Ok::<(), deco_core::Error>(())
/// ```
///
/// Like [`crate::Tissues`] this is plain data that survives a power cycle.
#[derive(Debug, Clone, Copy, PartialEq, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawOxygenExposure"))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct OxygenExposure {
    cns_fraction: f64,
    otu: f64,
}

impl OxygenExposure {
    pub(crate) fn validate(&self) -> Result<(), crate::Error> {
        crate::error::nonnegative(self.cns_percent(), Field::CnsExposure)?;
        crate::error::nonnegative(self.otu, Field::Otu)
    }

    /// A diver with no accumulated exposure.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        OxygenExposure {
            cns_fraction: 0.0,
            otu: 0.0,
        }
    }

    /// CNS clock as a percentage. Computers alarm as this approaches 100.
    #[inline]
    #[must_use]
    pub fn cns_percent(&self) -> f64 {
        self.cns_fraction * 100.0
    }

    /// Accumulated oxygen tolerance units.
    ///
    /// The REPEX limits allow roughly 850 on a single day, dropping to about
    /// 700 per day over two days and 300 per day across a ten day trip.
    #[inline]
    #[must_use]
    pub const fn otu(&self) -> f64 {
        self.otu
    }

    /// Charge `duration` at a given oxygen partial pressure to both clocks.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative or non-finite pressure or duration;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if either clock would become invalid. On error
    /// the exposure is unchanged.
    pub fn accumulate(&mut self, ppo2: Bar, duration: Minutes) -> Result<(), crate::Error> {
        crate::error::nonnegative(ppo2.get(), Field::Ppo2)?;
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        let mut next = *self;
        next.accumulate_unchecked(ppo2, duration);
        crate::error::computed(next.validate())?;
        *self = next;
        Ok(())
    }

    pub(crate) fn accumulate_unchecked(&mut self, ppo2: Bar, duration: Minutes) {
        let t = duration.get();
        if !crate::math::is_positive(t) {
            return;
        }
        let p = ppo2.get();
        if !p.is_finite() || p <= CNS_FLOOR {
            return;
        }

        if let Some(limit) = cns_limit_minutes(ppo2) {
            let l = limit.get();
            if l > 0.0 {
                self.cns_fraction += t / l;
            }
        }

        // OTU = t * ((ppO2 - 0.5) / 0.5) ^ 0.83
        let dose = t * powf((p - CNS_FLOOR) / CNS_FLOOR, 0.83);
        debug_assert!(
            crate::math::not_below(dose, 0.0),
            "oxygen exposure never reduces OTU"
        );
        self.otu += dose;
    }

    /// Decay the CNS clock over a surface interval.
    ///
    /// Dive computers commonly use a 90 minute half-time. OTU is not decayed
    /// here: it is a daily budget, and the REPEX limits already account for
    /// recovery between days.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative or non-finite duration;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the clock would become invalid. On error
    /// the exposure is unchanged.
    pub fn decay_cns(&mut self, elapsed: Minutes) -> Result<(), crate::Error> {
        crate::error::nonnegative(elapsed.get(), Field::Duration)?;
        let mut next = *self;
        next.decay_cns_unchecked(elapsed);
        crate::error::computed(next.validate())?;
        *self = next;
        Ok(())
    }

    pub(crate) fn decay_cns_unchecked(&mut self, elapsed: Minutes) {
        let t = elapsed.get();
        if !crate::math::is_positive(t) {
            return;
        }
        self.cns_fraction *= crate::math::exp2(-t / CNS_HALF_TIME_MINUTES);
    }
}

/// Surface half-time of the CNS clock, in minutes.
pub const CNS_HALF_TIME_MINUTES: f64 = 90.0;

#[cfg(feature = "serde")]
#[derive(serde::Deserialize)]
struct RawOxygenExposure {
    cns_fraction: f64,
    otu: f64,
}
#[cfg(feature = "serde")]
impl TryFrom<RawOxygenExposure> for OxygenExposure {
    type Error = crate::Error;
    fn try_from(raw: RawOxygenExposure) -> Result<Self, Self::Error> {
        {
            let value = Self {
                cns_fraction: raw.cns_fraction,
                otu: raw.otu,
            };
            value.validate()?;
            Ok(value)
        }
    }
}

#[cfg(kani)]
impl OxygenExposure {
    pub(crate) fn same_bits(&self, other: &Self) -> bool {
        self.cns_fraction.to_bits() == other.cns_fraction.to_bits()
            && self.otu.to_bits() == other.otu.to_bits()
    }
}
