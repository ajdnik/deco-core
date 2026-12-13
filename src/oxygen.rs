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
/// table runs out and this returns the 1.6 figure, which understates the risk:
/// past that point tolerance falls off steeply and unpredictably, and no
/// published table is willing to name a number. The CNS clock does not use
/// that figure there; see [`cns_clock_limit_minutes`].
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

/// NOAA limits on total exposure in any 24 hours: `(ppO2 in bar, minutes)`.
///
/// The second column of the same NOAA table as [`CNS_LIMITS`]. From 1.0 bar
/// down the two columns are the same.
const DAILY_LIMITS: [(f64, f64); 11] = [
    (0.6, 720.0),
    (0.7, 570.0),
    (0.8, 450.0),
    (0.9, 360.0),
    (1.0, 300.0),
    (1.1, 270.0),
    (1.2, 240.0),
    (1.3, 210.0),
    (1.4, 180.0),
    (1.5, 180.0),
    (1.6, 150.0),
];

/// Maximum total exposure in any 24 hours at a given ppO2, interpolated
/// between the NOAA table entries.
///
/// The NOAA oxygen table gives two limits for each partial pressure: the
/// longest single exposure, which is [`cns_limit_minutes`] and what the CNS
/// clock is charged against, and the most in total across a day's dives, which
/// is this. Above 1.0 bar the day's limit is longer than the single one; a
/// diver who has used up a single exposure may dive again after a break, up to
/// the day's total.
///
/// | ppO2 (bar) | 0.6 | 0.7 | 0.8 | 0.9 | 1.0 | 1.1 | 1.2 | 1.3 | 1.4 | 1.5 | 1.6 |
/// |---|---|---|---|---|---|---|---|---|---|---|---|
/// | Single (min) | 720 | 570 | 450 | 360 | 300 | 240 | 210 | 180 | 150 | 120 | 45 |
/// | Daily (min) | 720 | 570 | 450 | 360 | 300 | 270 | 240 | 210 | 180 | 180 | 150 |
///
/// The table is Table 15-1 of the NOAA Diving Manual (1991), as reproduced in
/// R. W. Hamilton, "Tolerating oxygen exposure", *SPUMS Journal* 27(1), 1997.
///
/// Returns `None` below 0.5 bar, where no limit applies. Above 1.6 bar the
/// table runs out and this returns the 1.6 figure, which understates the risk
/// just as [`cns_limit_minutes`] does there. The model does not track time
/// against this limit; it is here to plan a day against.
///
/// ```
/// use deco_core::{Bar, Minutes, cns_daily_limit_minutes, cns_limit_minutes};
///
/// let oxygen_at_six_metres = Bar::new(1.6);
/// assert_eq!(cns_limit_minutes(oxygen_at_six_metres), Some(Minutes::new(45.0)));
/// assert_eq!(cns_daily_limit_minutes(oxygen_at_six_metres), Some(Minutes::new(150.0)));
/// assert_eq!(cns_daily_limit_minutes(Bar::new(0.4)), None);
/// ```
#[must_use]
pub fn cns_daily_limit_minutes(ppo2: Bar) -> Option<Minutes> {
    // The same lookup as `cns_limit_minutes`, on the other column. The two are
    // written out separately on purpose. `cns_limit_minutes` is what the Kani
    // harnesses prove, and its slowest one has been close to its time limit;
    // routing both through a shared function over a table reference left that
    // code no longer the code proved, and measured about a third slower.
    let p = ppo2.get();
    if !p.is_finite() || p < CNS_FLOOR {
        return None;
    }

    let &first = DAILY_LIMITS.first()?;
    if p <= first.0 {
        return Some(Minutes::new(first.1));
    }

    let mut previous = first;
    for &(limit_p, limit_min) in DAILY_LIMITS.iter().skip(1) {
        if p <= limit_p {
            // Entries are a tenth of a bar apart, so the span is never zero,
            // and the loop only reaches here with previous.0 < p <= limit_p.
            let t = (p - previous.0) / (limit_p - previous.0);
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

/// REPEX limits on whole-body oxygen exposure: the most oxygen tolerance
/// units a mission of one to fifteen days should total.
const REPEX_TOTAL_OTU: [f64; 15] = [
    850.0, 1400.0, 1860.0, 2100.0, 2300.0, 2520.0, 2660.0, 2800.0, 2970.0, 3100.0, 3300.0, 3600.0,
    3900.0, 4200.0, 4500.0,
];

/// What each day past the fifteenth adds to the REPEX limit.
const REPEX_DAILY_OTU: f64 = 300.0;

/// The REPEX limit on total oxygen tolerance units for an exposure lasting
/// `days` days.
///
/// A diver who has not been exposed recently tolerates more on the first
/// days than later ones, so the limit is on the total for the whole period,
/// not on each day: 850 units for one day, 1400 for two, and 3100 for ten. It
/// levels out at 300 units a day, which is what each day from the eleventh
/// adds.
///
/// | Days | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
/// |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
/// | Total OTU | 850 | 1400 | 1860 | 2100 | 2300 | 2520 | 2660 | 2800 | 2970 | 3100 | 3300 | 3600 | 3900 | 4200 | 4500 |
///
/// The figures are Table 1 of R. W. Hamilton, "Tolerating oxygen exposure",
/// *SPUMS Journal* 27(1), 1997, which restates the Repex report (Hamilton,
/// Kenyon, Peterson, Butler and Beers, NOAA Technical Report 88-1A, 1988).
/// They are empirical, from operational exposures, and Hamilton describes
/// them as an upper limit. Past fifteen days this continues at 300 a day.
///
/// Returns `None` for zero days.
///
/// ```
/// use deco_core::repex_otu_limit;
///
/// assert_eq!(repex_otu_limit(1), Some(850.0));
/// assert_eq!(repex_otu_limit(10), Some(3100.0));
/// assert_eq!(repex_otu_limit(20), Some(4500.0 + 5.0 * 300.0));
/// assert_eq!(repex_otu_limit(0), None);
/// ```
#[must_use]
pub fn repex_otu_limit(days: u32) -> Option<f64> {
    let index = usize::try_from(days.checked_sub(1)?).ok()?;
    if let Some(&total) = REPEX_TOTAL_OTU.get(index) {
        return Some(total);
    }
    let last = REPEX_TOTAL_OTU.last().copied()?;
    let beyond = index.saturating_sub(REPEX_TOTAL_OTU.len().saturating_sub(1));
    debug_assert!(beyond > 0, "days inside the table returned above");
    // Exact: day counts are far below the range where f64 loses integers.
    Some(last + REPEX_DAILY_OTU * f64::from(u32::try_from(beyond).ok()?))
}

/// Shortest limit the CNS clock is run against, one second.
///
/// The extrapolation past the table reaches it at about 2.4 bar. Beyond that
/// the clock fills in a second, which is as much as the number can say, and
/// stays finite however absurd the pressure.
const CNS_SHORTEST_LIMIT_MINUTES: f64 = 1.0 / 60.0;

/// The single-exposure limit the CNS clock is run against at a given ppO2.
///
/// Up to 1.6 bar this is the NOAA table, as [`cns_limit_minutes`]. The table
/// stops there, and running the clock at the 1.6 bar rate for any higher
/// pressure understates the exposure badly, since tolerance falls off fast.
/// Past the table this continues its last segment, 120 minutes at 1.5 bar and
/// 45 at 1.6, in the way that segment is usually fitted: as a straight line
/// in the logarithm of the limit. Each further 0.1 bar cuts the limit to
/// 45/120 of what it was.
///
/// | ppO2 (bar) | 1.6 | 1.7 | 1.8 | 1.9 | 2.0 |
/// |---|---|---|---|---|---|
/// | Limit (min) | 45 | 16.9 | 6.3 | 2.4 | 0.9 |
///
/// This is an extrapolation, not data. No published table names limits above
/// 1.6 bar, and nobody should plan to be there. Its purpose is that a clock
/// which has been there says so.
///
/// ```
/// use deco_core::{Bar, Minutes, cns_clock_limit_minutes, cns_limit_minutes};
///
/// // Inside the table the two agree.
/// assert_eq!(cns_clock_limit_minutes(Bar::new(1.4)), cns_limit_minutes(Bar::new(1.4)));
/// assert_eq!(cns_clock_limit_minutes(Bar::new(1.6)), Some(Minutes::new(45.0)));
/// assert_eq!(cns_clock_limit_minutes(Bar::new(0.4)), None);
///
/// // Past it the clock's limit keeps falling; the table's does not.
/// let at_1_7 = cns_clock_limit_minutes(Bar::new(1.7)).unwrap();
/// assert!((at_1_7.get() - 45.0 * 45.0 / 120.0).abs() < 1e-9);
/// assert_eq!(cns_limit_minutes(Bar::new(1.7)), Some(Minutes::new(45.0)));
/// ```
#[must_use]
pub fn cns_clock_limit_minutes(ppo2: Bar) -> Option<Minutes> {
    let table = cns_limit_minutes(ppo2)?;
    let mut nodes = CNS_LIMITS.iter().rev();
    let (&(last_p, last_limit), &(previous_p, previous_limit)) = (nodes.next()?, nodes.next()?);
    let beyond = ppo2.get() - last_p;
    if !crate::math::is_positive(beyond) {
        return Some(table);
    }
    let steps = beyond / (last_p - previous_p);
    let limit = last_limit * powf(last_limit / previous_limit, steps);
    debug_assert!(
        crate::math::not_above(limit, last_limit) && crate::math::not_below(limit, 0.0),
        "past the table the limit only falls"
    );
    // NaN cannot arise from a finite pressure; if it did, take the shortest.
    let floored = if limit > CNS_SHORTEST_LIMIT_MINUTES {
        limit
    } else {
        CNS_SHORTEST_LIMIT_MINUTES
    };
    Some(Minutes::new(floored))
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
    /// The REPEX limits allow 850 on a single day, 1400 over two and 3100
    /// over ten. See [`repex_otu_limit`].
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

        if let Some(limit) = cns_clock_limit_minutes(ppo2) {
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

    /// Charge or recover over `duration` at a given oxygen partial pressure,
    /// whichever applies: above 0.5 bar both clocks are charged, and at or
    /// below it the CNS clock recovers. What the model does for every stretch
    /// of a dive and every surface interval.
    pub(crate) fn expose_unchecked(&mut self, ppo2: Bar, duration: Minutes) {
        self.accumulate_unchecked(ppo2, duration);
        // The clock recovers only while it is not being charged.
        if ppo2.get() <= CNS_FLOOR {
            self.decay_cns_unchecked(duration);
        }
    }

    /// Start the OTU count again from zero.
    ///
    /// OTU is a daily budget, and the count here only ever grows. Call this
    /// at the start of a new day of diving, having noted the day's total if a
    /// multi-day limit is being tracked. The CNS clock is not touched.
    #[inline]
    pub fn reset_otu(&mut self) {
        self.otu = 0.0;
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
