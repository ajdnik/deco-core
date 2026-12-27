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
use crate::fixed::{self, HalfTime, exp2, log2, mul_shift, mul_wide, quotient, scale, share};
use crate::fixed_tables::{CNS_FALL_FRACTION, OTU_EXPONENT};
use crate::units::{Bar, Minutes, Scalar};

/// The conventional working limit for oxygen partial pressure, 1.4 bar.
///
/// Used for the active part of a dive, where the diver is swimming.
pub const MAX_PPO2_WORKING: Bar = Bar::from_millibar(1400);

/// The conventional limit at a decompression stop, 1.6 bar.
///
/// Higher than the working limit because a diver at a stop is stationary and
/// resting. This is the limit gas switch depths are computed against, and it is
/// what puts pure oxygen at exactly 6 m.
pub const MAX_PPO2_DECO: Bar = Bar::from_millibar(1600);

/// The lowest oxygen partial pressure the planner will breathe by default,
/// 0.16 bar.
///
/// Below this a diver risks losing consciousness without warning. It is what
/// keeps a hypoxic bottom mix from being planned to the surface.
pub const MIN_PPO2: Bar = Bar::from_millibar(160);

const _: () = assert!(!CNS_LIMITS.is_empty(), "the CNS table needs entries");

/// A table entry, from millibar and minutes.
const fn node(millibar: i64, minutes: i64) -> (Bar, Minutes) {
    (Bar::from_millibar(millibar), Minutes::new(minutes))
}

/// NOAA single-exposure CNS limits: `(ppO2 in bar, minutes)`.
///
/// Below 0.5 bar no CNS exposure accumulates.
pub(crate) const CNS_LIMITS: [(Bar, Minutes); 11] = [
    node(600, 720),
    node(700, 570),
    node(800, 450),
    node(900, 360),
    node(1000, 300),
    node(1100, 240),
    node(1200, 210),
    node(1300, 180),
    node(1400, 150),
    node(1500, 120),
    node(1600, 45),
];

/// Threshold below which neither clock accumulates.
pub(crate) const CNS_FLOOR: Bar = Bar::from_millibar(500);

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
/// assert_eq!(cns_limit_minutes(Bar::from_millibar(0400)), None);
/// assert_eq!(cns_limit_minutes(Bar::from_millibar(1400)), Some(Minutes::new(150)));
/// assert_eq!(cns_limit_minutes(Bar::from_millibar(2000)), Some(Minutes::new(45)));
/// ```
#[must_use]
pub fn cns_limit_minutes(ppo2: Bar) -> Option<Minutes> {
    interpolate(&CNS_LIMITS, ppo2)
}

/// Look `ppo2` up in a limit table, in a straight line between entries.
/// `None` below the floor; the first and last entries hold past the ends.
fn interpolate(table: &[(Bar, Minutes)], ppo2: Bar) -> Option<Minutes> {
    if ppo2 < CNS_FLOOR {
        return None;
    }
    let first = *table.first()?;
    if ppo2 <= first.0 {
        return Some(first.1);
    }
    let index = first_at_or_above(table, ppo2);
    let previous = *table.get(index.saturating_sub(1))?;
    match table.get(index) {
        Some(&next) => Some(between_entries(previous, next, ppo2)),
        // Beyond the end of the table.
        None => Some(previous.1),
    }
}

/// The index of the first entry at or above `ppo2`, or the table's length.
fn first_at_or_above(table: &[(Bar, Minutes)], ppo2: Bar) -> usize {
    let mut index = table.len();
    for i in 0..table.len() {
        if table.get(i).is_some_and(|entry| ppo2 <= entry.0) {
            index = i;
            break;
        }
    }
    index
}

/// The limit on the straight line between two entries of a table.
fn between_entries(previous: (Bar, Minutes), next: (Bar, Minutes), ppo2: Bar) -> Minutes {
    let into = (ppo2 - previous.0).0.unsigned_abs();
    let along = share(into, (next.0 - previous.0).0.unsigned_abs());
    let between = previous.1 + Minutes(scale((next.1 - previous.1).0, along));
    debug_assert!(
        between <= previous.1 && between >= next.1,
        "limits fall as the pressure rises"
    );
    between
}

/// NOAA limits on total exposure in any 24 hours: `(ppO2 in bar, minutes)`.
///
/// The second column of the same NOAA table as [`CNS_LIMITS`]. From 1.0 bar
/// down the two columns are the same.
const DAILY_LIMITS: [(Bar, Minutes); 11] = [
    node(600, 720),
    node(700, 570),
    node(800, 450),
    node(900, 360),
    node(1000, 300),
    node(1100, 270),
    node(1200, 240),
    node(1300, 210),
    node(1400, 180),
    node(1500, 180),
    node(1600, 150),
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
/// let oxygen_at_six_metres = Bar::from_millibar(1600);
/// assert_eq!(cns_limit_minutes(oxygen_at_six_metres), Some(Minutes::new(45)));
/// assert_eq!(cns_daily_limit_minutes(oxygen_at_six_metres), Some(Minutes::new(150)));
/// assert_eq!(cns_daily_limit_minutes(Bar::from_millibar(0400)), None);
/// ```
#[must_use]
pub fn cns_daily_limit_minutes(ppo2: Bar) -> Option<Minutes> {
    interpolate(&DAILY_LIMITS, ppo2)
}

/// REPEX limits on whole-body oxygen exposure: the most oxygen tolerance
/// units a mission of one to fifteen days should total.
const REPEX_TOTAL_OTU: [u32; 15] = [
    850, 1400, 1860, 2100, 2300, 2520, 2660, 2800, 2970, 3100, 3300, 3600, 3900, 4200, 4500,
];

/// What each day past the fifteenth adds to the REPEX limit.
const REPEX_DAILY_OTU: u32 = 300;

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
/// assert_eq!(repex_otu_limit(1), Some(850));
/// assert_eq!(repex_otu_limit(10), Some(3100));
/// assert_eq!(repex_otu_limit(20), Some(4500 + 5 * 300));
/// assert_eq!(repex_otu_limit(0), None);
/// ```
#[must_use]
pub fn repex_otu_limit(days: u32) -> Option<u32> {
    let index = days.checked_sub(1)?;
    if let Some(&total) = REPEX_TOTAL_OTU.get(usize::try_from(index).ok()?) {
        return Some(total);
    }
    let last = REPEX_TOTAL_OTU.last().copied()?;
    let beyond = days.saturating_sub(15);
    debug_assert!(beyond > 0, "days inside the table returned above");
    Some(last.saturating_add(REPEX_DAILY_OTU.saturating_mul(beyond)))
}

/// Shortest limit the CNS clock is run against, one second.
///
/// The extrapolation past the table reaches it at about 2.4 bar. Beyond that
/// the clock fills in a second, which is as much as the number can say.
const CNS_SHORTEST_LIMIT: Minutes = Minutes::from_secs(1);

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
/// assert_eq!(cns_clock_limit_minutes(Bar::from_millibar(1400)), cns_limit_minutes(Bar::from_millibar(1400)));
/// assert_eq!(cns_clock_limit_minutes(Bar::from_millibar(1600)), Some(Minutes::new(45)));
/// assert_eq!(cns_clock_limit_minutes(Bar::from_millibar(0400)), None);
///
/// // Past it the clock's limit keeps falling; the table's does not.
/// let at_1_7 = cns_clock_limit_minutes(Bar::from_millibar(1700)).unwrap();
/// assert_eq!(at_1_7.as_millis(), 45 * 60_000 * 45 / 120);
/// assert_eq!(cns_limit_minutes(Bar::from_millibar(1700)), Some(Minutes::new(45)));
/// ```
#[must_use]
pub fn cns_clock_limit_minutes(ppo2: Bar) -> Option<Minutes> {
    let table = cns_limit_minutes(ppo2)?;
    let &(last_pressure, last_limit) = CNS_LIMITS.last()?;
    if ppo2 <= last_pressure {
        return Some(table);
    }
    // The shortest limit is reached within a bar; past two, stop counting.
    let beyond = (ppo2 - last_pressure).min(Bar::from_millibar(2000));
    // 45 * (45 / 120)^(beyond / 0.1 bar), as a power of two.
    let steps = beyond.0.saturating_mul(1 << 16);
    let halvings = steps
        .saturating_mul(14)
        .saturating_add(scale(steps, CNS_FALL_FRACTION));
    let left = exp2(halvings.saturating_neg());
    let millis = mul_shift(last_limit.elapsed(), left, 32);
    let limit = Minutes(i64::try_from(millis).unwrap_or(0));
    debug_assert!(limit <= last_limit, "past the table the limit only falls");
    Some(limit.max(CNS_SHORTEST_LIMIT))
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
/// exposure.accumulate(Bar::from_millibar(1400), Minutes::new(30))?;
/// assert_eq!(exposure.cns_percent().round(), 20);
///
/// // One half-time at the surface halves the CNS clock and leaves OTU alone.
/// let otu = exposure.otu();
/// exposure.decay_cns(Minutes::new(90))?;
/// assert_eq!(exposure.cns_percent().round(), 10);
/// assert_eq!(exposure.otu(), otu);
/// # Ok::<(), deco_core::Error>(())
/// ```
///
/// Like [`crate::Tissues`] this is plain data that survives a power cycle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "RawOxygenExposure"))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct OxygenExposure {
    cns_fraction: Scalar,
    otu: Scalar,
}

impl OxygenExposure {
    pub(crate) fn validate(&self) -> Result<(), crate::Error> {
        // A clock at the top of its range, eight million percent, is stopped
        // rather than wrong: the exposure is that much or more.
        crate::error::nonnegative(self.cns_fraction.0, Field::CnsExposure)?;
        crate::error::nonnegative(self.otu.0, Field::Otu)
    }

    /// A diver with no accumulated exposure.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        OxygenExposure {
            cns_fraction: Scalar::ZERO,
            otu: Scalar::ZERO,
        }
    }

    /// CNS clock as a percentage. Computers alarm as this approaches 100.
    #[inline]
    #[must_use]
    pub fn cns_percent(&self) -> Scalar {
        self.cns_fraction * 100
    }

    /// Accumulated oxygen tolerance units.
    ///
    /// The REPEX limits allow 850 on a single day, 1400 over two and 3100
    /// over ten. See [`repex_otu_limit`].
    #[inline]
    #[must_use]
    pub const fn otu(&self) -> Scalar {
        self.otu
    }

    /// Charge `duration` at a given oxygen partial pressure to both clocks.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative pressure or duration;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if either clock would become invalid. On error
    /// the exposure is unchanged.
    pub fn accumulate(&mut self, ppo2: Bar, duration: Minutes) -> Result<(), crate::Error> {
        crate::error::nonnegative(ppo2.0, Field::Ppo2)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        let mut next = *self;
        next.accumulate_unchecked(ppo2, duration);
        crate::error::computed(next.validate())?;
        *self = next;
        Ok(())
    }

    pub(crate) fn accumulate_unchecked(&mut self, ppo2: Bar, duration: Minutes) {
        if duration <= Minutes::ZERO || ppo2 <= CNS_FLOOR {
            return;
        }
        if let Some(limit) = cns_clock_limit_minutes(ppo2) {
            self.cns_fraction += Scalar(quotient(duration.elapsed(), limit.elapsed()));
        }
        let dose = otu_dose(ppo2 - CNS_FLOOR, duration);
        debug_assert!(dose >= Scalar::ZERO, "oxygen exposure never reduces OTU");
        self.otu += dose;
    }

    /// Charge or recover over `duration` at a given oxygen partial pressure,
    /// whichever applies: above 0.5 bar both clocks are charged, and at or
    /// below it the CNS clock recovers. What the model does for every stretch
    /// of a dive and every surface interval.
    pub(crate) fn expose_unchecked(&mut self, ppo2: Bar, duration: Minutes) {
        self.accumulate_unchecked(ppo2, duration);
        // The clock recovers only while it is not being charged.
        if ppo2 <= CNS_FLOOR {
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
        self.otu = Scalar::ZERO;
    }

    /// Decay the CNS clock over a surface interval.
    ///
    /// Dive computers commonly use a 90 minute half-time. OTU is not decayed
    /// here: it is a daily budget, and the REPEX limits already account for
    /// recovery between days.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative duration;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the clock would become invalid. On error
    /// the exposure is unchanged.
    pub fn decay_cns(&mut self, elapsed: Minutes) -> Result<(), crate::Error> {
        crate::error::nonnegative(elapsed.0, Field::Duration)?;
        let mut next = *self;
        next.decay_cns_unchecked(elapsed);
        crate::error::computed(next.validate())?;
        *self = next;
        Ok(())
    }

    pub(crate) fn decay_cns_unchecked(&mut self, elapsed: Minutes) {
        // 5.4 million, well inside `u32`; `try_from` is not const.
        const CLOCK: HalfTime = HalfTime::from_millis(CNS_HALF_TIME.as_millis() as u32);
        let recovered = CLOCK.uptake(elapsed.elapsed());
        self.cns_fraction -= Scalar(scale(self.cns_fraction.0, recovered));
    }
}

/// OTU for `duration` at an oxygen pressure `excess` over the 0.5 bar floor:
/// `minutes * (excess / 0.5) ^ 0.83`.
fn otu_dose(excess: Bar, duration: Minutes) -> Scalar {
    // The kernel reads its argument with 32 fractional bits and this has 40;
    // dividing by a half bar then doubles it. Together that is 2^-7.
    let Some(log) = log2(excess.0.max(0).unsigned_abs()) else {
        return Scalar::ZERO;
    };
    let rate = exp2(scale(log.saturating_sub(7 << 56), OTU_EXPONENT));
    debug_assert!(rate < 1 << 56, "16 bar of oxygen is 18 units a minute");
    // Milliseconds times 40 fractional bits, over a minute.
    let (high, low) = mul_wide(duration.elapsed(), rate.saturating_mul(1 << 8));
    let dose = fixed::divide_wide(high, low, 60_000);
    Scalar(i64::try_from(dose).unwrap_or(i64::MAX))
}

/// Surface half-time of the CNS clock: 90 minutes.
pub const CNS_HALF_TIME: Minutes = Minutes::new(90);

#[cfg(feature = "serde")]
#[derive(serde::Deserialize)]
struct RawOxygenExposure {
    cns_fraction: Scalar,
    otu: Scalar,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_table_entry_is_a_pressure_and_a_time() {
        let entry = node(1600, 45);
        assert_eq!(entry, (MAX_PPO2_DECO, Minutes::new(45)));
        assert_eq!(CNS_LIMITS.last(), Some(&entry));
    }

    #[test]
    fn otu_dose_starts_at_nothing_and_is_one_a_minute_at_one_bar() {
        let hour = Minutes::new(60);
        assert_eq!(otu_dose(Bar::ZERO, hour), Scalar::ZERO);
        // One bar of oxygen is half a bar over the floor.
        assert_eq!(otu_dose(Bar::from_millibar(500), hour), Scalar(60 << 40));
    }
}
