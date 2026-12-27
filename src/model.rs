//! The model a dive computer or planner drives.

use crate::ccr::Rebreather;
use crate::ceiling::{FactorLine, compartment_ceiling};
use crate::environment::{Environment, atmospheric_pressure};
use crate::error::Field;
use crate::fixed::{divide_by_share, exp2, log2, mul_shift, portion, quotient, scale, share};
use crate::gas::Gas;
use crate::gradient::GradientFactors;
use crate::oxygen::OxygenExposure;
use crate::tables::{COMPARTMENTS, Variant};
use crate::tissue::Tissues;
use crate::units::{Bar, Fraction, Meters, Minutes, Scalar};

/// Halvings the no-decompression search may take to close on a millisecond,
/// which is enough for any horizon a duration can hold.
const LIMIT_ITERATIONS: u32 = 63;

/// Bottom time by which every compartment has reached equilibrium, as far as
/// the no-decompression search is concerned.
///
/// Ten half-times of the slowest compartment (635 minutes), which leaves every
/// tension within 0.1% of its final value. About four and a half days.
const NDL_SATURATION: Minutes = Minutes::new(6350);

/// Bottom times the no-decompression search tries before bisecting.
///
/// They are spaced geometrically from one minute to the horizon, so across the
/// default horizon each is about a third longer than the one before.
const NDL_SAMPLES: u32 = 32;

/// What a diver is breathing from, for the planner: a cylinder, or a loop.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Breath {
    Open(Gas),
    /// A cylinder gas taken with breaks on another.
    Broken(Gas, Breaks),
    Loop(Rebreather),
}

/// What a diver breathes for the whole of a no-decompression search.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Supply {
    Open(Gas),
    Loop(Rebreather),
}

impl Supply {
    /// How the supply loads the tissues at `ambient`, as
    /// [`Rebreather::drive_at`].
    fn drive_at(self, ambient: Bar) -> (Bar, Gas) {
        match self {
            Supply::Open(gas) => (Bar::ZERO, gas),
            Supply::Loop(ccr) => ccr.drive_at(ambient),
        }
    }
}

/// Breaks from a stop gas: so long on it, so long on the break gas, and round
/// again.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Breaks {
    pub(crate) on: Minutes,
    pub(crate) off: Minutes,
    pub(crate) gas: Gas,
}

/// Most periods one stop can be cut into: a stop of the longest length the
/// planner allows, in periods of the shortest length it allows.
const MAX_BREAK_PERIODS: u32 = crate::plan::MAX_STOP_MINUTES;

/// Most slices a depth change is cut into for the oxygen clocks.
const MAX_OXYGEN_SLICES: u32 = 64;

/// Oxygen pressure range one slice of a depth change may cover, in bar.
const OXYGEN_SLICE: Bar = Bar::from_millibar(50);

/// How many slices to charge a depth change in, from the oxygen pressure at
/// its two ends.
///
/// The CNS limit falls so fast near the top of its table, and faster past it,
/// that charging a leg at its mean pressure understates it. One slice per
/// 0.05 bar keeps a leg from 0.5 to 2 bar within a few percent of the same
/// leg taken in thousands of steps. A leg at one oxygen pressure, which is
/// most of a rebreather dive, is a single slice.
pub(crate) fn oxygen_slices(from: Bar, to: Bar) -> u32 {
    let range = (to - from).0.saturating_abs();
    let whole = range.saturating_add(OXYGEN_SLICE.0.saturating_sub(1)) / OXYGEN_SLICE.0;
    let slices = u32::try_from(whole)
        .unwrap_or(MAX_OXYGEN_SLICES)
        .clamp(1, MAX_OXYGEN_SLICES);
    debug_assert!(
        (1..=MAX_OXYGEN_SLICES).contains(&slices),
        "a leg is charged in a bounded number of slices"
    );
    slices
}

/// The pressure `t` into a leg between two pressures.
fn leg_pressure_at(from: Bar, to: Bar, duration: Minutes, t: Minutes) -> Bar {
    from + Bar(scale((to - from).0, share(t.elapsed(), duration.elapsed())))
}

/// When the diver passes `p` on a leg: the whole millisecond on its deep side.
///
/// Cutting at the pressure reached by then, rather than at `p`, keeps the rate
/// of the leg exact, and on the deep side the inert gas left once the setpoint
/// is taken off is never negative.
fn leg_time_at(from: Bar, to: Bar, duration: Minutes, p: Bar) -> Minutes {
    let passed = share((p - from).0.unsigned_abs(), (to - from).0.unsigned_abs());
    let near = Minutes(scale(duration.0, passed));
    let step = Minutes(if to > from { 1 } else { -1 });
    let deep_side = if leg_pressure_at(from, to, duration, near) < p {
        near + step
    } else {
        near
    };
    deep_side.non_negative().min(duration)
}

/// Charge the oxygen clocks over a depth change, in slices, each at the
/// oxygen pressure in its middle. `ppo2` gives that pressure at an ambient one.
fn charge_slices(
    oxygen: &mut OxygenExposure,
    (from, to): (Bar, Bar),
    duration: Minutes,
    ppo2: impl Fn(Bar) -> Bar,
) {
    let slices = i64::from(oxygen_slices(ppo2(from), ppo2(to)));
    // The slices share the milliseconds out, so that none is lost.
    let until = |i: i64| {
        duration
            .0
            .saturating_mul(i)
            .checked_div(slices)
            .unwrap_or(0)
    };
    let twice = slices.saturating_mul(2);
    for i in 0..slices {
        let middle = i.saturating_mul(2).saturating_add(1);
        let along = (to - from).0.saturating_mul(middle).checked_div(twice);
        let ambient = from + Bar(along.unwrap_or(0));
        let slice = until(i.saturating_add(1)).saturating_sub(until(i));
        oxygen.expose_unchecked(ppo2(ambient), Minutes(slice));
    }
    debug_assert!(
        until(slices) == duration.0 || duration.0 > i64::MAX / 64,
        "no time is lost"
    );
}

/// Bottom time number `k` of the [`NDL_SAMPLES`] a no-decompression search
/// tries: evenly spaced in proportion, from a minute to `horizon`.
fn sample_time(k: u32, horizon: Minutes) -> Minutes {
    let last = NDL_SAMPLES.saturating_sub(1);
    if k >= last {
        return horizon;
    }
    let first = horizon.min(Minutes::new(1));
    let log = |time: Minutes| log2(time.elapsed()).unwrap_or(0);
    let growth = log(horizon).saturating_sub(log(first));
    // A step at a time, so the product stays in range.
    let step = growth.checked_div(i64::from(last)).unwrap_or(0);
    let ratio = exp2(step.saturating_mul(i64::from(k)));
    let millis = mul_shift(first.elapsed(), ratio, 32);
    debug_assert!(first > Minutes::ZERO, "the horizon was validated");
    Minutes(i64::try_from(millis).unwrap_or(i64::MAX)).min(horizon)
}

/// Outcome of a bounded no-decompression search.
///
/// A `match` needs a fallback arm. Treat an outcome the program does not know
/// as no no-stop time, never as unlimited time.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub enum Ndl {
    /// A decompression obligation already exists.
    AlreadyInDecompression,
    /// Calculated limit within the search horizon.
    Limit(Minutes),
    /// No limit found within this horizon; this is not unlimited time.
    BeyondHorizon(Minutes),
    /// No limit exists: the search ran to equilibrium without finding an
    /// obligation, and a diver fully equilibrated at this depth on this gas
    /// or loop owes nothing either.
    ///
    /// This is what the model permits. It is not a statement about oxygen
    /// exposure, gas supply, or how well the model describes very long dives.
    Unlimited,
}
/// The snapshot layout: 1 held floating-point values, 2 holds fixed-point ones.
const SNAPSHOT_VERSION: u32 = 2;

/// Complete restart state. Restore with [`DecoModel::restore`].
///
/// Plain `Copy` data with no references. It includes the gradient reference,
/// without which a model restored mid-ascent would compute a different ceiling
/// from the one the diver was following. See the
/// [persistence guide](crate::guide::persistence).
///
/// A later version may have more fields, so it cannot be written out as a
/// literal. To build one from values stored some other way, take
/// [`DecoModel::snapshot`] of a new model and set its fields.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct ModelSnapshot {
    /// Format version; currently 2.
    pub version: u32,
    /// All inert gas tensions.
    pub tissues: Tissues,
    /// Oxygen clocks.
    pub oxygen: OxygenExposure,
    /// Site settings.
    pub environment: Environment,
    /// Coefficient table selection.
    pub variant: Variant,
    /// Gradient factors.
    pub gradient_factors: GradientFactors,
    /// Deep reference retained across the ascent.
    pub gradient_reference: Option<Bar>,
}

/// A diver, their tissue loading, their oxygen exposure, and the settings the
/// model is running under.
///
/// The model is `Copy` and holds no references. Every update either succeeds
/// completely or leaves it unchanged. See the guides on
/// [real-time use](crate::guide::real_time) and
/// [planning a dive](crate::guide::planning).
///
/// ```
/// use deco_core::prelude::*;
///
/// let mut model = DecoModel::new(
///     Environment::SEA_LEVEL_SALT,
///     Variant::C,
///     GradientFactors::MODERATE,
/// );
/// let before = model;
///
/// // A rejected update changes nothing.
/// assert!(model.record(Meters::new(-1), Minutes::new(1), Gas::AIR).is_err());
/// assert_eq!(model, before);
///
/// model.record(Meters::new(40), Minutes::new(25), Gas::AIR)?;
/// assert!(model.in_decompression());
/// // Gradient factors only ever make the ceiling deeper.
/// assert!(model.ceiling() >= model.raw_ceiling());
/// # Ok::<(), Error>(())
/// ```
///
/// # Persisting across a power cycle
///
/// Save [`DecoModel::snapshot`] and resume with [`DecoModel::restore`].
/// This retains the gradient reference as well as tissue and oxygen loading.
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct DecoModel {
    tissues: Tissues,
    oxygen: OxygenExposure,
    environment: Environment,
    variant: Variant,
    gradient_factors: GradientFactors,
    /// Deepest stop pressure seen this ascent, the reference GF Low is pinned
    /// to. `None` until a decompression obligation appears.
    gradient_reference: Option<Bar>,
}

impl DecoModel {
    /// A diver at the surface, equilibrated on air.
    #[must_use]
    pub fn new(
        environment: Environment,
        variant: Variant,
        gradient_factors: GradientFactors,
    ) -> Self {
        DecoModel {
            tissues: Tissues::equilibrated_internal(environment.surface_pressure(), Gas::AIR),
            oxygen: OxygenExposure::new(),
            environment,
            variant,
            gradient_factors,
            gradient_reference: None,
        }
    }

    /// A diver who arrived at this site `elapsed` ago from somewhere with a
    /// different surface pressure, and has not dived since.
    ///
    /// [`DecoModel::new`] starts the diver equilibrated with the site. Someone
    /// who drove up to a mountain lake this morning is not: their tissues
    /// still hold most of the nitrogen they had at sea level, and their
    /// no-stop times are shorter for it. This starts them equilibrated on air
    /// at `from` and lets `elapsed` pass at the site.
    ///
    /// ```
    /// use deco_core::prelude::*;
    ///
    /// let lake = Environment::fresh_at_altitude(Meters::new(2000))?;
    /// let (variant, gf) = (Variant::C, GradientFactors::MODERATE);
    /// let sea_level = Bar::STANDARD_ATMOSPHERE;
    ///
    /// let just_arrived = DecoModel::arrived_from(lake, variant, gf, sea_level, Minutes::ZERO)?;
    /// let acclimatised = DecoModel::new(lake, variant, gf);
    ///
    /// let limit = |model: &DecoModel| match model.no_decompression_limit(Meters::new(20), Gas::AIR) {
    ///     Ok(Ndl::Limit(time)) => time,
    ///     other => panic!("20 m on air has a no-stop limit, got {other:?}"),
    /// };
    /// assert!(limit(&just_arrived) < limit(&acclimatised));
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) if `from` does not exceed water vapour pressure or
    /// `elapsed` is negative; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the
    /// result is not a valid state.
    pub fn arrived_from(
        environment: Environment,
        variant: Variant,
        gradient_factors: GradientFactors,
        from: Bar,
        elapsed: Minutes,
    ) -> Result<Self, crate::Error> {
        let mut model = DecoModel {
            tissues: Tissues::equilibrated(from, Gas::AIR)?,
            oxygen: OxygenExposure::new(),
            environment,
            variant,
            gradient_factors,
            gradient_reference: None,
        };
        model.surface_interval(elapsed)?;
        model.validate()?;
        debug_assert!(
            model.gradient_reference.is_none(),
            "an arrival has no dive behind it"
        );
        Ok(model)
    }

    /// Move the diver to a different site, keeping their tissue loading and
    /// oxygen exposure.
    ///
    /// For the time between dives: driving up to a mountain lake after a
    /// morning in the sea, or coming down from one. The surface pressure and
    /// water density change, and with them every depth and ceiling the model
    /// reports. The gradient reference is worked out afresh against the new
    /// surface.
    ///
    /// A diver loaded at sea level and taken to altitude can owe decompression
    /// on arrival; check [`DecoModel::in_decompression`]. This reports what the
    /// model permits, which is not the same as what is wise: see
    /// [`DecoModel::permits_altitude`].
    ///
    /// # Errors
    ///
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the loading is not a valid state at the
    /// new site. On error the model is unchanged.
    pub fn set_environment(&mut self, environment: Environment) -> Result<(), crate::Error> {
        let mut next = *self;
        next.environment = environment;
        next.gradient_reference = None;
        next.refresh_gradient_reference();
        next.validate()?;
        debug_assert!(
            next.gradient_reference
                .is_none_or(|p| p >= environment.surface_pressure()),
            "a reference is never shallower than the surface"
        );
        *self = next;
        Ok(())
    }

    /// Capture all state required to resume exactly.
    #[must_use]
    pub fn snapshot(&self) -> ModelSnapshot {
        ModelSnapshot {
            version: SNAPSHOT_VERSION,
            tissues: self.tissues,
            oxygen: self.oxygen,
            environment: self.environment,
            variant: self.variant,
            gradient_factors: self.gradient_factors,
            gradient_reference: self.gradient_reference,
        }
    }
    /// Restore a complete, validated snapshot.
    ///
    /// # Errors
    ///
    /// [`Error::UnsupportedVersion`](crate::Error::UnsupportedVersion) for an unknown snapshot version;
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) or [`Error::NumericalFailure`](crate::Error::NumericalFailure) if any field fails
    /// validation.
    pub fn restore(state: ModelSnapshot) -> Result<Self, crate::Error> {
        if state.version != SNAPSHOT_VERSION {
            return Err(crate::Error::UnsupportedVersion);
        }
        if let Some(p) = state.gradient_reference {
            crate::error::pressure(p, Field::GradientReference)?;
            if p < state.environment.surface_pressure() {
                return Err(crate::Error::InvalidInput(Field::GradientReference));
            }
        }
        let model = Self {
            tissues: state.tissues,
            oxygen: state.oxygen,
            environment: state.environment,
            variant: state.variant,
            gradient_factors: state.gradient_factors,
            gradient_reference: state.gradient_reference,
        };
        debug_assert!(
            model
                .gradient_reference
                .is_none_or(|p| p >= model.environment.surface_pressure()),
            "a restored reference is never shallower than the surface"
        );
        model.validate()?;
        Ok(model)
    }

    pub(crate) fn validate(&self) -> Result<(), crate::Error> {
        crate::error::computed(self.tissues.validate())?;
        crate::error::computed(self.oxygen.validate())?;
        // Everything else follows from these: tensions in range have a ceiling
        // in range, since a compartment never needs more pressure than it holds.
        Ok(())
    }

    /// Current tissue loading.
    #[inline]
    #[must_use]
    pub const fn tissues(&self) -> &Tissues {
        &self.tissues
    }

    /// Current oxygen exposure.
    #[inline]
    #[must_use]
    pub const fn oxygen(&self) -> &OxygenExposure {
        &self.oxygen
    }

    /// The dive site.
    #[inline]
    #[must_use]
    pub const fn environment(&self) -> &Environment {
        &self.environment
    }

    /// Which coefficient set is in use.
    #[inline]
    #[must_use]
    pub const fn variant(&self) -> Variant {
        self.variant
    }

    /// The gradient factors in use.
    #[inline]
    #[must_use]
    pub const fn gradient_factors(&self) -> GradientFactors {
        self.gradient_factors
    }

    /// Change gradient factors mid-dive. The deep reference is left alone.
    #[inline]
    pub fn set_gradient_factors(&mut self, gf: GradientFactors) {
        self.gradient_factors = gf;
    }

    /// Start the OTU count again from zero, for a new day of diving.
    ///
    /// OTU is a daily budget and nothing else resets it: a surface interval
    /// leaves it alone. Note the day's total first if a multi-day limit is
    /// being tracked. The CNS clock and the tissues are not touched.
    #[inline]
    pub fn reset_otu(&mut self) {
        self.oxygen.reset_otu();
    }

    /// Forget the deep gradient reference.
    ///
    /// Call this between dives. The reference is the deepest stop of *this*
    /// ascent, and carrying it into the next dive would bias every gradient
    /// factor on that dive toward GF Low.
    #[inline]
    pub fn reset_gradient_reference(&mut self) {
        self.gradient_reference = None;
    }

    /// Spend `duration` at a fixed depth breathing `gas`.
    ///
    /// This is the call a dive computer makes every sample tick. A zero
    /// duration is accepted and does nothing.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative depth or duration;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update would produce an invalid state.
    /// On error the model is unchanged.
    pub fn record(
        &mut self,
        depth: Meters,
        duration: Minutes,
        gas: Gas,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(depth.0, Field::Depth)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return Ok(());
        }
        crate::error::pressure(self.environment.ambient_at(depth), Field::Depth)?;
        debug_assert!(
            duration > Minutes::ZERO,
            "zero-length records returned early"
        );
        let mut next = *self;
        next.record_unchecked(depth, duration, gas);
        next.validate()?;
        *self = next;
        Ok(())
    }

    /// The ceiling on arriving at `to` from `from` over `duration` on `gas`,
    /// leaving the model as it is. What the planner asks before committing to
    /// a travel leg.
    pub(crate) fn ceiling_after_transit(
        &self,
        from: Meters,
        to: Meters,
        duration: Minutes,
        gas: Gas,
    ) -> Result<Meters, crate::Error> {
        let mut later = *self;
        later.record_transit(from, to, duration, gas)?;
        Ok(later.ceiling())
    }

    pub(crate) fn record_unchecked(&mut self, depth: Meters, duration: Minutes, gas: Gas) {
        self.hold_unchecked(self.environment.ambient_at(depth), duration, gas);
    }

    /// Spend `duration` at a fixed absolute pressure breathing `gas`.
    ///
    /// [`DecoModel::record`] for a caller that has a pressure rather than a
    /// depth, which is what a dive computer's sensor reports. Nothing is
    /// converted through the water density, so the tissues are charged at
    /// exactly the pressure measured. The pressure may be below the site's
    /// surface pressure: a diver in an aircraft cabin or driving over a pass
    /// is at one.
    ///
    /// ```
    /// use deco_core::prelude::*;
    ///
    /// let mut by_depth = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// let mut by_pressure = by_depth;
    ///
    /// let depth = Meters::new(30);
    /// let ambient = by_depth.environment().ambient_at(depth);
    /// by_depth.record(depth, Minutes::new(20), Gas::AIR)?;
    /// by_pressure.record_pressure(ambient, Minutes::new(20), Gas::AIR)?;
    /// assert_eq!(by_depth, by_pressure);
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a pressure that is not positive or is above [`Bar::MAX`], or a
    /// negative duration; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update
    /// would produce an invalid state. On error the model is unchanged.
    pub fn record_pressure(
        &mut self,
        ambient: Bar,
        duration: Minutes,
        gas: Gas,
    ) -> Result<(), crate::Error> {
        crate::error::pressure(ambient, Field::AmbientPressure)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return Ok(());
        }
        debug_assert!(
            duration > Minutes::ZERO,
            "zero-length records returned early"
        );
        let mut next = *self;
        next.hold_unchecked(ambient, duration, gas);
        next.validate()?;
        *self = next;
        Ok(())
    }

    fn hold_unchecked(&mut self, ambient: Bar, duration: Minutes, gas: Gas) {
        self.tissues
            .constant_depth_unchecked(ambient, gas, duration, self.variant);
        self.oxygen.expose_unchecked(gas.ppo2(ambient), duration);
        self.refresh_gradient_reference();
    }

    /// Move between two absolute pressures at a constant rate, breathing
    /// `gas`. [`DecoModel::record_transit`] for a caller that has pressures.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a pressure that is not positive or is above [`Bar::MAX`], a
    /// negative duration, or a zero-duration move between
    /// different pressures; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update would
    /// produce an invalid state. On error the model is unchanged.
    pub fn record_transit_pressure(
        &mut self,
        from: Bar,
        to: Bar,
        duration: Minutes,
        gas: Gas,
    ) -> Result<(), crate::Error> {
        crate::error::pressure(from, Field::StartingPressure)?;
        crate::error::pressure(to, Field::EndingPressure)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return if from == to {
                Ok(())
            } else {
                Err(crate::Error::InvalidInput(Field::Duration))
            };
        }
        debug_assert!(
            duration > Minutes::ZERO,
            "zero-length transits returned early"
        );
        let mut next = *self;
        next.ramp_unchecked(from, to, duration, gas);
        next.validate()?;
        *self = next;
        Ok(())
    }

    /// Move between two depths at a constant rate, breathing `gas`.
    ///
    /// Uses the Schreiner equation, so the travel leg is charged at the
    /// pressure the diver was actually at throughout rather than at either
    /// endpoint. Planners want this; a real-time computer sampling every second
    /// can get away with [`DecoModel::record`].
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for negative depths or duration, or a
    /// zero-duration move between different depths; [`Error::NumericalFailure`](crate::Error::NumericalFailure)
    /// if the update would produce an invalid state. On error the model is
    /// unchanged.
    pub fn record_transit(
        &mut self,
        from: Meters,
        to: Meters,
        duration: Minutes,
        gas: Gas,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(from.0, Field::FromDepth)?;
        crate::error::nonnegative(to.0, Field::ToDepth)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return if from == to {
                Ok(())
            } else {
                Err(crate::Error::InvalidInput(Field::Duration))
            };
        }
        crate::error::pressure(self.environment.ambient_at(from), Field::FromDepth)?;
        crate::error::pressure(self.environment.ambient_at(to), Field::ToDepth)?;
        debug_assert!(
            duration > Minutes::ZERO,
            "zero-length transits returned early"
        );
        let mut next = *self;
        next.record_transit_unchecked(from, to, duration, gas);
        next.validate()?;
        *self = next;
        Ok(())
    }

    pub(crate) fn record_transit_unchecked(
        &mut self,
        from: Meters,
        to: Meters,
        duration: Minutes,
        gas: Gas,
    ) {
        let from_p = self.environment.ambient_at(from);
        let to_p = self.environment.ambient_at(to);
        self.ramp_unchecked(from_p, to_p, duration, gas);
    }

    fn ramp_unchecked(&mut self, from: Bar, to: Bar, duration: Minutes, gas: Gas) {
        self.tissues
            .transit_unchecked(from, to, gas, duration, self.variant);
        charge_slices(&mut self.oxygen, (from, to), duration, |at| gas.ppo2(at));
        self.refresh_gradient_reference();
    }

    /// A surface interval, breathing air.
    ///
    /// Off-gasses the tissues at the surface, decays the CNS clock with a
    /// [90 minute half-time](crate::CNS_HALF_TIME), and clears the
    /// gradient reference so the next dive's GF Low is pinned to its own first
    /// stop. OTU is a daily budget and is left alone. See
    /// [repetitive dives](crate::guide::repetitive_dives).
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative duration;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update would produce an invalid state.
    /// On error the model is unchanged.
    pub fn surface_interval(&mut self, duration: Minutes) -> Result<(), crate::Error> {
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return Ok(());
        }
        let mut next = *self;
        next.surface_interval_unchecked(duration);
        next.validate()?;
        *self = next;
        Ok(())
    }

    pub(crate) fn surface_interval_unchecked(&mut self, duration: Minutes) {
        // Air at the surface is under the threshold, so the hold recovers
        // the CNS clock.
        self.record_unchecked(Meters::ZERO, duration, Gas::AIR);
        self.reset_gradient_reference();
    }

    /// A surface interval breathing `gas`.
    ///
    /// [`DecoModel::surface_interval`] with a gas other than air: oxygen on
    /// the boat, or nitrox between dives. A gas delivering more than 0.5 bar
    /// of oxygen charges the oxygen clocks for the interval; below that the
    /// CNS clock decays as it does on air.
    ///
    /// # Errors
    ///
    /// As [`DecoModel::surface_interval`]. On error the model is unchanged.
    pub fn surface_interval_on(&mut self, duration: Minutes, gas: Gas) -> Result<(), crate::Error> {
        self.surface_interval_at(self.environment.surface_pressure(), duration, gas)
    }

    /// Time out of the water at an absolute pressure other than the site's
    /// surface pressure, breathing `gas`.
    ///
    /// A flight, at cabin pressure, or a drive over a pass. The tissues
    /// off-gas towards that pressure, the CNS clock decays unless the gas
    /// delivers more than 0.5 bar of oxygen there, and the gradient reference
    /// is cleared, as for any surface interval.
    ///
    /// ```
    /// use deco_core::prelude::*;
    /// use deco_core::atmospheric_pressure;
    ///
    /// let mut model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// model.record(Meters::new(18), Minutes::new(40), Gas::AIR)?;
    /// model.surface_interval(Minutes::new(24 * 60))?;
    ///
    /// // A two hour flight the next day, then another dive day.
    /// let cabin = atmospheric_pressure(Meters::new(2400));
    /// let before = model.tissues().nitrogen()[15];
    /// model.surface_interval_at(cabin, Minutes::new(120), Gas::AIR)?;
    /// assert!(model.tissues().nitrogen()[15] < before);
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a pressure that is not positive or is above [`Bar::MAX`], or a
    /// negative duration; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update
    /// would produce an invalid state. On error the model is unchanged.
    pub fn surface_interval_at(
        &mut self,
        ambient: Bar,
        duration: Minutes,
        gas: Gas,
    ) -> Result<(), crate::Error> {
        crate::error::pressure(ambient, Field::AmbientPressure)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return Ok(());
        }
        debug_assert!(
            duration > Minutes::ZERO,
            "zero-length intervals returned early"
        );
        let mut next = *self;
        next.hold_unchecked(ambient, duration, gas);
        next.reset_gradient_reference();
        next.validate()?;
        *self = next;
        Ok(())
    }

    /// Spend `duration` at a fixed depth on a rebreather loop.
    ///
    /// The loop holds its setpoint, so the inert gas reaching the tissues is
    /// what is left of the ambient pressure after water vapour and the
    /// setpoint's worth of oxygen, in the diluent's nitrogen to helium ratio.
    /// Near the surface, where the setpoint cannot be reached, the loop is
    /// oxygen; past the depth where the diluent alone delivers the setpoint it
    /// is plain diluent. The oxygen clocks are charged at the partial pressure
    /// actually in the loop.
    ///
    /// A computer reading oxygen cells can pass a [`Rebreather`] built from the
    /// measured partial pressure each sample in place of the setpoint.
    ///
    /// ```
    /// use deco_core::prelude::*;
    /// use deco_core::Rebreather;
    ///
    /// let mut on_loop = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// let mut on_air = on_loop;
    /// let ccr = Rebreather::new(Bar::from_millibar(1300), Gas::AIR)?;
    /// let depth = Meters::new(30);
    ///
    /// on_loop.record_loop(depth, Minutes::new(30), &ccr)?;
    /// on_air.record(depth, Minutes::new(30), Gas::AIR)?;
    ///
    /// // 1.3 bar of oxygen against air's 0.84 leaves less room for nitrogen.
    /// assert!(on_loop.tissues().nitrogen()[0] < on_air.tissues().nitrogen()[0]);
    /// assert!(on_loop.ceiling() < on_air.ceiling());
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As [`DecoModel::record`]. On error the model is unchanged.
    pub fn record_loop(
        &mut self,
        depth: Meters,
        duration: Minutes,
        ccr: &Rebreather,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(depth.0, Field::Depth)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return Ok(());
        }
        let ambient = self.environment.ambient_at(depth);
        crate::error::pressure(ambient, Field::Depth)?;
        debug_assert!(
            duration > Minutes::ZERO,
            "zero-length records returned early"
        );
        self.record_loop_pressure(ambient, duration, ccr)
    }

    /// [`DecoModel::record_loop`] for a caller that has an absolute pressure.
    ///
    /// # Errors
    ///
    /// As [`DecoModel::record_pressure`]. On error the model is unchanged.
    pub fn record_loop_pressure(
        &mut self,
        ambient: Bar,
        duration: Minutes,
        ccr: &Rebreather,
    ) -> Result<(), crate::Error> {
        crate::error::pressure(ambient, Field::AmbientPressure)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return Ok(());
        }
        debug_assert!(
            duration > Minutes::ZERO,
            "zero-length records returned early"
        );
        let mut next = *self;
        next.hold_loop_unchecked(ambient, duration, ccr);
        next.refresh_gradient_reference();
        next.validate()?;
        *self = next;
        Ok(())
    }

    /// Move between two depths at a constant rate on a rebreather loop.
    ///
    /// On a loop the oxygen fraction changes all the way along a depth change,
    /// so [`DecoModel::record_transit`] with one fixed gas is wrong for it.
    /// This is exact: while the setpoint is held the inspired inert gas
    /// pressure is linear in ambient pressure, which Schreiner's equation
    /// integrates, and the leg is split where the loop becomes pure oxygen or
    /// plain diluent.
    ///
    /// # Errors
    ///
    /// As [`DecoModel::record_transit`]. On error the model is unchanged.
    pub fn record_loop_transit(
        &mut self,
        from: Meters,
        to: Meters,
        duration: Minutes,
        ccr: &Rebreather,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(from.0, Field::FromDepth)?;
        crate::error::nonnegative(to.0, Field::ToDepth)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return if from == to {
                Ok(())
            } else {
                Err(crate::Error::InvalidInput(Field::Duration))
            };
        }
        let from_p = self.environment.ambient_at(from);
        let to_p = self.environment.ambient_at(to);
        crate::error::pressure(from_p, Field::FromDepth)?;
        crate::error::pressure(to_p, Field::ToDepth)?;
        debug_assert!(
            duration > Minutes::ZERO,
            "zero-length transits returned early"
        );
        self.record_loop_transit_pressure(from_p, to_p, duration, ccr)
    }

    /// [`DecoModel::record_loop_transit`] for a caller that has absolute
    /// pressures.
    ///
    /// # Errors
    ///
    /// As [`DecoModel::record_transit_pressure`]. On error the model is
    /// unchanged.
    pub fn record_loop_transit_pressure(
        &mut self,
        from: Bar,
        to: Bar,
        duration: Minutes,
        ccr: &Rebreather,
    ) -> Result<(), crate::Error> {
        crate::error::pressure(from, Field::StartingPressure)?;
        crate::error::pressure(to, Field::EndingPressure)?;
        crate::error::nonnegative(duration.0, Field::Duration)?;
        if duration == Minutes::ZERO {
            return if from == to {
                Ok(())
            } else {
                Err(crate::Error::InvalidInput(Field::Duration))
            };
        }
        debug_assert!(
            duration > Minutes::ZERO,
            "zero-length transits returned early"
        );
        let mut next = *self;
        next.ramp_loop_unchecked(from, to, duration, ccr);
        next.refresh_gradient_reference();
        next.validate()?;
        *self = next;
        Ok(())
    }

    /// Load the tissues and oxygen clocks for a hold on the loop.
    fn hold_loop_unchecked(&mut self, ambient: Bar, duration: Minutes, ccr: &Rebreather) {
        let (shift, gas) = ccr.drive_at(ambient);
        let driving = ambient - shift;
        self.tissues
            .constant_depth_unchecked(driving, gas, duration, self.variant);
        self.oxygen
            .expose_unchecked(ccr.loop_ppo2(ambient), duration);
    }

    /// Load the tissues and oxygen clocks for a depth change on the loop.
    ///
    /// The leg is cut where the loop changes character, at most twice, and
    /// each piece is one exact Schreiner step.
    fn ramp_loop_unchecked(&mut self, from: Bar, to: Bar, duration: Minutes, ccr: &Rebreather) {
        if from == to {
            self.hold_loop_unchecked(from, duration, ccr);
            return;
        }
        // The cuts, in the order the diver meets them.
        let (shallow, deep) = (ccr.oxygen_only_below(), ccr.diluent_only_above());
        let cuts = if to > from {
            [shallow, deep]
        } else {
            [deep, shallow]
        };
        let (mut at, mut since) = (from, Minutes::ZERO);
        for cut in cuts {
            let ahead = (cut > at && cut < to) || (cut < at && cut > to);
            if ahead {
                let when = leg_time_at(from, to, duration, cut).max(since);
                let reached = leg_pressure_at(from, to, duration, when);
                self.loop_piece_unchecked(at, reached, when - since, ccr);
                (at, since) = (reached, when);
            }
        }
        debug_assert!(
            at >= from.min(to) && at <= from.max(to),
            "the cuts taken lie on the leg"
        );
        self.loop_piece_unchecked(at, to, duration - since, ccr);
    }

    /// One piece of a loop depth change, over which the loop keeps one
    /// character.
    fn loop_piece_unchecked(&mut self, from: Bar, to: Bar, duration: Minutes, ccr: &Rebreather) {
        let middle = from + Bar((to - from).0 / 2);
        let (shift, gas) = ccr.drive_at(middle);
        debug_assert!(duration >= Minutes::ZERO, "a piece of a leg takes time");
        self.tissues
            .transit_unchecked(from - shift, to - shift, gas, duration, self.variant);
        let ppo2 = |at| ccr.loop_ppo2(at);
        charge_slices(&mut self.oxygen, (from, to), duration, ppo2);
    }

    /// Hold a stop of `duration` at `depth` on `gas`, with breaks if any are
    /// given. Returns the time spent on the break gas.
    ///
    /// The stop starts on `gas` and alternates: `on` minutes of it, `off`
    /// minutes of the break gas, and so on until the time is up. Break time is
    /// recorded for what it is, on the gas breathed, so it off-gasses more
    /// slowly and charges the oxygen clocks less.
    pub(crate) fn record_stop(
        &mut self,
        depth: Meters,
        duration: Minutes,
        gas: Gas,
        breaks: Option<Breaks>,
    ) -> Result<Minutes, crate::Error> {
        let Some(breaks) = breaks else {
            self.record(depth, duration, gas)?;
            return Ok(Minutes::ZERO);
        };
        let mut next = *self;
        let (mut remaining, mut on_break, mut broken) = (duration, false, Minutes::ZERO);
        for _ in 0..MAX_BREAK_PERIODS.saturating_add(1) {
            if remaining <= Minutes::ZERO {
                break;
            }
            let (period, breathed) = if on_break {
                (breaks.off, breaks.gas)
            } else {
                (breaks.on, gas)
            };
            let spent = period.min(remaining);
            next.record(depth, spent, breathed)?;
            if on_break {
                broken += spent;
            }
            remaining -= spent;
            on_break = !on_break;
        }
        debug_assert!(
            remaining <= Minutes::ZERO,
            "periods of a minute or more use up any stop the planner allows"
        );
        *self = next;
        Ok(broken)
    }

    /// [`DecoModel::record`] on any kind of breathing source. Returns the
    /// time spent on a break gas, which is zero unless breaks are being taken.
    pub(crate) fn record_on(
        &mut self,
        depth: Meters,
        duration: Minutes,
        breath: Breath,
    ) -> Result<Minutes, crate::Error> {
        match breath {
            Breath::Open(gas) => self.record_stop(depth, duration, gas, None),
            Breath::Broken(gas, breaks) => self.record_stop(depth, duration, gas, Some(breaks)),
            Breath::Loop(ccr) => {
                self.record_loop(depth, duration, &ccr)?;
                Ok(Minutes::ZERO)
            }
        }
    }

    /// The ceiling after a further `duration` at `depth`, on either kind of
    /// breathing source, leaving the model as it is.
    pub(crate) fn ceiling_after_on(
        &self,
        depth: Meters,
        duration: Minutes,
        breath: Breath,
    ) -> Result<Meters, crate::Error> {
        let mut later = *self;
        let _ = later.record_on(depth, duration, breath)?;
        Ok(later.ceiling())
    }

    /// The ceiling on arriving at `to` on a loop, leaving the model as it is.
    pub(crate) fn ceiling_after_loop_transit(
        &self,
        from: Meters,
        to: Meters,
        duration: Minutes,
        ccr: &Rebreather,
    ) -> Result<Meters, crate::Error> {
        let mut later = *self;
        later.record_loop_transit(from, to, duration, ccr)?;
        Ok(later.ceiling())
    }

    /// The raw Bühlmann ceiling, ignoring gradient factors entirely.
    #[must_use]
    pub fn raw_ceiling(&self) -> Meters {
        self.environment
            .ceiling_at(self.tissues.controlling_pressure(self.variant))
    }

    /// The ceiling the diver must respect, with gradient factors applied.
    ///
    /// The shallowest depth any compartment permits right now. Zero means the
    /// diver may surface directly.
    #[must_use]
    pub fn ceiling(&self) -> Meters {
        self.environment.ceiling_at(self.ceiling_pressure())
    }

    /// The ceiling as an absolute pressure, with gradient factors applied.
    ///
    /// Unlike [`DecoModel::ceiling`] this is not clamped at the surface, so it
    /// can answer questions about going *above* sea level.
    #[must_use]
    pub fn ceiling_pressure(&self) -> Bar {
        let surface = self.environment.surface_pressure();
        let reference = self.effective_reference();
        let line = FactorLine::new(self.gradient_factors, reference, surface);
        let mut worst = Bar::ZERO;
        for i in 0..COMPARTMENTS {
            worst = worst.max(compartment_ceiling(
                &line,
                self.tissues.tension_internal(i),
                self.tissues.blended_a_internal(i, self.variant),
                self.tissues.blended_b_internal(i, self.variant),
            ));
        }
        worst
    }

    /// Whether the diver currently owes decompression.
    #[inline]
    #[must_use]
    pub fn in_decompression(&self) -> bool {
        self.ceiling_pressure() > self.environment.surface_pressure()
    }

    /// How much longer the diver may stay at `depth` on `gas` before owing a
    /// decompression stop.
    ///
    /// Searches out to equilibrium, about four and a half days, so the answer
    /// is either an existing obligation, a calculated limit, or
    /// [`Ndl::Unlimited`]. Use [`DecoModel::no_decompression_limit_within`] to
    /// search a shorter horizon for less work. The model is not modified.
    ///
    /// ```
    /// use deco_core::prelude::*;
    ///
    /// let model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    ///
    /// match model.no_decompression_limit(Meters::new(30), Gas::AIR)? {
    ///     Ndl::Limit(time) => assert!(time > Minutes::new(10)),
    ///     other => panic!("30 m on air has a no-stop limit, got {other:?}"),
    /// }
    ///
    /// // Shallow enough, and no amount of time owes a stop.
    /// let shallow = model.no_decompression_limit(Meters::new(3), Gas::AIR)?;
    /// assert_eq!(shallow, Ndl::Unlimited);
    ///
    /// // A limit exists at 12 m, but it is far beyond the first two hours.
    /// let two_hours = Minutes::new(120);
    /// let bounded = model.no_decompression_limit_within(Meters::new(12), Gas::AIR, two_hours)?;
    /// assert_eq!(bounded, Ndl::BeyondHorizon(two_hours));
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative depth;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if a projected exposure produces an invalid
    /// state.
    pub fn no_decompression_limit(&self, depth: Meters, gas: Gas) -> Result<Ndl, crate::Error> {
        self.no_decompression_limit_within(depth, gas, NDL_SATURATION)
    }

    /// [`DecoModel::no_decompression_limit`] over a horizon the caller chooses.
    ///
    /// A fixed set of bottom times up to `horizon` is tried in order, and the
    /// first one that owes a stop is refined by bisection. A dive computer
    /// that only displays limits up to 99 minutes can pass that and stop
    /// there.
    ///
    /// The ceiling does not always grow with bottom time. After a change of
    /// inert gas, helium can enter a compartment faster than nitrogen leaves
    /// it, and an obligation can appear and later clear. Sampling finds such an
    /// obligation where testing only the horizon would miss it; the limit
    /// reported is the start of the first one found.
    ///
    /// [`Ndl::Unlimited`] is only returned when `horizon` reaches equilibrium,
    /// which the default horizon does. A shorter search that finds nothing
    /// returns [`Ndl::BeyondHorizon`].
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative depth, or a horizon
    /// that is not positive; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if a
    /// projected exposure produces an invalid state.
    pub fn no_decompression_limit_within(
        &self,
        depth: Meters,
        gas: Gas,
        horizon: Minutes,
    ) -> Result<Ndl, crate::Error> {
        crate::error::nonnegative(depth.0, Field::Depth)?;
        let ambient = self.environment.ambient_at(depth);
        self.no_stop_limit(ambient, Field::Depth, Supply::Open(gas), horizon)
    }

    /// [`DecoModel::no_decompression_limit`] for a caller that has an absolute
    /// pressure, which is what a dive computer's sensor reports.
    ///
    /// See [`DecoModel::record_pressure`]. The stop is still one owed on the
    /// way to the surface of the model's [`Environment`].
    ///
    /// ```
    /// use deco_core::prelude::*;
    ///
    /// let model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// let depth = Meters::new(30);
    /// let ambient = model.environment().ambient_at(depth);
    /// assert_eq!(
    ///     model.no_decompression_limit_pressure(ambient, Gas::AIR)?,
    ///     model.no_decompression_limit(depth, Gas::AIR)?
    /// );
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a pressure that is not positive or is
    /// above [`Bar::MAX`]; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if a projected
    /// exposure produces an invalid state.
    pub fn no_decompression_limit_pressure(
        &self,
        ambient: Bar,
        gas: Gas,
    ) -> Result<Ndl, crate::Error> {
        self.no_decompression_limit_pressure_within(ambient, gas, NDL_SATURATION)
    }

    /// [`DecoModel::no_decompression_limit_within`] for a caller that has an
    /// absolute pressure.
    ///
    /// # Errors
    ///
    /// As [`DecoModel::no_decompression_limit_pressure`], and
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a horizon that is not positive.
    pub fn no_decompression_limit_pressure_within(
        &self,
        ambient: Bar,
        gas: Gas,
        horizon: Minutes,
    ) -> Result<Ndl, crate::Error> {
        crate::error::pressure(ambient, Field::AmbientPressure)?;
        self.no_stop_limit(ambient, Field::AmbientPressure, Supply::Open(gas), horizon)
    }

    /// How much longer the diver may stay at `depth` on a rebreather loop
    /// before owing a decompression stop.
    ///
    /// [`DecoModel::no_decompression_limit`] for a diver who stays on the loop
    /// at its present setpoint. A bailout to open circuit has a limit of its
    /// own: ask for that with the bailout gas.
    ///
    /// ```
    /// use deco_core::prelude::*;
    /// use deco_core::Rebreather;
    ///
    /// let model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// let ccr = Rebreather::new(Bar::from_millibar(1300), Gas::AIR)?;
    /// let depth = Meters::new(30);
    ///
    /// let on_loop = model.loop_no_decompression_limit(depth, &ccr)?;
    /// let on_air = model.no_decompression_limit(depth, Gas::AIR)?;
    /// let (Ndl::Limit(on_loop), Ndl::Limit(on_air)) = (on_loop, on_air) else {
    ///     panic!("30 m has a limit on both");
    /// };
    /// // More oxygen in the loop leaves less nitrogen to take up.
    /// assert!(on_loop > on_air);
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As [`DecoModel::no_decompression_limit`].
    pub fn loop_no_decompression_limit(
        &self,
        depth: Meters,
        ccr: &Rebreather,
    ) -> Result<Ndl, crate::Error> {
        self.loop_no_decompression_limit_within(depth, ccr, NDL_SATURATION)
    }

    /// [`DecoModel::loop_no_decompression_limit`] over a horizon the caller
    /// chooses, as [`DecoModel::no_decompression_limit_within`].
    ///
    /// # Errors
    ///
    /// As [`DecoModel::no_decompression_limit_within`].
    pub fn loop_no_decompression_limit_within(
        &self,
        depth: Meters,
        ccr: &Rebreather,
        horizon: Minutes,
    ) -> Result<Ndl, crate::Error> {
        crate::error::nonnegative(depth.0, Field::Depth)?;
        let ambient = self.environment.ambient_at(depth);
        self.no_stop_limit(ambient, Field::Depth, Supply::Loop(*ccr), horizon)
    }

    /// [`DecoModel::loop_no_decompression_limit`] for a caller that has an
    /// absolute pressure.
    ///
    /// # Errors
    ///
    /// As [`DecoModel::no_decompression_limit_pressure`].
    pub fn loop_no_decompression_limit_pressure(
        &self,
        ambient: Bar,
        ccr: &Rebreather,
    ) -> Result<Ndl, crate::Error> {
        self.loop_no_decompression_limit_pressure_within(ambient, ccr, NDL_SATURATION)
    }

    /// [`DecoModel::loop_no_decompression_limit_within`] for a caller that has
    /// an absolute pressure.
    ///
    /// # Errors
    ///
    /// As [`DecoModel::no_decompression_limit_pressure_within`].
    pub fn loop_no_decompression_limit_pressure_within(
        &self,
        ambient: Bar,
        ccr: &Rebreather,
        horizon: Minutes,
    ) -> Result<Ndl, crate::Error> {
        crate::error::pressure(ambient, Field::AmbientPressure)?;
        self.no_stop_limit(ambient, Field::AmbientPressure, Supply::Loop(*ccr), horizon)
    }

    /// The search behind every no-decompression limit. `field` is what the
    /// caller gave for `ambient`, to name in an error.
    fn no_stop_limit(
        &self,
        ambient: Bar,
        field: Field,
        supply: Supply,
        horizon: Minutes,
    ) -> Result<Ndl, crate::Error> {
        crate::error::positive(horizon.0, Field::Duration)?;
        if self.in_decompression() {
            return Ok(Ndl::AlreadyInDecompression);
        }
        crate::error::pressure(ambient, field)?;
        let Some((clean, owing)) = self.first_owing_sample(ambient, supply, horizon)? else {
            let settled =
                horizon >= NDL_SATURATION && !self.owes_at_equilibrium(ambient, supply)?;
            return Ok(if settled {
                Ndl::Unlimited
            } else {
                Ndl::BeyondHorizon(horizon)
            });
        };
        debug_assert!(owing <= horizon, "samples stay inside the horizon");
        // An obligation starts somewhere between the two samples.
        let limit = self.last_clean_time(ambient, supply, clean, owing)?;
        Ok(Ndl::Limit(limit))
    }

    /// Close in on a time that owes no stop when a millisecond more does.
    /// `lo` owes none and `hi` owes one.
    fn last_clean_time(
        &self,
        ambient: Bar,
        supply: Supply,
        mut lo: Minutes,
        mut hi: Minutes,
    ) -> Result<Minutes, crate::Error> {
        for _ in 0..LIMIT_ITERATIONS {
            let mid = lo + Minutes((hi - lo).0 / 2);
            if mid <= lo {
                break;
            }
            if self.owes_after(ambient, mid, supply)? {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        debug_assert!(lo <= hi, "the bracket never turns inside out");
        Ok(lo)
    }

    /// Whether a further `duration` at `ambient` on `supply` would owe a stop.
    fn owes_after(
        &self,
        ambient: Bar,
        duration: Minutes,
        supply: Supply,
    ) -> Result<bool, crate::Error> {
        let mut probe = *self;
        let outcome = match supply {
            Supply::Open(gas) => probe.record_pressure(ambient, duration, gas),
            Supply::Loop(ccr) => probe.record_loop_pressure(ambient, duration, &ccr),
        };
        outcome?;
        Ok(probe.in_decompression())
    }

    /// The first sampled bottom time that owes a stop, with the sample before
    /// it, which does not. `None` if no sample up to `horizon` owes one.
    fn first_owing_sample(
        &self,
        ambient: Bar,
        supply: Supply,
        horizon: Minutes,
    ) -> Result<Option<(Minutes, Minutes)>, crate::Error> {
        let mut clean = Minutes::ZERO;
        for k in 0..NDL_SAMPLES {
            // Never backwards, however the powers of two round.
            let sample = sample_time(k, horizon).max(clean);
            debug_assert!(sample <= horizon, "samples stay inside the horizon");
            if self.owes_after(ambient, sample, supply)? {
                return Ok(Some((clean, sample)));
            }
            clean = sample;
        }
        Ok(None)
    }

    /// Whether a diver fully equilibrated at `ambient` on `supply` would owe a
    /// stop.
    fn owes_at_equilibrium(&self, ambient: Bar, supply: Supply) -> Result<bool, crate::Error> {
        let (shift, gas) = supply.drive_at(ambient);
        let mut settled = *self;
        settled.tissues = Tissues::equilibrated_internal(ambient - shift, gas);
        settled.refresh_gradient_reference();
        settled.validate()?;
        Ok(settled.in_decompression())
    }

    /// Whether the diver may ascend to `altitude` without exceeding their
    /// ceiling. Flying after diving, or driving over a mountain pass.
    ///
    /// This answers what the *model* permits. It is not the same question as
    /// what is wise: agency guidance on flying after diving comes from chamber
    /// trials rather than from any dissolved gas model, and recommends waiting
    /// far longer than this will report. Do not use it to clear a flight.
    #[must_use]
    pub fn permits_altitude(&self, altitude: Meters) -> bool {
        atmospheric_pressure(altitude) >= self.ceiling_pressure()
    }

    /// How long the diver must stay at the surface, breathing air, before the
    /// model permits `altitude` from then on.
    ///
    /// `None` if the altitude is still refused after 6350 minutes, by when the
    /// tissues have settled: a diver who lives at this surface holds too much
    /// for a height like that.
    ///
    /// [`DecoModel::permits_altitude`] ahead of time, and with the same
    /// warning. **This is not advice on when to fly.** It is what the *model*
    /// permits, and agency guidance, which comes from chamber trials, asks for
    /// a wait of many hours where this may say minutes.
    ///
    /// The diver is taken to be at the surface already. After helium the
    /// ceiling can rise and come back down as nitrogen takes its place, so an
    /// altitude permitted now may be refused later, and that is waited out.
    /// The search samples the time ahead and could miss a refusal shorter than
    /// the gaps between samples. The wait is exact to the millisecond: one less
    /// and the altitude is refused.
    ///
    /// ```
    /// use deco_core::prelude::*;
    ///
    /// let mut model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// model.record(Meters::new(30), Minutes::new(10), Gas::AIR)?;
    /// model.record_transit(Meters::new(30), Meters::ZERO, Minutes::new(3), Gas::AIR)?;
    ///
    /// let pass = Meters::new(2400);
    /// assert!(!model.permits_altitude(pass));
    /// let wait = model.time_to_altitude(pass)?.expect("a height people live at");
    ///
    /// model.surface_interval(wait)?;
    /// assert!(model.permits_altitude(pass));
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if a projected surface interval
    /// produces an invalid state.
    pub fn time_to_altitude(&self, altitude: Meters) -> Result<Option<Minutes>, crate::Error> {
        self.time_to_altitude_within(altitude, NDL_SATURATION)
    }

    /// [`DecoModel::time_to_altitude`] over a horizon the caller chooses.
    /// `None` then means only that the altitude is still refused at the end of
    /// it.
    ///
    /// # Errors
    ///
    /// As [`DecoModel::time_to_altitude`], and
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a horizon that is not positive.
    pub fn time_to_altitude_within(
        &self,
        altitude: Meters,
        horizon: Minutes,
    ) -> Result<Option<Minutes>, crate::Error> {
        crate::error::positive(horizon.0, Field::Duration)?;
        let ambient = atmospheric_pressure(altitude);
        let Some((blocked, clear)) = self.last_blocked_sample(ambient, horizon)? else {
            return Ok(None);
        };
        debug_assert!(clear <= horizon, "samples stay inside the horizon");
        let wait = self.first_clear_wait(ambient, blocked, clear)?;
        Ok(Some(wait))
    }

    /// The last sampled wait whose ceiling is still deeper than `ambient`, with
    /// the sample after it. Both are zero if there is none, and the result is
    /// `None` if it is the horizon.
    fn last_blocked_sample(
        &self,
        ambient: Bar,
        horizon: Minutes,
    ) -> Result<Option<(Minutes, Minutes)>, crate::Error> {
        let mut blocked = Minutes::ZERO;
        let mut clear = Minutes::ZERO;
        let mut waiting = self.ceiling_pressure() > ambient;
        let mut sample = Minutes::ZERO;
        for k in 0..NDL_SAMPLES {
            // Never backwards, however the powers of two round.
            sample = sample_time(k, horizon).max(sample);
            debug_assert!(sample <= horizon, "samples stay inside the horizon");
            if self.blocked_after(ambient, sample)? {
                waiting = true;
                blocked = sample;
            } else if waiting {
                waiting = false;
                clear = sample;
            }
        }
        Ok(if waiting {
            None
        } else {
            Some((blocked, clear))
        })
    }

    /// Close in on the wait that brings the ceiling to `ambient` when a
    /// millisecond less does not. `lo` does not and `hi` does.
    fn first_clear_wait(
        &self,
        ambient: Bar,
        mut lo: Minutes,
        mut hi: Minutes,
    ) -> Result<Minutes, crate::Error> {
        for _ in 0..LIMIT_ITERATIONS {
            let mid = lo + Minutes((hi - lo).0 / 2);
            if mid <= lo {
                break;
            }
            if self.blocked_after(ambient, mid)? {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        debug_assert!(lo <= hi, "the bracket never turns inside out");
        Ok(hi)
    }

    /// Whether the ceiling is still deeper than `ambient` after `wait` at the
    /// surface on air.
    fn blocked_after(&self, ambient: Bar, wait: Minutes) -> Result<bool, crate::Error> {
        let mut probe = *self;
        probe.surface_interval(wait)?;
        Ok(probe.ceiling_pressure() > ambient)
    }

    /// How far the leading compartment is into its M-value gradient at
    /// `ambient`, as a fraction.
    ///
    /// Zero means no compartment holds more inert gas than the ambient
    /// pressure; 1.0 means the leading compartment sits on its raw Bühlmann
    /// M-value. This is the quantity gradient factors limit, so comparing it
    /// with [`GradientFactors::high`] says how the diver stands against their
    /// own setting. Dive computers display it as a percentage: `GF99` at the
    /// current pressure, and `SurfGF` at the surface pressure, for which see
    /// [`DecoModel::surface_supersaturation`].
    ///
    /// ```
    /// use deco_core::prelude::*;
    ///
    /// let mut model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// let depth = Meters::new(30);
    /// model.record(depth, Minutes::new(10), Gas::AIR)?;
    ///
    /// // Still on-gassing at depth, and just inside the no-stop limit.
    /// let ambient = model.environment().ambient_at(depth);
    /// assert_eq!(model.supersaturation(ambient), Some(Scalar::ZERO));
    /// assert!(!model.in_decompression());
    /// let high = i64::from(model.gradient_factors().high().as_ppm());
    /// assert!(model.surface_supersaturation().as_millionths() < high);
    ///
    /// // Fifteen minutes more and surfacing would exceed GF High.
    /// model.record(depth, Minutes::new(15), Gas::AIR)?;
    /// assert!(model.in_decompression());
    /// assert!(model.surface_supersaturation().as_millionths() > high);
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// Returns `None` for a pressure that is not positive or is above
    /// [`Bar::MAX`].
    #[must_use]
    pub fn supersaturation(&self, ambient: Bar) -> Option<Scalar> {
        crate::error::pressure(ambient, Field::AmbientPressure).ok()?;
        let mut worst = Scalar::ZERO;
        for i in 0..COMPARTMENTS {
            let limit = self.tissues.m_value_internal(i, ambient, self.variant);
            let over = (self.tissues.tension_internal(i) - ambient).non_negative();
            let gradient = limit - ambient;
            debug_assert!(gradient > Bar::ZERO, "an M-value is above ambient");
            let fraction = quotient(over.0.unsigned_abs(), gradient.0.unsigned_abs());
            worst = worst.max(Scalar(fraction));
        }
        Some(worst)
    }

    /// [`DecoModel::supersaturation`] at this site's surface pressure: what
    /// the reading would be if the diver surfaced now. `SurfGF` on a dive
    /// computer.
    #[must_use]
    pub fn surface_supersaturation(&self) -> Scalar {
        // A site's surface pressure is always in range.
        self.supersaturation(self.environment.surface_pressure())
            .unwrap_or_default()
    }

    /// The gradient factor currently in force at `pressure`.
    #[must_use]
    pub fn gradient_factor_at(&self, pressure: Bar) -> Fraction {
        self.gradient_factors.at(
            pressure,
            self.effective_reference(),
            self.environment.surface_pressure(),
        )
    }

    /// Reference pressure GF Low is pinned to, falling back to the surface when
    /// no obligation has appeared yet.
    fn effective_reference(&self) -> Bar {
        self.gradient_reference
            .unwrap_or(self.environment.surface_pressure())
    }

    /// Whether some compartment holds more than GF High allows at the surface,
    /// which is what owing decompression means.
    ///
    /// The surface is where the sliding factor reaches GF High whatever the
    /// reference, so this does not depend on it.
    fn owes_at_surface(&self) -> bool {
        let surface = self.environment.surface_pressure();
        let high = self.gradient_factors.high();
        let mut owes = false;
        for i in 0..COMPARTMENTS {
            let limit = self.tissues.m_value_internal(i, surface, self.variant);
            let allowed = surface + Bar(portion((limit - surface).0, high));
            owes |= self.tissues.tension_internal(i) > allowed;
        }
        owes
    }

    /// Deepen the gradient reference if the current loading calls for it.
    ///
    /// GF Low is defined against the first stop of the ascent, so the reference
    /// is the deepest stop the loading has demanded while the diver has owed
    /// decompression. It only moves deeper while an obligation lasts. Once the
    /// diver could surface it is cleared, so an obligation that appears later
    /// in the same dive is anchored to its own first stop and not to one from
    /// a deeper part of the dive that has since been paid off.
    /// [`DecoModel::reset_gradient_reference`] clears it by hand.
    ///
    /// Afterwards the reference is at or below every compartment's GF Low
    /// ceiling, whatever it was before, which is what makes the sliding-GF
    /// ceiling well defined: `refreshReference_covers` in
    /// `verification/lean/DecoSpec/Reference.lean`.
    fn refresh_gradient_reference(&mut self) {
        let gf_low = self.gradient_factors.low();
        let surface = self.environment.surface_pressure();
        let previous = self.gradient_reference;
        let mut deepest = surface;

        for i in 0..COMPARTMENTS {
            let a = self.tissues.blended_a_internal(i, self.variant);
            let b = self.tissues.blended_b_internal(i, self.variant);
            // Solving M_gf(P) = tension for P with a fixed GF Low, which is
            // linear and so has a closed form:
            // (tension - gf a) / (1 - gf + gf / b), top and bottom times b.
            // The bottom is b + gf (1 - b): from b, at least 0.4, up to one.
            let above = self.tissues.tension_internal(i) - Bar(portion(a.0, gf_low));
            let rest = portion(i64::from(b.complement().to_bits()), gf_low);
            let bottom = i64::from(b.to_bits()).saturating_add(rest);
            let bottom = Fraction::from_bits(u32::try_from(bottom).unwrap_or(0));
            let p = Bar(divide_by_share(portion(above.0, b), bottom));
            // Never deeper than the gas held, which is where GF Low 0 puts it.
            deepest = deepest.max(p.min(self.tissues.tension_internal(i)));
        }

        if deepest > surface {
            let deeper_than_existing = match self.gradient_reference {
                Some(existing) => deepest > existing,
                None => true,
            };
            if deeper_than_existing {
                self.gradient_reference = Some(deepest);
            }
        }
        if !self.owes_at_surface() {
            self.gradient_reference = None;
        }
        debug_assert!(
            previous.is_none_or(|old| { self.gradient_reference.is_none_or(|new| new >= old) }),
            "the gradient reference deepens or is cleared"
        );
    }
}
