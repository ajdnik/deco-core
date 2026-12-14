//! The model a dive computer or planner drives.

use crate::ccr::Rebreather;
use crate::environment::{Environment, atmospheric_pressure};
use crate::error::Field;
use crate::gas::Gas;
use crate::gradient::GradientFactors;
use crate::math;
use crate::oxygen::OxygenExposure;
use crate::tables::{COMPARTMENTS, Variant};
use crate::tissue::Tissues;
use crate::units::{Bar, Meters, Minutes};

/// Iterations of the ceiling bisection.
///
/// The gradient factor ceiling has a closed form (the allowed tension is
/// quadratic in pressure once the sliding factor is substituted in), but the
/// bisection is short, obviously correct, and cannot produce a complex root or
/// pick the wrong branch. Thirty halvings of a 0..4 bar bracket land inside a
/// nanobar, far below anything the model means. At 16 compartments this is
/// under a thousand floating point operations per query, which is nothing even
/// on a microcontroller sampling once a second.
const CEILING_ITERATIONS: u32 = 30;

/// Bottom time by which every compartment has reached equilibrium, as far as
/// the no-decompression search is concerned.
///
/// Ten half-times of the slowest compartment (635 minutes), which leaves every
/// tension within 0.1% of its final value. About four and a half days.
const NDL_SATURATION_MINUTES: f64 = 6350.0;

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

/// Breaks from a stop gas: so long on it, so long on the break gas, and round
/// again. Periods are in minutes.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Breaks {
    pub(crate) on: f64,
    pub(crate) off: f64,
    pub(crate) gas: Gas,
}

/// Most periods one stop can be cut into: a stop of the longest length the
/// planner allows, in periods of the shortest length it allows.
const MAX_BREAK_PERIODS: u32 = crate::plan::MAX_STOP_MINUTES;

/// Most slices a depth change is cut into for the oxygen clocks.
const MAX_OXYGEN_SLICES: u32 = 64;

/// Oxygen pressure range one slice of a depth change may cover, in bar.
const OXYGEN_SLICE_BAR: f64 = 0.05;

/// How many slices to charge a depth change in, from the oxygen pressure at
/// its two ends.
///
/// The CNS limit falls so fast near the top of its table, and faster past it,
/// that charging a leg at its mean pressure understates it. One slice per
/// 0.05 bar keeps a leg from 0.5 to 2 bar within a few percent of the same
/// leg taken in thousands of steps. A leg at one oxygen pressure, which is
/// most of a rebreather dive, is a single slice.
pub(crate) fn oxygen_slices(from: Bar, to: Bar) -> u32 {
    let range = math::abs(to.get() - from.get());
    let wanted = math::ceil(range / OXYGEN_SLICE_BAR);
    let mut slices = 1;
    // NaN compares false and leaves a single slice.
    if wanted > 1.0 {
        slices = MAX_OXYGEN_SLICES;
    }
    if wanted < f64::from(MAX_OXYGEN_SLICES) && wanted > 1.0 {
        // In range, so the conversion is exact.
        slices = wanted as u32;
    }
    debug_assert!(
        (1..=MAX_OXYGEN_SLICES).contains(&slices),
        "a leg is charged in a bounded number of slices"
    );
    slices
}

/// Outcome of a bounded no-decompression search.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Ndl {
    /// A decompression obligation already exists.
    AlreadyInDecompression,
    /// Calculated limit within the search horizon.
    Limit(Minutes),
    /// No limit found within this horizon; this is not unlimited time.
    BeyondHorizon(Minutes),
    /// No limit exists: the search ran to equilibrium without finding an
    /// obligation, and a diver fully equilibrated at this depth on this gas
    /// owes nothing either.
    ///
    /// This is what the model permits. It is not a statement about oxygen
    /// exposure, gas supply, or how well the model describes very long dives.
    Unlimited,
}
/// Complete restart state. Restore with [`DecoModel::restore`].
///
/// Plain `Copy` data with no references. It includes the gradient reference,
/// without which a model restored mid-ascent would compute a different ceiling
/// from the one the diver was following. See the
/// [persistence guide](crate::guide::persistence).
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct ModelSnapshot {
    /// Format version; currently 1.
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
/// assert!(model.record(Meters::new(-1.0), Minutes::new(1.0), Gas::AIR).is_err());
/// assert_eq!(model, before);
///
/// model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)?;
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
    /// let lake = Environment::fresh_at_altitude(Meters::new(2000.0))?;
    /// let (variant, gf) = (Variant::C, GradientFactors::MODERATE);
    /// let sea_level = Bar::STANDARD_ATMOSPHERE;
    ///
    /// let just_arrived = DecoModel::arrived_from(lake, variant, gf, sea_level, Minutes::ZERO)?;
    /// let acclimatised = DecoModel::new(lake, variant, gf);
    ///
    /// let limit = |model: &DecoModel| match model.no_decompression_limit(Meters::new(20.0), Gas::AIR) {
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
    /// `elapsed` is negative or not finite; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the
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
                .is_none_or(|p| math::not_below(p.get(), environment.surface_pressure().get())),
            "a reference is never shallower than the surface"
        );
        *self = next;
        Ok(())
    }

    /// Capture all state required to resume exactly.
    #[must_use]
    pub fn snapshot(&self) -> ModelSnapshot {
        ModelSnapshot {
            version: 1,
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
        if state.version != 1 {
            return Err(crate::Error::UnsupportedVersion);
        }
        if let Some(p) = state.gradient_reference {
            crate::error::positive(p.get(), Field::GradientReference)?;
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
            model.gradient_reference.is_none_or(|p| math::not_below(
                p.get(),
                model.environment.surface_pressure().get()
            )),
            "a restored reference is never shallower than the surface"
        );
        model.validate()?;
        Ok(model)
    }

    pub(crate) fn validate(&self) -> Result<(), crate::Error> {
        crate::error::computed(self.tissues.validate())?;
        crate::error::computed(self.oxygen.validate())?;
        // A finite ceiling pressure can still overflow when converted to a
        // depth (tensions near f64::MAX), and callers read the depth.
        let ceiling_pressure = self.ceiling_pressure();
        if !ceiling_pressure.is_finite()
            || !self.environment.depth_at(ceiling_pressure).is_finite()
            || self.gradient_reference.is_some_and(|p| !p.is_finite())
        {
            return Err(crate::Error::NumericalFailure);
        }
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
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative or non-finite depth or duration;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update would produce an invalid state.
    /// On error the model is unchanged.
    pub fn record(
        &mut self,
        depth: Meters,
        duration: Minutes,
        gas: Gas,
    ) -> Result<(), crate::Error> {
        crate::error::nonnegative(depth.get(), Field::Depth)?;
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        if duration.get() == 0.0 {
            return Ok(());
        }
        crate::error::positive(
            self.environment.ambient_at(depth).get(),
            Field::AmbientPressure,
        )?;
        debug_assert!(duration.get() > 0.0, "zero-length records returned early");
        let mut next = *self;
        next.record_unchecked(depth, duration, gas);
        next.validate()?;
        *self = next;
        Ok(())
    }

    /// The ceiling after a further `duration` at `depth` on `gas`, leaving the
    /// model as it is. What the planner asks when sizing a stop.
    pub(crate) fn ceiling_after(
        &self,
        depth: Meters,
        duration: Minutes,
        gas: Gas,
    ) -> Result<Meters, crate::Error> {
        let mut later = *self;
        later.record(depth, duration, gas)?;
        Ok(later.ceiling())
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
    /// let depth = Meters::new(30.0);
    /// let ambient = by_depth.environment().ambient_at(depth);
    /// by_depth.record(depth, Minutes::new(20.0), Gas::AIR)?;
    /// by_pressure.record_pressure(ambient, Minutes::new(20.0), Gas::AIR)?;
    /// assert_eq!(by_depth, by_pressure);
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a pressure that is not finite and positive, or a
    /// negative or non-finite duration; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update
    /// would produce an invalid state. On error the model is unchanged.
    pub fn record_pressure(
        &mut self,
        ambient: Bar,
        duration: Minutes,
        gas: Gas,
    ) -> Result<(), crate::Error> {
        crate::error::positive(ambient.get(), Field::AmbientPressure)?;
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        if duration.get() == 0.0 {
            return Ok(());
        }
        debug_assert!(duration.get() > 0.0, "zero-length records returned early");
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
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a pressure that is not finite and positive, a
    /// negative or non-finite duration, or a zero-duration move between
    /// different pressures; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update would
    /// produce an invalid state. On error the model is unchanged.
    pub fn record_transit_pressure(
        &mut self,
        from: Bar,
        to: Bar,
        duration: Minutes,
        gas: Gas,
    ) -> Result<(), crate::Error> {
        crate::error::positive(from.get(), Field::StartingPressure)?;
        crate::error::positive(to.get(), Field::EndingPressure)?;
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        if duration.get() == 0.0 {
            return if from == to {
                Ok(())
            } else {
                Err(crate::Error::InvalidInput(Field::Duration))
            };
        }
        debug_assert!(duration.get() > 0.0, "zero-length transits returned early");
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
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for negative or non-finite depths or duration, or a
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
        crate::error::nonnegative(from.get(), Field::FromDepth)?;
        crate::error::nonnegative(to.get(), Field::ToDepth)?;
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        if duration.get() == 0.0 {
            return if from == to {
                Ok(())
            } else {
                Err(crate::Error::InvalidInput(Field::Duration))
            };
        }
        crate::error::positive(
            self.environment.ambient_at(from).get(),
            Field::StartingPressure,
        )?;
        crate::error::positive(self.environment.ambient_at(to).get(), Field::EndingPressure)?;
        debug_assert!(duration.get() > 0.0, "zero-length transits returned early");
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
        // Charge oxygen in slices, each at the pressure in its middle.
        let slices = oxygen_slices(gas.ppo2(from), gas.ppo2(to));
        let slice = Minutes::new(duration.get() / f64::from(slices));
        for i in 0..slices {
            let along = (f64::from(i) + 0.5) / f64::from(slices);
            let ambient = Bar::new(from.get() + (to.get() - from.get()) * along);
            self.oxygen.expose_unchecked(gas.ppo2(ambient), slice);
        }
        self.refresh_gradient_reference();
    }

    /// A surface interval, breathing air.
    ///
    /// Off-gasses the tissues at the surface, decays the CNS clock with a
    /// [90 minute half-time](crate::CNS_HALF_TIME_MINUTES), and clears the
    /// gradient reference so the next dive's GF Low is pinned to its own first
    /// stop. OTU is a daily budget and is left alone. See
    /// [repetitive dives](crate::guide::repetitive_dives).
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative or non-finite duration;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update would produce an invalid state.
    /// On error the model is unchanged.
    pub fn surface_interval(&mut self, duration: Minutes) -> Result<(), crate::Error> {
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        if duration.get() == 0.0 {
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
    /// model.record(Meters::new(18.0), Minutes::new(40.0), Gas::AIR)?;
    /// model.surface_interval(Minutes::new(24.0 * 60.0))?;
    ///
    /// // A two hour flight the next day, then another dive day.
    /// let cabin = atmospheric_pressure(Meters::new(2400.0));
    /// let before = model.tissues().nitrogen()[15];
    /// model.surface_interval_at(cabin, Minutes::new(120.0), Gas::AIR)?;
    /// assert!(model.tissues().nitrogen()[15] < before);
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a pressure that is not finite and positive, or a
    /// negative or non-finite duration; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if the update
    /// would produce an invalid state. On error the model is unchanged.
    pub fn surface_interval_at(
        &mut self,
        ambient: Bar,
        duration: Minutes,
        gas: Gas,
    ) -> Result<(), crate::Error> {
        crate::error::positive(ambient.get(), Field::AmbientPressure)?;
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        if duration.get() == 0.0 {
            return Ok(());
        }
        debug_assert!(duration.get() > 0.0, "zero-length intervals returned early");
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
    /// let ccr = Rebreather::new(Bar::new(1.3), Gas::AIR)?;
    /// let depth = Meters::new(30.0);
    ///
    /// on_loop.record_loop(depth, Minutes::new(30.0), &ccr)?;
    /// on_air.record(depth, Minutes::new(30.0), Gas::AIR)?;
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
        crate::error::nonnegative(depth.get(), Field::Depth)?;
        self.record_loop_pressure(self.environment.ambient_at(depth), duration, ccr)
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
        crate::error::positive(ambient.get(), Field::AmbientPressure)?;
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        if duration.get() == 0.0 {
            return Ok(());
        }
        debug_assert!(duration.get() > 0.0, "zero-length records returned early");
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
        crate::error::nonnegative(from.get(), Field::FromDepth)?;
        crate::error::nonnegative(to.get(), Field::ToDepth)?;
        let from = self.environment.ambient_at(from);
        let to = self.environment.ambient_at(to);
        self.record_loop_transit_pressure(from, to, duration, ccr)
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
        crate::error::positive(from.get(), Field::StartingPressure)?;
        crate::error::positive(to.get(), Field::EndingPressure)?;
        crate::error::nonnegative(duration.get(), Field::Duration)?;
        if duration.get() == 0.0 {
            return if from == to {
                Ok(())
            } else {
                Err(crate::Error::InvalidInput(Field::Duration))
            };
        }
        debug_assert!(duration.get() > 0.0, "zero-length transits returned early");
        let mut next = *self;
        next.ramp_loop_unchecked(from, to, duration, ccr);
        next.refresh_gradient_reference();
        next.validate()?;
        *self = next;
        Ok(())
    }

    /// Load the tissues and oxygen clocks for a hold on the loop.
    fn hold_loop_unchecked(&mut self, ambient: Bar, duration: Minutes, ccr: &Rebreather) {
        let (shift, gas) = ccr.drive_at(ambient.get());
        let driving = Bar::new(ambient.get() - shift);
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
        let (start, end) = (from.get(), to.get());
        let span = math::abs(end - start);
        if !math::is_positive(span) {
            self.hold_loop_unchecked(from, duration, ccr);
            return;
        }
        // The cuts, in the order the diver meets them.
        let (shallow, deep) = (ccr.oxygen_only_below(), ccr.diluent_only_above());
        let cuts = if end > start {
            [shallow, deep]
        } else {
            [deep, shallow]
        };
        let mut at = start;
        for cut in cuts {
            let ahead = (cut > at && cut < end) || (cut < at && cut > end);
            if ahead {
                self.loop_piece_unchecked(at, cut, duration.get() / span, ccr);
                at = cut;
            }
        }
        debug_assert!(
            math::not_below(at, start.min(end)) && math::not_above(at, start.max(end)),
            "the cuts taken lie on the leg"
        );
        self.loop_piece_unchecked(at, end, duration.get() / span, ccr);
    }

    /// One piece of a loop depth change, over which the loop keeps one
    /// character. `pace` is minutes per bar.
    fn loop_piece_unchecked(&mut self, from: f64, to: f64, pace: f64, ccr: &Rebreather) {
        let minutes = Minutes::new(math::abs(to - from) * pace);
        let (shift, gas) = ccr.drive_at(from / 2.0 + to / 2.0);
        debug_assert!(
            math::not_below(minutes.get(), 0.0),
            "a piece of a leg takes time"
        );
        self.tissues.transit_unchecked(
            Bar::new(from - shift),
            Bar::new(to - shift),
            gas,
            minutes,
            self.variant,
        );
        // Oxygen is charged in slices, as on an open-circuit leg.
        let slices = oxygen_slices(ccr.loop_ppo2(Bar::new(from)), ccr.loop_ppo2(Bar::new(to)));
        let slice = Minutes::new(minutes.get() / f64::from(slices));
        for i in 0..slices {
            let along = (f64::from(i) + 0.5) / f64::from(slices);
            let ambient = Bar::new(from + (to - from) * along);
            self.oxygen.expose_unchecked(ccr.loop_ppo2(ambient), slice);
        }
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
        let (mut remaining, mut on_break, mut broken) = (duration.get(), false, 0.0);
        for _ in 0..=MAX_BREAK_PERIODS {
            if !math::is_positive(remaining) {
                break;
            }
            let (period, breathed) = if on_break {
                (breaks.off, breaks.gas)
            } else {
                (breaks.on, gas)
            };
            let spent = if period < remaining {
                period
            } else {
                remaining
            };
            next.record(depth, Minutes::new(spent), breathed)?;
            if on_break {
                broken += spent;
            }
            remaining -= spent;
            on_break = !on_break;
        }
        debug_assert!(
            !math::is_positive(remaining) || remaining.is_nan(),
            "periods of a minute or more use up any stop the planner allows"
        );
        *self = next;
        Ok(Minutes::new(broken))
    }

    /// The ceiling after a stop of `duration` at `depth` on `gas`, with
    /// breaks if any are given, leaving the model as it is.
    pub(crate) fn ceiling_after_stop(
        &self,
        depth: Meters,
        duration: Minutes,
        gas: Gas,
        breaks: Option<Breaks>,
    ) -> Result<Meters, crate::Error> {
        if breaks.is_none() {
            return self.ceiling_after(depth, duration, gas);
        }
        let mut later = *self;
        let _ = later.record_stop(depth, duration, gas, breaks)?;
        Ok(later.ceiling())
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
            .depth_at(self.tissues.controlling_pressure(self.variant))
            .non_negative()
    }

    /// The ceiling the diver must respect, with gradient factors applied.
    ///
    /// The shallowest depth any compartment permits right now. Zero means the
    /// diver may surface directly.
    #[must_use]
    pub fn ceiling(&self) -> Meters {
        self.environment
            .depth_at(self.ceiling_pressure())
            .non_negative()
    }

    /// The ceiling as an absolute pressure, with gradient factors applied.
    ///
    /// Unlike [`DecoModel::ceiling`] this is not clamped at the surface, so it
    /// can answer questions about going *above* sea level.
    #[must_use]
    pub fn ceiling_pressure(&self) -> Bar {
        let reference = self.effective_reference();
        let mut worst = f64::NEG_INFINITY;
        for i in 0..COMPARTMENTS {
            worst = math::max_or_nan(worst, self.compartment_ceiling(i, reference).get());
        }
        Bar::new(worst)
    }

    /// Whether the diver currently owes decompression.
    #[inline]
    #[must_use]
    pub fn in_decompression(&self) -> bool {
        self.ceiling_pressure().get() > self.environment.surface_pressure().get()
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
    /// match model.no_decompression_limit(Meters::new(30.0), Gas::AIR)? {
    ///     Ndl::Limit(time) => assert!(time > Minutes::new(10.0)),
    ///     other => panic!("30 m on air has a no-stop limit, got {other:?}"),
    /// }
    ///
    /// // Shallow enough, and no amount of time owes a stop.
    /// let shallow = model.no_decompression_limit(Meters::new(3.0), Gas::AIR)?;
    /// assert_eq!(shallow, Ndl::Unlimited);
    ///
    /// // A limit exists at 12 m, but it is far beyond the first two hours.
    /// let two_hours = Minutes::new(120.0);
    /// let bounded = model.no_decompression_limit_within(Meters::new(12.0), Gas::AIR, two_hours)?;
    /// assert_eq!(bounded, Ndl::BeyondHorizon(two_hours));
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative or non-finite depth;
    /// [`Error::NumericalFailure`](crate::Error::NumericalFailure) if a projected exposure produces an invalid
    /// state.
    pub fn no_decompression_limit(&self, depth: Meters, gas: Gas) -> Result<Ndl, crate::Error> {
        self.no_decompression_limit_within(depth, gas, Minutes::new(NDL_SATURATION_MINUTES))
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
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) for a negative or non-finite depth, or a horizon
    /// that is not finite and positive; [`Error::NumericalFailure`](crate::Error::NumericalFailure) if a
    /// projected exposure produces an invalid state.
    pub fn no_decompression_limit_within(
        &self,
        depth: Meters,
        gas: Gas,
        horizon: Minutes,
    ) -> Result<Ndl, crate::Error> {
        crate::error::nonnegative(depth.get(), Field::Depth)?;
        crate::error::positive(horizon.get(), Field::Duration)?;
        if self.in_decompression() {
            return Ok(Ndl::AlreadyInDecompression);
        }
        let Some((clean, owing)) = self.first_owing_sample(depth, gas, horizon.get())? else {
            let settled =
                horizon.get() >= NDL_SATURATION_MINUTES && !self.owes_at_equilibrium(depth, gas)?;
            return Ok(if settled {
                Ndl::Unlimited
            } else {
                Ndl::BeyondHorizon(horizon)
            });
        };
        // An obligation starts somewhere between the two samples.
        let (mut lo, mut hi) = (clean, owing);
        for _ in 0..CEILING_ITERATIONS {
            let mid = lo / 2.0 + hi / 2.0;
            if self.owes_after(depth, mid, gas)? {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        debug_assert!(
            (0.0..=horizon.get()).contains(&lo) && lo <= hi,
            "bisection stays inside the search horizon"
        );
        Ok(Ndl::Limit(Minutes::new(lo)))
    }

    /// Whether a further `minutes` at `depth` on `gas` would owe a stop.
    fn owes_after(&self, depth: Meters, minutes: f64, gas: Gas) -> Result<bool, crate::Error> {
        let mut probe = *self;
        probe.record(depth, Minutes::new(minutes), gas)?;
        Ok(probe.in_decompression())
    }

    /// The first sampled bottom time that owes a stop, with the sample before
    /// it, which does not. `None` if no sample up to `horizon` owes one.
    fn first_owing_sample(
        &self,
        depth: Meters,
        gas: Gas,
        horizon: f64,
    ) -> Result<Option<(f64, f64)>, crate::Error> {
        let first = if horizon < 1.0 { horizon } else { 1.0 };
        let last_index = NDL_SAMPLES.saturating_sub(1);
        let mut clean = 0.0;
        for k in 0..NDL_SAMPLES {
            let sample = if k == last_index {
                horizon
            } else {
                let position = f64::from(k) / f64::from(last_index);
                first * math::powf(horizon / first, position)
            };
            debug_assert!(
                math::not_below(sample, clean) && math::not_above(sample, horizon),
                "samples run forward to the horizon"
            );
            if self.owes_after(depth, sample, gas)? {
                return Ok(Some((clean, sample)));
            }
            clean = sample;
        }
        Ok(None)
    }

    /// Whether a diver fully equilibrated at `depth` on `gas` would owe a stop.
    fn owes_at_equilibrium(&self, depth: Meters, gas: Gas) -> Result<bool, crate::Error> {
        let ambient = self.environment.ambient_at(depth);
        let mut settled = *self;
        settled.tissues = Tissues::equilibrated_internal(ambient, gas);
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
        atmospheric_pressure(altitude).get() >= self.ceiling_pressure().get()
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
    /// let depth = Meters::new(30.0);
    /// model.record(depth, Minutes::new(10.0), Gas::AIR)?;
    ///
    /// // Still on-gassing at depth, and just inside the no-stop limit.
    /// let ambient = model.environment().ambient_at(depth);
    /// assert_eq!(model.supersaturation(ambient), 0.0);
    /// assert!(!model.in_decompression());
    /// assert!(model.surface_supersaturation() < model.gradient_factors().high());
    ///
    /// // Fifteen minutes more and surfacing would exceed GF High.
    /// model.record(depth, Minutes::new(15.0), Gas::AIR)?;
    /// assert!(model.in_decompression());
    /// assert!(model.surface_supersaturation() > model.gradient_factors().high());
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// Returns NaN for a pressure that is not positive.
    #[must_use]
    pub fn supersaturation(&self, ambient: Bar) -> f64 {
        let pressure = ambient.get();
        let mut worst = 0.0;
        for i in 0..COMPARTMENTS {
            let limit = self
                .tissues
                .m_value_internal(i, ambient, self.variant)
                .get();
            let gradient = limit - pressure;
            let fraction = if pressure > 0.0 && gradient > 0.0 {
                (self.tissues.tension_internal(i) - pressure) / gradient
            } else {
                f64::NAN
            };
            worst = math::max_or_nan(worst, fraction);
        }
        debug_assert!(
            math::not_below(worst, 0.0),
            "an undersaturated diver reads zero"
        );
        worst
    }

    /// [`DecoModel::supersaturation`] at this site's surface pressure: what
    /// the reading would be if the diver surfaced now. `SurfGF` on a dive
    /// computer.
    #[must_use]
    pub fn surface_supersaturation(&self) -> f64 {
        self.supersaturation(self.environment.surface_pressure())
    }

    /// The gradient factor currently in force at `pressure`.
    #[must_use]
    pub fn gradient_factor_at(&self, pressure: Bar) -> f64 {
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

    /// The most inert gas a compartment may hold at `pressure`, after gradient
    /// factors.
    fn allowed_tension(&self, i: usize, pressure: Bar, reference: Bar) -> f64 {
        let gf = self
            .gradient_factors
            .at(pressure, reference, self.environment.surface_pressure());
        let m = self
            .tissues
            .m_value_internal(i, pressure, self.variant)
            .get();
        pressure.get() + gf * (m - pressure.get())
    }

    /// Lowest pressure at which one compartment is within its allowance.
    ///
    /// The allowance need not rise with pressure under a sliding gradient
    /// factor, but the safe pressures are still everything from some point
    /// down, because the reference is kept at or below each compartment's
    /// GF Low ceiling. So the answer is safe, everything deeper is safe, and
    /// it is within `tension / 2^30` of the true ceiling: see
    /// `compartmentCeiling_spec` in `verification/lean/DecoSpec/CeilingSearch.lean`.
    /// Rounding in f64 admits at most `2^-31` bar of extra supersaturation
    /// (`fpCompartmentCeiling_spec` in `CeilingRounding.lean`).
    fn compartment_ceiling(&self, i: usize, reference: Bar) -> Bar {
        let tension = self.tissues.tension_internal(i);
        // A compartment never needs more pressure than the gas it is holding.
        let (mut lo, mut hi) = (0.0_f64, tension);
        for _ in 0..CEILING_ITERATIONS {
            let mid = (lo + hi) / 2.0;
            if self.allowed_tension(i, Bar::new(mid), reference) < tension {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        Bar::new(hi)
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
            let limit = self
                .tissues
                .m_value_internal(i, surface, self.variant)
                .get();
            let allowed = surface.get() + high * (limit - surface.get());
            // NaN compares false, and is caught by validation instead.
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
        let surface = self.environment.surface_pressure().get();
        let previous = self.gradient_reference;
        let mut deepest = surface;

        for i in 0..COMPARTMENTS {
            let a = self.tissues.blended_a_internal(i, self.variant);
            let b = self.tissues.blended_b_internal(i, self.variant);
            if b <= 0.0 {
                continue;
            }
            // Solving M_gf(P) = tension for P with a fixed GF Low, which is
            // linear and so has a closed form.
            let denominator = 1.0 - gf_low + gf_low / b;
            // Defensive only: published b lies in [0.4, 1]
            // (`published_coefficients_are_positive_bounded`), blending stays
            // within that range, and GF Low is in [0, 1], so the exact slope is
            // at least one (`ceilingSlope_ge_one` in the Lean specification).
            if math::abs(denominator) < f64::EPSILON {
                continue;
            }
            let p = (self.tissues.tension_internal(i) - gf_low * a) / denominator;
            if p > deepest {
                deepest = p;
            }
        }

        if deepest > surface {
            let deeper_than_existing = match self.gradient_reference {
                Some(existing) => deepest > existing.get(),
                None => true,
            };
            if deeper_than_existing {
                self.gradient_reference = Some(Bar::new(deepest));
            }
        }
        if !self.owes_at_surface() {
            self.gradient_reference = None;
        }
        debug_assert!(
            previous.is_none_or(|old| {
                self.gradient_reference
                    .is_none_or(|new| math::not_below(new.get(), old.get()))
            }),
            "the gradient reference deepens or is cleared"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validation_rejects_a_non_finite_gradient_reference() {
        let mut model = DecoModel::new(
            Environment::default(),
            Variant::C,
            GradientFactors::default(),
        );
        assert_eq!(model.validate(), Ok(()));
        model.gradient_reference = Some(Bar::new(f64::NAN));
        assert_eq!(model.validate(), Err(crate::Error::NumericalFailure));
    }
}
