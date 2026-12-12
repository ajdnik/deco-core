//! Turning a ceiling into a schedule.
//!
//! A ceiling answers only half the question a diver has. It says how shallow
//! they may be right now, and says nothing about how long they must wait to go
//! shallower. Getting from one to the other is a loop: round the ceiling up to
//! the next stop increment, ascend, hold until the ceiling lifts past that
//! increment, repeat.
//!
//! Planning never mutates the live model. [`DecoModel::plan_ascent`] takes the model by
//! reference and works on a copy, so a planner running on a dive computer
//! cannot corrupt the tissue state the diver is actually relying on.

use crate::environment::Environment;
use crate::error::Field;
use crate::error::PlanError;
use crate::gas::{Gas, richest_gas_within_mod};
use crate::math::ceil;
use crate::model::DecoModel;
use crate::oxygen::MAX_PPO2_DECO;
use crate::units::{Bar, Meters, Minutes};

/// Longest a single stop may run before the planner gives up.
const MAX_STOP_MINUTES: u32 = 600;

/// Largest iteration budget [`AscentConfig::validate`] accepts.
///
/// Each iteration is one ceiling evaluation plus at most one minute of model
/// time, so this caps the worst-case cost of a single [`DecoModel::plan_ascent`] call
/// regardless of configuration. Ten times the default budget.
pub const MAX_PLAN_ITERATIONS: u32 = 100_000;

/// Iteration budget of [`AscentConfig::default`].
const DEFAULT_MAX_ITERATIONS: u32 = 10_000;

// The defaults must pass validation, and the per-stop cap must be reachable
// within any budget that can complete a realistic schedule.
const _: () = assert!(
    DEFAULT_MAX_ITERATIONS > 0 && DEFAULT_MAX_ITERATIONS <= MAX_PLAN_ITERATIONS,
    "the default budget must pass validation"
);
const _: () = assert!(
    MAX_STOP_MINUTES < DEFAULT_MAX_ITERATIONS,
    "the default budget must allow a maximum-length stop"
);

/// One decompression stop.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct Stop {
    /// Depth of the stop.
    pub depth: Meters,
    /// How long to remain there.
    pub duration: Minutes,
    /// The gas the planner selected for this stop.
    pub gas: Gas,
}

impl Default for Stop {
    fn default() -> Self {
        Stop {
            depth: Meters::ZERO,
            duration: Minutes::ZERO,
            gas: Gas::AIR,
        }
    }
}

/// Knobs for the ascent.
///
/// | Setting | Default | |
/// |---|---|---|
/// | `stop_interval` | 3 m | Spacing between stops. |
/// | `last_stop` | 3 m | Shallowest stop scheduled. Some divers prefer 6 m. |
/// | `ascent_rate` | 10 | Metres per minute. |
/// | `max_ppo2` | 1.6 bar | Oxygen limit used when choosing decompression gases. |
/// | `gas_switch_tolerance` | 0.3 m | How far past its MOD a gas may still be selected. |
/// | `max_iterations` | 10 000 | Total loop iterations, including one-minute holds. |
///
/// Each setting has a getter of the same name and a `with_*` builder.
/// [`AscentConfig::validate`] rejects values that are out of range.
///
/// Start from [`AscentConfig::default`] and adjust with the `with_*` methods:
///
/// ```
/// use deco_core::{AscentConfig, Meters};
///
/// let config = AscentConfig::default()
///     .with_ascent_rate(9.0)
///     .with_last_stop(Meters::new(6.0));
/// assert!(config.validate().is_ok());
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AscentConfig {
    /// Total loop iterations, including one-minute holds. Default: 10000,
    /// at most [`MAX_PLAN_ITERATIONS`].
    pub(crate) max_iterations: u32,
    /// Spacing between stops. Conventionally 3 m.
    pub(crate) stop_interval: Meters,
    /// Ascent rate in metres per minute. 10 is the common technical figure;
    /// recreational training caps it at 18.
    pub(crate) ascent_rate: f64,
    /// Oxygen partial pressure ceiling used when choosing decompression gases.
    /// Defaults to 1.6 bar, the resting limit, which is what puts pure oxygen
    /// at 6 m.
    pub(crate) max_ppo2: Bar,
    /// Shallowest stop the planner will schedule. Usually equal to
    /// `stop_interval`, but some divers prefer a 6 m last stop.
    pub(crate) last_stop: Meters,
    /// How far past its maximum operating depth a gas may still be selected.
    ///
    /// Defaults to 10% of a stop increment, which is what keeps oxygen usable
    /// at the 6 m stop when the environment uses a physically derived seawater
    /// density rather than the conventional 10 m per bar. Subsurface applies
    /// the same allowance as a rounding rule on the switch depth.
    pub(crate) gas_switch_tolerance: Meters,
}

impl Default for AscentConfig {
    fn default() -> Self {
        AscentConfig {
            max_iterations: DEFAULT_MAX_ITERATIONS,
            stop_interval: Meters::new(3.0),
            ascent_rate: 10.0,
            max_ppo2: MAX_PPO2_DECO,
            last_stop: Meters::new(3.0),
            gas_switch_tolerance: Meters::new(0.3),
        }
    }
}

impl AscentConfig {
    /// Total loop iterations, including one-minute holds.
    #[must_use]
    pub const fn max_iterations(&self) -> u32 {
        self.max_iterations
    }

    /// Spacing between stops.
    #[must_use]
    pub const fn stop_interval(&self) -> Meters {
        self.stop_interval
    }

    /// Ascent rate in metres per minute.
    #[must_use]
    pub const fn ascent_rate(&self) -> f64 {
        self.ascent_rate
    }

    /// Oxygen partial pressure ceiling used when choosing decompression gases.
    #[must_use]
    pub const fn max_ppo2(&self) -> Bar {
        self.max_ppo2
    }

    /// Shallowest stop the planner will schedule.
    #[must_use]
    pub const fn last_stop(&self) -> Meters {
        self.last_stop
    }

    /// How far past its maximum operating depth a gas may still be selected.
    #[must_use]
    pub const fn gas_switch_tolerance(&self) -> Meters {
        self.gas_switch_tolerance
    }

    /// Set the total loop iteration budget.
    #[must_use]
    pub const fn with_max_iterations(mut self, max_iterations: u32) -> Self {
        self.max_iterations = max_iterations;
        self
    }

    /// Set the spacing between stops.
    #[must_use]
    pub const fn with_stop_interval(mut self, stop_interval: Meters) -> Self {
        self.stop_interval = stop_interval;
        self
    }

    /// Set the ascent rate in metres per minute.
    #[must_use]
    pub const fn with_ascent_rate(mut self, ascent_rate: f64) -> Self {
        self.ascent_rate = ascent_rate;
        self
    }

    /// Set the oxygen partial pressure ceiling used to choose deco gases.
    #[must_use]
    pub const fn with_max_ppo2(mut self, max_ppo2: Bar) -> Self {
        self.max_ppo2 = max_ppo2;
        self
    }

    /// Set the shallowest stop the planner will schedule.
    #[must_use]
    pub const fn with_last_stop(mut self, last_stop: Meters) -> Self {
        self.last_stop = last_stop;
        self
    }

    /// Set how far past its MOD a gas may still be selected.
    #[must_use]
    pub const fn with_gas_switch_tolerance(mut self, gas_switch_tolerance: Meters) -> Self {
        self.gas_switch_tolerance = gas_switch_tolerance;
        self
    }

    /// Reject invalid settings before planning.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) naming the first setting that is out of range:
    /// non-positive or non-finite distances, rate or pressure, a negative gas
    /// switch tolerance, or an iteration budget of zero or above
    /// [`MAX_PLAN_ITERATIONS`].
    pub fn validate(&self) -> Result<(), crate::Error> {
        crate::error::positive(self.stop_interval.get(), Field::StopInterval)?;
        crate::error::positive(self.ascent_rate, Field::AscentRate)?;
        crate::error::positive(self.max_ppo2.get(), Field::MaxPpo2)?;
        crate::error::positive(self.last_stop.get(), Field::LastStop)?;
        crate::error::nonnegative(self.gas_switch_tolerance.get(), Field::GasSwitchTolerance)?;
        if self.max_iterations == 0 || self.max_iterations > MAX_PLAN_ITERATIONS {
            return Err(crate::Error::InvalidInput(Field::MaxIterations));
        }
        Ok(())
    }
}

/// What an ascent came to.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct AscentSummary<'a> {
    /// The stops written, in ascent order: the filled prefix of the buffer
    /// passed to [`DecoModel::plan_ascent`].
    pub stops: &'a [Stop],
    /// Total time from leaving the bottom to breaking the surface, stops and
    /// travel together. This is the `TTS` a dive computer displays.
    pub time_to_surface: Minutes,
    /// Time spent stopped, excluding travel.
    pub stop_time: Minutes,
}

/// Round a ceiling up to the next stop increment.
///
/// ```
/// use deco_core::{Meters, next_stop_depth};
///
/// let stop = next_stop_depth(Meters::new(7.2), Meters::new(3.0));
/// assert_eq!(stop, Meters::new(9.0));
/// ```
#[must_use]
pub fn next_stop_depth(ceiling: Meters, interval: Meters) -> Meters {
    let step = interval.get();
    if !crate::math::is_positive(step) {
        return ceiling.non_negative();
    }
    let depth = Meters::new(ceil(ceiling.get() / step) * step).non_negative();
    debug_assert!(depth.get() >= 0.0, "non_negative maps NaN to zero");
    depth
}

// Keep resource checks shared with the proof harnesses, in their original order.
pub(crate) fn spend_iteration(budget: &mut u32) -> Result<(), PlanError> {
    let before = *budget;
    *budget = budget.checked_sub(1).ok_or(PlanError::BudgetExceeded)?;
    debug_assert!(*budget < before, "every iteration spends budget");
    Ok(())
}

pub(crate) fn check_hold_budget(minutes: u32, budget: &mut u32) -> Result<(), PlanError> {
    if minutes >= MAX_STOP_MINUTES {
        return Err(PlanError::StopTooLong);
    }
    spend_iteration(budget)
}

impl DecoModel {
    /// Compute the decompression schedule for surfacing from `from_depth`.
    ///
    /// Writes stops into `out` and returns a summary. Stops that come out at zero
    /// minutes are not written: they are increments the ceiling had already lifted
    /// past by the time the diver arrived, which is common near the start of an
    /// ascent and is exactly why a schedule rarely begins at the depth the ceiling
    /// predicted while the diver was still on the bottom.
    ///
    /// `self` is not modified. On error, discard the output buffer: it may
    /// contain an incomplete prefix of the attempted schedule.
    ///
    /// # How it works
    ///
    /// 1. Round the ceiling up to the next stop increment, never shallower
    ///    than `last_stop` unless the surface is reachable.
    /// 2. Travel there at `ascent_rate`, on the richest gas usable at the depth
    ///    being left. Travel is integrated with Schreiner's equation.
    /// 3. Switch to the richest gas usable at the stop and hold, one minute at
    ///    a time, until the ceiling lifts past the next increment. From the
    ///    last stop the next move is the surface, so the whole remaining
    ///    obligation is discharged there.
    /// 4. Repeat until the diver surfaces.
    ///
    /// Gases are chosen with [`richest_gas_within_mod`], by upper MOD only. A
    /// hypoxic mix in the list is selected wherever it is the richest within
    /// its MOD. The planner models open-circuit ascents; it does not model a
    /// rebreather setpoint.
    ///
    /// # Sizing the buffer
    ///
    /// Nothing is allocated, so the caller chooses the capacity. One stop per
    /// `stop_interval` from the first stop to the surface is the upper bound:
    /// 16 slots cover a first stop at 48 m with the default 3 m spacing. A
    /// buffer that is too short fails with [`PlanError::BufferTooSmall`] rather
    /// than truncating the schedule.
    ///
    /// # Example
    ///
    /// ```
    /// use deco_core::prelude::*;
    ///
    /// let mut model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// let depth = Meters::new(40.0);
    /// model.record(depth, Minutes::new(25.0), Gas::AIR)?;
    /// let before = model;
    ///
    /// let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    /// let mut stops = [Stop::default(); 16];
    /// let plan = model.plan_ascent(depth, &gases, &AscentConfig::default(), &mut stops)?;
    ///
    /// // Stops come back in ascent order, finishing on the richest gas.
    /// assert!(plan.stops.windows(2).all(|pair| pair[0].depth > pair[1].depth));
    /// assert_eq!(plan.stops.last().map(|stop| stop.gas), Some(Gas::OXYGEN));
    /// assert!(plan.time_to_surface > plan.stop_time);
    ///
    /// // The live model is untouched.
    /// assert_eq!(model, before);
    ///
    /// let mut too_small = [Stop::default(); 1];
    /// let result = model.plan_ascent(depth, &gases, &AscentConfig::default(), &mut too_small);
    /// assert_eq!(result.unwrap_err(), PlanError::BufferTooSmall);
    /// # Ok::<(), PlanError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Returns [`PlanError`] when the inputs are invalid, no gas is usable at some
    /// depth, the output buffer is too short, or a resource limit is reached. The
    /// variants document each case.
    pub fn plan_ascent<'o>(
        &self,
        from_depth: Meters,
        gases: &[Gas],
        config: &AscentConfig,
        out: &'o mut [Stop],
    ) -> Result<AscentSummary<'o>, PlanError> {
        // Reject a request before any planning work, in the documented order.
        // Kept inline: Kani prunes the rest of the body after these returns.
        config.validate()?;
        crate::error::nonnegative(from_depth.get(), Field::StartingDepth)?;
        self.validate()?;
        if from_depth < self.ceiling() {
            return Err(PlanError::AboveCeiling);
        }
        if gases.is_empty() {
            return Err(PlanError::NoGases);
        }
        let env = *self.environment();
        let mut probe = *self;
        let mut depth = from_depth;
        let mut budget = config.max_iterations;
        let (mut written, mut stop_time, mut travel_time) = (0usize, 0.0f64, 0.0f64);
        // State stays in locals, not a struct of references, to keep the Kani
        // planner proofs tractable.
        // bound: every pass spends budget, capped at `MAX_PLAN_ITERATIONS`.
        loop {
            spend_iteration(&mut budget)?;
            let target = next_target(probe.ceiling(), depth, config)?;
            // Travel on the best gas breathable at the depth being left.
            let travel_gas = best_gas(gases, depth, config, &env)?;
            let leg = Minutes::new((depth.get() - target.get()) / config.ascent_rate);
            debug_assert!(leg.get() >= 0.0, "travel legs only go up");
            probe.record_transit(depth, target, leg, travel_gas)?;
            travel_time += leg.get();
            depth = target;
            if depth.get() <= 0.0 {
                break;
            }
            // At the stop, switch to the richest gas this depth allows.
            let stop_gas = best_gas(gases, depth, config, &env)?;
            let next_up = next_up(depth, config)?;
            let mut minutes = 0u32;
            // bound: `MAX_STOP_MINUTES` and the shared budget, both checked per minute.
            while probe.ceiling().get() > next_up {
                check_hold_budget(minutes, &mut budget)?;
                probe.record(depth, Minutes::new(1.0), stop_gas)?;
                minutes = minutes.saturating_add(1);
            }
            if minutes > 0 {
                let stop = Stop {
                    depth,
                    duration: Minutes::new(f64::from(minutes)),
                    gas: stop_gas,
                };
                written = write_stop(out, written, stop)?;
                stop_time += stop.duration.get();
            }
        }
        summarize(&probe, out, written, stop_time, travel_time)
    }
}

/// Store `stop` at index `written` and return the new count.
fn write_stop(out: &mut [Stop], written: usize, stop: Stop) -> Result<usize, PlanError> {
    let slot = out.get_mut(written).ok_or(PlanError::BufferTooSmall)?;
    *slot = stop;
    let written = written.saturating_add(1);
    debug_assert!(written <= out.len(), "never write past the buffer");
    Ok(written)
}

/// Confirm the diver surfaced clean and summarise the schedule.
fn summarize<'o>(
    probe: &DecoModel,
    out: &'o [Stop],
    written: usize,
    stop_time: f64,
    travel_time: f64,
) -> Result<AscentSummary<'o>, PlanError> {
    if probe.in_decompression() {
        return Err(PlanError::NoProgress);
    }
    let total = stop_time + travel_time;
    if !total.is_finite() {
        return Err(crate::Error::NumericalFailure.into());
    }
    debug_assert!(stop_time <= total, "travel time is never negative");
    Ok(AscentSummary {
        stops: written_prefix(out, written),
        time_to_surface: Minutes::new(total),
        stop_time: Minutes::new(stop_time),
    })
}

/// The richest gas usable at `depth`.
fn best_gas(
    gases: &[Gas],
    depth: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<Gas, PlanError> {
    richest_gas_within_mod(
        gases,
        depth,
        config.max_ppo2,
        config.gas_switch_tolerance,
        env,
    )
    .ok_or(PlanError::NoGasWithinMod)
}

/// Where `ceiling` says to go next from `depth`: rounded to the stop grid,
/// never shallower than the last stop unless clear to surface, never deeper
/// than the diver already is.
fn next_target(ceiling: Meters, depth: Meters, config: &AscentConfig) -> Result<Meters, PlanError> {
    let mut target = next_stop_depth(ceiling, config.stop_interval);
    if target.get() > 0.0 && target.get() < config.last_stop.get() {
        target = config.last_stop;
    }
    if !target.is_finite() {
        return Err(crate::Error::NumericalFailure.into());
    }
    if target > depth {
        target = depth;
    }
    debug_assert!(target <= depth, "target is never deeper than the diver");
    debug_assert!(target.get() >= 0.0, "target is never above the surface");
    Ok(target)
}

/// Where the diver goes when the stop at `depth` clears. One increment up
/// normally, but from the last stop the next move is the surface, so the whole
/// remaining obligation has to be discharged there. Getting this wrong for a
/// `last_stop` deeper than `stop_interval` means surfacing through a live
/// ceiling.
fn next_up(depth: Meters, config: &AscentConfig) -> Result<f64, PlanError> {
    let depth = depth.get();
    let next_up = if depth <= config.last_stop.get() {
        0.0
    } else {
        (depth - config.stop_interval.get()).max(0.0)
    };
    if next_up >= depth {
        return Err(PlanError::NoProgress);
    }
    debug_assert!(next_up >= 0.0, "next stop is never above the surface");
    Ok(next_up)
}

/// The first `written` entries of `out`. The planner never writes past the
/// buffer, so the empty fallback is unreachable; it keeps this panic-free.
pub(crate) fn written_prefix(out: &[Stop], written: usize) -> &[Stop] {
    debug_assert!(written <= out.len(), "never write past the buffer");
    out.get(..written).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Environment;

    #[test]
    fn next_stop_depth_rounds_up_to_the_grid() {
        let three = Meters::new(3.0);
        assert_eq!(next_stop_depth(Meters::new(4.1), three), Meters::new(6.0));
        assert_eq!(next_stop_depth(Meters::new(6.0), three), Meters::new(6.0));
        assert_eq!(next_stop_depth(Meters::ZERO, three), Meters::ZERO);
        assert_eq!(next_stop_depth(Meters::new(-2.0), three), Meters::ZERO);
        // A degenerate interval falls back to the raw ceiling.
        assert_eq!(
            next_stop_depth(Meters::new(4.1), Meters::ZERO),
            Meters::new(4.1)
        );
        assert_eq!(next_stop_depth(Meters::new(f64::NAN), three), Meters::ZERO);
    }

    #[test]
    fn spend_iteration_counts_down_then_fails() {
        let mut budget = 2;
        assert_eq!(spend_iteration(&mut budget), Ok(()));
        assert_eq!(spend_iteration(&mut budget), Ok(()));
        assert_eq!(budget, 0);
        assert_eq!(spend_iteration(&mut budget), Err(PlanError::BudgetExceeded));
        assert_eq!(budget, 0);
    }

    #[test]
    fn hold_cap_is_checked_before_the_budget() {
        let mut budget = 0;
        assert_eq!(
            check_hold_budget(MAX_STOP_MINUTES, &mut budget),
            Err(PlanError::StopTooLong)
        );
        assert_eq!(
            check_hold_budget(MAX_STOP_MINUTES - 1, &mut budget),
            Err(PlanError::BudgetExceeded)
        );
    }

    #[test]
    fn written_prefix_is_the_start_of_the_buffer() {
        let buffer = [Stop::default(); 3];
        assert_eq!(written_prefix(&buffer, 0).len(), 0);
        let prefix = written_prefix(&buffer, 2);
        assert_eq!(prefix.len(), 2);
        assert_eq!(prefix.as_ptr(), buffer.as_ptr());
    }

    #[test]
    fn next_up_steps_one_interval_or_surfaces_from_the_last_stop() {
        let config = AscentConfig::default().with_last_stop(Meters::new(6.0));
        assert_eq!(next_up(Meters::new(12.0), &config), Ok(9.0));
        assert_eq!(next_up(Meters::new(6.0), &config), Ok(0.0));
        assert_eq!(next_up(Meters::new(4.0), &config), Ok(0.0));
    }

    #[test]
    fn next_target_rounds_respects_last_stop_and_never_descends() {
        let config = AscentConfig::default().with_last_stop(Meters::new(6.0));
        let deep = Meters::new(30.0);
        assert_eq!(next_target(Meters::ZERO, deep, &config), Ok(Meters::ZERO));
        assert_eq!(
            next_target(Meters::new(1.0), deep, &config),
            Ok(Meters::new(6.0))
        );
        assert_eq!(
            next_target(Meters::new(7.0), deep, &config),
            Ok(Meters::new(9.0))
        );
        // Never deeper than the diver already is.
        assert_eq!(
            next_target(Meters::new(7.0), Meters::new(8.0), &config),
            Ok(Meters::new(8.0))
        );
        assert_eq!(
            next_target(Meters::new(f64::INFINITY), deep, &config),
            Err(PlanError::Calculation(crate::Error::NumericalFailure))
        );
    }

    #[test]
    fn write_stop_fills_in_order_and_refuses_overflow() {
        let mut out = [Stop::default(); 1];
        let stop = Stop {
            depth: Meters::new(6.0),
            ..Stop::default()
        };
        assert_eq!(write_stop(&mut out, 0, stop), Ok(1));
        assert_eq!(out.first().map(|s| s.depth), Some(Meters::new(6.0)));
        assert_eq!(
            write_stop(&mut out, 1, stop),
            Err(PlanError::BufferTooSmall)
        );
    }

    #[test]
    fn summarize_rejects_a_dirty_surface_or_non_finite_times() {
        let clean = DecoModel::new(
            Environment::default(),
            crate::Variant::C,
            crate::GradientFactors::default(),
        );
        let mut loaded = clean;
        loaded
            .record(Meters::new(40.0), Minutes::new(30.0), Gas::AIR)
            .unwrap();
        assert_eq!(
            summarize(&loaded, &[], 0, 0.0, 0.0),
            Err(PlanError::NoProgress)
        );
        assert_eq!(
            summarize(&clean, &[], 0, f64::INFINITY, 0.0),
            Err(PlanError::Calculation(crate::Error::NumericalFailure))
        );
        let summary = summarize(&clean, &[], 0, 2.0, 3.0).unwrap();
        assert_eq!(summary.time_to_surface, Minutes::new(5.0));
        assert_eq!(summary.stop_time, Minutes::new(2.0));
    }

    #[test]
    fn best_gas_reports_when_nothing_is_usable() {
        let config = AscentConfig::default();
        let env = Environment::default();
        assert_eq!(
            best_gas(&[Gas::OXYGEN], Meters::new(30.0), &config, &env),
            Err(PlanError::NoGasWithinMod)
        );
        assert_eq!(
            best_gas(&[Gas::AIR, Gas::OXYGEN], Meters::new(5.0), &config, &env),
            Ok(Gas::OXYGEN)
        );
    }
}
