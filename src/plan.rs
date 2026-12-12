//! Turning a ceiling into a schedule.
//!
//! A ceiling answers only half the question a diver has. It says how shallow
//! they may be right now, and says nothing about how long they must wait to go
//! shallower. Getting from one to the other is a loop: round the ceiling up to
//! the next stop increment, ascend, hold until the ceiling lifts past that
//! increment, repeat.
//!
//! Planning never mutates the live model. [`plan_ascent`] takes the model by
//! reference and works on a copy, so a planner running on a dive computer
//! cannot corrupt the tissue state the diver is actually relying on.

use crate::gas::{richest_gas_within_mod, Gas};
use crate::math::ceil;
use crate::model::DecoModel;
use crate::oxygen::MAX_PPO2_DECO;
use crate::units::{Bar, Meters, Minutes};

/// Longest a single stop may run before the planner gives up.
const MAX_STOP_MINUTES: u32 = 600;

/// Why a plan could not be produced.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlanError {
    /// Invalid input or numerical failure.
    Calculation(crate::Error),
    /// Starting position is above the model ceiling.
    AboveCeiling,
    /// The total iteration budget was exhausted.
    BudgetExceeded,
    /// Floating point arithmetic prevented progress.
    NoProgress,
    /// The output slice was too short. The schedule needed more stops than it
    /// had room for; retry with a larger buffer.
    BufferTooSmall,
    /// No gas in the set met the upper MOD limit at some ascent depth.
    NoGasWithinMod,
    /// A stop ran past the planner's internal cap of 600 minutes without the
    /// ceiling lifting, a computational limit, not a physiological conclusion.
    StopTooLong,
    /// The gas list was empty.
    NoGases,
}

impl core::fmt::Display for PlanError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Calculation(e) => e.fmt(f),
            Self::AboveCeiling => f.write_str("starting depth is above the ceiling"),
            Self::BudgetExceeded => f.write_str("planner iteration budget exhausted"),
            Self::NoProgress => f.write_str("planner made no progress"),
            PlanError::BufferTooSmall => f.write_str("output buffer too small for this schedule"),
            PlanError::NoGasWithinMod => {
                f.write_str("no gas meets upper MOD limit at some ascent depth")
            }
            PlanError::StopTooLong => f.write_str("stop exceeded the maximum permitted length"),
            PlanError::NoGases => f.write_str("no gases supplied"),
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for PlanError {}

/// One decompression stop.
#[derive(Debug, Clone, Copy, PartialEq)]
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
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AscentConfig {
    /// Total loop iterations, including one-minute holds. Default: 10000.
    pub max_iterations: u32,
    /// Spacing between stops. Conventionally 3 m.
    pub stop_interval: Meters,
    /// Ascent rate in metres per minute. 10 is the common technical figure;
    /// recreational training caps it at 18.
    pub ascent_rate: f64,
    /// Oxygen partial pressure ceiling used when choosing decompression gases.
    /// Defaults to 1.6 bar, the resting limit, which is what puts pure oxygen
    /// at 6 m.
    pub max_ppo2: Bar,
    /// Shallowest stop the planner will schedule. Usually equal to
    /// `stop_interval`, but some divers prefer a 6 m last stop.
    pub last_stop: Meters,
    /// How far past its maximum operating depth a gas may still be selected.
    ///
    /// Defaults to 10% of a stop increment, which is what keeps oxygen usable
    /// at the 6 m stop when the environment uses a physically derived seawater
    /// density rather than the conventional 10 m per bar. Subsurface applies
    /// the same allowance as a rounding rule on the switch depth.
    pub gas_switch_tolerance: Meters,
}

impl Default for AscentConfig {
    fn default() -> Self {
        AscentConfig {
            max_iterations: 10000,
            stop_interval: Meters::new(3.0),
            ascent_rate: 10.0,
            max_ppo2: MAX_PPO2_DECO,
            last_stop: Meters::new(3.0),
            gas_switch_tolerance: Meters::new(0.3),
        }
    }
}

impl From<crate::Error> for PlanError {
    fn from(error: crate::Error) -> Self {
        Self::Calculation(error)
    }
}
impl AscentConfig {
    /// Reject invalid settings before planning.
    pub fn validate(&self) -> Result<(), crate::Error> {
        crate::error::positive(self.stop_interval.get(), "stop interval")?;
        crate::error::positive(self.ascent_rate, "ascent rate")?;
        crate::error::positive(self.max_ppo2.get(), "maximum oxygen pressure")?;
        crate::error::positive(self.last_stop.get(), "last stop")?;
        crate::error::nonnegative(self.gas_switch_tolerance.get(), "gas switch tolerance")?;
        if self.max_iterations == 0 {
            return Err(crate::Error::InvalidInput("iteration budget"));
        }
        Ok(())
    }
}

/// What an ascent came to.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AscentSummary {
    /// How many entries of the output slice were written.
    pub stop_count: usize,
    /// Total time from leaving the bottom to breaking the surface, stops and
    /// travel together. This is the `TTS` a dive computer displays.
    pub time_to_surface: Minutes,
    /// Time spent stopped, excluding travel.
    pub stop_time: Minutes,
}

impl AscentSummary {
    /// Written stops on success; returns None if given an undersized buffer.
    pub fn stops<'a>(&self, buffer: &'a [Stop]) -> Option<&'a [Stop]> {
        buffer.get(..self.stop_count)
    }
}

/// Round a ceiling up to the next stop increment.
#[inline]
pub fn next_stop_depth(ceiling: Meters, interval: Meters) -> Meters {
    let step = interval.get();
    if !crate::math::is_positive(step) {
        return ceiling.non_negative();
    }
    Meters::new(ceil(ceiling.get() / step) * step).non_negative()
}

// Keep resource checks shared with the proof harnesses, in their original order.
pub(crate) fn spend_iteration(budget: &mut u32) -> Result<(), PlanError> {
    *budget = budget.checked_sub(1).ok_or(PlanError::BudgetExceeded)?;
    Ok(())
}

pub(crate) fn check_hold_budget(minutes: u32, budget: &mut u32) -> Result<(), PlanError> {
    if minutes >= MAX_STOP_MINUTES {
        return Err(PlanError::StopTooLong);
    }
    spend_iteration(budget)
}

/// Compute the decompression schedule for surfacing from `from_depth`.
///
/// Writes stops into `out` and returns a summary. Stops that come out at zero
/// minutes are not written: they are increments the ceiling had already lifted
/// past by the time the diver arrived, which is common near the start of an
/// ascent and is exactly why a schedule rarely begins at the depth the ceiling
/// predicted while the diver was still on the bottom.
///
/// The model is not modified. On error, discard the output buffer: it may
/// contain an incomplete prefix of the attempted schedule.
pub fn plan_ascent(
    model: &DecoModel,
    from_depth: Meters,
    gases: &[Gas],
    config: &AscentConfig,
    out: &mut [Stop],
) -> Result<AscentSummary, PlanError> {
    config.validate()?;
    crate::error::nonnegative(from_depth.get(), "starting depth")?;
    model.validate()?;
    if from_depth < model.ceiling() {
        return Err(PlanError::AboveCeiling);
    }
    if gases.is_empty() {
        return Err(PlanError::NoGases);
    }

    let mut probe = *model;
    let env = *probe.environment();
    let mut depth = from_depth;
    let mut written = 0usize;
    let mut stop_time = 0.0f64;
    let mut travel_time = 0.0f64;
    let rate = config.ascent_rate;
    let mut budget = config.max_iterations;

    loop {
        spend_iteration(&mut budget)?;
        let ceiling = probe.ceiling();
        let mut target = next_stop_depth(ceiling, config.stop_interval);

        // Never schedule a stop shallower than the configured last stop unless
        // the diver is clear to surface outright.
        if target.get() > 0.0 && target.get() < config.last_stop.get() {
            target = config.last_stop;
        }
        if !target.is_finite() {
            return Err(crate::Error::NumericalFailure.into());
        }
        if target > depth {
            target = depth;
        }

        // Travel on the best gas that is breathable at the depth being left.
        let travel_gas = richest_gas_within_mod(
            gases,
            depth,
            config.max_ppo2,
            config.gas_switch_tolerance,
            &env,
        )
        .ok_or(PlanError::NoGasWithinMod)?;
        let leg = Minutes::new((depth.get() - target.get()) / rate);
        probe.record_transit(depth, target, leg, travel_gas)?;
        travel_time += leg.get();
        depth = target;

        if depth.get() <= 0.0 {
            break;
        }

        // At the stop, switch to the richest gas this depth allows.
        let stop_gas = richest_gas_within_mod(
            gases,
            depth,
            config.max_ppo2,
            config.gas_switch_tolerance,
            &env,
        )
        .ok_or(PlanError::NoGasWithinMod)?;

        // Where the diver goes when this stop clears. One increment up
        // normally, but from the last stop the next move is the surface, so
        // the whole remaining obligation has to be discharged here. Getting
        // this wrong for a `last_stop` deeper than `stop_interval` means
        // surfacing through a live ceiling.
        let next_up = if depth.get() <= config.last_stop.get() {
            0.0
        } else {
            (depth.get() - config.stop_interval.get()).max(0.0)
        };

        if next_up >= depth.get() {
            return Err(PlanError::NoProgress);
        }
        let mut minutes = 0u32;
        while probe.ceiling().get() > next_up {
            check_hold_budget(minutes, &mut budget)?;
            probe.record(depth, Minutes::new(1.0), stop_gas)?;
            minutes += 1;
        }

        if minutes > 0 {
            let slot = out.get_mut(written).ok_or(PlanError::BufferTooSmall)?;
            *slot = Stop {
                depth,
                duration: Minutes::new(minutes as f64),
                gas: stop_gas,
            };
            written += 1;
            stop_time += minutes as f64;
        }
    }

    if probe.in_decompression() {
        return Err(PlanError::NoProgress);
    }
    if !(stop_time + travel_time).is_finite() {
        return Err(crate::Error::NumericalFailure.into());
    }

    Ok(AscentSummary {
        stop_count: written,
        time_to_surface: Minutes::new(stop_time + travel_time),
        stop_time: Minutes::new(stop_time),
    })
}
