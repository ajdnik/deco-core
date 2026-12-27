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

use crate::ccr::Rebreather;
use crate::environment::Environment;
use crate::error::Field;
use crate::error::PlanError;
use crate::gas::Gas;
use crate::model::{Breaks, Breath, DecoModel};
use crate::oxygen::{MAX_PPO2_DECO, MIN_PPO2};
use crate::units::{Bar, Fraction, Meters, Minutes};

/// Largest per-stop cap [`AscentConfig::validate`] accepts, in whole minutes.
///
/// Fourteen days. This bounds the search for a stop's length; it says nothing
/// about how long a stop the model is fit to schedule.
pub const MAX_STOP_MINUTES: u32 = 20_160;

/// Largest stop interval and deepest last stop [`AscentConfig::validate`]
/// accepts.
///
/// 8.5 km, far deeper than the model can be taken. It keeps stop depths well
/// inside the range the planner's arithmetic is proved for.
pub const MAX_STOP_DEPTH: Meters = Meters::new(8_500);

/// Per-stop cap of [`AscentConfig::default`], in whole minutes.
const DEFAULT_MAX_STOP_MINUTES: u32 = 600;

/// Most trials the stop-length search can take.
///
/// Doubling from one minute reaches any cap up to [`MAX_STOP_MINUTES`] in at
/// most `log2(cap) + 2` trials, the last of them at the cap itself. Halving
/// the bracket that leaves, which is narrower than the cap, takes fewer.
const HOLD_SEARCH_TRIALS: u32 = (MAX_STOP_MINUTES.ilog2() + 2) * 2;

/// Most ascent rate zones a configuration can hold besides the rate at depth
/// and the surfacing rate.
const MAX_RATE_ZONES: usize = 3;

/// An ascent rate that applies shallower than a depth.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct RateZone {
    pub(crate) depth: Meters,
    pub(crate) rate: Meters,
}

impl RateZone {
    /// Filler for the slots of a configuration that hold no zone.
    const UNSET: RateZone = RateZone {
        depth: Meters::ZERO,
        rate: Meters::ZERO,
    };
}

const _: () = assert!(MAX_RATE_ZONES == 3, "the zone builder fills three slots");

/// Most setpoint changes a configuration can hold.
const MAX_SETPOINT_CHANGES: usize = 3;

/// A loop setpoint that applies at and shallower than a depth.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct SetpointChange {
    pub(crate) depth: Meters,
    pub(crate) setpoint: Bar,
}

impl SetpointChange {
    /// Filler for the slots of a configuration that hold no change.
    const UNSET: SetpointChange = SetpointChange {
        depth: Meters::ZERO,
        setpoint: Bar::ZERO,
    };
}

const _: () = assert!(
    MAX_SETPOINT_CHANGES == 3,
    "the setpoint builder fills three slots"
);

/// Times a travel leg is shortened because the ceiling on arrival would be
/// deeper than the arrival depth. Each one moves the leg's end at least one
/// stop deeper. With stops 3 m apart more than one or two is already unusual;
/// with stops a few centimetres apart a leg can take dozens. A leg that still
/// has not settled is an error, never a leg above the ceiling.
const LEG_REFINEMENTS: u32 = 64;

/// Largest iteration budget [`AscentConfig::validate`] accepts.
///
/// Each iteration is one travel leg or one stop-length trial, a bounded number
/// of ceiling evaluations and tissue updates, so this caps the worst-case cost
/// of a single [`DecoModel::plan_ascent`] call for a given gas list regardless
/// of configuration. Ten times the default budget.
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
    DEFAULT_MAX_STOP_MINUTES > 0 && DEFAULT_MAX_STOP_MINUTES <= MAX_STOP_MINUTES,
    "the default stop cap must pass validation"
);
const _: () = assert!(
    HOLD_SEARCH_TRIALS < DEFAULT_MAX_ITERATIONS,
    "the default budget must allow a full stop-length search"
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
    /// How much of `duration` is spent on the break gas. Zero unless
    /// [`AscentConfig::with_oxygen_breaks`] is set and the stop is long enough
    /// to reach a break. The stop starts on `gas` and alternates.
    pub break_minutes: Minutes,
    /// The gas breathed during breaks, if this stop has any.
    pub break_gas: Option<Gas>,
}

impl Stop {
    /// A stop of `duration` on `gas`, of which `broken` was on the break gas
    /// of `breath`, if it has one.
    fn held(depth: Meters, duration: Minutes, gas: Gas, broken: Minutes, breath: Breath) -> Self {
        let break_gas = match breath {
            Breath::Broken(_, breaks) if broken > Minutes::ZERO => Some(breaks.gas),
            _ => None,
        };
        Stop {
            depth,
            duration,
            gas,
            break_minutes: broken,
            break_gas,
        }
    }
}

impl Default for Stop {
    fn default() -> Self {
        Stop {
            depth: Meters::ZERO,
            duration: Minutes::ZERO,
            gas: Gas::AIR,
            break_minutes: Minutes::ZERO,
            break_gas: None,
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
/// | `ascent_rate_above` | none | Up to three zones: a different rate shallower than a depth. |
/// | `surfacing_rate` | as the zone there | Metres per minute from the last stop to the surface. |
/// | `max_ppo2` | 1.6 bar | Oxygen limit used when choosing decompression gases. |
/// | `min_ppo2` | 0.16 bar | Least oxygen a gas may deliver where it is breathed. |
/// | `gas_switch_minutes` | 0 | Least time held at a depth where the gas changes. |
/// | `require_below_ceiling` | `false` | Refuse a start above the ceiling instead of planning from it. |
/// | `setpoint_from` | none | Up to three changes of loop setpoint on the way up. |
/// | `oxygen_breaks` | none | Minutes on a rich stop gas, then minutes on a lean one, in turn. |
/// | `break_above_ppo2` | 1.3 bar | Stop-gas oxygen pressure from which breaks are taken. |
/// | `gas_switch_tolerance` | 0.3 m | How far past its MOD a gas may still be selected. |
/// | `max_iterations` | 10 000 | Total loop iterations, including stop-length trials. |
/// | `max_stop_minutes` | 600 | Longest single stop, in whole minutes. |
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
///     .with_ascent_rate(Meters::new(9))
///     .with_last_stop(Meters::new(6));
/// assert!(config.validate().is_ok());
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AscentConfig {
    /// Total loop iterations, including stop-length trials. Default: 10000,
    /// at most [`MAX_PLAN_ITERATIONS`].
    pub(crate) max_iterations: u32,
    /// Longest single stop in whole minutes. Default: 600, at most
    /// [`MAX_STOP_MINUTES`]. Raise it for exposures long enough to owe more
    /// than ten hours at one depth.
    pub(crate) max_stop_minutes: u32,
    /// Spacing between stops. Conventionally 3 m, at most [`MAX_STOP_DEPTH`].
    pub(crate) stop_interval: Meters,
    /// Ascent rate in metres per minute. 10 is the common technical figure;
    /// recreational training caps it at 18.
    pub(crate) ascent_rate: Meters,
    /// Oxygen partial pressure ceiling used when choosing decompression gases.
    /// Defaults to 1.6 bar, the resting limit, which is what puts pure oxygen
    /// at 6 m. At most [`Bar::MAX`].
    pub(crate) max_ppo2: Bar,
    /// Shallowest stop the planner will schedule. Usually equal to
    /// `stop_interval`, but some divers prefer a 6 m last stop.
    /// At most [`MAX_STOP_DEPTH`].
    pub(crate) last_stop: Meters,
    /// How far past its maximum operating depth a gas may still be selected.
    ///
    /// Defaults to 10% of a stop increment, which is what keeps oxygen usable
    /// at the 6 m stop when the environment uses a physically derived seawater
    /// density rather than the conventional 10 m per bar. Subsurface applies
    /// the same allowance as a rounding rule on the switch depth.
    pub(crate) gas_switch_tolerance: Meters,
    /// Ascent rate from the last stop to the surface, in metres per minute.
    /// `None` uses `ascent_rate`.
    pub(crate) surfacing_rate: Option<Meters>,
    /// Rates that take over shallower than a depth, in the order given. Only
    /// the first `rate_zone_count` are set.
    pub(crate) rate_zones: [RateZone; MAX_RATE_ZONES],
    /// How many zones were asked for. One more than fit is a validation error.
    pub(crate) rate_zone_count: u8,
    /// Least oxygen partial pressure a gas may deliver where it is breathed.
    /// Defaults to [`MIN_PPO2`]. Zero disables the check.
    pub(crate) min_ppo2: Bar,
    /// Least whole minutes held at a depth where the breathing gas changes.
    pub(crate) gas_switch_minutes: u32,
    /// Fail with [`PlanError::AboveCeiling`] when the start is above the
    /// ceiling, instead of planning a return to the first stop.
    pub(crate) require_below_ceiling: bool,
    /// Loop setpoints that take over at and shallower than a depth, in the
    /// order given. Only the first `setpoint_change_count` are set.
    pub(crate) setpoint_changes: [SetpointChange; MAX_SETPOINT_CHANGES],
    /// How many changes were asked for. One more than fit is a validation
    /// error.
    pub(crate) setpoint_change_count: u8,
    /// Whole minutes on the stop gas before a break. Zero means no breaks.
    pub(crate) break_on_minutes: u32,
    /// Whole minutes of each break.
    pub(crate) break_off_minutes: u32,
    /// Oxygen partial pressure of the stop gas from which breaks are taken.
    pub(crate) break_above_ppo2: Bar,
}

impl Default for AscentConfig {
    // p10-exempt(rule5): a list of default settings, with nothing to check.
    fn default() -> Self {
        AscentConfig {
            max_iterations: DEFAULT_MAX_ITERATIONS,
            max_stop_minutes: DEFAULT_MAX_STOP_MINUTES,
            stop_interval: Meters::new(3),
            ascent_rate: Meters::new(10),
            max_ppo2: MAX_PPO2_DECO,
            last_stop: Meters::new(3),
            gas_switch_tolerance: Meters::from_cm(30),
            surfacing_rate: None,
            rate_zones: [RateZone::UNSET; MAX_RATE_ZONES],
            rate_zone_count: 0,
            min_ppo2: MIN_PPO2,
            gas_switch_minutes: 0,
            require_below_ceiling: false,
            setpoint_changes: [SetpointChange::UNSET; MAX_SETPOINT_CHANGES],
            setpoint_change_count: 0,
            break_on_minutes: 0,
            break_off_minutes: 0,
            break_above_ppo2: Bar::from_millibar(1300),
        }
    }
}

impl AscentConfig {
    /// Total loop iterations, including stop-length trials.
    #[must_use]
    pub const fn max_iterations(&self) -> u32 {
        self.max_iterations
    }

    /// Longest single stop, in whole minutes.
    #[must_use]
    pub const fn max_stop_minutes(&self) -> u32 {
        self.max_stop_minutes
    }

    /// Spacing between stops.
    #[must_use]
    pub const fn stop_interval(&self) -> Meters {
        self.stop_interval
    }

    /// Ascent rate in metres per minute.
    #[must_use]
    pub const fn ascent_rate(&self) -> Meters {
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

    /// Ascent rate from the last stop to the surface, in metres per minute.
    /// Unless set, the rate any zone gives there, or
    /// [`AscentConfig::ascent_rate`].
    #[must_use]
    pub fn surfacing_rate(&self) -> Meters {
        self.ascent_rate_at(self.last_stop)
    }

    /// The ascent rate for a leg that starts at `depth`, in metres per
    /// minute.
    ///
    /// [`AscentConfig::ascent_rate`] at depth; the rate of the shallowest zone
    /// the depth falls in, if any; and the surfacing rate, if one is set, at
    /// and above the last stop. A zone takes effect from the first stop depth
    /// at or below the depth it was given, so that a leg only ever ends at a
    /// stop depth.
    ///
    /// ```
    /// use deco_core::{AscentConfig, Meters};
    ///
    /// let config = AscentConfig::default()
    ///     .with_ascent_rate(Meters::new(10))
    ///     .with_ascent_rate_above(Meters::new(21), Meters::new(6))
    ///     .with_surfacing_rate(Meters::new(1));
    ///
    /// assert_eq!(config.ascent_rate_at(Meters::new(40)), Meters::new(10));
    /// assert_eq!(config.ascent_rate_at(Meters::new(21)), Meters::new(6));
    /// assert_eq!(config.ascent_rate_at(Meters::new(9)), Meters::new(6));
    /// assert_eq!(config.ascent_rate_at(Meters::new(3)), Meters::new(1));
    /// ```
    #[must_use]
    pub fn ascent_rate_at(&self, depth: Meters) -> Meters {
        let mut rate = self.ascent_rate;
        let mut shallowest = Meters(i64::MAX);
        for zone in self.zones() {
            let from = next_stop_depth(zone.depth, self.stop_interval);
            if depth <= from && from < shallowest {
                shallowest = from;
                rate = zone.rate;
            }
        }
        match self.surfacing_rate {
            Some(surfacing) if depth <= self.last_stop => surfacing,
            _ => rate,
        }
    }

    /// The loop setpoint for a leg or a stop that starts at `depth`, given the
    /// setpoint the loop runs at deep: the setpoint of the shallowest change
    /// the depth has reached, or `deep` if it has reached none.
    ///
    /// A change takes effect from the first stop depth at or above the depth
    /// it was given, so that a leg only ever ends at a stop depth and the
    /// richer setpoint is never run deeper than asked.
    ///
    /// ```
    /// use deco_core::{AscentConfig, Bar, Meters};
    ///
    /// let config = AscentConfig::default().with_setpoint_from(Meters::new(6), Bar::from_millibar(1600));
    /// let deep = Bar::from_millibar(1300);
    /// assert_eq!(config.setpoint_at(Meters::new(30), deep), deep);
    /// assert_eq!(config.setpoint_at(Meters::new(6), deep), Bar::from_millibar(1600));
    /// assert_eq!(config.setpoint_at(Meters::new(3), deep), Bar::from_millibar(1600));
    /// ```
    #[must_use]
    pub fn setpoint_at(&self, depth: Meters, deep: Bar) -> Bar {
        let mut setpoint = deep;
        let mut shallowest = Meters(i64::MAX);
        for change in self.setpoints() {
            let from = self.setpoint_change_depth(change);
            if depth <= from && from < shallowest {
                shallowest = from;
                setpoint = change.setpoint;
            }
        }
        setpoint
    }

    /// The stop depth a setpoint change takes effect from: the first one at
    /// or above the depth it was given.
    fn setpoint_change_depth(&self, change: &SetpointChange) -> Meters {
        stop_depth_above(change.depth, self.stop_interval)
    }

    /// The setpoint changes that were set, in the order given.
    fn setpoints(&self) -> &[SetpointChange] {
        let count = usize::from(self.setpoint_change_count).min(MAX_SETPOINT_CHANGES);
        self.setpoint_changes.get(..count).unwrap_or_default()
    }

    /// The rate zones that were set, in the order given.
    fn zones(&self) -> &[RateZone] {
        let count = usize::from(self.rate_zone_count).min(MAX_RATE_ZONES);
        self.rate_zones.get(..count).unwrap_or_default()
    }

    /// Least oxygen partial pressure a gas may deliver where it is breathed.
    #[must_use]
    pub const fn min_ppo2(&self) -> Bar {
        self.min_ppo2
    }

    /// Least whole minutes held at a depth where the breathing gas changes.
    #[must_use]
    pub const fn gas_switch_minutes(&self) -> u32 {
        self.gas_switch_minutes
    }

    /// Whether a start above the ceiling is refused.
    #[must_use]
    pub const fn require_below_ceiling(&self) -> bool {
        self.require_below_ceiling
    }

    /// The oxygen break pattern: whole minutes on the stop gas and whole
    /// minutes on the break gas, or `None` when breaks are off.
    #[must_use]
    pub const fn oxygen_breaks(&self) -> Option<(u32, u32)> {
        if self.break_on_minutes == 0 {
            None
        } else {
            Some((self.break_on_minutes, self.break_off_minutes))
        }
    }

    /// Oxygen partial pressure of the stop gas from which breaks are taken.
    #[must_use]
    pub const fn break_above_ppo2(&self) -> Bar {
        self.break_above_ppo2
    }

    /// Set the total loop iteration budget.
    #[must_use]
    pub const fn with_max_iterations(mut self, max_iterations: u32) -> Self {
        self.max_iterations = max_iterations;
        self
    }

    /// Set the longest single stop, in whole minutes.
    ///
    /// A stop that has not cleared by then fails the plan with
    /// [`PlanError::StopTooLong`].
    #[must_use]
    pub const fn with_max_stop_minutes(mut self, max_stop_minutes: u32) -> Self {
        self.max_stop_minutes = max_stop_minutes;
        self
    }

    /// Set the spacing between stops, at most [`MAX_STOP_DEPTH`].
    #[must_use]
    pub const fn with_stop_interval(mut self, stop_interval: Meters) -> Self {
        self.stop_interval = stop_interval;
        self
    }

    /// Set the ascent rate in metres per minute.
    #[must_use]
    pub const fn with_ascent_rate(mut self, ascent_rate: Meters) -> Self {
        self.ascent_rate = ascent_rate;
        self
    }

    /// Set the oxygen partial pressure ceiling used to choose deco gases, at
    /// most [`Bar::MAX`].
    #[must_use]
    pub const fn with_max_ppo2(mut self, max_ppo2: Bar) -> Self {
        self.max_ppo2 = max_ppo2;
        self
    }

    /// Set the shallowest stop the planner will schedule, at most
    /// [`MAX_STOP_DEPTH`].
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

    /// Use `rate`, in metres per minute, shallower than `depth`.
    ///
    /// Up to three zones, for an ascent that slows as it nears the surface:
    /// 9 m/min at depth, 6 from 21 m, 3 from 9 m. Where zones overlap the
    /// shallowest one a depth falls in applies. A fourth is a validation
    /// error.
    #[must_use]
    pub const fn with_ascent_rate_above(mut self, depth: Meters, rate: Meters) -> Self {
        let zone = RateZone { depth, rate };
        // Constant indices: the builder is `const`, where checked access is
        // not available.
        match self.rate_zone_count {
            0 => self.rate_zones[0] = zone,
            1 => self.rate_zones[1] = zone,
            2 => self.rate_zones[2] = zone,
            _ => {}
        }
        self.rate_zone_count = self.rate_zone_count.saturating_add(1);
        self
    }

    /// Set the ascent rate from the last stop to the surface, in metres per
    /// minute. Many divers take the last few metres far slower than the rest
    /// of the ascent.
    #[must_use]
    pub const fn with_surfacing_rate(mut self, surfacing_rate: Meters) -> Self {
        self.surfacing_rate = Some(surfacing_rate);
        self
    }

    /// Set the least oxygen partial pressure a gas may deliver where it is
    /// breathed. Zero disables the check, and a gas with no oxygen at all then
    /// counts as usable.
    #[must_use]
    pub const fn with_min_ppo2(mut self, min_ppo2: Bar) -> Self {
        self.min_ppo2 = min_ppo2;
        self
    }

    /// Hold at least this many whole minutes wherever the breathing gas
    /// changes, whether or not the ceiling asks for a stop there.
    #[must_use]
    pub const fn with_gas_switch_minutes(mut self, gas_switch_minutes: u32) -> Self {
        self.gas_switch_minutes = gas_switch_minutes;
        self
    }

    /// On a loop ascent, run the loop at `setpoint` at and shallower than
    /// `depth`.
    ///
    /// Up to three changes, for a diver who raises the setpoint on the way
    /// up: 1.3 bar at depth and 1.6 from 6 m, say. The rebreather passed to
    /// [`DecoModel::plan_loop_ascent`](crate::DecoModel::plan_loop_ascent)
    /// supplies the diluent and the setpoint at depth. Where changes overlap,
    /// the shallowest one a depth has reached applies. A fourth is a
    /// validation error. Open-circuit plans ignore them.
    #[must_use]
    pub const fn with_setpoint_from(mut self, depth: Meters, setpoint: Bar) -> Self {
        let change = SetpointChange { depth, setpoint };
        // Constant indices: the builder is `const`, where checked access is
        // not available.
        match self.setpoint_change_count {
            0 => self.setpoint_changes[0] = change,
            1 => self.setpoint_changes[1] = change,
            2 => self.setpoint_changes[2] = change,
            _ => {}
        }
        self.setpoint_change_count = self.setpoint_change_count.saturating_add(1);
        self
    }

    /// Take breaks from a rich stop gas: `on_minutes` on it, then
    /// `off_minutes` on the leanest gas usable at that depth, in turn.
    ///
    /// Long stops on oxygen are commonly broken up this way, 12 minutes on
    /// and 6 off for instance, to hold down the oxygen exposure. Break time
    /// is planned for what it is: it clears inert gas more slowly, so a stop
    /// with breaks comes out longer than the same stop without, and its
    /// [`Stop::duration`] includes the breaks.
    ///
    /// Breaks are taken at stops whose gas delivers at least
    /// [`AscentConfig::break_above_ppo2`] there, when the list holds a leaner
    /// gas that is usable at that depth. A stop no longer than `on_minutes`
    /// has none. Loop ascents take none.
    #[must_use]
    pub const fn with_oxygen_breaks(mut self, on_minutes: u32, off_minutes: u32) -> Self {
        self.break_on_minutes = on_minutes;
        self.break_off_minutes = off_minutes;
        self
    }

    /// Set the stop-gas oxygen partial pressure from which breaks are taken.
    /// The default, 1.3 bar, covers oxygen at 6 m and at 3 m.
    #[must_use]
    pub const fn with_break_above_ppo2(mut self, break_above_ppo2: Bar) -> Self {
        self.break_above_ppo2 = break_above_ppo2;
        self
    }

    /// Refuse to plan from above the ceiling.
    ///
    /// By default a start above the ceiling is planned: the schedule returns
    /// the diver to the first stop and carries on from there, and
    /// [`AscentSummary::started_above_ceiling`] reports it. A dive computer
    /// needs that. A planner that takes a start above the ceiling as a sign of
    /// a wrong input can ask for [`PlanError::AboveCeiling`] instead.
    #[must_use]
    pub const fn with_require_below_ceiling(mut self, require_below_ceiling: bool) -> Self {
        self.require_below_ceiling = require_below_ceiling;
        self
    }

    /// The least whole minutes to hold on arriving on `arrived` at a stop
    /// breathed on `stop_gas`: the gas switch stop if they differ.
    fn switch_hold(&self, arrived: Gas, stop_gas: Gas) -> u32 {
        if arrived == stop_gas {
            0
        } else {
            self.gas_switch_minutes
        }
    }

    /// Reject invalid settings before planning.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`](crate::Error::InvalidInput) naming the first setting that is out of range:
    /// non-positive distances or rates, a stop interval or last stop above
    /// [`MAX_STOP_DEPTH`], an oxygen pressure limit that is not positive or is
    /// above [`Bar::MAX`], more than three ascent rate zones or one with a bad depth or rate, a
    /// negative gas switch tolerance, a minimum oxygen pressure that is
    /// negative or above the maximum, an iteration budget of zero or above
    /// [`MAX_PLAN_ITERATIONS`], a stop cap of zero or above
    /// [`MAX_STOP_MINUTES`], a gas switch stop longer than the stop cap, or
    /// oxygen breaks with only one of the two periods set or a break
    /// threshold that is not positive, or more than three setpoint
    /// changes or one with a bad depth or setpoint.
    pub fn validate(&self) -> Result<(), crate::Error> {
        stop_setting(self.stop_interval, Field::StopInterval)?;
        crate::error::positive(self.ascent_rate.0, Field::AscentRate)?;
        crate::error::pressure(self.max_ppo2, Field::MaxPpo2)?;
        stop_setting(self.last_stop, Field::LastStop)?;
        crate::error::nonnegative(self.gas_switch_tolerance.0, Field::GasSwitchTolerance)?;
        if self.max_iterations == 0 || self.max_iterations > MAX_PLAN_ITERATIONS {
            return Err(crate::Error::InvalidInput(Field::MaxIterations));
        }
        if self.max_stop_minutes == 0 || self.max_stop_minutes > MAX_STOP_MINUTES {
            return Err(crate::Error::InvalidInput(Field::MaxStop));
        }
        if let Some(surfacing) = self.surfacing_rate {
            crate::error::positive(surfacing.0, Field::SurfacingRate)?;
        }
        if usize::from(self.rate_zone_count) > MAX_RATE_ZONES {
            return Err(crate::Error::InvalidInput(Field::AscentRateZone));
        }
        if (self.break_on_minutes == 0) != (self.break_off_minutes == 0) {
            return Err(crate::Error::InvalidInput(Field::OxygenBreak));
        }
        crate::error::positive(self.break_above_ppo2.0, Field::OxygenBreak)?;
        if usize::from(self.setpoint_change_count) > MAX_SETPOINT_CHANGES {
            return Err(crate::Error::InvalidInput(Field::SetpointChange));
        }
        self.check_setpoint_changes()?;
        self.check_rate_zones()?;
        crate::error::nonnegative(self.min_ppo2.0, Field::MinPpo2)?;
        if self.min_ppo2 > self.max_ppo2 {
            return Err(crate::Error::InvalidInput(Field::MinPpo2));
        }
        if self.gas_switch_minutes > self.max_stop_minutes {
            return Err(crate::Error::InvalidInput(Field::GasSwitchStop));
        }
        debug_assert!(
            self.stop_interval > Meters::ZERO
                && self.ascent_rate > Meters::ZERO
                && self.max_iterations > 0,
            "accepted settings can make progress"
        );
        Ok(())
    }

    /// Check the setpoint changes in use.
    ///
    /// Over the fixed slots, not a slice of the ones in use: a loop whose
    /// length depends on the configuration cannot be bounded under Kani.
    fn check_setpoint_changes(&self) -> Result<(), crate::Error> {
        let mut left = self.setpoint_change_count;
        for change in self.setpoint_changes.iter() {
            if left > 0 {
                crate::error::positive(change.depth.0, Field::SetpointChange)?;
                crate::error::pressure(change.setpoint, Field::SetpointChange)?;
            }
            left = left.saturating_sub(1);
        }
        Ok(())
    }

    /// Check the ascent rate zones in use, as
    /// [`AscentConfig::check_setpoint_changes`] does.
    fn check_rate_zones(&self) -> Result<(), crate::Error> {
        let mut left = self.rate_zone_count;
        for zone in self.rate_zones.iter() {
            if left > 0 {
                crate::error::positive(zone.depth.0, Field::AscentRateZone)?;
                crate::error::positive(zone.rate.0, Field::AscentRateZone)?;
            }
            left = left.saturating_sub(1);
        }
        Ok(())
    }
}

/// A stop interval or last stop the planner can work with: positive, and at
/// most [`MAX_STOP_DEPTH`].
fn stop_setting(value: Meters, field: Field) -> Result<(), crate::Error> {
    if value > Meters::ZERO && value <= MAX_STOP_DEPTH {
        Ok(())
    } else {
        Err(crate::Error::InvalidInput(field))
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
    /// The start was above the ceiling. The schedule begins by returning to
    /// the first stop, and `time_to_surface` includes that descent.
    pub started_above_ceiling: bool,
}

/// How an ascent came out, without the stops.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct AscentTotals {
    /// Total time from leaving the bottom to breaking the surface, stops and
    /// travel together.
    pub time_to_surface: Minutes,
    /// Time spent stopped, excluding travel.
    pub stop_time: Minutes,
    /// The start was above the ceiling, and the schedule began by returning
    /// to the first stop.
    pub started_above_ceiling: bool,
}

/// What one [`AscentPlanner::step`] did.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub enum AscentStep {
    /// Work was done and there is nothing to report yet. Step again.
    Working,
    /// A stop was settled. Stops arrive in ascent order.
    Stop(Stop),
    /// The diver has surfaced and the plan is complete.
    Surfaced(AscentTotals),
}

/// Where an [`AscentPlanner`] is in its work.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Phase {
    /// About to plan and take the next travel leg.
    Travel,
    /// Sizing the stop at the current depth.
    Hold {
        gas: Breath,
        next_up: Meters,
        floor: u32,
        search: HoldSearch,
    },
    /// Finished.
    Surfaced(AscentTotals),
}

/// An ascent plan that is worked out a step at a time.
///
/// [`DecoModel::plan_ascent`] plans a whole ascent in one call. On a small
/// processor that call can take longer than there is to spare between depth
/// samples. This does the same work in pieces: each [`AscentPlanner::step`]
/// plans one travel leg or tries one stop length, so the cost of a step does
/// not depend on how long the schedule is, and the caller decides how many to
/// run now and how many later.
///
/// The planner is plain `Copy` data holding its own copy of the model. The
/// diver's model is not borrowed and can go on being updated while a plan is
/// in progress; the plan is for the state it was started from.
///
/// ```
/// use deco_core::prelude::*;
/// use deco_core::AscentStep;
///
/// let mut model = DecoModel::new(
///     Environment::SEA_LEVEL_SALT,
///     Variant::C,
///     GradientFactors::MODERATE,
/// );
/// let depth = Meters::new(40);
/// model.record(depth, Minutes::new(25), Gas::AIR)?;
///
/// let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
/// let config = AscentConfig::default();
/// let mut planner = model.ascent_planner(depth, &gases, &config)?;
///
/// let mut stops = 0;
/// let mut steps = 0;
/// let totals = loop {
///     // The caller owns the total amount of work, so it counts.
///     steps += 1;
///     assert!(steps < 1_000, "this schedule takes a few dozen steps");
///     match planner.step(&gases)? {
///         AscentStep::Working => {}
///         AscentStep::Stop(_) => stops += 1,
///         AscentStep::Surfaced(totals) => break totals,
///         _ => {}
///     }
/// };
///
/// // The same schedule the one-call planner gives.
/// let mut buffer = [Stop::default(); 16];
/// let plan = model.plan_ascent(depth, &gases, &config, &mut buffer)?;
/// assert_eq!(stops, plan.stops.len());
/// assert_eq!(totals.time_to_surface, plan.time_to_surface);
/// # Ok::<(), PlanError>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AscentPlanner {
    probe: DecoModel,
    config: AscentConfig,
    depth: Meters,
    stop_time: Minutes,
    travel_time: Minutes,
    started_above_ceiling: bool,
    /// The loop the ascent is made on, or `None` for open circuit.
    ccr: Option<Rebreather>,
    phase: Phase,
}

impl AscentPlanner {
    /// Do one bounded piece of planning.
    ///
    /// Plans and takes one travel leg, or tries one stop length. Pass the
    /// same gas list every time. Once the diver has surfaced, further steps
    /// return the same [`AscentStep::Surfaced`].
    ///
    /// Each step is bounded, but the number of steps is the caller's to
    /// limit: a stop takes at most a few dozen, and a schedule one or two per
    /// stop depth beyond that. With the default settings it is proved to end
    /// within 2,585 steps from 160 m or less. [`DecoModel::plan_ascent`] gives
    /// up after [`AscentConfig::max_iterations`] of them.
    ///
    /// # Errors
    ///
    /// Returns [`PlanError`] when no gas is usable at some depth, a stop runs
    /// past [`AscentConfig::max_stop_minutes`], the planner cannot move up
    /// without going above the ceiling ([`PlanError::NoProgress`]), or a
    /// calculation fails. The planner is unchanged by a failed step, and
    /// stepping again fails the same way.
    pub fn step(&mut self, gases: &[Gas]) -> Result<AscentStep, PlanError> {
        match self.phase {
            Phase::Travel => match self.ccr {
                Some(ccr) => self.travel_loop(ccr),
                None => self.travel(gases),
            },
            Phase::Hold {
                gas,
                next_up,
                floor,
                search,
            } => self.try_hold(gas, next_up, floor, search),
            Phase::Surfaced(totals) => Ok(AscentStep::Surfaced(totals)),
        }
    }

    /// The depth the plan has reached.
    #[must_use]
    pub const fn depth(&self) -> Meters {
        self.depth
    }

    /// Plan the next leg, take it, and decide what the arrival depth needs.
    fn travel(&mut self, gases: &[Gas]) -> Result<AscentStep, PlanError> {
        let env = *self.probe.environment();
        let leg = plan_leg(&self.probe, gases, self.depth, &self.config, &env)?;
        let mut probe = self.probe;
        probe.record_transit(self.depth, leg.to, leg.duration, leg.gas)?;
        let travel_time = self.travel_time + leg.duration;
        if leg.to <= Meters::ZERO {
            let above = self.started_above_ceiling;
            let totals = totals(&probe, self.stop_time, travel_time, above)?;
            self.arrive(probe, leg.to, travel_time, Phase::Surfaced(totals));
            return Ok(AscentStep::Surfaced(totals));
        }
        // At the stop, switch to the richest gas this depth allows.
        let gas = usable_gas(gases, leg.to, leg.to, &self.config, &env)?;
        let next_up = next_up(leg.to, &self.config)?;
        let floor = self.config.switch_hold(leg.gas, gas);
        debug_assert!(leg.to <= self.depth, "legs only go up");
        let breath = match breaks_at(gases, leg.to, gas, &self.config, &env) {
            Some(breaks) => Breath::Broken(gas, breaks),
            None => Breath::Open(gas),
        };
        if probe.ceiling() > next_up {
            let search = HoldSearch::new();
            let hold = Phase::Hold {
                gas: breath,
                next_up,
                floor,
                search,
            };
            self.arrive(probe, leg.to, travel_time, hold);
            return Ok(AscentStep::Working);
        }
        check_progress(self.depth, leg.to)?;
        self.arrive(probe, leg.to, travel_time, Phase::Travel);
        if floor == 0 {
            return Ok(AscentStep::Working);
        }
        self.settle(breath, floor)
    }

    /// [`AscentPlanner::travel`] for a diver on a loop. There is no gas to
    /// choose, so a leg runs to the ceiling's stop, ending early only where
    /// the surfacing rate takes over or the ceiling on arrival would be deeper
    /// than the arrival depth.
    fn travel_loop(&mut self, deep: Rebreather) -> Result<AscentStep, PlanError> {
        let (from, config) = (self.depth, self.config);
        // The loop as it runs on this leg, and where the leg has to end for
        // the setpoint to change.
        let ccr = deep.at_setpoint(config.setpoint_at(from, deep.setpoint()));
        let mut to = next_target(self.probe.ceiling(), from, &config);
        to = rate_change_between(from, to, &config);
        for change in config.setpoints() {
            let at = config.setpoint_change_depth(change);
            let differs = config.setpoint_at(at, deep.setpoint()) != ccr.setpoint();
            if at > to && at < from && differs {
                to = at;
            }
        }
        let (to, duration) = settle_loop_leg(&self.probe, from, to, &ccr, &config)?;
        debug_assert!(to <= from, "legs only go up");
        let mut probe = self.probe;
        probe.record_loop_transit(from, to, duration, &ccr)?;
        let travel_time = self.travel_time + duration;
        if to <= Meters::ZERO {
            let above = self.started_above_ceiling;
            let totals = totals(&probe, self.stop_time, travel_time, above)?;
            self.arrive(probe, to, travel_time, Phase::Surfaced(totals));
            return Ok(AscentStep::Surfaced(totals));
        }
        let next_up = next_up(to, &config)?;
        // A stop is held at the setpoint in force at its depth.
        let held = deep.at_setpoint(config.setpoint_at(to, deep.setpoint()));
        let phase = if probe.ceiling() > next_up {
            Phase::Hold {
                gas: Breath::Loop(held),
                next_up,
                floor: 0,
                search: HoldSearch::new(),
            }
        } else {
            check_progress(from, to)?;
            Phase::Travel
        };
        self.arrive(probe, to, travel_time, phase);
        Ok(AscentStep::Working)
    }

    /// Commit the end of a travel leg.
    fn arrive(&mut self, probe: DecoModel, depth: Meters, travel_time: Minutes, phase: Phase) {
        self.probe = probe;
        self.depth = depth;
        self.travel_time = travel_time;
        self.phase = phase;
    }

    /// Try one stop length, and settle the stop if the search has closed.
    fn try_hold(
        &mut self,
        gas: Breath,
        next_up: Meters,
        floor: u32,
        mut search: HoldSearch,
    ) -> Result<AscentStep, PlanError> {
        debug_assert!(search.trial > 0, "a trial holds for at least a minute");
        let trial = Minutes::new(i64::from(search.trial));
        let after = self.probe.ceiling_after_on(self.depth, trial, gas)?;
        let cleared = after <= next_up;
        match search.advance(cleared, self.config.max_stop_minutes)? {
            Some(minutes) => self.settle(gas, minutes.max(floor)),
            None => {
                self.phase = Phase::Hold {
                    gas,
                    next_up,
                    floor,
                    search,
                };
                Ok(AscentStep::Working)
            }
        }
    }

    /// Hold `minutes` at the current depth on `gas` and report the stop.
    fn settle(&mut self, gas: Breath, minutes: u32) -> Result<AscentStep, PlanError> {
        debug_assert!(minutes > 0, "a stop holds for at least a minute");
        let duration = Minutes::new(i64::from(minutes));
        let mut probe = self.probe;
        let broken = probe.record_on(self.depth, duration, gas)?;
        // A loop stop reports what the loop holds at that depth.
        let breathed = match gas {
            Breath::Open(gas) | Breath::Broken(gas, _) => gas,
            Breath::Loop(ccr) => ccr.loop_gas(probe.environment().ambient_at(self.depth))?,
        };
        self.probe = probe;
        self.stop_time += duration;
        self.phase = Phase::Travel;
        let stop = Stop::held(self.depth, duration, breathed, broken, gas);
        Ok(AscentStep::Stop(stop))
    }
}

impl<'a> AscentSummary<'a> {
    /// The stops written and how the ascent came out.
    const fn of(stops: &'a [Stop], totals: AscentTotals) -> Self {
        AscentSummary {
            stops,
            time_to_surface: totals.time_to_surface,
            stop_time: totals.stop_time,
            started_above_ceiling: totals.started_above_ceiling,
        }
    }
}

/// A loop ascent plan that is worked out a step at a time.
///
/// [`AscentPlanner`] for a diver on a rebreather, started with
/// [`DecoModel::loop_ascent_planner`]. The diver breathes the loop all the way
/// up, so its steps take no gas list.
///
/// ```
/// use deco_core::prelude::*;
/// use deco_core::{AscentStep, Rebreather};
///
/// let mut model = DecoModel::new(
///     Environment::SEA_LEVEL_SALT,
///     Variant::C,
///     GradientFactors::MODERATE,
/// );
/// let ccr = Rebreather::new(Bar::from_millibar(1300), Gas::from_percent(18, 45)?)?;
/// let depth = Meters::new(60);
/// model.record_loop(depth, Minutes::new(25), &ccr)?;
///
/// let mut planner = model.loop_ascent_planner(depth, &ccr, &AscentConfig::default())?;
/// let mut steps = 0;
/// let totals = loop {
///     steps += 1;
///     assert!(steps < 1_000);
///     if let AscentStep::Surfaced(totals) = planner.step()? {
///         break totals;
///     }
/// };
/// assert!(totals.stop_time > Minutes::ZERO);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct LoopAscentPlanner(AscentPlanner);

impl LoopAscentPlanner {
    /// Do one bounded piece of planning. See [`AscentPlanner::step`].
    ///
    /// # Errors
    ///
    /// Returns [`PlanError`] when a stop runs past
    /// [`AscentConfig::max_stop_minutes`] or a calculation fails. The planner
    /// is unchanged by a failed step.
    pub fn step(&mut self) -> Result<AscentStep, PlanError> {
        self.0.step(&[])
    }

    /// The depth the plan has reached.
    #[must_use]
    pub const fn depth(&self) -> Meters {
        self.0.depth()
    }
}

/// Round a ceiling up to the next stop increment.
///
/// ```
/// use deco_core::{Meters, next_stop_depth};
///
/// let stop = next_stop_depth(Meters::from_cm(720), Meters::new(3));
/// assert_eq!(stop, Meters::new(9));
/// ```
#[must_use]
pub fn next_stop_depth(ceiling: Meters, interval: Meters) -> Meters {
    let ceiling = ceiling.non_negative();
    if interval <= Meters::ZERO {
        return ceiling;
    }
    let above = stop_depth_above(ceiling, interval);
    // Saturates towards the deeper side for an interval no dive could use.
    let depth = if above < ceiling {
        above + interval
    } else {
        above
    };
    debug_assert!(depth >= ceiling, "rounding is towards the deeper stop");
    depth
}

/// Round a depth up towards the surface to a multiple of `interval`.
fn stop_depth_above(depth: Meters, interval: Meters) -> Meters {
    let stops = depth.0.checked_div(interval.0).unwrap_or(0);
    Meters(stops.saturating_mul(interval.0))
}

/// How long `distance` takes at `rate` metres a minute, to the nearest
/// millisecond and at least one for a move of any length.
fn time_for(distance: Meters, rate: Meters) -> Minutes {
    if distance <= Meters::ZERO {
        return Minutes::ZERO;
    }
    let millis = distance
        .0
        .saturating_mul(60_000)
        .saturating_add(rate.0 / 2)
        .checked_div(rate.0)
        .unwrap_or(i64::MAX);
    Minutes(millis.max(1))
}

// Keep resource checks shared with the proof harnesses, in their original order.
pub(crate) fn spend_iteration(budget: &mut u32) -> Result<(), PlanError> {
    let before = *budget;
    *budget = budget.checked_sub(1).ok_or(PlanError::BudgetExceeded)?;
    debug_assert!(*budget < before, "every iteration spends budget");
    Ok(())
}

/// Refuse a leg from `from` to `to` that goes nowhere where no stop is needed.
///
/// The ceiling lets the diver leave, but every shallower stop would be above
/// the ceiling on arrival. Travelling again from here would change nothing.
fn check_progress(from: Meters, to: Meters) -> Result<(), PlanError> {
    if to < from {
        Ok(())
    } else {
        Err(PlanError::NoProgress)
    }
}

/// The next, longer hold to try after `minutes` did not clear the stop.
///
/// Doubles, capped at `max_stop`. A hold already at the cap has nowhere to go,
/// which is how a stop that cannot clear is reported.
pub(crate) fn next_trial(minutes: u32, max_stop: u32) -> Result<u32, PlanError> {
    if minutes >= max_stop {
        return Err(PlanError::StopTooLong);
    }
    let next = minutes.saturating_mul(2).max(1).min(max_stop);
    debug_assert!(
        next > minutes && next <= max_stop,
        "trials grow and stay under the cap"
    );
    Ok(next)
}

/// Search for the shortest whole-minute hold that clears a stop.
///
/// Trial lengths double until one clears, then the bracket between the last
/// hold that did not clear and the first that did is halved down to adjacent
/// minutes. Every trial is taken from the state at the start of the stop, so
/// the answer carries no rounding accumulated over the stop, and a stop of `m`
/// minutes costs about `2 * log2(m)` ceiling evaluations rather than `m`.
///
/// The hold it settles on always clears, and one minute less was always tried
/// and did not. That is the first clearing minute whenever waiting longer
/// never makes a stop harder to leave, reached within `2 * clog2(max_stop) + 2`
/// trials: see `holdSearch_first_clearing` in
/// `verification/lean/DecoSpec/HoldSearch.lean`. Waiting is proved never to
/// make a stop harder to leave, beyond a sub-nanobar resolution, when every
/// compartment is off-gassing with fixed coefficients (`stopCeiling_settles`
/// in `verification/lean/DecoSpec/StopCeiling.lean`).
///
/// This is only the arithmetic. The planner runs the trials and spends the
/// budget, which keeps every fallible step in the planner loop itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct HoldSearch {
    /// Longest hold tried that did not clear; zero before any has.
    pub(crate) lo: u32,
    /// Shortest hold tried that cleared.
    pub(crate) hi: Option<u32>,
    /// The hold to try next.
    pub(crate) trial: u32,
}

impl HoldSearch {
    /// A search that has tried nothing, starting at one minute.
    pub(crate) const fn new() -> Self {
        HoldSearch {
            lo: 0,
            hi: None,
            trial: 1,
        }
    }

    /// Take in whether the current trial cleared the stop, and choose the next.
    ///
    /// Returns the settled hold once the bracket has closed, and `None` while
    /// there is another trial to run.
    pub(crate) fn advance(
        &mut self,
        cleared: bool,
        max_stop: u32,
    ) -> Result<Option<u32>, PlanError> {
        if cleared {
            self.hi = Some(self.trial);
        } else {
            self.lo = self.trial;
        }
        let Some(hi) = self.hi else {
            self.trial = next_trial(self.trial, max_stop)?;
            return Ok(None);
        };
        let gap = hi.saturating_sub(self.lo);
        debug_assert!(
            gap >= 1,
            "a hold that cleared is longer than one that did not"
        );
        if gap <= 1 {
            return Ok(Some(hi));
        }
        self.trial = self.lo.saturating_add(gap / 2);
        Ok(None)
    }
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
    /// 2. Travel towards it at `ascent_rate`, on the richest gas usable over
    ///    the leg. The leg ends early at any stop depth where a different gas
    ///    becomes the one to breathe, so a decompression gas is picked up on
    ///    the way to the first stop rather than at it. It also ends early if
    ///    the ceiling on arrival would be deeper than the arrival depth, which
    ///    happens on long ascents from depth while slower compartments are
    ///    still loading. Travel is integrated with Schreiner's equation.
    /// 3. Switch to the richest gas usable at the stop and hold for the fewest
    ///    whole minutes that lift the ceiling past the next increment. From
    ///    the last stop the next move is the surface, so the whole remaining
    ///    obligation is discharged there.
    /// 4. Repeat until the diver surfaces.
    ///
    /// A gas is usable at a depth when it is within its maximum operating
    /// depth there, and delivers at least `min_ppo2` of oxygen at the true
    /// ambient pressure wherever it is breathed. A travel gas has to stay
    /// breathable to the end of its leg. The planner models open-circuit
    /// ascents. For a diver on a loop, see [`DecoModel::plan_loop_ascent`].
    ///
    /// # Starting above the ceiling
    ///
    /// A diver who has gone above their ceiling still needs a schedule. Unless
    /// [`AscentConfig::with_require_below_ceiling`] is set, the plan starts by
    /// returning to the first stop at `ascent_rate` and carries on from there,
    /// and [`AscentSummary::started_above_ceiling`] is set. The stops are what
    /// the model asks for from that state. It does not add any penalty for the
    /// excursion, and procedures for omitted decompression are outside it.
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
    /// let depth = Meters::new(40);
    /// model.record(depth, Minutes::new(25), Gas::AIR)?;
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
        check_start(from_depth, self.environment())?;
        self.validate()?;
        let above = from_depth < self.ceiling();
        if above && config.require_below_ceiling {
            return Err(PlanError::AboveCeiling);
        }
        if gases.is_empty() {
            return Err(PlanError::NoGases);
        }
        debug_assert!(from_depth >= Meters::ZERO, "the start was validated");
        let (env, mut probe) = (*self.environment(), *self);
        let mut budget = config.max_iterations;
        let (mut written, mut stop_time) = (0usize, Minutes::ZERO);
        let (mut depth, mut travel_time) =
            return_to_ceiling(&mut probe, from_depth, gases, config, &env)?;
        // The stop whose length is being searched for, if any.
        let mut searching: Option<Halt> = None;
        // One loop, with every error returned from it directly, keeps the Kani
        // planner proofs tractable and lets the source translate to Lean.
        // `AscentPlanner::step` drives the same helpers a piece at a time;
        // driving this loop through it sends those proofs from seconds to
        // timeouts. The two are proved to give the same plan
        // (`plan_ascent_spec` in verification/extracted), and the integration
        // tests and the planner fuzz target check it.
        // bound: every pass spends budget, capped at `MAX_PLAN_ITERATIONS`.
        loop {
            spend_iteration(&mut budget)?;
            let (halt, minutes) = if let Some(mut halt) = searching.take() {
                let trial = Minutes::new(i64::from(halt.search.trial));
                let after = probe.ceiling_after_stop(depth, trial, halt.gas, halt.breaks)?;
                let (cleared, cap) = (after <= halt.next_up, config.max_stop_minutes);
                let Some(minutes) = halt.search.advance(cleared, cap)? else {
                    searching = Some(halt);
                    continue;
                };
                (halt, minutes.max(halt.least))
            } else {
                let (from, leg) = (depth, plan_leg(&probe, gases, depth, config, &env)?);
                probe.record_transit(from, leg.to, leg.duration, leg.gas)?;
                travel_time += leg.duration;
                depth = leg.to;
                if depth <= Meters::ZERO {
                    let totals = totals(&probe, stop_time, travel_time, above)?;
                    return Ok(AscentSummary::of(written_prefix(out, written), totals));
                }
                // At the stop, switch to the richest gas this depth allows.
                let gas = usable_gas(gases, depth, depth, config, &env)?;
                let halt = Halt {
                    gas,
                    next_up: next_up(depth, config)?,
                    least: config.switch_hold(leg.gas, gas),
                    breaks: breaks_at(gases, depth, gas, config, &env),
                    search: HoldSearch::new(),
                };
                if probe.ceiling() > halt.next_up {
                    searching = Some(halt);
                    continue;
                }
                check_progress(from, depth)?;
                (halt, halt.least)
            };
            if minutes == 0 {
                continue;
            }
            let duration = Minutes::new(i64::from(minutes));
            let broken = probe.record_stop(depth, duration, halt.gas, halt.breaks)?;
            written = write_stop(out, written, halt.stop(depth, duration, broken))?;
            stop_time += duration;
        }
    }

    /// Start an ascent plan to be worked out a step at a time.
    ///
    /// Takes the same arguments as [`DecoModel::plan_ascent`], without the
    /// output buffer, and makes the same checks in the same order. See
    /// [`AscentPlanner`].
    ///
    /// # Errors
    ///
    /// Returns [`PlanError`] when the inputs are invalid, the start is above
    /// the ceiling and the configuration refuses that, or the gas list is
    /// empty.
    pub fn ascent_planner(
        &self,
        from_depth: Meters,
        gases: &[Gas],
        config: &AscentConfig,
    ) -> Result<AscentPlanner, PlanError> {
        config.validate()?;
        check_start(from_depth, self.environment())?;
        self.validate()?;
        let started_above_ceiling = from_depth < self.ceiling();
        if started_above_ceiling && config.require_below_ceiling {
            return Err(PlanError::AboveCeiling);
        }
        if gases.is_empty() {
            return Err(PlanError::NoGases);
        }
        debug_assert!(from_depth >= Meters::ZERO, "the start was validated");
        let env = *self.environment();
        let mut probe = *self;
        let (depth, travel_time) = return_to_ceiling(&mut probe, from_depth, gases, config, &env)?;
        Ok(AscentPlanner {
            probe,
            config: *config,
            depth,
            stop_time: Minutes::ZERO,
            travel_time,
            started_above_ceiling,
            ccr: None,
            phase: Phase::Travel,
        })
    }

    /// Compute the decompression schedule for surfacing from `from_depth` on
    /// a rebreather loop.
    ///
    /// [`DecoModel::plan_ascent`] for a diver who stays on the loop all the
    /// way up, at the loop's setpoint. There are no gases to choose between,
    /// so `min_ppo2`, `max_ppo2` and the gas switch settings only decide
    /// whether the loop may be breathed at the start: the plan fails if the
    /// setpoint is below `min_ppo2`, or if the loop holds more than `max_ppo2`
    /// at `from_depth`, which means either the setpoint or the diluent is too
    /// rich for that depth. Each stop reports the gas the loop holds there.
    ///
    /// To plan a bailout, call [`DecoModel::plan_ascent`] on the same model
    /// with the open-circuit gases carried: the tissues do not care how they
    /// were loaded.
    ///
    /// ```
    /// use deco_core::prelude::*;
    /// use deco_core::Rebreather;
    ///
    /// let mut model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// let diluent = Gas::from_percent(18, 45)?;
    /// let ccr = Rebreather::new(Bar::from_millibar(1300), diluent)?;
    /// let depth = Meters::new(60);
    /// model.record_loop_transit(Meters::ZERO, depth, Minutes::new(3), &ccr)?;
    /// model.record_loop(depth, Minutes::new(25), &ccr)?;
    ///
    /// let config = AscentConfig::default();
    /// let mut stops = [Stop::default(); 24];
    /// let on_loop = model.plan_loop_ascent(depth, &ccr, &config, &mut stops)?.time_to_surface;
    ///
    /// // Bailing out onto the diluent and two decompression gases.
    /// let bailout = [diluent, Gas::EAN50, Gas::OXYGEN];
    /// let open = model.plan_ascent(depth, &bailout, &config, &mut stops)?.time_to_surface;
    /// assert!(on_loop > Minutes::ZERO && open > Minutes::ZERO);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Returns [`PlanError`] as [`DecoModel::plan_ascent`] does, with
    /// [`PlanError::NoBreathableGas`] and [`PlanError::NoGasWithinMod`]
    /// describing the loop instead of a gas list.
    pub fn plan_loop_ascent<'o>(
        &self,
        from_depth: Meters,
        ccr: &Rebreather,
        config: &AscentConfig,
        out: &'o mut [Stop],
    ) -> Result<AscentSummary<'o>, PlanError> {
        let mut planner = self.loop_ascent_planner(from_depth, ccr, config)?;
        let mut budget = config.max_iterations;
        let mut written = 0usize;
        // bound: every pass spends budget, capped at `MAX_PLAN_ITERATIONS`.
        loop {
            spend_iteration(&mut budget)?;
            match planner.step()? {
                AscentStep::Working => {}
                AscentStep::Stop(stop) => written = write_stop(out, written, stop)?,
                AscentStep::Surfaced(totals) => {
                    debug_assert!(written <= out.len(), "never write past the buffer");
                    return Ok(AscentSummary::of(written_prefix(out, written), totals));
                }
            }
        }
    }

    /// Start a loop ascent plan to be worked out a step at a time.
    ///
    /// [`DecoModel::plan_loop_ascent`] as a [`LoopAscentPlanner`].
    ///
    /// # Errors
    ///
    /// Returns [`PlanError`] when the inputs are invalid, the start is above
    /// the ceiling and the configuration refuses that, or the loop may not be
    /// breathed at `from_depth`.
    pub fn loop_ascent_planner(
        &self,
        from_depth: Meters,
        ccr: &Rebreather,
        config: &AscentConfig,
    ) -> Result<LoopAscentPlanner, PlanError> {
        config.validate()?;
        check_start(from_depth, self.environment())?;
        self.validate()?;
        let ceiling = self.ceiling();
        let started_above_ceiling = from_depth < ceiling;
        if started_above_ceiling && config.require_below_ceiling {
            return Err(PlanError::AboveCeiling);
        }
        let mut probe = *self;
        let (mut depth, mut travel_time) = (from_depth, Minutes::ZERO);
        if started_above_ceiling {
            depth = stop_at_or_below(ceiling, config);
            travel_time = time_for(depth - from_depth, config.ascent_rate);
            probe.record_loop_transit(from_depth, depth, travel_time, ccr)?;
        }
        check_loop_oxygen(ccr, depth, config, self.environment())?;
        debug_assert!(depth >= from_depth, "a plan starts at or below the diver");
        Ok(LoopAscentPlanner(AscentPlanner {
            probe,
            config: *config,
            depth,
            stop_time: Minutes::ZERO,
            travel_time,
            started_above_ceiling,
            ccr: Some(*ccr),
            phase: Phase::Travel,
        }))
    }
}

/// Check that the loop may be breathed everywhere an ascent from `start`
/// takes it, at each setpoint it will run.
///
/// At one setpoint the oxygen in the loop only falls on the way up, so each
/// setpoint is checked at the deepest depth it is run at: the start for the
/// one in force there, and its own change depth for each one after.
fn check_loop_oxygen(
    deep: &Rebreather,
    start: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<(), PlanError> {
    let check = |depth: Meters| {
        let ccr = deep.at_setpoint(config.setpoint_at(depth, deep.setpoint()));
        if ccr.setpoint() < config.min_ppo2 {
            return Err(PlanError::NoBreathableGas);
        }
        if ccr.loop_ppo2(env.ambient_at(depth)) > config.max_ppo2 + PRESSURE_SLACK {
            return Err(PlanError::NoGasWithinMod);
        }
        Ok(())
    };
    check(start)?;
    for change in config.setpoints() {
        let at = config.setpoint_change_depth(change);
        if at < start {
            check(at)?;
        }
    }
    debug_assert!(start >= Meters::ZERO, "the start was validated");
    Ok(())
}

/// How far an oxygen pressure may miss a limit and still meet it: the most a
/// gas fraction's rounding can move it at the highest pressure accepted.
const PRESSURE_SLACK: Bar = Bar::from_bits(1 << 12);

/// One travel leg: the gas breathed, where it ends and how long it takes.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Leg {
    gas: Gas,
    to: Meters,
    duration: Minutes,
}

/// Return a diver who is above the ceiling to the first stop.
///
/// Gives the depth the ascent then starts from and the minutes spent getting
/// there: `from` and zero for a diver who is not above the ceiling.
fn return_to_ceiling(
    probe: &mut DecoModel,
    from: Meters,
    gases: &[Gas],
    config: &AscentConfig,
    env: &Environment,
) -> Result<(Meters, Minutes), PlanError> {
    let ceiling = probe.ceiling();
    if from >= ceiling {
        return Ok((from, Minutes::ZERO));
    }
    let to = stop_at_or_below(ceiling, config);
    // Within its limit at the stop, and breathable where the diver is now.
    let gas = usable_gas(gases, to, from, config, env)?;
    let minutes = time_for(to - from, config.ascent_rate);
    debug_assert!(
        minutes > Minutes::ZERO,
        "the first stop is deeper than the diver"
    );
    probe.record_transit(from, to, minutes, gas)?;
    Ok((to, minutes))
}

/// Plan the next leg up from `depth`.
///
/// A diver held by the ceiling gets a leg of no length on the gas for a stop
/// here. Otherwise the leg runs towards the ceiling, ending early where the
/// gas should change or the surfacing rate takes over, and earlier still if
/// the ceiling on arrival would be deeper than the arrival depth.
fn plan_leg(
    probe: &DecoModel,
    gases: &[Gas],
    depth: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<Leg, PlanError> {
    let target = next_target(probe.ceiling(), depth, config);
    if target >= depth {
        return Ok(Leg {
            gas: usable_gas(gases, depth, depth, config, env)?,
            to: depth,
            duration: Minutes::ZERO,
        });
    }
    let gas = travel_gas(gases, depth, config, env)?;
    let end = leg_end(gases, gas, depth, target, config, env);
    let (to, duration) = settle_leg(probe, depth, end, gas, config)?;
    debug_assert!(
        to >= target && to <= depth,
        "a leg ends between the ceiling and the diver"
    );
    Ok(Leg { gas, to, duration })
}

/// Where a leg on `gas` from `from` towards `end` ends, and how long it takes:
/// `end`, or deeper if the ceiling on arrival would be deeper than that.
///
/// Fails with [`PlanError::NoProgress`] if no such depth is found within
/// [`LEG_REFINEMENTS`] tries.
fn settle_leg(
    probe: &DecoModel,
    from: Meters,
    end: Meters,
    gas: Gas,
    config: &AscentConfig,
) -> Result<(Meters, Minutes), PlanError> {
    let mut to = end;
    let rate = config.ascent_rate_at(from);
    for _ in 0..LEG_REFINEMENTS {
        let duration = time_for(from - to, rate);
        let arrival = probe.ceiling_after_transit(from, to, duration, gas)?;
        let deeper = next_target(arrival, from, config);
        if deeper <= to {
            debug_assert!(to >= end, "a leg only gets shorter");
            return Ok((to, duration));
        }
        to = deeper;
    }
    Err(PlanError::NoProgress)
}

/// [`settle_leg`] for a leg on the loop.
fn settle_loop_leg(
    probe: &DecoModel,
    from: Meters,
    end: Meters,
    ccr: &Rebreather,
    config: &AscentConfig,
) -> Result<(Meters, Minutes), PlanError> {
    let mut to = end;
    let rate = config.ascent_rate_at(from);
    for _ in 0..LEG_REFINEMENTS {
        let duration = time_for(from - to, rate);
        let arrival = probe.ceiling_after_loop_transit(from, to, duration, ccr)?;
        let deeper = next_target(arrival, from, config);
        if deeper <= to {
            debug_assert!(to >= end, "a leg only gets shorter");
            return Ok((to, duration));
        }
        to = deeper;
    }
    Err(PlanError::NoProgress)
}

/// Where a leg up from `depth` on `gas` towards `target` should end.
///
/// The gas to travel on can only change at a stop depth where some gas comes
/// within its maximum operating depth, or where one stops being breathable.
/// The leg ends at the deepest of those where the choice does change. It also
/// ends at the last stop when the rate from there to the surface is different.
fn leg_end(
    gases: &[Gas],
    gas: Gas,
    depth: Meters,
    target: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Meters {
    let mut end = target;
    for candidate in gases {
        let reach = switch_depth(*candidate, config, env).unwrap_or(end);
        end = gas_change_at(gases, gas, reach, depth, end, config, env);
        let limit = hypoxic_depth(*candidate, config, env).unwrap_or(end);
        end = gas_change_at(gases, gas, limit, depth, end, config, env);
    }
    end = gas_change_at(gases, gas, config.last_stop, depth, end, config, env);
    end = rate_change_between(depth, end, config);
    debug_assert!(
        end >= target && end <= depth,
        "a leg ends between its target and the diver"
    );
    end
}

/// `change` if it lies on the leg and the travel gas is another one there, or
/// `end`.
fn gas_change_at(
    gases: &[Gas],
    gas: Gas,
    change: Meters,
    depth: Meters,
    end: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Meters {
    debug_assert!(end <= depth, "a leg does not end below the diver");
    let between = change > end && change < depth;
    if between && travel_gas(gases, change, config, env) != Ok(gas) {
        change
    } else {
        end
    }
}

/// `boundary` if it lies on the leg and the ascent rate changes there, or `end`.
fn rate_change_at(boundary: Meters, depth: Meters, end: Meters, config: &AscentConfig) -> Meters {
    let between = boundary > end && boundary < depth;
    if between && config.ascent_rate_at(boundary) != config.ascent_rate_at(depth) {
        boundary
    } else {
        end
    }
}

/// Where a leg up from `depth` towards `end` has to stop for a change of
/// ascent rate: the deepest stop depth strictly between them from which a
/// different rate applies, or `end` if the rate holds all the way.
///
/// The rate can change where a zone takes effect and at the last stop.
fn rate_change_between(depth: Meters, end: Meters, config: &AscentConfig) -> Meters {
    let mut end = end;
    for zone in config.zones() {
        let boundary = next_stop_depth(zone.depth, config.stop_interval);
        end = rate_change_at(boundary, depth, end, config);
    }
    end = rate_change_at(config.last_stop, depth, end, config);
    debug_assert!(end <= depth, "a leg does not end below the diver");
    end
}

/// The deepest stop depth at which `gas` is within its maximum operating
/// depth. `None` for a gas with no oxygen, which has no such limit.
fn switch_depth(gas: Gas, config: &AscentConfig, env: &Environment) -> Option<Meters> {
    let limit = gas.max_operating_depth(config.max_ppo2, env.meters_per_bar())?;
    let reach = limit + config.gas_switch_tolerance;
    Some(stop_depth_above(reach, config.stop_interval))
}

/// The shallowest stop depth at which `gas` still delivers the minimum oxygen
/// partial pressure. `None` for a gas with no oxygen.
fn hypoxic_depth(gas: Gas, config: &AscentConfig, env: &Environment) -> Option<Meters> {
    if gas.o2() == Fraction::ZERO {
        return None;
    }
    let ambient = Bar(crate::fixed::divide_by_share(config.min_ppo2.0, gas.o2()));
    Some(next_stop_depth(env.depth_at(ambient), config.stop_interval))
}

/// The breaks to take at a stop at `depth` on `stop_gas`, if any.
///
/// Breaks are taken when the configuration asks for them, the stop gas is
/// rich enough there, and the list holds a leaner gas usable at that depth.
/// The break gas is the leanest such gas.
fn breaks_at(
    gases: &[Gas],
    depth: Meters,
    stop_gas: Gas,
    config: &AscentConfig,
    env: &Environment,
) -> Option<Breaks> {
    let (on, off) = config.oxygen_breaks()?;
    let ambient = env.ambient_at(depth);
    if stop_gas.ppo2(ambient) < config.break_above_ppo2 {
        return None;
    }
    let mut leanest: Option<Gas> = None;
    for &gas in gases {
        let leaner = gas.o2() < stop_gas.o2();
        if leaner && usable_gas(&[gas], depth, depth, config, env).is_ok() {
            match leanest {
                Some(current) if current.o2() <= gas.o2() => {}
                _ => leanest = Some(gas),
            }
        }
    }
    debug_assert!(on > 0 && off > 0, "validated break periods are positive");
    leanest.map(|gas| Breaks {
        on: Minutes::new(i64::from(on)),
        off: Minutes::new(i64::from(off)),
        gas,
    })
}

/// The gas to leave `depth` on: within its limit there and still breathable
/// one stop up, which is as far as it is trusted before the choice is made
/// again.
fn travel_gas(
    gases: &[Gas],
    depth: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<Gas, PlanError> {
    let up = next_up(depth, config)?;
    usable_gas(gases, depth, up, config, env)
}

/// The richest gas that is within its maximum operating depth at `deep` and
/// delivers the minimum oxygen partial pressure at `shallow`.
///
/// The maximum operating depth follows [`Gas::is_within_mod`], against the
/// conventional 1 bar surface. The minimum is judged against the true ambient
/// pressure of the site, since that is what the diver breathes.
fn usable_gas(
    gases: &[Gas],
    deep: Meters,
    shallow: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<Gas, PlanError> {
    let mut within_limit = false;
    let mut best: Option<Gas> = None;
    for &gas in gases {
        let tolerance = config.gas_switch_tolerance;
        if !gas.is_within_mod(deep, config.max_ppo2, env.meters_per_bar(), tolerance) {
            continue;
        }
        within_limit = true;
        if gas.ppo2(env.ambient_at(shallow)) + PRESSURE_SLACK < config.min_ppo2 {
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
    best.ok_or(if within_limit {
        PlanError::NoBreathableGas
    } else {
        PlanError::NoGasWithinMod
    })
}

/// Where [`DecoModel::plan_ascent`] has halted, and the search for how long.
#[derive(Clone, Copy)]
struct Halt {
    /// The richest gas the depth allows.
    gas: Gas,
    /// Where the diver goes when the stop clears.
    next_up: Meters,
    /// The minutes a gas switch asks for, zero without one.
    least: u32,
    /// The oxygen breaks to take, if any.
    breaks: Option<Breaks>,
    /// The search for the shortest hold that clears the stop.
    search: HoldSearch,
}

impl Halt {
    /// The stop held here for `duration`, `broken` of it on the break gas.
    fn stop(&self, depth: Meters, duration: Minutes, broken: Minutes) -> Stop {
        let gas = self.gas;
        let breath = self
            .breaks
            .map_or(Breath::Open(gas), |b| Breath::Broken(gas, b));
        Stop::held(depth, duration, gas, broken, breath)
    }
}

/// Store `stop` at index `written` and return the new count.
fn write_stop(out: &mut [Stop], written: usize, stop: Stop) -> Result<usize, PlanError> {
    let Some(slot) = out.get_mut(written) else {
        return Err(PlanError::BufferTooSmall);
    };
    *slot = stop;
    let written = written.saturating_add(1);
    debug_assert!(written <= out.len(), "never write past the buffer");
    Ok(written)
}

/// Check that an ascent starts in the water, at a pressure the model covers.
fn check_start(from_depth: Meters, env: &Environment) -> Result<(), crate::Error> {
    crate::error::nonnegative(from_depth.0, Field::StartingDepth)?;
    crate::error::pressure(env.ambient_at(from_depth), Field::StartingDepth)
}

/// Confirm the diver surfaced clean and total up the ascent.
fn totals(
    probe: &DecoModel,
    stop_time: Minutes,
    travel_time: Minutes,
    started_above_ceiling: bool,
) -> Result<AscentTotals, PlanError> {
    if probe.in_decompression() {
        return Err(PlanError::NoProgress);
    }
    let total = stop_time + travel_time;
    debug_assert!(stop_time <= total, "travel time is never negative");
    Ok(AscentTotals {
        time_to_surface: total,
        stop_time,
        started_above_ceiling,
    })
}

/// Where `ceiling` says to go next from `depth`: rounded to the stop grid,
/// never shallower than the last stop unless clear to surface, never deeper
/// than the diver already is.
fn next_target(ceiling: Meters, depth: Meters, config: &AscentConfig) -> Meters {
    let target = stop_at_or_below(ceiling, config).min(depth);
    debug_assert!(target <= depth, "target is never deeper than the diver");
    debug_assert!(target >= Meters::ZERO, "target is never above the surface");
    target
}

/// The stop a ceiling calls for: rounded to the stop grid, and never shallower
/// than the last stop unless clear to surface.
fn stop_at_or_below(ceiling: Meters, config: &AscentConfig) -> Meters {
    let mut stop = next_stop_depth(ceiling, config.stop_interval);
    if stop > Meters::ZERO && stop < config.last_stop {
        stop = config.last_stop;
    }
    debug_assert!(stop >= Meters::ZERO, "a stop is never above the surface");
    stop
}

/// Where the diver goes when the stop at `depth` clears. One increment up
/// normally, but from the last stop the next move is the surface, so the whole
/// remaining obligation has to be discharged there. Getting this wrong for a
/// `last_stop` deeper than `stop_interval` means surfacing through a live
/// ceiling.
fn next_up(depth: Meters, config: &AscentConfig) -> Result<Meters, PlanError> {
    let next_up = if depth <= config.last_stop {
        Meters::ZERO
    } else {
        (depth - config.stop_interval).non_negative()
    };
    if next_up >= depth {
        return Err(PlanError::NoProgress);
    }
    debug_assert!(
        next_up >= Meters::ZERO,
        "next stop is never above the surface"
    );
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
        let three = Meters::new(3);
        assert_eq!(next_stop_depth(Meters::from_cm(410), three), Meters::new(6));
        assert_eq!(next_stop_depth(Meters::new(6), three), Meters::new(6));
        assert_eq!(next_stop_depth(Meters::ZERO, three), Meters::ZERO);
        assert_eq!(next_stop_depth(Meters::new(-2), three), Meters::ZERO);
        // A degenerate interval falls back to the raw ceiling.
        assert_eq!(
            next_stop_depth(Meters::from_cm(410), Meters::ZERO),
            Meters::from_cm(410)
        );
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
    fn trials_double_up_to_the_cap_and_then_fail() {
        assert_eq!(next_trial(0, 600), Ok(1));
        assert_eq!(next_trial(1, 600), Ok(2));
        assert_eq!(next_trial(256, 600), Ok(512));
        assert_eq!(next_trial(512, 600), Ok(600));
        assert_eq!(next_trial(600, 600), Err(PlanError::StopTooLong));
        assert_eq!(next_trial(u32::MAX - 1, u32::MAX), Ok(u32::MAX));
        assert_eq!(next_trial(0, 0), Err(PlanError::StopTooLong));
    }

    /// Drive a search against "clears at `first` minutes or more".
    fn run_search(first: u32, max_stop: u32) -> (Result<u32, PlanError>, u32) {
        let mut search = HoldSearch::new();
        let mut trials = 0u32;
        loop {
            trials = trials.saturating_add(1);
            assert!(trials <= HOLD_SEARCH_TRIALS, "search exceeded its bound");
            match search.advance(search.trial >= first, max_stop) {
                Ok(None) => {}
                Ok(Some(minutes)) => return (Ok(minutes), trials),
                Err(error) => return (Err(error), trials),
            }
        }
    }

    #[test]
    fn hold_search_finds_the_first_clearing_minute() {
        for first in (1..=700).chain([4095, 4096, 4097, 16_383, 16_384, 16_385, 20_159, 20_160]) {
            let (found, trials) = run_search(first, MAX_STOP_MINUTES);
            assert_eq!(found, Ok(first));
            assert!(trials <= HOLD_SEARCH_TRIALS, "{first}: {trials}");
        }
        // One minute is found in one trial.
        assert_eq!(run_search(1, 600), (Ok(1), 1));
        // A stop that clears exactly at the cap is allowed.
        assert_eq!(run_search(600, 600).0, Ok(600));
    }

    #[test]
    fn hold_search_gives_up_at_the_cap() {
        // Trials of 1, 2, 4, ... 512 and 600 minutes.
        assert_eq!(run_search(601, 600), (Err(PlanError::StopTooLong), 11));
        assert_eq!(run_search(u32::MAX, 2), (Err(PlanError::StopTooLong), 2));
        let (result, trials) = run_search(u32::MAX, MAX_STOP_MINUTES);
        assert_eq!(result, Err(PlanError::StopTooLong));
        assert!(trials <= HOLD_SEARCH_TRIALS / 2);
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
        let config = AscentConfig::default().with_last_stop(Meters::new(6));
        assert_eq!(next_up(Meters::new(12), &config), Ok(Meters::new(9)));
        assert_eq!(next_up(Meters::new(6), &config), Ok(Meters::ZERO));
        assert_eq!(next_up(Meters::new(4), &config), Ok(Meters::ZERO));
    }

    #[test]
    fn next_target_rounds_respects_last_stop_and_never_descends() {
        let config = AscentConfig::default().with_last_stop(Meters::new(6));
        let deep = Meters::new(30);
        assert_eq!(next_target(Meters::ZERO, deep, &config), Meters::ZERO);
        assert_eq!(next_target(Meters::new(1), deep, &config), Meters::new(6));
        assert_eq!(next_target(Meters::new(7), deep, &config), Meters::new(9));
        // Never deeper than the diver already is.
        assert_eq!(
            next_target(Meters::new(7), Meters::new(8), &config),
            Meters::new(8)
        );
    }

    #[test]
    fn write_stop_fills_in_order_and_refuses_overflow() {
        let mut out = [Stop::default(); 1];
        let stop = Stop {
            depth: Meters::new(6),
            ..Stop::default()
        };
        assert_eq!(write_stop(&mut out, 0, stop), Ok(1));
        assert_eq!(out.first().map(|s| s.depth), Some(Meters::new(6)));
        assert_eq!(
            write_stop(&mut out, 1, stop),
            Err(PlanError::BufferTooSmall)
        );
    }

    #[test]
    fn a_step_that_does_not_rise_is_no_progress() {
        let config = AscentConfig::default();
        let up = next_up(Meters::new(6), &config);
        assert_eq!(up, Ok(Meters::new(3)));
        assert_eq!(next_up(Meters::new(3), &config), Ok(Meters::ZERO));
        // `validate` refuses this interval, so the planner never gets here.
        let stuck = config.with_stop_interval(Meters::ZERO);
        assert_eq!(next_up(Meters::new(6), &stuck), Err(PlanError::NoProgress));
        assert_eq!(time_for(Meters::ZERO, Meters::new(10)), Minutes::ZERO);
    }

    #[test]
    fn totals_reject_a_dirty_surface() {
        let clean = DecoModel::new(
            Environment::default(),
            crate::Variant::C,
            crate::GradientFactors::default(),
        );
        let mut loaded = clean;
        loaded
            .record(Meters::new(40), Minutes::new(30), Gas::AIR)
            .unwrap();
        assert_eq!(
            totals(&loaded, Minutes::ZERO, Minutes::ZERO, false),
            Err(PlanError::NoProgress)
        );
        let summary = totals(&clean, Minutes::new(2), Minutes::new(3), true).unwrap();
        assert!(summary.started_above_ceiling);
        assert_eq!(summary.time_to_surface, Minutes::new(5));
        assert_eq!(summary.stop_time, Minutes::new(2));
    }

    #[test]
    fn usable_gas_reports_why_nothing_is_usable() {
        let config = AscentConfig::default();
        let env = Environment::default();
        let at = |depth: i64, gases: &[Gas]| {
            let depth = Meters::new(depth);
            usable_gas(gases, depth, depth, &config, &env)
        };
        assert_eq!(at(30, &[Gas::OXYGEN]), Err(PlanError::NoGasWithinMod));
        assert_eq!(at(5, &[Gas::AIR, Gas::OXYGEN]), Ok(Gas::OXYGEN));
        // 10/50 delivers 0.1 bar at the surface and 0.16 bar from 6 m down.
        let hypoxic = Gas::from_percent(10, 50).unwrap();
        assert_eq!(at(0, &[hypoxic]), Err(PlanError::NoBreathableGas));
        assert_eq!(at(3, &[hypoxic]), Err(PlanError::NoBreathableGas));
        assert_eq!(at(6, &[hypoxic]), Ok(hypoxic));
        assert_eq!(at(3, &[hypoxic, Gas::AIR]), Ok(Gas::AIR));
        // Within its limit at the deep end, breathable at the shallow end.
        let (deep, shallow) = (Meters::new(9), Meters::new(3));
        assert_eq!(
            usable_gas(&[hypoxic], deep, shallow, &config, &env),
            Err(PlanError::NoBreathableGas)
        );
        // With the check off, even a gas with no oxygen is selected.
        let off = config.with_min_ppo2(Bar::ZERO);
        let nitrogen = Gas::from_percent(0, 0).unwrap();
        assert_eq!(
            usable_gas(&[nitrogen], deep, shallow, &off, &env),
            Ok(nitrogen)
        );
    }

    #[test]
    fn gas_change_depths_sit_on_the_stop_grid() {
        let config = AscentConfig::default();
        let env = Environment::default();
        assert_eq!(
            switch_depth(Gas::OXYGEN, &config, &env),
            Some(Meters::new(6))
        );
        assert_eq!(
            switch_depth(Gas::EAN50, &config, &env),
            Some(Meters::new(21))
        );
        let nitrogen = Gas::from_percent(0, 0).unwrap();
        assert_eq!(switch_depth(nitrogen, &config, &env), None);
        assert_eq!(hypoxic_depth(nitrogen, &config, &env), None);
        // Air is breathable all the way up; 10/50 only from 6 m down.
        assert_eq!(hypoxic_depth(Gas::AIR, &config, &env), Some(Meters::ZERO));
        let hypoxic = Gas::from_percent(10, 50).unwrap();
        assert_eq!(hypoxic_depth(hypoxic, &config, &env), Some(Meters::new(6)));
    }

    #[test]
    fn legs_end_where_the_gas_or_the_rate_changes() {
        let config = AscentConfig::default();
        let env = Environment::default();
        let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
        let end = |from: i64, target: i64, config: &AscentConfig| {
            let from = Meters::new(from);
            let gas = travel_gas(&gases, from, config, &env).unwrap();
            leg_end(&gases, gas, from, Meters::new(target), config, &env)
        };
        // Air from 40 m is dropped for EAN50 at 21 m, and that for oxygen at 6 m.
        assert_eq!(end(40, 0, &config), Meters::new(21));
        assert_eq!(end(21, 0, &config), Meters::new(6));
        assert_eq!(end(6, 0, &config), Meters::ZERO);
        // A target deeper than the next change is where the leg ends.
        assert_eq!(end(40, 24, &config), Meters::new(24));
        // One gas, one rate: straight to the target.
        let air = [Gas::AIR];
        let gas = travel_gas(&air, Meters::new(40), &config, &env).unwrap();
        let straight = leg_end(&air, gas, Meters::new(40), Meters::ZERO, &config, &env);
        assert_eq!(straight, Meters::ZERO);
        // A last stop that is no gas's switch depth still ends the leg when
        // the gas has to change there: 14% oxygen is breathable down to 3 m,
        // but from a 6 m last stop the next move is the surface.
        let lean = Gas::from_percent(14, 0).unwrap();
        let alone = [lean];
        let deep_last = config.with_last_stop(Meters::new(6));
        let nine = Meters::new(9);
        assert_eq!(travel_gas(&alone, nine, &deep_last, &env), Ok(lean));
        let held = leg_end(&alone, lean, nine, Meters::ZERO, &deep_last, &env);
        assert_eq!(held, Meters::new(6));
        // A slower surfacing rate takes over at the last stop.
        let slow = config.with_surfacing_rate(Meters::new(3));
        let split = leg_end(&air, gas, Meters::new(40), Meters::ZERO, &slow, &env);
        assert_eq!(split, Meters::new(3));
    }
}
