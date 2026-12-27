//! Planning a whole dive, from the surface back to it.
//!
//! [`DecoModel::plan_ascent`] starts from a diver who is already deep. A dive
//! that has not happened yet starts from a list of levels instead. Everything
//! here is done by the calls a dive computer makes: the levels are recorded in
//! order on a copy of the model, and the ascent planner takes it from there.

use crate::ccr::Rebreather;
use crate::environment::Environment;
use crate::error::{Error, Field, PlanError};
use crate::gas::Gas;
use crate::model::{DecoModel, Supply};
use crate::oxygen::MAX_PPO2_WORKING;
use crate::plan::{AscentConfig, AscentSummary, Stop, check_loop_oxygen, time_for, usable_gas};
use crate::units::{Bar, Meters, Minutes};

/// A depth held for a time on one gas, as part of a planned dive.
///
/// `duration` counts from leaving the level before, or the surface, so it
/// includes the travel to `depth`. That is how dive tables and most planners
/// count bottom time.
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Level {
    /// The depth held.
    pub depth: Meters,
    /// Time from leaving the level before to leaving this one.
    pub duration: Minutes,
    /// The gas breathed.
    pub gas: Gas,
}

impl Level {
    /// A level at `depth` for `duration`, on `gas`.
    #[must_use]
    pub const fn new(depth: Meters, duration: Minutes, gas: Gas) -> Self {
        Level {
            depth,
            duration,
            gas,
        }
    }
}

/// [`Level`] for a diver on a rebreather.
#[derive(Debug, Clone, Copy, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct LoopLevel {
    /// The depth held.
    pub depth: Meters,
    /// Time from leaving the level before to leaving this one.
    pub duration: Minutes,
    /// The loop, at the setpoint it is run at here.
    pub ccr: Rebreather,
}

impl LoopLevel {
    /// A level at `depth` for `duration`, on `ccr`.
    #[must_use]
    pub const fn new(depth: Meters, duration: Minutes, ccr: Rebreather) -> Self {
        LoopLevel {
            depth,
            duration,
            ccr,
        }
    }
}

/// How the levels of a dive are travelled, and how the ascent is planned.
///
/// ```
/// use deco_core::{AscentConfig, DiveConfig, Meters};
///
/// let config = DiveConfig::default()
///     .with_descent_rate(Meters::new(15))
///     .with_ascent(AscentConfig::default().with_last_stop(Meters::new(6)));
/// assert_eq!(config.descent_rate(), Meters::new(15));
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DiveConfig {
    descent_rate: Meters,
    max_ppo2: Bar,
    ascent: AscentConfig,
}

impl Default for DiveConfig {
    /// 20 metres a minute down, at most [`MAX_PPO2_WORKING`] at the levels,
    /// and [`AscentConfig::default`].
    fn default() -> Self {
        DiveConfig {
            descent_rate: Meters::new(20),
            max_ppo2: MAX_PPO2_WORKING,
            ascent: AscentConfig::default(),
        }
    }
}

impl DiveConfig {
    /// Descent rate in metres per minute.
    #[must_use]
    pub const fn descent_rate(&self) -> Meters {
        self.descent_rate
    }

    /// Most oxygen the diver may breathe before the ascent begins.
    #[must_use]
    pub const fn max_ppo2(&self) -> Bar {
        self.max_ppo2
    }

    /// Settings for the ascent.
    #[must_use]
    pub const fn ascent(&self) -> AscentConfig {
        self.ascent
    }

    /// Set the descent rate in metres per minute.
    #[must_use]
    pub const fn with_descent_rate(mut self, descent_rate: Meters) -> Self {
        self.descent_rate = descent_rate;
        self
    }

    /// Set the most oxygen the diver may breathe before the ascent begins.
    /// [`AscentConfig::with_max_ppo2`] sets the limit for the ascent.
    #[must_use]
    pub const fn with_max_ppo2(mut self, max_ppo2: Bar) -> Self {
        self.max_ppo2 = max_ppo2;
        self
    }

    /// Set the settings for the ascent. Its ascent rate and its least oxygen
    /// pressure also apply between the levels.
    #[must_use]
    pub const fn with_ascent(mut self, ascent: AscentConfig) -> Self {
        self.ascent = ascent;
        self
    }

    /// Check the settings, as every plan does first.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidInput`] names the first setting out of range.
    pub fn validate(&self) -> Result<(), Error> {
        AscentConfig::validate(&self.ascent)?;
        crate::error::positive(self.descent_rate.0, Field::DescentRate)?;
        AscentConfig::validate(&self.ascent.at_levels(self.max_ppo2))
    }
}

/// A whole dive, as [`DecoModel::plan_dive`] works it out.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct DiveSummary<'a> {
    /// Total time from leaving the surface to being back at it.
    pub run_time: Minutes,
    /// Time from leaving the surface to starting the ascent: the levels
    /// together.
    pub bottom_time: Minutes,
    /// The ascent from the last level.
    pub ascent: AscentSummary<'a>,
    /// The model as the diver surfaces. Its [`DecoModel::oxygen`] has the
    /// oxygen clocks at the end of the dive, and a second dive can be planned
    /// from it after a [`DecoModel::surface_interval`].
    pub after: DecoModel,
}

/// A level on either kind of supply.
#[derive(Debug, Clone, Copy)]
struct Stay {
    depth: Meters,
    duration: Minutes,
    supply: Supply,
}

impl Stay {
    fn open(level: &Level) -> Stay {
        Stay {
            depth: level.depth,
            duration: level.duration,
            supply: Supply::Open(level.gas),
        }
    }

    fn on_loop(level: &LoopLevel) -> Stay {
        Stay {
            depth: level.depth,
            duration: level.duration,
            supply: Supply::Loop(level.ccr),
        }
    }

    /// The diver at the surface, about to go down to `first`.
    fn before(first: &Stay) -> Stay {
        Stay {
            depth: Meters::ZERO,
            duration: Minutes::ZERO,
            supply: first.supply,
        }
    }
}

impl DecoModel {
    /// Plan a whole dive: `levels` in order from the surface, and the ascent
    /// from the last of them.
    ///
    /// The levels are recorded on a copy of this model, so an earlier dive
    /// counts and the live model is untouched. The ascent is then what
    /// [`DecoModel::plan_ascent`] gives for `gases`, which has to include
    /// whatever is breathed on the way up, usually the bottom gas too.
    ///
    /// Between levels the diver goes down at [`DiveConfig::descent_rate`] and
    /// up at [`AscentConfig::ascent_rate`]. A gas is always switched at the
    /// shallower end: before going down, and after coming up. A gas with too
    /// little oxygen for the surface therefore needs a level before it on a
    /// travel gas.
    ///
    /// ```
    /// use deco_core::prelude::*;
    /// use deco_core::{DiveConfig, Level};
    ///
    /// let model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// let levels = [
    ///     Level::new(Meters::new(40), Minutes::new(20), Gas::AIR),
    ///     Level::new(Meters::new(25), Minutes::new(15), Gas::AIR),
    /// ];
    /// let gases = [Gas::AIR, Gas::EAN50];
    /// let mut stops = [Stop::default(); 16];
    /// let dive = model.plan_dive(&levels, &gases, &DiveConfig::default(), &mut stops)?;
    ///
    /// assert_eq!(dive.bottom_time, Minutes::new(35));
    /// assert_eq!(dive.run_time, dive.bottom_time + dive.ascent.time_to_surface);
    /// println!("{:.0}% CNS", dive.after.oxygen().cns_percent());
    /// # Ok::<(), PlanError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Returns [`PlanError`] as [`DecoModel::plan_ascent`] does, and also:
    ///
    /// - [`PlanError::NoLevels`] for an empty list.
    /// - [`PlanError::NoGasWithinMod`] or [`PlanError::NoBreathableGas`] if a
    ///   gas has too much or too little oxygen anywhere it is breathed on the
    ///   way to a level or at it.
    /// - [`PlanError::AboveCeiling`] if a level is above the ceiling on
    ///   arrival.
    /// - [`Error::InvalidInput`] with [`Field::Duration`] if the time at a
    ///   level is not positive or is too short to get there.
    pub fn plan_dive<'o>(
        &self,
        levels: &[Level],
        gases: &[Gas],
        config: &DiveConfig,
        out: &'o mut [Stop],
    ) -> Result<DiveSummary<'o>, PlanError> {
        config.validate()?;
        self.validate()?;
        let Some(first) = levels.first() else {
            return Err(PlanError::NoLevels);
        };
        let mut diver = *self;
        let mut at = Stay::before(&Stay::open(first));
        let mut bottom_time = Minutes::ZERO;
        for level in levels {
            at = diver.go_to(&at, Stay::open(level), config)?;
            bottom_time += at.duration;
        }
        debug_assert!(bottom_time > Minutes::ZERO, "every level takes time");
        let mut planner = diver.ascent_planner(at.depth, gases, &config.ascent)?;
        let ascent = planner.run(gases, out)?;
        Ok(DiveSummary::of(bottom_time, ascent, *planner.model()))
    }

    /// [`DecoModel::plan_dive`] for a diver who stays on a rebreather loop.
    ///
    /// Each level has its own loop, so the setpoint can change from one to the
    /// next. The ascent is what [`DecoModel::plan_loop_ascent`] gives for the
    /// loop of the last level.
    ///
    /// ```
    /// use deco_core::prelude::*;
    /// use deco_core::{DiveConfig, LoopLevel, Rebreather};
    ///
    /// let model = DecoModel::new(
    ///     Environment::SEA_LEVEL_SALT,
    ///     Variant::C,
    ///     GradientFactors::MODERATE,
    /// );
    /// let diluent = Gas::from_percent(18, 45)?;
    /// let low = Rebreather::new(Bar::from_millibar(700), diluent)?;
    /// let high = Rebreather::new(Bar::from_millibar(1300), diluent)?;
    /// // Down on the low setpoint, and on the bottom on the high one.
    /// let levels = [
    ///     LoopLevel::new(Meters::new(60), Minutes::new(3), low),
    ///     LoopLevel::new(Meters::new(60), Minutes::new(22), high),
    /// ];
    /// let mut stops = [Stop::default(); 24];
    /// let dive = model.plan_loop_dive(&levels, &DiveConfig::default(), &mut stops)?;
    /// assert_eq!(dive.bottom_time, Minutes::new(25));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As [`DecoModel::plan_dive`], with [`PlanError::NoGasWithinMod`] and
    /// [`PlanError::NoBreathableGas`] describing the loop.
    pub fn plan_loop_dive<'o>(
        &self,
        levels: &[LoopLevel],
        config: &DiveConfig,
        out: &'o mut [Stop],
    ) -> Result<DiveSummary<'o>, PlanError> {
        config.validate()?;
        self.validate()?;
        let Some(first) = levels.first() else {
            return Err(PlanError::NoLevels);
        };
        let mut diver = *self;
        let mut at = Stay::before(&Stay::on_loop(first));
        let mut ccr = first.ccr;
        let mut bottom_time = Minutes::ZERO;
        for level in levels {
            at = diver.go_to(&at, Stay::on_loop(level), config)?;
            ccr = level.ccr;
            bottom_time += at.duration;
        }
        debug_assert!(bottom_time > Minutes::ZERO, "every level takes time");
        let mut planner = diver.loop_ascent_planner(at.depth, &ccr, &config.ascent)?;
        let ascent = planner.0.run(&[], out)?;
        Ok(DiveSummary::of(bottom_time, ascent, *planner.model()))
    }

    /// Take the diver from one level to the next and hold there, and return
    /// where that leaves them.
    fn go_to(&mut self, from: &Stay, to: Stay, config: &DiveConfig) -> Result<Stay, PlanError> {
        crate::error::nonnegative(to.depth.0, Field::Depth)?;
        crate::error::positive(to.duration.0, Field::Duration)?;
        let env = *self.environment();
        crate::error::pressure(env.ambient_at(to.depth), Field::Depth)?;
        let down = to.depth > from.depth;
        // The switch is made at the shallower end.
        let on_the_way = if down { to.supply } else { from.supply };
        let travel = if down {
            time_for(to.depth - from.depth, config.descent_rate)
        } else {
            time_for(from.depth - to.depth, config.ascent.ascent_rate)
        };
        let limits = config.ascent.at_levels(config.max_ppo2);
        let (deep, shallow) = (from.depth.max(to.depth), from.depth.min(to.depth));
        check_supply(on_the_way, deep, shallow, &limits, &env)?;
        check_supply(to.supply, to.depth, to.depth, &limits, &env)?;
        if travel > to.duration {
            return Err(Error::InvalidInput(Field::Duration).into());
        }
        self.record_travel(from.depth, to.depth, travel, on_the_way)?;
        if self.ceiling() > to.depth {
            return Err(PlanError::AboveCeiling);
        }
        debug_assert!(travel <= to.duration, "the travel fits in the level");
        self.record_stay(to.depth, to.duration - travel, to.supply)?;
        Ok(to)
    }

    /// [`DecoModel::record_transit`] on either kind of supply.
    fn record_travel(
        &mut self,
        from: Meters,
        to: Meters,
        duration: Minutes,
        supply: Supply,
    ) -> Result<(), Error> {
        match supply {
            Supply::Open(gas) => self.record_transit(from, to, duration, gas),
            Supply::Loop(ccr) => self.record_loop_transit(from, to, duration, &ccr),
        }
    }

    /// [`DecoModel::record`] on either kind of supply.
    fn record_stay(
        &mut self,
        depth: Meters,
        duration: Minutes,
        supply: Supply,
    ) -> Result<(), Error> {
        match supply {
            Supply::Open(gas) => self.record(depth, duration, gas),
            Supply::Loop(ccr) => self.record_loop(depth, duration, &ccr),
        }
    }
}

impl<'a> DiveSummary<'a> {
    fn of(bottom_time: Minutes, ascent: AscentSummary<'a>, after: DecoModel) -> Self {
        DiveSummary {
            run_time: bottom_time + ascent.time_to_surface,
            bottom_time,
            ascent,
            after,
        }
    }
}

/// Check that a supply may be breathed from `deep` to `shallow`, as the ascent
/// planner would.
///
/// At one setpoint the oxygen in a loop only falls on the way up, so a loop is
/// checked at the deep end.
fn check_supply(
    supply: Supply,
    deep: Meters,
    shallow: Meters,
    limits: &AscentConfig,
    env: &Environment,
) -> Result<(), PlanError> {
    match supply {
        Supply::Open(gas) => usable_gas(&[gas], deep, shallow, limits, env).map(|_| ()),
        Supply::Loop(ccr) => check_loop_oxygen(&ccr, deep, limits, env),
    }
}
