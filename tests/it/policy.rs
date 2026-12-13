//! Planner policy: which gas is breathed where, how fast the diver moves, and
//! what happens when the ceiling is not where the plan expected it.

use crate::common::*;
use deco_core::*;

const TX_18_45: (f64, f64) = (0.18, 0.45);

/// A model after a square dive: descent at 20 m/min, then `minutes` at `depth`.
fn after_dive(depth: f64, minutes: f64, gas: Gas, gf: GradientFactors) -> DecoModel {
    let mut model = DecoModel::new(Environment::SEA_LEVEL_SALT, Variant::C, gf);
    let depth = Meters::new(depth);
    model
        .record_transit(Meters::ZERO, depth, Minutes::new(depth.get() / 20.0), gas)
        .unwrap();
    model.record(depth, Minutes::new(minutes), gas).unwrap();
    model
}

/// Replay a schedule, breathing `travel(depth)` on each leg that leaves
/// `depth`, with legs broken at `breaks`. Checks the diver never arrives above
/// the ceiling, every stop clears the next one, and none could be a minute
/// shorter unless `floor` minutes were being held for a gas switch.
fn replay(
    mut model: DecoModel,
    from: Meters,
    stops: &[Stop],
    breaks: &[f64],
    travel: impl Fn(f64) -> Gas,
    rate: f64,
    floor: f64,
) -> DecoModel {
    let mut depth = from.get();
    let ascend = |model: &mut DecoModel, depth: &mut f64, to: f64| {
        let mut waypoints: Vec<f64> = breaks
            .iter()
            .copied()
            .filter(|b| *b < *depth && *b > to)
            .collect();
        waypoints.sort_by(|a, b| b.total_cmp(a));
        waypoints.push(to);
        for next in waypoints {
            let leg = Minutes::new((*depth - next) / rate);
            model
                .record_transit(Meters::new(*depth), Meters::new(next), leg, travel(*depth))
                .unwrap();
            *depth = next;
            assert!(
                model.ceiling().get() <= next + 1e-6,
                "arrived at {next} m above a ceiling of {}",
                model.ceiling()
            );
        }
    };
    for (index, stop) in stops.iter().enumerate() {
        ascend(&mut model, &mut depth, stop.depth.get());
        let next = stops.get(index + 1).map_or(Meters::ZERO, |s| s.depth);
        if stop.duration.get() > floor {
            let mut early = model;
            early
                .record(stop.depth, stop.duration - Minutes::new(1.0), stop.gas)
                .unwrap();
            assert!(
                early.ceiling() > next,
                "stop at {} could have ended a minute sooner",
                stop.depth
            );
        }
        model.record(stop.depth, stop.duration, stop.gas).unwrap();
        assert!(
            model.ceiling() <= next,
            "left {} through the ceiling",
            stop.depth
        );
    }
    ascend(&mut model, &mut depth, 0.0);
    model
}

#[test]
fn a_decompression_gas_is_picked_up_on_the_way_to_the_first_stop() {
    let bottom = Gas::trimix(TX_18_45.0, TX_18_45.1).unwrap();
    let gases = [bottom, Gas::EAN50, Gas::OXYGEN];
    let model = after_dive(60.0, 12.0, bottom, GradientFactors::new(0.8, 0.8).unwrap());
    let from = Meters::new(60.0);
    let mut out = [Stop::default(); 32];
    let plan = model
        .plan_ascent(from, &gases, &AscentConfig::default(), &mut out)
        .unwrap();
    let first = plan.stops.first().unwrap();
    assert!(
        first.depth < Meters::new(21.0),
        "the first stop, at {}, is above the EAN50 switch",
        first.depth
    );
    assert!(!plan.started_above_ceiling);

    // Breathing EAN50 from 21 m and oxygen from 6 m reproduces every stop.
    let by_depth = |depth: f64| {
        if depth <= 6.0 {
            Gas::OXYGEN
        } else if depth <= 21.0 {
            Gas::EAN50
        } else {
            bottom
        }
    };
    let end = replay(model, from, plan.stops, &[21.0, 6.0], by_depth, 10.0, 0.0);
    assert!(!end.in_decompression());

    // Staying on the bottom mix to the first stop leaves the diver with a
    // deeper ceiling on arrival than switching at 21 m does.
    let arrive = |switch_at_21: bool| {
        let mut diver = model;
        let mut depth = from;
        if switch_at_21 {
            let to = Meters::new(21.0);
            diver
                .record_transit(depth, to, Minutes::new(3.9), bottom)
                .unwrap();
            depth = to;
        }
        let gas = if switch_at_21 { Gas::EAN50 } else { bottom };
        let leg = Minutes::new((depth.get() - first.depth.get()) / 10.0);
        diver.record_transit(depth, first.depth, leg, gas).unwrap();
        diver.ceiling_pressure()
    };
    assert!(arrive(false) > arrive(true));
}

#[test]
fn a_hypoxic_mix_is_not_planned_to_the_surface() {
    let hypoxic = Gas::trimix(0.10, 0.50).unwrap();
    let model = after_dive(60.0, 15.0, hypoxic, GradientFactors::MODERATE);
    let from = Meters::new(60.0);
    let config = AscentConfig::default();
    let mut out = [Stop::default(); 32];

    // On its own it cannot be breathed above 6 m.
    assert_eq!(
        model.plan_ascent(from, &[hypoxic], &config, &mut out),
        Err(PlanError::NoBreathableGas)
    );

    // With something to breathe shallow, it is dropped in time.
    let env = *model.environment();
    for gases in [
        &[hypoxic, Gas::EAN50, Gas::OXYGEN][..],
        &[hypoxic, Gas::OXYGEN][..],
    ] {
        let plan = model.plan_ascent(from, gases, &config, &mut out).unwrap();
        assert!(!plan.stops.is_empty());
        for stop in plan.stops {
            let ppo2 = stop.gas.ppo2(env.ambient_at(stop.depth));
            assert!(
                ppo2.get() >= MIN_PPO2.get() - 1e-9,
                "{:?} at {} delivers {ppo2}",
                stop.gas,
                stop.depth
            );
        }
        assert_eq!(plan.stops.last().unwrap().gas, Gas::OXYGEN);
    }

    // The check can be turned off, as the reference planners have it.
    let off = config.with_min_ppo2(Bar::ZERO);
    let plan = model.plan_ascent(from, &[hypoxic], &off, &mut out).unwrap();
    assert_eq!(plan.stops.last().unwrap().gas, hypoxic);
    assert_eq!(plan.stops.last().unwrap().depth, Meters::new(3.0));
}

#[test]
fn a_leg_stops_short_when_the_ceiling_deepens_on_the_way_up() {
    // A short deep dive and a very slow ascent: the slower compartments keep
    // loading on the way up, and the ceiling on arrival is deeper than the one
    // the diver left the bottom with.
    let gf = GradientFactors::new(0.85, 0.85).unwrap();
    let model = after_dive(60.0, 5.0, Gas::AIR, gf);
    let from = Meters::new(60.0);
    let rate = 1.0;
    let planned_from_the_bottom = next_stop_depth(model.ceiling(), Meters::new(3.0));
    let mut naive = model;
    let leg = Minutes::new((60.0 - planned_from_the_bottom.get()) / rate);
    naive
        .record_transit(from, planned_from_the_bottom, leg, Gas::AIR)
        .unwrap();
    assert!(
        naive.ceiling() > planned_from_the_bottom,
        "the scenario needs a ceiling that deepens during the ascent"
    );

    let config = AscentConfig::default().with_ascent_rate(rate);
    let mut out = [Stop::default(); 32];
    let plan = model
        .plan_ascent(from, &[Gas::AIR], &config, &mut out)
        .unwrap();
    assert!(plan.stops.first().unwrap().depth > planned_from_the_bottom);
    let end = replay(model, from, plan.stops, &[], |_| Gas::AIR, rate, 0.0);
    assert!(!end.in_decompression());
}

#[test]
fn a_start_above_the_ceiling_is_planned_from_the_first_stop() {
    let model = loaded();
    let ceiling = model.ceiling();
    assert!(ceiling > Meters::new(3.0));
    let first_stop = next_stop_depth(ceiling, Meters::new(3.0));
    let mut out = [Stop::default(); 32];
    let config = AscentConfig::default();

    for from in [Meters::ZERO, Meters::new(5.0)] {
        let plan = model
            .plan_ascent(from, &[Gas::AIR], &config, &mut out)
            .unwrap();
        assert!(plan.started_above_ceiling);
        // Stops the ceiling has cleared by the time the diver is back down
        // are skipped, so the first one written may be shallower.
        assert!(plan.stops.first().unwrap().depth <= first_stop);
        // The descent, the stops, and the way back up.
        let travel = (first_stop.get() - from.get()) / 10.0 + first_stop.get() / 10.0;
        close(
            plan.time_to_surface.get(),
            plan.stop_time.get() + travel,
            1e-9,
        );

        // The stops are those of a diver who went there and then ascended.
        let mut returned = model;
        let down = Minutes::new((first_stop.get() - from.get()) / 10.0);
        returned
            .record_transit(from, first_stop, down, Gas::AIR)
            .unwrap();
        let end = replay(
            returned,
            first_stop,
            plan.stops,
            &[],
            |_| Gas::AIR,
            10.0,
            0.0,
        );
        assert!(!end.in_decompression());
    }

    // From the first stop itself nothing is flagged.
    let plan = model
        .plan_ascent(first_stop, &[Gas::AIR], &config, &mut out)
        .unwrap();
    assert!(!plan.started_above_ceiling);

    // A planner can ask for the old refusal.
    let strict = config.with_require_below_ceiling(true);
    assert!(strict.require_below_ceiling() && !config.require_below_ceiling());
    assert_eq!(
        model.plan_ascent(Meters::ZERO, &[Gas::AIR], &strict, &mut out),
        Err(PlanError::AboveCeiling)
    );
    assert!(
        model
            .plan_ascent(first_stop, &[Gas::AIR], &strict, &mut out)
            .is_ok()
    );
}

#[test]
fn the_surfacing_rate_applies_from_the_last_stop() {
    let model = surface_model();
    let config = AscentConfig::default();
    assert_eq!(config.surfacing_rate(), config.ascent_rate());
    assert_eq!(config.with_ascent_rate(9.0).surfacing_rate(), 9.0);
    let slow = config.with_surfacing_rate(3.0);
    assert_eq!(slow.surfacing_rate(), 3.0);

    // No stops: 27 m at 10 m/min, then the last 3 m at 3 m/min.
    let from = Meters::new(30.0);
    let direct = model
        .plan_ascent(from, &[Gas::AIR], &config, &mut [])
        .unwrap();
    close(direct.time_to_surface.get(), 3.0, 1e-9);
    let plan = model
        .plan_ascent(from, &[Gas::AIR], &slow, &mut [])
        .unwrap();
    close(plan.time_to_surface.get(), 2.7 + 1.0, 1e-9);

    // With a 6 m last stop the slow part is 6 m long.
    let deep_last = slow.with_last_stop(Meters::new(6.0));
    let plan = model
        .plan_ascent(from, &[Gas::AIR], &deep_last, &mut [])
        .unwrap();
    close(plan.time_to_surface.get(), 2.4 + 2.0, 1e-9);

    // With stops, the schedule still holds up under replay.
    let loaded = loaded();
    let mut out = [Stop::default(); 32];
    let from = Meters::new(40.0);
    let plan = loaded
        .plan_ascent(from, &[Gas::AIR], &slow, &mut out)
        .unwrap();
    let travel = plan.time_to_surface.get() - plan.stop_time.get();
    close(travel, 3.7 + 1.0, 1e-9);

    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            config.with_surfacing_rate(bad).validate(),
            Err(Error::InvalidInput(Field::SurfacingRate))
        );
    }
}

#[test]
fn a_gas_switch_can_be_given_a_minimum_stop() {
    let bottom = Gas::trimix(TX_18_45.0, TX_18_45.1).unwrap();
    let gases = [bottom, Gas::EAN50, Gas::OXYGEN];
    let model = after_dive(60.0, 12.0, bottom, GradientFactors::new(0.8, 0.8).unwrap());
    let from = Meters::new(60.0);
    let mut out = [Stop::default(); 32];
    let plain = AscentConfig::default();
    assert_eq!(plain.gas_switch_minutes(), 0);
    let without = model.plan_ascent(from, &gases, &plain, &mut out).unwrap();
    assert!(without.stops.iter().all(|s| s.depth != Meters::new(21.0)));
    let plain_time = without.time_to_surface;

    let config = plain.with_gas_switch_minutes(2);
    assert_eq!(config.gas_switch_minutes(), 2);
    let plan = model.plan_ascent(from, &gases, &config, &mut out).unwrap();
    let at = |depth: f64| {
        plan.stops
            .iter()
            .find(|s| s.depth == Meters::new(depth))
            .copied()
    };
    // Held at 21 m for the switch although the ceiling asked for nothing there.
    let switch = at(21.0).expect("a stop at the EAN50 switch");
    assert_eq!(
        (switch.duration, switch.gas),
        (Minutes::new(2.0), Gas::EAN50)
    );
    assert!(at(6.0).is_some_and(|s| s.duration >= Minutes::new(2.0) && s.gas == Gas::OXYGEN));
    assert!(
        plan.stops
            .windows(2)
            .all(|pair| pair[0].depth > pair[1].depth)
    );
    assert!(plan.time_to_surface.get() <= plain_time.get() + 2.0 + 1e-9);

    let by_depth = |depth: f64| {
        if depth <= 6.0 {
            Gas::OXYGEN
        } else if depth <= 21.0 {
            Gas::EAN50
        } else {
            bottom
        }
    };
    let end = replay(model, from, plan.stops, &[21.0, 6.0], by_depth, 10.0, 2.0);
    assert!(!end.in_decompression());

    // A switch stop longer than the stop cap is a configuration error.
    assert_eq!(
        plain
            .with_max_stop_minutes(5)
            .with_gas_switch_minutes(6)
            .validate(),
        Err(Error::InvalidInput(Field::GasSwitchStop))
    );
}

#[test]
fn minimum_oxygen_setting_is_validated() {
    let config = AscentConfig::default();
    assert_eq!(config.min_ppo2(), MIN_PPO2);
    assert_eq!(config.with_min_ppo2(Bar::ZERO).validate(), Ok(()));
    for bad in [-0.1, f64::NAN, f64::INFINITY, 1.7] {
        assert_eq!(
            config.with_min_ppo2(Bar::new(bad)).validate(),
            Err(Error::InvalidInput(Field::MinPpo2))
        );
    }
}
