//! Cross-check against Subsurface.
//!
//! Subsurface is the most widely used open-source dive planner, and its
//! Bühlmann implementation has had a great deal more real-world exposure than
//! this one. Its planner test suite publishes expected results for concrete
//! profiles, which makes it usable as an oracle.
//!
//! To be precise about what this is: these tests compare against the
//! expectations Subsurface *asserts in its own test suite*, transcribed here.
//! Subsurface is not built or executed. The reference values come from
//! `tests/testplan.cpp` and the constants from `core/deco.cpp` and
//! `core/dive.cpp`.
//!
//! Most of Subsurface's planner tests run in VPMB mode, which is a different
//! decompression model entirely and not comparable. `testMetric` is the clean
//! Bühlmann case, and it runs at GF 100/100, which removes gradient factor
//! policy from the comparison as well.
//!
//! # Matching the environment
//!
//! Subsurface works in millimetres and millibar, and converts depth to pressure
//! with a specific weight derived from salinity:
//!
//! ```text
//! specific_weight = salinity * 0.981 / 100000     // mbar per mm
//! mbar = surface_pressure_mbar + depth_mm * specific_weight
//! ```
//!
//! At its test salinity of 10300 that is 9.897 metres per bar, not the
//! conventional 10.0 this crate defaults to, and its surface pressure is an
//! integer 1013 mbar rather than 1.01325 bar. Both are matched exactly below,
//! otherwise the comparison would be measuring unit conventions rather than
//! decompression.

use crate::common::*;

use deco_core::{
    AscentConfig, Bar, DecoModel, Environment, Gas, GradientFactors, MAX_PPO2_DECO, Meters,
    Minutes, Stop, Variant, richest_gas_within_mod,
};

/// Subsurface's seawater test salinity, in its own units.
pub(crate) const SUBSURFACE_TEST_SALINITY: f64 = 10300.0;

/// Subsurface's `1_atm`, which is an integer 1013 mbar.
const SUBSURFACE_ONE_ATM_BAR: f64 = 1.013;

/// Subsurface's descent rate in its planner tests, 23 m/min.
const DESCENT_RATE_M_PER_MIN: f64 = 23.0;

/// `prefs.ascrate50` and friends in `setupPrefs()`: 30 ft/min.
const ASCENT_RATE_M_PER_MIN: f64 = 9.144;

/// Reproduce Subsurface's depth-to-pressure model.
pub(crate) fn subsurface_env(salinity: f64) -> Environment {
    let mbar_per_mm = salinity * 0.981 / 100_000.0;
    let meters_per_bar = 1000.0 / (mbar_per_mm * 1000.0);
    Environment::new(Bar::new(SUBSURFACE_ONE_ATM_BAR), meters_per_bar).unwrap()
}

/// Subsurface computes `droptime` with integer millimetre arithmetic:
/// `depth_mm * 60 / descent_rate_mm`, truncated to whole seconds.
fn droptime(depth_m: f64) -> Minutes {
    let seconds = (depth_m * 1000.0 * 60.0 / (DESCENT_RATE_M_PER_MIN * 1000.0)) as i64;
    Minutes::from_secs(seconds as f64)
}

#[test]
fn water_model_matches_subsurface_specific_weight() {
    let env = subsurface_env(SUBSURFACE_TEST_SALINITY);
    // 10 m of their seawater is 1.01043 bar, so 9.897 m per bar.
    close(env.meters_per_bar(), 9.89678, 1e-4);
    close(
        env.ambient_at(Meters::new(10.0)).get(),
        1.013 + 1.01043,
        1e-4,
    );
}

/// Subsurface's `testMetric`, from `tests/testplan.cpp`.
///
/// 79 m for a 30 minute bottom phase on 15/45 trimix, with EAN36 and oxygen as
/// decompression gases, GF 100/100, ZH-L16C. It asserts a total dive runtime of
/// 109 minutes, and gas switches at 33 m and 6 m.
///
/// Subsurface's planner does a number of things this crate does not: variable
/// ascent rates by depth zone, gas switch durations, whole-minute stop
/// rounding, and its own minimum-gas calculation. Agreement to the minute is
/// not expected and would be slightly suspicious. Agreement to a couple of
/// minutes on a 109 minute runtime says the underlying model is the same.
#[test]
fn subsurface_test_metric_runtime() {
    const EXPECTED_RUNTIME_MINUTES: f64 = 109.0;
    const BOTTOM_PHASE_MINUTES: f64 = 30.0;

    let env = subsurface_env(SUBSURFACE_TEST_SALINITY);
    let bottom_gas = Gas::trimix(0.15, 0.45).expect("valid mix");
    let gases = [
        bottom_gas,
        Gas::nitrox(0.36).expect("valid mix"),
        Gas::OXYGEN,
    ];

    let mut model = DecoModel::new(env, Variant::C, GradientFactors::RAW);

    let descent = droptime(79.0);
    model
        .record_transit(Meters::ZERO, Meters::new(79.0), descent, bottom_gas)
        .unwrap();
    model
        .record(
            Meters::new(79.0),
            Minutes::new(BOTTOM_PHASE_MINUTES) - descent,
            bottom_gas,
        )
        .unwrap();

    let config = AscentConfig::default()
        .with_stop_interval(Meters::new(3.0))
        .with_ascent_rate(ASCENT_RATE_M_PER_MIN)
        .with_max_ppo2(MAX_PPO2_DECO)
        // setupPrefs() sets prefs.last_stop = true, meaning 6 m.
        .with_last_stop(Meters::new(6.0));

    let mut stops = [Stop::default(); 32];
    let plan = model
        .plan_ascent(Meters::new(79.0), &gases, &config, &mut stops)
        .expect("schedule fits");

    let runtime = BOTTOM_PHASE_MINUTES + plan.time_to_surface.get();
    close(runtime, EXPECTED_RUNTIME_MINUTES, 2.0);

    // Sanity on the shape: stops get shallower, and the 6 m stop is the longest
    // because it is absorbing everything the 3 m stop would otherwise take.
    for pair in plan.stops.windows(2) {
        assert!(pair[0].depth.get() > pair[1].depth.get());
    }
    let last = plan.stops.last().expect("at least one stop");
    close(last.depth.get(), 6.0, 1e-9);
    assert!(last.duration.get() > 20.0);
}

/// One foot, in metres.
const FOOT: f64 = 0.3048;

/// Subsurface's `testImperial`, from `tests/testplan.cpp`.
///
/// The `testMetric` dive planned in imperial units: 260 ft rather than 79 m,
/// 10 ft stop increments with the last stop at 20 ft, and a 30 ft/min ascent.
/// Subsurface asserts a runtime of 111 minutes less 2 seconds, and gas changes
/// to EAN36 at 110 ft (33.528 m) and to oxygen at 20 ft (6.096 m).
///
/// The same caveats as `testMetric` apply: agreement to a couple of minutes is
/// what to expect from two different planners on the same model.
#[test]
fn subsurface_test_imperial_runtime() {
    const EXPECTED_RUNTIME_SECONDS: f64 = 111.0 * 60.0 - 2.0;
    const BOTTOM_PHASE_MINUTES: f64 = 30.0;

    let env = subsurface_env(SUBSURFACE_TEST_SALINITY);
    let bottom_gas = Gas::trimix(0.15, 0.45).expect("valid mix");
    let ean36 = Gas::nitrox(0.36).expect("valid mix");
    let gases = [bottom_gas, ean36, Gas::OXYGEN];
    let depth = Meters::new(260.0 * FOOT);

    // Subsurface: 79248 mm * 60 / 22860 mm (75 ft/min) = 208 s exactly.
    let descent = Minutes::from_secs(208.0);
    let mut model = DecoModel::new(env, Variant::C, GradientFactors::RAW);
    model
        .record_transit(Meters::ZERO, depth, descent, bottom_gas)
        .unwrap();
    model
        .record(
            depth,
            Minutes::new(BOTTOM_PHASE_MINUTES) - descent,
            bottom_gas,
        )
        .unwrap();

    let config = AscentConfig::default()
        .with_stop_interval(Meters::new(10.0 * FOOT))
        .with_last_stop(Meters::new(20.0 * FOOT))
        .with_ascent_rate(30.0 * FOOT)
        .with_max_ppo2(MAX_PPO2_DECO);
    let mut stops = [Stop::default(); 32];
    let plan = model
        .plan_ascent(depth, &gases, &config, &mut stops)
        .expect("schedule fits");

    let runtime = BOTTOM_PHASE_MINUTES + plan.time_to_surface.get();
    close(runtime, EXPECTED_RUNTIME_SECONDS / 60.0, 2.0);

    // Every stop sits on the 10 ft grid, and the last one is at 20 ft.
    for stop in plan.stops {
        let feet = stop.depth.get() / FOOT;
        close(feet, feet.round(), 1e-9);
        assert_eq!(feet.round() as i64 % 10, 0, "stop at {feet} ft");
    }
    let last = plan.stops.last().expect("at least one stop");
    close(last.depth.get(), 20.0 * FOOT, 1e-9);

    // Gas changes where Subsurface asserts them: EAN36 is usable at 110 ft but
    // not at 120 ft, and oxygen at the 20 ft stop.
    let tolerance = config.gas_switch_tolerance();
    let pick = |feet: f64| {
        richest_gas_within_mod(
            &gases,
            Meters::new(feet * FOOT),
            MAX_PPO2_DECO,
            tolerance,
            &env,
        )
        .expect("something is breathable")
    };
    assert_eq!(pick(120.0), bottom_gas);
    assert_eq!(pick(110.0), ean36);
    assert_eq!(pick(30.0), ean36);
    assert_eq!(pick(20.0), Gas::OXYGEN);
    assert_eq!(last.gas, Gas::OXYGEN);
}

/// The same profile with a conventional 3 m last stop, which is what this crate
/// defaults to. Subsurface's figure is for a 6 m last stop, so this is a
/// consistency check rather than a parity one: moving the obligation between
/// 6 m and 3 m should barely change the total.
#[test]
fn last_stop_depth_barely_changes_total_runtime() {
    let env = subsurface_env(SUBSURFACE_TEST_SALINITY);
    let bottom_gas = Gas::trimix(0.15, 0.45).expect("valid mix");
    let gases = [
        bottom_gas,
        Gas::nitrox(0.36).expect("valid mix"),
        Gas::OXYGEN,
    ];

    let build = || {
        let mut model = DecoModel::new(env, Variant::C, GradientFactors::RAW);
        let descent = droptime(79.0);
        model
            .record_transit(Meters::ZERO, Meters::new(79.0), descent, bottom_gas)
            .unwrap();
        model
            .record(Meters::new(79.0), Minutes::new(30.0) - descent, bottom_gas)
            .unwrap();
        model
    };

    let mut totals = [0.0f64; 2];
    for (slot, last_stop) in totals.iter_mut().zip([6.0, 3.0]) {
        let config = AscentConfig::default()
            .with_ascent_rate(ASCENT_RATE_M_PER_MIN)
            .with_last_stop(Meters::new(last_stop));
        let mut stops = [Stop::default(); 32];
        let plan = build()
            .plan_ascent(Meters::new(79.0), &gases, &config, &mut stops)
            .expect("schedule fits");
        *slot = 30.0 + plan.time_to_surface.get();
    }

    // Both land on Subsurface's 109, and within a minute of each other.
    close(totals[0], 109.0, 2.0);
    close(totals[1], 109.0, 2.0);
    close(totals[0], totals[1], 1.5);
}

/// A planner that surfaces from the last stop while a ceiling still exists
/// above it is broken, and this is the regression that caught it.
///
/// With `last_stop` deeper than `stop_interval`, the whole remaining obligation
/// has to be discharged at the last stop, because the next move is the surface.
/// An earlier version waited only until the ceiling cleared the *next
/// increment*, and surfaced a diver through 4 m of live ceiling, shaving 17
/// minutes off the runtime.
#[test]
fn last_stop_holds_until_the_ceiling_reaches_the_surface() {
    let env = subsurface_env(SUBSURFACE_TEST_SALINITY);
    let bottom_gas = Gas::trimix(0.15, 0.45).expect("valid mix");
    let gases = [
        bottom_gas,
        Gas::nitrox(0.36).expect("valid mix"),
        Gas::OXYGEN,
    ];

    let mut model = DecoModel::new(env, Variant::C, GradientFactors::RAW);
    let descent = droptime(79.0);
    model
        .record_transit(Meters::ZERO, Meters::new(79.0), descent, bottom_gas)
        .unwrap();
    model
        .record(Meters::new(79.0), Minutes::new(30.0) - descent, bottom_gas)
        .unwrap();

    let config = AscentConfig::default()
        .with_ascent_rate(ASCENT_RATE_M_PER_MIN)
        .with_last_stop(Meters::new(6.0));
    let mut stops = [Stop::default(); 32];
    let plan = model
        .plan_ascent(Meters::new(79.0), &gases, &config, &mut stops)
        .expect("fits");

    // Replay the schedule and confirm the diver is genuinely clear at the end.
    let mut replay = model;
    let mut depth = Meters::new(79.0);
    for stop in plan.stops {
        let leg = Minutes::new((depth.get() - stop.depth.get()) / ASCENT_RATE_M_PER_MIN);
        replay
            .record_transit(depth, stop.depth, leg, stop.gas)
            .unwrap();
        replay.record(stop.depth, stop.duration, stop.gas).unwrap();
        depth = stop.depth;
    }
    assert!(
        !replay.in_decompression(),
        "schedule ends with a live ceiling of {:.2} m",
        replay.ceiling().get()
    );
}

/// Subsurface asserts the first gas change to EAN36 happens at 33 m.
///
/// Its `gas_mod` rounds the switch depth to 3 m increments with a deliberate
/// upward fudge, documented in `core/dive.cpp` as: *"Rounding should be towards
/// lower=safer depths but we give a bit of fudge to all to switch to o2 at 6m.
/// So from .9 we round up."* This crate reaches the same place with the
/// `gas_switch_tolerance` on [`AscentConfig`].
#[test]
fn gas_switch_depths_match_subsurface() {
    let env = subsurface_env(SUBSURFACE_TEST_SALINITY);
    let bottom_gas = Gas::trimix(0.15, 0.45).expect("valid mix");
    let ean36 = Gas::nitrox(0.36).expect("valid mix");
    let gases = [bottom_gas, ean36, Gas::OXYGEN];
    let tolerance = Meters::new(0.3);

    let pick = |depth: f64| {
        richest_gas_within_mod(&gases, Meters::new(depth), MAX_PPO2_DECO, tolerance, &env)
            .expect("something is breathable")
    };

    // EAN36's MOD is 34.09 m here, so 33 m is the first 3 m stop it is legal
    // on and 36 m is still bottom gas. Subsurface asserts the switch at 33 m.
    assert_eq!(pick(36.0), bottom_gas);
    assert_eq!(pick(33.0), ean36);

    // Oxygen's MOD works out to 5.94 m against this water model, so an exact
    // comparison would push the switch to 3 m. Subsurface asserts 6 m, and the
    // tolerance is what gets us there too.
    assert_eq!(pick(6.0), Gas::OXYGEN);
    assert_eq!(
        richest_gas_within_mod(&gases, Meters::new(6.0), MAX_PPO2_DECO, Meters::ZERO, &env)
            .expect("something is breathable"),
        ean36,
        "without tolerance oxygen is correctly but unhelpfully rejected at 6 m"
    );
}

/// Subsurface's recreational-mode tests: 20 m for 20 minutes on air must plan
/// cleanly, 50 m for 50 minutes must be rejected for exceeding the
/// no-decompression limit.
#[test]
fn recreational_ndl_boundaries_match_subsurface() {
    let env = subsurface_env(SUBSURFACE_TEST_SALINITY);

    let owes_deco = |depth_m: f64, total_minutes: f64| {
        let mut model = DecoModel::new(env, Variant::C, GradientFactors::RAW);
        let descent = droptime(depth_m);
        model
            .record_transit(Meters::ZERO, Meters::new(depth_m), descent, Gas::AIR)
            .unwrap();
        model
            .record(
                Meters::new(depth_m),
                Minutes::new(total_minutes) - descent,
                Gas::AIR,
            )
            .unwrap();
        model.in_decompression()
    };

    assert!(
        !owes_deco(20.0, 20.0),
        "20 m for 20 min should be within NDL"
    );
    assert!(owes_deco(50.0, 50.0), "50 m for 50 min should exceed NDL");
}

/// Subsurface's ZH-L16C tables, transcribed from `core/deco.cpp`, must match
/// the ones this crate ships exactly.
#[test]
fn coefficient_tables_match_subsurface() {
    // buehlmann_N2_a, buehlmann_N2_b, buehlmann_N2_t_halflife
    let n2_a = [
        1.1696, 1.0, 0.8618, 0.7562, 0.62, 0.5043, 0.441, 0.4, 0.375, 0.35, 0.3295, 0.3065, 0.2835,
        0.261, 0.248, 0.2327,
    ];
    let n2_b = [
        0.5578, 0.6514, 0.7222, 0.7825, 0.8126, 0.8434, 0.8693, 0.8910, 0.9092, 0.9222, 0.9319,
        0.9403, 0.9477, 0.9544, 0.9602, 0.9653,
    ];
    let n2_h = [
        5.0, 8.0, 12.5, 18.5, 27.0, 38.3, 54.3, 77.0, 109.0, 146.0, 187.0, 239.0, 305.0, 390.0,
        498.0, 635.0,
    ];
    let he_a = [
        1.6189, 1.383, 1.1919, 1.0458, 0.922, 0.8205, 0.7305, 0.6502, 0.595, 0.5545, 0.5333,
        0.5189, 0.5181, 0.5176, 0.5172, 0.5119,
    ];
    let he_b = [
        0.4770, 0.5747, 0.6527, 0.7223, 0.7582, 0.7957, 0.8279, 0.8553, 0.8757, 0.8903, 0.8997,
        0.9073, 0.9122, 0.9171, 0.9217, 0.9267,
    ];
    let he_h = [
        1.88, 3.02, 4.72, 6.99, 10.21, 14.48, 20.53, 29.11, 41.20, 55.19, 70.69, 90.34, 115.29,
        147.42, 188.24, 240.03,
    ];

    let ours_n2 = Variant::C.nitrogen();
    let ours_he = Variant::C.helium();
    for i in 0..deco_core::COMPARTMENTS {
        close(ours_n2.a[i], n2_a[i], 1e-9);
        close(ours_n2.b[i], n2_b[i], 1e-9);
        close(ours_n2.half_times[i], n2_h[i], 1e-9);
        close(ours_he.a[i], he_a[i], 1e-9);
        close(ours_he.b[i], he_b[i], 1e-9);
        close(ours_he.half_times[i], he_h[i], 1e-9);
    }
}
