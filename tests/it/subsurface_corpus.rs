//! Cross-check against Subsurface's planner over a generated corpus.
//!
//! `tests/it/subsurface_parity.rs` checks the expectations Subsurface asserts in
//! its own test suite. This goes further: Subsurface was built from source and
//! its Bühlmann planner run over 1000 seeded profiles (air, nitrox, single-gas
//! trimix, and trimix with up to three decompression gases, across a spread of
//! gradient factors). `tests/it/fixtures/subsurface.json` holds what it
//! planned. `tools/subsurface/run.sh` regenerates it; nothing here runs
//! Subsurface, and no Subsurface code is in this repository.
//!
//! # Two ways of applying gradient factors
//!
//! Subsurface's schedules are longer than this crate's on deep dives, by up to
//! an hour on a five hour trimix dive. That is not a disagreement about the
//! model. Baker's gradient factor method, which this crate and DecoTengu
//! implement, interpolates the *gradient factor* linearly in depth between the
//! GF Low anchor and the surface, then applies it to the M-value line. Because
//! the M-value line is itself linear in pressure, the tolerated tension that
//! results is a parabola. Subsurface instead interpolates the *tolerated
//! tension* linearly between those two endpoints (the closed form in
//! `tissue_tolerance_calc` in its `core/deco.cpp`), which is the chord under
//! that parabola. The chord allows less than the parabola everywhere between
//! the anchor and the surface, so Subsurface holds stops longer, and the deeper
//! the anchor the bigger the gap.
//!
//! The tests therefore split in two:
//!
//! - **Replay.** Each Subsurface schedule is replayed through this crate's
//!   tissue model. Subsurface's own ceiling formula and departure test,
//!   evaluated on this crate's tissues, must let the diver leave each stop at
//!   the minute Subsurface left it, and not a minute sooner.
//!   This checks tissue loading, gas blending and the GF Low anchor against an
//!   independent implementation stop by stop, independent of planner policy.
//! - **Planner.** This crate's own schedules are compared with Subsurface's at
//!   runtime level, within a band that allows for the interpolation difference.

use crate::subsurface_parity::{SUBSURFACE_TEST_SALINITY, subsurface_env};

use deco_core::{
    AscentConfig, Bar, COMPARTMENTS, DecoModel, Environment, Gas, GradientFactors,
    MAX_PLAN_ITERATIONS, MAX_PPO2_DECO, Meters, Minutes, Stop, Tissues, Variant,
    richest_gas_within_mod,
};
use serde_json::Value;

const FIXTURE: &str = include_str!("fixtures/subsurface.json");

/// Subsurface's `N2_IN_AIR`, which it equilibrates surface tissues with.
const SUBSURFACE_N2_IN_AIR: f64 = 0.781;

/// Subsurface's `gf_low_position_min`: the GF Low anchor is never shallower
/// than this far below the surface.
const SUBSURFACE_MIN_ANCHOR_BAR: f64 = 1.0;

/// The ascent rate both planners use. 9 m/min is exactly Subsurface's 150 mm/s.
const ASCENT_RATE: f64 = 9.0;

/// Subsurface leaves a stop once its trial ascent to the next stop passes.
/// Replayed on this crate's tissues, that trial passes at Subsurface's
/// departure time to within this much ceiling. Observed worst: 3.7 mm.
const DEPARTURE_TOLERANCE_M: f64 = 0.01;

/// Subsurface departs on whole minutes of runtime, so a minute earlier its
/// trial ascent must still have failed. Replayed here it may pass by this
/// much, from differences in integration between the two implementations.
/// Observed worst: 54 mm.
const EARLIER_TOLERANCE_M: f64 = 0.06;

/// The same for the first stop, where Subsurface's free ascent from the
/// bottom, integrated in two-second steps at the starting depth of each,
/// leaves its tissues slightly more loaded than the exact ramp used here.
/// Observed worst: 122 mm.
const EARLIER_FIRST_STOP_TOLERANCE_M: f64 = 0.13;

/// After the replayed final ascent the diver must be clear. Observed: 3 mm.
const SURFACE_TOLERANCE_M: f64 = 0.01;

/// Both implementations track the deepest GF Low ceiling of the dive.
/// Observed largest difference: 0.005 bar.
const ANCHOR_TOLERANCE_BAR: f64 = 0.01;

/// This crate is never meaningfully longer than Subsurface. Observed: 4.2 min.
const PLANNER_LONGER_MINUTES: f64 = 5.0;

/// How much shorter this crate's runtime may be, for the interpolation
/// difference. Observed worst cases: 60 minutes on a 316 minute multi-gas
/// dive, 53 on a 344 minute trimix dive, 8.4 on a 49 minute air dive.
fn planner_shorter_minutes(runtime: f64) -> f64 {
    5.0 + 0.25 * runtime
}

fn fixture() -> Value {
    serde_json::from_str(FIXTURE).expect("fixture parses")
}

fn number(value: &Value) -> f64 {
    value.as_f64().expect("fixture field is a number")
}

struct Case<'a> {
    raw: &'a Value,
}

impl Case<'_> {
    fn all(root: &Value) -> impl Iterator<Item = Case<'_>> {
        root["cases"]
            .as_array()
            .expect("cases array")
            .iter()
            .map(|raw| Case { raw })
    }

    fn id(&self) -> &str {
        self.raw["id"].as_str().expect("id")
    }

    fn depth(&self) -> f64 {
        number(&self.raw["depth"])
    }

    fn bottom_time(&self) -> f64 {
        number(&self.raw["bottom_time"])
    }

    fn gradient_factors(&self) -> GradientFactors {
        GradientFactors::new(
            number(&self.raw["gf_low"]) / 100.0,
            number(&self.raw["gf_high"]) / 100.0,
        )
        .unwrap()
    }

    fn bottom_gas(&self) -> Gas {
        let mix = &self.raw["bottom_gas"];
        Gas::new(number(&mix[0]) / 100.0, number(&mix[1]) / 100.0).unwrap()
    }

    fn gases(&self) -> Vec<Gas> {
        let mut gases = vec![self.bottom_gas()];
        for name in self.raw["deco_gases"].as_array().expect("deco_gases") {
            gases.push(match name.as_str() {
                Some("EAN36") => Gas::nitrox(0.36).unwrap(),
                Some("EAN50") => Gas::EAN50,
                Some("EAN80") => Gas::nitrox(0.80).unwrap(),
                Some("OXYGEN") => Gas::OXYGEN,
                other => panic!("{}: unknown gas {other:?}", self.id()),
            });
        }
        gases
    }

    /// Subsurface's schedule: stops as (depth, minutes), deepest first.
    fn stops(&self) -> Vec<(f64, f64)> {
        self.raw["expected"]["stops"]
            .as_array()
            .expect("stops")
            .iter()
            .map(|stop| (number(&stop[0]), number(&stop[1]) / 60.0))
            .collect()
    }

    fn runtime(&self) -> f64 {
        number(&self.raw["expected"]["runtime_s"]) / 60.0
    }

    /// Subsurface's `gf_low_pressure_this_dive` at the end of the dive.
    fn anchor(&self) -> f64 {
        number(&self.raw["expected"]["gf_low_pressure_bar"])
    }
}

fn environment() -> Environment {
    subsurface_env(SUBSURFACE_TEST_SALINITY)
}

/// A model at Subsurface's surface equilibrium, at the end of the bottom phase.
fn at_bottom(case: &Case<'_>) -> DecoModel {
    let env = environment();
    let mut model = DecoModel::new(env, Variant::C, case.gradient_factors());
    let start = SUBSURFACE_N2_IN_AIR * (env.surface_pressure().get() - Bar::WATER_VAPOUR.get());
    let mut snapshot = model.snapshot();
    snapshot.tissues = Tissues::from_tensions([start; COMPARTMENTS], [0.0; COMPARTMENTS]).unwrap();
    model = DecoModel::restore(snapshot).unwrap();

    let depth = Meters::new(case.depth());
    let descent = Minutes::from_secs(number(&case.raw["droptime_s"]));
    let gas = case.bottom_gas();
    model
        .record_transit(Meters::ZERO, depth, descent, gas)
        .unwrap();
    model
        .record(depth, Minutes::new(case.bottom_time()) - descent, gas)
        .unwrap();
    model
}

/// Subsurface's tolerated ambient pressure for the GF Low anchor `anchor`,
/// transcribed from `tissue_tolerance_calc`, evaluated on this crate's tissues
/// and returned as a depth.
fn subsurface_ceiling(model: &DecoModel, anchor: f64) -> f64 {
    let surface = model.environment().surface_pressure().get();
    let gf = model.gradient_factors();
    let (low, high) = (gf.low(), gf.high());
    let tissues = model.tissues();
    let mut tolerated = 0.0f64;
    for i in 0..COMPARTMENTS {
        let a = tissues.blended_a(i, Variant::C).unwrap();
        let b = tissues.blended_b(i, Variant::C).unwrap();
        let tension = tissues.tension(i).unwrap();
        // Subsurface skips a compartment whose surface allowance at GF High is
        // not below its anchor allowance at GF Low; the closed form below
        // degenerates there.
        if (surface / b + a - surface) * high + surface >= (anchor / b + a - anchor) * low + anchor
        {
            continue;
        }
        let numerator = -a * b * (high * anchor - low * surface)
            - (1.0 - b) * (high - low) * anchor * surface
            + b * (anchor - surface) * tension;
        let denominator = -a * b * (high - low)
            + (1.0 - b) * (low * anchor - high * surface)
            + b * (anchor - surface);
        tolerated = tolerated.max(numerator / denominator);
    }
    model
        .environment()
        .depth_at(Bar::new(tolerated))
        .get()
        .max(0.0)
}

/// The gas Subsurface breathes leaving `depth`: the richest within its MOD,
/// which this crate's selection reproduces.
fn gas_at(gases: &[Gas], depth: f64) -> Gas {
    richest_gas_within_mod(
        gases,
        Meters::new(depth),
        MAX_PPO2_DECO,
        Meters::new(0.3),
        &environment(),
    )
    .expect("a gas is breathable")
}

/// Ascend in 3 m grid steps, switching gas at each grid depth as Subsurface does.
fn ascend(model: &mut DecoModel, gases: &[Gas], from: f64, to: f64) {
    let mut depth = from;
    while depth > to + 1e-9 {
        let next = (((depth - 1e-9) / 3.0).floor() * 3.0).max(to);
        model
            .record_transit(
                Meters::new(depth),
                Meters::new(next),
                Minutes::new((depth - next) / ASCENT_RATE),
                gas_at(gases, depth),
            )
            .unwrap();
        depth = next;
    }
}

/// Subsurface's `trial_ascent` from `depth` to `stop_level`: two-second steps
/// at constant depth, at 9 m/min. Returns the worst amount, in metres, by which
/// the ceiling is deeper than where the next step takes the diver; Subsurface
/// lets the diver go when that is not positive.
fn trial_excess(model: &DecoModel, gas: Gas, depth: f64, stop_level: f64, anchor: f64) -> f64 {
    let mut probe = *model;
    let step = ASCENT_RATE / 30.0;
    let mut at = depth;
    let mut worst = f64::NEG_INFINITY;
    while at > stop_level + 1e-9 {
        let delta = step.min(at - stop_level);
        probe
            .record(Meters::new(at), Minutes::from_secs(2.0), gas)
            .unwrap();
        worst = worst.max(subsurface_ceiling(&probe, anchor) - (at - delta));
        at -= delta;
    }
    worst
}

#[test]
fn fixture_covers_the_intended_corpus() {
    let root = fixture();
    let cases: Vec<_> = Case::all(&root).collect();
    assert_eq!(cases.len(), 1000);
    let with_stops = cases.iter().filter(|case| !case.stops().is_empty()).count();
    assert!(with_stops > 700, "only {with_stops} profiles need stops");
    assert!(cases.iter().any(|case| case.bottom_gas().he() > 0.0));
    assert!(cases.iter().any(|case| case.gases().len() == 4));
}

#[test]
fn gf_low_anchor_matches_subsurface() {
    let root = fixture();
    let floor = environment().surface_pressure().get() + SUBSURFACE_MIN_ANCHOR_BAR;
    let (mut compared, mut without_obligation) = (0, 0);
    for case in Case::all(&root) {
        // Below Subsurface's floor its anchor is the floor, not the loading.
        if case.anchor() <= floor + 1e-6 {
            continue;
        }
        let model = at_bottom(&case);
        // This crate holds no anchor until the diver owes decompression.
        // Subsurface anchors as soon as GF Low alone would ask for a stop.
        if !model.in_decompression() {
            assert_eq!(model.snapshot().gradient_reference, None, "{}", case.id());
            without_obligation += 1;
            continue;
        }
        let ours = model
            .snapshot()
            .gradient_reference
            .expect("a diver who owes decompression has a reference")
            .get();
        assert!(
            (ours - case.anchor()).abs() <= ANCHOR_TOLERANCE_BAR,
            "{}: GF Low anchored at {ours:.4} bar, Subsurface {:.4}",
            case.id(),
            case.anchor()
        );
        compared += 1;
    }
    assert!(compared > 500, "only {compared} anchors compared");
    // Observed: 603 compared, 1 without an obligation at the bottom.
    assert!(
        without_obligation < 10,
        "{without_obligation} dives owed nothing"
    );
}

#[test]
fn subsurface_schedules_clear_exactly_on_this_crates_tissues() {
    let root = fixture();
    let mut failures = Vec::new();
    let mut stops_checked = 0;

    for case in Case::all(&root) {
        let gases = case.gases();
        let anchor = case.anchor();
        let mut model = at_bottom(&case);
        let mut depth = case.depth();

        for (index, (stop, minutes)) in case.stops().into_iter().enumerate() {
            ascend(&mut model, &gases, depth, stop);
            let gas = gas_at(&gases, stop);
            let excess_after = |wait: f64| {
                let mut probe = model;
                if wait > 0.0 {
                    probe
                        .record(Meters::new(stop), Minutes::new(wait), gas)
                        .unwrap();
                }
                trial_excess(&probe, gas, stop, stop - 3.0, anchor)
            };

            let at_departure = excess_after(minutes);
            if at_departure > DEPARTURE_TOLERANCE_M {
                failures.push(format!(
                    "{}: leaving {stop} m after {minutes:.2} min breaches the ceiling by {at_departure:.3} m",
                    case.id()
                ));
            }
            let tolerance = if index == 0 {
                EARLIER_FIRST_STOP_TOLERANCE_M
            } else {
                EARLIER_TOLERANCE_M
            };
            let earlier = excess_after((minutes - 1.0).max(0.0));
            if earlier < -tolerance {
                failures.push(format!(
                    "{}: at {stop} m the ascent was clear by {:.3} m a minute before Subsurface left",
                    case.id(),
                    -earlier
                ));
            }

            model
                .record(Meters::new(stop), Minutes::new(minutes), gas)
                .unwrap();
            stops_checked += 1;
            depth = stop;
        }

        ascend(&mut model, &gases, depth, 0.0);
        let ceiling = subsurface_ceiling(&model, anchor);
        if ceiling > SURFACE_TOLERANCE_M {
            failures.push(format!(
                "{}: surfaced with the ceiling at {ceiling:.3} m",
                case.id()
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "{} disagreements with Subsurface:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert!(stops_checked > 4000, "only {stops_checked} stops replayed");
}

#[test]
fn planner_runtimes_stay_within_the_interpolation_difference() {
    let root = fixture();
    let config = AscentConfig::default()
        .with_ascent_rate(ASCENT_RATE)
        // Subsurface plans hypoxic bottom mixes to the surface.
        .with_min_ppo2(Bar::ZERO)
        .with_max_iterations(MAX_PLAN_ITERATIONS);
    let mut failures = Vec::new();

    for case in Case::all(&root) {
        let mut buffer = [Stop::default(); 64];
        let summary = at_bottom(&case)
            .plan_ascent(
                Meters::new(case.depth()),
                &case.gases(),
                &config,
                &mut buffer,
            )
            .unwrap_or_else(|e| panic!("{}: planning failed: {e:?}", case.id()));
        let ours = case.bottom_time() + summary.time_to_surface.get();
        let theirs = case.runtime();
        let difference = ours - theirs;
        if difference > PLANNER_LONGER_MINUTES || -difference > planner_shorter_minutes(theirs) {
            failures.push(format!(
                "{}: runtime {ours:.1} min, Subsurface {theirs:.1} min",
                case.id()
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "{} runtimes outside the band:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
