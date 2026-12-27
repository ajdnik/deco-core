//! Cross-check against DecoTengu.
//!
//! DecoTengu is an independent Python implementation of Bühlmann ZH-L16 with
//! gradient factors. `tests/it/fixtures/decotengu.json` holds what it computed
//! for 1000 seeded dive profiles: air, nitrox, single-gas trimix, and
//! trimix with up to three decompression gases, across both coefficient
//! variants and a spread of gradient factors. The fixture was generated once by
//! `tools/decotengu/generate.py`; DecoTengu is not run here and none of its code
//! is in this repository, only its outputs.
//!
//! The generator gives DecoTengu this crate's coefficient tables and physical
//! conventions, so differences measure the algorithms rather than unit choices.
//! What remains are two deliberate differences in planner policy:
//!
//! - **The GF Low anchor.** DecoTengu anchors GF Low at the first stop of the
//!   staged ascent, after off-gassing on the way up. This crate anchors it at
//!   the deepest stop the loading has ever demanded, which for helium is
//!   usually deeper, so gradient factors open up sooner on the way up.
//! - **Minimum stop length.** DecoTengu holds every stop from the first one
//!   down for at least a minute. This crate holds a stop only while the ceiling
//!   requires it. On deep trimix the extra deep minutes load the slow
//!   compartments and lengthen the shallow stops.
//!
//! The fixture therefore carries two DecoTengu schedules per profile. `native`
//! is DecoTengu as shipped. `aligned` allows zero-length stops and reports the
//! depth GF Low was anchored at, so the anchor can be pinned here too. Against
//! `aligned` the two planners should agree to rounding; against `native` they
//! should agree within the reach of the policy differences.

use crate::common::*;
use deco_core::{
    AscentConfig, Bar, DecoModel, Environment, Gas, GradientFactors, MAX_PLAN_ITERATIONS, Meters,
    Stop, Variant,
};
use serde_json::Value;

const FIXTURE: &str = include_str!("fixtures/decotengu.json");

/// Agreement of two independent implementations of the same closed-form
/// equations. Nearly all of the difference is DecoTengu's metres of water per
/// bar, 10.0..., being rounded to a whole micrometre on the way in: 5e-8 of the
/// pressure. `tissues_match_the_floating_point_release` compares the same
/// inputs, and holds to 1e-8 bar.
const TISSUE_TOLERANCE_BAR: f64 = 5e-7;

/// Both planners hold stops in whole minutes and test the ceiling at minute
/// boundaries, so a tension that lands within rounding of a boundary can move
/// one minute between neighbouring stops.
const STOP_TOLERANCE_MINUTES: f64 = 1.0;

/// Aligned runtimes, single-gas and multi-gas alike: one boundary minute.
/// Both planners switch to a decompression gas at its switch depth on the way
/// to the first stop.
const ALIGNED_RUNTIME_TOLERANCE_MINUTES: f64 = 1.0;

/// Aligned runtimes that must agree to the minute. Observed: 741 of 750
/// single-gas and 248 of 250 multi-gas.
const ALIGNED_EXACT_FRACTION: f64 = 0.98;

/// Native runtimes, where the policy differences are in play. Observed worst
/// cases: 17 minutes on a 146 minute trimix dive, 9 on a 56 minute multi-gas
/// dive, 4 on a 16 minute one. This is a regression guard on the crate's own
/// GF Low anchoring, which the aligned comparison deliberately bypasses.
fn native_runtime_tolerance(runtime: f64) -> f64 {
    5.0 + 0.10 * runtime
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

    fn is_multigas(&self) -> bool {
        self.raw["category"].as_str() == Some("multigas")
    }

    fn depth(&self) -> f64 {
        number(&self.raw["depth"])
    }

    fn bottom_time(&self) -> f64 {
        number(&self.raw["bottom_time"])
    }

    fn variant(&self) -> Variant {
        match self.raw["variant"].as_str() {
            Some("A") => Variant::A,
            Some("C") => Variant::C,
            other => panic!("{}: unknown variant {other:?}", self.id()),
        }
    }

    fn gradient_factors(&self) -> GradientFactors {
        factors(number(&self.raw["gf_low"]), number(&self.raw["gf_high"]))
    }

    fn bottom_gas(&self) -> Gas {
        let parts = &self.raw["bottom_gas"];
        mix(number(&parts[0]) / 100.0, number(&parts[1]) / 100.0).unwrap()
    }

    fn gases(&self) -> Vec<Gas> {
        let mut gases = vec![self.bottom_gas()];
        for name in self.raw["deco_gases"].as_array().expect("deco_gases") {
            gases.push(match name.as_str() {
                Some("EAN36") => nitrox(0.36).unwrap(),
                Some("EAN50") => Gas::EAN50,
                Some("EAN80") => nitrox(0.80).unwrap(),
                Some("OXYGEN") => Gas::OXYGEN,
                other => panic!("{}: unknown gas {other:?}", self.id()),
            });
        }
        gases
    }

    fn expected(&self) -> &Value {
        &self.raw["expected"]
    }

    fn schedule(&self, which: &str) -> Schedule {
        let raw = &self.expected()[which];
        Schedule {
            stops: raw["stops"]
                .as_array()
                .expect("stops")
                .iter()
                .map(|stop| (number(&stop[0]), number(&stop[1])))
                .collect(),
            runtime: number(&raw["runtime"]),
        }
    }

    fn gf_anchor(&self) -> Option<f64> {
        self.expected()["aligned"]["gf_anchor"].as_f64()
    }
}

/// Stops as (depth, minutes), deepest first, and total runtime from the start
/// of the descent.
struct Schedule {
    stops: Vec<(f64, f64)>,
    runtime: f64,
}

impl Schedule {
    /// Largest per-depth difference in stop time, treating a missing stop as
    /// zero minutes.
    fn worst_stop_difference(&self, other: &Schedule) -> f64 {
        let at = |stops: &[(f64, f64)], depth: f64| {
            stops
                .iter()
                .find(|(d, _)| (d - depth).abs() < 1e-6)
                .map_or(0.0, |(_, minutes)| *minutes)
        };
        self.stops
            .iter()
            .chain(&other.stops)
            .map(|(depth, _)| (at(&self.stops, *depth) - at(&other.stops, *depth)).abs())
            .fold(0.0, f64::max)
    }
}

fn environment(root: &Value) -> Environment {
    Environment::new(
        bar(number(&root["surface_pressure"])),
        m(1.0 / number(&root["meter_to_bar"])),
    )
    .unwrap()
}

/// The model at the end of the bottom phase: a constant-rate descent on the
/// bottom gas, then the rest of the bottom time at depth. DecoTengu counts the
/// descent as bottom time.
fn at_bottom(root: &Value, case: &Case<'_>) -> DecoModel {
    let mut model = DecoModel::new(environment(root), case.variant(), case.gradient_factors());
    let depth = m(case.depth());
    let descent = case.depth() / number(&root["descent_rate"]);
    let gas = case.bottom_gas();
    model
        .record_transit(Meters::ZERO, depth, mins(descent), gas)
        .unwrap();
    model
        .record(depth, mins(case.bottom_time() - descent), gas)
        .unwrap();
    model
}

/// Plan the ascent, optionally with GF Low anchored where DecoTengu put it.
fn plan(root: &Value, case: &Case<'_>, anchor: Option<f64>) -> Schedule {
    let mut model = at_bottom(root, case);
    if let Some(anchor) = anchor {
        let mut snapshot = model.snapshot();
        snapshot.gradient_reference = Some(model.environment().ambient_at(m(anchor)));
        model = DecoModel::restore(snapshot).unwrap();
    }
    let config = AscentConfig::default()
        .with_ascent_rate(m(number(&root["ascent_rate"])))
        // DecoTengu plans hypoxic bottom mixes to the surface.
        .with_min_ppo2(Bar::ZERO)
        .with_max_iterations(MAX_PLAN_ITERATIONS);
    let mut buffer = [Stop::default(); 64];
    let summary = model
        .plan_ascent(m(case.depth()), &case.gases(), &config, &mut buffer)
        .unwrap_or_else(|e| panic!("{}: planning failed: {e:?}", case.id()));
    Schedule {
        stops: summary
            .stops
            .iter()
            .map(|stop| (stop.depth.to_f64(), stop.duration.to_f64()))
            .collect(),
        runtime: case.bottom_time() + summary.time_to_surface.to_f64(),
    }
}

fn describe(case: &Case<'_>, ours: &Schedule, theirs: &Schedule) -> String {
    format!(
        "{}: runtime {:.1} vs DecoTengu {:.1}\n  ours      {:?}\n  DecoTengu {:?}",
        case.id(),
        ours.runtime,
        theirs.runtime,
        ours.stops,
        theirs.stops
    )
}

#[test]
fn fixture_covers_the_intended_corpus() {
    let root = fixture();
    let cases: Vec<_> = Case::all(&root).collect();
    assert_eq!(cases.len(), 1000);
    let with_stops = cases
        .iter()
        .filter(|case| !case.schedule("native").stops.is_empty())
        .count();
    assert!(with_stops > 700, "only {with_stops} profiles need stops");
    assert!(cases.iter().any(|case| case.variant() == Variant::A));
    assert!(
        cases
            .iter()
            .any(|case| case.bottom_gas().he().to_f64() > 0.0)
    );
    assert!(cases.iter().any(|case| case.gases().len() == 4));
}

#[test]
fn bottom_tissue_loading_matches_decotengu() {
    let root = fixture();
    for case in Case::all(&root) {
        let model = at_bottom(&root, &case);
        let expected = &case.expected()["bottom_tissues"];
        for (gas, ours) in [
            ("n2", model.tissues().nitrogen()),
            ("he", model.tissues().helium()),
        ] {
            let theirs = expected[gas].as_array().expect("tensions");
            for (i, (ours, theirs)) in ours.iter().zip(theirs).enumerate() {
                let (ours, theirs) = (ours.to_f64(), number(theirs));
                assert!(
                    (ours - theirs).abs() <= TISSUE_TOLERANCE_BAR,
                    "{}: {gas} compartment {} is {ours} bar, DecoTengu has {theirs}",
                    case.id(),
                    i + 1
                );
            }
        }
    }
}

#[test]
fn schedules_match_decotengu_with_policies_aligned() {
    let root = fixture();
    // Counted separately as [single-gas, multi-gas].
    let (mut profiles, mut exact) = ([0u32; 2], [0u32; 2]);
    let mut failures = Vec::new();

    for case in Case::all(&root) {
        let theirs = case.schedule("aligned");
        let ours = plan(&root, &case, case.gf_anchor());
        let difference = ours.runtime - theirs.runtime;

        let kind = usize::from(case.is_multigas());
        profiles[kind] += 1;
        if difference.abs() < 1e-6 {
            exact[kind] += 1;
        }
        let runtime_ok = difference.abs() <= ALIGNED_RUNTIME_TOLERANCE_MINUTES + 1e-6;
        let stops_ok = ours.worst_stop_difference(&theirs) <= STOP_TOLERANCE_MINUTES;
        if !(runtime_ok && stops_ok) {
            failures.push(describe(&case, &ours, &theirs));
        }
    }

    assert!(
        failures.is_empty(),
        "{} profiles disagree with DecoTengu:\n{}",
        failures.len(),
        failures.join("\n")
    );
    for (kind, name) in ["single-gas", "multi-gas"].into_iter().enumerate() {
        let fraction = f64::from(exact[kind]) / f64::from(profiles[kind]);
        assert!(
            fraction >= ALIGNED_EXACT_FRACTION,
            "only {} of {} {name} runtimes match DecoTengu exactly",
            exact[kind],
            profiles[kind]
        );
    }
}

#[test]
fn schedules_stay_close_to_decotengu_as_shipped() {
    let root = fixture();
    let mut failures = Vec::new();

    for case in Case::all(&root) {
        let theirs = case.schedule("native");
        let ours = plan(&root, &case, None);
        if (ours.runtime - theirs.runtime).abs() > native_runtime_tolerance(theirs.runtime) {
            failures.push(describe(&case, &ours, &theirs));
        }
    }

    assert!(
        failures.is_empty(),
        "{} profiles drift from DecoTengu beyond the policy differences:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// The fixture records the profiles DecoTengu's own validator rejected: its
/// ascent went above its ceiling, so it has no answer for them. They are short
/// deep bounces where the fastest helium compartment leads. This crate checks
/// the ceiling on arrival before taking a leg, and plans them cleanly.
#[test]
fn decotengu_rejects_what_this_crate_plans_cleanly() {
    let root = fixture();
    let rejected = root["rejected_by_decotengu"].as_array().expect("a list");
    assert!(
        !rejected.is_empty(),
        "the fixture records rejected profiles"
    );
    let env = environment(&root);
    let ascent_rate = number(&root["ascent_rate"]);
    for profile in rejected {
        assert!(profile["deco_gases"].as_array().unwrap().is_empty());
        let variant = match profile["variant"].as_str().unwrap() {
            "A" => Variant::A,
            _ => Variant::C,
        };
        let gf = factors(number(&profile["gf_low"]), number(&profile["gf_high"]));
        let parts = profile["bottom_gas"].as_array().unwrap();
        let gas = mix(number(&parts[0]) / 100.0, number(&parts[1]) / 100.0).unwrap();
        let depth = m(number(&profile["depth"]));
        let bottom_time = number(&profile["bottom_time"]);

        let mut model = DecoModel::new(env, variant, gf);
        let descent = mins(depth.to_f64() / number(&root["descent_rate"]));
        model
            .record_transit(Meters::ZERO, depth, descent, gas)
            .unwrap();
        model
            .record(depth, mins(bottom_time) - descent, gas)
            .unwrap();

        let config = AscentConfig::default()
            .with_ascent_rate(m(ascent_rate))
            .with_min_ppo2(Bar::ZERO);
        let mut buffer = [Stop::default(); 64];
        let plan = model
            .plan_ascent(depth, &[gas], &config, &mut buffer)
            .unwrap();
        // Replay: never above the ceiling on arrival, and clean at the top.
        let mut at = depth;
        for stop in plan.stops.iter().copied().chain([Stop::default()]) {
            let leg = mins((at.to_f64() - stop.depth.to_f64()) / ascent_rate);
            model.record_transit(at, stop.depth, leg, gas).unwrap();
            assert!(
                model.ceiling().to_f64() <= stop.depth.to_f64() + 1e-6,
                "arrived at {} above a ceiling of {}",
                stop.depth,
                model.ceiling()
            );
            model.record(stop.depth, stop.duration, gas).unwrap();
            at = stop.depth;
        }
        assert!(!model.in_decompression());
    }
}

/// Every profile again, against the last release that computed in `f64`, with
/// each input as the fixed-point types hold it. What is left is arithmetic.
#[test]
fn tissues_match_the_floating_point_release() {
    use deco_core_f64 as float;
    let root = fixture();
    let mut worst = 0.0_f64;
    for case in Case::all(&root) {
        let ours = at_bottom(&root, &case);
        let env = ours.environment();
        let gas = case.bottom_gas();
        let gas = float::Gas::trimix(gas.o2().to_f64(), gas.he().to_f64()).unwrap();
        let mut theirs = float::DecoModel::new(
            float::Environment::new(
                float::Bar::new(env.surface_pressure().to_f64()),
                env.meters_per_bar().to_f64(),
            )
            .unwrap(),
            match case.variant() {
                Variant::A => float::Variant::A,
                Variant::C => float::Variant::C,
                other => panic!("release 0.3.1 has no {other:?}"),
            },
            float::GradientFactors::RAW,
        );
        let depth = float::Meters::new(m(case.depth()).to_f64());
        let descent = case.depth() / number(&root["descent_rate"]);
        let hold = mins(case.bottom_time() - descent).to_f64();
        theirs
            .record_transit(
                float::Meters::ZERO,
                depth,
                float::Minutes::new(mins(descent).to_f64()),
                gas,
            )
            .unwrap();
        theirs
            .record(depth, float::Minutes::new(hold), gas)
            .unwrap();
        for (ours, theirs) in [
            (ours.tissues().nitrogen(), theirs.tissues().nitrogen()),
            (ours.tissues().helium(), theirs.tissues().helium()),
        ] {
            for (ours, theirs) in ours.iter().zip(theirs) {
                worst = worst.max((ours.to_f64() - theirs).abs());
            }
        }
    }
    println!("worst difference: {worst:e} bar");
    assert!(worst <= 1e-8, "{worst:e} bar apart");
}
