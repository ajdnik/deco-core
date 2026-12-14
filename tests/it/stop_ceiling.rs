//! Waiting at a decompression stop never raises the ceiling.
//!
//! The planner's stop search finds the first clearing minute only if a longer
//! hold is never harder to leave. `stopCeiling_settles` in
//! `verification/lean/DecoSpec/StopCeiling.lean` proves that, up to the ceiling
//! bisection's resolution of `tension / 2^30`, when every compartment is
//! off-gassing with fixed coefficients. These tests hold minute by minute at
//! every stop of a range of dives and check the ceiling against the same
//! resolution, including trimix stops and stops where some compartment is
//! still on-gassing, which the proof does not cover.

use deco_core::*;

/// The richest gas whose oxygen stays within 1.6 bar at `depth`.
fn deco_gas(model: &DecoModel, depth: f64, gases: &[Gas]) -> Gas {
    let ambient = model.environment().ambient_at(Meters::new(depth)).get();
    *gases
        .iter()
        .filter(|gas| gas.o2() * ambient <= 1.6)
        .max_by(|a, b| a.o2().total_cmp(&b.o2()))
        .expect("the bottom gas is breathable at every stop")
}

/// The bisection resolution `stopCeiling_settles` allows, for the model's
/// current tensions.
fn resolution(model: &DecoModel) -> f64 {
    let tissues = model.tissues();
    let most = (0..16)
        .map(|i| tissues.tension(i).unwrap())
        .fold(0.0, f64::max);
    most / f64::from(1u32 << 30)
}

/// Dive to `depth` for `time` on `bottom`, then hold at each 3 m stop a minute
/// at a time until the next stop is clear, asserting the ceiling never rises
/// by more than the resolution. Returns the number of stops held.
fn hold_every_stop(depth: f64, time: f64, bottom: Gas, deco: &[Gas], gf: GradientFactors) -> u32 {
    let mut gases = vec![bottom];
    gases.extend_from_slice(deco);
    let mut model = DecoModel::new(Environment::SEA_LEVEL_SALT, Variant::C, gf);
    model
        .record(Meters::new(depth), Minutes::new(time), bottom)
        .unwrap();
    let mut stops = 0;
    let mut stop = (model.ceiling().get() / 3.0).ceil() * 3.0;
    while stop > 0.0 {
        let gas = deco_gas(&model, stop, &gases);
        let next = stop - 3.0;
        let mut previous = model.ceiling_pressure().get();
        let mut minutes = 0;
        while model.ceiling().get() > next {
            model
                .record(Meters::new(stop), Minutes::new(1.0), gas)
                .unwrap();
            let ceiling = model.ceiling_pressure().get();
            assert!(
                ceiling <= previous + resolution(&model),
                "{depth} m for {time} min on {bottom:?}, GF {gf:?}: the ceiling rose from \
                 {previous} to {ceiling} bar after {minutes} min at {stop} m"
            );
            previous = ceiling;
            minutes += 1;
            assert!(minutes < 2000, "the stop at {stop} m never cleared");
        }
        stops += 1;
        stop = next;
    }
    stops
}

const GRADIENTS: [(f64, f64); 3] = [(0.30, 0.85), (0.20, 0.90), (1.0, 1.0)];

#[test]
fn waiting_never_raises_the_ceiling_on_air_and_nitrox() {
    let mut stops = 0;
    for (low, high) in GRADIENTS {
        let gf = GradientFactors::new(low, high).unwrap();
        for (depth, time) in [(30.0, 40.0), (40.0, 30.0), (50.0, 25.0)] {
            stops += hold_every_stop(depth, time, Gas::AIR, &[], gf);
            stops += hold_every_stop(depth, time, Gas::AIR, &[Gas::EAN50, Gas::OXYGEN], gf);
        }
    }
    assert!(stops > 100, "only {stops} stops were held");
}

#[test]
fn waiting_never_raises_the_ceiling_on_trimix() {
    let mixes = [(0.21, 0.35), (0.15, 0.55), (0.10, 0.70)];
    let deco = [Gas::trimix(0.35, 0.25).unwrap(), Gas::EAN50, Gas::OXYGEN];
    let mut stops = 0;
    for (low, high) in GRADIENTS {
        let gf = GradientFactors::new(low, high).unwrap();
        for (o2, he) in mixes {
            let bottom = Gas::trimix(o2, he).unwrap();
            for depth in [50.0, 70.0, 90.0] {
                // Keep the bottom mix within 1.4 bar of oxygen.
                if o2 * (1.0 + depth / 10.0) > 1.4 {
                    continue;
                }
                stops += hold_every_stop(depth, 25.0, bottom, &[], gf);
                stops += hold_every_stop(depth, 25.0, bottom, &deco, gf);
            }
        }
    }
    assert!(stops > 200, "only {stops} stops were held");
}
