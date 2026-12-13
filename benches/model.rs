//! Timing for the calls a dive computer makes every tick, and for a full plan.
//!
//! Run with `cargo bench`. Results show whether a target can afford these on
//! its sample interval; they say nothing about correctness.

// Demonstration code: panicking on a broken invariant is the right failure.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    unused_results
)]
// `criterion_group!` generates an undocumented public function.
#![allow(missing_docs)]

use criterion::{Criterion, criterion_group, criterion_main};
use deco_core::prelude::*;
use std::hint::black_box;

fn loaded_model() -> DecoModel {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model
        .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
        .expect("valid exposure");
    model
}

fn real_time(c: &mut Criterion) {
    let model = loaded_model();
    let tick = Minutes::from_secs(2.0);

    c.bench_function("record one 2 s sample", |b| {
        b.iter_batched(
            || model,
            |mut m| m.record(black_box(Meters::new(40.0)), tick, Gas::AIR),
            criterion::BatchSize::SmallInput,
        );
    });
    c.bench_function("ceiling", |b| b.iter(|| black_box(&model).ceiling()));
    c.bench_function("no-decompression limit", |b| {
        let surface = DecoModel::new(
            Environment::SEA_LEVEL_SALT,
            Variant::C,
            GradientFactors::MODERATE,
        );
        b.iter(|| black_box(&surface).no_decompression_limit(Meters::new(30.0), Gas::AIR));
    });
    // The worst case for the search: nothing owes, so every sample is tried.
    c.bench_function("no-decompression limit, unlimited", |b| {
        let surface = DecoModel::new(
            Environment::SEA_LEVEL_SALT,
            Variant::C,
            GradientFactors::MODERATE,
        );
        b.iter(|| black_box(&surface).no_decompression_limit(Meters::new(5.0), Gas::AIR));
    });
    c.bench_function("no-decompression limit within 99 min", |b| {
        let surface = DecoModel::new(
            Environment::SEA_LEVEL_SALT,
            Variant::C,
            GradientFactors::MODERATE,
        );
        let horizon = Minutes::new(99.0);
        b.iter(|| {
            black_box(&surface).no_decompression_limit_within(Meters::new(5.0), Gas::AIR, horizon)
        });
    });
}

fn planning(c: &mut Criterion) {
    let model = loaded_model();
    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let config = AscentConfig::default();
    c.bench_function("plan ascent from 40 m", |b| {
        let mut stops = [Stop::default(); 32];
        b.iter(|| {
            black_box(&model)
                .plan_ascent(Meters::new(40.0), &gases, &config, &mut stops)
                .map(|plan| plan.stops.len())
        });
    });
    // Three days at 30 m on air: days of decompression, stops of many hours.
    c.bench_function("plan ascent after 72 h at 30 m", |b| {
        let mut saturated = DecoModel::new(
            Environment::SEA_LEVEL_SALT,
            Variant::C,
            GradientFactors::MODERATE,
        );
        saturated
            .record(Meters::new(30.0), Minutes::new(72.0 * 60.0), Gas::AIR)
            .expect("valid exposure");
        let long = AscentConfig::default().with_max_stop_minutes(deco_core::MAX_STOP_MINUTES);
        let mut stops = [Stop::default(); 32];
        b.iter(|| {
            black_box(&saturated)
                .plan_ascent(Meters::new(30.0), &[Gas::AIR], &long, &mut stops)
                .map(|plan| plan.stops.len())
        });
    });
}

criterion_group!(benches, real_time, planning);
criterion_main!(benches);
