//! Helpers shared by the integration tests.

use deco_core::tables::GasTable;
use deco_core::{
    Bar, COMPARTMENTS, DecoModel, Environment, Fraction, Gas, GasError, GradientFactors, Meters,
    Minutes, Tissues, Variant,
};

/// Assert `actual` is within `tol` of `expected`.
#[track_caller]
pub fn close(actual: f64, expected: f64, tol: f64) {
    assert!(
        (actual - expected).abs() <= tol,
        "expected {expected}, got {actual} (tolerance {tol})"
    );
}

/// Assert `actual` matches `expected` to within rounding noise: a few steps of
/// a gas fraction, the coarsest type here.
#[track_caller]
pub fn approx(actual: f64, expected: f64) {
    assert!(
        (actual - expected).abs() < 1e-9,
        "expected {expected}, got {actual}"
    );
}

/// Metres, from a literal the tests can read.
#[track_caller]
pub fn m(value: f64) -> Meters {
    Meters::from_f64(value).expect("a depth in range")
}

/// Minutes, from a literal the tests can read.
#[track_caller]
pub fn mins(value: f64) -> Minutes {
    Minutes::from_f64(value).expect("a duration in range")
}

/// Seconds, which may be fractional.
#[track_caller]
pub fn secs(value: f64) -> Minutes {
    mins(value / 60.0)
}

/// Tissue tensions in bar.
#[track_caller]
pub fn tensions(
    n2: [f64; COMPARTMENTS],
    he: [f64; COMPARTMENTS],
) -> Result<Tissues, deco_core::Error> {
    Tissues::from_tensions(n2.map(bar), he.map(bar))
}

/// Bar, from a literal the tests can read.
#[track_caller]
pub fn bar(value: f64) -> Bar {
    Bar::from_f64(value).expect("a pressure in range")
}

/// A share of one, from a literal the tests can read.
#[track_caller]
pub fn share(value: f64) -> Fraction {
    Fraction::from_f64(value).expect("a fraction from zero to one")
}

/// A mix from its oxygen and helium fractions.
#[track_caller]
pub fn mix(o2: f64, he: f64) -> Result<Gas, GasError> {
    Gas::new(share(o2), share(he))
}

/// A mix with no helium.
#[track_caller]
pub fn nitrox(o2: f64) -> Result<Gas, GasError> {
    mix(o2, 0.0)
}

/// Gradient factors from two fractions.
#[track_caller]
pub fn factors(low: f64, high: f64) -> GradientFactors {
    GradientFactors::new(share(low), share(high))
}

/// Fresh model at the surface with default settings.
pub fn surface_model() -> DecoModel {
    DecoModel::new(
        Environment::default(),
        Variant::C,
        GradientFactors::default(),
    )
}

/// Ungraded ZH-L16A model at sea level in salt water.
pub fn raw_model() -> DecoModel {
    DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::A,
        GradientFactors::RAW,
    )
}

/// Default model after 25 minutes at 40 m on air.
pub fn loaded() -> DecoModel {
    let mut model = surface_model();
    model.record(m(40.0), mins(25.0), Gas::AIR).unwrap();
    model
}

/// A coefficient table in plain numbers.
pub struct PlainTable {
    pub half_times: [f64; COMPARTMENTS],
    pub a: [f64; COMPARTMENTS],
    pub b: [f64; COMPARTMENTS],
}

/// The nearest multiple of `1 / per`, undoing the binary rounding of a figure
/// published in decimal.
fn published(value: f64, per: f64) -> f64 {
    (value * per).round() / per
}

fn plain(table: &GasTable) -> PlainTable {
    PlainTable {
        half_times: table.half_times.map(|h| published(h.to_f64(), 100.0)),
        a: table.a.map(|a| published(a.to_f64(), 10_000.0)),
        b: table.b.map(|b| published(b.to_f64(), 10_000.0)),
    }
}

pub fn n2_table(variant: Variant) -> PlainTable {
    plain(variant.nitrogen())
}

pub fn he_table(variant: Variant) -> PlainTable {
    plain(variant.helium())
}
