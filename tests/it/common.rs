//! Helpers shared by the integration tests.

use deco_core::{DecoModel, Environment, Gas, GradientFactors, Meters, Minutes, Variant};

/// Assert `actual` is within `tol` of `expected`.
#[track_caller]
pub fn close(actual: f64, expected: f64, tol: f64) {
    assert!(
        (actual - expected).abs() <= tol,
        "expected {expected}, got {actual} (tolerance {tol})"
    );
}

/// Assert `actual` matches `expected` to within rounding noise.
#[track_caller]
pub fn approx(actual: f64, expected: f64) {
    assert!(
        (actual - expected).abs() < 1e-10,
        "expected {expected}, got {actual}"
    );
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
    model
        .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    model
}
