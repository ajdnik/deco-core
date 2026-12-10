//! Floating point helpers.
//!
//! `f64::exp`, `f64::powf` and friends live in `std`, so a `no_std` crate has
//! to get them from `libm`. Everything the model needs goes through here, which
//! also makes it obvious how little transcendental math is actually involved.

/// Absolute value, available without `std` on the minimum supported Rust version.
#[inline]
pub(crate) fn abs(x: f64) -> f64 {
    libm::fabs(x)
}

/// `2^x`.
#[inline]
pub(crate) fn exp2(x: f64) -> f64 {
    libm::exp2(x)
}

/// `e^x`.
#[inline]
pub(crate) fn exp(x: f64) -> f64 {
    libm::exp(x)
}

/// `x^y`, used only by the OTU exponent.
#[inline]
pub(crate) fn powf(x: f64, y: f64) -> f64 {
    libm::pow(x, y)
}

/// Smallest integer not less than `x`.
#[inline]
pub(crate) fn ceil(x: f64) -> f64 {
    libm::ceil(x)
}

/// Natural log of 2, the constant relating a half-time to a decay rate.
pub(crate) const LN_2: f64 = core::f64::consts::LN_2;

/// Clamp without the panic that `f64::clamp` carries when `min > max`, and with
/// NaN mapped to `min` rather than propagating.
#[inline]
pub(crate) fn clamp(x: f64, min: f64, max: f64) -> f64 {
    if x > max {
        max
    } else if x > min {
        // Excludes NaN, which fails every comparison and falls through.
        x
    } else {
        min
    }
}

/// True only for values strictly greater than zero.
///
/// NaN returns `false`, which is the point: callers use this to reject
/// nonsense durations and pressures without letting a NaN through into the
/// tissue state, and writing it as `!(x > 0.0)` inline reads as a mistake.
#[inline]
pub(crate) fn is_positive(x: f64) -> bool {
    x > 0.0
}
