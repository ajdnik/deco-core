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

/// Interpolate from `start` to `end` with a weight in [0, 1].
/// Choose the nearer endpoint to avoid cancellation of a small endpoint value.
///
/// The Kani contract below is proved by `verification::numerical` and reused
/// by the gradient-factor and blending harnesses via `stub_verified`.
#[inline]
#[cfg_attr(kani, kani::requires(start.is_finite() && (0.0..=16.0).contains(&start)))]
#[cfg_attr(kani, kani::requires(end.is_finite() && (0.0..=16.0).contains(&end)))]
#[cfg_attr(kani, kani::requires(weight.is_finite() && (0.0..=1.0).contains(&weight)))]
#[cfg_attr(kani, kani::ensures(|result: &f64| result.is_finite()
    && *result >= start.min(end)
    && *result <= start.max(end)
    && (weight != 0.0 || *result == start)
    && (weight != 1.0 || *result == end)))]
pub(crate) fn lerp(start: f64, end: f64, weight: f64) -> f64 {
    if weight > 0.5 {
        end + (start - end) * (1.0 - weight)
    } else {
        start + (end - start) * weight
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
