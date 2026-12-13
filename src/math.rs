//! Floating point helpers.
//!
//! `f64::exp`, `f64::powf` and friends live in `std`, so a `no_std` crate has
//! to get them from `libm`. Everything the model needs goes through here, which
//! also makes it obvious how little transcendental math is actually involved.

/// Absolute value, available without `std` on the minimum supported Rust version.
pub(crate) fn abs(x: f64) -> f64 {
    libm::fabs(x)
}

/// `2^x`.
pub(crate) fn exp2(x: f64) -> f64 {
    libm::exp2(x)
}

/// `e^x`.
pub(crate) fn exp(x: f64) -> f64 {
    libm::exp(x)
}

/// `x^y`, used only by the OTU exponent.
pub(crate) fn powf(x: f64, y: f64) -> f64 {
    libm::pow(x, y)
}

/// Smallest integer not less than `x`.
pub(crate) fn ceil(x: f64) -> f64 {
    libm::ceil(x)
}

/// Largest integer not greater than `x`.
pub(crate) fn floor(x: f64) -> f64 {
    libm::floor(x)
}

/// `x >= floor`, where NaN on either side also passes.
///
/// For assertions that must hold for every input, including states that a
/// later validation step will reject. NaN is caught there, not here.
#[inline]
pub(crate) fn not_below(x: f64, floor: f64) -> bool {
    x >= floor || x.is_nan() || floor.is_nan()
}

/// `x <= ceiling`, where NaN on either side also passes. See [`not_below`].
#[inline]
pub(crate) fn not_above(x: f64, ceiling: f64) -> bool {
    x <= ceiling || x.is_nan() || ceiling.is_nan()
}

/// Running maximum in which NaN wins and stays.
///
/// `>` alone skips NaN, which would let a corrupt compartment drop out of a
/// worst-case search. Poisoning instead makes the result non-finite, so the
/// finiteness checks at every validation boundary reject it.
pub(crate) fn max_or_nan(worst: f64, candidate: f64) -> f64 {
    if worst.is_nan() || candidate.is_nan() {
        f64::NAN
    } else if candidate > worst {
        candidate
    } else {
        worst
    }
}

/// Natural log of 2, the constant relating a half-time to a decay rate.
pub(crate) const LN_2: f64 = core::f64::consts::LN_2;

/// Clamp without the panic that `f64::clamp` carries when `min > max`, and with
/// NaN mapped to `min` rather than propagating.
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
pub(crate) fn is_positive(x: f64) -> bool {
    x > 0.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn max_or_nan_tracks_the_maximum() {
        assert_eq!(max_or_nan(f64::NEG_INFINITY, 1.0), 1.0);
        assert_eq!(max_or_nan(2.0, 1.0), 2.0);
        assert_eq!(max_or_nan(1.0, 2.0), 2.0);
    }

    #[test]
    fn max_or_nan_is_poisoned_by_nan_from_either_side() {
        assert!(max_or_nan(f64::NAN, 1.0).is_nan());
        assert!(max_or_nan(1.0, f64::NAN).is_nan());
        // Once poisoned, a later finite candidate cannot clear it.
        assert!(max_or_nan(max_or_nan(0.0, f64::NAN), 5.0).is_nan());
    }

    #[test]
    fn clamp_maps_nan_to_min_and_tolerates_inverted_bounds() {
        assert_eq!(clamp(f64::NAN, 0.0, 1.0), 0.0);
        assert_eq!(clamp(2.0, 0.0, 1.0), 1.0);
        assert_eq!(clamp(-1.0, 0.0, 1.0), 0.0);
        assert_eq!(clamp(0.5, 0.0, 1.0), 0.5);
        // `f64::clamp` would panic here.
        assert_eq!(clamp(0.5, 1.0, 0.0), 0.0);
    }

    #[test]
    fn lerp_hits_both_endpoints_exactly() {
        assert_eq!(lerp(3.0, 7.0, 0.0), 3.0);
        assert_eq!(lerp(3.0, 7.0, 1.0), 7.0);
        assert_eq!(lerp(3.0, 7.0, 0.5), 5.0);
        // A tiny endpoint survives instead of cancelling against a large one.
        assert_eq!(lerp(1e-300, 1.0, 0.0), 1e-300);
    }

    #[test]
    fn bounds_checks_let_nan_through() {
        assert!(not_below(1.0, 1.0) && !not_below(0.5, 1.0));
        assert!(not_above(1.0, 1.0) && !not_above(1.5, 1.0));
        assert!(not_below(f64::NAN, 1.0) && not_below(1.0, f64::NAN));
        assert!(not_above(f64::NAN, 1.0) && not_above(1.0, f64::NAN));
    }

    #[test]
    fn is_positive_rejects_zero_negative_and_nan() {
        assert!(is_positive(f64::MIN_POSITIVE));
        assert!(!is_positive(0.0));
        assert!(!is_positive(-0.0));
        assert!(!is_positive(-1.0));
        assert!(!is_positive(f64::NAN));
    }
}
