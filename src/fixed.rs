//! Fixed-point math core.
//!
//! Integer replacements for the transcendental functions the model needs. A
//! `u64` called a fraction here is a value in `[0, 1)` times `2^64`; logarithms
//! are `i64` with 56 fractional bits, plain positive values `u64` with 32.
//!
//! 64-bit products are built from 32-bit halves, so nothing here needs 128-bit
//! or floating-point support routines on a small microcontroller.

use crate::fixed_tables::{INV_FACTORIAL, INV_INTEGER, INV_LN_2_FRACTION, LN_2, NODE_UPTAKE};
use crate::units::Fraction;

/// Fractional bits of a logarithm.
const LOG_BITS: u32 = 56;

/// `log2` of the number of nodes in [`NODE_UPTAKE`].
const NODE_BITS: u32 = 5;

const LOW_HALF: u64 = 0xffff_ffff;

/// The 128-bit product of `a` and `b`, as high and low words.
pub(crate) const fn mul_wide(a: u64, b: u64) -> (u64, u64) {
    let (a1, a0) = (a >> 32, a & LOW_HALF);
    let (b1, b0) = (b >> 32, b & LOW_HALF);
    // No partial sum below overflows: (2^32 - 1)^2 + 2 (2^32 - 1) = 2^64 - 1.
    let low = a0.wrapping_mul(b0);
    let mid = a1.wrapping_mul(b0).wrapping_add(low >> 32);
    let cross = a0.wrapping_mul(b1).wrapping_add(mid & LOW_HALF);
    let high = a1
        .wrapping_mul(b1)
        .wrapping_add(mid >> 32)
        .wrapping_add(cross >> 32);
    (high, (cross << 32) | (low & LOW_HALF))
}

/// `a * b` for a fraction `b`, rounded down.
#[cfg_attr(kani, kani::ensures(|result: &u64| *result < a || (a == 0 && *result == 0)))]
pub(crate) const fn mul_fraction(a: u64, b: u64) -> u64 {
    mul_wide(a, b).0
}

/// `value * fraction`, rounded to nearest with ties away from zero.
#[cfg_attr(kani, kani::ensures(|result: &i64| {
    result.unsigned_abs() <= value.unsigned_abs() && (*result == 0 || (*result < 0) == (value < 0))
}))]
pub(crate) const fn scale(value: i64, fraction: u64) -> i64 {
    let (high, low) = mul_wide(value.unsigned_abs(), fraction);
    // At most |value|, so both the sum and the conversion are exact.
    let magnitude = high.wrapping_add(low >> 63) as i64;
    if value < 0 {
        magnitude.wrapping_neg()
    } else {
        magnitude
    }
}

/// A half-time, with its reciprocal worked out ahead of time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct HalfTime {
    millis: u32,
    /// `2^64 / millis`, rounded down.
    reciprocal: u64,
}

impl HalfTime {
    /// A half-time in milliseconds. Zero is treated as one.
    pub(crate) const fn from_millis(millis: u32) -> Self {
        let millis = if millis == 0 { 1 } else { millis };
        // Widening cast; `From` is not const.
        let reciprocal = match u64::MAX.checked_div(millis as u64) {
            Some(value) => value,
            None => u64::MAX,
        };
        HalfTime { millis, reciprocal }
    }

    /// `duration / self` as whole half-times and a fraction of one.
    fn count(self, duration_ms: u64) -> (u64, u64) {
        mul_wide(duration_ms, self.reciprocal)
    }

    /// `1 - 2^(-duration / self)`: how much of the way from its tension to the
    /// inspired pressure a compartment moves in `duration`.
    pub(crate) fn uptake(self, duration_ms: u64) -> u64 {
        let (whole, part) = self.count(duration_ms);
        uptake(whole, part)
    }

    /// The same for the part of the inspired pressure that arrives at a steady
    /// rate over `duration`: `1 - uptake / (ln 2 * duration / self)`.
    ///
    /// This is Schreiner's equation with the pressure change over the leg
    /// factored out. The usual form subtracts two terms of size `rate / k`,
    /// which nearly cancel on a short leg.
    pub(crate) fn ramp_uptake(self, duration_ms: u64) -> u64 {
        let (whole, part) = self.count(duration_ms);
        if whole == 0 && part < 1 << 62 {
            return ramp_series(mul_fraction(part, LN_2));
        }
        // uptake * half-time / ln 2, as whole milliseconds and a fraction.
        let (ms, fraction) = mul_wide(uptake(whole, part), u64::from(self.millis));
        let (extra_ms, extra) = mul_wide(ms, INV_LN_2_FRACTION);
        let (extra, carry_a) = extra.overflowing_add(mul_fraction(fraction, INV_LN_2_FRACTION));
        let (fraction, carry_b) = fraction.overflowing_add(extra);
        // A few times 2^26 at most, so none of these additions wraps.
        let ms = ms
            .wrapping_add(extra_ms)
            .wrapping_add(u64::from(carry_a))
            .wrapping_add(u64::from(carry_b));
        debug_assert!(ms < duration_ms, "uptake is below its initial slope");
        u64::MAX.wrapping_sub(divide_mixed(ms, fraction, duration_ms))
    }
}

/// `1 - 2^(-(whole + part))`.
fn uptake(whole: u64, part: u64) -> u64 {
    let index = part >> (u64::BITS - NODE_BITS);
    let rest = part & (u64::MAX >> NODE_BITS);
    let node = usize::try_from(index)
        .ok()
        .and_then(|i| NODE_UPTAKE.get(i))
        .copied()
        .unwrap_or(0);
    let step = decay_series(mul_fraction(rest, LN_2));
    // 1 - (1 - node)(1 - step), which loses nothing when both are small.
    let within = node.wrapping_add(mul_fraction(node.wrapping_neg(), step));
    let within = if node == 0 { step } else { within };
    debug_assert!(within >= node, "uptake rises within a node interval");
    match u32::try_from(whole) {
        Ok(0) => within,
        // What is left halves with every whole half-time.
        Ok(n) if n < u64::BITS => u64::MAX.wrapping_sub(u64::MAX.wrapping_sub(within) >> n),
        _ => u64::MAX,
    }
}

/// `1 - e^(-y)` for `y` below `ln 2 / 32`, by its alternating series.
fn decay_series(y: u64) -> u64 {
    // y - y^2/2! + y^3/3! - ..., taking y^8/8! as the last term.
    let mut tail = 0;
    for i in (0..7_usize).rev() {
        let inverse = INV_FACTORIAL.get(i).copied().unwrap_or(0);
        tail = mul_fraction(y, inverse.wrapping_sub(tail));
    }
    y.wrapping_sub(mul_fraction(y, tail))
}

/// `1 - (1 - e^(-y)) / y` for `y` below `ln 2 / 4`, by its series.
fn ramp_series(y: u64) -> u64 {
    // y/2! - y^2/3! + y^3/4! - ...
    let mut tail = 0;
    for &inverse in INV_FACTORIAL.iter().rev() {
        tail = mul_fraction(y, inverse.wrapping_sub(tail));
    }
    tail
}

/// `(high * 2^64 + low) / divisor`, rounded down. `u64::MAX` if it does not fit.
pub(crate) fn divide_wide(high: u64, low: u64, divisor: u32) -> u64 {
    let divisor = u64::from(divisor);
    if high >= divisor {
        return u64::MAX;
    }
    // Every remainder is below 2^32, so each step of the long division fits.
    let first = (high << 32) | (low >> 32);
    let rest = first.checked_rem(divisor).unwrap_or(0);
    let second = (rest << 32) | (low & LOW_HALF);
    let upper = first.checked_div(divisor).unwrap_or(0);
    let lower = second.checked_div(divisor).unwrap_or(0);
    debug_assert!(upper <= LOW_HALF && lower <= LOW_HALF, "digits fit");
    (upper << 32) | lower
}

/// `(whole + fraction) / divisor` as a fraction, for `whole` below `divisor`.
fn divide_mixed(whole: u64, fraction: u64, divisor: u64) -> u64 {
    // Bring the divisor under 2^32.
    let shift = 32_u32.saturating_sub(divisor.leading_zeros());
    let carried = if shift == 0 {
        0
    } else {
        whole.wrapping_shl(u64::BITS.wrapping_sub(shift))
    };
    let (whole, fraction) = (whole >> shift, (fraction >> shift) | carried);
    divide_wide(
        whole,
        fraction,
        u32::try_from(divisor >> shift).unwrap_or(u32::MAX),
    )
}

/// `part / whole` as a fraction. `u64::MAX` when `part` is not below `whole`.
pub(crate) fn share(part: u64, whole: u64) -> u64 {
    if part >= whole {
        u64::MAX
    } else {
        divide_mixed(part, 0, whole)
    }
}

/// `value / divisor` with 40 fractional bits, saturating.
pub(crate) fn quotient(value: u64, divisor: u64) -> i64 {
    let (Some(whole), Some(rest)) = (value.checked_div(divisor), value.checked_rem(divisor)) else {
        return i64::MAX;
    };
    let whole = i64::try_from(whole).unwrap_or(i64::MAX);
    let part = (share(rest, divisor) >> 24) as i64;
    whole.saturating_mul(1 << 40).saturating_add(part)
}

/// `a * b / 2^shift`, rounded to nearest and saturating. `shift` is from 1 to 63.
pub(crate) fn mul_shift(a: u64, b: u64, shift: u32) -> u64 {
    debug_assert!((1..u64::BITS).contains(&shift), "a proper shift");
    let (high, low) = mul_wide(a, b);
    if high >> shift != 0 {
        return u64::MAX;
    }
    let half = (low >> shift.wrapping_sub(1)) & 1;
    let joined = (high << u64::BITS.wrapping_sub(shift)) | (low >> shift);
    joined.saturating_add(half)
}

/// `value * share`, rounded to nearest with ties away from zero.
pub(crate) fn portion(value: i64, share: Fraction) -> i64 {
    // 2^-31 steps, moved up to a fraction; the whole itself does not fit one.
    if share == Fraction::ONE {
        return value;
    }
    scale(value, u64::from(share.to_bits()) << 33)
}

/// `value / share` for a `value` that is not negative, rounded down and
/// saturating.
pub(crate) fn divide_by_share(value: i64, share: Fraction) -> i64 {
    let value = value.max(0).unsigned_abs();
    let quotient = divide_wide(value >> 33, value << 31, share.to_bits());
    i64::try_from(quotient).unwrap_or(i64::MAX)
}

/// A fraction rounded to a [`Fraction`].
pub(crate) fn to_share(fraction: u64) -> Fraction {
    let steps = (fraction >> 32).wrapping_add(1) >> 1;
    Fraction::from_bits(u32::try_from(steps).unwrap_or(u32::MAX))
}

/// `log2(value / 2^32)`. `None` for zero.
pub(crate) fn log2(value: u64) -> Option<i64> {
    let zeros = value.leading_zeros();
    let exponent = 31_i64.wrapping_sub(i64::from(zeros));
    // One plus a fraction, with 63 fractional bits.
    let mantissa = value.checked_shl(zeros)?;
    // The last node at or below the mantissa, one bit at a time.
    let (mut node, mut reduced) = (0_usize, mantissa);
    for bit in (0..NODE_BITS).rev() {
        let candidate = node | (1 << bit);
        let up = NODE_UPTAKE.get(candidate).copied().unwrap_or(0);
        let divided = mul_fraction(mantissa, up.wrapping_neg());
        if divided >= 1 << 63 {
            (node, reduced) = (candidate, divided);
        }
    }
    let z = reduced << 1;
    debug_assert!(z < 1 << 59, "the nodes are closer than 1/32 apart");
    // ln(1 + z) = z (1 - z/2 + z^2/3 - ...)
    let mut tail = 0;
    for &inverse in INV_INTEGER.iter().rev() {
        tail = mul_fraction(z, inverse.wrapping_sub(tail));
    }
    let natural = z.wrapping_sub(mul_fraction(z, tail));
    let part = natural.wrapping_add(mul_fraction(natural, INV_LN_2_FRACTION));
    let node_log = i64::try_from(node).ok()? << (LOG_BITS - NODE_BITS);
    let part_log = (part >> (u64::BITS - LOG_BITS)) as i64;
    Some(
        (exponent << LOG_BITS)
            .wrapping_add(node_log)
            .wrapping_add(part_log),
    )
}

/// `2^power * 2^32`, rounded to nearest, for a `power` as [`log2`] gives it.
/// Saturates at `u64::MAX`.
pub(crate) fn exp2(power: i64) -> u64 {
    // 2^power = 2^above * 2^(-below), with `below` in [0, 1).
    let floor = power >> LOG_BITS;
    let part = (power.wrapping_sub(floor << LOG_BITS) as u64) << (u64::BITS - LOG_BITS);
    let (above, below) = if part == 0 {
        (floor, 0)
    } else {
        (floor.wrapping_add(1), part.wrapping_neg())
    };
    // In (1/2, 1], with 63 fractional bits so that one fits.
    let scaled = (1_u64 << 63).wrapping_sub(uptake(0, below) >> 1);
    let Ok(shift) = u32::try_from(31_i64.wrapping_sub(above)) else {
        // 2^32 itself does not fit; just below it does.
        return if above == 32 && below != 0 {
            scaled << 1
        } else {
            u64::MAX
        };
    };
    if shift == 0 {
        return scaled;
    }
    debug_assert!(scaled <= 1 << 63, "a power of a nonpositive number");
    let half = scaled.checked_shr(shift.wrapping_sub(1)).unwrap_or(0);
    half.wrapping_add(1) >> 1
}

#[cfg(test)]
mod tests {
    use super::*;

    mod vectors {
        include!("../tests/fixed_vectors/vectors.rs");
    }

    #[test]
    fn wide_products_match_native_ones() {
        let edges = [
            0,
            1,
            LOW_HALF,
            LOW_HALF + 1,
            1 << 63,
            u64::MAX - 1,
            u64::MAX,
            LN_2,
        ];
        for a in edges {
            for b in edges {
                let product = u128::from(a) * u128::from(b);
                let (high, low) = mul_wide(a, b);
                assert_eq!((u128::from(high) << 64) | u128::from(low), product);
            }
        }
    }

    #[test]
    fn scaling_rounds_to_nearest_and_keeps_the_sign() {
        assert_eq!(scale(3, 1 << 63), 2);
        assert_eq!(scale(-3, 1 << 63), -2);
        assert_eq!(scale(5, 1 << 62), 1);
        assert_eq!(scale(0, u64::MAX), 0);
        assert_eq!(scale(i64::MAX, u64::MAX), i64::MAX);
        assert_eq!(scale(i64::MIN, u64::MAX), i64::MIN);
        assert_eq!(scale(i64::MIN, 0), 0);
    }

    #[test]
    fn uptakes_match_the_reference() {
        for &(duration, half_time, uptake, ramp) in vectors::KINETICS {
            let half_time = HalfTime::from_millis(half_time);
            // The reciprocal's rounding adds an error relative to the result.
            let bound = |exact: u64| 64 + (exact >> 36);
            let got = half_time.uptake(duration);
            assert!(
                got.abs_diff(uptake) <= bound(uptake),
                "uptake over {duration} at {half_time:?}: {got} for {uptake}"
            );
            let got = half_time.ramp_uptake(duration);
            assert!(
                got.abs_diff(ramp) <= 1 << 28,
                "ramp over {duration} at {half_time:?}: {got} for {ramp}"
            );
        }
    }

    #[test]
    fn uptakes_never_fall_with_time() {
        let half_time = HalfTime::from_millis(300_000);
        let (mut hold, mut ramp) = (0, 0);
        for duration in 0..700_000 {
            let next = (half_time.uptake(duration), half_time.ramp_uptake(duration));
            assert!(next.0 >= hold && next.1 >= ramp, "fell at {duration} ms");
            (hold, ramp) = next;
        }
    }

    #[test]
    fn no_time_moves_nothing_and_endless_time_moves_everything() {
        let half_time = HalfTime::from_millis(300_000);
        assert_eq!((half_time.uptake(0), half_time.ramp_uptake(0)), (0, 0));
        assert_eq!(half_time.uptake(u64::MAX), u64::MAX);
        assert!(half_time.ramp_uptake(u64::MAX) > u64::MAX - (1 << 30));
        assert_eq!(HalfTime::from_millis(0), HalfTime::from_millis(1));
    }

    #[test]
    fn logarithms_match_the_reference() {
        for &(value, exact) in vectors::LOG2 {
            let got = log2(value).expect("the value is positive");
            assert!(
                got.abs_diff(exact) <= 4,
                "log2 of {value}: {got} for {exact}"
            );
        }
        assert_eq!(log2(0), None);
        assert_eq!(log2(1 << 32), Some(0));
    }

    #[test]
    fn powers_match_the_reference() {
        for &(power, exact) in vectors::EXP2 {
            let got = exp2(power);
            // Half a unit of rounding, and the 56-bit exponent's own spacing.
            let bound = 1 + (exact >> 54);
            assert!(got.abs_diff(exact) <= bound, "2^{power}: {got} for {exact}");
        }
        assert_eq!(exp2(0), 1 << 32);
        assert_eq!(exp2(32 << LOG_BITS), u64::MAX);
        assert_eq!(exp2(i64::MAX), u64::MAX);
        assert_eq!(exp2(i64::MIN), 0);
    }

    #[test]
    fn division_helpers_saturate_and_round() {
        assert_eq!(divide_wide(1, 0, 2), 1 << 63);
        assert_eq!(divide_wide(2, 0, 2), u64::MAX);
        assert_eq!(divide_wide(0, 1, 0), u64::MAX);
        assert_eq!(share(1, 2), 1 << 63);
        assert_eq!(share(2, 2), u64::MAX);
        assert_eq!(quotient(5, 2), 5 << 39);
        assert_eq!(quotient(5, 0), i64::MAX);
        assert_eq!(quotient(u64::MAX, 1), i64::MAX);
        assert_eq!(mul_shift(3, 1, 1), 2);
        assert_eq!(mul_shift(u64::MAX, 4, 1), u64::MAX);
        assert_eq!(portion(-7, Fraction::ONE), -7);
        assert_eq!(portion(8, Fraction::from_percent(25)), 2);
        assert_eq!(divide_by_share(8, Fraction::from_percent(25)), 32);
        assert_eq!(divide_by_share(-8, Fraction::ONE), 0);
        assert_eq!(divide_by_share(8, Fraction::ZERO), i64::MAX);
        assert_eq!(to_share(u64::MAX), Fraction::ONE);
        assert_eq!(to_share(1 << 63), Fraction::from_percent(50));
    }
}
