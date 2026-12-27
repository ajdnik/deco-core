//! Contracts of the fixed-point kernels.
//!
//! Products of two unknown 64-bit words are out of a bit-level solver's reach
//! except for their simplest bounds. So these harnesses prove bounds, and that
//! nothing overflows or panics; how close each kernel comes to the real function
//! is proved in Lean and sampled against high-precision references in tests.
use crate::ceiling::{ITERATIONS, halve, steps_up};
use crate::fixed::{HalfTime, exp2, mul_fraction, portion, scale, to_share};
use crate::tissue::haldane_tension;
use crate::{Bar, COMPARTMENTS, Fraction, Minutes, Variant};

/// A pressure the model accepts, or none at all.
fn tension() -> Bar {
    let value: Bar = kani::any();
    kani::assume(value >= Bar::ZERO && value <= Bar::MAX);
    value
}

fn any_uptake(_: HalfTime, _: u64) -> u64 {
    kani::any()
}

/// A product with a fraction never exceeds the value or changes its sign.
#[kani::proof_for_contract(crate::fixed::scale)]
#[kani::solver(kissat)]
fn scale_contract() {
    let value: i64 = kani::any();
    let fraction: u64 = kani::any();
    let result = scale(value, fraction);
    kani::cover!(value == i64::MIN && result < 0, "lowest value");
    kani::cover!(value > 0 && result == value, "nearly the whole");
    kani::cover!(fraction == 0, "nothing");
}

/// Whatever the time and the half-time give for an uptake, a hold leaves the
/// tension between where it was and the inspired pressure.
#[kani::proof]
#[kani::stub(HalfTime::uptake, any_uptake)]
#[kani::stub_verified(crate::fixed::scale)]
fn haldane_is_contained() {
    let (initial, inspired) = (tension(), tension());
    let half_time = HalfTime::from_millis(kani::any());
    let result = haldane_tension(initial, inspired, kani::any(), half_time);
    assert!(result >= initial.min(inspired) && result <= initial.max(inspired));
    kani::cover!(initial < inspired && result > initial, "uptake");
    kani::cover!(initial > inspired && result < initial, "release");
    kani::cover!(initial == inspired, "equilibrium");
}

/// The kernels run on the same half-times the tables publish.
#[kani::proof]
fn published_half_times_drive_the_kernels() {
    let variant: Variant = kani::any();
    let helium: bool = kani::any();
    let index: usize = kani::any();
    kani::assume(index < COMPARTMENTS);
    let table = if helium {
        variant.helium()
    } else {
        variant.nitrogen()
    };
    let half_time = table.half_times[index];
    assert!(half_time >= Minutes::new(1) && half_time <= Minutes::new(635));
    let millis = u32::try_from(half_time.as_millis()).unwrap();
    assert_eq!(table.kinetics[index], HalfTime::from_millis(millis));
    kani::cover!(helium && index == 15);
    kani::cover!(!helium && variant == Variant::A);
    kani::cover!(!helium && variant == Variant::B);
    kani::cover!(!helium && variant == Variant::C);
}

/// A share of a value is between nothing and the value; the whole is exact.
#[kani::proof]
#[kani::stub_verified(crate::fixed::scale)]
fn portion_is_contained() {
    let value: i64 = kani::any();
    let share: Fraction = kani::any();
    let result = portion(value, share);
    assert!(result.unsigned_abs() <= value.unsigned_abs());
    assert!(result == 0 || (result < 0) == (value < 0));
    if share == Fraction::ONE {
        assert_eq!(result, value);
    }
    kani::cover!(share == Fraction::ONE);
    kani::cover!(share == Fraction::ZERO);
}

/// Rounding a 64-bit fraction to 31 bits moves it by at most half a step.
#[kani::proof]
fn to_share_rounds_to_nearest() {
    let fraction: u64 = kani::any();
    let steps = u64::from(to_share(fraction).to_bits());
    assert!(steps <= 1 << 31);
    let error = i128::from(steps) * (1 << 33) - i128::from(fraction);
    assert!(error.abs() <= 1 << 32);
    kani::cover!(steps == 1 << 31, "rounded up to the whole");
    kani::cover!(steps == 0 && fraction > 0, "rounded down to nothing");
}

/// One step of the ceiling search, from every bracket it can be in: the bracket
/// stays inside the last one and its width at least halves, rounding up. After
/// `ITERATIONS` steps from a tension the model accepts it is one step wide.
#[kani::proof]
fn ceiling_search_step_halves_the_bracket() {
    let (lo, hi): (u32, u32) = kani::any();
    kani::assume(lo <= hi);
    let too_shallow: bool = kani::any();
    let (new_lo, new_hi) = halve(lo, hi, too_shallow);
    assert!(lo <= new_lo && new_lo <= new_hi && new_hi <= hi);
    assert!(new_hi - new_lo <= (hi - lo).div_ceil(2));
    assert!(steps_up(tension()) <= 1 << ITERATIONS);
    kani::cover!(hi - lo == 1 && too_shallow, "narrowest bracket");
    kani::cover!(hi == u32::MAX && lo == 0, "widest bracket");
}

/// A product with a fraction is below the other factor, unless that is zero.
#[kani::proof_for_contract(crate::fixed::mul_fraction)]
#[kani::solver(kissat)]
fn mul_fraction_contract() {
    let result = mul_fraction(kani::any(), kani::any());
    kani::cover!(result == u64::MAX - 1, "largest product");
    kani::cover!(result == 0, "nothing");
}

/// `2^power` for any power that is not positive is at most one, and one at
/// zero. The real code runs, on any products the contract allows.
#[kani::proof]
#[kani::unwind(9)]
#[kani::stub_verified(crate::fixed::mul_fraction)]
fn exp2_of_nonpositive_is_at_most_one() {
    let power: i64 = kani::any();
    kani::assume(power <= 0);
    let result = exp2(power);
    assert!(result <= 1 << 32);
    if power == 0 {
        assert_eq!(result, 1 << 32);
    }
    kani::cover!(power == i64::MIN && result == 0, "vanished");
    kani::cover!(power < 0 && result > 0, "in between");
}

/// The uptake of any duration at any half-time is computed without a wrap, and
/// is complete once the half-times no longer fit.
#[kani::proof]
#[kani::unwind(9)]
#[kani::stub_verified(crate::fixed::mul_fraction)]
fn uptake_never_wraps() {
    let half_time = HalfTime::from_millis(kani::any());
    let duration: u64 = kani::any();
    let result = half_time.uptake(duration);
    if duration == 0 {
        assert_eq!(result, 0);
    }
    kani::cover!(result == u64::MAX, "complete");
    kani::cover!(result > 0 && result < u64::MAX, "in between");
}
