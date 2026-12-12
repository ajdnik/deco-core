//! Numerical proofs execute the production scalar kernel without stubs.
use super::float;
use crate::tissue::haldane_tension;

#[kani::proof]
#[kani::unwind(8)]
fn haldane_half_time_stays_between_tensions() {
    let initial = float();
    let inspired = float();
    kani::assume(initial.is_finite() && (0.0..=16.0).contains(&initial));
    kani::assume(inspired.is_finite() && (0.0..=16.0).contains(&inspired));
    // Four minutes is the fastest ZH-L16 nitrogen half-time. At one half-time,
    // exp2(-duration / half_time) must evaluate to exactly 0.5.
    assert_eq!(crate::math::exp2(-1.0), 0.5);
    let result = haldane_tension(initial, inspired, 4.0, 4.0);
    assert!(result.is_finite());
    assert!(result >= initial.min(inspired));
    assert!(result <= initial.max(inspired));
    if initial == inspired {
        assert_eq!(result, initial);
    }
    kani::cover!(initial < inspired);
    kani::cover!(initial > inspired);
    kani::cover!(initial == inspired);
}

#[kani::proof]
fn published_half_times_normalize_exactly() {
    let variant: crate::Variant = kani::any();
    let helium: bool = kani::any();
    let index: usize = kani::any();
    kani::assume(index < crate::COMPARTMENTS);
    let table = if helium {
        variant.helium()
    } else {
        variant.nitrogen()
    };
    let half = *table.half_times.get(index).unwrap();
    assert!(half.is_finite() && half >= 1.0);
    // These are the exact operations used to form the exp2 argument in the
    // production kernel. Power-of-two scaling must not introduce ratio error.
    assert_eq!(-half / half, -1.0);
    assert_eq!(-(half * 2.0) / half, -2.0);
    assert_eq!(-(half * 4.0) / half, -4.0);
    kani::cover!(helium && index == 15);
    kani::cover!(!helium && variant == crate::Variant::A);
    kani::cover!(!helium && variant == crate::Variant::C);
}

macro_rules! containment_proof {
    ($name:ident, $duration:expr, $factor:expr) => {
        #[kani::proof]
        #[kani::unwind(8)]
        fn $name() {
            let initial = float();
            let inspired = float();
            kani::assume(initial.is_finite() && (0.0..=16.0).contains(&initial));
            kani::assume(inspired.is_finite() && (0.0..=16.0).contains(&inspired));
            assert_eq!(crate::math::exp2(-$duration / 4.0), $factor);
            let result = haldane_tension(initial, inspired, $duration, 4.0);
            assert!(result.is_finite());
            assert!(result >= initial.min(inspired));
            assert!(result <= initial.max(inspired));
            kani::cover!(initial < inspired);
            kani::cover!(initial > inspired);
        }
    };
}

containment_proof!(haldane_two_half_times_containment, 8.0, 0.25);
containment_proof!(haldane_four_half_times_containment, 16.0, 0.0625);

#[kani::proof]
#[kani::unwind(8)]
fn haldane_fractional_half_time_equilibrium() {
    let tension = float();
    kani::assume(tension.is_finite() && (0.0..=16.0).contains(&tension));
    // A non-power-of-two decay factor: exp2(-0.25), evaluated through actual libm.
    let result = haldane_tension(tension, tension, 1.0, 4.0);
    assert_eq!(result, tension);
    kani::cover!(tension == 0.0);
    kani::cover!(tension > 0.0 && tension < f64::MIN_POSITIVE);
    kani::cover!(tension == 16.0);
}

#[kani::proof]
#[kani::unwind(8)]
fn haldane_tiny_duration_preserves_tension() {
    let initial = float();
    let inspired = float();
    kani::assume(initial.is_finite() && (0.0..=16.0).contains(&initial));
    kani::assume(inspired.is_finite() && (0.0..=16.0).contains(&inspired));
    assert_eq!(crate::math::exp2(-1e-300 / 4.0), 1.0);
    assert_eq!(haldane_tension(initial, inspired, 1e-300, 4.0), initial);
    kani::cover!(initial == 1e-20 && inspired == 1.0);
    kani::cover!(initial > inspired);
}

// Monolithic solver experiment; the equivalent partitioned proofs below pass.
// Opt in with RUSTFLAGS="--cfg kani_expensive".
#[cfg(kani_expensive)]
#[kani::proof]
fn interpolation_containment_for_any_decay() {
    let initial = float();
    let inspired = float();
    let decay = float();
    kani::assume(initial.is_finite() && (0.0..=16.0).contains(&initial));
    kani::assume(inspired.is_finite() && (0.0..=16.0).contains(&inspired));
    kani::assume(decay.is_finite() && (0.0..=1.0).contains(&decay));
    let result = crate::math::lerp(inspired, initial, decay);
    assert!(result.is_finite());
    assert!(result >= initial.min(inspired));
    assert!(result <= initial.max(inspired));
    kani::cover!(decay == 0.0);
    kani::cover!(decay == 1.0);
    kani::cover!(decay > 0.0 && decay < 0.5 && initial > inspired);
    kani::cover!(decay > 0.5 && decay < 1.0 && initial < inspired);
}

#[kani::proof]
fn interpolation_equilibrium_for_any_decay() {
    let tension = float();
    let decay = float();
    kani::assume(tension.is_finite() && (0.0..=16.0).contains(&tension));
    kani::assume(decay.is_finite() && (0.0..=1.0).contains(&decay));
    assert_eq!(crate::math::lerp(tension, tension, decay), tension);
    kani::cover!(decay == 0.0);
    kani::cover!(decay == 1.0);
    kani::cover!(decay == 0.5);
    kani::cover!(decay > 0.5 && decay < 1.0);
}

// Exhaustive partition of the broad containment obligation. Equality belongs
// to the uptake side; decay == 0.5 belongs to the lower-decay side.
macro_rules! partitioned_containment {
    ($name:ident, $uptake:expr, $near_initial:expr) => {
        #[kani::proof]
        fn $name() {
            let initial = float();
            let inspired = float();
            let decay = float();
            kani::assume(initial.is_finite() && (0.0..=16.0).contains(&initial));
            kani::assume(inspired.is_finite() && (0.0..=16.0).contains(&inspired));
            kani::assume(decay.is_finite() && (0.0..=1.0).contains(&decay));
            kani::assume((initial <= inspired) == $uptake);
            kani::assume((decay > 0.5) == $near_initial);
            let result = crate::math::lerp(inspired, initial, decay);
            assert!(result.is_finite());
            assert!(result >= initial.min(inspired));
            assert!(result <= initial.max(inspired));
            kani::cover!(initial != inspired && decay > 0.0 && decay < 1.0);
            kani::cover!(result.is_subnormal(), "subnormal interpolation result");
            kani::cover!(
                initial.is_subnormal() || inspired.is_subnormal(),
                "subnormal endpoint"
            );
            if $near_initial {
                kani::cover!(
                    decay.to_bits() == 0x3fe0000000000001,
                    "first decay above branch boundary"
                );
                kani::cover!(decay == 1.0, "initial endpoint decay");
            } else {
                kani::cover!(decay == 0.5, "exact branch boundary");
                kani::cover!(decay == 0.0, "inspired endpoint decay");
            }
        }
    };
}

partitioned_containment!(containment_uptake_near_initial, true, true);
partitioned_containment!(containment_uptake_near_inspired, true, false);
partitioned_containment!(containment_offgas_near_initial, false, true);
partitioned_containment!(containment_offgas_near_inspired, false, false);

#[kani::proof]
fn interpolation_endpoints_are_exact() {
    let initial = float();
    let inspired = float();
    kani::assume(initial.is_finite() && (0.0..=16.0).contains(&initial));
    kani::assume(inspired.is_finite() && (0.0..=16.0).contains(&inspired));
    assert_eq!(crate::math::lerp(inspired, initial, 0.0), inspired);
    assert_eq!(crate::math::lerp(inspired, initial, 1.0), initial);
    kani::cover!(initial < inspired);
    kani::cover!(initial > inspired);
}

#[kani::proof]
fn haldane_exponent_is_finite_nonpositive() {
    let duration = float();
    let half_time = float();
    kani::assume(duration.is_finite() && duration >= 0.0);
    // All published nitrogen/helium half-times are >= 1 (proved above).
    kani::assume(half_time.is_finite() && half_time >= 1.0);
    let exponent = -duration / half_time;
    assert!(exponent.is_finite());
    assert!(exponent <= 0.0);
    kani::cover!(exponent == 0.0);
    kani::cover!(duration == f64::MAX && half_time == 1.0);
    kani::cover!(exponent < 0.0 && exponent.is_finite());
    kani::cover!(exponent.is_subnormal(), "subnormal quotient");
    kani::cover!(
        duration > 0.0 && exponent == 0.0,
        "division underflows to zero"
    );
}

#[kani::proof]
#[kani::unwind(8)]
fn exp2_nonpositive_tiny_range() {
    let exponent = float();
    let tiny = f64::from_bits(0x3c90000000000000); // 2^-54, libm's small-input boundary.
    kani::assume(exponent > -tiny && exponent <= 0.0);
    let decay = crate::math::exp2(exponent);
    assert!(decay.is_finite() && (0.0..=1.0).contains(&decay));
    // The corresponding Lean accuracy proof uses this exact output, not merely
    // the range: |1 - 2^x| <= log(2) * 2^-54 on this input interval.
    assert_eq!(decay, 1.0);
    kani::cover!(exponent == 0.0);
    kani::cover!(exponent < 0.0);
    kani::cover!(exponent.is_subnormal(), "subnormal exponential argument");
}

#[kani::proof]
#[kani::unwind(8)]
fn exp2_nonpositive_underflow_range() {
    let exponent = float();
    kani::assume(exponent.is_finite() && exponent <= -1075.0);
    let decay = crate::math::exp2(exponent);
    assert_eq!(decay, 0.0);
    kani::cover!(exponent == -1075.0);
    kani::cover!(exponent == -f64::MAX);
}

// The remaining finite interval includes libm table reduction and polynomial evaluation.
#[kani::proof]
#[kani::unwind(8)]
fn exp2_nonpositive_polynomial_range() {
    let exponent = float();
    let tiny = f64::from_bits(0x3c90000000000000);
    kani::assume(exponent > -1075.0 && exponent <= -tiny);
    let decay = crate::math::exp2(exponent);
    assert!(decay.is_finite() && (0.0..=1.0).contains(&decay));
    kani::cover!(exponent == -tiny);
    kani::cover!(exponent == -1.0);
    kani::cover!(exponent == -1074.0);
    kani::cover!(decay.is_subnormal(), "subnormal exponential result");
}

// Outside the production Haldane exponent domain; Kani reports a generated
// NaN-on-division failure inside libm for this input. Retain for investigation.
#[cfg(kani_expensive)]
#[kani::proof]
#[kani::unwind(8)]
fn exp2_negative_infinity_is_zero() {
    assert_eq!(crate::math::exp2(f64::NEG_INFINITY), 0.0);
}

macro_rules! moving_schreiner_proof {
    ($name:ident, $start:expr, $rate:expr, $end:expr, $duration:expr, $half:expr) => {
        #[kani::proof]
        #[kani::unwind(8)]
        fn $name() {
            let initial = float();
            kani::assume(initial.is_finite() && (0.0..=16.0).contains(&initial));
            let result = crate::tissue::schreiner_tension(initial, $start, $rate, $duration, $half);
            assert!(result.is_finite());
            assert!(result >= initial.min($start).min($end));
            assert!(result <= initial.max($start).max($end));
            kani::cover!(initial == 0.0);
            kani::cover!(initial == 16.0);
            kani::cover!(initial > 0.0 && initial < f64::MIN_POSITIVE);
        }
    };
}

moving_schreiner_proof!(
    schreiner_rising_pressure_containment,
    1.0,
    0.25,
    2.0,
    4.0,
    4.0
);
moving_schreiner_proof!(
    schreiner_falling_pressure_containment,
    2.0,
    -0.25,
    1.0,
    4.0,
    4.0
);

moving_schreiner_proof!(schreiner_c_rising_containment, 1.0, 0.2, 2.0, 5.0, 5.0);
moving_schreiner_proof!(schreiner_c_falling_containment, 2.0, -0.2, 1.0, 5.0, 5.0);
moving_schreiner_proof!(
    schreiner_helium_rising_containment,
    1.0,
    1.0 / 1.51,
    2.0,
    1.51,
    1.51
);
moving_schreiner_proof!(
    schreiner_helium_falling_containment,
    2.0,
    -1.0 / 1.51,
    1.0,
    1.51,
    1.51
);

#[cfg(kani_expensive)]
macro_rules! general_moving_schreiner_proof {
    ($name:ident, $rising:expr) => {
        #[kani::proof]
        #[kani::unwind(8)]
        fn $name() {
            let initial = float();
            let start = float();
            let end = float();
            kani::assume(initial.is_finite() && (0.0..=16.0).contains(&initial));
            kani::assume(start.is_finite() && (0.0..=16.0).contains(&start));
            kani::assume(end.is_finite() && (0.0..=16.0).contains(&end));
            kani::assume((start <= end) == $rising);
            let rate = (end - start) / 4.0;
            let result = crate::tissue::schreiner_tension(initial, start, rate, 4.0, 4.0);
            assert!(result.is_finite());
            assert!(result >= initial.min(start).min(end));
            assert!(result <= initial.max(start).max(end));
            kani::cover!(start != end && initial > 0.0);
        }
    };
}
#[cfg(kani_expensive)]
general_moving_schreiner_proof!(schreiner_symbolic_rising_containment, true);
#[cfg(kani_expensive)]
general_moving_schreiner_proof!(schreiner_symbolic_falling_containment, false);

#[cfg(kani_expensive)]
macro_rules! partitioned_schreiner_proof {
    ($name:ident, $rising:expr, $position:expr) => {
        #[kani::proof]
        #[kani::unwind(8)]
        fn $name() {
            let initial = float();
            let start = float();
            let end = float();
            kani::assume(initial.is_finite() && (0.0..=16.0).contains(&initial));
            kani::assume(start.is_finite() && (0.0..=16.0).contains(&start));
            kani::assume(end.is_finite() && (0.0..=16.0).contains(&end));
            kani::assume((start <= end) == $rising);
            let low = start.min(end);
            let high = start.max(end);
            match $position {
                0 => kani::assume(initial <= low),
                1 => kani::assume(initial > low && initial <= high),
                _ => kani::assume(initial > high),
            }
            let result =
                crate::tissue::schreiner_tension(initial, start, (end - start) / 4.0, 4.0, 4.0);
            assert!(result.is_finite());
            assert!(result >= initial.min(low));
            assert!(result <= initial.max(high));
            kani::cover!(start != end && initial > 0.0);
        }
    };
}
#[cfg(kani_expensive)]
partitioned_schreiner_proof!(schreiner_partition_rising_below, true, 0);
#[cfg(kani_expensive)]
partitioned_schreiner_proof!(schreiner_partition_rising_inside, true, 1);
#[cfg(kani_expensive)]
partitioned_schreiner_proof!(schreiner_partition_rising_above, true, 2);
#[cfg(kani_expensive)]
partitioned_schreiner_proof!(schreiner_partition_falling_below, false, 0);
#[cfg(kani_expensive)]
partitioned_schreiner_proof!(schreiner_partition_falling_inside, false, 1);
#[cfg(kani_expensive)]
partitioned_schreiner_proof!(schreiner_partition_falling_above, false, 2);

/// Contract proofs for `math::lerp`, split like the containment partitions above
/// to bound solver cost. The four partitions jointly cover the whole `requires`
/// domain (endpoint order x weight half), so `stub_verified(lerp)` is sound.
macro_rules! lerp_contract_partition {
    ($name:ident, $ascending:expr, $upper_half:expr) => {
        #[kani::proof_for_contract(crate::math::lerp)]
        fn $name() {
            let start = float();
            let end = float();
            let weight = float();
            kani::assume((start <= end) == $ascending);
            kani::assume((weight > 0.5) == $upper_half);
            crate::math::lerp(start, end, weight);
            kani::cover!(start != end, "distinct endpoints");
            kani::cover!(
                weight == if $upper_half { 1.0 } else { 0.0 },
                "endpoint weight"
            );
        }
    };
}

lerp_contract_partition!(lerp_contract_ascending_lower, true, false);
lerp_contract_partition!(lerp_contract_ascending_upper, true, true);
lerp_contract_partition!(lerp_contract_descending_lower, false, false);
lerp_contract_partition!(lerp_contract_descending_upper, false, true);
