//! Correspondence evidence (a test, not a proof) between the Lean exp2 model and
//! the pinned `libm::exp2` that the crate calls.
//!
//! Each helper mirrors a Lean definition with one binary64 rounding per Rust
//! operation, in the same order:
//!
//! - `horner_step` / `horner` / `core`: `binary64HornerStep`, `binary64Exp2Horner`,
//!   `binary64Exp2Core` in `verification/lean/DecoSpec/Exp2Evaluation.lean`.
//! - `reduce` / `scale`: the argument reduction and scaling still to be
//!   certified (see `verification/lean/EXP2.md`).
//!
//! For finite `-1075 < x <= -2^-54` (the central region used by Haldane and CNS
//! recovery) the model must reproduce `libm::exp2` bit for bit, and the
//! hypotheses the Lean rounded-core theorem assumes must hold.

// Panicking on a bad index is the right failure mode in a test.
#![allow(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    clippy::cast_lossless,
    clippy::must_use_candidate,
    // Tests fail by panicking; the library-code rules do not apply here.
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::missing_assert_message,
    clippy::too_many_lines,
    unused_results
)]

mod table;

const P1: u64 = 0x3fe62e42fefa39ef;
const P2: u64 = 0x3fcebfbdff82c575;
const P3: u64 = 0x3fac6b08d704a0a6;
const P4: u64 = 0x3f83b2ab88f70400;
const P5: u64 = 0x3f55d88003875c74;

fn f(bits: u64) -> f64 {
    f64::from_bits(bits)
}

fn horner_step(a: f64, z: f64, v: f64) -> f64 {
    a + z * v
}

fn horner(z: f64) -> f64 {
    horner_step(
        f(P1),
        z,
        horner_step(
            f(P2),
            z,
            horner_step(f(P3), z, horner_step(f(P4), z, f(P5))),
        ),
    )
}

fn core(t: f64, z: f64) -> f64 {
    t + (t * z) * horner(z)
}

/// Nearest integer to `256 x`, ties to even, computed without the `redux` trick.
fn nearest_multiple(x: f64) -> i64 {
    let scaled = 256.0 * x; // Exact: power-of-two scaling of a normal value.
    let floor = scaled.floor();
    let below = floor as i64;
    match (scaled - floor).partial_cmp(&0.5).unwrap() {
        core::cmp::Ordering::Less => below,
        core::cmp::Ordering::Greater => below + 1,
        core::cmp::Ordering::Equal => below + (below & 1),
    }
}

struct Reduced {
    index: usize,
    exponent: i32,
    z: f64,
}

/// `x = (256 * exponent + index - 128) / 256 + offset[index] + z`.
fn reduce(x: f64) -> Reduced {
    let k = nearest_multiple(x);
    let shifted = k + 128;
    let index = shifted.rem_euclid(256) as usize;
    let exponent = ((shifted - index as i64) / 256) as i32;
    let node = k as f64 / 256.0;
    let difference = x - node;
    // The subtraction is exact (Sterbenz-style); the certificate needs this.
    assert_eq!(difference + node, x, "inexact reduction at {x:e}");
    assert_eq!(x - difference, node, "inexact reduction at {x:e}");
    let z = difference - f(table::TBL[2 * index + 1]);
    Reduced { index, exponent, z }
}

/// One rounding of `r * 2^exponent`; the first factor keeps the product normal.
fn scale(r: f64, exponent: i32) -> f64 {
    if exponent >= -1022 {
        r * f(((exponent + 1023) as u64) << 52)
    } else {
        (r * f(((-1000 + 1023) as u64) << 52)) * f(((exponent + 1000 + 1023) as u64) << 52)
    }
}

fn model(x: f64) -> f64 {
    let reduced = reduce(x);
    let t = f(table::TBL[2 * reduced.index]);
    // Hypotheses of `binary64_exp2_table_core_accuracy`.
    assert!(t.abs() <= 3.0, "table value bound at {x:e}");
    assert!(
        reduced.z.abs() <= 1.0 / 500.0,
        "reduced argument bound at {x:e}"
    );
    scale(core(t, reduced.z), reduced.exponent)
}

fn check(x: f64) {
    assert!(x.is_finite() && -1075.0 < x && x <= -f64::powi(2.0, -54));
    let expected = libm::exp2(x);
    let actual = model(x);
    assert_eq!(
        actual.to_bits(),
        expected.to_bits(),
        "model {actual:e} != libm {expected:e} at x = {x:e} ({:#018x})",
        x.to_bits()
    );
}

#[test]
fn model_matches_libm_at_region_and_table_boundaries() {
    let tiny = f64::powi(2.0, -54);
    let mut cases = vec![
        -tiny,
        -f64::from_bits(tiny.to_bits() + 1),
        -3.0 / 256.0, // libm's own index-wrap regression input.
        -1.0,
        -1021.0,
        -1022.0,
        -1022.5,
        -1074.0,
        -1074.5,
        f64::from_bits((-1075.0f64).to_bits() - 1),
    ];
    // Every table node and every tie between nodes, across two binades.
    for j in 1..=512 {
        cases.push(-(j as f64) / 256.0);
        cases.push(-(j as f64 + 0.5) / 256.0);
    }
    for x in cases {
        check(x);
    }
}

#[test]
fn model_matches_libm_on_seeded_sweep() {
    // xorshift64*: deterministic, no dependencies.
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = || {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };
    let lower = f64::powi(2.0, -54).to_bits();
    let upper = (-1075.0f64).abs().to_bits();
    let mut checked = 0;
    while checked < 200_000 {
        // Uniform over bit patterns favors small magnitudes; mix in a uniform
        // magnitude draw so subnormal results are well represented.
        let candidate = if checked % 2 == 0 {
            -f64::from_bits(lower + next() % (upper - lower))
        } else {
            -1075.0 * (next() >> 11) as f64 / (1u64 << 53) as f64
        };
        if candidate > -1075.0 && candidate <= -f64::powi(2.0, -54) {
            check(candidate);
            checked += 1;
        }
    }
}
