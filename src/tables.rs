//! Bühlmann's published ZH-L16 coefficients.
//!
//! # Which variant to use
//!
//! Bühlmann published three sets of nitrogen coefficients. They share the same
//! half-times except for the fastest compartment, and differ only in the `a`
//! term:
//!
//! - [`Variant::A`] is the original, derived in closed form from the
//!   half-times. It is the least conservative and Bühlmann found it did not
//!   hold up in the middle compartments.
//! - [`Variant::C`] tightens `a` across compartments 5 through 15 and is the
//!   set Bühlmann intended for real-time dive computers.
//!
//! Helium has one table for each, differing only in the fastest compartment,
//! which goes with the nitrogen one: 1.51 minutes beside nitrogen's 4.0 in
//! the A set, and 1.88 beside 5.0 in the C set.
//!
//! ```
//! use deco_core::Variant;
//! use deco_core::tables::COMPARTMENTS;
//!
//! let n2 = Variant::C.nitrogen();
//! assert_eq!(COMPARTMENTS, 16);
//! assert_eq!(n2.half_times[0], 5.0);
//! assert_eq!(n2.b[3], 0.7825); // compartment 4, as published
//! assert_eq!(Variant::C.helium().half_times[0], 1.88);
//! assert_eq!(Variant::A.helium().half_times[0], 1.51);
//! assert_eq!(Variant::A.helium().a[1..], Variant::C.helium().a[1..]);
//! ```
//!
//! # ZH-L16B is not included
//!
//! It exists for generating printed tables, where rounding to whole minutes
//! and metres supplies its own conservatism, and it is not the set Bühlmann
//! intended for a computer sampling continuously. It is also the variant with
//! the least consistent agreement between published sources, and shipping a
//! coefficient table this crate cannot cross-check against two independent
//! implementations would be the wrong trade for something calling itself a
//! decompression model.
//!
//! # A note on ZH-L16C compartment 4
//!
//! Every `b` in these tables reproduces the closed form
//! `b = 1.005 - halftime^(-1/2)` to four decimal places, with exactly one
//! exception: compartment 4 of the B/C table is published as `0.7825` where the
//! formula gives `0.7725`. That single digit has propagated through the
//! published tables and through every major implementation, including
//! Subsurface. This crate ships the published value, because interoperating
//! with the schedules real dive computers produce matters more here than
//! agreeing with the regression.

/// Number of tissue compartments in ZH-L16. The 16 in the name.
pub const COMPARTMENTS: usize = 16;

/// Coefficients for one inert gas across all 16 compartments.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct GasTable {
    /// Half-times in minutes, fastest first.
    pub half_times: [f64; COMPARTMENTS],
    /// The `a` intercept of each compartment's M-value line, in bar.
    pub a: [f64; COMPARTMENTS],
    /// The `b` reciprocal-slope of each compartment's M-value line.
    pub b: [f64; COMPARTMENTS],
}

/// Which published set of nitrogen coefficients to use.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub enum Variant {
    /// The original closed-form set. Least conservative.
    A,
    /// The set Bühlmann intended for dive computers. The sane default.
    #[default]
    C,
}

impl Variant {
    /// Nitrogen coefficients for this variant.
    #[inline]
    #[must_use]
    pub fn nitrogen(self) -> &'static GasTable {
        match self {
            Variant::A => &ZH_L16A_N2,
            Variant::C => &ZH_L16C_N2,
        }
    }

    /// Helium coefficients for this variant. The two sets differ only in the
    /// fastest compartment.
    #[inline]
    #[must_use]
    pub fn helium(self) -> &'static GasTable {
        match self {
            Variant::A => &ZH_L16A_HE,
            Variant::C => &ZH_L16_HE,
        }
    }
}

/// ZH-L16A nitrogen coefficients.
///
/// Reproducible in full from the half-times:
/// `a = 2 * h^(-1/3)`, `b = 1.005 - h^(-1/2)`.
pub static ZH_L16A_N2: GasTable = GasTable {
    half_times: [
        4.0, 8.0, 12.5, 18.5, 27.0, 38.3, 54.3, 77.0, 109.0, 146.0, 187.0, 239.0, 305.0, 390.0,
        498.0, 635.0,
    ],
    a: [
        1.2599, 1.0000, 0.8618, 0.7562, 0.6667, 0.5933, 0.5282, 0.4701, 0.4187, 0.3798, 0.3497,
        0.3223, 0.2971, 0.2737, 0.2523, 0.2327,
    ],
    b: [
        0.5050, 0.6514, 0.7222, 0.7725, 0.8125, 0.8434, 0.8693, 0.8910, 0.9092, 0.9222, 0.9319,
        0.9403, 0.9477, 0.9544, 0.9602, 0.9653,
    ],
};

/// ZH-L16C nitrogen coefficients, the dive computer set.
///
/// Differs from [`ZH_L16A_N2`] in the fastest half-time (5.0 rather than 4.0)
/// and in `a` across compartments 5 through 15.
pub static ZH_L16C_N2: GasTable = GasTable {
    half_times: [
        5.0, 8.0, 12.5, 18.5, 27.0, 38.3, 54.3, 77.0, 109.0, 146.0, 187.0, 239.0, 305.0, 390.0,
        498.0, 635.0,
    ],
    a: [
        1.1696, 1.0000, 0.8618, 0.7562, 0.6200, 0.5043, 0.4410, 0.4000, 0.3750, 0.3500, 0.3295,
        0.3065, 0.2835, 0.2610, 0.2480, 0.2327,
    ],
    b: [
        0.5578, 0.6514, 0.7222, 0.7825, 0.8126, 0.8434, 0.8693, 0.8910, 0.9092, 0.9222, 0.9319,
        0.9403, 0.9477, 0.9544, 0.9602, 0.9653,
    ],
};

/// Helium coefficients for ZH-L16A.
///
/// As [`ZH_L16_HE`] but for the fastest compartment. Bühlmann's compartment 1
/// pairs a 4.0 minute nitrogen half-time with 1.51 minutes for helium; the
/// later compartment 1b, which the B and C sets use in its place, pairs 5.0
/// with 1.88. [`ZH_L16A_N2`] is compartment 1, so its helium is too.
///
/// The row is as Erik Baker tabulates it in "Understanding M-values" (1998):
/// 1.51 minutes, a surfacing M-value of 41.0 msw (134.5 fsw) and a slope of
/// 2.3557, which are `a = 1.7424` and `b = 0.4245`.
pub static ZH_L16A_HE: GasTable = GasTable {
    half_times: [
        1.51, 3.02, 4.72, 6.99, 10.21, 14.48, 20.53, 29.11, 41.20, 55.19, 70.69, 90.34, 115.29,
        147.42, 188.24, 240.03,
    ],
    a: [
        1.7424, 1.3830, 1.1919, 1.0458, 0.9220, 0.8205, 0.7305, 0.6502, 0.5950, 0.5545, 0.5333,
        0.5189, 0.5181, 0.5176, 0.5172, 0.5119,
    ],
    b: [
        0.4245, 0.5747, 0.6527, 0.7223, 0.7582, 0.7957, 0.8279, 0.8553, 0.8757, 0.8903, 0.8997,
        0.9073, 0.9122, 0.9171, 0.9217, 0.9267,
    ],
};

/// Helium coefficients for ZH-L16C: compartment 1b and compartments 2 to 16.
///
/// Unlike the nitrogen A set these are not reproducible from the closed form.
/// The `a` column tracks `2 * h^(-1/3)` down to compartment 8 and is
/// hand-adjusted below that; the `b` column never matches the formula at any
/// compartment. Bühlmann never validated the helium table against real dive
/// data the way he did nitrogen's, so trimix schedules out of this model are on
/// noticeably thinner evidence than air ones.
pub static ZH_L16_HE: GasTable = GasTable {
    half_times: [
        1.88, 3.02, 4.72, 6.99, 10.21, 14.48, 20.53, 29.11, 41.20, 55.19, 70.69, 90.34, 115.29,
        147.42, 188.24, 240.03,
    ],
    a: [
        1.6189, 1.3830, 1.1919, 1.0458, 0.9220, 0.8205, 0.7305, 0.6502, 0.5950, 0.5545, 0.5333,
        0.5189, 0.5181, 0.5176, 0.5172, 0.5119,
    ],
    b: [
        0.4770, 0.5747, 0.6527, 0.7223, 0.7582, 0.7957, 0.8279, 0.8553, 0.8757, 0.8903, 0.8997,
        0.9073, 0.9122, 0.9171, 0.9217, 0.9267,
    ],
};
