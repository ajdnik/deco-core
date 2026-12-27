//! Bühlmann's published ZH-L16 coefficients.
//!
//! # Which variant to use
//!
//! Bühlmann published three sets of nitrogen coefficients. They share the same
//! half-times except for the fastest compartment, and differ mainly in the `a`
//! term:
//!
//! - [`Variant::A`] is the original, derived in closed form from the
//!   half-times. It is the least conservative and Bühlmann found it did not
//!   hold up in the middle compartments.
//! - [`Variant::B`] tightens `a` in compartments 6, 7, 8 and 13. Bühlmann meant
//!   it for printed tables, where rounding to whole minutes and metres adds its
//!   own conservatism. A computer sampling continuously has no such rounding, so
//!   use C there.
//! - [`Variant::C`] tightens `a` across compartments 5 through 15 and is the
//!   set Bühlmann intended for real-time dive computers.
//!
//! Helium has one table for each, differing only in the fastest compartment,
//! which goes with the nitrogen one: 1.51 minutes beside nitrogen's 4.0 in
//! the A set, and 1.88 beside 5.0 in the B and C sets.
//!
//! ```
//! use deco_core::{Fraction, Minutes, Variant};
//! use deco_core::tables::COMPARTMENTS;
//!
//! let n2 = Variant::C.nitrogen();
//! assert_eq!(COMPARTMENTS, 16);
//! assert_eq!(n2.half_times[0], Minutes::new(5));
//! assert_eq!(n2.b[3], Fraction::from_ppm(782_500)); // compartment 4, as published
//! assert_eq!(Variant::C.helium().half_times[0], Minutes::from_millis(112_800));
//! assert_eq!(Variant::A.helium().half_times[0], Minutes::from_millis(90_600));
//! assert_eq!(Variant::A.helium().a[1..], Variant::C.helium().a[1..]);
//! ```
//!
//! # Where the B set comes from
//!
//! Some programs label the B set as C, or the A set as B, so its figures here
//! are checked against more than one source. Erik Baker's "Understanding
//! M-values" (1998) tabulates the surfacing M-value of all three sets, and the
//! tests compare this table with every row of his B column. Two other
//! implementations, diyzhl and pydplan, carry the same coefficients.
//!
//! # A note on compartment 4 of ZH-L16B and C
//!
//! Every `b` in these tables reproduces the closed form
//! `b = 1.005 - halftime^(-1/2)` to four decimal places, with exactly one
//! exception: compartment 4 of the B/C table is published as `0.7825` where the
//! formula gives `0.7725`. That single digit has propagated through the
//! published tables and through every major implementation, including
//! Subsurface. This crate ships the published value, because interoperating
//! with the schedules real dive computers produce matters more here than
//! agreeing with the regression.

use crate::fixed::HalfTime;
use crate::units::{Bar, Fraction, Minutes};

/// Number of tissue compartments in ZH-L16. The 16 in the name.
pub const COMPARTMENTS: usize = 16;

/// Coefficients for one inert gas across all 16 compartments.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GasTable {
    /// Half-times in minutes, fastest first.
    pub half_times: [Minutes; COMPARTMENTS],
    /// The `a` intercept of each compartment's M-value line, in bar.
    pub a: [Bar; COMPARTMENTS],
    /// The `b` reciprocal-slope of each compartment's M-value line.
    pub b: [Fraction; COMPARTMENTS],
    /// The half-times as the kernels want them.
    pub(crate) kinetics: [HalfTime; COMPARTMENTS],
}

impl GasTable {
    /// A table from the figures as published: half-times in hundredths of a
    /// minute, `a` and `b` in ten-thousandths.
    #[expect(
        clippy::indexing_slicing,
        reason = "evaluated at compile time, where checked access is not available"
    )]
    const fn published(
        half_times: [u32; COMPARTMENTS],
        a: [i64; COMPARTMENTS],
        b: [u32; COMPARTMENTS],
    ) -> Self {
        let mut table = GasTable {
            half_times: [Minutes::ZERO; COMPARTMENTS],
            a: [Bar::ZERO; COMPARTMENTS],
            b: [Fraction::ZERO; COMPARTMENTS],
            kinetics: [HalfTime::from_millis(0); COMPARTMENTS],
        };
        let mut i = 0;
        // bound: one pass per compartment.
        while i < COMPARTMENTS {
            // A hundredth of a minute is 600 ms.
            let millis = half_times[i].wrapping_mul(600);
            table.half_times[i] = Minutes::from_millis(millis as i64);
            table.a[i] = Bar::from_microbar(a[i].wrapping_mul(100));
            table.b[i] = Fraction::from_ppm(b[i].wrapping_mul(100));
            table.kinetics[i] = HalfTime::from_millis(millis);
            i = i.wrapping_add(1);
        }
        assert!(table.half_times[0].0 > 0, "a half-time is positive");
        table
    }
}

/// Which published set of nitrogen coefficients to use.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(kani, derive(kani::Arbitrary))]
#[non_exhaustive]
pub enum Variant {
    /// The original closed-form set. Least conservative.
    A,
    /// The set Bühlmann intended for printed tables. Between A and C.
    B,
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
            Variant::B => &ZH_L16B_N2,
            Variant::C => &ZH_L16C_N2,
        }
    }

    /// Helium coefficients for this variant. B and C share a set, which differs
    /// from A's only in the fastest compartment.
    #[inline]
    #[must_use]
    pub fn helium(self) -> &'static GasTable {
        match self {
            Variant::A => &ZH_L16A_HE,
            Variant::B | Variant::C => &ZH_L16_HE,
        }
    }
}

/// ZH-L16A nitrogen coefficients.
///
/// Reproducible in full from the half-times:
/// `a = 2 * h^(-1/3)`, `b = 1.005 - h^(-1/2)`.
pub static ZH_L16A_N2: GasTable = GasTable::published(
    [
        400, 800, 1_250, 1_850, 2_700, 3_830, 5_430, 7_700, 10_900, 14_600, 18_700, 23_900, 30_500,
        39_000, 49_800, 63_500,
    ],
    [
        12_599, 10_000, 8_618, 7_562, 6_667, 5_933, 5_282, 4_701, 4_187, 3_798, 3_497, 3_223,
        2_971, 2_737, 2_523, 2_327,
    ],
    [
        5_050, 6_514, 7_222, 7_725, 8_125, 8_434, 8_693, 8_910, 9_092, 9_222, 9_319, 9_403, 9_477,
        9_544, 9_602, 9_653,
    ],
);

/// ZH-L16B nitrogen coefficients, the printed table set.
///
/// Differs from [`ZH_L16C_N2`] only in `a`, and from [`ZH_L16A_N2`] in `a` of
/// compartments 6, 7, 8 and 13, in the fastest compartment, and in the last
/// digits of `b` that the B and C sets share.
pub static ZH_L16B_N2: GasTable = GasTable::published(
    [
        500, 800, 1_250, 1_850, 2_700, 3_830, 5_430, 7_700, 10_900, 14_600, 18_700, 23_900, 30_500,
        39_000, 49_800, 63_500,
    ],
    [
        11_696, 10_000, 8_618, 7_562, 6_667, 5_600, 4_947, 4_500, 4_187, 3_798, 3_497, 3_223,
        2_850, 2_737, 2_523, 2_327,
    ],
    [
        5_578, 6_514, 7_222, 7_825, 8_126, 8_434, 8_693, 8_910, 9_092, 9_222, 9_319, 9_403, 9_477,
        9_544, 9_602, 9_653,
    ],
);

/// ZH-L16C nitrogen coefficients, the dive computer set.
///
/// Differs from [`ZH_L16A_N2`] in the fastest half-time (5.0 rather than 4.0)
/// and in `a` across compartments 5 through 15.
pub static ZH_L16C_N2: GasTable = GasTable::published(
    [
        500, 800, 1_250, 1_850, 2_700, 3_830, 5_430, 7_700, 10_900, 14_600, 18_700, 23_900, 30_500,
        39_000, 49_800, 63_500,
    ],
    [
        11_696, 10_000, 8_618, 7_562, 6_200, 5_043, 4_410, 4_000, 3_750, 3_500, 3_295, 3_065,
        2_835, 2_610, 2_480, 2_327,
    ],
    [
        5_578, 6_514, 7_222, 7_825, 8_126, 8_434, 8_693, 8_910, 9_092, 9_222, 9_319, 9_403, 9_477,
        9_544, 9_602, 9_653,
    ],
);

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
pub static ZH_L16A_HE: GasTable = GasTable::published(
    [
        151, 302, 472, 699, 1_021, 1_448, 2_053, 2_911, 4_120, 5_519, 7_069, 9_034, 11_529, 14_742,
        18_824, 24_003,
    ],
    [
        17_424, 13_830, 11_919, 10_458, 9_220, 8_205, 7_305, 6_502, 5_950, 5_545, 5_333, 5_189,
        5_181, 5_176, 5_172, 5_119,
    ],
    [
        4_245, 5_747, 6_527, 7_223, 7_582, 7_957, 8_279, 8_553, 8_757, 8_903, 8_997, 9_073, 9_122,
        9_171, 9_217, 9_267,
    ],
);

/// Helium coefficients for ZH-L16B and C: compartment 1b and compartments 2 to 16.
///
/// Unlike the nitrogen A set these are not reproducible from the closed form.
/// The `a` column tracks `2 * h^(-1/3)` down to compartment 8 and is
/// hand-adjusted below that; the `b` column never matches the formula at any
/// compartment. Bühlmann never validated the helium table against real dive
/// data the way he did nitrogen's, so trimix schedules out of this model are on
/// noticeably thinner evidence than air ones.
pub static ZH_L16_HE: GasTable = GasTable::published(
    [
        188, 302, 472, 699, 1_021, 1_448, 2_053, 2_911, 4_120, 5_519, 7_069, 9_034, 11_529, 14_742,
        18_824, 24_003,
    ],
    [
        16_189, 13_830, 11_919, 10_458, 9_220, 8_205, 7_305, 6_502, 5_950, 5_545, 5_333, 5_189,
        5_181, 5_176, 5_172, 5_119,
    ],
    [
        4_770, 5_747, 6_527, 7_223, 7_582, 7_957, 8_279, 8_553, 8_757, 8_903, 8_997, 9_073, 9_122,
        9_171, 9_217, 9_267,
    ],
);

#[cfg(test)]
mod tests {
    use super::*;

    /// The shipped tables are built at compile time; build one here too.
    #[test]
    fn published_figures_are_converted_to_the_units_of_the_model() {
        let table = GasTable::published([12_500; 16], [11_696; 16], [5_578; 16]);
        for (((half_time, a), b), kinetics) in table
            .half_times
            .iter()
            .zip(&table.a)
            .zip(&table.b)
            .zip(&table.kinetics)
        {
            assert_eq!(*half_time, Minutes::new(125));
            assert_eq!(a.as_microbar(), 1_169_600);
            assert_eq!(b.as_ppm(), 557_800);
            assert_eq!(*kinetics, HalfTime::from_millis(7_500_000));
        }
    }
}
