//! Unit-bearing scalar types.
//!
//! A depth in metres and a pressure in bar are both numbers, and mixing them
//! up is the kind of mistake that produces a plausible wrong answer rather than
//! a crash. Each one gets a type. Conversions between them go through
//! [`Environment`](crate::Environment), because the factor depends on water
//! density.
//!
//! Every type is an integer count of a small fixed step, so arithmetic needs
//! no floating point. Constructors and operators saturate at the ends of the
//! range instead of wrapping.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, Neg, Sub, SubAssign};

/// Fractional bits of [`Bar`] and [`Scalar`].
pub(crate) const BITS: u32 = 40;

/// Millionths in one.
const MILLION: u64 = 1_000_000;

/// `count / per` with `BITS` fractional bits, rounded to nearest. `per` is at
/// most a million.
const fn binary(count: i64, per: u32) -> i64 {
    // Widening casts; `From` is not const. The quotients cannot fail, since
    // every caller passes a constant that is not zero.
    let per = if per == 0 { 1 } else { per as i64 };
    let (whole, rest) = match (count.checked_div(per), count.checked_rem(per)) {
        (Some(whole), Some(rest)) => (whole, rest),
        _ => (0, 0),
    };
    let half = per >> 1;
    let half = if rest < 0 { half.wrapping_neg() } else { half };
    let part = rest.wrapping_mul(1 << BITS).wrapping_add(half);
    let part = match part.checked_div(per) {
        Some(part) => part,
        None => 0,
    };
    whole.saturating_mul(1 << BITS).saturating_add(part)
}

/// `value` times a million, from `BITS` fractional bits, rounded to nearest.
const fn millionths(value: i64) -> i64 {
    let whole = value >> BITS;
    let part = value & ((1 << BITS) - 1);
    let scaled = part.wrapping_mul(1_000_000).wrapping_add(1 << (BITS - 1)) >> BITS;
    whole.saturating_mul(1_000_000).saturating_add(scaled)
}

/// Print a value given as a sign, whole units and millionths.
///
/// Honours the width, fill, sign and precision of the format string. Without a
/// precision, trailing zeros are dropped.
fn decimal(f: &mut fmt::Formatter<'_>, negative: bool, whole: u64, micro: u64) -> fmt::Result {
    let places = f.precision().unwrap_or(6).min(6);
    // Round to the places asked for, ties away from zero.
    let mut unit = 1_u64;
    for _ in places..6 {
        unit = unit.wrapping_mul(10);
    }
    let rounded = micro
        .saturating_add(unit >> 1)
        .checked_div(unit)
        .unwrap_or(0);
    let scale = MILLION.checked_div(unit).unwrap_or(1);
    let carry = u64::from(rounded >= scale);
    let mut fraction = if carry == 1 { 0 } else { rounded };
    let mut whole = whole.saturating_add(carry);
    let shown_negative = negative && (whole > 0 || fraction > 0);

    // Digits from the right: 6 decimals, a point and 20 whole digits fit.
    let mut text = [b'0'; 32];
    let mut start = text.len();
    let mut keep_zeros = f.precision().is_some();
    for _ in 0..places {
        let digit = u8::try_from(fraction % 10).unwrap_or(0);
        fraction /= 10;
        keep_zeros |= digit != 0;
        if keep_zeros {
            start = start.wrapping_sub(1);
            if let Some(slot) = text.get_mut(start) {
                *slot = b'0'.wrapping_add(digit);
            }
        }
    }
    if start < text.len() {
        start = start.wrapping_sub(1);
        if let Some(slot) = text.get_mut(start) {
            *slot = b'.';
        }
    }
    for _ in 0..20 {
        start = start.wrapping_sub(1);
        if let Some(slot) = text.get_mut(start) {
            *slot = b'0'.wrapping_add(u8::try_from(whole % 10).unwrap_or(0));
        }
        whole /= 10;
        if whole == 0 {
            break;
        }
    }
    debug_assert!(whole == 0, "a u64 has at most 20 digits");
    let shown = text.get(start..).unwrap_or_default();
    let shown = core::str::from_utf8(shown).unwrap_or_default();
    f.pad_integral(!shown_negative, "", shown)
}

/// Print a value with `BITS` fractional bits.
fn display_binary(value: i64, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let size = value.unsigned_abs();
    let part = size & ((1 << BITS) - 1);
    let micro = part.wrapping_mul(MILLION).wrapping_add(1 << (BITS - 1)) >> BITS;
    decimal(f, value < 0, size >> BITS, micro)
}

macro_rules! scalar_newtype {
    ($(#[$meta:meta])* $name:ident, $suffix:literal, $per_unit:expr, $show:expr) => {
        $(#[$meta])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
        #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
        #[repr(transparent)]
        #[cfg_attr(kani, derive(kani::Arbitrary))]
        pub struct $name(pub(crate) i64);

        impl $name {
            /// Zero.
            pub const ZERO: Self = Self(0);

            /// The value from its raw step count, as [`Self::to_bits`] gives it.
            #[must_use]
            #[inline]
            pub const fn from_bits(bits: i64) -> Self {
                Self(bits)
            }

            /// The raw number of steps, for storing the value exactly.
            #[must_use]
            #[inline]
            pub const fn to_bits(self) -> i64 {
                self.0
            }

            /// The value clamped to be no less than zero.
            #[must_use]
            #[inline]
            pub fn non_negative(self) -> Self {
                Self(self.0.max(0))
            }

            /// The nearest representable value to `value` whole units. `None`
            /// if it is not finite or does not fit.
            #[cfg(feature = "float")]
            #[cfg_attr(docsrs, doc(cfg(feature = "float")))]
            #[must_use]
            pub fn from_f64(value: f64) -> Option<Self> {
                nearest(value * $per_unit as f64).map(Self)
            }

            /// The value in whole units and fractions of one.
            #[cfg(feature = "float")]
            #[cfg_attr(docsrs, doc(cfg(feature = "float")))]
            #[must_use]
            pub fn to_f64(self) -> f64 {
                self.0 as f64 / $per_unit as f64
            }
        }

        impl Add for $name {
            type Output = Self;
            fn add(self, rhs: Self) -> Self {
                Self(self.0.saturating_add(rhs.0))
            }
        }

        impl Sub for $name {
            type Output = Self;
            fn sub(self, rhs: Self) -> Self {
                Self(self.0.saturating_sub(rhs.0))
            }
        }

        impl Neg for $name {
            type Output = Self;
            fn neg(self) -> Self {
                Self(self.0.saturating_neg())
            }
        }

        impl Mul<i64> for $name {
            type Output = Self;
            fn mul(self, rhs: i64) -> Self {
                Self(self.0.saturating_mul(rhs))
            }
        }

        impl AddAssign for $name {
            fn add_assign(&mut self, rhs: Self) {
                *self = *self + rhs;
            }
        }

        impl SubAssign for $name {
            fn sub_assign(&mut self, rhs: Self) {
                *self = *self - rhs;
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                $show(self.0, f)?;
                f.write_str($suffix)
            }
        }
    };
}

/// The nearest integer to `value`, if it is finite and fits.
#[cfg(feature = "float")]
fn nearest(value: f64) -> Option<i64> {
    const LIMIT: f64 = 9_223_372_036_854_775_808.0;
    let rounded = if value < 0.0 {
        value - 0.5
    } else {
        value + 0.5
    };
    // False for NaN. The cast drops the fraction.
    (rounded > -LIMIT && rounded < LIMIT).then_some(rounded as i64)
}

scalar_newtype!(
    /// Pressure in bar, absolute unless a function says otherwise.
    ///
    /// Counted in steps of `2^-40` bar, about a billionth of a millibar.
    Bar,
    " bar",
    1_i64 << BITS,
    display_binary
);

scalar_newtype!(
    /// Distance in metres of water, positive downwards, or metres of altitude
    /// where a function says so. Also a rate of ascent, per minute.
    ///
    /// Counted in micrometres, so feet are exact: ten feet is 3 048 000.
    Meters,
    " m",
    MILLION,
    |value: i64, f: &mut fmt::Formatter<'_>| {
        let size = value.unsigned_abs();
        decimal(f, value < 0, size / MILLION, size % MILLION)
    }
);

scalar_newtype!(
    /// A duration, counted in milliseconds.
    ///
    /// The model works in minutes because half-times are published in minutes.
    /// Dive computers usually sample in seconds; see [`Minutes::from_secs`].
    Minutes,
    " min",
    60_000_i64,
    |value: i64, f: &mut fmt::Formatter<'_>| {
        let size = value.unsigned_abs();
        let rest = (size % 60_000).wrapping_mul(MILLION).wrapping_add(30_000);
        decimal(f, value < 0, size / 60_000, rest / 60_000)
    }
);

scalar_newtype!(
    /// A volume of gas in litres at 1 bar, which is how a cylinder's contents
    /// are reckoned. Also a rate of breathing, per minute.
    ///
    /// Counted in microlitres.
    Liters,
    " L",
    MILLION,
    |value: i64, f: &mut fmt::Formatter<'_>| {
        let size = value.unsigned_abs();
        decimal(f, value < 0, size / MILLION, size % MILLION)
    }
);

scalar_newtype!(
    /// A plain number that can exceed one: an oxygen clock or a
    /// supersaturation.
    ///
    /// Counted in steps of `2^-40`.
    Scalar,
    "",
    1_i64 << BITS,
    display_binary
);

impl Bar {
    /// Standard atmospheric pressure at sea level.
    pub const STANDARD_ATMOSPHERE: Bar = Bar::from_microbar(1_013_250);

    /// Alveolar water vapour pressure at body temperature, assuming a
    /// respiratory quotient of 1.0, as Bühlmann did.
    ///
    /// Baker and Subsurface use the same value; some planners use 0.0567 bar
    /// (Rq 0.9), which is less conservative.
    pub const WATER_VAPOUR: Bar = Bar::from_microbar(62_700);

    /// The highest pressure the model accepts, 16 bar: about 150 m of sea
    /// water.
    pub const MAX: Bar = Bar::from_millibar(16_000);

    /// A pressure in millibar, which is also hectopascal.
    #[must_use]
    pub const fn from_millibar(millibar: i64) -> Self {
        Self(binary(millibar, 1000))
    }

    /// A pressure in microbar, a tenth of a pascal.
    #[must_use]
    pub const fn from_microbar(microbar: i64) -> Self {
        Self(binary(microbar, 1_000_000))
    }

    /// The pressure in microbar, rounded to nearest.
    #[must_use]
    pub const fn as_microbar(self) -> i64 {
        millionths(self.0)
    }
}

impl Meters {
    /// A distance in whole metres.
    #[must_use]
    pub const fn new(meters: i64) -> Self {
        Self(meters.saturating_mul(1_000_000))
    }

    /// A distance in centimetres.
    #[must_use]
    pub const fn from_cm(centimeters: i64) -> Self {
        Self(centimeters.saturating_mul(10_000))
    }

    /// A distance in millimetres.
    #[must_use]
    pub const fn from_mm(millimeters: i64) -> Self {
        Self(millimeters.saturating_mul(1000))
    }

    /// The distance in whole millimetres, rounded towards zero.
    #[must_use]
    pub const fn as_mm(self) -> i64 {
        self.0 / 1000
    }
}

impl Liters {
    /// A volume in whole litres.
    #[must_use]
    pub const fn new(liters: i64) -> Self {
        Self(liters.saturating_mul(1_000_000))
    }

    /// A volume in millilitres.
    #[must_use]
    pub const fn from_ml(milliliters: i64) -> Self {
        Self(milliliters.saturating_mul(1000))
    }

    /// The volume in whole millilitres, rounded towards zero.
    #[must_use]
    pub const fn as_ml(self) -> i64 {
        self.0 / 1000
    }
}

impl Minutes {
    /// A duration in whole minutes.
    #[must_use]
    pub const fn new(minutes: i64) -> Self {
        Self(minutes.saturating_mul(60_000))
    }

    /// A duration in seconds.
    #[must_use]
    pub const fn from_secs(secs: i64) -> Self {
        Self(secs.saturating_mul(1000))
    }

    /// A duration in milliseconds.
    #[must_use]
    pub const fn from_millis(millis: i64) -> Self {
        Self(millis)
    }

    /// The duration in whole seconds, rounded towards zero.
    #[must_use]
    pub const fn as_secs(self) -> i64 {
        self.0 / 1000
    }

    /// The duration in milliseconds, which is exact.
    #[must_use]
    pub const fn as_millis(self) -> i64 {
        self.0
    }

    /// The duration for the kernels, which take no negative time.
    pub(crate) fn elapsed(self) -> u64 {
        self.0.max(0).unsigned_abs()
    }
}

impl Scalar {
    /// A whole number.
    #[must_use]
    pub const fn new(value: i64) -> Self {
        Self(value.saturating_mul(1 << BITS))
    }

    /// The nearest whole number.
    #[must_use]
    pub const fn round(self) -> i64 {
        self.0.saturating_add(1 << (BITS - 1)) >> BITS
    }

    /// The value in millionths, rounded to nearest.
    #[must_use]
    pub const fn as_millionths(self) -> i64 {
        millionths(self.0)
    }
}

/// A share of a whole, from zero to one: a gas fraction or a gradient factor.
///
/// Counted in steps of `2^-31`. Constructors saturate at one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(feature = "serde", serde(try_from = "u32"))]
#[repr(transparent)]
pub struct Fraction(u32);

impl Fraction {
    /// Nothing.
    pub const ZERO: Self = Self(0);
    /// The whole.
    pub const ONE: Self = Self(1 << 31);

    /// A share in percent.
    #[must_use]
    pub const fn from_percent(percent: u32) -> Self {
        Self::from_ppm(percent.saturating_mul(10_000))
    }

    /// A share in tenths of a percent, the resolution of a gas analyser.
    #[must_use]
    pub const fn from_permille(permille: u32) -> Self {
        Self::from_ppm(permille.saturating_mul(1000))
    }

    /// A share in parts per million.
    #[must_use]
    pub const fn from_ppm(ppm: u32) -> Self {
        if ppm >= 1_000_000 {
            return Self::ONE;
        }
        // Below 2^51 before the division, and at most 2^31 after it.
        Self((((ppm as u64) << 31).wrapping_add(500_000) / 1_000_000) as u32)
    }

    /// The share from its raw step count, saturating at one.
    #[must_use]
    pub const fn from_bits(bits: u32) -> Self {
        if bits > Self::ONE.0 {
            Self::ONE
        } else {
            Self(bits)
        }
    }

    /// The raw number of `2^-31` steps, for storing the value exactly.
    #[must_use]
    #[inline]
    pub const fn to_bits(self) -> u32 {
        self.0
    }

    /// The share in parts per million, rounded to nearest.
    #[must_use]
    pub const fn as_ppm(self) -> u32 {
        // At most a million.
        ((self.0 as u64)
            .wrapping_mul(1_000_000)
            .wrapping_add(1 << 30)
            >> 31) as u32
    }

    /// The share as a whole percentage, rounded to nearest, for a display.
    ///
    /// ```
    /// use deco_core::Gas;
    ///
    /// let gas = Gas::from_percent(18, 45)?;
    /// let label = format!("{}/{}", gas.o2().as_percent(), gas.he().as_percent());
    /// assert_eq!(label, "18/45");
    /// # Ok::<(), deco_core::GasError>(())
    /// ```
    #[must_use]
    pub const fn as_percent(self) -> u32 {
        // At most a hundred.
        ((self.0 as u64).wrapping_mul(100).wrapping_add(1 << 30) >> 31) as u32
    }

    /// What is left of the whole.
    #[must_use]
    pub const fn complement(self) -> Self {
        Self(Self::ONE.0.saturating_sub(self.0))
    }

    /// The nearest representable share. `None` outside `[0, 1]`.
    #[cfg(feature = "float")]
    #[cfg_attr(docsrs, doc(cfg(feature = "float")))]
    #[must_use]
    pub fn from_f64(value: f64) -> Option<Self> {
        let inside = (0.0..=1.0).contains(&value);
        let steps = nearest(value * 2_147_483_648.0).filter(|_| inside)?;
        u32::try_from(steps).ok().map(Self::from_bits)
    }

    /// The share as a number from zero to one.
    #[cfg(feature = "float")]
    #[cfg_attr(docsrs, doc(cfg(feature = "float")))]
    #[must_use]
    pub fn to_f64(self) -> f64 {
        f64::from(self.0) / 2_147_483_648.0
    }
}

/// The error for a stored share greater than one.
#[cfg(feature = "serde")]
impl TryFrom<u32> for Fraction {
    type Error = &'static str;
    fn try_from(bits: u32) -> Result<Self, Self::Error> {
        if bits > Self::ONE.0 {
            return Err("a fraction cannot exceed one");
        }
        Ok(Self(bits))
    }
}

#[cfg(kani)]
impl kani::Arbitrary for Fraction {
    fn any() -> Self {
        Self::from_bits(kani::any())
    }
}

/// As a decimal between zero and one.
impl fmt::Display for Fraction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ppm = u64::from(self.as_ppm());
        decimal(f, false, ppm / MILLION, ppm % MILLION)
    }
}
