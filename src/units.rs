//! Newtypes for the three quantities this crate keeps confusing if left as bare
//! `f64`: absolute pressure, depth of water, and elapsed time.
//!
//! Mixing them up is the classic decompression bug. A ceiling is a *pressure*,
//! not a depth, and converting between the two needs the water density and the
//! surface pressure of the dive site. Keeping them in separate types means the
//! compiler catches the conversion you forgot.

use core::fmt;
use core::ops::{Add, AddAssign, Div, Mul, Neg, Sub, SubAssign};

macro_rules! scalar_newtype {
    ($(#[$meta:meta])* $name:ident, $unit:literal, $symbol:literal) => {
        $(#[$meta])*
        #[derive(Debug, Clone, Copy, PartialEq, PartialOrd, Default)]
        #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
        #[repr(transparent)]
        #[cfg_attr(kani, derive(kani::Arbitrary))]
        pub struct $name(f64);

        impl $name {
            #[doc = concat!("Construct a value in ", $unit, ".")]
            #[inline]
            pub const fn new(value: f64) -> Self {
                Self(value)
            }

            #[doc = concat!("The underlying value in ", $unit, ".")]
            #[inline]
            pub const fn get(self) -> f64 {
                self.0
            }

            /// Zero.
            pub const ZERO: Self = Self(0.0);

            /// The larger of two values. Returns `other` if either is NaN-free
            /// comparison fails, which keeps this total and panic-free.
            #[must_use]
            #[inline]
            pub fn max(self, other: Self) -> Self {
                if self.0 > other.0 {
                    self
                } else {
                    other
                }
            }

            /// The smaller of two values.
            #[must_use]
            #[inline]
            pub fn min(self, other: Self) -> Self {
                if self.0 < other.0 {
                    self
                } else {
                    other
                }
            }

            /// Clamped to be no lower than zero.
            #[must_use]
            #[inline]
            pub fn non_negative(self) -> Self {
                if self.0 > 0.0 {
                    self
                } else {
                    Self(0.0)
                }
            }

            /// True if the value is finite. Callers feeding sensor data should
            /// check this before handing values to the model.
            #[inline]
            pub fn is_finite(self) -> bool {
                self.0.is_finite()
            }
        }

        impl Add for $name {
            type Output = Self;
            fn add(self, rhs: Self) -> Self {
                Self(self.0 + rhs.0)
            }
        }

        impl Sub for $name {
            type Output = Self;
            fn sub(self, rhs: Self) -> Self {
                Self(self.0 - rhs.0)
            }
        }

        /// Formats the number followed by the unit symbol. Width, precision
        /// and sign flags apply to the number: `format!("{:.1}", x)`.
        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(&self.0, f)?;
                f.write_str(concat!(" ", $symbol))
            }
        }

        impl Neg for $name {
            type Output = Self;
            fn neg(self) -> Self {
                Self(-self.0)
            }
        }

        impl Mul<f64> for $name {
            type Output = Self;
            fn mul(self, rhs: f64) -> Self {
                Self(self.0 * rhs)
            }
        }

        impl Div<f64> for $name {
            type Output = Self;
            fn div(self, rhs: f64) -> Self {
                Self(self.0 / rhs)
            }
        }

        /// Ratio of two like quantities, which is dimensionless.
        impl Div for $name {
            type Output = f64;
            fn div(self, rhs: Self) -> f64 {
                self.0 / rhs.0
            }
        }

        impl AddAssign for $name {
            fn add_assign(&mut self, rhs: Self) {
                self.0 += rhs.0;
            }
        }

        impl SubAssign for $name {
            fn sub_assign(&mut self, rhs: Self) {
                self.0 -= rhs.0;
            }
        }
    };
}

scalar_newtype!(
    /// Absolute pressure in bar. Note *absolute*, not gauge: at sea level a
    /// diver on the surface is at roughly `Bar(1.01325)`, not `Bar(0.0)`.
    Bar,
    "bar",
    "bar"
);

scalar_newtype!(
    /// Depth of water in metres, measured down from the surface.
    ///
    /// Pressure, depth and time are separate types so the compiler catches the
    /// conversion you forgot: a ceiling is a *pressure*, and turning it into a
    /// depth needs an [`Environment`](crate::Environment). The unit types
    /// themselves are unrestricted, so `Meters::new(-5.0)` constructs; the
    /// operations that consume them validate their domains.
    ///
    /// Like quantities add and subtract, scaling by a bare `f64` keeps the
    /// unit, and dividing two like quantities gives a dimensionless ratio.
    /// `Display` prints the number followed by the unit symbol.
    ///
    /// ```
    /// use deco_core::{Bar, Meters, Minutes};
    ///
    /// let depth = Meters::new(30.0) - Meters::new(9.0);
    /// assert_eq!(depth / 2.0, Meters::new(10.5));
    /// assert_eq!(Minutes::new(30.0) / Minutes::new(10.0), 3.0);
    ///
    /// assert_eq!(format!("{depth}"), "21 m");
    /// assert_eq!(format!("{:.1}", Bar::new(1.4)), "1.4 bar");
    /// assert_eq!(format!("{:.0}", Minutes::new(12.4)), "12 min");
    /// ```
    Meters,
    "metres",
    "m"
);

scalar_newtype!(
    /// Elapsed time in minutes. Half-times are in minutes throughout, so this
    /// is the natural unit for the whole model.
    Minutes,
    "minutes",
    "min"
);

impl Bar {
    /// One standard atmosphere, the pressure at sea level.
    pub const STANDARD_ATMOSPHERE: Bar = Bar(1.01325);

    /// Water vapour pressure in the lungs at body temperature, the value
    /// Bühlmann used. Inspired gas is humidified before any of it reaches the
    /// blood, and that fraction of the breath never carries inert gas.
    pub const WATER_VAPOUR: Bar = Bar(0.0627);
}

impl Minutes {
    /// Construct from seconds, which is the sampling unit a dive computer
    /// actually works in.
    #[inline]
    #[must_use]
    pub fn from_secs(secs: f64) -> Self {
        Self(secs / 60.0)
    }

    /// The value expressed in seconds.
    #[inline]
    #[must_use]
    pub fn as_secs(self) -> f64 {
        self.0 * 60.0
    }
}
