//! Errors at numerical, gas and planning boundaries.
//!
//! Every error type is `#[non_exhaustive]`: match with a wildcard arm so new
//! failure modes can be added without a breaking release.

use crate::units::Bar;
use core::fmt;

/// The input or stored value an [`Error::InvalidInput`] refers to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Field {
    /// Ambient pressure for a tissue or loop calculation.
    AmbientPressure,
    /// [`AscentConfig`](crate::AscentConfig) ascent rate.
    AscentRate,
    /// An [`AscentConfig`](crate::AscentConfig) ascent rate zone, or one zone
    /// too many.
    AscentRateZone,
    /// CNS oxygen clock.
    CnsExposure,
    /// A depth.
    Depth,
    /// A [`DiveConfig`](crate::DiveConfig) descent rate.
    DescentRate,
    /// A duration, or a zero-length move between two different depths.
    Duration,
    /// Pressure at the end of a transit.
    EndingPressure,
    /// Starting depth of a transit.
    FromDepth,
    /// [`AscentConfig`](crate::AscentConfig) gas switch tolerance.
    GasSwitchTolerance,
    /// Gradient factor high.
    GfHigh,
    /// Gradient factor low.
    GfLow,
    /// Saved gradient-factor reference pressure.
    GradientReference,
    /// A helium tissue tension.
    HeliumTension,
    /// [`AscentConfig`](crate::AscentConfig) last stop depth.
    LastStop,
    /// [`AscentConfig`](crate::AscentConfig) iteration budget.
    MaxIterations,
    /// [`AscentConfig`](crate::AscentConfig) gas switch stop length.
    GasSwitchStop,
    /// [`AscentConfig`](crate::AscentConfig) oxygen partial pressure limit.
    MaxPpo2,
    /// [`AscentConfig`](crate::AscentConfig) per-stop cap.
    MaxStop,
    /// Water density, as metres per bar.
    MetersPerBar,
    /// [`AscentConfig`](crate::AscentConfig) minimum oxygen partial pressure.
    MinPpo2,
    /// A nitrogen tissue tension.
    NitrogenTension,
    /// Oxygen toxicity units.
    Otu,
    /// [`AscentConfig`](crate::AscentConfig) oxygen break periods or
    /// threshold.
    OxygenBreak,
    /// Oxygen partial pressure.
    Ppo2,
    /// Rebreather setpoint.
    Setpoint,
    /// An [`AscentConfig`](crate::AscentConfig) setpoint change, or one too
    /// many.
    SetpointChange,
    /// Depth an ascent starts from.
    StartingDepth,
    /// Pressure at the start of a transit.
    StartingPressure,
    /// [`AscentConfig`](crate::AscentConfig) stop spacing.
    StopInterval,
    /// Surface pressure of a dive site.
    SurfacePressure,
    /// [`AscentConfig`](crate::AscentConfig) ascent rate from the last stop.
    SurfacingRate,
    /// Destination depth of a transit.
    ToDepth,
    /// Combined tissue tension of one compartment.
    TotalTension,
}

impl Field {
    /// Human-readable name, as used in error messages.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::AmbientPressure => "ambient pressure",
            Self::AscentRate => "ascent rate",
            Self::AscentRateZone => "ascent rate zone",
            Self::CnsExposure => "CNS exposure",
            Self::Depth => "depth",
            Self::DescentRate => "descent rate",
            Self::Duration => "duration",
            Self::EndingPressure => "ending pressure",
            Self::FromDepth => "from depth",
            Self::GasSwitchTolerance => "gas switch tolerance",
            Self::GfHigh => "GF high",
            Self::GfLow => "GF low",
            Self::GradientReference => "gradient reference",
            Self::HeliumTension => "helium tension",
            Self::LastStop => "last stop",
            Self::MaxIterations => "iteration budget",
            Self::GasSwitchStop => "gas switch stop",
            Self::MaxPpo2 => "maximum oxygen pressure",
            Self::MaxStop => "maximum stop length",
            Self::MetersPerBar => "metres per bar",
            Self::MinPpo2 => "minimum oxygen pressure",
            Self::NitrogenTension => "nitrogen tension",
            Self::Otu => "OTU",
            Self::OxygenBreak => "oxygen break",
            Self::Ppo2 => "oxygen pressure",
            Self::Setpoint => "setpoint",
            Self::SetpointChange => "setpoint change",
            Self::StartingDepth => "starting depth",
            Self::StartingPressure => "starting pressure",
            Self::StopInterval => "stop interval",
            Self::SurfacePressure => "surface pressure",
            Self::SurfacingRate => "surfacing rate",
            Self::ToDepth => "to depth",
            Self::TotalTension => "total tension",
        }
    }
}

impl fmt::Display for Field {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Invalid input or an unsuccessful numerical calculation.
///
/// [`Error::InvalidInput`] means the caller passed something out of range, and
/// names it. [`Error::NumericalFailure`] means the inputs were individually
/// acceptable but the state computed from them was not, for example tensions
/// over the range the model covers. No field is reported in that case: it
/// would mislead callers into blaming their input.
///
/// A failed update leaves state unchanged.
///
/// ```
/// use deco_core::prelude::*;
/// use deco_core::{Field, GasError};
///
/// let mut model = DecoModel::new(
///     Environment::SEA_LEVEL_SALT,
///     Variant::C,
///     GradientFactors::MODERATE,
/// );
///
/// let result = model.record(Meters::new(-1), Minutes::new(1), Gas::AIR);
/// assert_eq!(result, Err(Error::InvalidInput(Field::Depth)));
///
/// // Messages are short and lowercase, fit for a log line or a small screen.
/// assert_eq!(Error::InvalidInput(Field::GfLow).to_string(), "invalid GF low");
///
/// // A gas error converts with `?` and is kept as the cause.
/// fn mix(o2: u32, he: u32) -> Result<Gas, Error> {
///     Ok(Gas::from_percent(o2, he)?)
/// }
/// assert_eq!(mix(80, 50), Err(Error::Gas(GasError::ImpossibleMix)));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// An input is outside its supported domain.
    InvalidInput(Field),
    /// A gas mixture was rejected.
    Gas(GasError),
    /// A calculation produced an invalid state.
    NumericalFailure,
    /// The snapshot format is unsupported.
    UnsupportedVersion,
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidInput(field) => write!(f, "invalid {field}"),
            Self::Gas(e) => e.fmt(f),
            Self::NumericalFailure => f.write_str("numerical calculation failed"),
            Self::UnsupportedVersion => f.write_str("unsupported snapshot version"),
        }
    }
}

impl core::error::Error for Error {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Gas(e) => Some(e),
            _ => None,
        }
    }
}

impl From<GasError> for Error {
    fn from(error: GasError) -> Self {
        Self::Gas(error)
    }
}

/// Something wrong with a requested gas mixture.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum GasError {
    /// A fraction was negative, or the oxygen and helium fractions summed to
    /// more than 1.0, leaving no room for nitrogen.
    ImpossibleMix,
}

impl fmt::Display for GasError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ImpossibleMix => f.write_str("gas fractions do not sum to a usable mix"),
        }
    }
}

impl core::error::Error for GasError {}

/// Why a plan could not be produced.
///
/// [`PlanError::BudgetExceeded`] and [`PlanError::StopTooLong`] are
/// computational limits, not physiological conclusions.
///
/// [`Error`] converts into [`PlanError::Calculation`], so `?` works on model
/// calls inside a function returning `Result<_, PlanError>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum PlanError {
    /// Invalid input or numerical failure.
    Calculation(Error),
    /// Starting position is above the model ceiling, and the configuration
    /// asked for that to be refused. See
    /// [`AscentConfig::with_require_below_ceiling`](crate::AscentConfig::with_require_below_ceiling).
    AboveCeiling,
    /// The total iteration budget was exhausted.
    BudgetExceeded,
    /// The next leg up could not be worked out. No stop is needed, but the
    /// ceiling on arrival would be too deep at every shallower stop, which
    /// takes stops far apart or a very lean gas. Or no arrival depth was found
    /// in the tries allowed, which takes stops very close together.
    NoProgress,
    /// The output slice was too short. The schedule needed more stops than it
    /// had room for; retry with a larger buffer.
    BufferTooSmall,
    /// No gas in the set met the upper MOD limit at some ascent depth.
    NoGasWithinMod,
    /// Gases were within their MOD at some ascent depth, but every one of
    /// them was below the minimum oxygen partial pressure there or on the way
    /// to the next depth.
    NoBreathableGas,
    /// A stop ran past [`AscentConfig::max_stop_minutes`](crate::AscentConfig::max_stop_minutes)
    /// without the ceiling lifting, a computational limit, not a physiological
    /// conclusion.
    StopTooLong,
    /// The gas list was empty.
    NoGases,
    /// The list of levels was empty.
    NoLevels,
    /// A level is on a gas that is not in the gas list, so there is nowhere to
    /// count what it uses.
    GasNotListed,
}

impl fmt::Display for PlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Calculation(e) => e.fmt(f),
            Self::AboveCeiling => f.write_str("starting depth is above the ceiling"),
            Self::BudgetExceeded => f.write_str("planner iteration budget exhausted"),
            Self::NoProgress => f.write_str("planner made no progress"),
            Self::BufferTooSmall => f.write_str("output buffer too small for this schedule"),
            Self::NoGasWithinMod => {
                f.write_str("no gas meets upper MOD limit at some ascent depth")
            }
            Self::NoBreathableGas => {
                f.write_str("no gas meets minimum oxygen pressure at some ascent depth")
            }
            Self::StopTooLong => f.write_str("stop exceeded the maximum permitted length"),
            Self::NoGases => f.write_str("no gases supplied"),
            Self::NoLevels => f.write_str("no levels supplied"),
            Self::GasNotListed => f.write_str("a level's gas is not in the gas list"),
        }
    }
}

impl core::error::Error for PlanError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Calculation(e) => Some(e),
            _ => None,
        }
    }
}

impl From<Error> for PlanError {
    fn from(error: Error) -> Self {
        Self::Calculation(error)
    }
}

/// Classify a failed validation of a state this crate computed itself.
///
/// Every caller validates its inputs first, so when the state it then computes
/// fails validation the arithmetic went out of range, whichever field
/// the validator happened to name. That is reported as
/// [`Error::NumericalFailure`] by design; the field would mislead callers into
/// blaming their input.
#[expect(
    clippy::map_err_ignore,
    reason = "a computed state's field name is not actionable for callers"
)]
pub(crate) fn computed<T, E>(result: Result<T, E>) -> Result<T, Error> {
    result.map_err(|_| Error::NumericalFailure)
}

pub(crate) fn nonnegative(value: i64, field: Field) -> Result<(), Error> {
    if value >= 0 {
        Ok(())
    } else {
        Err(Error::InvalidInput(field))
    }
}
pub(crate) fn positive(value: i64, field: Field) -> Result<(), Error> {
    if value > 0 {
        Ok(())
    } else {
        Err(Error::InvalidInput(field))
    }
}
/// A pressure the model can work with: positive, and at most [`Bar::MAX`].
pub(crate) fn pressure(value: Bar, field: Field) -> Result<(), Error> {
    if value > Bar::ZERO && value <= Bar::MAX {
        Ok(())
    } else {
        Err(Error::InvalidInput(field))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::format;
    use std::string::ToString;

    #[test]
    fn invalid_input_names_the_field() {
        assert_eq!(
            format!("{}", Error::InvalidInput(Field::StopInterval)),
            "invalid stop interval"
        );
        assert_eq!(Field::Ppo2.to_string(), "oxygen pressure");
    }

    #[test]
    fn every_field_has_a_distinct_name() {
        use std::collections::BTreeSet;
        let fields = [
            Field::AmbientPressure,
            Field::AscentRate,
            Field::AscentRateZone,
            Field::CnsExposure,
            Field::Depth,
            Field::DescentRate,
            Field::Duration,
            Field::EndingPressure,
            Field::FromDepth,
            Field::GasSwitchStop,
            Field::GasSwitchTolerance,
            Field::GfHigh,
            Field::GfLow,
            Field::GradientReference,
            Field::HeliumTension,
            Field::LastStop,
            Field::MaxIterations,
            Field::MaxPpo2,
            Field::MaxStop,
            Field::MetersPerBar,
            Field::MinPpo2,
            Field::NitrogenTension,
            Field::Otu,
            Field::OxygenBreak,
            Field::Ppo2,
            Field::Setpoint,
            Field::SetpointChange,
            Field::StartingDepth,
            Field::StartingPressure,
            Field::StopInterval,
            Field::SurfacePressure,
            Field::SurfacingRate,
            Field::ToDepth,
            Field::TotalTension,
        ];
        let names: BTreeSet<&str> = fields.iter().map(|f| f.name()).collect();
        assert_eq!(names.len(), fields.len(), "names are unique");
        for field in fields {
            assert!(!field.name().is_empty());
            assert_eq!(field.to_string(), field.name());
            assert_eq!(
                Error::InvalidInput(field).to_string(),
                format!("invalid {}", field.name())
            );
        }
    }

    #[test]
    fn gas_errors_keep_their_cause() {
        let error = Error::from(GasError::ImpossibleMix);
        assert_eq!(error, Error::Gas(GasError::ImpossibleMix));
        assert_eq!(error.to_string(), GasError::ImpossibleMix.to_string());
        assert!(core::error::Error::source(&error).is_some());
    }

    #[test]
    fn validators_accept_and_reject_the_documented_domains() {
        let depth = Err(Error::InvalidInput(Field::Depth));
        assert_eq!(nonnegative(0, Field::Depth), Ok(()));
        assert_eq!(nonnegative(-1, Field::Depth), depth);
        assert_eq!(positive(1, Field::Depth), Ok(()));
        assert_eq!(positive(0, Field::Depth), depth);
        assert_eq!(pressure(Bar::MAX, Field::Depth), Ok(()));
        assert_eq!(pressure(Bar::ZERO, Field::Depth), depth);
        assert_eq!(pressure(Bar(Bar::MAX.0 + 1), Field::Depth), depth);
    }
}
