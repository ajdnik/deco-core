//! Errors at numerical and state boundaries.
/// Invalid input or an unsuccessful numerical calculation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// A named input is outside its supported domain.
    InvalidInput(&'static str),
    /// A calculation produced an invalid state.
    NumericalFailure,
    /// The snapshot format is unsupported.
    UnsupportedVersion,
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::InvalidInput(field) => write!(f, "invalid {field}"),
            Self::NumericalFailure => f.write_str("numerical calculation failed"),
            Self::UnsupportedVersion => f.write_str("unsupported snapshot version"),
        }
    }
}
#[cfg(feature = "std")]
impl std::error::Error for Error {}
pub(crate) fn nonnegative(value: f64, field: &'static str) -> Result<(), Error> {
    if value.is_finite() && value >= 0.0 {
        Ok(())
    } else {
        Err(Error::InvalidInput(field))
    }
}
pub(crate) fn positive(value: f64, field: &'static str) -> Result<(), Error> {
    nonnegative(value, field)?;
    if value > 0.0 {
        Ok(())
    } else {
        Err(Error::InvalidInput(field))
    }
}
