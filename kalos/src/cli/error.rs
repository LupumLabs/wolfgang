use std::error::Error;
use std::ffi::OsString;
use std::fmt;
use std::path::PathBuf;

use kalos::InputDocumentError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParseError {
    MissingValue(&'static str),
    InvalidColumns(OsString),
    UnknownOption(OsString),
    IncompatibleOptions(&'static str, &'static str),
    MultipleInputs,
    UnexpectedGlyphArgument(OsString),
    InvalidInput {
        path: PathBuf,
        source: InputDocumentError,
    },
}

impl fmt::Display for ParseError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingValue(option) => write!(formatter, "{option} needs a value"),
            Self::InvalidColumns(value) => {
                write!(
                    formatter,
                    "--columns needs a nonzero u16, got {:?}",
                    value.to_string_lossy()
                )
            }
            Self::UnknownOption(option) => {
                write!(formatter, "unknown option: {}", option.to_string_lossy())
            }
            Self::IncompatibleOptions(left, right) => {
                write!(formatter, "{left} cannot be used with {right}")
            }
            Self::MultipleInputs => formatter.write_str("one input file at a time"),
            Self::UnexpectedGlyphArgument(argument) => {
                write!(
                    formatter,
                    "unexpected argument after glyph table: {}",
                    argument.to_string_lossy()
                )
            }
            Self::InvalidInput { path, source } => {
                write!(formatter, "invalid input {}: {source}", path.display())
            }
        }
    }
}

impl Error for ParseError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidInput { source, .. } => Some(source),
            Self::MissingValue(_)
            | Self::InvalidColumns(_)
            | Self::UnknownOption(_)
            | Self::IncompatibleOptions(_, _)
            | Self::MultipleInputs
            | Self::UnexpectedGlyphArgument(_) => None,
        }
    }
}
