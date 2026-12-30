use std::error::Error as StdError;
use std::fmt;
use std::io;
use std::path::PathBuf;
use std::process::ExitStatus;
use std::string::FromUtf8Error;

use kalos::SpliceError;
use kalos::missing_engine_help;

#[derive(Debug)]
pub enum PipelineError {
    MissingPath {
        kind: &'static str,
        path: PathBuf,
    },
    Typst {
        path: PathBuf,
        source: kalos::typst::Error,
    },
    TypstSourceTooLarge {
        path: PathBuf,
    },
    MissingPandoc,
    MissingEngine,
    ConflictingPaths {
        note: PathBuf,
        output: PathBuf,
        output_kind: &'static str,
    },
    File {
        operation: &'static str,
        path: PathBuf,
        source: io::Error,
    },
    Temporary {
        description: &'static str,
        source: io::Error,
    },
    Spawn {
        context: String,
        source: io::Error,
    },
    StageFailed {
        program: &'static str,
        status: ExitStatus,
    },
    AsciiDocFailed {
        diagnostics: String,
    },
    InvalidAsciiDoc {
        source: FromUtf8Error,
    },
    InvalidNote {
        path: PathBuf,
        source: SpliceError,
    },
    EngineFailed {
        program: &'static str,
    },
}

impl fmt::Display for PipelineError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingPath { kind, path } => {
                write!(formatter, "no such {kind}: {}", path.display())
            }
            Self::Typst { path, source } => {
                write!(formatter, "converting {}: {source}", path.display())
            }
            Self::TypstSourceTooLarge { path } => {
                write!(formatter, "Typst source {} exceeds 256 KiB", path.display())
            }
            Self::MissingPandoc => formatter
                .write_str("pandoc not found on PATH\n\ninstall it:\n    brew install pandoc"),
            Self::MissingEngine => formatter.write_str(&missing_engine_help()),
            Self::ConflictingPaths {
                note,
                output,
                output_kind,
            } => write!(
                formatter,
                "prompt note {} conflicts with {output_kind} output {}",
                note.display(),
                output.display()
            ),
            Self::File {
                operation,
                path,
                source,
            } => write!(formatter, "{operation} {}: {source}", path.display()),
            Self::Temporary {
                description,
                source,
            } => write!(formatter, "writing {description}: {source}"),
            Self::Spawn { context, source } => write!(formatter, "{context}: {source}"),
            Self::StageFailed { program, status } => write!(
                formatter,
                "{program} failed ({status}); its output above says why"
            ),
            Self::AsciiDocFailed { diagnostics } => write!(
                formatter,
                "pandoc failed converting to AsciiDoc: {diagnostics}"
            ),
            Self::InvalidAsciiDoc { .. } => {
                formatter.write_str("pandoc produced non-UTF-8 AsciiDoc")
            }
            Self::InvalidNote { path, source } => {
                write!(
                    formatter,
                    "invalid brief region in {}: {source}",
                    path.display()
                )
            }
            Self::EngineFailed { program } => {
                write!(formatter, "{program} failed; its output above says why")
            }
        }
    }
}

impl StdError for PipelineError {
    fn source(&self) -> Option<&(dyn StdError + 'static)> {
        match self {
            Self::File { source, .. }
            | Self::Temporary { source, .. }
            | Self::Spawn { source, .. } => Some(source),
            Self::InvalidAsciiDoc { source } => Some(source),
            Self::Typst { source, .. } => Some(source),
            Self::InvalidNote { source, .. } => Some(source),
            Self::MissingPath { .. }
            | Self::TypstSourceTooLarge { .. }
            | Self::MissingPandoc
            | Self::MissingEngine
            | Self::ConflictingPaths { .. }
            | Self::StageFailed { .. }
            | Self::AsciiDocFailed { .. }
            | Self::EngineFailed { .. } => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn domain_errors_preserve_caller_decisions() {
        let missing = PipelineError::MissingPath {
            kind: "note",
            path: PathBuf::from("prompt.adoc"),
        };
        assert_eq!(missing.to_string(), "no such note: prompt.adoc");
        assert!(missing.source().is_none());

        let source = io::Error::new(io::ErrorKind::PermissionDenied, "denied");
        let file = PipelineError::File {
            operation: "writing",
            path: PathBuf::from("brief.tex"),
            source,
        };
        assert_eq!(file.to_string(), "writing brief.tex: denied");
        assert_eq!(
            file.source().map(ToString::to_string),
            Some("denied".to_owned())
        );

        let source = String::from_utf8(vec![0xff]).expect_err("byte is not UTF-8");
        let invalid = PipelineError::InvalidAsciiDoc { source };
        assert_eq!(invalid.to_string(), "pandoc produced non-UTF-8 AsciiDoc");
        assert!(invalid.source().is_some());
    }
}
