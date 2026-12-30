use std::{fmt, ops::Range};

/// Stable failure categories for the Typst authoring profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    SourceTooLarge,
    SourceTooComplex,
    NestingTooDeep,
    Syntax,
    UnsupportedSyntax,
    BlockInInline,
    HeadingTooDeep,
    ListTooDeep,
    InvalidNumber,
    ControlCharacter,
}

/// A translation failure at a UTF-8 byte range in the original source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    kind: ErrorKind,
    range: Range<usize>,
}

impl Error {
    pub(super) const fn new(kind: ErrorKind, range: Range<usize>) -> Self {
        Self { kind, range }
    }

    #[must_use]
    pub const fn kind(&self) -> ErrorKind {
        self.kind
    }

    #[must_use]
    pub fn range(&self) -> Range<usize> {
        self.range.clone()
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self.kind {
            ErrorKind::SourceTooComplex => "Typst source exceeds the 512-unit syntax budget",
            ErrorKind::SourceTooLarge => "Typst source exceeds 256 KiB",
            ErrorKind::NestingTooDeep => "Typst syntax exceeds 64 tree levels",
            ErrorKind::Syntax => "invalid Typst syntax",
            ErrorKind::UnsupportedSyntax => "syntax is outside the Kalos Typst profile",
            ErrorKind::BlockInInline => "block content is not supported inside inline content",
            ErrorKind::HeadingTooDeep => "headings support levels 1 through 3",
            ErrorKind::ListTooDeep => "lists support at most four nested levels",
            ErrorKind::InvalidNumber => "list numbers must be between 1 and 2147483647",
            ErrorKind::ControlCharacter => "control character cannot be represented in LaTeX",
        };
        write!(
            f,
            "{message} at bytes {}..{}",
            self.range.start, self.range.end
        )
    }
}

impl std::error::Error for Error {}
