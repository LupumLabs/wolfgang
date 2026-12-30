use std::error::Error;
use std::ffi::OsStr;
use std::fmt;
use std::path::{Path, PathBuf};

/// A path syntactically valid for Pandoc's DOCX reader.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputDocument(PathBuf);

impl InputDocument {
    /// Validate a DOCX input path without touching the filesystem.
    ///
    /// # Errors
    ///
    /// Returns [`InputDocumentError`] when the path has no filename or does not
    /// carry a `.docx` extension.
    pub fn new(path: impl Into<PathBuf>) -> Result<Self, InputDocumentError> {
        let path = path.into();
        if path.file_name().is_none() {
            return Err(InputDocumentError::MissingFileName);
        }
        let is_docx = path
            .extension()
            .and_then(OsStr::to_str)
            .is_some_and(|extension| extension.eq_ignore_ascii_case("docx"));
        if !is_docx {
            return Err(InputDocumentError::NotDocx);
        }
        Ok(Self(path))
    }

    /// The validated document path.
    #[must_use]
    pub fn as_path(&self) -> &Path {
        &self.0
    }
}

/// Why a path cannot serve as a DOCX input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputDocumentError {
    MissingFileName,
    NotDocx,
}

impl fmt::Display for InputDocumentError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingFileName => formatter.write_str("path has no filename"),
            Self::NotDocx => formatter.write_str("expected a .docx file"),
        }
    }
}

impl Error for InputDocumentError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_are_docx_by_construction() {
        assert!(InputDocument::new("brief.docx").is_ok());
        assert!(InputDocument::new("brief.DOCX").is_ok());
        assert_eq!(
            InputDocument::new("brief.tex"),
            Err(InputDocumentError::NotDocx)
        );
        assert_eq!(
            InputDocument::new(PathBuf::new()),
            Err(InputDocumentError::MissingFileName)
        );
    }
}
