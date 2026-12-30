use std::{
    fmt,
    path::{Path, PathBuf},
};

/// A `.typ` source and its sole terminal target, standalone LaTeX.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypstJob {
    input: PathBuf,
    out_dir: Option<PathBuf>,
}

impl TypstJob {
    /// Validate a path without granting filesystem access.
    ///
    /// # Errors
    ///
    /// Requires a filename with a `.typ` extension, ignoring ASCII case.
    pub fn new(input: impl Into<PathBuf>) -> Result<Self, InputError> {
        let input = input.into();
        if !input
            .extension()
            .and_then(|s| s.to_str())
            .is_some_and(|s| s.eq_ignore_ascii_case("typ"))
        {
            return Err(InputError);
        }
        Ok(Self {
            input,
            out_dir: None,
        })
    }

    #[must_use]
    pub fn with_out_dir(mut self, directory: impl Into<PathBuf>) -> Self {
        self.out_dir = Some(directory.into());
        self
    }

    #[must_use]
    pub fn input(&self) -> &Path {
        &self.input
    }

    #[must_use]
    pub fn tex_path(&self) -> PathBuf {
        let file = self.input.file_name().unwrap_or_default();
        self.output_dir().join(file).with_extension("tex")
    }

    #[must_use]
    pub fn output_dir(&self) -> &Path {
        self.out_dir
            .as_deref()
            .or_else(|| self.input.parent())
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
    }
}

/// A path outside the Typst input contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InputError;

impl fmt::Display for InputError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("expected a .typ file")
    }
}
impl std::error::Error for InputError {}
