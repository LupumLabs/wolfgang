mod input;
mod options;

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

pub use input::{InputDocument, InputDocumentError};
pub use options::{MathDelims, Target, WrapColumn, ZeroWrapColumn};

/// One conversion request.
#[derive(Clone, Debug)]
pub struct Job {
    input: InputDocument,
    out_dir: Option<PathBuf>,
    target: Target,
    into: Option<PathBuf>,
    columns: WrapColumn,
}

impl Job {
    /// A job with the house defaults.
    #[must_use]
    pub fn new(input: InputDocument) -> Self {
        Self {
            input,
            out_dir: None,
            target: Target::default(),
            into: None,
            columns: WrapColumn::default(),
        }
    }

    /// Write output into `out_dir`.
    #[must_use]
    pub fn with_out_dir(mut self, out_dir: impl Into<PathBuf>) -> Self {
        self.out_dir = Some(out_dir.into());
        self
    }

    /// Select the terminal output stage.
    #[must_use]
    pub const fn with_target(mut self, target: Target) -> Self {
        self.target = target;
        self
    }

    /// Also file the converted brief in a prompt note.
    #[must_use]
    pub fn with_note(mut self, note: impl Into<PathBuf>) -> Self {
        self.into = Some(note.into());
        self
    }

    /// Set the hard-wrap column for generated source.
    #[must_use]
    pub const fn with_columns(mut self, columns: WrapColumn) -> Self {
        self.columns = columns;
        self
    }

    /// Input document path.
    #[must_use]
    pub fn input(&self) -> &Path {
        self.input.as_path()
    }

    /// Optional prompt note path.
    #[must_use]
    pub fn note(&self) -> Option<&Path> {
        self.into.as_deref()
    }

    /// Selected terminal output stage.
    #[must_use]
    pub const fn target(&self) -> Target {
        self.target
    }

    /// Selected source wrap column.
    #[must_use]
    pub const fn columns(&self) -> WrapColumn {
        self.columns
    }

    /// Where the `.tex` lands: beside the input unless told otherwise.
    #[must_use]
    pub fn tex_path(&self) -> PathBuf {
        self.path_with_extension("tex")
    }

    /// Where standalone `AsciiDoc` lands.
    #[must_use]
    pub fn asciidoc_path(&self) -> PathBuf {
        self.path_with_extension("adoc")
    }

    /// Where standalone HTML lands.
    #[must_use]
    pub fn html_path(&self) -> PathBuf {
        self.path_with_extension("html")
    }

    fn path_with_extension(&self, extension: &str) -> PathBuf {
        let mut name = self
            .input()
            .file_stem()
            .map(OsStr::to_os_string)
            .unwrap_or_default();
        name.push(".");
        name.push(extension);
        let dir = self
            .out_dir
            .as_deref()
            .or_else(|| self.input().parent())
            .unwrap_or_else(|| Path::new(""));
        dir.join(name)
    }

    /// Output directory normalized for filesystem and tool APIs.
    #[must_use]
    pub fn output_dir(&self) -> PathBuf {
        self.out_dir
            .as_deref()
            .or_else(|| self.input().parent())
            .filter(|dir| !dir.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf()
    }

    /// The pandoc invocation for stage 1.
    ///
    /// `--standalone` lets pandoc select the engine-specific preamble and math
    /// packages required by its own output.
    #[must_use]
    pub fn latex_args(&self, header: &Path) -> Vec<OsString> {
        self.latex_args_to(header, &self.tex_path())
    }

    /// The stage-1 invocation with an explicit staging destination.
    #[must_use]
    pub fn latex_args_to(&self, header: &Path, output: &Path) -> Vec<OsString> {
        let mut header_arg = OsString::from("--include-in-header=");
        header_arg.push(header.as_os_str());
        let mut output_arg = OsString::from("--output=");
        output_arg.push(output.as_os_str());
        vec![
            "--from=docx".into(),
            "--to=latex".into(),
            "--standalone".into(),
            "--wrap=auto".into(),
            format!("--columns={}", self.columns.get()).into(),
            header_arg,
            output_arg,
            "--".into(),
            self.input().as_os_str().to_owned(),
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn input(path: &str) -> InputDocument {
        InputDocument::new(path).expect("valid DOCX path")
    }

    #[test]
    fn tex_path_lands_beside_the_input_by_default() {
        let job = Job::new(input("/briefs/rq49.docx"));
        assert_eq!(job.tex_path(), Path::new("/briefs/rq49.tex"));
    }

    #[test]
    fn bare_inputs_have_a_real_output_directory() {
        let job = Job::new(input("brief.docx"));
        assert_eq!(job.output_dir(), Path::new("."));
        assert_eq!(job.tex_path(), Path::new("brief.tex"));
    }

    #[test]
    fn tex_path_honours_an_explicit_out_dir() {
        let job = Job::new(input("/briefs/rq49.docx")).with_out_dir("/tmp/out");
        assert_eq!(job.tex_path(), Path::new("/tmp/out/rq49.tex"));
    }

    #[test]
    fn asciidoc_path_honours_an_explicit_out_dir() {
        let job = Job::new(input("/briefs/rq49.docx")).with_out_dir("/tmp/out");
        assert_eq!(job.asciidoc_path(), Path::new("/tmp/out/rq49.adoc"));
    }

    #[test]
    fn html_path_honours_an_explicit_out_dir() {
        let job = Job::new(input("/briefs/rq49.docx")).with_out_dir("/tmp/out");
        assert_eq!(job.html_path(), Path::new("/tmp/out/rq49.html"));
    }

    #[test]
    fn pandoc_is_asked_for_standalone_latex() {
        let job = Job::new(input("/briefs/rq49.docx"));
        let args = job.latex_args(Path::new("/tmp/header.tex"));
        assert!(args.contains(&OsString::from("--standalone")));
        assert!(args.contains(&OsString::from("--to=latex")));
        assert!(args.contains(&OsString::from("--columns=80")));
    }

    #[test]
    fn staging_latex_does_not_change_the_job_destination() {
        let job = Job::new(input("/briefs/rq49.docx"));
        let header = Path::new("/tmp/header.tex");
        let staging = Path::new("/tmp/private.tex");
        let staged_args = job.latex_args_to(header, staging);
        assert!(staged_args.contains(&OsString::from("--output=/tmp/private.tex")));
        assert_eq!(
            &staged_args[staged_args.len() - 2..],
            &[OsString::from("--"), OsString::from("/briefs/rq49.docx")]
        );
        assert!(
            job.latex_args(header)
                .contains(&OsString::from("--output=/briefs/rq49.tex"))
        );
        assert_eq!(job.tex_path(), Path::new("/briefs/rq49.tex"));
    }

    #[test]
    fn dotted_and_double_dot_docx_names_keep_their_full_stem() {
        let dotted = Job::new(input("report.v1.docx"));
        assert_eq!(dotted.tex_path(), Path::new("report.v1.tex"));
        assert_eq!(dotted.asciidoc_path(), Path::new("report.v1.adoc"));
        assert_eq!(dotted.html_path(), Path::new("report.v1.html"));

        let double_dot = Job::new(input("..docx"));
        assert_eq!(double_dot.tex_path(), Path::new("..tex"));
        assert_eq!(double_dot.asciidoc_path(), Path::new("..adoc"));
        assert_eq!(double_dot.html_path(), Path::new("..html"));
    }

    #[test]
    fn leading_dash_docx_input_is_passed_after_end_of_options() {
        let job = Job::new(input("--lua-filter=evil.docx")).with_out_dir("-out");
        let args = job.latex_args(Path::new("/tmp/header.tex"));
        let sep = args
            .iter()
            .position(|arg| arg == "--")
            .expect("pandoc args must include -- before positional input");
        assert_eq!(
            &args[sep + 1..],
            &[OsString::from("--lua-filter=evil.docx")]
        );
        assert!(
            args[..sep].contains(&OsString::from("--output=-out/--lua-filter=evil.tex")),
            "output flag must bind value with = before --: {args:?}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn latex_arguments_preserve_non_unicode_paths() {
        use std::os::unix::ffi::{OsStrExt as _, OsStringExt as _};

        let path = OsString::from_vec(b"briefs-\xFF/input.docx".to_vec());
        let job =
            Job::new(InputDocument::new(PathBuf::from(path.clone())).expect("valid DOCX path"));
        let args = job.latex_args(Path::new("/tmp/header.tex"));
        assert!(
            args.iter()
                .any(|argument| argument.as_os_str().as_bytes() == path.as_os_str().as_bytes())
        );
    }
}
