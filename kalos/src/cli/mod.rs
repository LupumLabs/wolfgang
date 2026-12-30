mod error;
mod usage;

use std::ffi::{OsStr, OsString};
use std::path::PathBuf;

use kalos::typst::TypstJob;
use kalos::{InputDocument, Job, MathDelims, Target, WrapColumn};

pub use error::ParseError;
pub use usage::USAGE;

#[derive(Debug)]
pub enum Invocation {
    Help,
    Convert(Job),
    ConvertTypst(TypstJob),
    RegenerateGlyphs { table: PathBuf },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RequestedTarget {
    AsciiDoc,
    Html,
    Tex,
}

impl RequestedTarget {
    const fn option(self) -> &'static str {
        match self {
            Self::AsciiDoc => "--adoc",
            Self::Html => "--html",
            Self::Tex => "--tex",
        }
    }
}

pub fn parse(args: impl IntoIterator<Item = OsString>) -> Result<Invocation, ParseError> {
    let mut args = args.into_iter();
    let Some(first) = args.next() else {
        return Ok(Invocation::Help);
    };

    if first == OsStr::new("--regen-glyphs") {
        return parse_glyphs(args);
    }

    let mut args = std::iter::once(first).chain(args);
    let mut input = None;
    let mut out_dir = None;
    let mut delims = MathDelims::Latex;
    let mut target = None;
    let mut note = None;
    let mut columns = WrapColumn::default();
    let mut columns_requested = false;

    while let Some(argument) = args.next() {
        match argument.to_str() {
            Some("-h" | "--help") => return Ok(Invocation::Help),
            Some("--adoc") => select_target(&mut target, RequestedTarget::AsciiDoc)?,
            Some("--html") => select_target(&mut target, RequestedTarget::Html)?,
            Some("--tex") => select_target(&mut target, RequestedTarget::Tex)?,
            Some("--dollars") => delims = MathDelims::Dollars,
            Some("--into") => {
                note = Some(PathBuf::from(
                    args.next().ok_or(ParseError::MissingValue("--into"))?,
                ));
            }
            Some("-o" | "--out-dir") => {
                out_dir = Some(PathBuf::from(
                    args.next().ok_or(ParseError::MissingValue("--out-dir"))?,
                ));
            }
            Some("--columns") => {
                columns_requested = true;
                let value = args.next().ok_or(ParseError::MissingValue("--columns"))?;
                columns = value
                    .to_str()
                    .and_then(|value| value.parse::<u16>().ok())
                    .and_then(|parsed| WrapColumn::try_from(parsed).ok())
                    .ok_or_else(|| ParseError::InvalidColumns(value.clone()))?;
            }
            Some(option) if option.starts_with('-') => {
                return Err(ParseError::UnknownOption(argument));
            }
            Some(_) | None => {
                if input.replace(PathBuf::from(argument)).is_some() {
                    return Err(ParseError::MultipleInputs);
                }
            }
        }
    }

    let Some(input) = input else {
        return Ok(Invocation::Help);
    };
    if input
        .extension()
        .and_then(OsStr::to_str)
        .is_some_and(|extension| extension.eq_ignore_ascii_case("typ"))
    {
        for (requested, option) in [
            (target == Some(RequestedTarget::AsciiDoc), "--adoc"),
            (target == Some(RequestedTarget::Html), "--html"),
            (delims == MathDelims::Dollars, "--dollars"),
            (note.is_some(), "--into"),
            (columns_requested, "--columns"),
        ] {
            if requested {
                return Err(ParseError::IncompatibleOptions("Typst input", option));
            }
        }
        let mut job = TypstJob::new(input).expect("validated Typst extension");
        if let Some(out_dir) = out_dir {
            job = job.with_out_dir(out_dir);
        }
        return Ok(Invocation::ConvertTypst(job));
    }
    let input = InputDocument::new(input.clone()).map_err(|source| ParseError::InvalidInput {
        path: input,
        source,
    })?;
    let target = match target {
        Some(RequestedTarget::AsciiDoc) if delims == MathDelims::Dollars => {
            return Err(ParseError::IncompatibleOptions("--adoc", "--dollars"));
        }
        Some(RequestedTarget::AsciiDoc) => Target::AsciiDoc,
        Some(RequestedTarget::Html) if delims == MathDelims::Dollars => {
            return Err(ParseError::IncompatibleOptions("--html", "--dollars"));
        }
        Some(RequestedTarget::Html) => Target::Html,
        Some(RequestedTarget::Tex) => Target::Tex(delims),
        None => Target::Pdf(delims),
    };
    let mut job = Job::new(input).with_target(target).with_columns(columns);
    if let Some(out_dir) = out_dir {
        job = job.with_out_dir(out_dir);
    }
    if let Some(note) = note {
        job = job.with_note(note);
    }
    Ok(Invocation::Convert(job))
}

fn parse_glyphs(mut args: impl Iterator<Item = OsString>) -> Result<Invocation, ParseError> {
    let table = args
        .next()
        .ok_or(ParseError::MissingValue("--regen-glyphs"))?;
    if let Some(argument) = args.next() {
        return Err(ParseError::UnexpectedGlyphArgument(argument));
    }
    Ok(Invocation::RegenerateGlyphs {
        table: PathBuf::from(table),
    })
}

fn select_target(
    selected: &mut Option<RequestedTarget>,
    requested: RequestedTarget,
) -> Result<(), ParseError> {
    if let Some(existing) = *selected
        && existing != requested
    {
        return Err(ParseError::IncompatibleOptions(
            existing.option(),
            requested.option(),
        ));
    }
    *selected = Some(requested);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_strings(args: &[&str]) -> Result<Invocation, ParseError> {
        parse(args.iter().map(OsString::from))
    }

    fn job(args: &[&str]) -> Job {
        let Invocation::Convert(job) = parse_strings(args).expect("valid command") else {
            panic!("expected conversion job");
        };
        job
    }

    #[test]
    fn defaults_form_a_pdf_job() {
        let job = job(&["brief.docx"]);
        assert_eq!(job.input(), std::path::Path::new("brief.docx"));
        assert_eq!(job.target(), Target::Pdf(MathDelims::Latex));
        assert_eq!(job.columns().get(), 80);
        assert_eq!(job.note(), None);
    }

    #[test]
    fn options_build_one_validated_job() {
        let job = job(&[
            "--tex",
            "--dollars",
            "--columns",
            "72",
            "--out-dir",
            "out",
            "--into",
            "prompt.adoc",
            "brief.docx",
        ]);
        assert_eq!(job.target(), Target::Tex(MathDelims::Dollars));
        assert_eq!(job.columns().get(), 72);
        assert_eq!(job.note(), Some(std::path::Path::new("prompt.adoc")));
        assert_eq!(job.tex_path(), std::path::Path::new("out/brief.tex"));
    }

    #[test]
    fn wrap_column_must_be_nonzero_u16() {
        assert_eq!(
            parse_strings(&["--columns", "0", "brief.docx"]).expect_err("zero must be rejected"),
            ParseError::InvalidColumns(OsString::from("0"))
        );
        assert_eq!(
            parse_strings(&["--columns", "65536", "brief.docx"])
                .expect_err("overflow must be rejected"),
            ParseError::InvalidColumns(OsString::from("65536"))
        );
    }

    #[test]
    fn incomplete_and_ambiguous_commands_are_rejected() {
        assert_eq!(
            parse_strings(&["--into"]).expect_err("value is required"),
            ParseError::MissingValue("--into")
        );
        assert_eq!(
            parse_strings(&["a.docx", "b.docx"]).expect_err("only one input is accepted"),
            ParseError::MultipleInputs
        );
        assert_eq!(
            parse_strings(&["--wat"]).expect_err("unknown option must fail"),
            ParseError::UnknownOption(OsString::from("--wat"))
        );
        assert_eq!(
            parse_strings(&["--adoc", "--tex", "brief.docx"]).expect_err("targets are exclusive"),
            ParseError::IncompatibleOptions("--adoc", "--tex")
        );
        assert_eq!(
            parse_strings(&["--adoc", "--dollars", "brief.docx"])
                .expect_err("AsciiDoc has no LaTeX delimiters"),
            ParseError::IncompatibleOptions("--adoc", "--dollars")
        );
        assert_eq!(
            parse_strings(&["--html", "--dollars", "brief.docx"])
                .expect_err("HTML has no LaTeX delimiter option"),
            ParseError::IncompatibleOptions("--html", "--dollars")
        );
    }

    #[test]
    fn adoc_is_a_distinct_terminal_target() {
        let job = job(&["--adoc", "--out-dir", "out", "brief.docx"]);
        assert_eq!(job.target(), Target::AsciiDoc);
        assert_eq!(job.asciidoc_path(), std::path::Path::new("out/brief.adoc"));
    }

    #[test]
    fn html_is_a_distinct_terminal_target() {
        let job = job(&["--html", "--out-dir", "out", "brief.docx"]);
        assert_eq!(job.target(), Target::Html);
        assert_eq!(job.html_path(), std::path::Path::new("out/brief.html"));
    }

    #[test]
    fn non_docx_inputs_are_rejected_before_execution() {
        assert_eq!(
            parse_strings(&["brief.tex"]).expect_err("wrong reader input must fail"),
            ParseError::InvalidInput {
                path: PathBuf::from("brief.tex"),
                source: kalos::InputDocumentError::NotDocx,
            }
        );
    }

    #[test]
    fn glyph_regeneration_is_a_distinct_invocation() {
        let Invocation::RegenerateGlyphs { table } =
            parse_strings(&["--regen-glyphs", "unicode-math-table.tex"])
                .expect("valid regeneration command")
        else {
            panic!("expected glyph regeneration");
        };
        assert_eq!(table, std::path::Path::new("unicode-math-table.tex"));
        assert_eq!(
            parse_strings(&["--regen-glyphs", "table.tex", "extra"])
                .expect_err("trailing arguments must not be ignored"),
            ParseError::UnexpectedGlyphArgument(OsString::from("extra"))
        );
    }

    #[cfg(unix)]
    #[test]
    fn non_unicode_parent_paths_are_preserved() {
        use std::os::unix::ffi::{OsStrExt as _, OsStringExt as _};

        let path = OsString::from_vec(b"briefs-\xFF/input.docx".to_vec());
        let Invocation::Convert(job) = parse([path.clone()]).expect("valid DOCX path") else {
            panic!("expected conversion job");
        };
        assert_eq!(
            job.input().as_os_str().as_bytes(),
            path.as_os_str().as_bytes()
        );
    }
}
