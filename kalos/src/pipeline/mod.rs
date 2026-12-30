mod asciidoc;
mod error;
mod note;
mod process;
mod typst;

pub use typst::convert as convert_typst;

use std::fs;

use kalos::{AsciiDocProfile, ENGINES, HOUSE_HEADER, Job, MathDelims, Target, engine_args};

pub use error::PipelineError;
use note::PreparedNote;
use process::{run_engine, run_step, which};

use self::asciidoc::convert as convert_asciidoc;
use crate::atomic_file;
use crate::temp_file::TempFile;

pub fn convert(job: &Job) -> Result<(), PipelineError> {
    if !job.input().is_file() {
        return Err(PipelineError::MissingPath {
            kind: "file",
            path: job.input().to_path_buf(),
        });
    }
    let (source_output, output_kind) = match job.target() {
        Target::AsciiDoc => (job.asciidoc_path(), "AsciiDoc"),
        Target::Html => (job.html_path(), "HTML"),
        Target::Tex(_) | Target::Pdf(_) => (job.tex_path(), "LaTeX"),
    };
    if let Some(note) = job.note() {
        if !note.is_file() {
            return Err(PipelineError::MissingPath {
                kind: "note",
                path: note.to_path_buf(),
            });
        }
        if paths_resolve_to_same_file(note, &source_output) {
            return Err(PipelineError::ConflictingPaths {
                note: note.to_path_buf(),
                output: source_output,
                output_kind,
            });
        }
    }
    if which("pandoc").is_none() {
        return Err(PipelineError::MissingPandoc);
    }

    let out_dir = job.output_dir();
    fs::create_dir_all(&out_dir).map_err(|source| PipelineError::File {
        operation: "creating",
        path: out_dir.clone(),
        source,
    })?;

    if matches!(job.target(), Target::AsciiDoc | Target::Html) {
        return convert_document(job);
    }

    let header_text = format!("{HOUSE_HEADER}{}", kalos::prose_unicode_header());
    let header = TempFile::create("header", "tex", header_text.as_bytes()).map_err(|source| {
        PipelineError::Temporary {
            description: "house header",
            source,
        }
    })?;
    let tex = job.tex_path();
    let raw_tex =
        TempFile::create("raw-latex", "tex", b"").map_err(|source| PipelineError::Temporary {
            description: "raw LaTeX staging file",
            source,
        })?;

    run_step("pandoc", &job.latex_args_to(header.path(), raw_tex.path()))?;
    drop(header);

    let source = fs::read_to_string(raw_tex.path()).map_err(|source| PipelineError::File {
        operation: "reading",
        path: raw_tex.path().to_path_buf(),
        source,
    })?;
    drop(raw_tex);
    let mut source = kalos::promote_claims(&source);
    let delims = match job.target() {
        Target::Tex(delims) | Target::Pdf(delims) => delims,
        Target::AsciiDoc | Target::Html => {
            unreachable!("document targets returned before LaTeX processing")
        }
    };
    if delims == MathDelims::Dollars {
        source = kalos::to_dollar_delims(&source);
    }
    // Snapshot the note only after conversion, but validate it before publication.
    let note = prepare_note(job)?;
    atomic_file::replace(&tex, source.as_bytes()).map_err(|source| PipelineError::File {
        operation: "writing",
        path: tex.clone(),
        source,
    })?;
    println!("{}", tex.display());

    if let Some(note) = note {
        note.publish()?;
    }

    if matches!(job.target(), Target::Tex(_)) {
        return Ok(());
    }

    let engine = ENGINES
        .iter()
        .find_map(|name| which(name).map(|_| *name))
        .ok_or(PipelineError::MissingEngine)?;
    let log = run_engine(engine, &engine_args(engine, &tex, &out_dir))?;
    report_missing_glyphs(&log);

    println!("{}", tex.with_extension("pdf").display());
    Ok(())
}

fn convert_document(job: &Job) -> Result<(), PipelineError> {
    let body = convert_asciidoc(job, AsciiDocProfile::Standalone)?;
    let note = prepare_note(job)?;
    let (path, contents) = match job.target() {
        Target::AsciiDoc => (job.asciidoc_path(), body.into_string()),
        Target::Html => (job.html_path(), body.render_html()),
        Target::Tex(_) | Target::Pdf(_) => {
            unreachable!("only document targets reach document conversion")
        }
    };
    atomic_file::replace(&path, contents.as_bytes()).map_err(|source| PipelineError::File {
        operation: "writing",
        path: path.clone(),
        source,
    })?;
    println!("{}", path.display());
    if let Some(note) = note {
        note.publish()?;
    }
    Ok(())
}

fn prepare_note(job: &Job) -> Result<Option<PreparedNote>, PipelineError> {
    job.note()
        .map(|path| {
            let body = convert_asciidoc(job, AsciiDocProfile::Embedded)?;
            note::prepare(path, &body)
        })
        .transpose()
}

fn paths_resolve_to_same_file(left: &std::path::Path, right: &std::path::Path) -> bool {
    if left == right {
        return true;
    }
    match (resolved_destination(left), resolved_destination(right)) {
        (Some(left), Some(right)) => left == right,
        _ => false,
    }
}

fn resolved_destination(path: &std::path::Path) -> Option<std::path::PathBuf> {
    if let Ok(canonical) = fs::canonicalize(path) {
        return Some(canonical);
    }
    let file_name = path.file_name()?;
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| std::path::Path::new("."));
    fs::canonicalize(parent)
        .ok()
        .map(|parent| parent.join(file_name))
}

fn report_missing_glyphs(log: &str) {
    let missing = kalos::missing_glyphs(log);
    if missing.is_empty() {
        return;
    }
    let list = missing
        .iter()
        .map(char::to_string)
        .collect::<Vec<_>>()
        .join(" ");
    eprintln!(
        "kalos: warning: the engine could not set: {list}\n\
         \x20      these are BLANK in the PDF; add them to RESIDUE in src/latex/preamble.rs"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equivalent_relative_destinations_are_detected() {
        assert!(paths_resolve_to_same_file(
            std::path::Path::new("brief.tex"),
            std::path::Path::new("./brief.tex")
        ));
        assert!(!paths_resolve_to_same_file(
            std::path::Path::new("brief.tex"),
            std::path::Path::new("other.tex")
        ));
    }
}
