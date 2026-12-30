use std::process::Command;

use asciidoc_html5::{Document, Options, SafeMode, convert_document_with, load_with};
use kalos::{AsciiDocProfile, Job};

use super::PipelineError;
use crate::diagnostics::Excerpt;
use crate::temp_file::TempFile;

pub(super) struct AsciiDoc(String);

impl AsciiDoc {
    pub(super) fn as_str(&self) -> &str {
        &self.0
    }

    pub(super) fn into_string(self) -> String {
        self.0
    }

    pub(super) fn render_html(&self) -> String {
        let options = Options::new()
            .safe_mode(SafeMode::Secure)
            .standalone(true)
            .set("nofooter")
            .unset("linkcss")
            .unset("webfonts");
        let document = load_with(self.as_str(), &options);
        report_html_diagnostics(&document);
        convert_document_with(&document, &options)
    }
}

pub(super) fn convert(job: &Job, profile: AsciiDocProfile) -> Result<AsciiDoc, PipelineError> {
    let filter = TempFile::create("asciidoc", "lua", kalos::ASCIIDOC_FILTER.as_bytes()).map_err(
        |source| PipelineError::Temporary {
            description: "the AsciiDoc filter",
            source,
        },
    )?;

    let output = Command::new("pandoc")
        .args(kalos::asciidoc_args(
            job.input(),
            filter.path(),
            job.columns(),
            profile,
        ))
        .output()
        .map_err(|source| PipelineError::Spawn {
            context: "running pandoc for AsciiDoc".to_owned(),
            source,
        })?;
    drop(filter);
    if !output.status.success() {
        return Err(PipelineError::AsciiDocFailed {
            diagnostics: Excerpt::from_bytes(&output.stderr).into_message(),
        });
    }
    report_diagnostics(&output.stderr);

    let body = String::from_utf8(output.stdout)
        .map_err(|source| PipelineError::InvalidAsciiDoc { source })?;
    Ok(AsciiDoc(kalos::tidy_asciidoc(&body)))
}

fn report_diagnostics(stderr: &[u8]) {
    let excerpt = Excerpt::from_bytes(stderr);
    if !excerpt.body().is_empty() {
        eprintln!("{}", excerpt.body());
    }
    if excerpt.omitted() {
        eprintln!("kalos: further pandoc diagnostics omitted");
    }
}

fn report_html_diagnostics(document: &Document<'_>) {
    let messages = document.warnings().map(|warning| {
        let origin = document.origin_of(warning.source);
        format!("line {}: {}", origin.line, warning.warning)
    });
    let excerpt = Excerpt::from_lines(messages);
    if !excerpt.body().is_empty() {
        eprintln!("{}", excerpt.body());
    }
    if excerpt.omitted() {
        eprintln!("kalos: further AsciiDoc diagnostics omitted");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn html_rendering_is_standalone_and_secure() {
        let source = AsciiDoc(
            "= Brief\n\ninclude::/etc/passwd[]\n\nhttps://example.test[source]\n".to_owned(),
        );
        let html = source.render_html();

        assert!(html.starts_with("<!DOCTYPE html>"));
        assert!(html.contains("<title>Brief</title>"));
        assert!(html.contains("<style>"));
        assert!(!html.contains("href=\"./asciidoctor.css\""));
        assert!(!html.contains("root:x:"));
        assert!(!html.contains("<link rel=\"stylesheet\" href=\"https://fonts.googleapis.com"));
    }
}
