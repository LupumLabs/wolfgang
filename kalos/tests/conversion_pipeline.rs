mod support;
#[path = "conversion_pipeline/typst_compile.rs"]
mod typst_compile;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use kalos::{BEGIN, BRIEF_HEADING, END};
use support::{TempDir, pandoc_test_enabled};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name)
}

#[cfg(unix)]
fn engine_probe_path(directory: &Path) -> std::ffi::OsString {
    use std::os::unix::fs::PermissionsExt as _;

    let bin = directory.join("engine-bin");
    fs::create_dir(&bin).expect("create engine probe directory");
    let script = r#"#!/bin/sh
printf '%s\n' invoked > "$KALOS_TEST_ENGINE_PROBE"
if [ -n "$KALOS_TEST_PDF" ]; then
    /bin/cp "$KALOS_TEST_TEX" "$KALOS_TEST_TEX_SNAPSHOT" || exit 1
    /bin/cp "$KALOS_TEST_NOTE" "$KALOS_TEST_NOTE_SNAPSHOT" || exit 1
    printf '%s\n' '%PDF-test' > "$KALOS_TEST_PDF"
fi
"#;
    for engine in kalos::ENGINES {
        let path = bin.join(engine);
        fs::write(&path, script).expect("write engine probe");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
            .expect("make probe executable");
    }
    let mut paths = vec![bin];
    paths.extend(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    ));
    std::env::join_paths(paths).expect("join engine probe PATH")
}

#[test]
fn docx_math_falls_back_losslessly_and_into_is_idempotent() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let note = temp.path().join("note.adoc");
    let fixture = fixture("math-boundary.docx");
    fs::write(&note, "== Prompt\n\nMinimal host note.\n").expect("write note");

    let run = || {
        Command::new(env!("CARGO_BIN_EXE_kalos"))
            .args(["--tex", "--columns", "200", "--out-dir"])
            .arg(temp.path())
            .arg("--into")
            .arg(&note)
            .arg(&fixture)
            .output()
            .expect("run kalos")
    };

    let first = run();
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    let once = fs::read_to_string(&note).expect("read first conversion");
    let second = run();
    assert!(
        second.status.success(),
        "{}",
        String::from_utf8_lossy(&second.stderr)
    );
    let twice = fs::read_to_string(&note).expect("read second conversion");

    assert_eq!(once, twice);
    // Pandoc's DOCX reader spells this accent `\widehat`; 3.14 emits `\hat`.
    assert!([r"\widehat", r"\hat"].iter().any(|accent| {
        once.contains(&format!(
            r"latexmath:[E \parallel Y - {accent}{{m}}(H) \parallel^{{2}}]"
        ))
    }));
    assert!(once.contains(r"latexmath:[\overset{iid}{\sim}]"));
    assert!(once.contains(r"latexmath:[\underset{a}{\underbrace{x + y}}]"));
    assert!(once.contains(r"latexmath:[\frac{a}{b}]"));
    assert!(once.contains(r"latexmath:[\left\rbrack 0,1 \right\lbrack]"));
    assert!(once.contains("* ++[++x++]++"));
    assert!(once.contains("x ⟂ y"));
    assert!(once.contains("x ≫ y and x ≪ y"));
    assert!(once.contains("$ x++_++i {plus} y++_++j $"));
    assert!(!once.contains('\u{200b}'));
    for artifact in ["E parallel", "hatm", "oversetiid", "undersetaunderbrace"] {
        assert!(
            !once.contains(artifact),
            "found stripped artifact {artifact}"
        );
    }

    assert!(
        String::from_utf8_lossy(&first.stderr)
            .contains("literal $...$ text is not a DOCX math node")
    );
}

#[test]
fn adoc_target_writes_a_standalone_document() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let output_path = temp.path().join("math-boundary.adoc");
    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--adoc", "--columns", "200", "--out-dir"])
        .arg(temp.path())
        .arg(fixture("math-boundary.docx"))
        .output()
        .expect("run standalone AsciiDoc conversion");

    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        output_path.display().to_string()
    );
    assert!(!temp.path().join("math-boundary.tex").exists());

    let body = fs::read_to_string(output_path).expect("read standalone AsciiDoc");
    assert!(body.starts_with("= Math boundary\n:stem: latexmath\n\n"));
    assert!(!body.contains(BEGIN));
    assert!(!body.contains(BRIEF_HEADING));
    assert!(!body.contains('\u{200b}'));
}

#[test]
fn html_target_renders_a_standalone_document_in_rust() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let output_path = temp.path().join("math-boundary.html");
    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--html", "--columns", "200", "--out-dir"])
        .arg(temp.path())
        .arg(fixture("math-boundary.docx"))
        .output()
        .expect("run Rust HTML conversion");

    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        output_path.display().to_string()
    );
    assert!(!temp.path().join("math-boundary.adoc").exists());
    assert!(!temp.path().join("math-boundary.tex").exists());

    let html = fs::read_to_string(output_path).expect("read standalone HTML");
    assert!(html.starts_with("<!DOCTYPE html>\n"));
    assert!(html.contains("<title>Math boundary</title>"));
    assert!(html.contains("<style>"));
    assert!(!html.contains("href=\"./asciidoctor.css\""));
    assert!(html.contains("<div class=\"stemblock\">"));
    assert!(html.contains(r"\overset{iid}{\sim}"));
    assert!(!html.contains('\u{200b}'));
}

#[test]
fn adoc_target_can_also_update_an_embedded_note() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let note = temp.path().join("note.adoc");
    fs::write(&note, "== Prompt\n\nKeep this.\n").expect("write note");
    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--adoc", "--columns", "200", "--out-dir"])
        .arg(temp.path())
        .arg("--into")
        .arg(&note)
        .arg(fixture("math-boundary.docx"))
        .output()
        .expect("run standalone and embedded AsciiDoc conversion");

    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let standalone = fs::read_to_string(temp.path().join("math-boundary.adoc"))
        .expect("read standalone AsciiDoc");
    let embedded = fs::read_to_string(note).expect("read embedded note");
    assert!(standalone.starts_with("= Math boundary\n"));
    assert!(embedded.contains("== Brief (converted from the relayed docx by kalos)\n\n"));
    assert!(embedded.contains("=== Math boundary\n"));
    assert!(!embedded.starts_with("= Math boundary\n"));
}

#[test]
fn adoc_profiles_place_generated_sources_at_their_section_level() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let markdown = temp.path().join("sources.md");
    let input = temp.path().join("sources.docx");
    fs::write(
        &markdown,
        "# Evidence\n\nSee [[1]](https://example.test/source).\n",
    )
    .expect("write source fixture");
    let generated = Command::new("pandoc")
        .args(["--from=markdown", "--to=docx", "--output"])
        .arg(&input)
        .arg(&markdown)
        .output()
        .expect("generate DOCX fixture");
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );

    let note = temp.path().join("note.adoc");
    fs::write(&note, "== Prompt\n\nKeep this.\n").expect("write note");
    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--adoc", "--out-dir"])
        .arg(temp.path())
        .arg("--into")
        .arg(&note)
        .arg(&input)
        .output()
        .expect("run AsciiDoc profiles");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let standalone =
        fs::read_to_string(temp.path().join("sources.adoc")).expect("read standalone AsciiDoc");
    let embedded = fs::read_to_string(note).expect("read embedded note");
    assert_eq!(
        standalone.matches("\n== Sources\n").count(),
        1,
        "{standalone}"
    );
    assert!(!standalone.contains("\n=== Sources\n"), "{standalone}");
    assert!(!embedded.contains("\n== Sources\n"), "{embedded}");
    assert_eq!(embedded.matches("\n=== Sources\n").count(), 1, "{embedded}");
}

#[test]
fn bare_input_filename_renders_in_the_current_directory() {
    if !pandoc_test_enabled() {
        return;
    }

    let temp = TempDir::new();
    let input = temp.path().join("brief.docx");
    let _bytes = fs::copy(fixture("math-boundary.docx"), &input).expect("copy fixture");
    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .current_dir(temp.path())
        .args(["--tex", "brief.docx"])
        .output()
        .expect("run kalos with a bare input path");

    assert!(
        output.status.success(),
        "kalos failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(temp.path().join("brief.tex").is_file());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "brief.tex");
}

#[test]
fn malformed_note_markers_fail_without_modifying_the_note() {
    if !pandoc_test_enabled() {
        return;
    }

    let temp = TempDir::new();
    let note = temp.path().join("note.adoc");
    let original = format!("== Prompt\n\nKeep this.\n\n{BEGIN}\nold body\n");
    fs::write(&note, &original).expect("write malformed note");
    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--tex", "--out-dir"])
        .arg(temp.path())
        .arg("--into")
        .arg(&note)
        .arg(fixture("math-boundary.docx"))
        .output()
        .expect("run kalos with malformed note");

    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("brief region begins but does not end")
    );
    assert_eq!(fs::read_to_string(note).expect("read note"), original);
}

#[test]
fn malformed_note_blocks_standalone_adoc_publication() {
    if !pandoc_test_enabled() {
        return;
    }

    let temp = TempDir::new();
    let note = temp.path().join("note.adoc");
    let original = format!("== Prompt\n\nKeep this.\n\n{BEGIN}\nold body\n");
    fs::write(&note, &original).expect("write malformed note");
    let output_path = temp.path().join("math-boundary.adoc");
    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--adoc", "--out-dir"])
        .arg(temp.path())
        .arg("--into")
        .arg(&note)
        .arg(fixture("math-boundary.docx"))
        .output()
        .expect("run standalone AsciiDoc with malformed note");

    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("brief region begins but does not end")
    );
    assert_eq!(fs::read_to_string(note).expect("read note"), original);
    assert!(!output_path.exists(), "validation failure must not publish");
}

#[test]
fn into_preserves_outside_crlf_bytes_across_repeated_cli_runs() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let note = temp.path().join("note.adoc");
    let prefix = format!("== Prompt \t\r\nMention {BEGIN} in prose.\r\n\r\n");
    let suffix = format!("\r\n\r\n\t\r\n== Intake\r\nMention {END} in prose. λ  ");
    let original = format!("{prefix}{BEGIN}\r\nold body\r\n{END}{suffix}");
    fs::write(&note, original).expect("write note");
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_kalos"))
            .args(["--adoc", "--out-dir"])
            .arg(temp.path())
            .arg("--into")
            .arg(&note)
            .arg(fixture("math-boundary.docx"))
            .output()
            .expect("run kalos")
    };
    let first = run();
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    let once = fs::read(&note).expect("read note");
    assert!(once.starts_with(prefix.as_bytes()));
    assert!(once.ends_with(suffix.as_bytes()));
    let second = run();
    assert!(
        second.status.success(),
        "{}",
        String::from_utf8_lossy(&second.stderr)
    );
    assert_eq!(fs::read(&note).expect("read repeated note"), once);
}

#[test]
fn brief_marker_collision_blocks_every_target_and_note_publication() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let markdown = temp.path().join("marker.md");
    let docx = temp.path().join("marker.docx");
    fs::write(&markdown, format!("{END}\n")).expect("write marker source");
    let generated = Command::new("pandoc")
        .args(["--from=markdown", "--to=docx", "--output"])
        .arg(&docx)
        .arg(&markdown)
        .output()
        .expect("create DOCX marker fixture");
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );
    #[cfg(unix)]
    let probe_path = engine_probe_path(temp.path());
    #[cfg(unix)]
    let engine_invocation = temp.path().join("engine-invoked");
    for (option, name) in [
        (Some("--tex"), "tex"),
        (None, "pdf"),
        (Some("--adoc"), "adoc"),
        (Some("--html"), "html"),
    ] {
        let directory = temp.path().join(name);
        fs::create_dir(&directory).expect("create output directory");
        let note = directory.join("note.adoc");
        let original = "== Prompt\r\n\r\nKeep this.  \t";
        fs::write(&note, original).expect("write note");
        for extension in ["tex", "pdf", "adoc", "html"] {
            fs::write(
                directory.join(format!("marker.{extension}")),
                format!("prior {extension} output"),
            )
            .expect("write previous output");
        }
        let mut command = Command::new(env!("CARGO_BIN_EXE_kalos"));
        if let Some(option) = option {
            let _ = command.arg(option);
        }
        let _ = command
            .arg("--out-dir")
            .arg(&directory)
            .arg("--into")
            .arg(&note)
            .arg(&docx);
        #[cfg(unix)]
        let _ = command
            .env("PATH", &probe_path)
            .env("KALOS_TEST_ENGINE_PROBE", &engine_invocation)
            .env("KALOS_TEST_PDF", "");
        let output = command.output().expect("run kalos with colliding brief");
        assert!(!output.status.success(), "{name}");
        assert!(
            String::from_utf8_lossy(&output.stderr)
                .contains("converted brief contains a reserved delimiter line. Change that line"),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stdout.is_empty(), "{name}");
        assert_eq!(fs::read(&note).expect("read note"), original.as_bytes());
        for extension in ["tex", "pdf", "adoc", "html"] {
            assert_eq!(
                fs::read_to_string(directory.join(format!("marker.{extension}")))
                    .expect("read existing output"),
                format!("prior {extension} output"),
                "{name}: {extension}"
            );
        }
        #[cfg(unix)]
        assert!(!engine_invocation.exists(), "{name}: engine must not run");
    }
}

#[cfg(unix)]
#[test]
fn successful_tex_and_pdf_publish_source_then_note_then_pdf() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let probe_path = engine_probe_path(temp.path());
    for (option, name) in [(Some("--tex"), "tex"), (None, "pdf")] {
        let directory = temp.path().join(name);
        fs::create_dir(&directory).expect("create output directory");
        let note = directory.join("note.adoc");
        let tex = directory.join("math-boundary.tex");
        let pdf = directory.join("math-boundary.pdf");
        let tex_snapshot = directory.join("engine-source.tex");
        let note_snapshot = directory.join("engine-note.adoc");
        let engine_invocation = directory.join("engine-invoked");
        fs::write(&note, "== Prompt\n\nKeep this.\n").expect("write note");
        fs::write(&tex, "prior tex").expect("write prior LaTeX");
        fs::write(&pdf, "prior pdf").expect("write prior PDF");
        let mut command = Command::new(env!("CARGO_BIN_EXE_kalos"));
        if let Some(option) = option {
            let _ = command.arg(option);
        }
        let output = command
            .arg("--out-dir")
            .arg(&directory)
            .arg("--into")
            .arg(&note)
            .arg(fixture("math-boundary.docx"))
            .env("PATH", &probe_path)
            .env("KALOS_TEST_ENGINE_PROBE", &engine_invocation)
            .env("KALOS_TEST_TEX", &tex)
            .env("KALOS_TEST_NOTE", &note)
            .env("KALOS_TEST_TEX_SNAPSHOT", &tex_snapshot)
            .env("KALOS_TEST_NOTE_SNAPSHOT", &note_snapshot)
            .env("KALOS_TEST_PDF", &pdf)
            .output()
            .expect("run kalos");
        assert!(
            output.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let source = fs::read_to_string(&tex).expect("read published LaTeX");
        let updated_note = fs::read_to_string(&note).expect("read published note");
        assert!(source.contains("\\begin{document}"));
        assert!(updated_note.contains(BEGIN));
        let expected = if option.is_none() {
            assert!(engine_invocation.exists());
            assert_eq!(
                fs::read_to_string(tex_snapshot).expect("engine source"),
                source
            );
            assert_eq!(
                fs::read_to_string(note_snapshot).expect("engine note"),
                updated_note
            );
            assert_eq!(fs::read_to_string(&pdf).expect("read PDF"), "%PDF-test\n");
            format!("{}\n{}\n{}\n", tex.display(), note.display(), pdf.display())
        } else {
            assert!(!engine_invocation.exists());
            assert_eq!(
                fs::read_to_string(&pdf).expect("read prior PDF"),
                "prior pdf"
            );
            format!("{}\n{}\n", tex.display(), note.display())
        };
        assert_eq!(String::from_utf8_lossy(&output.stdout), expected);
    }
}

#[test]
fn prompt_note_cannot_alias_the_latex_output() {
    if !pandoc_test_enabled() {
        return;
    }

    let temp = TempDir::new();
    let input = temp.path().join("brief.docx");
    let _bytes = fs::copy(fixture("math-boundary.docx"), &input).expect("copy fixture");
    let note = temp.path().join("brief.tex");
    let original = "== Prompt\n\nDo not overwrite.\n";
    fs::write(&note, original).expect("write prompt note");

    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--tex", "--out-dir"])
        .arg(temp.path())
        .arg("--into")
        .arg(&note)
        .arg(&input)
        .output()
        .expect("run kalos with conflicting paths");

    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("conflicts with LaTeX output"));
    assert_eq!(fs::read_to_string(note).expect("read note"), original);
}

#[test]
fn prompt_note_cannot_alias_the_adoc_output() {
    if !pandoc_test_enabled() {
        return;
    }

    let temp = TempDir::new();
    let input = temp.path().join("brief.docx");
    let _bytes = fs::copy(fixture("math-boundary.docx"), &input).expect("copy fixture");
    let note = temp.path().join("brief.adoc");
    let original = "== Prompt\n\nDo not overwrite.\n";
    fs::write(&note, original).expect("write prompt note");

    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--adoc", "--out-dir"])
        .arg(temp.path())
        .arg("--into")
        .arg(&note)
        .arg(&input)
        .output()
        .expect("run kalos with conflicting AsciiDoc paths");

    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("conflicts with AsciiDoc output"));
    assert_eq!(fs::read_to_string(note).expect("read note"), original);
}

#[test]
fn prompt_note_cannot_alias_the_html_output() {
    if !pandoc_test_enabled() {
        return;
    }

    let temp = TempDir::new();
    let input = temp.path().join("brief.docx");
    let _bytes = fs::copy(fixture("math-boundary.docx"), &input).expect("copy fixture");
    let note = temp.path().join("brief.html");
    let original = "== Prompt\n\nDo not overwrite.\n";
    fs::write(&note, original).expect("write prompt note");

    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--html", "--out-dir"])
        .arg(temp.path())
        .arg("--into")
        .arg(&note)
        .arg(&input)
        .output()
        .expect("run kalos with conflicting HTML paths");

    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("conflicts with HTML output"));
    assert_eq!(fs::read_to_string(note).expect("read note"), original);
}

#[test]
fn missing_prompt_note_fails_before_writing_output() {
    if !pandoc_test_enabled() {
        return;
    }

    let temp = TempDir::new();
    let input = temp.path().join("brief.docx");
    let _bytes = fs::copy(fixture("math-boundary.docx"), &input).expect("copy fixture");
    let note = temp.path().join("missing.adoc");
    let tex = temp.path().join("brief.tex");

    let output = Command::new(env!("CARGO_BIN_EXE_kalos"))
        .args(["--tex", "--out-dir"])
        .arg(temp.path())
        .arg("--into")
        .arg(&note)
        .arg(&input)
        .output()
        .expect("run kalos with a missing note");

    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("no such note"));
    assert!(!tex.exists(), "preflight failure must not publish LaTeX");
}

#[test]
fn typst_conversion_needs_no_external_tools_and_is_idempotent() {
    let temp = TempDir::new();
    let input = temp.path().join("design.v1.typ");
    fs::write(&input, include_str!("fixtures/typst-profile.typ")).expect("input");
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_kalos"))
            .env("PATH", "")
            .arg(&input)
            .output()
            .expect("run kalos")
    };
    let first = run();
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    let path = input.with_extension("tex");
    let once = fs::read(&path).expect("LaTeX output");
    assert!(run().status.success());
    assert_eq!(fs::read(&path).expect("second output"), once);
    assert!(!input.with_extension("pdf").exists());
}

#[test]
fn typst_failures_preserve_existing_output() {
    let temp = TempDir::new();
    let input = temp.path().join("document.typ");
    let output = input.with_extension("tex");
    fs::write(&output, "prior output").expect("output");
    for source in [
        b"#include \"secret.typ\"".as_slice(),
        b"$unclosed",
        b"\xff",
        &vec![b'x'; kalos::typst::MAX_SOURCE_BYTES + 1],
    ] {
        fs::write(&input, source).expect("input");
        let run = Command::new(env!("CARGO_BIN_EXE_kalos"))
            .arg(&input)
            .output()
            .expect("run");
        assert!(!run.status.success());
        assert_eq!(run.stdout, [] as [u8; 0]);
        assert_eq!(
            fs::read_to_string(&output).expect("preserved output"),
            "prior output"
        );
    }
    fs::write(&input, "valid").expect("valid input");
    for option in ["--adoc", "--html", "--dollars", "--into", "--columns"] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_kalos"));
        let _ = command.arg(option);
        if option == "--into" {
            let _ = command.arg("note.adoc");
        }
        if option == "--columns" {
            let _ = command.arg("80");
        }
        assert!(!command.arg(&input).output().expect("run").status.success());
        assert_eq!(
            fs::read_to_string(&output).expect("preserved output"),
            "prior output"
        );
    }
}
