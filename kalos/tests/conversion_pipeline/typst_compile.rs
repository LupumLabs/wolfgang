use std::fs::{self, File};
use std::io::Read as _;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use super::support::TempDir;

const DEADLINE: Duration = Duration::from_secs(60);
const MAX_LOG_BYTES: u64 = 2 * 1024 * 1024;

#[derive(Clone, Copy)]
enum Engine {
    XeLatex,
    Tectonic,
}

impl Engine {
    fn selected() -> Self {
        match std::env::var("KALOS_TEX_TEST_ENGINE").as_deref() {
            Ok("xelatex") | Err(std::env::VarError::NotPresent) => Self::XeLatex,
            Ok("tectonic") => Self::Tectonic,
            value => panic!("KALOS_TEX_TEST_ENGINE must be xelatex or tectonic, got {value:?}"),
        }
    }

    fn command(self) -> Command {
        match self {
            Self::XeLatex => {
                let mut command = Command::new("xelatex");
                let _ = command.args([
                    "-no-shell-escape",
                    "-halt-on-error",
                    "-interaction=nonstopmode",
                    "document.tex",
                ]);
                command
            }
            Self::Tectonic => {
                let mut command = Command::new("tectonic");
                let _ = command.args([
                    "--untrusted",
                    "--only-cached",
                    "--keep-logs",
                    "document.tex",
                ]);
                command
            }
        }
    }
}

fn read_bounded(path: &Path) -> String {
    let mut bytes = Vec::new();
    let _ = File::open(path)
        .expect("open tool output")
        .take(MAX_LOG_BYTES + 1)
        .read_to_end(&mut bytes)
        .expect("read tool output");
    assert!(
        bytes.len() as u64 <= MAX_LOG_BYTES,
        "oversized tool output: {}",
        path.display()
    );
    String::from_utf8_lossy(&bytes).into_owned()
}

fn run(command: &mut Command, directory: &Path) -> String {
    let output_path = directory.join("tool-output.txt");
    let output = File::create(&output_path).expect("create tool output");
    let mut child = command
        .current_dir(directory)
        .stdin(Stdio::null())
        .stdout(output.try_clone().expect("clone output handle"))
        .stderr(output)
        .spawn()
        .unwrap_or_else(|error| panic!("start {command:?}: {error}"));
    let start = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let log = read_bounded(&output_path);
                assert!(status.success(), "{command:?} failed ({status}):\n{log}");
                return log;
            }
            Ok(None) if start.elapsed() < DEADLINE => {
                std::thread::sleep(Duration::from_millis(20));
            }
            result => {
                let _ = child.kill();
                let _ = child.wait();
                panic!(
                    "{command:?} exceeded its deadline or could not be observed: {result:?}\n{}",
                    read_bounded(&output_path)
                );
            }
        }
    }
}

fn compile(directory: &Path) -> String {
    let output = run(&mut Engine::selected().command(), directory);
    let log = read_bounded(&directory.join("document.log"));
    format!("{output}\n{log}")
}

fn has_missing_glyphs(log: &str) -> bool {
    log.contains("Missing character:") || log.contains("could not represent character")
}

#[test]
#[ignore = "requires a Unicode TeX engine and pdftotext; mandatory in the CI TeX step"]
fn generated_profile_compiles_and_preserves_visible_content() {
    let directory = TempDir::new();
    let input = directory.path().join("document.typ");
    fs::write(&input, include_str!("../fixtures/typst-profile.typ")).expect("write source");
    let _ = run(
        Command::new(env!("CARGO_BIN_EXE_kalos")).arg(&input),
        directory.path(),
    );
    let log = compile(directory.path());
    assert!(
        !has_missing_glyphs(&log),
        "generated document lost glyphs:\n{log}"
    );

    let pdf = fs::read(directory.path().join("document.pdf")).expect("generated PDF");
    assert!(pdf.starts_with(b"%PDF-"), "engine did not publish a PDF");
    let _ = run(
        Command::new("pdftotext").args(["-layout", "document.pdf", "document.txt"]),
        directory.path(),
    );
    let text = read_bounded(&directory.path().join("document.txt"));
    let normalized = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut remaining = normalized.as_str();
    for expected in [
        "A reproducible brief",
        "Kalos preserves",
        r"\input{not-a-file}",
        "^^41 # $ % & _",
        "Structure",
        "First item",
        "Nested item",
        "Second item",
        "3. An explicit starting number.",
        "4. Its successor.",
        "fn main()",
        r"\end{document}",
        "Mathematics",
        "An inline fraction",
    ] {
        let (_, rest) = remaining.split_once(expected).unwrap_or_else(|| {
            panic!("missing or reordered {expected:?} in extracted PDF:\n{text}")
        });
        remaining = rest;
    }
    for glyph in ['λ', '→', '√', '⏞'] {
        assert!(
            text.contains(glyph),
            "missing visible glyph {glyph:?}:\n{text}"
        );
    }
}

#[test]
#[ignore = "requires a Unicode TeX engine; mandatory in the CI TeX step"]
fn compilation_check_detects_silent_glyph_loss() {
    let directory = TempDir::new();
    let latex = kalos::typst::to_latex("Missing-glyph sentinel: \u{10ffff}.")
        .expect("syntactically supported text");
    fs::write(directory.path().join("document.tex"), latex).expect("write source");
    let log = compile(directory.path());
    assert!(
        has_missing_glyphs(&log),
        "engine must diagnose the unassigned glyph:\n{log}"
    );
}

#[test]
#[ignore = "requires a Unicode TeX engine; mandatory in the CI TeX step"]
fn expanded_math_symbol_registry_compiles_without_glyph_loss() {
    let directory = TempDir::new();
    let source = "\
= Expanded symbol registry\n\n\
$ alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma tau upsilon phi chi psi omega $\n\n\
$ Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega $\n\n\
$ infinity oo partial nabla forall exists in subset supset union inter without emptyset times div approx equiv prop perp parallel divides and or not $\n\n\
$ sum_(i=1)^n product_(j=1)^m integral_0^oo sin x cos x tan x sec x csc x cot x arcsin x arccos x arctan x sinh x cosh x tanh x $\n\n\
$ exp x log x ln x lg x lim_(x -> 0) liminf_(n -> oo) limsup_(n -> oo) sup_x inf_x max_x min_x det A deg p dim V gcd hom ker arg Pr $\n";
    let latex = kalos::typst::to_latex(source).expect("registry source is valid");
    fs::write(directory.path().join("document.tex"), latex).expect("write source");
    let log = compile(directory.path());
    assert!(
        !has_missing_glyphs(&log),
        "expanded symbol registry lost glyphs:\n{log}"
    );
    let pdf = fs::read(directory.path().join("document.pdf")).expect("generated PDF");
    assert!(pdf.starts_with(b"%PDF-"), "engine did not publish a PDF");
}
