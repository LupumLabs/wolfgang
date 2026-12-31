use std::ffi::OsString;
use std::path::{Path, PathBuf};

/// Accepted Unicode-capable TeX engines, in preference order.
pub const ENGINES: [&str; 3] = ["tectonic", "xelatex", "lualatex"];

/// Characters the TeX engine reported it could not set.
#[must_use]
pub fn missing_glyphs(engine_output: &str) -> Vec<char> {
    let mut found: Vec<char> = engine_output
        .lines()
        .filter_map(|line| {
            let at = line.find("could not represent character")?;
            let rest = &line[at..];
            let open = rest.find('"')? + 1;
            rest[open..].chars().next()
        })
        .collect();
    found.sort_unstable();
    found.dedup();
    found
}

/// The output directory accepted by the TeX engine.
#[must_use]
pub fn out_dir_for(tex: &Path) -> PathBuf {
    match tex.parent() {
        Some(dir) if !dir.as_os_str().is_empty() => dir.to_path_buf(),
        _ => PathBuf::from("."),
    }
}

/// Normalize relative leading-`-` paths so TeX engines never parse them as flags.
fn safe_tex_input(tex: &Path) -> OsString {
    let raw = tex.as_os_str();
    if tex.is_relative() && raw.as_encoded_bytes().starts_with(b"-") {
        let mut prefixed = OsString::from("./");
        prefixed.push(raw);
        prefixed
    } else {
        raw.to_owned()
    }
}

/// The engine invocation for stage 3.
#[must_use]
pub fn engine_args(engine: &str, tex: &Path, out_dir: &Path) -> Vec<OsString> {
    if engine == "tectonic" {
        let mut output_directory = OsString::from("--outdir=");
        output_directory.push(out_dir.as_os_str());
        return vec![output_directory, "--".into(), tex.as_os_str().to_owned()];
    }
    let mut output_directory = OsString::from("-output-directory=");
    output_directory.push(out_dir.as_os_str());
    vec![
        "-no-shell-escape".into(),
        "-interaction=nonstopmode".into(),
        "-halt-on-error".into(),
        output_directory,
        safe_tex_input(tex),
    ]
}

/// Guidance shown when no accepted engine is on `PATH`.
#[must_use]
pub fn missing_engine_help() -> String {
    format!(
        "no TeX engine found on PATH (looked for: {})\n\
         \n\
         install one:\n    brew install tectonic\n\
         \n\
         or take the LaTeX source alone, which needs no engine:\n    kalos --tex <brief.docx>",
        ENGINES.join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn engine_log_is_the_source_of_dropped_glyphs() {
        let log = "warning: could not represent character \"ν\" (0x3bd) in font\n\
                   warning: could not represent character \"₂\" (0x2082) in font\n\
                   warning: Overfull \\hbox (11pt too wide)";
        assert_eq!(missing_glyphs(log), vec!['ν', '₂']);
        assert_eq!(
            missing_glyphs("note: writing output\nnote: done"),
            Vec::<char>::new()
        );
    }

    #[test]
    fn tectonic_and_latex_engines_take_different_flags() {
        let tex = Path::new("/tmp/a.tex");
        let dir = Path::new("/tmp");
        assert!(
            engine_args("tectonic", tex, dir)
                .iter()
                .any(|arg| arg.to_string_lossy().starts_with("--outdir="))
        );
        assert!(
            engine_args("xelatex", tex, dir)
                .iter()
                .any(|arg| arg.to_string_lossy().starts_with("-output-directory="))
        );
    }

    #[test]
    fn engines_guard_leading_dash_inputs_and_disable_shell_escape() {
        let tex = Path::new("-shell-escape.tex");
        let dir = Path::new("-out");

        let tectonic = engine_args("tectonic", tex, dir);
        let sep = tectonic
            .iter()
            .position(|arg| arg == "--")
            .expect("tectonic args must include -- before positional input");
        assert_eq!(&tectonic[sep + 1..], &[OsString::from("-shell-escape.tex")]);
        assert!(tectonic[..sep].contains(&OsString::from("--outdir=-out")));

        for engine in ["xelatex", "lualatex"] {
            let args = engine_args(engine, tex, dir);
            assert!(
                args.contains(&OsString::from("-no-shell-escape")),
                "{engine} must pass -no-shell-escape: {args:?}"
            );
            assert_eq!(
                args.last(),
                Some(&OsString::from("./-shell-escape.tex")),
                "{engine} must prefix relative leading-dash tex path: {args:?}"
            );
        }
    }

    #[test]
    fn output_directory_is_never_empty() {
        assert_eq!(out_dir_for(Path::new("brief.tex")), Path::new("."));
        assert_eq!(
            out_dir_for(Path::new("/briefs/rq49.tex")),
            Path::new("/briefs")
        );
    }

    #[cfg(unix)]
    #[test]
    fn engine_arguments_preserve_non_unicode_paths() {
        use std::os::unix::ffi::{OsStrExt as _, OsStringExt as _};

        let tex = OsString::from_vec(b"/tmp/brief-\xFF.tex".to_vec());
        let path = PathBuf::from(tex.clone());
        let args = engine_args("tectonic", &path, Path::new("/tmp"));
        assert!(
            args.iter()
                .any(|argument| argument.as_os_str().as_bytes() == tex.as_os_str().as_bytes())
        );
    }

    #[test]
    fn engine_list_excludes_pdflatex() {
        assert!(!ENGINES.contains(&"pdflatex"));
    }
}
