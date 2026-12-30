use std::ffi::OsString;
use std::path::Path;

use crate::WrapColumn;

/// Document context for generated `AsciiDoc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsciiDocProfile {
    /// A complete document whose first level-one heading becomes its title.
    Standalone,
    /// A body nested below Kalos's owned brief section.
    Embedded,
}

/// Pandoc Lua filter for house-style `AsciiDoc`.
pub const ASCIIDOC_FILTER: &str = concat!(
    include_str!("structure.lua"),
    include_str!("profile.lua"),
    include_str!("sources.lua"),
    include_str!("../house_math/renderer.lua"),
    include_str!("../house_math/blocks.lua"),
    include_str!("../house_math/observations.lua"),
    include_str!("../house_math/filter.lua"),
);

/// The pandoc invocation that produces house-style `AsciiDoc`.
#[must_use]
pub fn asciidoc_args(
    input: &Path,
    filter: &Path,
    columns: WrapColumn,
    profile: AsciiDocProfile,
) -> Vec<OsString> {
    let mut args = vec![
        "--from=docx".into(),
        "--to=asciidoc".into(),
        "--wrap=auto".into(),
        format!("--columns={}", columns.get()).into(),
    ];
    match profile {
        AsciiDocProfile::Standalone => {
            args.push("--standalone".into());
            args.push("--metadata=kalos-asciidoc-profile:standalone".into());
        }
        AsciiDocProfile::Embedded => {
            args.push("--metadata=kalos-asciidoc-profile:embedded".into());
        }
    }
    let mut filter_arg = OsString::from("--lua-filter=");
    filter_arg.push(filter.as_os_str());
    args.push(filter_arg);
    args.push("--".into());
    args.push(input.as_os_str().to_owned());
    args
}

/// Remove Pandoc's redundant guard for paragraphs beginning with `[`.
#[must_use]
pub fn tidy_asciidoc(body: &str) -> String {
    body.lines()
        .map(|line| line.strip_prefix("{empty}").unwrap_or(line))
        .collect::<Vec<_>>()
        .join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tidying_only_removes_a_leading_empty_guard() {
        let source = "{empty}[SOURCE THEOREM] a\nmid {empty} kept";
        assert_eq!(
            tidy_asciidoc(source),
            "[SOURCE THEOREM] a\nmid {empty} kept"
        );
        assert_eq!(
            tidy_asciidoc("`failedAt++_++j` is one"),
            "`failedAt++_++j` is one"
        );
    }

    #[test]
    fn currency_and_literal_math_are_untouched() {
        let source = "Budget $5.\ncode++_++id\nformula $ x++_++i $";
        assert_eq!(tidy_asciidoc(source), source);
    }

    #[test]
    fn embedded_arguments_preserve_note_heading_nesting() {
        let args = asciidoc_args(
            Path::new("b.docx"),
            Path::new("/tmp/f.lua"),
            WrapColumn::try_from(70).expect("nonzero columns"),
            AsciiDocProfile::Embedded,
        );
        assert!(args.contains(&OsString::from("--columns=70")));
        assert!(args.contains(&OsString::from(
            "--metadata=kalos-asciidoc-profile:embedded"
        )));
        assert!(!args.contains(&OsString::from("--standalone")));
        assert!(!args.iter().any(|arg| {
            arg.to_string_lossy()
                .starts_with("--shift-heading-level-by=")
        }));
    }

    #[test]
    fn standalone_arguments_promote_the_document_title() {
        let args = asciidoc_args(
            Path::new("b.docx"),
            Path::new("/tmp/f.lua"),
            WrapColumn::try_from(70).expect("nonzero columns"),
            AsciiDocProfile::Standalone,
        );
        assert!(args.contains(&OsString::from("--to=asciidoc")));
        assert!(args.contains(&OsString::from("--standalone")));
        assert!(args.contains(&OsString::from(
            "--metadata=kalos-asciidoc-profile:standalone"
        )));
        assert!(!args.iter().any(|arg| {
            arg.to_string_lossy()
                .starts_with("--shift-heading-level-by=")
        }));
        assert!(
            args.iter()
                .any(|arg| arg.to_string_lossy().starts_with("--lua-filter="))
        );
    }

    #[test]
    fn leading_dash_asciidoc_input_is_passed_after_end_of_options() {
        let args = asciidoc_args(
            Path::new("--lua-filter=evil.docx"),
            Path::new("/tmp/f.lua"),
            WrapColumn::default(),
            AsciiDocProfile::Standalone,
        );
        let sep = args
            .iter()
            .position(|arg| arg == "--")
            .expect("pandoc args must include -- before positional input");
        assert_eq!(
            &args[sep + 1..],
            &[OsString::from("--lua-filter=evil.docx")]
        );
        assert!(
            !args[..sep].contains(&OsString::from("--lua-filter=evil.docx")),
            "input path must never appear before --: {args:?}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn conversion_arguments_preserve_non_unicode_paths() {
        use std::os::unix::ffi::{OsStrExt as _, OsStringExt as _};

        let input = OsString::from_vec(b"briefs-\xFF/input.docx".to_vec());
        let path = std::path::PathBuf::from(input.clone());
        let args = asciidoc_args(
            &path,
            Path::new("/tmp/f.lua"),
            WrapColumn::default(),
            AsciiDocProfile::Standalone,
        );
        assert!(
            args.iter()
                .any(|argument| argument.as_os_str().as_bytes() == input.as_os_str().as_bytes())
        );
    }
}
