pub const USAGE: &str = "\
kalos -- relayed research briefs to AsciiDoc, HTML, LaTeX, and PDF

usage:
    kalos [options] <brief.docx>
    kalos [-o <dir>] [--tex] <document.typ>

Typst input emits standalone LaTeX from the documented Kalos subset.
It requires no external tools and rejects unsupported syntax.

options:
    -o, --out-dir <dir>   write beside the input unless given
        --adoc            emit a standalone AsciiDoc document only
        --html            render standalone HTML in Rust from house AsciiDoc
        --tex             stop at LaTeX; no TeX engine needed
        --dollars         emit $inline$ and $$display$$ instead of
                          pandoc's \\(inline\\) and \\[display\\]
        --into <note.adoc>
                          also splice the brief into an existing prompt
                          note as AsciiDoc; re-running replaces it
        --columns <n>     nonzero hard-wrap column (default 80)
    -h, --help

DOCX input requires pandoc; PDF output additionally requires one of:
";
