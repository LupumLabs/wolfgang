//! Relayed research briefs to reviewable `AsciiDoc` or LaTeX, standalone HTML,
//! and a readable PDF.
//!
//! Typst source uses the closed authoring profile in [`typst`] and emits
//! standalone LaTeX without external tools or code evaluation.
//!
//! A brief arrives as a `.docx` produced by a chat exporter. That file carries
//! OMML mathematics and citation relationships that a plain-text transcription
//! silently loses. Kalos preserves those structures through a three-stage
//! pipeline:
//!
//! 1. `pandoc` converts the docx to standalone LaTeX.
//! 2. Kalos applies the house preamble and source transformations.
//! 3. A Unicode-capable TeX engine renders the PDF.
//!
//! Standalone `AsciiDoc` and Rust-rendered HTML are separate terminal targets
//! and do not enter the LaTeX pipeline.
//!
//! # Examples
//!
//! Elaborate a closed-profile Typst document into standalone LaTeX:
//!
//! ```
//! let tex = kalos::typst::to_latex("= Brief\n\nFor $forall x in A$, $x_1^2 >= 0$.")?;
//! assert!(tex.contains("\\section*{Brief}"));
//! assert!(tex.contains("\\forall "));
//! assert!(tex.contains("\\in "));
//! assert!(tex.ends_with("\n\\end{document}\n"));
//! # Ok::<(), kalos::typst::Error>(())
//! ```
//!
//! Rewrite Pandoc math delimiters to `$...$` / `$$...$$` while preserving
//! escaped line breaks and escaped closing delimiters:
//!
//! ```
//! assert_eq!(
//!     kalos::to_dollar_delims(r"\[a \\] b\] and \(c_i\)"),
//!     r"$$a \\] b$$ and $c_i$"
//! );
//! ```
//!
//! Splice a converted brief into an existing prompt note idempotently:
//!
//! ```
//! let note = "= Prompt\n\nQuestion text.\n";
//! let updated = kalos::splice_brief(note, "Answer body.\n")?;
//! assert!(updated.contains(kalos::BEGIN));
//! assert!(updated.contains("Answer body."));
//! assert_eq!(kalos::splice_brief(&updated, "Answer body.\n")?, updated);
//! # Ok::<(), kalos::SpliceError>(())
//! ```

mod asciidoc;
mod engine;
pub mod glyphs;
mod job;
mod latex;
pub mod typst;

pub use asciidoc::{
    ASCIIDOC_FILTER, AsciiDocProfile, BEGIN, BRIEF_HEADING, END, SpliceError, asciidoc_args,
    splice_brief, tidy_asciidoc,
};
pub use engine::{ENGINES, engine_args, missing_engine_help, missing_glyphs, out_dir_for};
pub use job::{
    InputDocument, InputDocumentError, Job, MathDelims, Target, WrapColumn, ZeroWrapColumn,
};
pub use latex::{
    GRADE_THRESHOLD, HOUSE_HEADER, RESIDUE, glyph_map, infer_grades, promote_claims,
    prose_unicode_header, to_dollar_delims,
};
