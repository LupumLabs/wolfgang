# kalos

[![crates.io](https://img.shields.io/crates/v/kalos.svg)](https://crates.io/crates/kalos)
[![docs.rs](https://docs.rs/kalos/badge.svg)](https://docs.rs/kalos)

Kalos is a document conversion, file-display, media-analysis, and shader toolkit
used across the **Marcellus** editor (`almanaculum`) and the **Lupum** platform
([lupum.io](https://lupum.io/)).
[`kalos-display`](https://github.com/LupumLabs/wolfgang/blob/main/kalos/crates/kalos-display/README.md)
([crates.io](https://crates.io/crates/kalos-display)) provides bounded rasters,
source-borrowing crops, eight trusted WGSL optical shader modes, an offline GPU
comparison gallery, dependency-free **MP4 (ISO BMFF) video container and track
inspection** (`Format::Mp4`, `Medium::Video`, `inspect_mp4`), a clockless
`Timeline`, bounded canvas checkpoints, exact integer linear-light downscaling,
in-house dependency-free GIF decoding (`gif`), APNG decoding via the optional
`png` dependency (`apng`) behind `Animation`, `wasm32-unknown-unknown` support
for every feature except `gpu`, and optional `#[cfg(kani)]` symbolic proof
harnesses over the core invariants. Its default build is dependency-free;
animation, image decoding, and GPU execution are opt-in features. Alma/Marcellus
finder plugin integration is recorded in
[DISPLAY_PROGRESS.adoc](https://github.com/LupumLabs/wolfgang/blob/main/kalos/DISPLAY_PROGRESS.adoc).

> **Standalone Use & Dependencies (`std`, `#![forbid(unsafe_code)]`, `AGPL-3.0-only`):**
> Use `kalos` standalone via `cargo add kalos@0.1.2` (or `cargo install kalos`) to render research briefs into AsciiDoc, HTML, LaTeX, and PDF.
> Zero sibling crate dependencies (uses only `asciidoc-html5` and `typst-syntax`; optional external `pandoc`/`pdflatex` tools are invoked only when rendering PDF or DOCX outputs).

## Platform Integration (Marcellus and Lupum)

- **Marcellus editor (`kalos-display` plugin)**: Registers the host-owned
  `finder.preview_image` capability with bounded JPEG/PNG decoding and the eight
  embedded WGSL filter modes (GIF and APNG `Animation` decoding are available as
  optional `kalos-display` library features).
- **Lupum hosted console and API ([lupum.io/console](https://lupum.io/console/))**:
  Exposes live **Document, Image, PDF, and MP4 Video Analysis** endpoints
  (`/api/v1/kalos/analyze/document`, `/api/v1/kalos/analyze/media`) with optional
  archival into Lupum's Plethos + Cloudflare R2 object store. Because `kalos` is
  licensed `AGPL-3.0-only`, the `MIT OR Apache-2.0` Lupum gateway implements a
  clean-room protocol-compatible analyzer rather than linking this crate
  directly; any future direct `lupum` module integration remains behind an
  opt-in boundary that respects that license separation.

## Document Conversion (DOCX and Typst)

Relayed research briefs to reviewable AsciiDoc or LaTeX, standalone HTML, and a
readable PDF.

A brief arrives as a `.docx` from a chat exporter. That file carries more
than a copy-paste of it does. The mathematics is OMML, which plain text
cannot render, and every citation marker carries its target in the
relationship part. Converting the file keeps both. Transcribing a pasted
copy loses both, and the loss is silent.

```
kalos brief.docx            # brief.tex and brief.pdf, beside the input
kalos --adoc brief.docx     # standalone brief.adoc; no TeX toolchain
kalos --html brief.docx     # standalone brief.html, rendered in Rust
kalos --tex brief.docx      # LaTeX only; no TeX engine needed
kalos --dollars brief.docx  # $inline$ and $$display$$
kalos -o out/ brief.docx
kalos --into prompt.adoc brief.docx   # also file it in the prompt note
```

## Typst to LaTeX

Typst (`.typ`) is the preferred source for new documentation. Kalos now
elaborates a documented authoring subset into standalone, opinionated LaTeX:

```sh
kalos document.typ
kalos --tex -o build/ document.typ
```

This path needs no external tools. It supports prose, headings, emphasis,
lists, literal code, and a math subset with 92 validated named math symbols and
upright operators, and rejects unsupported syntax with UTF-8 byte ranges before
publishing output. A conservative, mode-independent 512-unit pre-parse scan
bounds `/`, `!`, `^`, and `_` characters, peak `(` nesting depth, contiguous
dotted identifier chains, and the suffix after any `#` (by punctuation plus
`and`, `or`, `not`, and `in`); prose containing excessive counts of those
characters or text following a `#` can also be rejected. It does not evaluate
programs or load packages. Compile the resulting `.tex` with a Unicode TeX
engine when a PDF is needed. Building Kalos requires Rust 1.92 or newer.

The exact profile, limits, decisions, and roadmap toward full support live in
[TYPST_PROGRESS.typ](https://github.com/LupumLabs/wolfgang/blob/main/kalos/TYPST_PROGRESS.typ).
Existing DOCX commands remain unchanged. The evidence boundary and preservation
roadmap are in
[TYPST_CORRECTNESS.typ](https://github.com/LupumLabs/wolfgang/blob/main/kalos/TYPST_CORRECTNESS.typ).
CI compiles the profile fixture with XeLaTeX and checks extracted PDF content.
Run those external-tool tests with:

```sh
KALOS_TEX_TEST_ENGINE=xelatex cargo test -p kalos --test conversion_pipeline typst_compile:: -- --ignored
```

This requires XeLaTeX, Latin Modern fonts, and `pdftotext`. Set the engine to
`tectonic` to use an already populated offline Tectonic cache instead.

## Filing a brief with its prompt

`--into <note.adoc>` converts the brief to house AsciiDoc and splices it
into an existing prompt note, so the question as sent and the answer as
received live in one working record.

The spliced region is delimited by comments:

```
// kalos:begin -- regenerated by `kalos --into`; edits here are lost
== Brief (converted from the relayed docx by kalos)
...
// kalos:end
```

The first run preserves the whole note and adds the missing blank separation.
Subsequent runs replace the bytes from the start of the begin marker through
the text of the end marker. The original line ending after `// kalos:end`,
any blank lines, and your intake notes or verdicts all survive byte-for-byte.
Running twice with the same brief produces identical bytes.

Only an exact delimiter on its own line establishes ownership. LF, CRLF, and
end of file terminate a delimiter line. Inline mentions are ordinary text.
Kalos rejects incomplete, reversed, or duplicate markers. If an initial note
ends in a delimiter followed by a bare carriage return, fix its line ending
before appending.

Both delimiter lines are reserved inside converted briefs, including literal
blocks. Kalos checks the body after trimming its trailing whitespace and
refuses a collision before publishing. Edit the colliding line in the source
before using `--into`.

The AsciiDoc path renders a small, explicit subset of mathematics as readable
plain text. Any structural or unknown LaTeX command remains a native Pandoc
`Math` node and is emitted as lossless `latexmath`; commands are never stripped
to their alphabetic names. Literal `$...$` text in a DOCX is not native math.
Kalos leaves Pandoc's AsciiDoc escapes intact across the converted body and
emits one warning, so the source can be repaired without silent normalization.
DOCX code paragraphs represented as invisible list items are reattached to the
preceding item, and redundant top-level decimal-list styles are omitted.
Top-level sibling lists are separated explicitly. Adjacent sibling lists in a
nested block container fail conversion because AsciiDoc cannot represent that
Pandoc tree safely without fragile continuations or non-nestable delimiters.
Zero-width separators inserted after DOCX math are removed, and readable math
is escaped as text so AsciiDoc-looking formulas remain literal when rendered.
Inline TeX containing AsciiDoc's closing `]` delimiter is lifted to a
`latexmath` block from paragraph and list-item bodies. Other inline-only AST
containers, including formatting, headings, and definition terms, cannot hold
that block; conversion fails explicitly instead of emitting ambiguous AsciiDoc.
Generated `Sources` content is a normal heading, paragraph, and list in the
Pandoc document rather than raw AsciiDoc. Kalos removes only exact
`utm_source` query fields, retaining other fields, their order, and fragments.
Source targets containing ASCII controls fail conversion; all others go through
the writer's escaping and Asciidoctor's normal autolink handling.

Delimiters rather than heading-scanning because a brief carries its own
headings: an earlier version ended the section at the first of them and
appended a second copy on every run.

## What it does

Two external stages with a house step between them.

1. **pandoc** reads the docx and writes standalone LaTeX. Its docx reader
   turns OMML into real LaTeX, so `\boxed{}`, `\mathbb{N}` and
   `\begin{aligned}` survive as themselves rather than being flattened.
   `--standalone` is load-bearing: pandoc's template branches on the
   engine and pulls `amsmath`, `amssymb` and `unicode-math`, so nothing
   here has to re-derive what pandoc knows its own output needs.
2. **kalos** injects the house preamble, promotes claim markers to
   `\claim`, and optionally rewrites the math delimiters.
3. **A TeX engine** renders the PDF.

Stage 1's output is the review artifact and stage 3's is the reading
artifact. Both come from one source, so they cannot disagree.

`--adoc` and `--html` are separate terminal targets. Both promote the brief's
first level-one heading to the document title and keep generated sources at
section level one. The HTML target renders that house AsciiDoc in Rust under
Asciidoctor-compatible secure mode, so document directives cannot read local
files. Its Asciidoctor stylesheet is embedded and webfonts are disabled, so the
published HTML does not depend on a companion stylesheet. `--into` retains its
embedded profile beneath the owned `== Brief` section; it can be combined with
any terminal target.

## Requirements

`pandoc` for DOCX conversion; a Unicode-capable TeX engine for the PDF. HTML
rendering has no additional runtime dependency.

```
brew install pandoc
brew install tectonic
```

`tectonic` is preferred: one binary, no TeX distribution, and it fetches
only the packages a document actually asks for. `xelatex` and `lualatex`
are accepted if a distribution is already installed.

**Not `pdflatex`.** Briefs carry Unicode in the prose, including `λ-amor`, `→`,
and `∀`, and pandoc's template only reaches for `unicode-math` on the
Unicode engines. On pdfTeX the same document fails on characters that
are not mathematics and cannot be moved into it.

## Why the math delimiters are a flag

Pandoc emits `\(inline\)` and `\[display\]`. Those are the robust forms:
unambiguous, safe to nest in macro arguments, and LaTeX can report a
missing close brace against them. `$…$` is the notation most people read
fastest, and a brief is read far more often than it is compiled, so
`--dollars` exists. The rewrite counts the backslash run before both opening
and closing delimiters, so a `\\[6pt]` line break is not mistaken for a display
open and an escaped `\\]` or `\\)` inside a formula does not split it.

## Two things that are inferred, not configured

**Claim grades.** A brief opens paragraphs with a bracketed epistemic
grade. Which strings are grades is inferred from the document: a grade is
a vocabulary, so it recurs (RQ51: 47 x LOCAL DEDUCTION, 17 x SOURCE
THEOREM, 11 x FORMAL-DEVELOPMENT ARTIFACT), while an aside like `[sic]`
appears once. Anything crossing `GRADE_THRESHOLD` is promoted. No
vocabulary is hardcoded, so a brief may invent a grade and it still works.

**The glyph map.** Latin Modern has no Greek and no subscript digits, in
text or monospace, and a missing glyph is dropped silently. `src/glyphs.rs`
is GENERATED from `unicode-math-table.tex`, which upstream maintains:

```
kalos --regen-glyphs .../unicode-math-table.tex > src/glyphs.rs
```

That covers 901 characters. `RESIDUE` in `src/latex/preamble.rs` holds the 20
upstream does not name: all 10 subscript digits (`₀`..`₉`) and all 10
superscript digits (`⁰`..`⁹`), which unicode-math treats as font-mapped rather
than as named symbols. Add to it only after the engine has actually reported a
character missing; the safety net is that the engine's own log is parsed after
every render, so nothing is lost quietly even when the map is incomplete.

## Design

Pandoc owns DOCX decoding and the TeX engine owns PDF layout. Kalos owns the
typed job, the contract between those tools, house transformations, atomic
publication, and bounded diagnostics. The HTML terminal target uses the pinned
`asciidoc-html5` Rust renderer; its parser tracks Asciidoctor 2.0.26 behavior
and runs in secure mode.

No build script, ever. The rule marcellus carries applies for the same reason.

## License

AGPL-3.0-only.
