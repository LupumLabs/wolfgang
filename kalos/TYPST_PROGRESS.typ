= Typst to LaTeX progress

Typst is the preferred source format for new Kalos documentation. Full Typst
support is the long-term direction. This milestone provides a closed authoring
subset; unsupported syntax is an error, never silently omitted or executed.
Existing DOCX, AsciiDoc, HTML, and PDF contracts remain available.

== 2026-09-22: Native source elaboration

*Invariants*

- Parsing has no evaluation, package, filesystem, network, or process capability.
- Every accepted document produces complete standalone LaTeX deterministically.
- Syntax, unsupported content, and resource failures return typed errors with
  UTF-8 byte ranges. No partial source is returned or published.
- Source text and raw code cannot introduce executable TeX commands.
- The file reader accepts at most 256 KiB of UTF-8. Kalos accepts at most 64
  syntax-tree levels and four nested lists. The upstream parser also bounds
  recursion before Kalos validates the resulting tree. A mode-independent
  pre-parse budget of 512 units bounds iterative left-associated trees without
  shadow-parsing Typst modes: total `/`, `!`, `^`, and `_` characters, peak
  `(` nesting depth, and each contiguous dotted identifier chain are each
  bounded at 512, while any hash character also bounds the remaining suffix
  (plus prior `/`, `!`, `^`, and `_`) by a conservative count of punctuation
  plus `and`, `or`, `not`, and `in`. Ordinary prose punctuation and words do
  not consume this budget unless preceded by a hash character. This is a
  temporary profile restriction pending a parser that bounds tree construction
  and drop.
- Publication uses the existing replacement boundary: atomic replacement on
  Unix; the existing non-Unix fallback writes directly.

*Invocation*

```sh
kalos document.typ
kalos --tex --out-dir build document.typ
```

Both commands emit a standalone `.tex` file. Neither invokes Pandoc, Typst,
or a TeX engine. The DOCX options `--adoc`, `--html`, `--into`, `--dollars`, and
`--columns` are rejected for Typst input. A subsequent Unicode TeX engine can
compile the output. Input names with multiple dots retain their full stem.

*Accepted profile*

- Plain prose, paragraph breaks, forced line breaks, comments, escapes,
  Typst shorthand characters, strong content, and emphasis.
- Heading levels one through three, rendered as unnumbered article sections.
- Bulleted and numbered lists, including mixed nesting. Explicit numbers must
  be in the range 1 through 2147483647. Nested numbering uses decimal labels.
- Inline and block raw text. TeX metacharacters are escaped, code spaces are
  retained, and tabs become four spaces. Language tags do not enable highlighting.
- Inline and display math, with Typst's whitespace-based display distinction.
  Variables, numbers, literal symbols, math shorthands, quoted text, grouped
  delimiters, fractions, subscripts, superscripts, attached primes, and Unicode
  square, cube, and fourth roots are supported.
- Named math symbols and operators: lowercase Greek (`alpha` through `omega`,
  excluding `omicron`), uppercase Greek (`Gamma`, `Delta`, `Theta`, `Lambda`,
  `Xi`, `Pi`, `Sigma`, `Upsilon`, `Phi`, `Psi`, `Omega`), calculus, logic, set,
  and relation symbols (`infinity`, `oo`, `partial`, `nabla`, `forall`,
  `exists`, `in`, `subset`, `supset`, `union`, `inter`, `without`, `emptyset`,
  `times`, `div`, `approx`, `equiv`, `prop`, `perp`, `parallel`, `divides`,
  `and`, `or`, `not`, `sum`, `product`, `integral`), and upright operators (`sin`,
  `cos`, `tan`, `sec`, `csc`, `cot`, `arcsin`, `arccos`, `arctan`, `sinh`,
  `cosh`, `tanh`, `exp`, `log`, `ln`, `lg`, `lim`, `liminf`, `limsup`, `sup`,
  `inf`, `max`, `min`, `det`, `deg`, `dim`, `gcd`, `hom`, `ker`, `arg`, `Pr`).

Headings, list items, block raw text, and display math are rejected inside
inline formatting and headings. Function calls, including `sqrt(x)`, remain
unsupported; the Unicode root notation is accepted. Imports, includes,
variables, rules, functions, packages, tables, images, links, labels, references,
term lists, and math alignment points are explicit errors. Literal Unicode
script characters in math are rejected; use structural notation such as
`x_(12)^34`. Prose renders Unicode script digits with explicit text-script commands.

*House policy*

The target is an 11-point article with one-inch margins, paragraph spacing,
Unicode math, and explicit math-font glyphs for mathematical prose. Source quotes remain straight;
list spacing and delimiter sizing follow the LaTeX house layout. Raw code has
no syntax highlighting or automatic line wrapping. Claim-grade inference is
not applied to Typst source. This is semantic source elaboration, not pixel
identity with Typst's layout engine.

*Architecture and compatibility*

`typst::to_latex` is the pure public conversion boundary. `typst::TypstJob`
represents only valid Typst-to-LaTeX requests; DOCX's `Job` remains unchanged.
Parsing, rendering policy, errors, job paths, and file publication have separate
owners. The upstream AST is private to implementation, leaving future language
coverage independent of the public API.

Kalos now requires Rust 1.92, including CI, to use the pinned `typst-syntax`
0.15.1 parser with its recursion guard. The previous parser compatible with
Rust 1.88 lacked that guard. Adversarial chained fractions exposed a remaining
upstream tree-handling overflow, now rejected by the pre-parse budget. No Typst evaluator or compiler is linked.

*Verification and review*

Workspace formatting, Clippy, and tests passed on Rust 1.92, with the existing
GPU acceptance tests still ignored. Property tests exercise
arbitrary Unicode source and raw TeX metacharacters; regressions cover parsing,
locations, resource bounds, escaping, math grouping, and publication failure.
Both Typst progress and correctness documents are tested as accepted input.

The first Helen run stopped on a newer Clippy assertion lint, now fixed.
Three valid P2 findings were then fixed: Unicode scripts in math require
structural notation; atomic operator bases retain their TeX class; literal
mathematical prose and code use font glyphs instead of argument-taking macros.
Typst owns its standalone preamble. The shared glyph table identifies a
repertoire only; it does not install commands into equations. Unicode script
digits use explicit text-script commands because the math font lacks those
encoded glyphs. The fixture now
covers roots and braces in prose, code, and escaped math, plus sums and limits.

Additional regressions protect literal leading brackets in list items and
counter overflow. Numbers outside Typst's list-marker grammar remain prose,
matching the upstream parser. A pre-parse complexity budget rejects adversarial
60,000-term fractions before upstream tree handling can overflow the stack.
All fourteen focused tests and Clippy pass. Two external-tool tests pass locally
with offline Tectonic: fixture compilation with selected PDF content checks,
and a negative control that detects glyph loss despite successful compilation.
The fixture retains a long-code overfull-box warning. CI now explicitly selects
these tests with XeLaTeX; that Ubuntu execution remains to be observed.

`TYPST_CORRECTNESS.typ` records the evidence limits and a read-only Minerva
assessment. No proof dependency is introduced. Semantic observations and their
source-to-target correspondence must be defined before claiming preservation.
Helen records verification and review under `.helen/elenchus/latest`. The prior
candidate passed review; the expanded candidate requires another review and
human risk acceptance before commit.

== Roadmap toward full support

- Next: define semantic observations for the accepted profile, then add a
  validated symbol and function registry for math, links, labels, and references,
  backed by real authoring fixtures and compilation checks.
- Then: introduce a semantic document representation as tables, figures,
  citations, document metadata, and reusable styling require shared structure.
- Expand source analysis to locally resolvable bindings and functions where
  semantics can be preserved deterministically.
- Arbitrary programs, imports, packages, and custom layout eventually require
  an evaluation capability design, resource policy, and explicit LaTeX fallback
  rules for content with no native equivalent. Choose these boundaries before
  implementing them; do not disguise unsupported behavior as successful output.
- Migrate existing documentation separately, keeping historical progress intact.

There is no promise of full language compatibility in this first milestone.
The supported subset should grow consistently at each semantic boundary.
