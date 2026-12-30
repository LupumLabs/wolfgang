= Typst translation correctness

Correctness and reliability take precedence over appearance. Full support is
the direction; the current direct translator accepts a documented subset and
fails on unsupported constructs. A growing accepted language needs a growing
preservation contract, not just more syntax mappings.

== Evidence available today

- Typed errors and bounded input admission prevent partial conversion results.
- Regression and property tests check escaping, structural output, rejection,
  source locations, limits, and publication behavior.
- External-tool tests convert the authoring fixture through the CLI, compile
  the emitted LaTeX, reject missing-glyph diagnostics, and check selected text,
  list numbers, literal code, and symbols extracted from the PDF in source order.
- A negative control deliberately uses an unassigned Unicode character. It
  verifies that successful compilation alone cannot establish glyph retention.

The external-tool tests are explicitly selected in CI with XeLaTeX. Ordinary
Rust test runs ignore them because they require a TeX installation and
`pdftotext`. Local validation also supports offline Tectonic. Each child has a
sixty-second deadline; captured logs are read with a two MiB limit. These are
tests of fixed fixtures, not a service for compiling arbitrary user LaTeX.

These checks do not prove arbitrary document equivalence, mathematical meaning,
font coverage, line geometry, accessibility, or identity with Typst rendering.
PDF text extraction observes selected content and order; it is not a complete
semantic observer. A compiler can succeed while losing glyphs or changing layout.

== Bounded fraction correspondence

A deterministic lane compares complete ordered fraction trees from two tools:
Typst 0.15.1 evaluates generated source to HTML MathML, and Pandoc reads actual
Kalos CLI LaTeX output to MathML. The observer admits binary fractions and the
four atoms a through d, with an exact ASCII and mathematical italic mapping.
It permits single-tree wrappers and the known TeX annotation, and rejects
unexpected math or incomplete roots.

The corpus covers all 26 tree shapes of fraction depth at most three and at most
fifteen nodes, with both mixed and repeated atoms. Five named successful cases
and two alternate targets bring the total to 59 equations in two bounded batches.
The alternate targets also pass through the actual CLI. Comparison rejects
swapped operands and regrouping that retains identical ordered leaves and
fraction count. Missing equations and reordered corpora are rejected too.

With Typst 0.15.1, Pandoc, and Python 3 installed, run from the repository root:

```sh
cargo build --locked --bin kalos
python3 -B tests/typst_fraction_correspondence.py --kalos target/debug/kalos
```

The script accepts explicit tool paths through --typst and --pandoc. CI verifies
the official Linux amd64 Typst archive against its pinned SHA-256. Each child has
a sixty-second deadline. Logs and observer outputs are read with a two MiB limit.
Only trusted generated equations are evaluated. The comparison checks fraction
structure for this corpus. The XeLaTeX lane checks compilation and glyph retention.

== Minerva assessment

A read-only assessment of the local Minerva working tree examined Belle's
README, certificate decoder, tests, and certificate-checking example, together
with the proof architecture and certified-island documents. This is a feasibility
assessment, not a verified dependency or an immutable proof snapshot.

Belle's bounded Boolean definitions can emit a Rust constant function and
exhaustively check its admitted Boolean valuations during constant evaluation.
That evidence concerns the emitted function. It does not transfer automatically
to a renderer, source parser, or separately implemented policy predicate.

Certificate decoding checks framing and bounded fields. Successful decoding
does not establish the truth of a claim or correspondence to the document being
translated. The example additionally compares one admitted subject's outcomes
with native execution; that remains evidence about that subject and relation.

Minerva's proof architecture explicitly separates input correspondence,
execution, and output correspondence. Kalos needs those obligations defined
before any proof primitive can establish preservation. Importing a checker
without connecting it to the actual translated subject would not help.

No Minerva dependency is introduced. The assessed Belle checkout also requires
Rust 1.98, above Kalos's Rust 1.92 baseline. A future verification-only lane could
pin a separate toolchain after a useful admitted claim has been identified.

== Next preservation boundary

- Define an observation for the accepted profile: text and code contents,
  paragraph order, heading depth, list structure and numbering, and math trees.
- Keep intentional house-layout choices separate from preserved content.
- Obtain source observations from the admitted syntax and target observations
  independently enough to detect renderer errors. Merely serializing the same
  intermediate representation twice would leave common errors unchecked.
- Use named examples and generated accepted documents to compare observations.
  Continue compilation checks because a structural comparison cannot establish
  that a TeX engine accepts the result or has all required glyphs.
- Only then consider a small finite policy suitable for Belle, connected to the
  shipped decision boundary. More general preservation needs an explicit source
  and target relation, not a Boolean certificate with an unrelated claim.

Broader syntax can follow this contract incrementally. Arbitrary Typst programs,
packages, and layout eventually need evaluated content, capability restrictions,
resource policy, and explicit treatment of content without a LaTeX equivalent.
Those decisions remain open; this first subset does not claim full support.
