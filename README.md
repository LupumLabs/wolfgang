# wolfgang

`LupumLabs/wolfgang` is the `AGPL-3.0-only` monorepo for Lupum's IDE,
ops-oriented agent runtime, document/display pipeline, structural editing, and
coordination stack (`wolfgang`, `luff`, `polis`, `ethos`, `kalos`, and
`kalos-display`).

This checkout currently contains the `ethos` / `ethica` Rust workspace (a
deterministic rendering of Aristotle's *Nicomachean Ethics* and dialectic in
`#![no_std]` Rust paired with primary-text citation checks and Lean 4 proofs,
plus the permissive `ethica` crate under `MIT OR Apache-2.0`) alongside the
standalone [`kalos/`](kalos/) workspace (`kalos 0.1.2` and
`kalos-display 0.1.2`). Additional monorepo members (the IDE, `wolfgang`,
`luff`, and `polis`) sync into this repository on their release cadence. Crates
across `wolfgang`, `marcellus`, or `merci` can opt into `--features lupum` to
expose a `lupum::Component` without bringing AGPL obligations into the
permissive `LupumLabs/lupum` core.

The canonical long-form guide for the current `ethos` workspace lives in
[README.adoc](README.adoc) and [DOCS.adoc](DOCS.adoc).

## Workspace Crates

| Crate | License | Runtime Contract | Role |
| :--- | :--- | :--- | :--- |
| [`ethica`](crates/ethica/README.md) (`0.1.0`) | `MIT OR Apache-2.0` | `#![no_std]`, no `alloc`, 0 dependencies, `forbid(unsafe_code)`, `wasm32` | Closed Aristotelian divisions (`228` divisions, `614` species across `26` modules), `3` `const` catalogues, and `const`-parsed Greek/Latin Bekker locators (`Locus`, `Bekker`, `BekkerRange`). |
| [`ethos`](crates/ethos/README.adoc) (`0.1.0`) | `AGPL-3.0-only` | `no_std + alloc`, deterministic, `wasm32` | Domain ports (`Βουλευτικόν`, `Ἑκτικόν`), sealed deeds (`Πεπραγμένον`), capability-walled dispositions (`Ἕξις`), judgement folds, corrective loop, and civic ratification. |
| `ethos-infer` | `AGPL-3.0-only` | `std` (Burn `0.18.0` adapter) | Inference adapter implementing `ethos` ports behind the domain boundary. |
| `ethos-train` | `AGPL-3.0-only` | `std` (Burn `0.18.0` adapter) | Training harness isolated from the `no_std` domain contract. |
| `ethos-cli` | `AGPL-3.0-only` | `std` CLI binary | Division/Bekker inspector (`inspect`) and end-to-end demonstrations (`act`, `deliberate`, `correct`, `friendship`, `community`, `endorse`, `retract`, `enact`, `key`). |
| [`kalos`](kalos/README.md) (`0.1.2`) | `AGPL-3.0-only` | `std`, `forbid(unsafe_code)` (standalone workspace in `kalos/`) | Deterministic document and math pipeline converting Typst, AsciiDoc, Markdown, and DOCX inputs into verified LaTeX/PDF with bounded pre-parse complexity and explicit glyph contracts. |
| [`kalos-display`](kalos/crates/kalos-display/README.md) (`0.1.2`) | `AGPL-3.0-only` | `std`, `forbid(unsafe_code)`, `wasm32` (standalone workspace in `kalos/`) | Bounded media inspection and rendering (PNG, JPEG, GIF, APNG, MP4, PDF signatures, `Timeline`/`Animation` scheduling, and WGPU/Kani-checked layout invariants). |

## Workspace Dependency Status

Be aware of the current dependency boundary before running root workspace
commands:

- **`ethica` and `kalos/` build completely standalone:** `crates/ethica` has
  zero dependencies and packages offline (`cargo package -p ethica --offline`).
  The [`kalos/`](kalos/) workspace (`kalos` and `kalos-display`) is also
  self-contained and builds with `(cd kalos && cargo test --workspace --locked)`.
- **Root workspace currently uses sibling path dependencies:** Root
  `Cargo.toml` currently pins `minerva = { path = "../minerva" }` (causal
  concurrency primitives) and `plethos = { path = "../plethos" }` (append-only
  receipt ledger) while co-evolving with
  [`LupumLabs/lupum`](https://github.com/LupumLabs/lupum). Running root
  workspace builds (`ethos`, `ethos-infer`, `ethos-train`, `ethos-cli`)
  requires those sibling repositories beside this checkout until those entries
  revert to published crates.io version pins at the `ethos` release.

## Treatise Coverage (`ethica 0.1.0`)

`ethica::ΔΙΑΙΡΕΣΕΙΣ` covers 100% of chapters across all ten books of the
*Nicomachean Ethics* (116/116 chapters, 141 divisions plus `ΔΙΑΓΡΑΦΗ`, 376
species) and six complete books of the *Topics* (Books I, III, IV, V, VII, and
VIII), plus cited entries from *Politics* III.7 and *Rhetoric* I.3. *Topics*
Books II (accident) and VI (definition) are queued for follow-up `0.1.x`
releases; extensible enums are `#[non_exhaustive]`.

## Quick Start & Verification

Standalone commands that work directly on a fresh clone (no sibling checkouts
required):

```sh
# Standalone kalos document & media workspace
(cd kalos && cargo test --workspace --locked)

# Primary-text Aristotle citation gate (cached editions under docs/citations/)
python3 -I -B proofs/citations.py --report

# Install the published zero-dependency ethica crate in any Rust project
cargo add ethica
```

To run `ethica` tests directly from this checkout without sibling repositories
(matching `.github/workflows/ci.yml`), stage `crates/ethica` outside the root
workspace:

```sh
STAGE=$(mktemp -d) && cp -a crates/ethica/. "$STAGE/"
cargo test --manifest-path "$STAGE/Cargo.toml"
cargo run --manifest-path "$STAGE/Cargo.toml" --example tour
rm -rf "$STAGE"
```

From a multi-repo workspace checkout with sibling `../minerva` (causal
concurrency primitives) and `../plethos` (append-only receipt ledger) trees
alongside this directory:

```sh
# CLI division, book, and Bekker locus inspection
cargo run -p ethos-cli -- inspect --divisions --books
cargo run -p ethos-cli -- inspect --locus "EN II.7 1107a33"

# Full root workspace tests, lints, docs, and wasm32 contracts
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps
cargo --config .cargo/wasm.toml build -p ethos --no-default-features --target wasm32-unknown-unknown

# Rust-to-Lean witness verification
cargo test -p ethos-cli --test ethica_lean
(cd proofs && lake build Ethos.Verification.Divisions)
```

## Documentation & Ecosystem

- [README.adoc](README.adoc): full architecture diagram, treatise tables, and
  inline `ethica` Rust example.
- [DOCS.adoc](DOCS.adoc): complete documentation index in reading order.
- [docs/architecture.adoc](docs/architecture.adoc) and
  [docs/aristotle-fidelity.adoc](docs/aristotle-fidelity.adoc): domain
  boundaries, ports, and Bekker-indexed glossary.
- [proofs/README.adoc](proofs/README.adoc): Lean 4 proof lanes, witness scope,
  and Charon/Aeneas extraction commands.

### The Four `LupumLabs` Public Monorepos

| Repository | License | Scope |
| :--- | :--- | :--- |
| [**`LupumLabs/wolfgang`**](https://github.com/LupumLabs/wolfgang) (this repo) | `AGPL-3.0-only` | Aristotelian ethics/policy runtime and document/media conversion (`ethos`, `kalos`, `kalos-display`, alongside permissive `ethica`). |
| [**`LupumLabs/lupum`**](https://github.com/LupumLabs/lupum) | `MIT OR Apache-2.0` | Permissive core: 5-crate SDK/gateway (`lupum`, `lupum-plugin`, `maximum`, `maximus`, `lupi`), CRDT/messaging (`rhapsody`, `rhapsode`, `fora`), and foundational kernels (`wolves`, `beowulf`, `minerva`, `cubical`, `dogfood`, `lupo`, `hce`, `anna`, `plethos`, `titania`, `wolfgang-mcp*`). |
| [**`LupumLabs/marcellus`**](https://github.com/LupumLabs/marcellus) | `AGPL-3.0-only` | Scientific solvers, RLVR environments, ML, and simulation rendering (`max`, `navier`, `stokes`, `mhd`, `fusion`, `helena`, `chiaroscuro`). |
| [**`LupumLabs/merci`**](https://github.com/LupumLabs/merci) | `AGPL-3.0-only` | Proof-oriented CI, RFC 9162 receipt ledgers, and Lean graph tools (`merci`, `mercies`, `merciful`, `merciless`, `merci-ui`). |

## License & Commercial Licensing

- `crates/ethica`: dual-licensed under
  [MIT](crates/ethica/LICENSE-MIT) or
  [Apache-2.0](crates/ethica/LICENSE-APACHE), at your option
  (`MIT OR Apache-2.0`).
- `crates/ethos`, `crates/ethos-infer`, `crates/ethos-train`, `crates/ethos-cli`,
  `kalos/` (`kalos`, `kalos-display`): licensed under **GNU Affero General Public
  License v3.0 only (`AGPL-3.0-only`)**. See [LICENSE](LICENSE). Commercial
  dual-licensing is available; contact **licensing@lupum.io**.
- `docs/citations/`: cached primary digital editions retain their upstream
  `CC BY-SA 4.0` license and are never embedded in `ethica`.
