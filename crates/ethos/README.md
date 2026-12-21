# ἦθος (ethos)

*A computational rendering of Aristotle's Nicomachean Ethics in `#![no_std]` + `alloc` Rust.*

`ethos` models the doctrine of the mean, deliberation (`βουλευτικόν`),
habituation, corrective advice (`σωφρονιστής`), friendship (`φιλία`), and
civic enactment (`ἐκκλησία`, `νομοθεσία`) as a deterministic domain crate
with explicit capability boundaries around practical wisdom (`φρόνησις`) and
character dispositions (`Ἕξις`).

- **`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, `wasm32-unknown-unknown` clean**: no tensor framework or host I/O crosses the domain boundary; inference (`ethos-infer`), training (`ethos-train`), and CLI I/O (`ethos-cli`) live in adapter crates behind `Βουλευτικόν` and `Ἑκτικόν`.
- **Public deeds, unreadable `Ἕξις`**: judgement folds (`Κανών`, `ΚανὼνΦιλίας`, `Σωφρονιστής`) read cryptographically sealed deeds (`Πεπραγμένον`) only and converge deterministically across replicas.
- **Permissive Aristotelian foundation (`ethica`)**: depends one-way on `ethica` (`MIT OR Apache-2.0`, `#![no_std]`, no `alloc`, zero dependencies) at the EN II.7 virtue table (`ΔΙΑΓΡΑΦΗ`) and typed Bekker passage locators (`Locus`), with bidirectional bridges for `Ἕλξις`, `Τριάς`, and `ἨθικὸνΦάσμα` (including fallible reverse conversions for the four `ethica` states outside `ethos`'s 29-state catalogue).
- **Source-linked Lean 4 proofs & citation checks**: pinned Charon/Aeneas extraction and Lean 4 theorem guards cover the Count, Correction, Stock, DelayedEvidence, Attribution, Certificate, and Readings lanes, alongside `proofs/citations.py` checking normalized Greek quotations and Bekker locators against `docs/citations/`.

## Feature Flags

| Feature | Default | Purpose |
| :--- | :--- | :--- |
| `rand` | yes | Activates the optional `rand` dependency |
| `serde` | yes | Activates the optional `serde` dependency |
| `wasm` | no | Opt-in `getrandom` `wasm_js` backend for browser WebAssembly builds |

Build the published `#![no_std]` contract with `--no-default-features`.

## Building & Exploring

The root workspace manifest currently path-pins sibling checkouts `../minerva`
and `../plethos`; workspace commands require those sibling trees present.

```sh
# Domain unit, property, and conformance tests
cargo test -p ethos

# Published no_std contract verified against wasm32
cargo --config .cargo/wasm.toml build -p ethos --no-default-features --target wasm32-unknown-unknown

# Interactive CLI demonstrations
cargo run -p ethos-cli -- inspect --divisions --books
cargo run -p ethos-cli -- act Δικαιοσύνη Ἀνδρεία Σωφροσύνη
cargo run -p ethos-cli -- correct
cargo run -p ethos-cli -- friendship
```

## Documentation

- [Repository overview](https://github.com/LupumLabs/wolfgang/blob/main/ethos/README.adoc)
- [Architecture](https://github.com/LupumLabs/wolfgang/blob/main/ethos/docs/architecture.adoc)
- [Aristotle fidelity & documented adaptations](https://github.com/LupumLabs/wolfgang/blob/main/ethos/docs/aristotle-fidelity.adoc)
- [Lean 4 proof lanes](https://github.com/LupumLabs/wolfgang/blob/main/ethos/proofs/README.adoc)
- [Crate AsciiDoc README](https://github.com/LupumLabs/wolfgang/blob/main/ethos/crates/ethos/README.adoc)

## Licence & Commercial Licensing

Licensed under the **GNU Affero General Public License v3.0 only (`AGPL-3.0-only`)**.
See [LICENSE](https://github.com/LupumLabs/wolfgang/blob/main/ethos/crates/ethos/LICENSE).

Commercial dual-licensing is available; contact `licensing@lupum.io`.
