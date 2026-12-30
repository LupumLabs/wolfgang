# ethica

*Aristotle's divisions (διαιρέσεις) and Bekker citation mechanics as zero-dependency, `#![no_std]` Rust types.*

`ethica` renders Aristotle's closed classifications as machine-checked Rust
types: every shipped division pairs a closed genus enum's species in the
primary text's exposition order with their defining differentiae via the
`Διαίρεσις` trait and checks by machine that the correspondence is a
duplicate-free bijection. Alongside the divisions, `ethica` provides
`const`-parsed, `no_std` Bekker citation locators (`Locus`, `Bekker`,
`BekkerRange`) supporting both Greek and Latin editorial styles.

- **`#![no_std]` without `alloc`**, zero dependencies, `#![forbid(unsafe_code)]`, `wasm32-unknown-unknown` clean.
- **Permissive licence (`MIT OR Apache-2.0`)**: one-way foundation for `ethos` (`AGPL-3.0-only`) or any independent project.
- **Three-layer verified**: primary-text quotes checked against public-domain editions (Bywater 1894 EN, Bekker 1837 Topics) by `proofs/citations.py` (normalized quotation matching and separate locator checks, permitting explicitly tracked unchecked entries), exhaustive Rust bijection and per-type completeness tests, and witness blocks derived from the public API matched byte-for-byte against `proofs/Ethos/Verification/Divisions.lean` via `crates/ethos-cli/tests/ethica_lean.rs` (checked in Lean 4).
- **Searchable in English and Greek**: flagship types, traits, catalogue entry points, and all 26 module variants carry English and transliterated `#[doc(alias = "...")]` annotations for `docs.rs` search.

> **Standalone Use & Dependencies (`#![no_std]`, no `alloc`, `#![forbid(unsafe_code)]`, `MIT OR Apache-2.0`):**
> Use `ethica` standalone via `cargo add ethica@0.1.0` for machine-checked Aristotelian division bijections and `const`-parsed Greek/Latin Bekker citation locators.
> Zero runtime dependencies (`wasm32-unknown-unknown` clean); permissive `MIT OR Apache-2.0` foundation usable independently of `AGPL-3.0-only` crates.

---

## Quick Start (`#![no_std]`, no `alloc`)

`Locus::parse`, `εὑρίσκειν_διαίρεσιν`, and `ΔιαιρέσεωςἘγγραφή::σύμπτωσις` are
`const fn`. `Locus::display` implements `core::fmt::Display` for allocation-free
formatting into any `core::fmt::Write` (or `.to_string()` when `alloc`/`std` is
available).

```rust
use ethica::{
    Locus, Style, Work, ΔΙΑΙΡΕΣΕΙΣ, Διαίρεσις, ΔιαφοραὶΠολιτείας, Κύριον,
    Πολιτεία, Συμφέρον, ΣύμπτωσιςΔιαιρέσεως, Ὀρθή, εὑρίσκειν_διαίρεσιν,
    ἐλέγχειν, ἐλέγχειν_πάσας,
};

// Parse Greek and Latin Bekker locators at compile time (const fn).
const POL_III_7: Locus = match Locus::parse("Πολ. Γ.7 1279a22-b10", Style::Greek) {
    Ok(locus) => locus,
    Err(_) => panic!("invalid locus"),
};
const QUERY: Locus = match Locus::parse("Pol. III.7", Style::Latin) {
    Ok(locus) => locus,
    Err(_) => panic!("invalid locus"),
};

// Runtime checks below require neither std nor alloc.
assert_eq!(ἐλέγχειν_πάσας(), Ok(()));
assert_eq!(ΔΙΑΙΡΕΣΕΙΣ.len(), 228);

// Round-trip a species and its Aristotelian differentiae (EN VIII.10 / Pol. III.7).
assert_eq!(ἐλέγχειν::<Πολιτεία>(), Ok(()));
let kingship = Πολιτεία::Ὀρθή(Ὀρθή::Βασιλεία);
let diff = kingship.διαφοραί();
assert_eq!(
    diff,
    ΔιαφοραὶΠολιτείας {
        κύριον: Κύριον::Εἷς,
        συμφέρον: Συμφέρον::Κοινόν,
    }
);
assert_eq!(Πολιτεία::εἶδος(diff), kingship);

assert_eq!(POL_III_7.work(), Work::Pol);
assert_eq!(QUERY.overlaps(POL_III_7), Some(true));

let entry = εὑρίσκειν_διαίρεσιν("Πολιτεία").expect("Πολιτεία in catalogue");
assert_eq!(entry.σύμπτωσις(POL_III_7), ΣύμπτωσιςΔιαιρέσεως::Συμπίπτει);
```

To run the bundled standalone example directly from an unpacked `ethica` crate
(or with `-p ethica` inside the workspace):

```sh
cargo run --example tour
```

---

## Treatise Coverage (`0.1.0`)

`ΔΙΑΙΡΕΣΕΙΣ` holds **228 divisions** (**614 species**) across **26 thematic
modules (`Ἑνότης`)**, **17 books**, and **175 chapters**, plus **3 plain
`const` catalogues** (`ΔΙΑΓΡΑΦΗ` for the EN II.7 virtue table,
`ΚατηγορίαςΓένος` for the ten categories of Top. I.9, and `ἸδίουΔιορισμός` for
the ten property qualifications of Top. V.5):

| Treatise / Book | Chapters | Divisions | Species | Status |
| :--- | :--- | :--- | :--- | :--- |
| *Nicomachean Ethics* I-X | 116 / 116 | 141 + `ΔΙΑΓΡΑΦΗ` | 376 | Complete (100% chapters) |
| *Topics* Book I (I.1-18) | 18 / 18 | 21 + `ΚατηγορίαςΓένος` | 56 | Complete (100% chapters) |
| *Topics* Book III (III.1-6) | 6 / 6 | 9 | 21 | Complete (100% chapters) |
| *Topics* Book IV (IV.1-6) | 6 / 6 | 15 | 40 | Complete (100% chapters) |
| *Topics* Book V (V.1-9) | 9 / 9 | 17 + `ἸδίουΔιορισμός` | 45 | Complete (100% chapters) |
| *Topics* Book VII (VII.1-5) | 5 / 5 | 8 | 19 | Complete (100% chapters) |
| *Topics* Book VIII (VIII.1-14) | 14 / 14 | 16 | 54 | Complete (100% chapters) |
| *Politics* Book III (III.7) | 1 | shared (`Πολιτεία`) | (6) | Cited secondary locus |
| *Rhetoric* Book I (I.3) | 1 | 1 | 3 | Cited division |

*Topics* Books II (accident) and VI (definition) are planned for subsequent
`0.1.x` releases. Extensible catalogue and error enums (`Ἑνότης`, `Work`,
`ParseError`, `ΔιαιρέσεωςΛάθος`, `ἘλέγχουΛάθος`, `ΚατηγορουμένουΛάθος`) are
marked `#[non_exhaustive]` so new modules and works can land without breaking
`0.1.x` callers, while every shipped Aristotelian `Διαίρεσις` species enum
remains closed and exhaustive.

---

## Core Primitives

- **`Διαίρεσις` & `ἐλέγχειν`**: publicly implementable trait pairing `ΕΙΔΗ`
  and `ΔΙΑΦΟΡΑΙ` slices in text order with round-trip maps `εἶδος` and
  `διαφοραί`. `ἐλέγχειν` verifies equal length, uniqueness, and round-trip
  agreement on those slices; for each shipped closed species enum, a per-type
  unit test combines an exhaustive `match` index map with runtime length and
  position assertions to verify that `ΕΙΔΗ` holds every variant.
- **`ΔΙΑΙΡΕΣΕΙΣ` & `Ἑνότης`**: `const` catalogue slice of all 228 divisions
  with compile-time-validated Bekker loci, `ἐλέγχειν_πάσας()`,
  `εὑρίσκειν_διαίρεσιν(name)`, `διαιρέσεις_ἑνότητος(module)`, and
  `ΔιαιρέσεωςἘγγραφή::σύμπτωσις(locus)` returning three-valued overlap
  (`Συμπίπτει`, `Ἄδηλος`, `ΟὐΣυμπίπτει`) without inventing a chapter-to-page
  table.
- **Typed Bekker locators**: `Work` (`EN`, `Pol`, `Rhet`, `Top`, `Poet`,
  `AthPol`, `Phys`), `Column` (`Left`, `Right`), `Bekker`, `BekkerRange`,
  `Division` (`BookChapter`, `Chapter`, `Section`), `Locus`, `Style` (`Greek`,
  `Latin`), and `ParseError`. Parsing (`Locus::parse`, `Bekker::parse`,
  `BekkerRange::parse`, `Book::parse`, `Work::from_tag`) is `const fn` and
  differential-tested against `proofs/citations.py` across every locator in
  the repository.
- **Plain `const` catalogues**: `ΔΙΑΓΡΑΦΗ` (EN II.7 ethical states including
  explicitly unnamed states `Ὀνομασία::Ἀνώνυμος`), `ΚατηγορίαςΓένος::ΠΑΝΤΑ`
  (Top. I.9 ten categories), and `ἸδίουΔιορισμός::ΠΑΝΤΕΣ` (Top. V.5 ten
  property qualifications), kept as lists with no invented differentiae.

For the complete division-by-division reference across all 26 modules, see
[`README.adoc`](https://github.com/LupumLabs/wolfgang/blob/main/crates/ethica/README.adoc)
or the generated `docs.rs` documentation (try searching `constitution`,
`predicable`, `friendship`, `justice`, `akrasia`, `phronesis`, `eudaimonia`,
`genus`, `property`, `DIVISIONS`, or `TABLE_OF_VIRTUES`).

---

## Text Policy & Verification

`ethica` quotes only the *Nicomachean Ethics* (Bywater, Oxford 1894) and the
*Topics* (Bekker, Oxford 1837), whose printed texts are in the public domain,
a few words to a clause per claim. Modern editions (*Politics*, Ross 1957;
*Rhetoric*, Ross 1959) enter by Bekker locator alone. No cached digital
edition text is embedded in the crate.

## Licence

Dual-licensed under either:

- [Apache License, Version 2.0](https://github.com/LupumLabs/wolfgang/blob/main/crates/ethica/LICENSE-APACHE)
- [MIT License](https://github.com/LupumLabs/wolfgang/blob/main/crates/ethica/LICENSE-MIT)

at your option (`MIT OR Apache-2.0`).
