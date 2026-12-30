# Contributing to Wolfgang

Thank you for your interest in contributing to Wolfgang.

## Licensing & Contributor License Agreement (CLA)

- **`crates/ethica`** is dual-licensed under the
  [MIT License](crates/ethica/LICENSE-MIT) and the
  [Apache License, Version 2.0](crates/ethica/LICENSE-APACHE). Unless you
  explicitly state otherwise, contributions to `crates/ethica` are submitted
  under `MIT OR Apache-2.0`.
- **`crates/ethos*` and `kalos/` (`kalos`, `kalos-display`)** are licensed under
  the **GNU Affero General Public License v3.0 only (`AGPL-3.0-only`)** and may
  also be offered by Lupum under commercial dual-licensing terms. External
  contributions to `AGPL-3.0-only` crates require a Contributor License
  Agreement (CLA) before merging. By submitting a pull request, you confirm that
  you have the right to contribute the work and are willing to grant Lupum a
  perpetual, worldwide, non-exclusive, royalty-free license to distribute and
  sublicense your contribution under `AGPL-3.0-only` and commercial terms.
  Contact **licensing@lupum.io** if you have questions before opening a large PR.

## Before Opening a Pull Request

Please run the standalone checks matching `.github/workflows/ci.yml`:

```sh
# Kalos workspace (format, clippy, docs, tests, wasm32)
cargo fmt --manifest-path kalos/Cargo.toml --all -- --check
cargo clippy --locked --manifest-path kalos/Cargo.toml --workspace --all-targets -- -D warnings
cargo clippy --locked --manifest-path kalos/Cargo.toml -p kalos-display --features gif,apng,decode --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --locked --manifest-path kalos/Cargo.toml --workspace --no-deps
cargo test --locked --manifest-path kalos/Cargo.toml --workspace
cargo test --locked --manifest-path kalos/Cargo.toml -p kalos-display --features gif,apng,decode

# Primary-text Aristotle citation gate and unit tests
python3 -I -B proofs/citations.py
python3 -B -m unittest discover -s proofs -p test_citations.py
```

If you modify `crates/ethica`, stage it into a temporary directory (or a
multi-repo workspace with sibling `../minerva` and `../plethos`) and run
`cargo clippy --all-targets -- -D warnings`, `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps`,
`cargo test`, and `cargo check --target wasm32-unknown-unknown`.
