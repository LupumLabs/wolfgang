//! `ethos-infer`: burn-backed adapters (μηχανή) implementing the `ethos` ports.
//!
//! This crate is std and may depend on burn. The domain crate it adapts
//! (`ethos`) is `no_std` and depends on neither. The dependency arrow points
//! only this way: adapters know the domain, never the reverse.

// The domain crate denies the full clippy suite as its published contract. This
// private adapter denies correctness lints and forbids unsafe, but only *warns*
// on pedantic/nursery so burn interop stays ergonomic.
#![deny(clippy::all)]
#![warn(clippy::pedantic, clippy::nursery)]
#![forbid(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

#[path = "μηχανή/mod.rs"]
pub mod μηχανή;
