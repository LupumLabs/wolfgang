//! Property tests for the `ethos` domain invariants.
//!
//! These run under the std test harness against the public surface, so they do
//! not inherit the crate's inner lint settings. proptest is reserved for
//! genuinely unbounded inputs; finite catalogues are checked exhaustively.

#[path = "properties/support.rs"]
mod support;

#[path = "properties/φάσμα/mod.rs"]
mod φάσμα;

#[path = "properties/πρᾶξις/mod.rs"]
mod πρᾶξις;

#[path = "properties/βούλευσις.rs"]
mod βούλευσις;

#[path = "properties/κρίσις.rs"]
mod κρίσις;

#[path = "properties/ἐπικύρωσις/mod.rs"]
mod ἐπικύρωσις;

#[path = "properties/κοινωνία/mod.rs"]
mod κοινωνία;

#[path = "properties/νόμος/mod.rs"]
mod νόμος;

#[path = "properties/φιλία.rs"]
mod φιλία;

#[path = "properties/παιδεία.rs"]
mod παιδεία;

#[path = "properties/νουθέτησις.rs"]
mod νουθέτησις;

#[path = "properties/πόλις/mod.rs"]
mod πόλις;
