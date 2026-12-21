//! Deliberation adapter and deterministic embedding refinement.

#[path = "βελτίωσις.rs"]
mod βελτίωσις;
#[path = "βουλευτικόν.rs"]
mod βουλευτικόν;
#[path = "πραγμάτωσις.rs"]
mod πραγμάτωσις;
#[path = "μηχανικόν/mod.rs"]
mod μηχανικόν;

pub use self::μηχανικόν::ΜηχανικὸνΒουλευτικόν;
