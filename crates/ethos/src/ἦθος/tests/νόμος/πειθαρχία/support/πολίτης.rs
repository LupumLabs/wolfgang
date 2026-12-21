use minerva::kairos::TickCounter;
use std::boxed::Box;
use std::sync::Arc;

use super::super::super::super::δοκιμαστικὴ_κλείς;
use super::βουλευτικόν::ΚατοπτρικὸνΒουλευτικόν;
use super::ἑκτικόν::ἉπλοῦνἙκτικόν;
use crate::ἦθος::{ΠερὶΠάροχος, Πράττων, Ταὐτότης};

pub(in super::super) fn πολίτου_πάροχος() -> ΠερὶΠάροχος {
    ΠερὶΠάροχος::νέος(
        "Πόλις",
        Arc::new(ΚατοπτρικὸνΒουλευτικόν),
        Ταὐτότης::νέα(3).expect("μὴ μηδέν"),
        δοκιμαστικὴ_κλείς(),
        Box::new(TickCounter::new()),
    )
}

pub(in super::super) fn πολίτης() -> Πράττων {
    Πράττων::νέος(Arc::new(ἉπλοῦνἙκτικόν))
}
