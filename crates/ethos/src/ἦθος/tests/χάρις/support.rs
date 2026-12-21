use minerva::kairos::TickCounter;
use std::boxed::Box;
use std::sync::Arc;

use super::super::{DummyΒουλευτικόν, δοκιμαστικὴ_κλείς};
use crate::ἦθος::{ΠερὶΠάροχος, Ταὐτότης};

pub(super) fn πάροχος(σταθμός: u32) -> ΠερὶΠάροχος {
    ΠερὶΠάροχος::νέος(
        "χάρις-δοκιμή",
        Arc::new(DummyΒουλευτικόν),
        Ταὐτότης::νέα(σταθμός).expect("μὴ μηδέν"),
        δοκιμαστικὴ_κλείς(),
        Box::new(TickCounter::new()),
    )
}
