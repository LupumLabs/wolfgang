extern crate alloc;

use alloc::sync::Arc;
use core::num::NonZeroUsize;
use minerva::kairos::{DynClock, TickCounter};
use std::boxed::Box;

#[path = "περίβλημα.rs"]
mod περίβλημα;
#[path = "στάσις.rs"]
mod στάσις;
#[path = "ῥοή/mod.rs"]
mod ῥοή;

use super::Ἀρχεῖον;
use crate::ἦθος::{ΔημοσίαΚλείς, Σφραγίς, ἸδίαΚλείς};

fn ἀρχεῖον() -> Arc<Ἀρχεῖον> {
    let χρονιστής = Arc::new(
        DynClock::with_default_config(Box::new(TickCounter::new()), 1)
            .expect("μὴ μηδενικὴ ταὐτότης"),
    );
    Arc::new(Ἀρχεῖον::new(
        NonZeroUsize::new(4).expect("μὴ μηδέν"),
        χρονιστής,
        [0u8; 32],
    ))
}

fn κλείς(σπέρμα: u8) -> ἸδίαΚλείς {
    ἸδίαΚλείς::ἀπὸ_σπέρματος([σπέρμα; 32])
}

fn μερίς(σπέρμα: u8) -> ΔημοσίαΚλείς {
    κλείς(σπέρμα).δημοσία()
}

fn πρότασις(σπέρμα: u8) -> Σφραγίς {
    Σφραγίς::ἀπὸ_ὀκτάδων([σπέρμα; 64])
}
