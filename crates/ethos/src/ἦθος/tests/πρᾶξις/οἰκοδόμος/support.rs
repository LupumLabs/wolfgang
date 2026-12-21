use half::f16;
use minerva::kairos::{DynClock as Χρονιστής, TickCounter};
use ndarray::Array1;
use std::boxed::Box;
use std::sync::Arc;

use crate::ἦθος::Περί;

pub(super) fn χρονιστής() -> Arc<Χρονιστής> {
    Arc::new(
        Χρονιστής::with_default_config(Box::new(TickCounter::new()), 1)
            .expect("μὴ μηδενικὴ ταὐτότης"),
    )
}

pub(super) fn περί(πρωτότυπον: &str) -> Περί {
    Περί::νέον(
        Arc::from(πρωτότυπον),
        Array1::<f16>::zeros(10),
        Arc::from("σύστημα"),
    )
    .expect("πεπερασμένη ἔνθεσις")
}
