use core::sync::atomic::{AtomicU64, Ordering};
use minerva::kairos::{DynClock as Χρονιστής, TimeSource};
use std::boxed::Box;
use std::sync::Arc;

use crate::ἦθος::λάθη::ΠράξεωςΛάθος;
use crate::ἦθος::{ΠρᾶξιςΟἰκοδόμος, Ἀδικία, Ἑκούσιον, Ἕλξις, ἨθικὸνΦάσμα};

use super::support::περί;

struct ΚατάσκοποςΧρόνου(Arc<AtomicU64>);

impl TimeSource for ΚατάσκοποςΧρόνου {
    fn now(&self) -> u64 {
        self.0.fetch_add(1, Ordering::SeqCst)
    }
}

/// Ὁ οἰκοδόμος στιγμὸν τίθησι πρὸ τῆς ἐξετάσεως· ἡ δὲ ἕλξις πρὸ τῶν
/// διπλῶν φασμάτων ἐξετάζεται, καὶ μετὰ πρότερον χρόνον.
#[test]
fn ὁ_στιγμὸς_πρὸ_τῆς_ἀκυρίας_καὶ_ἡ_ἕλξις_πρὸ_τῶν_φασμάτων() {
    let κλήσεις = Arc::new(AtomicU64::new(0));
    let χρονιστής = Arc::new(
        Χρονιστής::with_default_config(
            Box::new(ΚατάσκοποςΧρόνου(Arc::clone(&κλήσεις))),
            1,
        )
        .expect("μὴ μηδενικὴ ταὐτότης"),
    );
    for μετὰ_προτέρου in [false, true] {
        let οἰκοδόμος = ΠρᾶξιςΟἰκοδόμος::νέος(
            Ἀδικία,
            Ἑκούσιον::Προβεβουλευμένον,
            περί("λόγος"),
            Arc::clone(&χρονιστής),
        )
        .ἕλξις(Ἕλξις::ΠρὸςἜλλειψιν)
        .φάσματα([ἨθικὸνΦάσμα::Ἀλαζονεία; 2]);
        let οἰκοδόμος = if μετὰ_προτέρου {
            οἰκοδόμος.μετὰ_προτέρου_χρόνου(χρονιστής.now(0))
        } else {
            οἰκοδόμος
        };
        let πρὸ = κλήσεις.load(Ordering::SeqCst);
        assert_eq!(
            οἰκοδόμος.οἰκοδομεῖν().err(),
            Some(ΠράξεωςΛάθος::ἝλξιςἌνευΜεσότητος),
        );
        assert_eq!(κλήσεις.load(Ordering::SeqCst), πρὸ + 1);
    }
}
