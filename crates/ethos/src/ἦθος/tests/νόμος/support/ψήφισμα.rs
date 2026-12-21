use minerva::kairos::{Clock, Kairos, TickCounter};

use super::πρᾶξις::πεπραγμένον;
use super::ἐπικύρωσις::ἄφεσις;
use crate::ἦθος::νόμος::Ψήφισμα;
use crate::ἦθος::{ΠερὶΠάροχος, ἨθικὸνΦάσμα};

pub(in super::super) fn ὡρολόγιον() -> Clock<TickCounter> {
    Clock::with_default_config(TickCounter::new(), 1).expect("μὴ μηδενικὴ ταὐτότης")
}

pub(in super::super) fn κύριον_ψήφισμα(
    π: &ΠερὶΠάροχος,
    ὕλη: &str,
    ἡγεμονικόν: ἨθικὸνΦάσμα,
    μερίδες: (u8, u8),
    χρόνος: Kairos,
) -> Ψήφισμα {
    let τεκμήριον = πεπραγμένον(π, ὕλη, ἡγεμονικόν);
    let σφραγίς = *τεκμήριον.σφραγίς();
    let πρότασις = ἄφεσις(&σφραγίς, μερίδες.0, μερίδες.1, χρόνος);
    Ψήφισμα::νέον(τεκμήριον, πρότασις).expect("κύριον ψήφισμα")
}
