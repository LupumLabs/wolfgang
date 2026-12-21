extern crate alloc;

use alloc::sync::Arc;

use minerva::kairos::Kairos;

use crate::ἦθος::{Περί, ἨθικὸνΦάσμα};

use super::Γνώμη;

impl Γνώμη {
    /// Τὸ φαινόμενον τέλος (τυπο-ἀπεσβεσμένον ὡς φάσμα).
    #[must_use]
    pub const fn φαινόμενον_τέλος(&self) -> ἨθικὸνΦάσμα {
        self.φαινόμενον_τέλος
    }

    /// Τὰ συμπαρόντα φάσματα ὡς φαινόμενα, οὐ τὰ πρὸς τὰ τέλη.
    #[must_use]
    pub const fn φαινόμενα_φάσματα(&self) -> &[ἨθικὸνΦάσμα] {
        &self.φαινόμενα_φάσματα
    }

    #[must_use]
    pub const fn χρόνος(&self) -> &Kairos {
        &self.χρόνος
    }

    #[must_use]
    pub const fn περί(&self) -> &Arc<Περί> {
        &self.περί
    }
}
