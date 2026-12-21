extern crate alloc;

use alloc::boxed::Box;
use alloc::vec;

use core::num::NonZeroUsize;
use half::f16;

use super::Σύμβολον;

/// Κρυπτὴ ἀνακυκλουμένη ἕξις, μόνῳ τῷ συμβόλῳ ἀναγνωστέα.
///
/// Τῶν ἕξεων τῆς ἀρχῆς κύριοί ἐσμεν, «καθ' ἕκαστα δὲ ἡ πρόσθεσις οὐ
/// γνώριμος, ὥσπερ ἐπὶ τῶν ἀρρωστιῶν» (Γ.5 1114b30-1115a2). Τοῦτο τῷ ἔχοντι
/// ἄγνωστον λέγει, οὐ τοῖς ἄλλοις κρυπτόν· τὸ ἀπὸ τῶν ἄλλων κρύπτειν, ἡ
/// ἀνακύκλωσις, καὶ ἡ διὰ συμβόλου πρόσοδος τοῦ παραδείγματός εἰσιν.
pub struct Ἕξις {
    λανθάνουσα: Box<[f16]>,
}

impl Ἕξις {
    pub(super) fn νέα(διάστασις: NonZeroUsize) -> Self {
        Self {
            λανθάνουσα: vec![f16::ZERO; διάστασις.get()].into_boxed_slice(),
        }
    }

    /// Ἡ διάστασις τῆς κρυπτῆς καταστάσεως.
    #[must_use]
    pub fn διάστασις(&self) -> usize {
        self.λανθάνουσα.len()
    }

    /// Ἡ ὠμὴ κρυπτὴ κατάστασις, ὑπὸ `Σύμβολον` φυλαττομένη.
    #[must_use]
    pub const fn λανθάνουσα(&self, _σύμβολον: &Σύμβολον) -> &[f16] {
        &self.λανθάνουσα
    }

    /// Μεταβάλλει τὰς τιμὰς τῆς κρυπτῆς καταστάσεως, τὴν διάστασιν φυλάττουσα.
    #[must_use]
    pub fn λανθάνουσα_mut(&mut self, _σύμβολον: &Σύμβολον) -> &mut [f16] {
        &mut self.λανθάνουσα
    }
}

impl core::fmt::Debug for Ἕξις {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Ἕξις")
            .field("διάστασις", &self.λανθάνουσα.len())
            .finish_non_exhaustive()
    }
}
