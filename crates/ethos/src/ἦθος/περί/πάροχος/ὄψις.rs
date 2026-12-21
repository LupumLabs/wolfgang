extern crate alloc;

use alloc::sync::Arc;

use minerva::kairos::DynClock as Χρονιστής;

use crate::ἦθος::{Βουλευτικόν, ΔημοσίαΚλείς};

use super::super::Ταὐτότης;
use super::ΠερὶΠάροχος;

impl ΠερὶΠάροχος {
    /// Τὸ βουλευτικὸν τοῦ παρόχου.
    #[must_use]
    pub const fn βουλευτικόν(&self) -> &Arc<dyn Βουλευτικόν> {
        &self.βουλευτικόν
    }

    #[must_use]
    pub const fn χρονιστής(&self) -> &Arc<Χρονιστής> {
        &self.χρονιστής
    }

    /// Ἡ ταὐτότης τοῦ σταθμοῦ, ἣν ὁ πάροχος φέρει.
    #[must_use]
    pub const fn ταὐτότης(&self) -> Ταὐτότης {
        self.ταὐτότης
    }

    /// Ἡ δημοσία κλεὶς δι' ἧς ἡ σφραγὶς ἐπαληθεύεται.
    #[must_use]
    pub fn δημοσία_κλείς(&self) -> ΔημοσίαΚλείς {
        self.κλείς.δημοσία()
    }
}
