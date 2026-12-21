use ed25519_dalek::{Signature, VerifyingKey};

use super::super::Σφραγίς;
use crate::ἦθος::λάθη::ΣφραγῖδοςΛάθος;

/// Δημοσία κλεὶς Ed25519, ᾗ ἡ ὑπογραφὴ ἐπαληθεύεται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ΔημοσίαΚλείς(VerifyingKey);

impl ΔημοσίαΚλείς {
    pub(super) const fn ἀπὸ_κλειδός(κλείς: VerifyingKey) -> Self {
        Self(κλείς)
    }

    /// Ἀνασυνιστᾷ δημοσίαν κλεῖδα ἐκ τριάκοντα δύο ὀκτάδων.
    ///
    /// # Errors
    ///
    /// `ΣφραγῖδοςΛάθος::ἌκυροςΚλείς` ἐὰν αἱ ὀκτάδες μὴ κύριον σημεῖον ἀποτελῶσιν.
    pub fn ἀπὸ_ὀκτάδων(
        ὀκτάδες: [u8; 32],
    ) -> Result<Self, ΣφραγῖδοςΛάθος> {
        VerifyingKey::from_bytes(&ὀκτάδες)
            .map(Self)
            .map_err(|_| ΣφραγῖδοςΛάθος::ἌκυροςΚλείς)
    }

    /// Αἱ τριάκοντα δύο ὀκτάδες τῆς δημοσίας κλειδός.
    #[must_use]
    pub fn ὀκτάδες(&self) -> [u8; 32] {
        self.0.to_bytes()
    }

    #[must_use]
    pub(in crate::ἦθος) fn ἐπαληθεύειν(
        &self,
        μήνυμα: &[u8],
        σφραγίς: &Σφραγίς,
    ) -> bool {
        let ὑπογραφή = Signature::from_bytes(σφραγίς.ὀκτάδες());
        self.0.verify_strict(μήνυμα, &ὑπογραφή).is_ok()
    }
}
