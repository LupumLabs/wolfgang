use ed25519_dalek::{Signature, Signer, SigningKey};
use zeroize::Zeroize;

use super::super::Σφραγίς;
use super::ΔημοσίαΚλείς;

/// Ἰδία κλεὶς Ed25519, ᾗ ὁ πάροχος ὑπογράφει.
#[derive(Clone)]
pub struct ἸδίαΚλείς(SigningKey);

impl core::fmt::Debug for ἸδίαΚλείς {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_tuple("ἸδίαΚλείς").field(&"<κρυπτόν>").finish()
    }
}

impl ἸδίαΚλείς {
    /// Ἐκ σπέρματος τριάκοντα δύο ὀκτάδων.
    #[must_use]
    pub fn ἀπὸ_σπέρματος(mut σπέρμα: [u8; 32]) -> Self {
        let κλείς = SigningKey::from_bytes(&σπέρμα);
        σπέρμα.zeroize();
        Self(κλείς)
    }

    /// Ἡ ἀντίστοιχος δημοσία κλείς.
    #[must_use]
    pub fn δημοσία(&self) -> ΔημοσίαΚλείς {
        ΔημοσίαΚλείς::ἀπὸ_κλειδός(self.0.verifying_key())
    }

    pub(in crate::ἦθος) fn ὑπογράφειν(
        &self, μήνυμα: &[u8]
    ) -> Σφραγίς {
        let ὑπογραφή: Signature = self.0.sign(μήνυμα);
        Σφραγίς::ἀπὸ_ὀκτάδων(ὑπογραφή.to_bytes())
    }
}
