use crate::ἦθος::ἨθικὸνΦάσμα;

pub(super) struct Ἀναγνώστης<'α> {
    λοιπόν: &'α [u8],
}

impl<'α> Ἀναγνώστης<'α> {
    pub(super) const fn νέος(ὀκτάδες: &'α [u8]) -> Self {
        Self {
            λοιπόν: ὀκτάδες
        }
    }

    /// Λαμβάνει τοσαύτας ὀκτάδας ἐκ τῆς ἀρχῆς, προχωροῦντος τοῦ λοιποῦ.
    pub(super) const fn τεμάχιον(&mut self, μῆκος: usize) -> Option<&'α [u8]> {
        if self.λοιπόν.len() < μῆκος {
            return None;
        }
        let (τεμάχιον, οὐρά) = self.λοιπόν.split_at(μῆκος);
        self.λοιπόν = οὐρά;
        Some(τεμάχιον)
    }

    pub(super) const fn λοιπὸν_μῆκος(&self) -> usize {
        self.λοιπόν.len()
    }

    pub(super) const fn τετελεύτηκεν(&self) -> bool {
        self.λοιπόν.is_empty()
    }

    /// Πλῆθος u64 BE, εἰς `usize` (None ἐὰν ὑπερβαίνῃ).
    pub(super) fn πλῆθος(&mut self) -> Option<usize> {
        let ὀκτάδες: [u8; 8] = self.τεμάχιον(8)?.try_into().ok()?;
        usize::try_from(u64::from_be_bytes(ὀκτάδες)).ok()
    }

    /// Τμῆμα προθεματισμένον τῷ μήκει, ὡς ἔγκυρον UTF-8.
    pub(super) fn κείμενον(&mut self) -> Option<&'α str> {
        let μῆκος = self.πλῆθος()?;
        core::str::from_utf8(self.τεμάχιον(μῆκος)?).ok()
    }

    /// Φάσμα ἐκ τοῦ ὀνόματος αὐτοῦ (ὡς ἐσφραγίσθη)· ἄγνωστον ὄνομα = παραμόρφωσις.
    pub(super) fn φάσμα(&mut self) -> Option<ἨθικὸνΦάσμα> {
        ἨθικὸνΦάσμα::ἀπὸ_ὀνόματος(self.κείμενον()?)
    }
}
