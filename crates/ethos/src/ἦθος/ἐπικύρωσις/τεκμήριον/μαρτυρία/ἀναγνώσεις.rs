use crate::ἦθος::{ΔημοσίαΚλείς, Σφραγίς};

use super::Μαρτυρία;

impl Μαρτυρία {
    /// Ἡ δημοσία κλεὶς τοῦ μαρτυροῦντος.
    #[must_use]
    pub const fn μερίς(&self) -> ΔημοσίαΚλείς {
        self.μερίς
    }

    #[must_use]
    pub(in crate::ἦθος::ἐπικύρωσις) const fn σφραγίς(
        &self,
    ) -> &Σφραγίς {
        &self.σφραγίς
    }
}
