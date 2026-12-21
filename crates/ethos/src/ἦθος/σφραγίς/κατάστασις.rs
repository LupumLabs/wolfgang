use super::Σφραγίς;

/// Κατάστασις σφραγῖδος χωρίζουσα τὰς ἀσφραγίστους πράξεις τῶν ἐσφραγισμένων.
#[allow(private_bounds)]
pub trait ΚατάστασιςΣφραγῖδος: private::Sealed {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ἀσφράγιστος;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ἐσφραγισμένη(Σφραγίς);

impl Ἐσφραγισμένη {
    #[must_use]
    pub(in crate::ἦθος) const fn νέα(σφραγίς: Σφραγίς) -> Self {
        Self(σφραγίς)
    }

    #[must_use]
    pub(in crate::ἦθος) const fn σφραγίς(&self) -> &Σφραγίς {
        &self.0
    }
}

impl ΚατάστασιςΣφραγῖδος for Ἀσφράγιστος {}
impl ΚατάστασιςΣφραγῖδος for Ἐσφραγισμένη {}

mod private {
    pub trait Sealed {}
    impl Sealed for super::Ἀσφράγιστος {}
    impl Sealed for super::Ἐσφραγισμένη {}
}
