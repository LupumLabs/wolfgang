use minerva::metis::VersionVector;

use super::Κοινωνός;

impl Κοινωνός {
    /// Ἡ γνῶσις: τί ἑκάστου σταθμοῦ ἑώραται (παραχθέντα τε καὶ δεχθέντα).
    #[must_use]
    pub const fn γνῶσις(&self) -> &VersionVector {
        self.παραγωγός.knowledge()
    }

    /// Πλῆθος τῶν δεχθέντων ἀλλ' οὔπω παραληπτῶν συμβάντων.
    #[must_use]
    pub const fn ἐκκρεμῆ(&self) -> usize {
        self.ὑποδοχή.pending_len()
    }
}
