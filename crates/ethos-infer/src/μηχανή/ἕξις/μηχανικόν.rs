use super::HabituationCurve;

/// Μηχανικὸν Ἑκτικόν: ἡ διὰ μηχανῆς ἐφαρμογὴ τοῦ «Ἑκτικόν».
///
/// Ἡ κρυπτὴ κατάστασις δύο ἀριθμοὺς καθ' ἑκάστην ἀρετὴν φέρει: ῥοπὴν καὶ βεβαιότητα.
#[derive(Debug, Clone, Copy)]
pub struct ΜηχανικὸνἙκτικόν {
    curve: HabituationCurve,
}

impl ΜηχανικὸνἙκτικόν {
    /// Μετὰ τῆς προκαθωρισμένης καμπύλης ([`HabituationCurve::DEFAULT`]).
    #[must_use]
    pub const fn νέον() -> Self {
        Self {
            curve: HabituationCurve::DEFAULT,
        }
    }

    /// Μετὰ ῥητῆς καμπύλης.
    #[must_use]
    pub const fn μετὰ_καμπύλης(curve: HabituationCurve) -> Self {
        Self { curve }
    }

    /// Ἡ καμπύλη ἣ τὴν ἀνακύκλωσιν ὁρίζει.
    #[must_use]
    pub const fn καμπύλη(&self) -> HabituationCurve {
        self.curve
    }
}
