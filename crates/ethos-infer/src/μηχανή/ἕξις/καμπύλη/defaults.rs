use super::{HabituationCurve, HabituationCurveBuilder, UnitInterval};

impl HabituationCurve {
    /// Text-inspired model defaults; the source supplies no formula or constants.
    ///
    /// Every value is a model hyperparameter, not an Aristotelian quantity.
    /// Formation (`base_rate`, `firmness_gain`): like activities form
    /// dispositions (Β.1 1103b21-25) and the virtuous agent acts from a firm
    /// state (Β.4 1105a32-33); neither passage gives a rate. Direction
    /// (`unlike_firmness_weight`): «κατὰ γὰρ τὰς τούτων διαφορὰς ἀκολουθοῦσιν
    /// αἱ ἕξεις» (Β.1 1103b22-23), so a deed unlike the projected lean adds no
    /// firmness (0); 1 restores the direction-blind recurrence (R-32). Settledness
    /// (`floor_rate`, `dead_zone`): the floor makes a settled lean slow to cure
    /// and the dead zone decides when a lean is projected, which together set
    /// how soon R-14's adviser, reading its `μνήμη` of deeds, sees a disclosure
    /// and a healing sign. Composition (`primary_weight`, `support_weight`):
    /// the leader and co-engaged catalogue positions; the interim list is empty
    /// (R-10, R-44).
    pub const DEFAULT: Self = Self {
        base_rate: UnitInterval::trusted(0.34),
        floor_rate: UnitInterval::trusted(0.02),
        firmness_gain: UnitInterval::trusted(0.30),
        unlike_firmness_weight: UnitInterval::trusted(0.0),
        primary_weight: UnitInterval::trusted(1.0),
        support_weight: UnitInterval::trusted(0.5),
        dead_zone: UnitInterval::trusted(0.40),
    };

    /// Starts a builder at [`DEFAULT`](Self::DEFAULT).
    #[must_use]
    pub const fn builder() -> HabituationCurveBuilder {
        HabituationCurveBuilder::new()
    }
}

impl Default for HabituationCurve {
    fn default() -> Self {
        Self::DEFAULT
    }
}
