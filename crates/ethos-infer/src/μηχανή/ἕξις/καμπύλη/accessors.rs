use super::HabituationCurve;

impl HabituationCurve {
    /// Settling rate of an unfirm disposition (formation, Β.1 1103b21-25); a
    /// model hyperparameter, see [`DEFAULT`](Self::DEFAULT).
    #[must_use]
    pub const fn base_rate(self) -> f32 {
        self.base_rate.get()
    }

    /// Nonzero settling rate of a fully firm disposition (settledness, R-14);
    /// a model hyperparameter.
    #[must_use]
    pub const fn floor_rate(self) -> f32 {
        self.floor_rate.get()
    }

    /// Firmness gained per deed (Β.4 1105a32-33 names firmness, not its
    /// growth); a model hyperparameter.
    #[must_use]
    pub const fn firmness_gain(self) -> f32 {
        self.firmness_gain.get()
    }

    /// Share of [`firmness_gain`](Self::firmness_gain) added by an unlike deed,
    /// one whose kind differs from its row's projected kind before the update
    /// (direction, Β.1 1103b22-23); 0 by default, 1 the direction-blind
    /// recurrence. Like deeds always gain in full; a model hyperparameter.
    #[must_use]
    pub const fn unlike_firmness_weight(self) -> f32 {
        self.unlike_firmness_weight.get()
    }

    /// Weight of the deed's leader (composition, R-10); a model hyperparameter.
    #[must_use]
    pub const fn primary_weight(self) -> f32 {
        self.primary_weight.get()
    }

    /// Weight of each co-engaged catalogue position, at most the leader's.
    /// A model hyperparameter (R-10, R-44).
    #[must_use]
    pub const fn support_weight(self) -> f32 {
        self.support_weight.get()
    }

    /// Lean magnitude below which the projection reports the mean
    /// (settledness, R-14); a model hyperparameter.
    #[must_use]
    pub const fn dead_zone(self) -> f32 {
        self.dead_zone.get()
    }
}
