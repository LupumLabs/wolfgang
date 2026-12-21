use super::HabituationCurveBuilder;

impl HabituationCurveBuilder {
    #[must_use]
    pub const fn base_rate(mut self, value: f32) -> Self {
        self.base_rate = value;
        self
    }

    #[must_use]
    pub const fn floor_rate(mut self, value: f32) -> Self {
        self.floor_rate = value;
        self
    }

    #[must_use]
    pub const fn firmness_gain(mut self, value: f32) -> Self {
        self.firmness_gain = value;
        self
    }

    #[must_use]
    pub const fn unlike_firmness_weight(mut self, value: f32) -> Self {
        self.unlike_firmness_weight = value;
        self
    }

    #[must_use]
    pub const fn primary_weight(mut self, value: f32) -> Self {
        self.primary_weight = value;
        self
    }

    #[must_use]
    pub const fn support_weight(mut self, value: f32) -> Self {
        self.support_weight = value;
        self
    }

    #[must_use]
    pub const fn dead_zone(mut self, value: f32) -> Self {
        self.dead_zone = value;
        self
    }
}
