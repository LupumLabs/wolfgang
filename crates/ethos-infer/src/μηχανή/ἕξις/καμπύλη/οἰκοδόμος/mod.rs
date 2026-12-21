use super::HabituationCurve;

#[path = "κύρωσις.rs"]
mod κύρωσις;

#[path = "ὅροι.rs"]
mod ὅροι;

/// Builder for a validated [`HabituationCurve`].
#[derive(Debug, Clone, Copy)]
pub struct HabituationCurveBuilder {
    base_rate: f32,
    floor_rate: f32,
    firmness_gain: f32,
    unlike_firmness_weight: f32,
    primary_weight: f32,
    support_weight: f32,
    dead_zone: f32,
}

impl HabituationCurveBuilder {
    pub(super) const fn new() -> Self {
        Self {
            base_rate: HabituationCurve::DEFAULT.base_rate(),
            floor_rate: HabituationCurve::DEFAULT.floor_rate(),
            firmness_gain: HabituationCurve::DEFAULT.firmness_gain(),
            unlike_firmness_weight: HabituationCurve::DEFAULT.unlike_firmness_weight(),
            primary_weight: HabituationCurve::DEFAULT.primary_weight(),
            support_weight: HabituationCurve::DEFAULT.support_weight(),
            dead_zone: HabituationCurve::DEFAULT.dead_zone(),
        }
    }
}

impl Default for HabituationCurveBuilder {
    fn default() -> Self {
        Self::new()
    }
}
