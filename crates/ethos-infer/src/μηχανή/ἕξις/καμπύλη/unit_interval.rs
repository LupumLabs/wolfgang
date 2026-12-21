use super::{HabituationCurveError, HabituationParameter};

#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct UnitInterval(f32);

impl UnitInterval {
    pub(super) const fn trusted(value: f32) -> Self {
        Self(value)
    }

    pub(super) fn new(
        parameter: HabituationParameter,
        value: f32,
    ) -> Result<Self, HabituationCurveError> {
        if (0.0..=1.0).contains(&value) {
            Ok(Self(value))
        } else {
            Err(HabituationCurveError::OutOfRange { parameter, value })
        }
    }

    pub(super) const fn get(self) -> f32 {
        self.0
    }
}
