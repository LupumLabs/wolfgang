use super::super::super::error::TrainConfigError;

#[derive(Debug, Clone, Copy)]
pub(super) struct LearningRate(f64);

impl LearningRate {
    pub(super) const DEFAULT: Self = Self(1e-2);

    pub(super) fn new(value: f64) -> Result<Self, TrainConfigError> {
        if value.is_finite() && value > 0.0 {
            Ok(Self(value))
        } else {
            Err(TrainConfigError::InvalidLearningRate)
        }
    }

    pub(super) const fn get(self) -> f64 {
        self.0
    }
}
