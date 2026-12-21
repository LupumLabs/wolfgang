use core::num::NonZeroUsize;

use super::super::super::error::TrainConfigError;
use super::{LearningRate, TrainConfig};

impl TrainConfig {
    /// Creates a configuration whose tensor and optimiser inputs are valid.
    ///
    /// # Errors
    ///
    /// Returns [`TrainConfigError`] for a zero step count, a non-finite or
    /// non-positive learning rate, or a zero batch size.
    pub fn new(steps: usize, lr: f64, batch: usize, seed: u64) -> Result<Self, TrainConfigError> {
        let steps = NonZeroUsize::new(steps).ok_or(TrainConfigError::ZeroSteps)?;
        let lr = LearningRate::new(lr)?;
        let batch = NonZeroUsize::new(batch).ok_or(TrainConfigError::ZeroBatch)?;
        Ok(Self {
            steps,
            lr,
            batch,
            seed,
        })
    }
}

impl Default for TrainConfig {
    fn default() -> Self {
        Self {
            steps: NonZeroUsize::new(100).expect("nonzero literal"),
            lr: LearningRate::DEFAULT,
            batch: NonZeroUsize::new(16).expect("nonzero literal"),
            seed: 0,
        }
    }
}
