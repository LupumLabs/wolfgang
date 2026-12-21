/// Invalid synthetic-training configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TrainConfigError {
    /// A run must contain at least one optimiser step.
    ZeroSteps,
    /// Adam requires a finite, strictly positive learning rate.
    InvalidLearningRate,
    /// A tensor batch must contain at least one row.
    ZeroBatch,
}

impl core::fmt::Display for TrainConfigError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ZeroSteps => f.write_str("training steps must be non-zero"),
            Self::InvalidLearningRate => f.write_str("learning rate must be finite and positive"),
            Self::ZeroBatch => f.write_str("training batch must be non-zero"),
        }
    }
}

impl std::error::Error for TrainConfigError {}
