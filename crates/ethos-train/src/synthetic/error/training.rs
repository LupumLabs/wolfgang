use core::num::NonZeroUsize;

use ethos_infer::μηχανή::CheckpointModel;

/// Numerical failure while training a model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TrainingError {
    /// The objective produced NaN or infinity.
    NonFiniteLoss {
        /// Model whose objective diverged.
        model: CheckpointModel,
        /// One-based optimiser step whose loss was invalid.
        step: NonZeroUsize,
    },
}

impl core::fmt::Display for TrainingError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::NonFiniteLoss { model, step } => {
                write!(f, "{model} loss became non-finite at step {step}")
            }
        }
    }
}

impl std::error::Error for TrainingError {}
