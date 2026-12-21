use burn::record::RecorderError;
use ethos_infer::μηχανή::CheckpointModel;

use super::TrainingError;

/// Σφάλματα τῆς ἀσκήσεως: failures while writing a checkpoint (directory creation,
/// numerical divergence, or the burn recorder).
#[derive(Debug)]
pub enum TrainError {
    /// The checkpoint directory could not be created.
    CreateDirectory(std::io::Error),
    /// The burn recorder failed to serialise the named model.
    WriteCheckpoint {
        /// Model whose weights could not be written.
        model: CheckpointModel,
        /// Recorder failure.
        source: RecorderError,
    },
    /// Model training diverged before persistence.
    Training(TrainingError),
}

impl core::fmt::Display for TrainError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::CreateDirectory(_) => f.write_str("checkpoint directory creation failed"),
            Self::WriteCheckpoint { model, .. } => write!(f, "{model} checkpoint write failed"),
            Self::Training(source) => write!(f, "training failed: {source}"),
        }
    }
}

impl std::error::Error for TrainError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::CreateDirectory(source) => Some(source),
            Self::WriteCheckpoint { source, .. } => Some(source),
            Self::Training(source) => Some(source),
        }
    }
}

impl From<TrainingError> for TrainError {
    fn from(source: TrainingError) -> Self {
        Self::Training(source)
    }
}
