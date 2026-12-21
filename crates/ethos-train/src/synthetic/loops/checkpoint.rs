use burn::module::Module;

use ethos_infer::μηχανή::Checkpoint;

use super::super::CheckpointModel;
use super::super::error::TrainError;
use super::super::types::{TrainConfig, TrainSummary};
use super::{train_autoencoder, train_classifier};

/// Trains both models and writes them to `checkpoint`, creating the directory if
/// needed. The files written are exactly what
/// `ΜηχανικὸνΒουλευτικόν::from_checkpoint` reads back.
///
/// # Errors
///
/// [`TrainError::CreateDirectory`] if the checkpoint directory cannot be created;
/// [`TrainError::Training`] if either objective becomes non-finite;
/// [`TrainError::WriteCheckpoint`] if a model fails to serialise.
pub fn train_and_save(
    config: &TrainConfig,
    checkpoint: &Checkpoint,
) -> Result<TrainSummary, TrainError> {
    std::fs::create_dir_all(checkpoint.dir()).map_err(TrainError::CreateDirectory)?;
    let recorder = Checkpoint::recorder();

    let (classifier, c_losses) = train_classifier(config)?;
    let (autoencoder, a_losses) = train_autoencoder(config)?;

    classifier
        .save_file(checkpoint.classifier_path(), &recorder)
        .map_err(|source| TrainError::WriteCheckpoint {
            model: CheckpointModel::Classifier,
            source,
        })?;
    autoencoder
        .save_file(checkpoint.autoencoder_path(), &recorder)
        .map_err(|source| TrainError::WriteCheckpoint {
            model: CheckpointModel::Autoencoder,
            source,
        })?;

    Ok(TrainSummary::new(&c_losses, &a_losses))
}
