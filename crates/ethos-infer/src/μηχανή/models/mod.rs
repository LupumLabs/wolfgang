//! Burn model definitions and checkpoint contract shared by training and inference.

mod autoencoder;
#[path = "checkpoint/mod.rs"]
mod checkpoint;
mod classifier;

pub use self::autoencoder::EmbeddingAutoencoder;
pub use self::checkpoint::{Checkpoint, CheckpointModel, CheckpointRecorder};
pub use self::classifier::EthicalClassifier;
