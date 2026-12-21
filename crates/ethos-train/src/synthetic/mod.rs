mod batch;
mod error;
#[path = "loops/mod.rs"]
mod loops;
#[path = "types/mod.rs"]
mod types;

pub use ethos_infer::μηχανή::CheckpointModel;

pub use self::error::{TrainConfigError, TrainError, TrainingError};
pub use self::loops::{train_and_save, train_autoencoder, train_classifier};
pub use self::types::{LossHistory, TrainConfig, TrainSummary};
