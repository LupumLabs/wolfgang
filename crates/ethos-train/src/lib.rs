//! `ethos-train`: trains the μηχανή models defined in `ethos-infer` under burn's
//! autodiff backend, and writes checkpoints that `ethos-infer` loads.
//!
//! Scope (Slice 5, first cut). This establishes the *checkpoint contract*, the
//! seam that unblocks Slice 4 (wiring the trained models into deliberation), on a
//! synthetic task: each model overfits one fixed random batch, proving the
//! forward → loss → backward → optimiser-step loop is wired, and that a checkpoint
//! written here round-trips losslessly into
//! `ΜηχανικὸνΒουλευτικόν::from_checkpoint`. Real datasets, a validation split, and
//! the burn `Learner`/metrics dashboard are deliberately deferred (there is no
//! domain training data yet); see `todos.adoc`, Slice 5.
//!
//! The Aristotelian reading: training is ἄσκησις/ἐθισμός, the habituation that
//! settles a faculty's ἕξις. The mechanics here answer to burn, so they are named
//! in English; the faculty they produce is read back through the Greek port.

#![forbid(unsafe_code)]

pub use ethos::ἦθος;
pub use ethos_infer::μηχανή;

/// Ὁ backend τῆς ἀσκήσεως (training): autodiff over `NdArray`. Inference uses the
/// plain `NdArray` backend; the model definitions are shared, and `.valid()`
/// projects a trained module onto the inference backend before checkpointing.
pub type TrainingBackend = burn::backend::Autodiff<burn::backend::NdArray>;

/// The backend the trained weights are projected onto before saving, so a
/// checkpoint's records match exactly what `ethos-infer` reconstructs on load.
type InferenceBackend = burn::backend::NdArray;

mod synthetic;
pub use self::synthetic::{
    CheckpointModel, LossHistory, TrainConfig, TrainConfigError, TrainError, TrainSummary,
    TrainingError, train_and_save, train_autoencoder, train_classifier,
};

#[cfg(test)]
mod tests;
