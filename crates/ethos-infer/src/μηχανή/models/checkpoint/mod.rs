use std::path::{Path, PathBuf};

#[path = "format.rs"]
mod format;
pub use self::format::CheckpointRecorder;

#[path = "model.rs"]
mod model;
pub use self::model::CheckpointModel;

/// Σημεῖον (checkpoint): the on-disk weight artifact shared by `ethos-train`
/// (writer) and `ethos-infer` (reader).
///
/// English-named: a checkpoint is burn plumbing with no Aristotelian referent. It
/// is the *contract* between training and inference, and a load succeeds only when
/// both sides agree on two things: the **format** ([`CheckpointRecorder`]) and the
/// **architecture** (`EMBED_DIM`, `CLASSIFIER_INPUT`, `CLASSIFIER_HIDDEN`,
/// `AUTOENCODER_HIDDEN`), since a burn `Record` carries weights but not shape. Both
/// are single-sourced in this module so the sides cannot drift. A checkpoint is a
/// directory holding one file per model (`classifier`, `autoencoder`); the recorder
/// appends its own extension.
#[derive(Debug, Clone)]
pub struct Checkpoint {
    dir: PathBuf,
}

impl Checkpoint {
    /// A checkpoint rooted at `dir`. Pure value; creating the directory on disk is
    /// the writer's concern (`ethos-train`), not construction's.
    #[must_use]
    pub fn new(dir: impl Into<PathBuf>) -> Self {
        Self { dir: dir.into() }
    }

    /// The directory the model files live in.
    #[must_use]
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Path stem for the classifier weights; the recorder appends the extension.
    #[must_use]
    pub fn classifier_path(&self) -> PathBuf {
        self.dir.join("classifier")
    }

    /// Path stem for the autoencoder weights; the recorder appends the extension.
    #[must_use]
    pub fn autoencoder_path(&self) -> PathBuf {
        self.dir.join("autoencoder")
    }

    /// The one recorder both sides must use to read or write this checkpoint.
    #[must_use]
    pub fn recorder() -> CheckpointRecorder {
        CheckpointRecorder::default()
    }
}
