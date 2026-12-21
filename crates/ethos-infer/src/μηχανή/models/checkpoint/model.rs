/// Model artifact stored in a checkpoint.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckpointModel {
    /// Ethical-spectrum classifier weights.
    Classifier,
    /// Embedding autoencoder weights.
    Autoencoder,
}

impl core::fmt::Display for CheckpointModel {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Classifier => f.write_str("classifier"),
            Self::Autoencoder => f.write_str("autoencoder"),
        }
    }
}
