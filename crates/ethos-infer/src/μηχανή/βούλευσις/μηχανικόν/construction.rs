use burn::module::Module;
use burn::tensor::backend::Backend;
use spin::Mutex;

use super::super::super::λάθη::ΜηχανῆςΛάθος;
use super::super::super::{AUTOENCODER_HIDDEN, CLASSIFIER_HIDDEN, Checkpoint, CheckpointModel};
use super::{
    EmbeddingAutoencoder, EthicalClassifier, InferenceBackend, ΜηχανικὸνΒουλευτικόν
};

impl ΜηχανικὸνΒουλευτικόν {
    /// Καινοῖς καὶ τυχαίοις βάρεσιν οἰκοδομεῖ.
    #[must_use]
    pub fn νέον() -> Self {
        let device = <InferenceBackend as Backend>::Device::default();
        Self {
            classifier: Mutex::new(EthicalClassifier::new(CLASSIFIER_HIDDEN, &device)),
            refiner: Mutex::new(EmbeddingAutoencoder::new(AUTOENCODER_HIDDEN, &device)),
        }
    }

    /// Φορτώνει τὸ βουλευτικὸν ἐκ σημείου, τῇ κοινῇ τῶν παραδειγμάτων διατάξει.
    ///
    /// # Errors
    ///
    /// [`ΜηχανῆςΛάθος::ἈποτυχίαΠαραδείγματος`] ἐὰν βάρος μὴ παρῇ ἢ μὴ ὀρθῶς ἔχῃ.
    pub fn from_checkpoint(checkpoint: &Checkpoint) -> Result<Self, ΜηχανῆςΛάθος> {
        let device = <InferenceBackend as Backend>::Device::default();
        let recorder = Checkpoint::recorder();
        let classifier = EthicalClassifier::new(CLASSIFIER_HIDDEN, &device)
            .load_file(checkpoint.classifier_path(), &recorder, &device)
            .map_err(|source| {
                ΜηχανῆςΛάθος::ἈποτυχίαΠαραδείγματος {
                    model: CheckpointModel::Classifier,
                    source,
                }
            })?;
        let refiner = EmbeddingAutoencoder::new(AUTOENCODER_HIDDEN, &device)
            .load_file(checkpoint.autoencoder_path(), &recorder, &device)
            .map_err(|source| {
                ΜηχανῆςΛάθος::ἈποτυχίαΠαραδείγματος {
                    model: CheckpointModel::Autoencoder,
                    source,
                }
            })?;
        Ok(Self {
            classifier: Mutex::new(classifier),
            refiner: Mutex::new(refiner),
        })
    }
}
