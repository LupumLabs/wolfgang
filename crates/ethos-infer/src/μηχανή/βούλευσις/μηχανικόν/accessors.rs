use spin::MutexGuard;

use super::{
    EmbeddingAutoencoder, EthicalClassifier, InferenceBackend, ΜηχανικὸνΒουλευτικόν
};

impl ΜηχανικὸνΒουλευτικόν {
    /// Τὸ τοῦ ἠθικοῦ φάσματος παράδειγμα κεκλεισμένον.
    #[must_use]
    pub fn classifier(&self) -> MutexGuard<'_, EthicalClassifier<InferenceBackend>> {
        self.classifier.lock()
    }

    /// Ὁ αὐτοκωδικοποιητὴς τῆς ἐνθέσεως κεκλεισμένος.
    #[must_use]
    pub fn refiner(&self) -> MutexGuard<'_, EmbeddingAutoencoder<InferenceBackend>> {
        self.refiner.lock()
    }
}
