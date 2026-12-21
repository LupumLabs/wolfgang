use spin::Mutex;

use super::super::{EmbeddingAutoencoder, EthicalClassifier, InferenceBackend};

#[path = "accessors.rs"]
mod accessors;
#[path = "construction.rs"]
mod construction;

/// Μηχανικὸν Βουλευτικόν: ἡ διὰ μηχανῆς ἐφαρμογὴ τοῦ «Βουλευτικόν».
///
/// Τὰ παραδείγματα ὑπὸ `spin::Mutex` κεῖται, ἐπεὶ τὸ τοῦ burn `Param` `Send` μέν,
/// `Sync` δ' οὔκ ἐστιν, ἡ δὲ θύρα ἄμφω ἀπαιτεῖ.
#[derive(Debug)]
pub struct ΜηχανικὸνΒουλευτικόν {
    classifier: Mutex<EthicalClassifier<InferenceBackend>>,
    refiner: Mutex<EmbeddingAutoencoder<InferenceBackend>>,
}
