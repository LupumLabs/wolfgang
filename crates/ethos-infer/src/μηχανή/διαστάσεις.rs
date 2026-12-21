use core::num::NonZeroUsize;

use ethos::ἦθος::{ΑΡΙΘΜΟΣ_ΑΡΕΤΩΝ, ΑΡΙΘΜΟΣ_ΦΑΣΜΑΤΩΝ};

/// Μέγεθος τῆς ἐνθέσεως (ἔνθεσις) τὴν ὁποίαν ὁ «Περί» φέρει.
///
/// An ML hyperparameter, not an Aristotelian quantity, hence the English name.
/// It must agree with the length of the `Array1<f16>` the domain stores in
/// `Περί`.
pub const EMBED_DIM: usize = 10;

/// Πλῆθος τῶν ἠθικῶν φασμάτων, τὸ πλάτος τῆς τοῦ classifier ἐξόδου
/// (`ΑΡΙΘΜΟΣ_ΦΑΣΜΑΤΩΝ`: ἐννέα τριάδες καὶ ἡ δυὰς τῆς δικαιοσύνης).
pub const SPECTRUM_SIZE: usize = ΑΡΙΘΜΟΣ_ΦΑΣΜΑΤΩΝ;

/// Διάστασις τῆς κρυπτῆς καταστάσεως τῆς «Ἕξις»: δύο ἀριθμοὶ καθ' ἑκάστην ἀρετήν
/// (ῥοπὴ καὶ βεβαιότης), κατὰ τὸν `ΑΡΙΘΜΟΣ_ΑΡΕΤΩΝ`.
///
/// Hyperparameter of the deterministic `Ἑκτικόν` adapter, as `EMBED_DIM` is of the
/// `Βουλευτικόν` adapter; it sizes every `Ἕξις` a `Πράττων` forms with
/// [`super::ΜηχανικὸνἙκτικόν`].
pub const HEXIS_DIM: usize = 2 * ΑΡΙΘΜΟΣ_ΑΡΕΤΩΝ;

pub(super) const HEXIS_DIMENSION: NonZeroUsize = match NonZeroUsize::new(HEXIS_DIM) {
    Some(διάστασις) => διάστασις,
    None => panic!("HEXIS_DIM must be non-zero"),
};

/// Πλάτος τοῦ ἠθικοῦ σήματος (ἦθος tag) ὃ ὁ classifier παρὰ τὴν ἔνθεσιν δέχεται.
///
/// An ML feature-encoding width, not an Aristotelian quantity (English by the
/// convention, like `EMBED_DIM` and `HEXIS_DIM`). The projected ἦθος (the agent's
/// lean about the deliberated virtue) reaches the classifier as `ETHOS_TAG`
/// features appended to the `EMBED_DIM` ἔνθεσις. The classifier is wired over them
/// in Slice 4 (βλ. todos.adoc), so the width is reserved now, read then.
pub const ETHOS_TAG: usize = 2;

/// Πλάτος τῆς εἰσόδου τοῦ classifier: ἡ ἔνθεσις (`EMBED_DIM`) μετὰ τοῦ ἠθικοῦ
/// σήματος (`ETHOS_TAG`).
///
/// Half of the checkpoint *contract*, exactly as [`CLASSIFIER_HIDDEN`] is: a burn
/// `Record` stores weights, not shape, so the LSTM must be rebuilt at this input
/// width on load. Single-sourced here so [`super::EthicalClassifier::new`] and the
/// `ethos-train` batches cannot drift on the tag term (each formerly wrote a bare
/// `EMBED_DIM + 2`).
pub const CLASSIFIER_INPUT: usize = EMBED_DIM + ETHOS_TAG;

/// Πλάτος τῆς κρυπτῆς καταστάσεως τοῦ LSTM classifier.
///
/// An ML hyperparameter (English, no Aristotelian referent). It is half of the
/// checkpoint *contract*: a burn `Record` stores weights, not shape, so a model
/// loaded from a checkpoint must be rebuilt at the identical width. Single-sourced
/// here so `νέον`, `from_checkpoint`, and `ethos-train` cannot drift apart.
pub const CLASSIFIER_HIDDEN: NonZeroUsize = match NonZeroUsize::new(64) {
    Some(διάστασις) => διάστασις,
    None => panic!("CLASSIFIER_HIDDEN must be non-zero"),
};

/// Πλάτος τοῦ μέσου στρώματος τοῦ autoencoder. Hyperparameter, single-sourced for
/// the same reason as [`CLASSIFIER_HIDDEN`].
pub const AUTOENCODER_HIDDEN: NonZeroUsize = match NonZeroUsize::new(32) {
    Some(διάστασις) => διάστασις,
    None => panic!("AUTOENCODER_HIDDEN must be non-zero"),
};
