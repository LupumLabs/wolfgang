extern crate alloc;

use burn::record::RecorderError;

use super::CheckpointModel;

/// Σφάλματα τῆς μηχανῆς (burn). These cross the port boundary into the domain's
/// `ΒουλεύσεωςΛάθος` via the `From` impl below.
///
/// One failure mode for now: loading a checkpoint. A single-variant enum, like the
/// domain's sibling `ΣφραγῖδοςΛάθος`; no speculative variant is carried ahead of a
/// producer. A future typed compute failure (Slice 4 wires forward inference, which
/// can fault) would re-add a variant, named in English (a tensor is purely
/// computational, like `EMBED_DIM`, per the naming convention), once something
/// actually constructs it.
#[derive(Debug)]
pub enum ΜηχανῆςΛάθος {
    /// Ἀποτυχία τοῦ παραδείγματος: malformed weights or a missing/unreadable
    /// checkpoint file. Ἡ σφραγὶς οὐκέτι ἐνταῦθα ἐπαληθεύεται· τοῦτο τὸ ἔργον εἰς
    /// τὸν τομέα μετέστη (`Πρᾶξις::ἐπαληθεύειν`).
    ἈποτυχίαΠαραδείγματος {
        /// Model whose weights could not be loaded.
        model: CheckpointModel,
        /// Recorder failure.
        source: RecorderError,
    },
}

impl core::fmt::Display for ΜηχανῆςΛάθος {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ἈποτυχίαΠαραδείγματος { model, .. } => {
                write!(f, "{model} checkpoint load failed")
            }
        }
    }
}

impl std::error::Error for ΜηχανῆςΛάθος {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::ἈποτυχίαΠαραδείγματος { source, .. } => Some(source),
        }
    }
}

impl From<ΜηχανῆςΛάθος> for ethos::ἦθος::λάθη::ΒουλεύσεωςΛάθος {
    fn from(e: ΜηχανῆςΛάθος) -> Self {
        Self::ἈποτυχίαΒουλευτικοῦ {
            μήνυμα: format!("Μηχανή: {e}"),
        }
    }
}
