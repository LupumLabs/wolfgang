use std::error::Error;

use crate::μηχανή::λάθη::ΜηχανῆςΛάθος;
use crate::μηχανή::{Checkpoint, CheckpointModel, ΜηχανικὸνΒουλευτικόν};

#[test]
fn λεῖπον_παράδειγμα_διακρίνει_τὸ_μοντέλον_καὶ_φέρει_τὴν_αἰτίαν() {
    let dir = std::env::temp_dir().join(format!("ethos-infer-missing-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let checkpoint = Checkpoint::new(&dir);

    let error = ΜηχανικὸνΒουλευτικόν::from_checkpoint(&checkpoint).expect_err("λεῖπον παράδειγμα");

    assert!(matches!(
        &error,
        ΜηχανῆςΛάθος::ἈποτυχίαΠαραδείγματος {
            model: CheckpointModel::Classifier,
            ..
        }
    ));
    assert!(error.source().is_some());
    assert_eq!(error.to_string(), "classifier checkpoint load failed");
    assert_eq!(
        ethos::ἦθος::λάθη::ΒουλεύσεωςΛάθος::from(error),
        ethos::ἦθος::λάθη::ΒουλεύσεωςΛάθος::ἈποτυχίαΒουλευτικοῦ {
            μήνυμα: "Μηχανή: classifier checkpoint load failed".into(),
        }
    );
    let _ = std::fs::remove_dir_all(dir);
}
