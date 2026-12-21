use plethos::pinax::{Event, EventSequence};

use super::ἀνοῖξαι_πίνακα;
use crate::κοινά::πάροχος_μετὰ_σταθμοῦ;

#[test]
fn συγκρουόμεναι_ἐγγραφαὶ_ἀπορρίπτονται_μετὰ_τῆς_ὁδοῦ() {
    let ὁδός = std::env::temp_dir().join(format!(
        "ethos-cli-conflicting-restore-{}.pinax",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&ὁδός);
    let πάροχος = πάροχος_μετὰ_σταθμοῦ(1).expect("πάροχος");
    let πρώτη = Event {
        struct_id: 7,
        sequence: EventSequence::new(0).expect("ἐντὸς τῆς τοῦ ὁρίζοντος βάσεως"),
        kairos: πάροχος.χρονιστής().now(0),
        data: b"alpha".to_vec(),
        provenance: None,
    };
    let mut δευτέρα = πρώτη.clone();
    δευτέρα.data = b"beta".to_vec();
    let mut ὀκτάδες = πρώτη.to_bytes();
    ὀκτάδες.extend_from_slice(&δευτέρα.to_bytes());
    std::fs::write(&ὁδός, ὀκτάδες).expect("γραφή συγκρουομένων ἐγγραφῶν");

    let σφάλμα = match ἀνοῖξαι_πίνακα(Some(&ὁδός), &πάροχος) {
        Ok(_) => panic!("αἱ συγκρουόμεναι ἐγγραφαὶ οὐκ ἔδει ἀνακτηθῆναι"),
        Err(σφάλμα) => σφάλμα,
    };
    assert!(σφάλμα.contains("ἀνάκτησις πίνακος"));
    assert!(σφάλμα.contains(&ὁδός.display().to_string()));

    std::fs::remove_file(&ὁδός).expect("κάθαρσις ἀναγραφῆς");
}
