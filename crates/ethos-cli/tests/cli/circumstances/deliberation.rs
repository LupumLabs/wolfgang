use std::fs;

use super::super::{ethos, κείμενον};
use super::support::γεννᾶν_κλεῖδα;

#[test]
fn φυλαττομένη_ταὐτότης_σφραγίζει_τοὺς_πρὸς_οὓς_καὶ_τὸ_καιρικόν() {
    let (ἀποστολέως_ὁδός, _) = γεννᾶν_κλεῖδα("circumstances-sender");
    let (παραλήπτου_ὁδός, παραλήπτης) = γεννᾶν_κλεῖδα("circumstances-recipient");
    let ἀποστολέως_ὁδός_str = ἀποστολέως_ὁδός.to_str().expect("UTF-8 temp path");

    let βούλευσις = ethos(&[
        "deliberate",
        "--station",
        "17",
        "--key",
        ἀποστολέως_ὁδός_str,
        "--to",
        &παραλήπτης.to_uppercase(),
        "Ἀνδρεία",
        "βοηθεῖν",
    ]);
    assert!(
        βούλευσις.status.success(),
        "stderr: {}",
        κείμενον(βούλευσις.stderr)
    );
    let stdout = κείμενον(βούλευσις.stdout);
    assert!(stdout.contains(&format!("πρὸς οὕς: {παραλήπτης}")));
    assert!(stdout.contains("καιρικόν (ἡ κρίσις τοῦ ὅτε): οὐδεμία κρίσις (0)"));
    assert!(stdout.contains("συμπαρόντα φάσματα: οὐδέν"));
    assert!(!stdout.contains("τὰ πρὸς τὸ τέλος"));
    assert!(stdout.contains("σφραγὶς ἐπαληθεύεται: ναί"));

    let _ = fs::remove_file(ἀποστολέως_ὁδός);
    let _ = fs::remove_file(παραλήπτου_ὁδός);
}
