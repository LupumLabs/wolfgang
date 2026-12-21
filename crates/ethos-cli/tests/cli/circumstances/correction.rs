use std::fs;

use super::super::{ethos, κείμενον};
use super::support::γεννᾶν_κλεῖδα;

#[test]
fn ὁ_σωφρονισμὸς_σφραγίζει_ἑκάστην_ἀπευθυνομένην_πρᾶξιν() {
    let (ἀποστολέως_ὁδός, _) = γεννᾶν_κλεῖδα("circumstances-correct");
    let (παραλήπτου_ὁδός, παραλήπτης) = γεννᾶν_κλεῖδα("circumstances-correct-to");
    let ἀποστολέως_ὁδός_str = ἀποστολέως_ὁδός.to_str().expect("UTF-8 temp path");

    let σωφρονισμός = ethos(&["correct", "--key", ἀποστολέως_ὁδός_str, "--to", &παραλήπτης]);
    assert!(
        σωφρονισμός.status.success(),
        "stderr: {}",
        κείμενον(σωφρονισμός.stderr)
    );
    let stdout = κείμενον(σωφρονισμός.stdout);
    assert_eq!(
        stdout.matches(&format!("πρὸς οὕς: {παραλήπτης}")).count(),
        27
    );
    assert_eq!(
        stdout
            .matches("καιρικόν (ἡ κρίσις τοῦ ὅτε): οὐδεμία κρίσις (0)")
            .count(),
        27
    );
    assert_eq!(stdout.matches("σφραγὶς ἐπαληθεύεται: ναί").count(), 27);

    let _ = fs::remove_file(ἀποστολέως_ὁδός);
    let _ = fs::remove_file(παραλήπτου_ὁδός);
}
