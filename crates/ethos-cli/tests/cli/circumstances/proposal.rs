use std::fs;

use super::super::{ethos, κείμενον};
use super::support::γεννᾶν_κλεῖδα;

#[test]
fn πρότασις_χρῆται_ταῖς_αὐταῖς_περιστάσεσιν() {
    let (ἀποστολέως_ὁδός, _) = γεννᾶν_κλεῖδα("circumstances-proposal");
    let (παραλήπτου_ὁδός, παραλήπτης) = γεννᾶν_κλεῖδα("circumstances-proposal-to");
    let ἀποστολέως_ὁδός_str = ἀποστολέως_ὁδός.to_str().expect("UTF-8 temp path");

    let πρότασις = ethos(&[
        "endorse",
        "--key",
        ἀποστολέως_ὁδός_str,
        "--to",
        &παραλήπτης,
        "Ἀνδρεία",
        "1",
        "0",
    ]);
    assert!(
        πρότασις.status.success(),
        "stderr: {}",
        κείμενον(πρότασις.stderr)
    );
    let stdout = κείμενον(πρότασις.stdout);
    assert!(stdout.contains(&format!("πρὸς οὕς: {παραλήπτης}")));
    assert!(stdout.contains("καιρικόν (ἡ κρίσις τοῦ ὅτε): οὐδεμία κρίσις (0)"));

    let _ = fs::remove_file(ἀποστολέως_ὁδός);
    let _ = fs::remove_file(παραλήπτου_ὁδός);
}
