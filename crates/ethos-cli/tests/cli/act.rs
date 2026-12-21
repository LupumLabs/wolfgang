use super::{ethos, κείμενον};

#[test]
fn δείκνυσι_τὸν_κανόνα_τῆς_κρίσεως() {
    let ἔξοδος = ethos(&["act", "Δικαιοσύνη", "Ἀνδρεία", "Σωφροσύνη"]);

    assert!(
        ἔξοδος.status.success(),
        "stderr: {}",
        κείμενον(ἔξοδος.stderr)
    );
    let stdout = κείμενον(ἔξοδος.stdout);
    assert!(stdout.contains("κρίσις κατὰ τὸν κανόνα:"));
    assert!(stdout.contains(
        "ὅρια: πράξεις 3 · συνέπεια 80/100 · εὖρος 2 · ἀπαρίθμησις μόνα τὰ προβεβουλευμένα"
    ));
    assert!(stdout.contains("πληροῖ τὸν κανόνα:"));
    assert!(stdout.contains("· παραλελειμμένα: 0"));
}

#[test]
fn κενὰ_τέλη_δείκνυσι_τοὺς_πρὸς_οὕς() {
    let ἔξοδος = ethos(&["act"]);

    assert!(!ἔξοδος.status.success());
    assert_eq!(
        κείμενον(ἔξοδος.stderr),
        "ethos: χρῆσις: ethos act [--station N] [--key ὁδός] [--to κλείς]… <φάσμα> [<φάσμα>…]\n"
    );
}
