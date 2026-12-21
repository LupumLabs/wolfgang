use super::{ethos, κείμενον};

#[test]
fn ἡ_βαρυτέρα_κύρωσις_ἵσταται_ὡς_νόμος() {
    let ἔξοδος = ethos(&["enact", "Ἀνδρεία", "Σωφροσύνη"]);

    assert!(
        ἔξοδος.status.success(),
        "stderr: {}",
        κείμενον(ἔξοδος.stderr)
    );
    let stdout = κείμενον(ἔξοδος.stdout);
    // Ἀμφότεραι ἐπιτελοῦνται ἅπαξ· ἡ πρώτη ἵσταται, εἶτα ἡ βαρυτέρα κρατεῖ.
    assert!(stdout.contains("2 προτάσεις ἐπετελέσθησαν"));
    assert!(
        stdout.contains("ἡγεμονικόν Ἀνδρεία (βάρος 6 · σοφοὶ 2 · πολλοὶ 0) — ἵσταται ὡς νόμος")
    );
    assert!(
        stdout.contains("ἡγεμονικόν Σωφροσύνη (βάρος 8 · σοφοὶ 2 · πολλοὶ 2) — ἵσταται ὡς νόμος")
    );
    assert!(stdout.contains("νόμος περὶ «τὰ τῆς πόλεως»: ἡγεμονικόν Σωφροσύνη"));
    assert!(stdout.contains("βάρος 8"));
    assert!(stdout.contains("ἐν τῷ παραδείγματι τῷ πολίτῃ τέλος"));
}

#[test]
fn ἀπορρίπτει_μὴ_ἀρετήν() {
    let ἔξοδος = ethos(&["enact", "Ἀνδρεία", "Θρασύτης"]);

    assert!(!ἔξοδος.status.success());
    let stderr = κείμενον(ἔξοδος.stderr);
    assert!(stderr.contains("οὐκ ἔστιν ἀρετή"));
}

#[test]
fn ἀπαιτεῖ_δύο_ἀρετάς() {
    let ἔξοδος = ethos(&["enact", "Ἀνδρεία"]);

    assert!(!ἔξοδος.status.success());
    let stderr = κείμενον(ἔξοδος.stderr);
    assert!(stderr.contains("χρῆσις: ethos enact"));
}
