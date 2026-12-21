use super::{ethos, κείμενον, ὁδὸς_ἀναγραφῆς};

#[test]
fn ἀναθεωρεῖ_τὴν_κυρίαν_ὄψιν() {
    let ὁδός = ὁδὸς_ἀναγραφῆς("retract");
    let ὁδός_str = ὁδός.to_str().expect("UTF-8 temp path");

    let ἔξοδος = ethos(&["retract", "--ledger", ὁδός_str, "Ἀνδρεία", "2", "0", "1"]);

    assert!(
        ἔξοδος.status.success(),
        "stderr: {}",
        κείμενον(ἔξοδος.stderr)
    );
    let stdout = κείμενον(ἔξοδος.stdout);
    assert!(stdout.contains("κύρωσις πρὶν ἀναίρεσιν:\n  κυρία: ναί"));
    assert!(stdout.contains("κύρωσις μετὰ ἀναίρεσιν:\n  κυρία: οὔ"));
    assert!(stdout.contains("1 ἀναιρέσεις κατεγράφησαν"));

    let _ = std::fs::remove_file(ὁδός);
}

#[test]
fn ἀπορρίπτει_πλείους_ἀναιρέσεις_ἢ_ἐπικυρώσεις() {
    let ἔξοδος = ethos(&["retract", "Ἀνδρεία", "1", "0", "2"]);

    assert!(!ἔξοδος.status.success());
    let stderr = κείμενον(ἔξοδος.stderr);
    assert!(stderr.contains("πλείους ἀναιροῦντες"));
}
