use super::{ethos, κείμενον};

#[test]
fn δείκνυσι_διαστροφὴν_σωφρονισμὸν_καὶ_ἴασιν() {
    let ἔξοδος = ethos(&["correct"]);

    assert!(
        ἔξοδος.status.success(),
        "stderr: {}",
        κείμενον(ἔξοδος.stderr)
    );
    let stdout = κείμενον(ἔξοδος.stdout);
    assert!(stdout.contains("διαστροφή:\n  1. τέλος Ἀλαζονεία → πραγματωθὲν Ἀλαζονεία"));
    assert!(stdout.contains("σωφρονισμός:"));
    // Τὸ διορθωτικὸν ἔργον τὸ μέσον ὡς τέλος δηλοῖ, τὴν δ' ἕλξιν χωρίς (R-31).
    assert!(stdout.contains("4. τέλος Ἀλήθεια · ἕλξις πρὸς ἔλλειψιν → πραγματωθὲν Ἀλήθεια"));
    assert!(!stdout.contains("τέλος Εἰρωνεία"));
    assert!(stdout.contains("27. τέλος Ἀλήθεια → πραγματωθὲν Ἀλήθεια"));
    // Ἡ ὑπερδιόρθωσις ἐπ' ἀμφότερα μετρεῖται, ἡ γὰρ ἀνάκαμψις ὑπερβολή (R-32).
    assert!(stdout.contains(
        "ἴασις: ναί · πεπερασμένη ὑπερδιόρθωσις ἐπ' ἀμφότερα: 7 (ἔλλειψις 4 · ὑπερβολὴ 3)"
    ));
}

#[test]
fn ἀπορρίπτει_ὀρίσματα() {
    let ἔξοδος = ethos(&["correct", "ἄλλο"]);

    assert!(!ἔξοδος.status.success());
    assert!(κείμενον(ἔξοδος.stderr).contains("χρῆσις: ethos correct"));
}
