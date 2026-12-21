use super::{ethos, κείμενον};

#[test]
fn δείκνυσι_τὴν_αἰτιώδη_κοινωνίαν_καὶ_τὰς_κρίσεις() {
    let ἔξοδος = ethos(&["community"]);

    assert!(
        ἔξοδος.status.success(),
        "stderr: {}",
        κείμενον(ἔξοδος.stderr)
    );
    let stdout = κείμενον(ἔξοδος.stdout);
    assert!(stdout.contains("κοινωνία Θῆβαι→Ἀθῆναι: 3 πεπραγμένα · 2 ἐκκρεμῆ πρὸ αἰτίας"));
    assert!(stdout.contains("κοινωνία Ἀθῆναι→Θῆβαι: 3 πεπραγμένα · 2 ἐκκρεμῆ πρὸ αἰτίας"));
    assert_eq!(
        stdout
            .matches("αἰτιώδης τάξις: Ἀλήθεια → Ἀνδρεία → Σωφροσύνη")
            .count(),
        2,
    );
    assert!(stdout.contains("κρίσις: Ἀθῆναι κρίνουσι Θήβας"));
    assert!(stdout.contains("κρίσις: Θῆβαι κρίνουσι Ἀθήνας"));
    assert_eq!(
        stdout
            .matches(
                "ὅρια: πράξεις 3 · συνέπεια 80/100 · εὖρος 2 · ἀπαρίθμησις μόνα τὰ προβεβουλευμένα"
            )
            .count(),
        2,
    );
    assert_eq!(
        stdout
            .matches("πληροῖ τὸν κανόνα: ναί · ἔργα: 3 · σειραὶ μέσων: 3 · παραλελειμμένα: 0")
            .count(),
        2,
    );
}

#[test]
fn ἀπορρίπτει_ὀρίσματα() {
    let ἔξοδος = ethos(&["community", "ἄλλο"]);

    assert!(!ἔξοδος.status.success());
    assert!(κείμενον(ἔξοδος.stderr).contains("χρῆσις: ethos community"));
}
