use super::{ethos, κείμενον};

#[test]
fn δείκνυσι_τὴν_ἐσφραγισμένην_ἀντιφίλησιν() {
    let ἔξοδος = ethos(&["friendship"]);

    assert!(
        ἔξοδος.status.success(),
        "stderr: {}",
        κείμενον(ἔξοδος.stderr)
    );
    let stdout = κείμενον(ἔξοδος.stdout);
    assert!(stdout.contains("χάριτες: 6 κύρια πεπραγμένα"));
    assert_eq!(stdout.matches("ἀνταπόδοσις").count(), 3);
    // Αἱ τῶν Θηβῶν ἀμοιβαὶ πρὸς Ἀθήνας ἀναπόδοτοι· τὰ δὲ τῶν Ἀθηνῶν ἀμειφθέντα.
    assert_eq!(stdout.matches("ἀναπόδοτον Θηβῶν→Ἀθηνῶν: ").count(), 3);
    assert_eq!(stdout.matches("ἀναπόδοτον").count(), 3);
    assert!(stdout.contains("ὅρια: ἅλες 3 · συνέπεια 80/100"));
    assert!(stdout.contains(
        "ἔσω κανών: πράξεις 3 · συνέπεια 80/100 · εὖρος 2 · ἀπαρίθμησις μόνα τὰ προβεβουλευμένα"
    ));
    assert!(stdout.contains("παραλελειμμένα: Ἀθηνῶν 0 · Θηβῶν 0"));
    assert!(stdout.contains("ἀντιφίλησις: ναί · πληροῖ τὸν κανόνα: ναί"));
    assert!(stdout.contains("φιλικὰ Ἀθηνῶν→Θηβῶν: 3/3 κατὰ τὸ μέσον"));
    assert!(stdout.contains("φιλικὰ Θηβῶν→Ἀθηνῶν: 3/3 κατὰ τὸ μέσον"));
}

#[test]
fn ἀπορρίπτει_ὀρίσματα() {
    let ἔξοδος = ethos(&["friendship", "ἄλλο"]);

    assert!(!ἔξοδος.status.success());
    assert!(κείμενον(ἔξοδος.stderr).contains("χρῆσις: ethos friendship"));
}
