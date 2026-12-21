use super::super::super::πλαίσιον::{frame, unframe};
use super::super::δοκιμαστικὴ_ἐγγραφή;

#[test]
fn πλαίσιον_ἀνακυκλεῖται() {
    let ἐγγραφή = δοκιμαστικὴ_ἐγγραφή(42, 7, b"ethos/endorse");
    let ἀνακυκληθεῖσαι = unframe(&frame(&ἐγγραφή)).expect("κυρὸν πλαίσιον");
    assert_eq!(ἀνακυκληθεῖσαι, vec![ἐγγραφή]);
}

#[test]
fn πολλὰ_πλαίσια_ἀνακυκλοῦνται() {
    let ἐγγραφαί = vec![
        δοκιμαστικὴ_ἐγγραφή(1, 0, b"alpha"),
        δοκιμαστικὴ_ἐγγραφή(1, 1, b""),
        δοκιμαστικὴ_ἐγγραφή(2, 0, b"beta"),
    ];
    let mut ὀκτάδες = Vec::new();
    for ε in &ἐγγραφαί {
        ὀκτάδες.extend_from_slice(&frame(ε));
    }
    assert_eq!(unframe(&ὀκτάδες).expect("κυρά"), ἐγγραφαί);
}
