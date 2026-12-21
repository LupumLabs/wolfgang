use super::super::super::πλαίσιον::{frame, unframe};
use super::super::δοκιμαστικὴ_ἐγγραφή;

use plethos::pinax::{PROVENANCE_LEN, Provenance};

#[test]
fn προέλευσις_διασῴζεται() {
    let mut ἐγγραφή = δοκιμαστικὴ_ἐγγραφή(7, 3, b"authenticated");
    ἐγγραφή.provenance = Some(Provenance::from_bytes([0xA5; PROVENANCE_LEN]));

    let ἀνακυκληθεῖσαι = unframe(&frame(&ἐγγραφή)).expect("κυρὸν πλαίσιον");

    assert_eq!(ἀνακυκληθεῖσαι, vec![ἐγγραφή]);
}

#[test]
fn κολοβὴ_προέλευσις_ὡς_ἡμιτελὲς_τέλος_παραλείπεται() {
    let mut ἐγγραφή = δοκιμαστικὴ_ἐγγραφή(7, 3, b"authenticated");
    ἐγγραφή.provenance = Some(Provenance::from_bytes([0xA5; PROVENANCE_LEN]));
    let mut ὀκτάδες = frame(&ἐγγραφή);
    ὀκτάδες.truncate(ὀκτάδες.len() - 1);

    let ἀνακυκληθεῖσαι = unframe(&ὀκτάδες).expect("κολοβὸν τελευταῖον πλαίσιον");

    assert_eq!(ἀνακυκληθεῖσαι.len(), 0);
}
