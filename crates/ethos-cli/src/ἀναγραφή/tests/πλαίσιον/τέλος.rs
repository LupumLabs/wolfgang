use super::super::super::πλαίσιον::{frame, unframe};
use super::super::δοκιμαστικὴ_ἐγγραφή;

#[test]
fn κολοβὸν_πλαίσιον_παραλείπεται() {
    let πλῆρες = δοκιμαστικὴ_ἐγγραφή(1, 0, b"complete");
    let mut ὀκτάδες = frame(&πλῆρες);
    ὀκτάδες.extend_from_slice(&[0x01; 5]);
    assert_eq!(unframe(&ὀκτάδες).expect("κυρόν"), vec![πλῆρες]);
}

#[test]
fn ἄκυρον_τέλος_οὐκ_ἐκλαμβάνεται_ὡς_κολοβόν() {
    let πλῆρες = δοκιμαστικὴ_ἐγγραφή(1, 0, b"complete");
    let mut ὀκτάδες = frame(&πλῆρες);
    ὀκτάδες.extend_from_slice(&[0xAB; 5]);

    let σφάλμα = unframe(&ὀκτάδες).expect_err("ἄκυρον τέλος");

    assert_eq!(σφάλμα.kind(), std::io::ErrorKind::InvalidData);
}
