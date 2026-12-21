use ed25519::pkcs8::{DecodePrivateKey, EncodePrivateKey, KeypairBytes, PublicKeyBytes};
use ethos::ἦθος::ἸδίαΚλείς;

use super::super::{
    ΔοκιμῆςΚατάλογος, ΚλειδὸςΛάθος, ἀναγνῶναι
};
use super::γράψαι;

#[test]
fn δημοσία_κλεὶς_ἐν_περιβλήματι_ἀπορρίπτεται() {
    let κατάλογος = ΔοκιμῆςΚατάλογος::νέος("δημοσία");
    let μετὰ_δημοσίας = κατάλογος.κλείς("v2.pk8");
    let σπέρμα = [7u8; 32];
    let δημοσία = ἸδίαΚλείς::ἀπὸ_σπέρματος(σπέρμα).δημοσία();
    let περίβλημα = KeypairBytes {
        secret_key: σπέρμα,
        public_key: Some(PublicKeyBytes(δημοσία.ὀκτάδες())),
    }
    .to_pkcs8_der()
    .expect("PKCS#8 v2");
    γράψαι(&μετὰ_δημοσίας, περίβλημα.as_bytes());

    assert_eq!(
        ἀναγνῶναι(&μετὰ_δημοσίας).expect_err("PKCS#8 v2"),
        ΚλειδὸςΛάθος::Ἄμορφον
    );
}

#[test]
fn προσθήκη_ἐν_περιβλήματι_ἀπορρίπτεται() {
    let κατάλογος = ΔοκιμῆςΚατάλογος::νέος("προσθήκη");
    let μετὰ_προσθήκης = κατάλογος.κλείς("attribute.pk8");
    let mut ὀκτάδες = KeypairBytes {
        secret_key: [8u8; 32],
        public_key: None,
    }
    .to_pkcs8_der()
    .expect("PKCS#8 v1")
    .as_bytes()
    .to_vec();
    ὀκτάδες[1] += 12;
    ὀκτάδες.extend_from_slice(&[
        0xa0, 0x0a, 0x30, 0x08, 0x06, 0x02, 0x2a, 0x03, 0x31, 0x02, 0x05, 0x00,
    ]);
    assert!(KeypairBytes::from_pkcs8_der(&ὀκτάδες).is_ok());
    γράψαι(&μετὰ_προσθήκης, &ὀκτάδες);

    assert_eq!(
        ἀναγνῶναι(&μετὰ_προσθήκης).expect_err("PKCS#8 μετὰ προσθήκης"),
        ΚλειδὸςΛάθος::Ἄμορφον
    );
}
