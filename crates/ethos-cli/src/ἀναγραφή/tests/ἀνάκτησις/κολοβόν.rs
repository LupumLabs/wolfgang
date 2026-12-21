use std::fs::OpenOptions;
use std::io::Write;
use std::sync::Arc;

use plethos::pinax::{Archive, EventHandle, PROVENANCE_LEN, Provenance};

use super::super::super::{πλαίσιον::frame, Ἀναγραφή};
use super::super::{
    δοκιμαστικὴ_ἐγγραφή, σχίσματα, χρονιστής, ὁδὸς_δοκιμῆς
};

#[test]
fn κολοβὸν_τέλος_ἀποκόπτεται_πρὸ_νέας_προσθήκης() {
    let ὁδός = ὁδὸς_δοκιμῆς("κολοβὸν-τέλος");
    let πρώτη = δοκιμαστικὴ_ἐγγραφή(99, 0, b"before");
    let πρώτη_ὀκτάδες = frame(&πρώτη);
    let mut κολοβή = δοκιμαστικὴ_ἐγγραφή(99, 1, b"torn");
    κολοβή.provenance = Some(Provenance::from_bytes([0xA5; PROVENANCE_LEN]));
    let mut κολοβοὶ_ὀκτάδες = frame(&κολοβή);
    κολοβοὶ_ὀκτάδες.truncate(κολοβοὶ_ὀκτάδες.len() - 1);

    let mut ἀρχεῖον = OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(&ὁδός)
        .expect("κτίσις κολοβῆς ἀναγραφῆς");
    ἀρχεῖον.write_all(&πρώτη_ὀκτάδες).expect("πλήρης γραφή");
    ἀρχεῖον.write_all(&κολοβοὶ_ὀκτάδες).expect("κολοβὴ γραφή");
    ἀρχεῖον.sync_all().expect("βεβαίωσις δοκιμῆς");
    drop(ἀρχεῖον);

    {
        let (ἀναγραφή, ἀνακτηθεῖσαι) = Ἀναγραφή::ἀνοῖξαι(&ὁδός).expect("πρώτη ἀνάκτησις");
        assert_eq!(ἀνακτηθεῖσαι, vec![πρώτη]);
        assert_eq!(
            std::fs::metadata(&ὁδός).expect("μεταδεδομένα").len(),
            u64::try_from(πρώτη_ὀκτάδες.len()).expect("μῆκος πλαισίου")
        );
        let δεύτερον_ἄνοιγμα = match Ἀναγραφή::ἀνοῖξαι(&ὁδός) {
            Ok(_) => panic!("δευτέρα λαβὴ οὐκ ἔδει λαβεῖν τὴν κλεῖδα"),
            Err(σφάλμα) => σφάλμα,
        };
        assert_eq!(δεύτερον_ἄνοιγμα.kind(), std::io::ErrorKind::WouldBlock);

        let πίναξ = Arc::new(
            Archive::restore(
                σχίσματα(),
                χρονιστής(),
                [0; 32],
                Box::new(ἀναγραφή),
                ἀνακτηθεῖσαι,
            )
            .expect("ἀνάκτησις πίνακος"),
        );
        EventHandle::new(πίναξ, 99)
            .append(b"after")
            .expect("προσθήκη μετὰ τομήν");
    }

    let (_, ἀνακτηθεῖσαι) = Ἀναγραφή::ἀνοῖξαι(&ὁδός).expect("δευτέρα ἀνάκτησις");
    let φορτία: Vec<&[u8]> = ἀνακτηθεῖσαι
        .iter()
        .map(|ἐγγραφή| ἐγγραφή.data.as_slice())
        .collect();
    assert_eq!(φορτία, vec![b"before".as_slice(), b"after".as_slice()]);
}
