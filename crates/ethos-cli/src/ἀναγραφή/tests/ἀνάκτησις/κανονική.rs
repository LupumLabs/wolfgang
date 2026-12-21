use std::sync::Arc;

use plethos::pinax::{Archive, EventHandle};

use super::super::super::Ἀναγραφή;
use super::super::{σχίσματα, χρονιστής, ὁδὸς_δοκιμῆς};

#[test]
fn κενὴ_ἀναγραφὴ_κενὰ_ἀποδίδωσιν() {
    let (_, ἐγγραφαί) = Ἀναγραφή::ἀνοῖξαι(&ὁδὸς_δοκιμῆς("κενή")).expect("ἤνοιξεν");
    assert_eq!(ἐγγραφαί.len(), 0);
}

#[test]
fn ἐγγραφαὶ_διασῴζονται_δι_ἀνανεώσεως() {
    let ὁδός = ὁδὸς_δοκιμῆς("διασῴζονται");
    let secret = [0u8; 32];

    {
        let (ἀναγραφή, πρίν) = Ἀναγραφή::ἀνοῖξαι(&ὁδός).expect("ἤνοιξεν");
        assert_eq!(πρίν.len(), 0);
        let πίναξ = Arc::new(Archive::with_anagraph(
            σχίσματα(),
            χρονιστής(),
            secret,
            Box::new(ἀναγραφή),
        ));
        let λαβή = EventHandle::new(πίναξ, 99);
        λαβή.append(b"alpha").expect("προσθήκη");
        λαβή.append(b"beta").expect("προσθήκη");
    }

    let (ἀναγραφή, ἀνακτηθεῖσαι) = Ἀναγραφή::ἀνοῖξαι(&ὁδός).expect("ἀνέῳξεν");
    assert_eq!(ἀνακτηθεῖσαι.len(), 2, "δύο ἐγγραφαὶ διεσῴθησαν");
    let πίναξ = Arc::new(
        Archive::restore(
            σχίσματα(),
            χρονιστής(),
            secret,
            Box::new(ἀναγραφή),
            ἀνακτηθεῖσαι,
        )
        .expect("ἀνάκτησις πίνακος"),
    );
    let λαβή = EventHandle::new(πίναξ, 99);
    let φορτία: Vec<Vec<u8>> = λαβή
        .get_events()
        .expect("ἀνάγνωσις")
        .iter()
        .map(|ε| ε.data.clone())
        .collect();
    assert_eq!(φορτία, vec![b"alpha".to_vec(), b"beta".to_vec()]);
}
