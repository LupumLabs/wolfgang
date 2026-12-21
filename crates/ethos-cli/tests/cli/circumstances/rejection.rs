use std::fs;

use super::super::{ethos, κείμενον};
use super::support::γεννᾶν_κλεῖδα;

#[test]
fn ἐπιδεικτικὴ_κλεὶς_οὐ_δύναται_ἀπευθύνειν() {
    let (παραλήπτου_ὁδός, παραλήπτης) = γεννᾶν_κλεῖδα("circumstances-demo-rejected");

    let ἔξοδος = ethos(&["act", "--to", &παραλήπτης, "Ἀνδρεία"]);

    assert!(!ἔξοδος.status.success());
    assert!(
        κείμενον(ἔξοδος.stderr)
            .contains("τὸ «--to» ἀπαιτεῖ φυλαττομένην ταὐτότητα διὰ τοῦ «--key»")
    );
    let _ = fs::remove_file(παραλήπτου_ὁδός);
}
