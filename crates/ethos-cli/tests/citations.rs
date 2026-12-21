//! Πᾶσα παράθεσις τοῦ Ἀριστοτέλους ἐλέγχεται πρὸς τὸ ἀποκείμενον κείμενον
//! (`python3 -I proofs/citations.py`, ἄνευ δικτύου). Μὴ ὄντος τοῦ `python3`
//! ἡ δοκιμὴ παραλείπεται καὶ τοῦτο λέγει· ἄλλως ἀποτυγχάνει μετὰ τῆς τοῦ
//! ἐλέγχου ἐξόδου.

use std::io::ErrorKind;
use std::path::Path;
use std::process::Command;

#[test]
fn αἱ_παραθέσεις_συμφωνοῦσι_τῷ_κειμένῳ() {
    let ῥίζα = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let ἔξοδος = match Command::new("python3")
        .args(["-I", "proofs/citations.py"])
        .current_dir(&ῥίζα)
        .output()
    {
        Ok(ἔξοδος) => ἔξοδος,
        Err(σφάλμα) if σφάλμα.kind() == ErrorKind::NotFound => {
            eprintln!("python3 οὐχ εὑρέθη· ὁ ἔλεγχος τῶν παραθέσεων παραλείπεται");
            return;
        }
        Err(σφάλμα) => panic!("python3 οὐκ ἐκτελεῖται: {σφάλμα}"),
    };
    assert!(
        ἔξοδος.status.success(),
        "proofs/citations.py ἀπέτυχεν:\n{}{}",
        String::from_utf8_lossy(&ἔξοδος.stdout),
        String::from_utf8_lossy(&ἔξοδος.stderr)
    );
}
