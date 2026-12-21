extern crate alloc;

use alloc::vec::Vec;

use crate::ἦθος::σφραγίς::{σῆμα_ἑκουσίου, σῆμα_ἕλξεως};

use super::super::Πεπραγμένον;
use super::ΠΕΠΡΑΓΜΕΝΟΥ_ΕΚΔΟΣΙΣ;

pub(in crate::ἦθος::κοινωνία::πεπραγμένον) fn ὀκτάδες(
    πεπραγμένον: &Πεπραγμένον,
) -> Vec<u8> {
    let mut μ = Vec::new();
    μ.push(ΠΕΠΡΑΓΜΕΝΟΥ_ΕΚΔΟΣΙΣ);
    τμῆμα(&mut μ, πεπραγμένον.declared_aim.aim().as_bytes());
    τμῆμα(&mut μ, πεπραγμένον.ἡγεμονικόν.to_str().as_bytes());
    μ.extend_from_slice(&(πεπραγμένον.φάσματα.len() as u64).to_be_bytes());
    for φάσμα in &πεπραγμένον.φάσματα {
        τμῆμα(&mut μ, φάσμα.to_str().as_bytes());
    }
    // Ὁ σύνδεσμος ἀνταποδόσεως: σῆμα παρουσίας (0/1), εἶτα ἡ σφραγίς (64) ἐὰν παρῇ.
    match &πεπραγμένον.ἀνθ_οὗ {
        None => μ.push(0),
        Some(σφραγίς) => {
            μ.push(1);
            μ.extend_from_slice(σφραγίς.ὀκτάδες());
        }
    }
    // Ἡ ἕλξις: ἓν σῆμα (0/1/2), ὡς ἐν τῷ κανονικῷ μηνύματι.
    μ.push(σῆμα_ἕλξεως(πεπραγμένον.declared_aim.pull()));
    // Τὸ δεδηλωμένον εἶδος: ἓν σῆμα (1/2), ὡς ἐν τῷ κανονικῷ μηνύματι.
    μ.push(σῆμα_ἑκουσίου(πεπραγμένον.ἑκούσιον));
    τμῆμα(&mut μ, πεπραγμένον.περί.πρωτότυπον.as_bytes());
    τμῆμα(&mut μ, πεπραγμένον.περί.σύστημα.as_bytes());
    μ.extend_from_slice(&(πεπραγμένον.περί.ἔνθεσις.len() as u64).to_be_bytes());
    for x in &πεπραγμένον.περί.ἔνθεσις {
        μ.extend_from_slice(&x.to_bits().to_be_bytes());
    }
    μ.extend_from_slice(&(πεπραγμένον.περί.πρὸς_οὕς().len() as u64).to_be_bytes());
    for κλείς in πεπραγμένον.περί.πρὸς_οὕς() {
        μ.extend_from_slice(&κλείς.ὀκτάδες());
    }
    μ.extend_from_slice(&πεπραγμένον.χρόνος.to_bytes());
    μ.extend_from_slice(πεπραγμένον.σφραγίς.ὀκτάδες());
    μ.extend_from_slice(&πεπραγμένον.σταθμός.ὀκτάδες());
    μ
}

fn τμῆμα(μ: &mut Vec<u8>, ὀκτάδες: &[u8]) {
    μ.extend_from_slice(&(ὀκτάδες.len() as u64).to_be_bytes());
    μ.extend_from_slice(ὀκτάδες);
}
