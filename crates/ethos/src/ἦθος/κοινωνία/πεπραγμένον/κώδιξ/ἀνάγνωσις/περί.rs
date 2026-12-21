extern crate alloc;

use alloc::vec::Vec;

use half::f16;
use ndarray::Array1;

use crate::ἦθος::{ΔημοσίαΚλείς, Περί};

use super::super::ΚΛΕΙΔΟΣ_ΜΗΚΟΣ;
use super::Ἀναγνώστης;

pub(super) fn περί(ἀναγνώστης: &mut Ἀναγνώστης<'_>) -> Option<Περί> {
    let πρωτότυπον = ἀναγνώστης.κείμενον()?;
    let σύστημα = ἀναγνώστης.κείμενον()?;
    let ἔνθεσις = ἔνθεσις(ἀναγνώστης)?;
    let πρὸς_οὕς = πρὸς_οὕς(ἀναγνώστης)?;

    Some(
        Περί::νέον(πρωτότυπον.into(), Array1::from_vec(ἔνθεσις), σύστημα.into())
            .ok()?
            .πρός(πρὸς_οὕς),
    )
}

fn ἔνθεσις(ἀναγνώστης: &mut Ἀναγνώστης<'_>) -> Option<Vec<f16>> {
    let πλῆθος = ἀναγνώστης.πλῆθος()?;
    if ἀναγνώστης.λοιπὸν_μῆκος() / 2 < πλῆθος {
        return None;
    }
    let mut ἔνθεσις = Vec::with_capacity(πλῆθος);
    for _ in 0..πλῆθος {
        let ζεῦγος: [u8; 2] = ἀναγνώστης.τεμάχιον(2)?.try_into().ok()?;
        ἔνθεσις.push(f16::from_bits(u16::from_be_bytes(ζεῦγος)));
    }
    Some(ἔνθεσις)
}

fn πρὸς_οὕς(
    ἀναγνώστης: &mut Ἀναγνώστης<'_>
) -> Option<Vec<ΔημοσίαΚλείς>> {
    let πλῆθος = ἀναγνώστης.πλῆθος()?;
    if ἀναγνώστης.λοιπὸν_μῆκος() / ΚΛΕΙΔΟΣ_ΜΗΚΟΣ < πλῆθος
    {
        return None;
    }
    let mut πρὸς_οὕς = Vec::with_capacity(πλῆθος);
    for _ in 0..πλῆθος {
        let κλειδός: [u8; ΚΛΕΙΔΟΣ_ΜΗΚΟΣ] = ἀναγνώστης.τεμάχιον(ΚΛΕΙΔΟΣ_ΜΗΚΟΣ)?.try_into().ok()?;
        πρὸς_οὕς.push(ΔημοσίαΚλείς::ἀπὸ_ὀκτάδων(κλειδός).ok()?);
    }
    Some(πρὸς_οὕς)
}

#[cfg(test)]
mod tests {
    use super::{Vec, f16, περί, Ἀναγνώστης};

    #[test]
    fn μὴ_πεπερασμένη_ἔνθεσις_ἀπορρίπτεται() {
        let mut ὀκτάδες = Vec::new();
        for κείμενον in [b"matter".as_slice(), b"system".as_slice()] {
            ὀκτάδες.extend_from_slice(&(κείμενον.len() as u64).to_be_bytes());
            ὀκτάδες.extend_from_slice(κείμενον);
        }
        ὀκτάδες.extend_from_slice(&1u64.to_be_bytes());
        ὀκτάδες.extend_from_slice(&f16::NAN.to_bits().to_be_bytes());
        ὀκτάδες.extend_from_slice(&0u64.to_be_bytes());

        assert!(περί(&mut Ἀναγνώστης::νέος(&ὀκτάδες)).is_none());
    }
}
