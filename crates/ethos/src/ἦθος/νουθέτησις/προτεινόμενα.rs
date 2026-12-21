use super::super::{ΕἰςἨθικὸνΦάσμα, Ἕλξις, Ἠθική, ἨθικὸνΦάσμα};
use super::ΔεχθεῖσαιἝλξεις;

pub(in crate::ἦθος) struct CandidateIterator {
    τέλος: ἨθικὸνΦάσμα,
    remainder: CandidateRemainder,
}

// Ἡ κενὴ λειπομένη θέσις διαφέρει τοῦ πέρατος πρὸς τὸ `size_hint`.
#[derive(Clone, Copy)]
enum CandidateRemainder {
    Unread(ΔεχθεῖσαιἝλξεις),
    Last(Option<Ἕλξις>),
    Exhausted,
}

impl CandidateRemainder {
    const fn pop(self) -> (Option<Ἕλξις>, Self) {
        match self {
            Self::Unread(δεχθεῖσαι) => {
                let [πρώτη, δευτέρα] = δεχθεῖσαι.κατὰ_κατάλογον();
                match πρώτη {
                    Some(ἕλξις) => (Some(ἕλξις), Self::Last(δευτέρα)),
                    None => (δευτέρα, Self::Exhausted),
                }
            }
            Self::Last(ἕλξις) => (ἕλξις, Self::Exhausted),
            Self::Exhausted => (None, Self::Exhausted),
        }
    }
}

impl CandidateIterator {
    pub(super) fn new(ἀρετή: Ἠθική, δεχθεῖσαι: ΔεχθεῖσαιἝλξεις) -> Self {
        Self {
            τέλος: ἀρετή.εἰς_ἠθικὸν_φάσμα(),
            remainder: CandidateRemainder::Unread(δεχθεῖσαι),
        }
    }

    #[must_use]
    pub(in crate::ἦθος) fn contains_candidate(mut self, target: (ἨθικὸνΦάσμα, Ἕλξις)) -> bool {
        // Τὸ next ῥητῶς καλεῖται πρὸς τὴν ἐξαγωγὴν τοῦ σώματος (Charon/Aeneas).
        loop {
            match self.next() {
                Some(candidate) if candidate.0 == target.0 && candidate.1 == target.1 => {
                    return true;
                }
                Some(_) => {}
                None => return false,
            }
        }
    }
}

impl Iterator for CandidateIterator {
    type Item = (ἨθικὸνΦάσμα, Ἕλξις);

    fn next(&mut self) -> Option<Self::Item> {
        match self.remainder.pop() {
            (Some(ἕλξις), remainder) => {
                self.remainder = remainder;
                Some((self.τέλος, ἕλξις))
            }
            (None, remainder) => {
                self.remainder = remainder;
                None
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let λειπόμεναι = match self.remainder {
            CandidateRemainder::Unread(_) => 2,
            CandidateRemainder::Last(_) => 1,
            CandidateRemainder::Exhausted => 0,
        };
        (0, Some(λειπόμεναι))
    }
}
