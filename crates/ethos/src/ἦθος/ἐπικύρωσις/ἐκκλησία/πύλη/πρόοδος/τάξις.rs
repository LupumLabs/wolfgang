use core::cmp::Ordering;

use crate::ἦθος::Σφραγίς;
use crate::ἦθος::ἐπικύρωσις::{Κατάλογος, Ἔνδοξον};

use super::ΠρόοδοςΚυρώσεως;

impl ΠρόοδοςΚυρώσεως {
    fn περιέχεται_ἐν(&self, ἑτέρα: &Self) -> bool {
        self.ἐπιτελέσεις_ἐν(ἑτέρα) && self.ψῆφοι_ἐν(ἑτέρα)
    }

    fn ἐπιτελέσεις_ἐν(&self, ἑτέρα: &Self) -> bool {
        for (κατάλογος, σφραγίς) in &self.ἐπιτετελεσμέναι {
            if !ἑτέρα.ἐπιτετελεσμένη(κατάλογος, σφραγίς) {
                return false;
            }
        }
        true
    }

    fn ψῆφοι_ἐν(&self, ἑτέρα: &Self) -> bool {
        for (κατάλογος, πρότασις, ἔνδοξα) in &self.ψῆφοι {
            if !ἑτέρα.περιέχει_ἔνδοξα(κατάλογος, πρότασις, ἔνδοξα)
            {
                return false;
            }
        }
        true
    }

    fn περιέχει_ἔνδοξα(
        &self,
        κατάλογος: &Κατάλογος,
        πρότασις: &Σφραγίς,
        ἔνδοξα: &[Ἔνδοξον],
    ) -> bool {
        let ἴδια = self.ἔνδοξα(κατάλογος, πρότασις);
        for ἔνδοξον in ἔνδοξα {
            if !ἴδια.contains(ἔνδοξον) {
                return false;
            }
        }
        true
    }
}

impl PartialEq for ΠρόοδοςΚυρώσεως {
    fn eq(&self, ἑτέρα: &Self) -> bool {
        self.περιέχεται_ἐν(ἑτέρα) && ἑτέρα.περιέχεται_ἐν(self)
    }
}

impl Eq for ΠρόοδοςΚυρώσεως {}

impl PartialOrd for ΠρόοδοςΚυρώσεως {
    fn partial_cmp(&self, ἑτέρα: &Self) -> Option<Ordering> {
        match (self.περιέχεται_ἐν(ἑτέρα), ἑτέρα.περιέχεται_ἐν(self))
        {
            (true, true) => Some(Ordering::Equal),
            (true, false) => Some(Ordering::Less),
            (false, true) => Some(Ordering::Greater),
            (false, false) => None,
        }
    }
}
