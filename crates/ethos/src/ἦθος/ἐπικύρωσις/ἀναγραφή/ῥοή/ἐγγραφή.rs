extern crate alloc;

use alloc::sync::Arc;

use minerva::kairos::Kairos;
use plethos::pinax::{Archive as Ἀρχεῖον, EventHandle, LogError};

use crate::ἦθος::Σφραγίς;

use super::super::super::τεκμήριον::ΚΛΕΙΔΟΣ_ΣΦΡΑΓΙΔΟΣ_ΜΗΚΟΣ;
use super::super::περίβλημα::{
    ΕΙΔΟΣ_ΑΝΑΙΡΕΣΕΩΣ, ΕΙΔΟΣ_ΜΑΡΤΥΡΙΑΣ, ΕΙΔΟΣ_ΠΡΟΤΑΣΕΩΣ, περιβάλλειν,
};
use super::κλεὶς_ῥοῆς;

pub(super) enum ΕἶδοςῬοῆς {
    Μαρτυρία,
    Ἀναίρεσις,
    Πρότασις,
}

impl ΕἶδοςῬοῆς {
    const fn σῆμα(self) -> u8 {
        match self {
            Self::Μαρτυρία => ΕΙΔΟΣ_ΜΑΡΤΥΡΙΑΣ,
            Self::Ἀναίρεσις => ΕΙΔΟΣ_ΑΝΑΙΡΕΣΕΩΣ,
            Self::Πρότασις => ΕΙΔΟΣ_ΠΡΟΤΑΣΕΩΣ,
        }
    }
}

pub(super) fn καταγράφειν(
    ἀρχεῖον: &Arc<Ἀρχεῖον>,
    σφραγίς: &Σφραγίς,
    εἶδος: ΕἶδοςῬοῆς,
    φορτίον: &[u8; ΚΛΕΙΔΟΣ_ΣΦΡΑΓΙΔΟΣ_ΜΗΚΟΣ],
) -> Result<Kairos, LogError> {
    let λαβή = EventHandle::new(ἀρχεῖον.clone(), κλεὶς_ῥοῆς(σφραγίς));
    λαβή.append(&περιβάλλειν(εἶδος.σῆμα(), φορτίον))
}
