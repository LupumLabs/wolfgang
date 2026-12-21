use std::path::Path;

use ethos::ἦθος::Ἠθική;

use super::ἜνδοξαὈρίσματα;
use crate::κοινά::ΣταθμοῦὍρια;

impl ἜνδοξαὈρίσματα {
    pub(in super::super::super) fn ἀναγραφὴ_ὁδός(&self) -> Option<&Path> {
        self.ἀναγραφὴ_ὁδός.as_deref()
    }

    pub(in super::super::super) const fn σταθμοῦ_ὅρια(
        &self,
    ) -> &ΣταθμοῦὍρια {
        &self.σταθμοῦ_ὅρια
    }

    pub(in super::super::super) const fn τέλος(&self) -> Ἠθική {
        self.τέλος
    }

    pub(in super::super::super) const fn σοφοί(&self) -> usize {
        self.σοφοί
    }

    pub(in super::super::super) const fn πολλοί(&self) -> usize {
        self.πολλοί
    }

    pub(in super::super::super) const fn πλῆθος(&self) -> usize {
        self.σοφοί + self.πολλοί
    }
}
