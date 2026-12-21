use std::path::PathBuf;

use ethos::ἦθος::Ἠθική;

use crate::κοινά::ΣταθμοῦὍρια;

#[path = "ἀνάλυσις.rs"]
mod ἀνάλυσις;

#[path = "ὄψις.rs"]
mod ὄψις;

pub(in super::super) use self::ἀνάλυσις::ἔνδοξα_ὀρίσματα;

pub(in super::super) struct ἜνδοξαὈρίσματα {
    ἀναγραφὴ_ὁδός: Option<PathBuf>,
    σταθμοῦ_ὅρια: ΣταθμοῦὍρια,
    τέλος: Ἠθική,
    σοφοί: usize,
    πολλοί: usize,
}
