#[path = "render.rs"]
mod render;
#[path = "μάρτυρες.rs"]
mod μάρτυρες;
#[path = "νόμος/mod.rs"]
mod νόμος;
#[path = "πίναξ.rs"]
mod πίναξ;
#[path = "πρότασις.rs"]
mod πρότασις;
#[path = "ἀναίρεσις.rs"]
mod ἀναίρεσις;
#[path = "ἐπικύρωσις.rs"]
mod ἐπικύρωσις;
#[path = "ὀρίσματα/mod.rs"]
mod ὀρίσματα;

pub(crate) use self::νόμος::enact;
pub(crate) use self::ἀναίρεσις::retract;
pub(crate) use self::ἐπικύρωσις::endorse;
