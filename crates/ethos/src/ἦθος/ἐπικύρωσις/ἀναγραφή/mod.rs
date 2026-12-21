//! Ἡ ἐπὶ Pinax ἀναγραφὴ τῆς ἐπικυρώσεως καὶ ἡ ἀναθεωρητὴ πτύξις τῆς κρίσεως.

#[cfg(test)]
use plethos::pinax::Archive as Ἀρχεῖον;

#[path = "περίβλημα.rs"]
mod περίβλημα;

#[path = "στάσις/mod.rs"]
mod στάσις;

#[path = "ῥοή/mod.rs"]
mod ῥοή;
pub use self::ῥοή::{
    κλεὶς_ῥοῆς, μαρτυρεῖν, προτείνειν, ἀναιρεῖν
};

#[path = "ἀνάγνωσις/mod.rs"]
mod ἀνάγνωσις;
pub use self::ἀνάγνωσις::{
    κυρία, κύριαι, προτείνας, ἀναγινώσκειν
};

#[cfg(test)]
#[path = "tests/mod.rs"]
mod tests;
