#[cfg(target_os = "macos")]
#[path = "macos_acl.rs"]
mod macos_acl;

#[path = "δημοσία.rs"]
mod δημοσία;

#[path = "λάθος.rs"]
mod λάθος;

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[path = "unix/mod.rs"]
mod πλατφόρμα;

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
#[path = "ἀνυποστήρικτον.rs"]
mod πλατφόρμα;

pub(crate) use self::δημοσία::{
    δημοσία_δεκαεξαδική, δημοσία_ἐκ_δεκαεξαδικῆς
};
pub(crate) use self::λάθος::ΚλειδὸςΛάθος;
pub(crate) use self::πλατφόρμα::{γεννᾶν, ἀναγνῶναι};

const ΜΕΓΙΣΤΟΝ_ΚΛΕΙΔΟΣ_ΜΗΚΟΣ: u64 = 1_024;

#[cfg(test)]
#[path = "tests/mod.rs"]
mod tests;
