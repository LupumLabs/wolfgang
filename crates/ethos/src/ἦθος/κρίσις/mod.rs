#[path = "κανών/mod.rs"]
mod κανών;
pub(in crate::ἦθος) use self::κανών::Συνέπεια;
pub use self::κανών::{Κανών, Ἀπαρίθμησις};

#[path = "ἀποτέλεσμα.rs"]
mod ἀποτέλεσμα;
pub use self::ἀποτέλεσμα::Κρίσις;

#[path = "τεκμηριωμένη.rs"]
mod τεκμηριωμένη;
pub use self::τεκμηριωμένη::ΤεκμηριωμένηΚρίσις;

#[cfg(test)]
#[path = "tests/mod.rs"]
mod tests;
