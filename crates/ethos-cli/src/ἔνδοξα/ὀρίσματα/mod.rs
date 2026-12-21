#[path = "κοινά/mod.rs"]
mod κοινά;

#[path = "ἀναγραφή.rs"]
mod ἀναγραφή;

#[path = "ἀριθμός.rs"]
mod ἀριθμός;

pub(super) use self::κοινά::ἔνδοξα_ὀρίσματα;
pub(super) use self::ἀναγραφή::λῆμμα_ἀναγραφῆς;
pub(super) use self::ἀριθμός::ἀριθμὸς_ὀρίσματος;

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
