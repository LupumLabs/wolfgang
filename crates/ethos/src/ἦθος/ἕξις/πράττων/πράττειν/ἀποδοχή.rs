use crate::ἦθος::νουθέτησις::CandidateIterator;
use crate::ἦθος::{Ἕλξις, ἨθικὸνΦάσμα};

pub(super) enum PullSelection {
    Keep(Option<Ἕλξις>),
    Check(Ἕλξις),
}

/// Ἡ πηγὴ οὐ μεταβαίνει εἰς τὴν πρᾶξιν οὐδ' εἰς τὴν ἕξιν: ἡ σύνθεσις καὶ ὁ
/// ἐθισμὸς ἀρχὴν οὐ δέχονται, ὁ δ' ἐθισμὸς μόνα τὸ πραγματωθὲν ἡγεμονικὸν καὶ
/// τὰ φάσματα ἀναγινώσκει (RQ16 §9, πρότασις 5· R-35). Ἕλξις παρεσκευασμένη μὲν
/// μὴ ἐπαχθεῖσα δὲ τῆς κρυπτῆς ἕξεως οὐχ ἅπτεται· ὅθεν ἡ τῶν διεστραμμένων
/// ξύλων ἰσότης, καὶ ἡ τοῦ καλοῦντος ἕλξις τὸν πράττοντα ἀρχὴν αὐτῆς οὐ ποιεῖ
/// (RQ16 §10.1).
// Μία πηγὴ καὶ ἀκριβὴς ἀποδοχὴ τοῦ ζεύγους· κανὼν τοῦ παραδείγματος (R-35),
// οὐ κρίσις τοῦ ὀρθῶς πράττειν. Τὰ προτεινόμενα μόνον ἐπὶ Check ἀναγινώσκεται.
pub(super) const fn select_pull_source(
    caller: Option<Ἕλξις>,
    faculty: Option<Ἕλξις>,
) -> Result<PullSelection, Ἕλξις> {
    match (caller, faculty) {
        (caller, None) => Ok(PullSelection::Keep(caller)),
        (None, Some(pull)) => Ok(PullSelection::Check(pull)),
        (Some(_), Some(pull)) => Err(pull),
    }
}

pub(super) fn adopt_from_candidates(
    aim: ἨθικὸνΦάσμα,
    faculty: Ἕλξις,
    candidates: Option<CandidateIterator>,
) -> Result<Ἕλξις, Ἕλξις> {
    let Some(cursor) = candidates else {
        return Err(faculty);
    };
    if cursor.contains_candidate((aim, faculty)) {
        return Ok(faculty);
    }
    Err(faculty)
}
