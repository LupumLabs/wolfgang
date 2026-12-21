#[path = "χρῆσις.rs"]
mod χρῆσις;

use super::προστάγματα::{
    act, community, correct, deliberate, friendship, inspect, key, refine,
};
use super::ἔνδοξα::{enact, endorse, retract};

pub(super) use self::χρῆσις::ΧΡΗΣΙΣ;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Ἔκβασις {
    Ἐπετελέσθη,
    Χρῆσις,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ἘκτελέσεωςΛάθος {
    ΚενὰὈρίσματα,
    Πρόσταγμα(String),
}

pub(super) fn ἐκτελεῖν(
    ὀρίσματα: &[String],
) -> Result<Ἔκβασις, ἘκτελέσεωςΛάθος> {
    let Some((πρόσταγμα, λοιπά)) = ὀρίσματα.split_first() else {
        return Err(ἘκτελέσεωςΛάθος::ΚενὰὈρίσματα);
    };
    let ἀποτέλεσμα = match πρόσταγμα.as_str() {
        "inspect" => inspect(λοιπά),
        "key" => key(λοιπά),
        "deliberate" => deliberate(λοιπά),
        "refine" => refine(λοιπά),
        "act" => act(λοιπά),
        "endorse" => endorse(λοιπά),
        "retract" => retract(λοιπά),
        "enact" => enact(λοιπά),
        "friendship" => friendship(λοιπά),
        "community" => community(λοιπά),
        "correct" => correct(λοιπά),
        "help" | "-h" | "--help" => return Ok(Ἔκβασις::Χρῆσις),
        ἄλλο => Err(format!(
            "ἄγνωστον πρόσταγμα «{ἄλλο}». Δοκίμασον «ethos help»."
        )),
    };
    ἀποτέλεσμα
        .map(|()| Ἔκβασις::Ἐπετελέσθη)
        .map_err(ἘκτελέσεωςΛάθος::Πρόσταγμα)
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
