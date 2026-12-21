use std::path::Path;

use crate::κλείς::{
    γεννᾶν, δημοσία_δεκαεξαδική, ἀναγνῶναι
};

const ΧΡΗΣΙΣ: &str = "χρῆσις: ethos key <init|show-public> <ὁδός>";

pub(crate) fn key(ὀρίσματα: &[String]) -> Result<(), String> {
    let [πρᾶξις, ὁδός] = ὀρίσματα else {
        return Err(ΧΡΗΣΙΣ.into());
    };
    let ὁδός = Path::new(ὁδός);
    let κλείς = match πρᾶξις.as_str() {
        "init" => γεννᾶν(ὁδός),
        "show-public" => ἀναγνῶναι(ὁδός).map(|κλείς| κλείς.δημοσία()),
        _ => return Err(ΧΡΗΣΙΣ.into()),
    }
    .map_err(|λάθος| format!("κλεὶς «{}»: {λάθος}", ὁδός.display()))?;

    println!("δημοσία κλείς: {}", δημοσία_δεκαεξαδική(κλείς));
    Ok(())
}
