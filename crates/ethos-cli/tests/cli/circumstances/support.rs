use std::path::PathBuf;

use super::super::{ethos, κείμενον, ὁδὸς_ἀναγραφῆς};

pub(super) fn γεννᾶν_κλεῖδα(ὄνομα: &str) -> (PathBuf, String) {
    let ὁδός = ὁδὸς_ἀναγραφῆς(ὄνομα).with_extension("pk8");
    let ὁδός_str = ὁδός.to_str().expect("UTF-8 temp path");
    let γένεσις = ethos(&["key", "init", ὁδός_str]);
    assert!(
        γένεσις.status.success(),
        "stderr: {}",
        κείμενον(γένεσις.stderr)
    );
    let δημοσία = κείμενον(γένεσις.stdout)
        .trim()
        .strip_prefix("δημοσία κλείς: ")
        .expect("δημοσία κλείς")
        .to_owned();
    (ὁδός, δημοσία)
}
