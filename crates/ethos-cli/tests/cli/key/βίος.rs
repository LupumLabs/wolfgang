use super::*;

#[test]
fn γεννᾷ_φυλάττει_καὶ_χρῆται_ἰδίᾳ_κλειδί() {
    let ὁδός = ὁδὸς_ἀναγραφῆς("station-key");
    let ὁδός = ὁδός.with_extension("pk8");
    let ὁδός_str = ὁδός.to_str().expect("UTF-8 temp path");

    let γένεσις = ethos(&["key", "init", ὁδός_str]);
    assert!(
        γένεσις.status.success(),
        "stderr: {}",
        κείμενον(γένεσις.stderr)
    );
    let δημοσία = κείμενον(γένεσις.stdout);
    assert!(δημοσία.starts_with("δημοσία κλείς: "));
    assert_eq!(δημοσία.trim().len(), "δημοσία κλείς: ".len() + 64);

    let ἔνδειξις = ethos(&["key", "show-public", ὁδός_str]);
    assert!(
        ἔνδειξις.status.success(),
        "stderr: {}",
        κείμενον(ἔνδειξις.stderr)
    );
    assert_eq!(κείμενον(ἔνδειξις.stdout), δημοσία);

    let πρᾶξις = ethos(&["act", "--station", "9", "--key", ὁδός_str, "Ἀλήθεια"]);
    assert!(
        πρᾶξις.status.success(),
        "stderr: {}",
        κείμενον(πρᾶξις.stderr)
    );
    assert!(κείμενον(πρᾶξις.stdout).contains("σφραγὶς ἐπαληθεύεται: ναί"));

    let σωφρονισμός = ethos(&["correct", "--station", "9", "--key", ὁδός_str]);
    assert!(
        σωφρονισμός.status.success(),
        "stderr: {}",
        κείμενον(σωφρονισμός.stderr)
    );

    let ἀναγραφή = ὁδὸς_ἀναγραφῆς("station-key-ledger");
    let ἀναγραφή_str = ἀναγραφή.to_str().expect("UTF-8 temp path");
    let ἐπικύρωσις = ethos(&[
        "endorse",
        "--station",
        "9",
        "--key",
        ὁδός_str,
        "--ledger",
        ἀναγραφή_str,
        "Ἀνδρεία",
        "2",
        "0",
    ]);
    assert!(
        ἐπικύρωσις.status.success(),
        "stderr: {}",
        κείμενον(ἐπικύρωσις.stderr)
    );
    assert!(fs::metadata(&ἀναγραφή).expect("ἀναγραφή").len() > 0);

    let _ = fs::remove_file(ὁδός);
    let _ = fs::remove_file(ἀναγραφή);
}
