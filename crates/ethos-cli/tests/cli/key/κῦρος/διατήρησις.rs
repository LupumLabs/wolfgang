use super::super::*;

#[test]
fn οὐκ_ἐπιγράφει_καὶ_κοινὰ_δικαιώματα_ἀπορρίπτει() {
    let ὁδός = ὁδὸς_ἀναγραφῆς("station-key-safety").with_extension("pk8");
    let ὁδός_str = ὁδός.to_str().expect("UTF-8 temp path");
    let γένεσις = ethos(&["key", "init", ὁδός_str]);
    assert!(γένεσις.status.success());
    let πρῶτα = fs::read(&ὁδός).expect("κλείς");

    let δευτέρα = ethos(&["key", "init", ὁδός_str]);
    assert!(!δευτέρα.status.success());
    assert!(κείμενον(δευτέρα.stderr).contains("οὐκ ἠνοίχθη"));
    assert_eq!(fs::read(&ὁδός).expect("κλείς"), πρῶτα);

    fs::set_permissions(&ὁδός, fs::Permissions::from_mode(0o640)).expect("δικαιώματα");
    let ἀσφαλής = ethos(&["key", "show-public", ὁδός_str]);
    assert!(!ἀσφαλής.status.success());
    assert!(κείμενον(ἀσφαλής.stderr).contains("τὰ δικαιώματα τῆς κλειδὸς κοινά"));

    let _ = fs::remove_file(ὁδός);
}
