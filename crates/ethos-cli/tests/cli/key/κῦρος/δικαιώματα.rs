use super::super::*;

#[test]
fn καθίστησι_δικαιώματα_ἐξακοσίων_καὶ_ὑπὸ_παντοδαπὴν_προκάλυψιν() {
    let ὁδός = ὁδὸς_ἀναγραφῆς("station-key-umask").with_extension("pk8");
    let ὁδός_str = ὁδός.to_str().expect("UTF-8 temp path");
    let γένεσις = Command::new("sh")
        .args(["-c", "umask 0777; exec \"$@\"", "sh"])
        .arg(env!("CARGO_BIN_EXE_ethos-cli"))
        .args(["key", "init", ὁδός_str])
        .output()
        .expect("ethos key init");
    assert!(
        γένεσις.status.success(),
        "stderr: {}",
        κείμενον(γένεσις.stderr)
    );
    assert_eq!(
        fs::metadata(&ὁδός).expect("κλεὶς").permissions().mode() & 0o777,
        0o600
    );
    assert!(ethos(&["key", "show-public", ὁδός_str]).status.success());

    let _ = fs::remove_file(ὁδός);
}
