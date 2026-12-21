use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};

#[cfg(target_os = "macos")]
use std::process::Command;

use super::{
    ΔοκιμῆςΚατάλογος, ΚλειδὸςΛάθος, γεννᾶν, ἀναγνῶναι
};

#[test]
fn κοινὰ_δικαιώματα_καὶ_συμβολικὴ_ὁδὸς_ἀπορρίπτονται() {
    let κατάλογος = ΔοκιμῆςΚατάλογος::νέος("κῦρος");
    let ὁδός = κατάλογος.κλείς("station.pk8");
    γεννᾶν(&ὁδός).expect("γένεσις");
    fs::set_permissions(&ὁδός, fs::Permissions::from_mode(0o640)).expect("μετάθεσις δικαιωμάτων");
    assert_eq!(
        ἀναγνῶναι(&ὁδός).expect_err("κοινὰ δικαιώματα"),
        ΚλειδὸςΛάθος::ΚοινὰΔικαιώματα
    );

    fs::set_permissions(&ὁδός, fs::Permissions::from_mode(0o600))
        .expect("ἀποκατάστασις δικαιωμάτων");
    let δεσμός = κατάλογος.κλείς("link.pk8");
    symlink(&ὁδός, &δεσμός).expect("συμβολικὴ ὁδός");
    assert!(matches!(ἀναγνῶναι(&δεσμός), Err(ΚλειδὸςΛάθος::Ἄνοιξις(_))));
}

#[cfg(target_os = "macos")]
#[test]
fn ἐπεκτεταμένα_δικαιώματα_κληρονομηθέντα_ἀπορρίπτονται() {
    let κατάλογος = ΔοκιμῆςΚατάλογος::νέος("ἐπεκτεταμένα");
    let ἔξοδος = Command::new("chmod")
        .args(["+a", "everyone allow read,file_inherit"])
        .arg(&κατάλογος.0)
        .status()
        .expect("chmod");
    assert!(ἔξοδος.success());

    let ὁδός = κατάλογος.κλείς("station.pk8");
    assert_eq!(γεννᾶν(&ὁδός), Err(ΚλειδὸςΛάθος::ἘπεκτεταμέναΔικαιώματα));
    assert_eq!(fs::metadata(ὁδός).expect("μεταδεδομένα").len(), 0);
}
