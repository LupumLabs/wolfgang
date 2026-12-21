use std::path::Path;

use super::super::σταθμὸς_καὶ_λοιπά;

#[test]
fn ἡ_κλειδὸς_ὁδὸς_τυποῦται_χωρὶς_τῶν_θέσει() {
    let ὀρίσματα = ["--key", "/tmp/station.pk8", "--station", "7", "Ἀλήθεια"].map(String::from);
    let (ὅρια, θέσει) = σταθμὸς_καὶ_λοιπά(&ὀρίσματα).expect("ὀρίσματα");

    assert_eq!(ὅρια.σταθμός(), 7);
    assert_eq!(ὅρια.κλειδὸς_ὁδός(), Some(Path::new("/tmp/station.pk8")));
    assert_eq!(θέσει, ["Ἀλήθεια"]);
}

#[test]
fn λείπουσα_ἢ_διπλῆ_κλεὶς_ἀπορρίπτεται() {
    assert_eq!(
        σταθμὸς_καὶ_λοιπά(&["--key".into()]).map(|_| ()),
        Err("«--key» ἀπαιτεῖ ὁδόν".into())
    );
    let διπλῆ = ["--key", "a", "--key", "b"].map(String::from);
    assert_eq!(
        σταθμὸς_καὶ_λοιπά(&διπλῆ).map(|_| ()),
        Err("τὸ «--key» δὶς ἐδόθη".into())
    );
}
