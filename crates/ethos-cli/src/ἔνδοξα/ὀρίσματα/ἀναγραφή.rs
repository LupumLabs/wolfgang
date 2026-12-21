use std::path::PathBuf;

/// Ἀνάγνωσις προαιρετικοῦ «--ledger <ὁδός>»: ἀποδίδωσι τὴν ὁδὸν (εἰ δοθῇ) καὶ τὰ λοιπὰ
/// ὀρίσματα (ὧν τὸ «--station» ἔτι ἐνόν, τῷ `σταθμὸς_καὶ_λοιπά` λυθησόμενον).
pub(in super::super) fn λῆμμα_ἀναγραφῆς(
    ὀρίσματα: &[String],
) -> Result<(Option<PathBuf>, Vec<String>), String> {
    let mut ὁδός = None;
    let mut λοιπά = Vec::new();
    let mut ῥεῦμα = ὀρίσματα.iter();
    while let Some(ὄρισμα) = ῥεῦμα.next() {
        if ὄρισμα.as_str() == "--ledger" {
            let τιμή = ῥεῦμα.next().ok_or("«--ledger» ἀπαιτεῖ ὁδόν (path)")?;
            ὁδός = Some(PathBuf::from(τιμή));
        } else {
            λοιπά.push(ὄρισμα.clone());
        }
    }
    Ok((ὁδός, λοιπά))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::λῆμμα_ἀναγραφῆς;

    #[test]
    fn ἡ_ἀναγραφὴ_ἐξαιρεῖται_τῶν_λοιπῶν_ὀρισμάτων() {
        let ὀρίσματα = ["πρῶτον", "--ledger", "πόλις.pinax", "δεύτερον"].map(String::from);
        let (ὁδός, λοιπά) = λῆμμα_ἀναγραφῆς(&ὀρίσματα).expect("πλήρης ὁδός");

        assert_eq!(ὁδός.as_deref(), Some(Path::new("πόλις.pinax")));
        assert_eq!(λοιπά, ["πρῶτον", "δεύτερον"]);
    }

    #[test]
    fn κενὴ_ὁδὸς_ἀπορρίπτεται() {
        assert_eq!(
            λῆμμα_ἀναγραφῆς(&["--ledger".into()]),
            Err("«--ledger» ἀπαιτεῖ ὁδόν (path)".into())
        );
    }
}
