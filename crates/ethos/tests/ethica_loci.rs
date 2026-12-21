//! Ὅτι πᾶν `Λεγόμενον` καὶ πᾶσα `Διαγραφή` τοῦ `ethos` ἀναλύεται εἰς
//! τυπωμένον `ethica::Locus` τῶν Ἠθικῶν Νικομαχείων, ἀντιστρέφει κατὰ
//! `Style::Greek`, καὶ τάσσεται κατὰ τὴν κατὰ Bekker τάξιν.

use ethica::{Locus, Style, Work};
use ethos::ἦθος::{Λεγόμενον, ΠΑΣΑΙ_ΑΙ_ΑΡΕΤΑΙ, Ἠθική};

fn ἐξαγόμενος_κώδιξ(χωρίον: &str) -> &str {
    let χωρίον = χωρίον.trim();
    let χωρίον = χωρίον.strip_suffix('.').unwrap_or(χωρίον).trim_end();
    let (_, οὐρά) = χωρίον.rsplit_once('»').expect("τέλος ῥήματος");
    οὐρά
        .trim()
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .expect("παρένθεσις τόπου")
}

#[test]
fn πάντα_τὰ_χωρία_τῆς_διαγραφῆς_τυπωμένοι_τόποι_ἠθικῶν_νικομαχείων() {
    let mut τόποι: Vec<Locus> = Vec::new();
    let mut πλῆθος_διαγραφῶν = 0usize;

    for ἀρετή in ΠΑΣΑΙ_ΑΙ_ΑΡΕΤΑΙ {
        for διαγραφή in ἀρετή.διαγραφαί() {
            πλῆθος_διαγραφῶν += 1;
            let τόπος_δ = διαγραφή.τόπος().unwrap_or_else(|e| {
                panic!("ἄκυρος τόπος ἐν {:?}: {e}", διαγραφή.λεγόμενον().χωρίον())
            });
            let τόπος_λ = διαγραφή
                .λεγόμενον()
                .τόπος()
                .expect("ταὐτὸν τῷ διαγραφή.τόπος()");
            assert_eq!(τόπος_δ, τόπος_λ);
            assert_eq!(τόπος_δ.work(), Work::EN);
            assert!(τόπος_δ.division().is_some());
            assert!(τόπος_δ.bekker().is_some());
            assert_eq!(
                τόπος_δ.display(Style::Greek).to_string(),
                ἐξαγόμενος_κώδιξ(διαγραφή.λεγόμενον().χωρίον())
            );
            τόποι.push(τόπος_δ);
        }
    }

    let mut πλῆθος_μικρᾶς_τιμῆς = 0usize;
    for λεγόμενον in Λεγόμενον::περὶ_μικρὰν_τιμήν() {
        πλῆθος_μικρᾶς_τιμῆς += 1;
        let τόπος = λεγόμενον.τόπος().unwrap_or_else(|e| {
            panic!(
                "ἄκυρος τόπος περὶ μικρὰν τιμήν {:?}: {e}",
                λεγόμενον.χωρίον()
            )
        });
        assert_eq!(τόπος.work(), Work::EN);
        assert!(τόπος.division().is_some());
        assert!(τόπος.bekker().is_some());
        assert_eq!(
            τόπος.display(Style::Greek).to_string(),
            ἐξαγόμενος_κώδιξ(λεγόμενον.χωρίον())
        );
        τόποι.push(τόπος);
    }

    assert_eq!(πλῆθος_διαγραφῶν, 42);
    assert_eq!(πλῆθος_μικρᾶς_τιμῆς, 10);
    assert_eq!(τόποι.len(), 52);

    // Ἡ κατὰ Bekker τάξις ἀπὸ τῆς Β.7 ἀρχῆς ἕως τοῦ Ε.5 τέλους.
    τόποι.sort();
    let πρῶτος = Locus::parse("Β.7 1107a33", Style::Greek).expect("πρῶτος τόπος");
    let ἔσχατος = Locus::parse("Ε.5 1134a11-12", Style::Greek).expect("ἔσχατος τόπος");
    assert_eq!(τόποι.first().copied(), Some(πρῶτος));
    assert_eq!(τόποι.last().copied(), Some(ἔσχατος));

    // Ἑκάστης ἀρετῆς τὰ χωρία περιέχει τόπους ἐν τοῖς οἰκείοις βιβλίοις (Β..Ε).
    for ἀρετή in ΠΑΣΑΙ_ΑΙ_ΑΡΕΤΑΙ {
        let βιβλία: Vec<u8> = ἀρετή
            .διαγραφαί()
            .map(
                |δ| match δ.τόπος().expect("τόπος").division().expect("κεφάλαιον")
                {
                    ethica::Division::BookChapter(bc) => bc.book().number(),
                    ἄλλο => panic!("ἀπροσδόκητος διαίρεσις: {ἄλλο:?}"),
                },
            )
            .collect();
        match ἀρετή {
            Ἠθική::Δικαιοσύνη => assert!(βιβλία.iter().all(|&β| β == 5)),
            _ => assert!(βιβλία.iter().all(|&β| (2..=4).contains(&β))),
        }
    }
}
