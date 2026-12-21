use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use ethica::{Locus, Style};
use ethos::ἦθος::{
    Διαφορά, Λεγόμενον, ΠΑΣΑΙ_ΑΙ_ΑΡΕΤΑΙ, ἨθικὸνΦάντασμα
};

use super::{ethos, κείμενον};

#[test]
fn χωρὶς_τοῦ_κειμένου_μένει_ὁ_κατάλογος() {
    let ἔξοδος = ethos(&["inspect"]);
    assert!(ἔξοδος.status.success());
    let κατάλογος = κείμενον(ἔξοδος.stdout);
    assert!(κατάλογος.starts_with("τὰ 29 ἠθικὰ φάσματα (10 ἀρεταί):\n"));
    assert!(κατάλογος.contains("μᾶλλον ἐναντία: Δειλία"));
    assert_eq!(κατάλογος.lines().count(), ΠΑΣΑΙ_ΑΙ_ΑΡΕΤΑΙ.len() + 1);
}

#[test]
fn τὰ_χωρία_ἅπαξ_καὶ_κατὰ_σειράν() {
    let ὅλον = ethos(&["inspect", "--text"]);
    assert!(ὅλον.status.success());
    let κείμενα = κείμενον(ὅλον.stdout);
    let mut μέρη = String::new();
    for ἀρετή in ΠΑΣΑΙ_ΑΙ_ΑΡΕΤΑΙ {
        let μέρος = ethos(&["inspect", "--text", ἀρετή.ὄνομα()]);
        assert!(μέρος.status.success());
        let μέρος = κείμενον(μέρος.stdout);
        assert_eq!(μέρος.lines().next(), Some(ἀρετή.ὄνομα()));
        assert_eq!(μέρος.lines().count(), ἀρετή.διαγραφαί().len() + 1);
        for διαγραφή in ἀρετή.διαγραφαί() {
            assert_eq!(μέρος.matches(διαγραφή.χωρίον()).count(), 1);
        }
        μέρη.push_str(&μέρος);
    }
    assert_eq!(κείμενα, μέρη);
    assert!(κείμενα.contains("[ἄνευ ἰδίου φάσματος] «τῶν δʼ ὑπερβαλλόντων"));
    assert!(κείμενα.contains("[Ἀσωτία, Ἀνελευθερία] «οἱ πολλοὶ τῶν ἀσώτων"));
    assert!(κείμενα.contains("ὅθεν μὴ δεῖ, καὶ εἰσὶ κατὰ τοῦτο ἀνελεύθεροι»"));
}

#[test]
fn ἡ_μικρὰ_τιμὴ_ἄνευ_φάσματος() {
    let ἔξοδος = ethos(&["inspect", "--text", "μικρὰ τιμή"]);
    assert!(ἔξοδος.status.success());
    αὐτὰ_τὰ_χωρία(&κείμενον(ἔξοδος.stdout), &[]);
}

#[test]
fn κατὰ_τὸ_ὄνομα_καὶ_τὴν_κρίσιν() {
    use Διαφορά::{
        Φιλότιμος, Ψέγεσθαι, Ἀφιλότιμος, Ἐπαινεῖσθαι
    };

    for (ὄνομα, τύπος, ἔπαινος, ψόγος) in [
        ("φιλότιμος", Φιλότιμος, "μᾶλλον ἢ οἱ πολλοί", "μᾶλλον ἢ δεῖ"),
        (
            "ἀφιλότιμος",
            Ἀφιλότιμος,
            "μέτριον καὶ σώφρονα",
            "οὐδʼ ἐπὶ τοῖς καλοῖς",
        ),
    ] {
        let πάντα = ethos(&["inspect", "--text", "μικρὰ τιμή", ὄνομα]);
        assert!(πάντα.status.success());
        let πάντα = κείμενον(πάντα.stdout);
        αὐτὰ_τὰ_χωρία(&πάντα, &[τύπος]);
        assert!(πάντα.contains(ἔπαινος) && πάντα.contains(ψόγος));
        for (κρίσις, διαφορά, ἴδιον, ἕτερον) in [
            ("ἔπαινος", Ἐπαινεῖσθαι, ἔπαινος, ψόγος),
            ("ψόγος", Ψέγεσθαι, ψόγος, ἔπαινος),
        ] {
            let μέρος = ethos(&["inspect", "--text", "μικρὰ τιμή", ὄνομα, κρίσις]);
            assert!(μέρος.status.success());
            let μέρος = κείμενον(μέρος.stdout);
            αὐτὰ_τὰ_χωρία(&μέρος, &[τύπος, διαφορά]);
            assert!(μέρος.contains(ἴδιον) && !μέρος.contains(ἕτερον));
        }
    }
}

fn αὐτὰ_τὰ_χωρία(κείμενα: &str, ὅροι: &[Διαφορά]) {
    let mut γραμμαί = κείμενα.lines();
    assert_eq!(γραμμαί.next(), Some("μικρὰ τιμή"));
    assert_eq!(
        γραμμαί.map(str::trim).collect::<Vec<_>>(),
        Λεγόμενον::περὶ_μικρὰν_τιμήν()
            .filter(|λ| ὅροι.iter().all(|δ| λ.διαφοραί().contains(δ)))
            .map(Λεγόμενον::χωρίον)
            .collect::<Vec<_>>()
    );
}

#[test]
fn πρὶν_γράφειν_ἐξετάζει_τὰ_ὀρίσματα() {
    for ὀρίσματα in [
        &["inspect", "--text", "Δειλία"][..],
        &["inspect", "--text", "Ἀνδρεία", "Σωφροσύνη"],
        &["inspect", "--text", "μικρὰ τιμή", "ἔπαινος"],
        &["inspect", "--text", "μικρὰ τιμή", "φιλότιμος", "Ἀνδρεία"],
        &[
            "inspect",
            "--text",
            "μικρὰ τιμή",
            "ἀφιλότιμος",
            "ψόγος",
            "ἔπαινος",
        ],
        &["inspect", "--unknown"],
        &["inspect", "--loci", "Δειλία"],
        &["inspect", "--loci", "Ἀνδρεία", "Σωφροσύνη"],
        &["inspect", "--locus"],
        &["inspect", "--locus", "Β.7", "Δ.4"],
        &["inspect", "--locus", "II.7 1107b29-28"],
        &["inspect", "--divisions", "--locus"],
        &["inspect", "--divisions", "--unknown"],
        &["inspect", "--divisions", "ψυχή"],
        &["inspect", "--divisions", "--locus", "Β.4", "Γ.8"],
        &["inspect", "--divisions", "--locus", "II.4 1105a33-31"],
    ] {
        let ἔξοδος = ethos(ὀρίσματα);
        assert!(!ἔξοδος.status.success());
        assert!(ἔξοδος.stdout.is_empty());
        assert!(!ἔξοδος.stderr.is_empty());
    }
}

#[test]
fn οἱ_τόποι_τάσσονται_κατὰ_bekker_καὶ_ἀμφοτέρως_γράφονται() {
    let ἔξοδος = ethos(&["inspect", "--loci"]);
    assert!(ἔξοδος.status.success());
    let ὅλον = κείμενον(ἔξοδος.stdout);
    let γραμμαί: Vec<&str> = ὅλον.lines().collect();
    assert_eq!(γραμμαί.first().copied(), Some("τόποι (52):"));
    assert_eq!(γραμμαί.len(), 53);
    assert!(γραμμαί[1].starts_with("  Β.7 1107a33 · II.7 1107a33 · [Ἀνδρεία]"));
    assert!(γραμμαί[52].starts_with("  Ε.5 1134a11-12 · V.5 1134a11-12 · [Δικαιοσύνη]"));

    // Πᾶσαι αἱ γραμμαὶ τηροῦσι τὴν κατὰ Bekker τάξιν καὶ τὴν ἑλληνικὴν/λατινικὴν ἰσοδυναμίαν.
    let τόποι: Vec<Locus> = γραμμαί[1..]
        .iter()
        .map(|γραμμή| {
            let μέρη: Vec<&str> = γραμμή.trim_start().split(" · ").collect();
            assert_eq!(μέρη.len(), 3, "ἀπροσδόκητος μορφὴ γραμμῆς: {γραμμή}");
            let ἑλλ = Locus::parse(μέρη[0], Style::Greek).expect("ἑλληνικὸς τόπος");
            let λατ = Locus::parse(μέρη[1], Style::Latin).expect("λατινικὸς τόπος");
            assert_eq!(
                ἑλλ, λατ,
                "ἑλληνικὴ καὶ λατινικὴ γραφὴ διαφέρουσιν: {γραμμή}"
            );
            ἑλλ
        })
        .collect();
    for ζεῦγος in τόποι.windows(2) {
        assert!(
            ζεῦγος[0] <= ζεῦγος[1],
            "ἀταξία: {:?} > {:?}",
            ζεῦγος[0],
            ζεῦγος[1]
        );
    }
    // Ἴσοι τόποι τηροῦσι τὴν ἀρχικὴν τάξιν τοῦ καταλόγου.
    let ἴσοι: Vec<&str> = γραμμαί[1..]
        .iter()
        .copied()
        .filter(|γ| γ.starts_with("  Β.7 1107b32-33 · "))
        .collect();
    assert_eq!(ἴσοι.len(), 2);
    assert!(ἴσοι[0].contains("φιλότιμον καλοῦμεν"));
    assert!(ἴσοι[1].contains("ἀφιλότιμον"));

    let δικαιοσύνη = ethos(&["inspect", "--loci", "Δικαιοσύνη"]);
    assert!(δικαιοσύνη.status.success());
    let δ_κείμενον = κείμενον(δικαιοσύνη.stdout);
    assert_eq!(δ_κείμενον.lines().next(), Some("τόποι (3):"));
    assert_eq!(δ_κείμενον.lines().count(), 4);

    let μικρά = ethos(&["inspect", "--loci", "μικρὰ τιμή"]);
    assert!(μικρά.status.success());
    let μ_κείμενον = κείμενον(μικρά.stdout);
    assert_eq!(μ_κείμενον.lines().next(), Some("τόποι (10):"));
    assert_eq!(μ_κείμενον.lines().count(), 11);
}

#[test]
fn ἡ_ζήτησις_τόπου_ἑλληνιστὶ_καὶ_λατινιστὶ_συμπίπτει() {
    let ἑλλ = ethos(&["inspect", "--locus", "Β.7 1107b28-29"]);
    let λατ = ethos(&["inspect", "--locus", "II.7 1107b28-29"]);
    assert!(ἑλλ.status.success());
    assert!(λατ.status.success());
    let ἑλλ_σ = κείμενον(ἑλλ.stdout);
    let λατ_σ = κείμενον(λατ.stdout);
    assert_eq!(ἑλλ_σ, λατ_σ);
    assert!(ἑλλ_σ.starts_with("τόπος: Β.7 1107b28-29 · II.7 1107b28-29\n"));
    assert!(ἑλλ_σ.contains("[μικρὰ τιμή]"));
    assert!(ἑλλ_σ.contains("φιλότιμος"));

    // Ἡ σελὶς-στήλη EN 1107b εὑρίσκει πάντα τὰ ἐν τῇ 1107b χωρία.
    let στήλη = ethos(&["inspect", "--locus", "EN 1107b"]);
    assert!(στήλη.status.success());
    let στήλη_σ = κείμενον(στήλη.stdout);
    assert!(στήλη_σ.contains("[Ἀνδρεία]"));
    assert!(στήλη_σ.contains("[Ἐλευθεριότης]"));
    assert!(στήλη_σ.contains("[μικρὰ τιμή]"));

    // Τόπος κεφαλαίου μόνον (II.7) εὑρίσκει τὰ ἐν τῷ Β.7 χωρία καὶ οὐδὲν ἐκ τοῦ Δ.4 ἢ Ε.5.
    let κεφάλαιον = ethos(&["inspect", "--locus", "II.7"]);
    assert!(κεφάλαιον.status.success());
    let κεφ_σ = κείμενον(κεφάλαιον.stdout);
    assert!(κεφ_σ.starts_with("τόπος: Β.7 · II.7\n"));
    assert!(κεφ_σ.contains("Β.7 1107a33"));
    assert!(!κεφ_σ.contains("Δ.4"));
    assert!(!κεφ_σ.contains("Ε.5"));

    // Ἡ συγκεκριμένη αἰτία σφάλματος διασῴζεται καὶ ἐπὶ λατινικῆς γραφῆς.
    let ἀνάποδον = ethos(&["inspect", "--locus", "II.7 1107b29-28"]);
    assert!(!ἀνάποδον.status.success());
    assert!(κείμενον(ἀνάποδον.stderr).contains("range ends before it begins"));

    // Ἔγκυρος τόπος ἄλλου ἔργου ἀναλύεται ἀλλʼ οὐδὲν χωρίον ἔχει ἐν τῇ διαγραφῇ.
    let πολιτικά = ethos(&["inspect", "--locus", "Pol. III.7 1279a27"]);
    assert!(πολιτικά.status.success());
    let π_σ = κείμενον(πολιτικά.stdout);
    assert_eq!(
        π_σ,
        "τόπος: Πολ. Γ.7 1279a27 · Pol. III.7 1279a27\n  οὐδὲν χωρίον ἐν τῇ διαγραφῇ\n"
    );
}

fn διαιρέσεις_ἐκ_πηγῆς_ethica() -> BTreeSet<String> {
    let φάκελος = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ethica/src");
    let mut ὀνόματα = BTreeSet::new();
    for ἐγγραφή in fs::read_dir(&φάκελος).expect("ἀνάγνωσις crates/ethica/src")
    {
        let ὁδός = ἐγγραφή.expect("ἐγγραφὴ φακέλου").path();
        if !ὁδός.is_file() || ὁδός.extension().and_then(|ε| ε.to_str()) != Some("rs") {
            continue;
        }
        let κείμενον = fs::read_to_string(&ὁδός).expect("ἀνάγνωσις ἀρχείου ethica");
        for γραμμή in κείμενον.lines() {
            if let Some(λοιπόν) = γραμμή.trim_start().strip_prefix("impl Διαίρεσις for ")
                && let Some(ὄνομα) = λοιπόν.split_whitespace().next()
            {
                assert!(
                    ὀνόματα.insert(ὄνομα.to_owned()),
                    "διπλῆ Διαίρεσις ἐν ethica: {ὄνομα}"
                );
            }
        }
    }
    ὀνόματα
}

#[test]
fn αἱ_διαιρέσεις_τάσσονται_κατὰ_bekker_καὶ_καλύπτουσι_πᾶν_τὸ_ethica() {
    let ἔξοδος = ethos(&["inspect", "--divisions"]);
    assert!(ἔξοδος.status.success());
    let ὅλον = κείμενον(ἔξοδος.stdout);
    let γραμμαί: Vec<&str> = ὅλον.lines().collect();
    let πηγαῖαι = διαιρέσεις_ἐκ_πηγῆς_ethica();
    assert_eq!(πηγαῖαι.len(), 228);
    assert_eq!(γραμμαί.first().copied(), Some("διαιρέσεις (228):"));
    assert_eq!(γραμμαί.len(), πηγαῖαι.len() + 1);

    let mut πρῶτοι_τόποι = Vec::with_capacity(πηγαῖαι.len());
    let mut ἐμφανιζόμεναι = BTreeSet::new();
    for γραμμή in &γραμμαί[1..] {
        let μέρη: Vec<&str> = γραμμή.trim_start().split(" · ").collect();
        assert_eq!(μέρη.len(), 3, "ἀπροσδόκητος μορφὴ γραμμῆς: {γραμμή}");

        let ἑλληνικοί: Vec<Locus> = μέρη[0]
            .split(", ")
            .map(|τ| Locus::parse(τ, Style::Greek).expect("ἑλληνικὸς τόπος"))
            .collect();
        let λατινικοί: Vec<Locus> = μέρη[1]
            .split(", ")
            .map(|τ| Locus::parse(τ, Style::Latin).expect("λατινικὸς τόπος"))
            .collect();
        assert_eq!(
            ἑλληνικοί, λατινικοί,
            "ἑλληνικὴ καὶ λατινικὴ γραφὴ διαφέρουσιν: {γραμμή}"
        );
        πρῶτοι_τόποι.push(ἑλληνικοί[0]);

        let μετὰ_ἑνότητα = μέρη[2]
            .split_once("] ")
            .map(|(_, λοιπόν)| λοιπόν)
            .expect("ἑνότης ἐν ἀγκύλαις");
        let ὄνομα = μετὰ_ἑνότητα
            .split_whitespace()
            .next()
            .expect("ὄνομα διαιρέσεως");
        assert!(
            ἐμφανιζόμεναι.insert(ὄνομα.to_owned()),
            "διπλῆ διαίρεσις ἐν τῇ ἐξόδῳ: {ὄνομα}"
        );
    }

    assert_eq!(ἐμφανιζόμεναι, πηγαῖαι);
    for ζεῦγος in πρῶτοι_τόποι.windows(2) {
        assert!(
            ζεῦγος[0] <= ζεῦγος[1],
            "ἀταξία διαιρέσεων: {:?} > {:?}",
            ζεῦγος[0],
            ζεῦγος[1],
        );
    }
}

#[test]
fn ἡ_ζήτησις_διαιρέσεων_κατὰ_τόπον_ἑλληνιστὶ_καὶ_λατινιστὶ_συμπίπτει() {
    let ἑλλ = ethos(&["inspect", "--divisions", "--locus", "Β.4 1105a31"]);
    let λατ = ethos(&["inspect", "--divisions", "--locus", "II.4 1105a31"]);
    assert!(ἑλλ.status.success());
    assert!(λατ.status.success());
    let ἑλλ_σ = κείμενον(ἑλλ.stdout);
    let λατ_σ = κείμενον(λατ.stdout);
    assert_eq!(ἑλλ_σ, λατ_σ);
    assert!(ἑλλ_σ.starts_with("τόπος: Β.4 1105a31 · II.4 1105a31\n"));
    assert!(ἑλλ_σ.contains("[ἕξις] ΤέχνηςΚαὶἈρετῆςΚριτήριον (2 εἴδη)"));
    assert!(ἑλλ_σ.contains("[ἕξις] ἈρετῆςὍρος (3 εἴδη)"));

    // Δεύτερος τόπος ἄλλου ἔργου (Πολ. Γ.7) εὑρίσκει τὴν Πολιτείαν.
    let πολιτικά_ἑλλ = ethos(&["inspect", "--divisions", "--locus", "Πολ. Γ.7 1279a27"]);
    let πολιτικά_λατ = ethos(&["inspect", "--divisions", "--locus", "Pol. III.7 1279a27"]);
    assert!(πολιτικά_ἑλλ.status.success());
    assert!(πολιτικά_λατ.status.success());
    let π_σ = κείμενον(πολιτικά_λατ.stdout);
    assert_eq!(κείμενον(πολιτικά_ἑλλ.stdout), π_σ);
    assert!(π_σ.contains("[πολιτεία] Πολιτεία (6 εἴδη)"));

    // Ῥητορικὴ καὶ Τοπικά.
    let ῥητορική = ethos(&["inspect", "--divisions", "--locus", "Rhet. I.3 1358a36"]);
    assert!(ῥητορική.status.success());
    assert!(κείμενον(ῥητορική.stdout).contains("[ῥητορική] ῬητορικῆςΕἶδος (3 εἴδη)"));

    let τοπικά = ethos(&["inspect", "--divisions", "--locus", "Top. I.8"]);
    assert!(τοπικά.status.success());
    assert!(κείμενον(τοπικά.stdout).contains("[κατηγορούμενον] Κατηγορούμενον (4 εἴδη)"));

    // Τόπος Τοπικῶν ἄνευ κεφαλαίου (μόναι σελίδες Bekker) εἶναι ἄδηλος πρὸς τοὺς
    // κεφαλαιώδεις τόπους τοῦ Κατηγορουμένου, οὐχὶ κενὸς ἔλεγχος.
    let τοπικά_σελίδες_ἑλλ = ethos(&["inspect", "--divisions", "--locus", "Τοπ. 100a-164b"]);
    let τοπικά_σελίδες_λατ = ethos(&["inspect", "--divisions", "--locus", "Top. 100a-164b"]);
    assert!(τοπικά_σελίδες_ἑλλ.status.success());
    assert!(τοπικά_σελίδες_λατ.status.success());
    let τσ_σ = κείμενον(τοπικά_σελίδες_λατ.stdout);
    assert_eq!(κείμενον(τοπικά_σελίδες_ἑλλ.stdout), τσ_σ);
    assert!(τσ_σ.starts_with("τόπος: Τοπ. 100a-164b · Top. 100a-164b\n"));
    assert!(τσ_σ.contains("ἄδηλος σύμπτωσις ἄνευ πίνακος κεφαλαίων καὶ σελίδων:"));
    assert!(τσ_σ.contains("[κατηγορούμενον] Κατηγορούμενον (4 εἴδη)"));
    assert!(!τσ_σ.contains("οὐδεμία διαίρεσις"));

    // Τὸ Κ.9 1179b20-35 εὑρίσκει μόνον τὴν ἈγαθοῦΓένεσιν· τὸ Κ.9 ἀμφοτέρας τὰς τοῦ Κ.9.
    let γένεσις = ethos(&["inspect", "--divisions", "--locus", "X.9 1179b20-35"]);
    assert!(γένεσις.status.success());
    let γ_σ = κείμενον(γένεσις.stdout);
    assert!(γ_σ.contains("[νόμος] ἈγαθοῦΓένεσις (3 εἴδη)"));
    assert!(!γ_σ.contains("ΠροστάξεωςΕἶδος"));

    let κ9 = ethos(&["inspect", "--divisions", "--locus", "X.9"]);
    assert!(κ9.status.success());
    let κ9_σ = κείμενον(κ9.stdout);
    assert!(κ9_σ.contains("[νόμος] ἈγαθοῦΓένεσις (3 εἴδη)"));
    assert!(κ9_σ.contains("[νόμος] ΠροστάξεωςΕἶδος (2 εἴδη)"));

    // Τὸ Ζ.13 1144b15 συμπίπτει ἀμφοτέραις ταῖς τοῦ Ζ.12-13 διαιρέσεσιν,
    // τὸ δὲ Ε.6 1134b15 εὑρίσκει τὸ ΚοινωνίαςΔίκαιον.
    let ζ13 = ethos(&["inspect", "--divisions", "--locus", "Ζ.13 1144b15"]);
    assert!(ζ13.status.success());
    let ζ13_σ = κείμενον(ζ13.stdout);
    assert!(ζ13_σ.contains("[διάνοια] ΔοξαστικοῦΕἶδος (2 εἴδη)"));
    assert!(ζ13_σ.contains("[διάνοια] ἨθικῆςἈρετῆςΕἶδος (2 εἴδη)"));

    let ε6 = ethos(&["inspect", "--divisions", "--locus", "V.6 1134b15"]);
    assert!(ε6.status.success());
    assert!(κείμενον(ε6.stdout).contains("[δικαιοσύνη] ΚοινωνίαςΔίκαιον (4 εἴδη)"));

    let κ5 = ethos(&["inspect", "--divisions", "--locus", "X.5 1175b24"]);
    assert!(κ5.status.success());
    let κ5_σ = κείμενον(κ5.stdout);
    assert!(κ5_σ.contains("[ἐνέργεια] ἩδονῆςΣχέσις (2 εἴδη)"));
    assert!(κ5_σ.contains("[ἐνέργεια] ἩδονῆςΠοιότης (3 εἴδη)"));

    let α12 = ethos(&["inspect", "--divisions", "--locus", "I.12 1101b10"]);
    assert!(α12.status.success());
    assert!(κείμενον(α12.stdout).contains("[ψυχή] ἈγαθοῦΤιμή (3 εἴδη)"));

    let γ10 = ethos(&["inspect", "--divisions", "--locus", "III.10 1118a26"]);
    assert!(γ10.status.success());
    assert!(κείμενον(γ10.stdout).contains("[σωφροσύνη] ΑἰσθήσεωςἩδονή (5 εἴδη)"));

    let γ11 = ethos(&["inspect", "--divisions", "--locus", "Γ.11 1118b15"]);
    assert!(γ11.status.success());
    assert!(κείμενον(γ11.stdout).contains("[σωφροσύνη] ἘπιθυμίαςΕἶδος (2 εἴδη)"));

    let δ1 = ethos(&["inspect", "--divisions", "--locus", "IV.1 1121b19"]);
    assert!(δ1.status.success());
    assert!(κείμενον(δ1.stdout).contains("[ἐλευθεριότης] ἈνελευθερίαςΜέρος (2 εἴδη)"));

    let δ9 = ethos(&["inspect", "--divisions", "--locus", "Δ.9 1128b18"]);
    assert!(δ9.status.success());
    let δ9_σ = κείμενον(δ9.stdout);
    assert!(δ9_σ.contains("[ἐλευθεριότης] ΑἰδὼςΚαὶἈρετή (2 εἴδη)"));
    assert!(δ9_σ.contains("[ἐλευθεριότης] ΑἰδοῦςἩλικία (2 εἴδη)"));

    let δ5 = ethos(&["inspect", "--divisions", "--locus", "IV.5 1126a20"]);
    assert!(δ5.status.success());
    assert!(κείμενον(δ5.stdout).contains("[πρᾳότης] ὈργιλότητοςΕἶδος (4 εἴδη)"));

    let δ7 = ethos(&["inspect", "--divisions", "--locus", "Δ.7 1127b22"]);
    assert!(δ7.status.success());
    let δ7_σ = κείμενον(δ7.stdout);
    assert!(δ7_σ.contains("[ἀλήθεια] ἈλαζόνοςΕἶδος (3 εἴδη)"));
    assert!(δ7_σ.contains("[ἀλήθεια] ΕἴρωνοςΕἶδος (2 εἴδη)"));

    let ι3 = ethos(&["inspect", "--divisions", "--locus", "IX.3 1165b10"]);
    assert!(ι3.status.success());
    let ι3_σ = κείμενον(ι3.stdout);
    assert!(ι3_σ.contains("[φιλία] ΦιλίαςΔιάψευσις (2 εἴδη)"));
    assert!(!ι3_σ.contains("ΦιλίαςΔιάλυσις"));

    let ι3_β = ethos(&["inspect", "--divisions", "--locus", "Ι.3 1165b18"]);
    assert!(ι3_β.status.success());
    assert!(κείμενον(ι3_β.stdout).contains("[φιλία] ΦιλίαςΔιάλυσις (4 εἴδη)"));

    let ι5 = ethos(&["inspect", "--divisions", "--locus", "IX.5 1166b33"]);
    assert!(ι5.status.success());
    assert!(κείμενον(ι5.stdout).contains("[φιλία] ΕὐνοίαςΤάξις (3 εἴδη)"));

    let ε5 = ethos(&["inspect", "--divisions", "--locus", "V.5 1132b32"]);
    assert!(ε5.status.success());
    assert!(κείμενον(ε5.stdout).contains("[δικαιοσύνη] ἈντιπεπονθότοςΕἶδος (2 εἴδη)"));

    let ε9 = ethos(&["inspect", "--divisions", "--locus", "Ε.9 1136b25"]);
    assert!(ε9.status.success());
    let ε9_σ = κείμενον(ε9.stdout);
    assert!(ε9_σ.contains("[δικαιοσύνη] ΔιανομῆςΜέρος (2 εἴδη)"));
    assert!(!ε9_σ.contains("ἈδίκουΠάθος"));

    let ε9_β = ethos(&["inspect", "--divisions", "--locus", "V.9 1137a28"]);
    assert!(ε9_β.status.success());
    assert!(κείμενον(ε9_β.stdout).contains("[δικαιοσύνη] ΔικαίουΔεκτικόν (3 εἴδη)"));

    let δ2 = ethos(&["inspect", "--divisions", "--locus", "IV.2 1122b16"]);
    assert!(δ2.status.success());
    let δ2_σ = κείμενον(δ2.stdout);
    assert!(δ2_σ.contains("[μεγαλοπρέπεια] ΠερὶΧρήματαἈρετή (2 εἴδη)"));
    assert!(δ2_σ.contains("[μεγαλοπρέπεια] ΚτῆμαΚαὶἜργον (2 εἴδη)"));

    let δ3 = ethos(&["inspect", "--divisions", "--locus", "Δ.3 1123b8"]);
    assert!(δ3.status.success());
    assert!(κείμενον(δ3.stdout).contains("[μεγαλοψυχία] ἈξιώματοςἝξις (4 εἴδη)"));

    let δ3_β = ethos(&["inspect", "--divisions", "--locus", "IV.3 1125a33"]);
    assert!(δ3_β.status.success());
    assert!(κείμενον(δ3_β.stdout).contains("[μεγαλοψυχία] ΜεγαλοψυχίαςΚακία (2 εἴδη)"));

    let δ6 = ethos(&["inspect", "--divisions", "--locus", "IV.6 1127a8"]);
    assert!(δ6.status.success());
    let δ6_σ = κείμενον(δ6.stdout);
    assert!(δ6_σ.contains("[ὁμιλία] ΣυνηδύνοντοςΕἶδος (2 εἴδη)"));
    assert!(!δ6_σ.contains("ὉμιλίαΚαὶΦιλία"));

    let δ8 = ethos(&["inspect", "--divisions", "--locus", "Δ.8 1128b6"]);
    assert!(δ8.status.success());
    assert!(κείμενον(δ8.stdout).contains("[ὁμιλία] ὉμιλίαςΜεσότης (3 εἴδη)"));

    let θ7 = ethos(&["inspect", "--divisions", "--locus", "VIII.7 1158b31"]);
    assert!(θ7.status.success());
    assert!(κείμενον(θ7.stdout).contains("[φιλία] ἸσότητοςΤάξις (2 εἴδη)"));

    let θ9 = ethos(&["inspect", "--divisions", "--locus", "Θ.9 1160a22"]);
    assert!(θ9.status.success());
    assert!(κείμενον(θ9.stdout).contains("[φιλία] ΚοινωνίαςΕἶδος (3 εἴδη)"));

    let ι7 = ethos(&["inspect", "--divisions", "--locus", "IX.7 1168a19"]);
    assert!(ι7.status.success());
    let ι7_σ = κείμενον(ι7.stdout);
    assert!(ι7_σ.contains("[φιλία] ΦιλήσεωςΜέρος (2 εἴδη)"));
    assert!(ι7_σ.contains("[φιλία] ΕὐεργεσίαςΜέρος (2 εἴδη)"));

    let α9 = ethos(&["inspect", "--divisions", "--locus", "I.9 1099b18"]);
    assert!(α9.status.success());
    assert!(κείμενον(α9.stdout).contains("[ψυχή] ΕὐδαιμονίαςΠηγή (3 εἴδη)"));

    let α10 = ethos(&["inspect", "--divisions", "--locus", "Α.10 1100b28"]);
    assert!(α10.status.success());
    assert!(κείμενον(α10.stdout).contains("[ψυχή] ΤύχηςΣύμβαμα (3 εἴδη)"));

    let θ12 = ethos(&["inspect", "--divisions", "--locus", "VIII.12 1161b18"]);
    assert!(θ12.status.success());
    let θ12_σ = κείμενον(θ12.stdout);
    assert!(θ12_σ.contains("[φιλία] ἘνΚοινωνίᾳΦιλία (3 εἴδη)"));
    assert!(θ12_σ.contains("[φιλία] ΣυγγενείαςΣχέσις (4 εἴδη)"));

    let θ12_β = ethos(&["inspect", "--divisions", "--locus", "VIII.12 1161b35"]);
    assert!(θ12_β.status.success());
    let θ12_β_σ = κείμενον(θ12_β.stdout);
    assert!(θ12_β_σ.contains("[φιλία] ἘνΚοινωνίᾳΦιλία (3 εἴδη)"));
    assert!(θ12_β_σ.contains("[φιλία] ΣυγγενείαςΣχέσις (4 εἴδη)"));

    let ι1 = ethos(&["inspect", "--divisions", "--locus", "Ι.1 1164b8"]);
    assert!(ι1.status.success());
    assert!(κείμενον(ι1.stdout).contains("[φιλία] ἈμοιβῆςΜέτρον (2 εἴδη)"));

    let ι2 = ethos(&["inspect", "--divisions", "--locus", "IX.2 1165a3"]);
    assert!(ι2.status.success());
    assert!(κείμενον(ι2.stdout).contains("[φιλία] ὈφειλήματοςΚρίσις (2 εἴδη)"));

    let ι10 = ethos(&["inspect", "--divisions", "--locus", "IX.10 1171a18"]);
    assert!(ι10.status.success());
    assert!(κείμενον(ι10.stdout).contains("[φιλία] ΦίλωνΠλῆθος (4 εἴδη)"));

    let ι11 = ethos(&["inspect", "--divisions", "--locus", "Ι.11 1171b24"]);
    assert!(ι11.status.success());
    let ι11_σ = κείμενον(ι11.stdout);
    assert!(ι11_σ.contains("[φιλία] ΦίλωνΧρεία (2 εἴδη)"));
    assert!(ι11_σ.contains("[φιλία] ΠρὸςΕὐτυχίανΠαρουσία (2 εἴδη)"));

    let γ6 = ethos(&["inspect", "--divisions", "--locus", "III.6 1115a32"]);
    assert!(γ6.status.success());
    assert!(κείμενον(γ6.stdout).contains("[ἀνδρεία] ΦοβεροῦΕἶδος (3 εἴδη)"));

    let γ7_α = ethos(&["inspect", "--divisions", "--locus", "III.7 1115b8"]);
    assert!(γ7_α.status.success());
    assert!(κείμενον(γ7_α.stdout).contains("[ἀνδρεία] ΦοβεροῦΜέτρον (2 εἴδη)"));

    let γ7 = ethos(&["inspect", "--divisions", "--locus", "Γ.7 1115b25"]);
    assert!(γ7.status.success());
    assert!(κείμενον(γ7.stdout).contains("[ἀνδρεία] ΠερὶΦόβουςἝξις (4 εἴδη)"));

    let κ1 = ethos(&["inspect", "--divisions", "--locus", "X.1 1172a30"]);
    assert!(κ1.status.success());
    assert!(κείμενον(κ1.stdout).contains("[ἐνέργεια] ἩδονῆςΔόξα (3 εἴδη)"));

    let κ2 = ethos(&["inspect", "--divisions", "--locus", "Κ.2 1173a11"]);
    assert!(κ2.status.success());
    assert!(κείμενον(κ2.stdout).contains("[ἐνέργεια] ἈντιθέσεωςΤρόπος (3 εἴδη)"));

    let κ6 = ethos(&["inspect", "--divisions", "--locus", "X.6 1176b7"]);
    assert!(κ6.status.success());
    let κ6_σ = κείμενον(κ6.stdout);
    assert!(κ6_σ.contains("[ἐνέργεια] ἘνεργείαςΑἵρεσις (2 εἴδη)"));
    assert!(κ6_σ.contains("[ἐνέργεια] ΚαθΑὑτὴνἘνέργεια (2 εἴδη)"));

    let α1_α = ethos(&["inspect", "--divisions", "--locus", "I.1 1094a4"]);
    assert!(α1_α.status.success());
    let α1_α_σ = κείμενον(α1_α.stdout);
    assert!(α1_α_σ.contains("[ψυχή] ΤέλουςΤρόπος (2 εἴδη)"));
    assert!(!α1_α_σ.contains("ἘπιστήμηςΤάξις"));

    let α1 = ethos(&["inspect", "--divisions", "--locus", "I.1 1094a15"]);
    assert!(α1.status.success());
    assert!(κείμενον(α1.stdout).contains("[ψυχή] ἘπιστήμηςΤάξις (2 εἴδη)"));

    let α4 = ethos(&["inspect", "--divisions", "--locus", "Α.4 1095b3"]);
    assert!(α4.status.success());
    assert!(κείμενον(α4.stdout).contains("[ψυχή] ΓνωρίμουΕἶδος (2 εἴδη)"));

    let α6 = ethos(&["inspect", "--divisions", "--locus", "I.6 1096b14"]);
    assert!(α6.status.success());
    assert!(κείμενον(α6.stdout).contains("[ψυχή] ἈγαθοῦΛέξις (2 εἴδη)"));

    let β3 = ethos(&["inspect", "--divisions", "--locus", "II.3 1104b31"]);
    assert!(β3.status.success());
    assert!(κείμενον(β3.stdout).contains("[ἕξις] ΑἱρέσεωςΕἶδος (3 εἴδη)"));

    let γ4 = ethos(&["inspect", "--divisions", "--locus", "Γ.4 1113a24"]);
    assert!(γ4.status.success());
    assert!(κείμενον(γ4.stdout).contains("[βούλευσις] ΒουλητοῦΕἶδος (2 εἴδη)"));

    let γ12 = ethos(&["inspect", "--divisions", "--locus", "III.12 1119a28"]);
    assert!(γ12.status.success());
    assert!(κείμενον(γ12.stdout).contains("[σωφροσύνη] ἈκολασίαΚαὶΔειλία (2 εἴδη)"));

    let ζ9 = ethos(&["inspect", "--divisions", "--locus", "VI.9 1142b14"]);
    assert!(ζ9.status.success());
    let ζ9_σ = κείμενον(ζ9.stdout);
    assert!(ζ9_σ.contains("[διάνοια] ΕὐβουλίαςΔιάκρισις (4 εἴδη)"));
    assert!(!ζ9_σ.contains("ΕὐβουλίαςΕἶδος"));

    let ζ9_β = ethos(&["inspect", "--divisions", "--locus", "Ζ.9 1142b30"]);
    assert!(ζ9_β.status.success());
    assert!(κείμενον(ζ9_β.stdout).contains("[διάνοια] ΕὐβουλίαςΕἶδος (2 εἴδη)"));

    let η3 = ethos(&["inspect", "--divisions", "--locus", "VII.3 1147a12"]);
    assert!(η3.status.success());
    assert!(κείμενον(η3.stdout).contains("[ἐγκράτεια] ἘπιστήμηςΤρόπος (3 εἴδη)"));

    let η11 = ethos(&["inspect", "--divisions", "--locus", "Η.11 1152b10"]);
    assert!(η11.status.success());
    assert!(κείμενον(η11.stdout).contains("[ἐγκράτεια] ΠερὶἩδονῆςἜνστασις (3 εἴδη)"));

    let ε11 = ethos(&["inspect", "--divisions", "--locus", "V.11 1138a31"]);
    assert!(ε11.status.success());
    assert!(κείμενον(ε11.stdout).contains("[δικαιοσύνη] ἈδικεῖσθαιΚαὶἈδικεῖν (2 εἴδη)"));

    let θ14 = ethos(&["inspect", "--divisions", "--locus", "VIII.14 1163b3"]);
    assert!(θ14.status.success());
    assert!(κείμενον(θ14.stdout).contains("[φιλία] ἈνίσουΦιλίαςΜέρος (2 εἴδη)"));

    let ι12 = ethos(&["inspect", "--divisions", "--locus", "Ι.12 1172a10"]);
    assert!(ι12.status.success());
    assert!(κείμενον(ι12.stdout).contains("[φιλία] ΣυζώντωνΦιλία (2 εἴδη)"));

    let γ5 = ethos(&["inspect", "--divisions", "--locus", "III.5 1114b31"]);
    assert!(γ5.status.success());
    assert!(κείμενον(γ5.stdout).contains("[ἑκούσιον] ΠρᾶξιςΚαὶἝξις (2 εἴδη)"));

    let γ9_α = ethos(&["inspect", "--divisions", "--locus", "Γ.9 1117a31"]);
    assert!(γ9_α.status.success());
    let γ9_α_σ = κείμενον(γ9_α.stdout);
    assert!(γ9_α_σ.contains("[ἀνδρεία] ἈνδρείαςΠεδίον (2 εἴδη)"));
    assert!(!γ9_α_σ.contains("ἈνδρείαςΜέρος"));

    let γ9_β = ethos(&["inspect", "--divisions", "--locus", "III.9 1117b2"]);
    assert!(γ9_β.status.success());
    assert!(κείμενον(γ9_β.stdout).contains("[ἀνδρεία] ἈνδρείαςΜέρος (2 εἴδη)"));

    let δ4 = ethos(&["inspect", "--divisions", "--locus", "IV.4 1125b3"]);
    assert!(δ4.status.success());
    assert!(κείμενον(δ4.stdout).contains("[μεγαλοψυχία] ΠερὶΤιμὴνἈρετή (2 εἴδη)"));

    let ι4 = ethos(&["inspect", "--divisions", "--locus", "IX.4 1166a25"]);
    assert!(ι4.status.success());
    assert!(κείμενον(ι4.stdout).contains("[φιλία] ΠρὸςἙαυτὸνΔιάθεσις (2 εἴδη)"));

    let ι9_α = ethos(&["inspect", "--divisions", "--locus", "Ι.9 1169b25"]);
    assert!(ι9_α.status.success());
    let ι9_α_σ = κείμενον(ι9_α.stdout);
    assert!(ι9_α_σ.contains("[φιλία] ΜακαρίουΦίλωνΧρεία (3 εἴδη)"));
    assert!(!ι9_α_σ.contains("ΤοῦΣυζῆνΤρόπος"));

    let ι9_β = ethos(&["inspect", "--divisions", "--locus", "IX.9 1170b12"]);
    assert!(ι9_β.status.success());
    assert!(κείμενον(ι9_β.stdout).contains("[φιλία] ΤοῦΣυζῆνΤρόπος (2 εἴδη)"));

    let ι9_γ = ethos(&["inspect", "--divisions", "--locus", "IX.9 1170b18"]);
    assert!(ι9_γ.status.success());
    let ι9_γ_σ = κείμενον(ι9_γ.stdout);
    assert!(ι9_γ_σ.contains("[φιλία] ΜακαρίουΦίλωνΧρεία (3 εἴδη)"));
    assert!(!ι9_γ_σ.contains("ΤοῦΣυζῆνΤρόπος"));

    let θ1 = ethos(&["inspect", "--divisions", "--locus", "VIII.1 1155a26"]);
    assert!(θ1.status.success());
    assert!(κείμενον(θ1.stdout).contains("[φιλία] ΠόλεωςΔεσμός (2 εἴδη)"));

    let θ4 = ethos(&["inspect", "--divisions", "--locus", "Θ.4 1157a21"]);
    assert!(θ4.status.success());
    assert!(κείμενον(θ4.stdout).contains("[φιλία] ΦιλίαςΛέξις (2 εἴδη)"));

    let θ5_α = ethos(&["inspect", "--divisions", "--locus", "VIII.5 1157b10"]);
    assert!(θ5_α.status.success());
    let θ5_α_σ = κείμενον(θ5_α.stdout);
    assert!(θ5_α_σ.contains("[φιλία] ΦιλίαςἘνέργεια (2 εἴδη)"));
    assert!(!θ5_α_σ.contains("ΦίλησιςΚαὶΦιλία"));

    let θ5_β = ethos(&["inspect", "--divisions", "--locus", "Θ.5 1157b29"]);
    assert!(θ5_β.status.success());
    assert!(κείμενον(θ5_β.stdout).contains("[φιλία] ΦίλησιςΚαὶΦιλία (2 εἴδη)"));

    let θ6 = ethos(&["inspect", "--divisions", "--locus", "VIII.6 1158a21"]);
    assert!(θ6.status.success());
    assert!(κείμενον(θ6.stdout).contains("[φιλία] ἘλάττωνΦιλία (2 εἴδη)"));

    let α2 = ethos(&["inspect", "--divisions", "--locus", "I.2 1094b9"]);
    assert!(α2.status.success());
    assert!(κείμενον(α2.stdout).contains("[ψυχή] ἈγαθοῦΕὖρος (2 εἴδη)"));

    let α3 = ethos(&["inspect", "--divisions", "--locus", "Α.3 1095a6"]);
    assert!(α3.status.success());
    assert!(κείμενον(α3.stdout).contains("[ψυχή] ΠολιτικῆςἈκροατής (2 εἴδη)"));

    let α_ια = ethos(&["inspect", "--divisions", "--locus", "I.11 1101b6"]);
    assert!(α_ια.status.success());
    assert!(κείμενον(α_ια.stdout).contains("[ψυχή] ΦίλωνΤύχη (2 εἴδη)"));

    let β2 = ethos(&["inspect", "--divisions", "--locus", "II.2 1104a17"]);
    assert!(β2.status.success());
    assert!(κείμενον(β2.stdout).contains("[ἕξις] ἘνεργείαςΜέτρον (3 εἴδη)"));

    let β9 = ethos(&["inspect", "--divisions", "--locus", "Β.9 1109a34"]);
    assert!(β9.status.success());
    assert!(κείμενον(β9.stdout).contains("[ἕξις] ἌκρουΤάξις (2 εἴδη)"));

    let ζ1 = ethos(&["inspect", "--divisions", "--locus", "VI.1 1138b26"]);
    assert!(ζ1.status.success());
    assert!(κείμενον(ζ1.stdout).contains("[διάνοια] ΠερὶΜέσουΛόγος (2 εἴδη)"));

    let η2 = ethos(&["inspect", "--divisions", "--locus", "Η.2 1146a5"]);
    assert!(η2.status.success());
    assert!(κείμενον(η2.stdout).contains("[ἐγκράτεια] ἈκρασίαςἈπορία (3 εἴδη)"));

    let η10_α = ethos(&["inspect", "--divisions", "--locus", "VII.10 1152a21"]);
    assert!(η10_α.status.success());
    let η10_α_σ = κείμενον(η10_α.stdout);
    assert!(η10_α_σ.contains("[ἐγκράτεια] ἈκρατὴςΚαὶΠονηρός (2 εἴδη)"));
    assert!(!η10_α_σ.contains("ἈκρασίαςΠηγή"));

    let η10_β = ethos(&["inspect", "--divisions", "--locus", "Η.10 1152a29"]);
    assert!(η10_β.status.success());
    assert!(κείμενον(η10_β.stdout).contains("[ἐγκράτεια] ἈκρασίαςΠηγή (2 εἴδη)"));

    let η12_α = ethos(&["inspect", "--divisions", "--locus", "VII.12 1152b30"]);
    assert!(η12_α.status.success());
    let η12_α_σ = κείμενον(η12_α.stdout);
    assert!(η12_α_σ.contains("[ἐγκράτεια] ΦαύληΔοκοῦσαἩδονή (3 εἴδη)"));
    assert!(!η12_α_σ.contains("ἩδονῆςΚατάστασις"));

    let η12_β = ethos(&["inspect", "--divisions", "--locus", "Η.12 1153a3"]);
    assert!(η12_β.status.success());
    assert!(κείμενον(η12_β.stdout).contains("[ἐγκράτεια] ἩδονῆςΚατάστασις (2 εἴδη)"));

    let η13_α = ethos(&["inspect", "--divisions", "--locus", "VII.13 1153b2"]);
    assert!(η13_α.status.success());
    assert!(κείμενον(η13_α.stdout).contains("[ἐγκράτεια] ΛύπηςΚακία (2 εἴδη)"));

    let η13_β = ethos(&["inspect", "--divisions", "--locus", "Η.13 1153b23"]);
    assert!(η13_β.status.success());
    assert!(κείμενον(η13_β.stdout).contains("[ἐγκράτεια] ΕὐδαιμονίαΚαὶΕὐτυχία (2 εἴδη)"));

    let η14_α = ethos(&["inspect", "--divisions", "--locus", "VII.14 1154b17"]);
    assert!(η14_α.status.success());
    let η14_α_σ = κείμενον(η14_α.stdout);
    assert!(η14_α_σ.contains("[ἐγκράτεια] ἩδονῆςΤρόπος (2 εἴδη)"));
    assert!(!η14_α_σ.contains("ἩδομένηΦύσις"));

    let η14_β = ethos(&["inspect", "--divisions", "--locus", "Η.14 1154b26"]);
    assert!(η14_β.status.success());
    assert!(κείμενον(η14_β.stdout).contains("[ἐγκράτεια] ἩδομένηΦύσις (2 εἴδη)"));

    // Ἔγκυρος τόπος ἄλλου ἔργου ἄνευ διαιρέσεως ἐν τῷ ethica.
    let ποιητική = ethos(&["inspect", "--divisions", "--locus", "Poet. 6 1449b24"]);
    assert!(ποιητική.status.success());
    assert_eq!(
        κείμενον(ποιητική.stdout),
        "τόπος: Ποιητ. 6 1449b24 · Poet. 6 1449b24\n  οὐδεμία διαίρεσις ἐν τῷ ethica\n"
    );

    // Ἡ συγκεκριμένη αἰτία σφάλματος διασῴζεται καὶ ἐπὶ λατινικῆς γραφῆς.
    let ἀνάποδον = ethos(&["inspect", "--divisions", "--locus", "II.4 1105a33-31"]);
    assert!(!ἀνάποδον.status.success());
    assert!(κείμενον(ἀνάποδον.stderr).contains("range ends before it begins"));
}

#[test]
fn αἱ_διαιρέσεις_διηθοῦνται_κατὰ_ἑνότητα_καὶ_σὺν_τόπῳ() {
    let ψυχή = ethos(&["inspect", "--divisions", "--module", "ψυχή"]);
    assert!(ψυχή.status.success());
    let ψυχή_σ = κείμενον(ψυχή.stdout);
    let γραμμαί: Vec<&str> = ψυχή_σ.lines().collect();
    assert_eq!(γραμμαί.first().copied(), Some("διαιρέσεις (15):"));
    assert_eq!(γραμμαί.len(), 16);
    for γραμμή in &γραμμαί[1..] {
        assert!(γραμμή.contains(" · [ψυχή] "), "ἀπροσδόκητος ἑνότης: {γραμμή}");
    }
    assert!(ψυχή_σ.contains("[ψυχή] ΕὐδαιμονίαςΠηγή (3 εἴδη)"));
    assert!(ψυχή_σ.contains("[ψυχή] ΤύχηςΣύμβαμα (3 εἴδη)"));

    let φιλία = ethos(&["inspect", "--divisions", "--module", "φιλία"]);
    assert!(φιλία.status.success());
    let φιλία_σ = κείμενον(φιλία.stdout);
    assert!(φιλία_σ.starts_with("διαιρέσεις (29):\n"));
    assert_eq!(φιλία_σ.lines().count(), 30);

    // Συνδυασμὸς --module καὶ --locus καθʼ ἑκατέραν τάξιν.
    let συν_α = ethos(&[
        "inspect",
        "--divisions",
        "--module",
        "φιλία",
        "--locus",
        "Ι.7 1168a19",
    ]);
    let συν_β = ethos(&[
        "inspect",
        "--divisions",
        "--locus",
        "IX.7 1168a19",
        "--module",
        "φιλία",
    ]);
    assert!(συν_α.status.success());
    assert!(συν_β.status.success());
    let συν_σ = κείμενον(συν_α.stdout);
    assert_eq!(συν_σ, κείμενον(συν_β.stdout));
    assert!(συν_σ.contains("[φιλία] ΦιλήσεωςΜέρος (2 εἴδη)"));
    assert!(συν_σ.contains("[φιλία] ΕὐεργεσίαςΜέρος (2 εἴδη)"));

    // Ἔγκυρος ἑνότης καὶ ἔγκυρος τόπος ἀλλʼ ἄνευ συμπτώσεως.
    let κενόν = ethos(&[
        "inspect",
        "--divisions",
        "--module",
        "ψυχή",
        "--locus",
        "IX.7 1168a19",
    ]);
    assert!(κενόν.status.success());
    assert_eq!(
        κείμενον(κενόν.stdout),
        "τόπος: Ι.7 1168a19 · IX.7 1168a19\n  οὐδεμία διαίρεσις ἐν τῇ ἑνότητι «ψυχή»\n",
    );

    // Ἄγνωστος ἑνότης ἀπορρίπτεται μετὰ καταλόγου ἐγκύρων ἑνοτήτων.
    let ἄγνωστος = ethos(&["inspect", "--divisions", "--module", "φιλια"]);
    assert!(!ἄγνωστος.status.success());
    let σφάλμα = κείμενον(ἄγνωστος.stderr);
    assert!(σφάλμα.contains("ἄγνωστος ἑνότης «φιλια»"));
    assert!(σφάλμα.contains("φιλία"));
    assert!(σφάλμα.contains("ψυχή"));

    // Ἐλλιπῆ ἢ διπλᾶ ὀρίσματα ἀπορρίπτονται.
    for κακά in [
        &["inspect", "--divisions", "--module"][..],
        &["inspect", "--divisions", "--locus"][..],
        &["inspect", "--divisions", "--module", "ψυχή", "--module", "φιλία"][..],
        &["inspect", "--divisions", "--locus", "I.9", "--locus", "I.10"][..],
    ] {
        let ἔξοδος = ethos(κακά);
        assert!(!ἔξοδος.status.success(), "ἔδει ἀπορρίψαι: {κακά:?}");
        assert!(κείμενον(ἔξοδος.stderr).contains("--module <ἑνότης>"));
    }
}

#[test]
fn αἱ_ἑνότητες_ἀθροίζουσι_πάσας_τὰς_διαιρέσεις() {
    let ἔξοδος = ethos(&["inspect", "--divisions", "--modules"]);
    assert!(ἔξοδος.status.success());
    let κείμενον_ἐξόδου = κείμενον(ἔξοδος.stdout);
    let γραμμαί: Vec<&str> = κείμενον_ἐξόδου.lines().collect();
    assert_eq!(γραμμαί.first().copied(), Some("ἑνότητες (26, 228 διαιρέσεις):"));
    assert_eq!(γραμμαί.len(), 27);
    assert!(κείμενον_ἐξόδου.contains("  ψυχή: 15 διαιρέσεις (37 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  ἕξις: 8 διαιρέσεις (20 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  διαγραφή: 1 διαίρεσις (3 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  ἑκούσιον: 3 διαιρέσεις (11 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  βούλευσις: 4 διαιρέσεις (13 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  ἀνδρεία: 7 διαιρέσεις (21 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  σωφροσύνη: 4 διαιρέσεις (11 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  μεγαλοψυχία: 3 διαιρέσεις (8 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  δικαιοσύνη: 9 διαιρέσεις (22 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  διάνοια: 8 διαιρέσεις (25 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  ἐγκράτεια: 20 διαιρέσεις (54 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  φιλία: 29 διαιρέσεις (74 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  ἐνέργεια: 9 διαιρέσεις (22 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  διαλεκτική: 53 διαιρέσεις (146 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  γένος: 15 διαιρέσεις (40 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  ἴδιον: 17 διαιρέσεις (45 εἴδη)\n"));

    let mut ἄθροισμα_διαιρέσεων = 0usize;
    let mut σειρὰ_ἑνοτήτων = Vec::with_capacity(26);
    for γραμμή in &γραμμαί[1..] {
        let (ἑνότης, δεξιά) = γραμμή.trim_start().split_once(": ").expect("ἑνότης: πλῆθος");
        σειρὰ_ἑνοτήτων.push(ἑνότης);
        let πλῆθος: usize = δεξιά
            .split_whitespace()
            .next()
            .expect("ἀριθμὸς διαιρέσεων")
            .parse()
            .expect("ἀκέραιος");
        ἄθροισμα_διαιρέσεων += πλῆθος;
    }
    assert_eq!(ἄθροισμα_διαιρέσεων, 228);

    // Ἡ τάξις τῶν ἑνοτήτων συμφωνεῖ τῇ πρώτῃ ἐμφανίσει κατὰ Bekker τάξιν.
    let ὅλαι = ethos(&["inspect", "--divisions"]);
    assert!(ὅλαι.status.success());
    let ὅλαι_σ = κείμενον(ὅλαι.stdout);
    let mut ἀναμενομένη_σειρά = Vec::with_capacity(26);
    for γραμμή in ὅλαι_σ.lines().skip(1) {
        let μετὰ_ἀγκύλην = γραμμή
            .split_once(" · [")
            .map(|(_, λοιπόν)| λοιπόν)
            .expect("ἑνότης ἐν ἀγκύλαις");
        let ἑνότης = μετὰ_ἀγκύλην
            .split_once("] ")
            .map(|(ἑ, _)| ἑ)
            .expect("κλεῖσις ἀγκύλης");
        if !ἀναμενομένη_σειρά.contains(&ἑνότης) {
            ἀναμενομένη_σειρά.push(ἑνότης);
        }
    }
    assert_eq!(σειρὰ_ἑνοτήτων, ἀναμενομένη_σειρά);

    for κακά in [
        &["inspect", "--divisions", "--modules", "--module", "ψυχή"][..],
        &["inspect", "--divisions", "--modules", "--locus", "I.9"][..],
        &["inspect", "--divisions", "--module", "ψυχή", "--modules"][..],
        &["inspect", "--divisions", "--modules", "--modules"][..],
        &["inspect", "--divisions", "--modules", "--books"][..],
    ] {
        let κακὴ_ἔξοδος = ethos(κακά);
        assert!(!κακὴ_ἔξοδος.status.success(), "ἔδει ἀπορρίψαι: {κακά:?}");
        assert!(κακὴ_ἔξοδος.stdout.is_empty());
        assert!(κείμενον(κακὴ_ἔξοδος.stderr).contains("--modules"));
    }
}

#[test]
fn τὰ_βιβλία_ἀθροίζουσι_πάσας_τὰς_διαιρέσεις() {
    let ἔξοδος = ethos(&["inspect", "--divisions", "--books"]);
    assert!(ἔξοδος.status.success());
    let κείμενον_ἐξόδου = κείμενον(ἔξοδος.stdout);
    let γραμμαί: Vec<&str> = κείμενον_ἐξόδου.lines().collect();
    assert_eq!(γραμμαί.first().copied(), Some("βιβλία (17, 228 διαιρέσεις):"));
    assert_eq!(γραμμαί.len(), 18);

    let mut ἄθροισμα_διαιρέσεων = 0usize;
    let mut σειρὰ_βιβλίων = Vec::with_capacity(17);
    for γραμμή in &γραμμαί[1..] {
        let (βιβλίον, δεξιά) = γραμμή.trim_start().split_once(": ").expect("βιβλίον: πλῆθος");
        σειρὰ_βιβλίων.push(βιβλίον);
        let πλῆθος: usize = δεξιά
            .split_whitespace()
            .next()
            .expect("ἀριθμὸς διαιρέσεων")
            .parse()
            .expect("ἀκέραιος");
        ἄθροισμα_διαιρέσεων += πλῆθος;
    }
    assert_eq!(ἄθροισμα_διαιρέσεων, 228);
    assert_eq!(
        σειρὰ_βιβλίων,
        vec![
            "Α · I",
            "Β · II",
            "Γ · III",
            "Δ · IV",
            "Ε · V",
            "Ζ · VI",
            "Η · VII",
            "Θ · VIII",
            "Ι · IX",
            "Κ · X",
            "Ῥητ. Α · Rhet. I",
            "Τοπ. Α · Top. I",
            "Τοπ. Γ · Top. III",
            "Τοπ. Δ · Top. IV",
            "Τοπ. Ε · Top. V",
            "Τοπ. Η · Top. VII",
            "Τοπ. Θ · Top. VIII",
        ]
    );
    assert!(κείμενον_ἐξόδου.contains("  Α · I: 15 διαιρέσεις (37 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  Β · II: 9 διαιρέσεις (23 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  Ε · V: 13 διαιρέσεις (35 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  Ῥητ. Α · Rhet. I: 1 διαίρεσις (3 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  Τοπ. Α · Top. I: 21 διαιρέσεις (56 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  Τοπ. Γ · Top. III: 9 διαιρέσεις (21 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  Τοπ. Δ · Top. IV: 15 διαιρέσεις (40 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  Τοπ. Ε · Top. V: 17 διαιρέσεις (45 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  Τοπ. Η · Top. VII: 8 διαιρέσεις (19 εἴδη)\n"));
    assert!(κείμενον_ἐξόδου.contains("  Τοπ. Θ · Top. VIII: 16 διαιρέσεις (54 εἴδη)\n"));

    for κακά in [
        &["inspect", "--divisions", "--books", "--module", "ψυχή"][..],
        &["inspect", "--divisions", "--books", "--book", "Α"][..],
        &["inspect", "--divisions", "--books", "--locus", "I.9"][..],
        &["inspect", "--divisions", "--module", "ψυχή", "--books"][..],
        &["inspect", "--divisions", "--book", "Α", "--books"][..],
        &["inspect", "--divisions", "--books", "--books"][..],
        &["inspect", "--divisions", "--books", "--modules"][..],
    ] {
        let κακὴ_ἔξοδος = ethos(κακά);
        assert!(!κακὴ_ἔξοδος.status.success(), "ἔδει ἀπορρίψαι: {κακά:?}");
        assert!(κακὴ_ἔξοδος.stdout.is_empty());
        assert!(κείμενον(κακὴ_ἔξοδος.stderr).contains("--books"));
    }
}

#[test]
fn αἱ_διαιρέσεις_διηθοῦνται_κατὰ_βιβλίον_καὶ_συνδυάζονται() {
    let ἑλλ = ethos(&["inspect", "--divisions", "--book", "Ε"]);
    let λατ = ethos(&["inspect", "--divisions", "--book", "V"]);
    let ῥητῶς = ethos(&["inspect", "--divisions", "--book", "EN V"]);
    assert!(ἑλλ.status.success());
    assert!(λατ.status.success());
    assert!(ῥητῶς.status.success());
    let ε_σ = κείμενον(ἑλλ.stdout);
    assert_eq!(ε_σ, κείμενον(λατ.stdout));
    assert_eq!(ε_σ, κείμενον(ῥητῶς.stdout));
    assert!(ε_σ.starts_with("διαιρέσεις (13):\n"));
    assert_eq!(ε_σ.lines().count(), 14);
    assert!(ε_σ.contains("[δικαιοσύνη] ΔικαιοσύνηςΤάξις (2 εἴδη)"));
    assert!(ε_σ.contains("[νόμος] ΝόμουΜέτρον (3 εἴδη)"));
    assert!(ε_σ.contains("[ἑκούσιον] Βλάβη (4 εἴδη)"));

    // Ἄλλα ἔργα μετὰ βιβλίων (Ῥητορική, Τοπικά).
    let ῥητ_ἑλλ = ethos(&["inspect", "--divisions", "--book", "Ῥητ. Α"]);
    let ῥητ_λατ = ethos(&["inspect", "--divisions", "--book", "Rhet. I"]);
    assert!(ῥητ_ἑλλ.status.success());
    assert!(ῥητ_λατ.status.success());
    let ῥ_σ = κείμενον(ῥητ_ἑλλ.stdout);
    assert_eq!(ῥ_σ, κείμενον(ῥητ_λατ.stdout));
    assert!(ῥ_σ.starts_with("διαιρέσεις (1):\n"));
    assert!(ῥ_σ.contains("[ῥητορική] ῬητορικῆςΕἶδος (3 εἴδη)"));

    let τοπ = ethos(&["inspect", "--divisions", "--book", "Top. I"]);
    assert!(τοπ.status.success());
    assert!(κείμενον(τοπ.stdout).contains("[κατηγορούμενον] Κατηγορούμενον (4 εἴδη)"));

    // Συνδυασμὸς --book, --module καὶ --locus καθʼ ἑκάστην τάξιν.
    let συν_α = ethos(&[
        "inspect",
        "--divisions",
        "--book",
        "Ε",
        "--module",
        "νόμος",
    ]);
    let συν_β = ethos(&[
        "inspect",
        "--divisions",
        "--module",
        "νόμος",
        "--book",
        "V",
    ]);
    assert!(συν_α.status.success());
    assert!(συν_β.status.success());
    let συν_σ = κείμενον(συν_α.stdout);
    assert_eq!(συν_σ, κείμενον(συν_β.stdout));
    assert!(συν_σ.starts_with("διαιρέσεις (3):\n"));
    assert!(συν_σ.contains("[νόμος] ΠολιτικὸνΔίκαιον (2 εἴδη)"));
    assert!(συν_σ.contains("[νόμος] ΔικαίουΠρᾶξις (4 εἴδη)"));
    assert!(συν_σ.contains("[νόμος] ΝόμουΜέτρον (3 εἴδη)"));
    assert!(!συν_σ.contains("ἈγαθοῦΓένεσις"));

    let τριπλοῦν = ethos(&[
        "inspect",
        "--divisions",
        "--locus",
        "V.10 1137b15",
        "--book",
        "Ε",
        "--module",
        "νόμος",
    ]);
    assert!(τριπλοῦν.status.success());
    assert!(κείμενον(τριπλοῦν.stdout).contains("[νόμος] ΝόμουΜέτρον (3 εἴδη)"));

    // Τὸ --book διηθεῖ κατὰ κύριον τόπον, τὸ δὲ --locus ἐξετάζει καὶ τοὺς λοιποὺς τόπους:
    // ἡ ἈρετῆςΓένος (κύριος Α.13 1103a3-7, δεύτερος Β.1 1103a14-18) εὑρίσκεται ὑπὸ --book I,
    // οὐχὶ δὲ ὑπὸ --book II.
    let δεύτερος_ἐν_α = ethos(&[
        "inspect",
        "--divisions",
        "--book",
        "I",
        "--locus",
        "II.1 1103a14",
    ]);
    assert!(δεύτερος_ἐν_α.status.success());
    assert!(κείμενον(δεύτερος_ἐν_α.stdout).contains("[ψυχή] ἈρετῆςΓένος (2 εἴδη)"));

    let δεύτερος_ἐν_β = ethos(&[
        "inspect",
        "--divisions",
        "--book",
        "II",
        "--locus",
        "II.1 1103a14",
    ]);
    assert!(δεύτερος_ἐν_β.status.success());
    assert_eq!(
        κείμενον(δεύτερος_ἐν_β.stdout),
        "τόπος: Β.1 1103a14 · II.1 1103a14\n  οὐδεμία διαίρεσις ἐν τῷ βιβλίῳ «Β · II»\n",
    );

    // Ἔγκυρον βιβλίον ἢ ἔργον ἄνευ κυρίου τόπου ἐν τῷ ethica.
    let πολιτικά = ethos(&["inspect", "--divisions", "--book", "Pol. III"]);
    assert!(πολιτικά.status.success());
    assert_eq!(κείμενον(πολιτικά.stdout), "διαιρέσεις (0):\n");

    let ποιητική = ethos(&["inspect", "--divisions", "--book", "Poet."]);
    assert!(ποιητική.status.success());
    assert_eq!(κείμενον(ποιητική.stdout), "διαιρέσεις (0):\n");

    // Κενὸν ἀποτέλεσμα μετὰ --locus καὶ --book (καὶ --module).
    let κενὸν_β = ethos(&[
        "inspect",
        "--divisions",
        "--book",
        "Α",
        "--locus",
        "V.10 1137b15",
    ]);
    assert!(κενὸν_β.status.success());
    assert_eq!(
        κείμενον(κενὸν_β.stdout),
        "τόπος: Ε.10 1137b15 · V.10 1137b15\n  οὐδεμία διαίρεσις ἐν τῷ βιβλίῳ «Α · I»\n",
    );

    let κενὸν_ἔ = ethos(&[
        "inspect",
        "--divisions",
        "--book",
        "Poet.",
        "--locus",
        "Poet. 6 1449b24",
    ]);
    assert!(κενὸν_ἔ.status.success());
    assert_eq!(
        κείμενον(κενὸν_ἔ.stdout),
        "τόπος: Ποιητ. 6 1449b24 · Poet. 6 1449b24\n  οὐδεμία διαίρεσις ἐν τῷ ἔργῳ «Ποιητ. · Poet.»\n",
    );

    let κενὸν_συν = ethos(&[
        "inspect",
        "--divisions",
        "--module",
        "ψυχή",
        "--book",
        "Ε",
        "--locus",
        "V.10 1137b15",
    ]);
    assert!(κενὸν_συν.status.success());
    assert_eq!(
        κείμενον(κενὸν_συν.stdout),
        "τόπος: Ε.10 1137b15 · V.10 1137b15\n  οὐδεμία διαίρεσις ἐν τῇ ἑνότητι «ψυχή» καὶ τῷ βιβλίῳ «Ε · V»\n",
    );

    // Ἄκυρα ἢ διπλᾶ ὀρίσματα --book ἀπορρίπτονται.
    for κακά in [
        &["inspect", "--divisions", "--book"][..],
        &["inspect", "--divisions", "--book", "Α", "--book", "Β"][..],
        &["inspect", "--divisions", "--book", "XI"][..],
        &["inspect", "--divisions", "--book", "Pol."][..],
        &["inspect", "--divisions", "--book", "Poet. I"][..],
        &["inspect", "--divisions", "--modules", "--book", "Α"][..],
    ] {
        let ἔξοδος = ethos(κακά);
        assert!(!ἔξοδος.status.success(), "ἔδει ἀπορρίψαι: {κακά:?}");
        assert!(ἔξοδος.stdout.is_empty());
        assert!(!ἔξοδος.stderr.is_empty());
    }
}

#[test]
fn τὰ_κεφάλαια_καλύπτουσιν_ἅπαντα_τὰ_ἠθικὰ_νικομάχεια() {
    let ἔξοδος = ethos(&["inspect", "--divisions", "--chapters"]);
    assert!(ἔξοδος.status.success());
    let ὅλον = κείμενον(ἔξοδος.stdout);
    let γραμμαί: Vec<&str> = ὅλον.lines().collect();
    assert_eq!(γραμμαί.first().copied(), Some("κεφάλαια (175, 228 διαιρέσεις):"));
    assert_eq!(γραμμαί.len(), 176);

    // Συλλογὴ πάντων τῶν ἐν τῷ ethica κεφαλαίων τῶν Ἠθικῶν Νικομαχείων (Διαίρεσις + Β.7 διαγραφή),
    // μετʼ ἐλέγχου κανονικῆς τάξεως καὶ ἀποδιπλασιασμοῦ καθʼ ἕκαστον κεφάλαιον.
    let mut καλυπτόμενα_en: BTreeSet<(u8, u8)> = BTreeSet::new();
    let mut προηγούμενον: Option<(ethica::Work, Option<ethica::Book>, u8)> = None;
    let mut ἐλέγχθη_γ3 = false;
    for γραμμή in &γραμμαί[1..] {
        let (κεφάλαια_μέρος, διαιρέσεις_μέρος) =
            γραμμή.trim_start().split_once(": ").expect("κεφάλαιον: διαιρέσεις");
        let (ἑλλ, λατ) = κεφάλαια_μέρος.split_once(" · ").expect("ἑλληνικὴ · λατινική");
        let ἑλλ_τόπος = Locus::parse(ἑλλ, Style::Greek).expect("ἑλληνικὸν κεφάλαιον");
        let λατ_τόπος = Locus::parse(λατ, Style::Latin).expect("λατινικὸν κεφάλαιον");
        assert_eq!(ἑλλ_τόπος, λατ_τόπος);

        let κλείς = match ἑλλ_τόπος.division() {
            Some(ethica::Division::BookChapter(βκ)) => {
                (ἑλλ_τόπος.work(), Some(βκ.book()), βκ.chapter())
            }
            Some(ethica::Division::Chapter(κ)) => (ἑλλ_τόπος.work(), None, κ.chapter()),
            Some(ethica::Division::Section(τ)) => (ἑλλ_τόπος.work(), None, τ.chapter()),
            ἄλλο => panic!("ἀπροσδόκητος τόπος κεφαλαίου «{ἑλλ}»: {ἄλλο:?}"),
        };
        if let Some(προηγ) = προηγούμενον {
            assert!(
                προηγ < κλείς,
                "ἀταξία κεφαλαίων: {προηγ:?} οὐ προηγεῖται τοῦ {κλείς:?}"
            );
        }
        προηγούμενον = Some(κλείς);

        let (πλῆθος_μέρος, ὀνόματα_μέρος) = διαιρέσεις_μέρος
            .split_once(" (")
            .and_then(|(α, β)| Some((α, β.strip_suffix(')')?)))
            .expect("πλῆθος (διαιρέσεις)");
        let πλῆθος: usize = πλῆθος_μέρος
            .split_whitespace()
            .next()
            .expect("ἀριθμὸς διαιρέσεων")
            .parse()
            .expect("ἀκέραιος ἀριθμὸς διαιρέσεων");
        let ὀνόματα: Vec<&str> = ὀνόματα_μέρος.split(", ").collect();
        assert_eq!(ὀνόματα.len(), πλῆθος, "ἀσυμφωνία πλήθους ἐν {ἑλλ}");
        let μοναδικὰ_ὀνόματα: BTreeSet<&str> = ὀνόματα.iter().copied().collect();
        assert_eq!(
            μοναδικὰ_ὀνόματα.len(),
            ὀνόματα.len(),
            "διπλῆ διαίρεσις ἐν {ἑλλ}: {ὀνόματα:?}"
        );
        if ἑλλ == "Γ.3" {
            assert_eq!(
                ὀνόματα.iter().filter(|&&ὄ| ὄ == "ΠρᾶγμαΒουλῆς").count(),
                1,
                "ἡ ΠρᾶγμαΒουλῆς ἅπαξ μόνον ἐμφανίζεται ἐν τῷ Γ.3"
            );
            ἐλέγχθη_γ3 = true;
        }

        if ἑλλ_τόπος.work() == ethica::Work::EN
            && let Some(ethica::Division::BookChapter(βκ)) = ἑλλ_τόπος.division()
        {
            assert!(
                καλυπτόμενα_en.insert((βκ.book().number(), βκ.chapter())),
                "διπλῆ ἐγγραφὴ κεφαλαίου: {ἑλλ}"
            );
        }
    }
    assert!(ἐλέγχθη_γ3);
    assert_eq!(καλυπτόμενα_en.len(), 115);

    // Τὸ Β.7 καλύπτεται ὑπʼ αὐτῆς τῆς `ethica::ΔΙΑΓΡΑΦΗ` (10 τριάδες + δικαιοσύνης δυάς).
    assert_eq!(ethica::ΔΙΑΓΡΑΦΗ.len(), 11);
    assert!(ethica::ΔΙΑΓΡΑΦΗ.iter().any(|σ| matches!(
        σ,
        ethica::Σειρά::Τριάς(τ)
            if τ.εἶδος == ethica::ΤριαδικὴΣειρά::Ἀνδρεία
                && τ.μεσότης == ethica::Ὀνομασία::Ὠνομασμένη("Ἀνδρεία")
    )));
    assert!(καλυπτόμενα_en.insert((2, 7)));

    // Χωριστὸς ἔλεγχος τῆς CLI ἀναζητήσεως χωρίων τοῦ Β.7 (`ethos::ἦθος`).
    let διαγραφή_β7 = ethos(&["inspect", "--locus", "Β.7"]);
    assert!(διαγραφή_β7.status.success());
    assert!(κείμενον(διαγραφή_β7.stdout).contains("Β.7 1107a33"));

    // Ἔλεγχος πρὸς ἅπαντα τὰ 116 κεφάλαια τοῦ docs/citations/EN/*.tsv.
    let φάκελος_en = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/citations/EN");
    let mut ἀναμενόμενα_en: BTreeSet<(u8, u8)> = BTreeSet::new();
    for ἐγγραφή in fs::read_dir(&φάκελος_en).expect("ἀνάγνωσις docs/citations/EN")
    {
        let ὄνομα = ἐγγραφή.expect("ἐγγραφὴ EN").file_name();
        let ὄνομα = ὄνομα.to_str().expect("UTF-8 ὄνομα");
        let Some(κορμός) = ὄνομα.strip_suffix(".tsv") else {
            continue;
        };
        let (βιβλίον, κεφάλαιον) = κορμός.split_once('.').expect("βιβλίον.κεφάλαιον");
        let β: u8 = βιβλίον.parse().expect("ἀριθμὸς βιβλίου");
        let κ: u8 = κεφάλαιον.parse().expect("ἀριθμὸς κεφαλαίου");
        assert!(ἀναμενόμενα_en.insert((β, κ)));
    }
    assert_eq!(ἀναμενόμενα_en.len(), 116);
    assert_eq!(
        καλυπτόμενα_en, ἀναμενόμενα_en,
        "ἀκάλυπτα κεφάλαια EN: {:?}",
        ἀναμενόμενα_en.difference(&καλυπτόμενα_en).collect::<Vec<_>>()
    );

    // Τὸ --chapters συνδυάζεται μετὰ --book καθʼ ἑκατέραν τάξιν καὶ ἐξετάζει καὶ τοὺς λοιποὺς τόπους.
    let α_α = ethos(&["inspect", "--divisions", "--chapters", "--book", "I"]);
    let α_β = ethos(&["inspect", "--divisions", "--book", "Α", "--chapters"]);
    assert!(α_α.status.success());
    assert!(α_β.status.success());
    let α_σ = κείμενον(α_α.stdout);
    assert_eq!(α_σ, κείμενον(α_β.stdout));
    assert!(α_σ.starts_with("κεφάλαια (13, 15 διαιρέσεις):\n"));
    assert!(α_σ.contains("  Α.1 · I.1: 2 διαιρέσεις (ΤέλουςΤρόπος, ἘπιστήμηςΤάξις)\n"));

    // Τὸ Β.1 (δεύτερος τόπος τῆς ἈρετῆςΓένος) ἐμφανίζεται ὑπὸ --chapters --book II.
    let β = ethos(&["inspect", "--divisions", "--chapters", "--book", "II"]);
    assert!(β.status.success());
    let β_σ = κείμενον(β.stdout);
    assert!(β_σ.starts_with("κεφάλαια (8, 11 διαιρέσεις):\n"));
    assert!(β_σ.contains("  Β.1 · II.1: 1 διαίρεσις (ἈρετῆςΓένος)\n"));

    // Δεύτερος τόπος Πολιτικῶν (Πολ. Γ.7) καὶ ἅπαντα τὰ 18 κεφάλαια τοῦ Α τῶν Τοπικῶν (Τοπ. Α.1-18).
    let πολ = ethos(&["inspect", "--divisions", "--chapters", "--book", "Pol. III"]);
    assert!(πολ.status.success());
    assert_eq!(
        κείμενον(πολ.stdout),
        "κεφάλαια (1, 1 διαίρεσις):\n  Πολ. Γ.7 · Pol. III.7: 1 διαίρεσις (Πολιτεία)\n",
    );

    let τοπ = ethos(&["inspect", "--divisions", "--chapters", "--book", "Top. I"]);
    assert!(τοπ.status.success());
    let τοπ_σ = κείμενον(τοπ.stdout);
    let τοπ_γραμμαί: Vec<&str> = τοπ_σ.lines().collect();
    assert_eq!(τοπ_γραμμαί.first().copied(), Some("κεφάλαια (18, 21 διαιρέσεις):"));
    assert_eq!(τοπ_γραμμαί.len(), 19);

    let mut καλυπτόμενα_τοπ_α: BTreeSet<u8> = BTreeSet::new();
    for γραμμή in &τοπ_γραμμαί[1..] {
        let (κεφάλαιον_μέρος, _) = γραμμή.trim_start().split_once(": ").expect("κεφάλαιον: διαιρέσεις");
        let (ἑλλ, _) = κεφάλαιον_μέρος.split_once(" · ").expect("ἑλληνικὴ · λατινική");
        let τόπος = Locus::parse(ἑλλ, Style::Greek).expect("ἑλληνικὸν κεφάλαιον Τοπ. Α");
        assert_eq!(τόπος.work(), ethica::Work::Top);
        let Some(ethica::Division::BookChapter(βκ)) = τόπος.division() else {
            panic!("ἀπροσδόκητος τόπος Τοπ. Α: {ἑλλ}");
        };
        assert_eq!(βκ.book().number(), 1);
        assert!(καλυπτόμενα_τοπ_α.insert(βκ.chapter()));
    }
    let φάκελος_τοπ = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/citations/Top");
    let mut ἀναμενόμενα_τοπ_α: BTreeSet<u8> = BTreeSet::new();
    for ἐγγραφή in fs::read_dir(&φάκελος_τοπ).expect("ἀνάγνωσις docs/citations/Top") {
        let ὄνομα = ἐγγραφή.expect("ἐγγραφὴ Top").file_name();
        let ὄνομα = ὄνομα.to_str().expect("UTF-8 ὄνομα");
        let Some(κορμός) = ὄνομα.strip_suffix(".tsv") else {
            continue;
        };
        let (βιβλίον, κεφάλαιον) = κορμός.split_once('.').expect("βιβλίον.κεφάλαιον");
        if βιβλίον == "1" {
            let κ: u8 = κεφάλαιον.parse().expect("ἀριθμὸς κεφαλαίου Τοπ. Α");
            assert!(ἀναμενόμενα_τοπ_α.insert(κ));
        }
    }
    assert_eq!(ἀναμενόμενα_τοπ_α.len(), 18);
    assert_eq!(
        καλυπτόμενα_τοπ_α, ἀναμενόμενα_τοπ_α,
        "ἀκάλυπτα κεφάλαια Τοπ. Α: {:?}",
        ἀναμενόμενα_τοπ_α
            .difference(&καλυπτόμενα_τοπ_α)
            .collect::<Vec<_>>()
    );
    assert!(τοπ_σ.contains("  Τοπ. Α.1 · Top. I.1: 1 διαίρεσις (ΣυλλογισμοῦΕἶδος)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.2 · Top. I.2: 1 διαίρεσις (ΔιαλεκτικῆςΧρῆσις)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.3 · Top. I.3: 1 διαίρεσις (ΔυνάμεωςΤέλος)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.4 · Top. I.4: 1 διαίρεσις (Κατηγορούμενον)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.5 · Top. I.5: 1 διαίρεσις (Κατηγορούμενον)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.6 · Top. I.6: 1 διαίρεσις (ΜεθόδουΤάξις)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.7 · Top. I.7: 2 διαιρέσεις (ΤαὐτοῦΕἶδος, ἈριθμῷΤαὐτοῦἈπόδοσις)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.8 · Top. I.8: 1 διαίρεσις (Κατηγορούμενον)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.9 · Top. I.9: 1 διαίρεσις (ΚατηγορίαςΣημασία)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.10 · Top. I.10: 2 διαιρέσεις (ΜὴΔιαλεκτικὸνΘετέον, ΔιαλεκτικῆςΠροτάσεωςΕἶδος)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.11 · Top. I.11: 2 διαιρέσεις (ΠροβλήματοςΣκοπός, ΘέσεωςΕἶδος)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.12 · Top. I.12: 1 διαίρεσις (ΔιαλεκτικοῦΛόγουΕἶδος)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.13 · Top. I.13: 1 διαίρεσις (ΔιαλεκτικῆςὌργανον)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.14 · Top. I.14: 2 διαιρέσεις (ΠροτάσεωςΜέρος, ΠραγματείαςΤρόπος)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.15 · Top. I.15: 3 διαιρέσεις (ὈνόματοςΚοινωνία, ἘναντίουΔιαφωνία, ὙπὸΤαὐτὸὌνομαΓένη)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.16 · Top. I.16: 1 διαίρεσις (ΔιαφορᾶςΘεωρία)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.17 · Top. I.17: 1 διαίρεσις (ὉμοιότητοςΣκέψις)\n"));
    assert!(τοπ_σ.contains("  Τοπ. Α.18 · Top. I.18: 1 διαίρεσις (ΔιαλεκτικῆςὌργανον)\n"));

    let τοπ_γ = ethos(&["inspect", "--divisions", "--chapters", "--book", "Top. III"]);
    assert!(τοπ_γ.status.success());
    let τοπ_γ_σ = κείμενον(τοπ_γ.stdout);
    let τοπ_γ_γραμμαί: Vec<&str> = τοπ_γ_σ.lines().collect();
    assert_eq!(
        τοπ_γ_γραμμαί.first().copied(),
        Some("κεφάλαια (6, 9 διαιρέσεις):")
    );
    assert_eq!(τοπ_γ_γραμμαί.len(), 7);

    let mut καλυπτόμενα_τοπ_γ: BTreeSet<u8> = BTreeSet::new();
    for γραμμή in &τοπ_γ_γραμμαί[1..] {
        let (κεφάλαιον_μέρος, _) = γραμμή.trim_start().split_once(": ").expect("κεφάλαιον: διαιρέσεις");
        let (ἑλλ, _) = κεφάλαιον_μέρος.split_once(" · ").expect("ἑλληνικὴ · λατινική");
        let τόπος = Locus::parse(ἑλλ, Style::Greek).expect("ἑλληνικὸν κεφάλαιον Τοπ. Γ");
        assert_eq!(τόπος.work(), ethica::Work::Top);
        let Some(ethica::Division::BookChapter(βκ)) = τόπος.division() else {
            panic!("ἀπροσδόκητος τόπος Τοπ. Γ: {ἑλλ}");
        };
        assert_eq!(βκ.book().number(), 3);
        assert!(καλυπτόμενα_τοπ_γ.insert(βκ.chapter()));
    }
    let mut ἀναμενόμενα_τοπ_γ: BTreeSet<u8> = BTreeSet::new();
    for ἐγγραφή in fs::read_dir(&φάκελος_τοπ).expect("ἀνάγνωσις docs/citations/Top") {
        let ὄνομα = ἐγγραφή.expect("ἐγγραφὴ Top").file_name();
        let ὄνομα = ὄνομα.to_str().expect("UTF-8 ὄνομα");
        let Some(κορμός) = ὄνομα.strip_suffix(".tsv") else {
            continue;
        };
        let (βιβλίον, κεφάλαιον) = κορμός.split_once('.').expect("βιβλίον.κεφάλαιον");
        if βιβλίον == "3" {
            let κ: u8 = κεφάλαιον.parse().expect("ἀριθμὸς κεφαλαίου Τοπ. Γ");
            assert!(ἀναμενόμενα_τοπ_γ.insert(κ));
        }
    }
    assert_eq!(ἀναμενόμενα_τοπ_γ.len(), 6);
    assert_eq!(
        καλυπτόμενα_τοπ_γ, ἀναμενόμενα_τοπ_γ,
        "ἀκάλυπτα κεφάλαια Τοπ. Γ: {:?}",
        ἀναμενόμενα_τοπ_γ
            .difference(&καλυπτόμενα_τοπ_γ)
            .collect::<Vec<_>>()
    );
    assert!(τοπ_γ_σ.contains("  Τοπ. Γ.1 · Top. III.1: 2 διαιρέσεις (ἘπιστήμηςΑἱρετόν, ἈγαθοῦΑἰτία)\n"));
    assert!(τοπ_γ_σ.contains("  Τοπ. Γ.2 · Top. III.2: 2 διαιρέσεις (ἙπομένουΣκέψις, ΠεριουσίαΚαὶἈναγκαῖον)\n"));
    assert!(τοπ_γ_σ.contains("  Τοπ. Γ.3 · Top. III.3: 1 διαίρεσις (ΑἱρετοῦΠηγή)\n"));
    assert!(τοπ_γ_σ.contains("  Τοπ. Γ.4 · Top. III.4: 1 διαίρεσις (ΑἱρετοῦΔεῖξις)\n"));
    assert!(τοπ_γ_σ.contains("  Τοπ. Γ.5 · Top. III.5: 1 διαίρεσις (ΤοῦΜᾶλλονΚριτήριον)\n"));
    assert!(τοπ_γ_σ.contains("  Τοπ. Γ.6 · Top. III.6: 2 διαιρέσεις (ἘπὶΜέρουςΣύγκρισις, ἘπὶΜέρουςΘέσις)\n"));

    let τοπ_δ = ethos(&["inspect", "--divisions", "--chapters", "--book", "Top. IV"]);
    assert!(τοπ_δ.status.success());
    let τοπ_δ_σ = κείμενον(τοπ_δ.stdout);
    let τοπ_δ_γραμμαί: Vec<&str> = τοπ_δ_σ.lines().collect();
    assert_eq!(
        τοπ_δ_γραμμαί.first().copied(),
        Some("κεφάλαια (6, 15 διαιρέσεις):")
    );
    assert_eq!(τοπ_δ_γραμμαί.len(), 7);

    let mut καλυπτόμενα_τοπ_δ: BTreeSet<u8> = BTreeSet::new();
    for γραμμή in &τοπ_δ_γραμμαί[1..] {
        let (κεφάλαιον_μέρος, _) = γραμμή.trim_start().split_once(": ").expect("κεφάλαιον: διαιρέσεις");
        let (ἑλλ, _) = κεφάλαιον_μέρος.split_once(" · ").expect("ἑλληνικὴ · λατινική");
        let τόπος = Locus::parse(ἑλλ, Style::Greek).expect("ἑλληνικὸν κεφάλαιον Τοπ. Δ");
        assert_eq!(τόπος.work(), ethica::Work::Top);
        let Some(ethica::Division::BookChapter(βκ)) = τόπος.division() else {
            panic!("ἀπροσδόκητος τόπος Τοπ. Δ: {ἑλλ}");
        };
        assert_eq!(βκ.book().number(), 4);
        assert!(καλυπτόμενα_τοπ_δ.insert(βκ.chapter()));
    }
    let mut ἀναμενόμενα_τοπ_δ: BTreeSet<u8> = BTreeSet::new();
    for ἐγγραφή in fs::read_dir(&φάκελος_τοπ).expect("ἀνάγνωσις docs/citations/Top") {
        let ὄνομα = ἐγγραφή.expect("ἐγγραφὴ Top").file_name();
        let ὄνομα = ὄνομα.to_str().expect("UTF-8 ὄνομα");
        let Some(κορμός) = ὄνομα.strip_suffix(".tsv") else {
            continue;
        };
        let (βιβλίον, κεφάλαιον) = κορμός.split_once('.').expect("βιβλίον.κεφάλαιον");
        if βιβλίον == "4" {
            let κ: u8 = κεφάλαιον.parse().expect("ἀριθμὸς κεφαλαίου Τοπ. Δ");
            assert!(ἀναμενόμενα_τοπ_δ.insert(κ));
        }
    }
    assert_eq!(ἀναμενόμενα_τοπ_δ.len(), 6);
    assert_eq!(
        καλυπτόμενα_τοπ_δ, ἀναμενόμενα_τοπ_δ,
        "ἀκάλυπτα κεφάλαια Τοπ. Δ: {:?}",
        ἀναμενόμενα_τοπ_δ
            .difference(&καλυπτόμενα_τοπ_δ)
            .collect::<Vec<_>>()
    );
    assert!(τοπ_δ_σ.contains("  Τοπ. Δ.1 · Top. IV.1: 2 διαιρέσεις (ΓένουςΠρὸςΕἶδοςΕὖρος, ΤοῦΓένουςΜετέχον)\n"));
    assert!(τοπ_δ_σ.contains("  Τοπ. Δ.2 · Top. IV.2: 3 διαιρέσεις (ΔύοΓενῶνΣχέσις, ΓένουςΚατασκευῆςὍρος, ΓένουςΚαὶΔιαφορᾶςΔιαμάρτημα)\n"));
    assert!(τοπ_δ_σ.contains("  Τοπ. Δ.3 · Top. IV.3: 3 διαιρέσεις (ΓένουςΛέξεωςΤρόπος, ἈνὰΜέσονΤρόπος, ἘναντίουΚατασκευῆςΤρόπος)\n"));
    assert!(τοπ_δ_σ.contains("  Τοπ. Δ.4 · Top. IV.4: 2 διαιρέσεις (ΣτερήσεωςΠρὸςΓένοςΤόπος, ΠρόςΤιἘνυπάρξεωςΤρόπος)\n"));
    assert!(τοπ_δ_σ.contains("  Τοπ. Δ.5 · Top. IV.5: 2 διαιρέσεις (ἝξεωςΚαὶἘνεργείαςΣύγχυσις, ΠρὸςΔύναμινΑἱρετόν)\n"));
    assert!(τοπ_δ_σ.contains("  Τοπ. Δ.6 · Top. IV.6: 3 διαιρέσεις (ΠρὸςὙποκείμενονΛέξις, ἘκΤοῦΜᾶλλονΓένουςΣκέψις, ΓένουςΚαὶΔιαφορᾶςΣτοιχεῖον)\n"));

    let τοπ_ε = ethos(&["inspect", "--divisions", "--chapters", "--book", "Top. V"]);
    assert!(τοπ_ε.status.success());
    let τοπ_ε_σ = κείμενον(τοπ_ε.stdout);
    let τοπ_ε_γραμμαί: Vec<&str> = τοπ_ε_σ.lines().collect();
    assert_eq!(
        τοπ_ε_γραμμαί.first().copied(),
        Some("κεφάλαια (9, 17 διαιρέσεις):")
    );
    assert_eq!(τοπ_ε_γραμμαί.len(), 10);

    let mut καλυπτόμενα_τοπ_ε: BTreeSet<u8> = BTreeSet::new();
    for γραμμή in &τοπ_ε_γραμμαί[1..] {
        let (κεφάλαιον_μέρος, _) = γραμμή.trim_start().split_once(": ").expect("κεφάλαιον: διαιρέσεις");
        let (ἑλλ, _) = κεφάλαιον_μέρος.split_once(" · ").expect("ἑλληνικὴ · λατινική");
        let τόπος = Locus::parse(ἑλλ, Style::Greek).expect("ἑλληνικὸν κεφάλαιον Τοπ. Ε");
        assert_eq!(τόπος.work(), ethica::Work::Top);
        let Some(ethica::Division::BookChapter(βκ)) = τόπος.division() else {
            panic!("ἀπροσδόκητος τόπος Τοπ. Ε: {ἑλλ}");
        };
        assert_eq!(βκ.book().number(), 5);
        assert!(καλυπτόμενα_τοπ_ε.insert(βκ.chapter()));
    }
    let mut ἀναμενόμενα_τοπ_ε: BTreeSet<u8> = BTreeSet::new();
    for ἐγγραφή in fs::read_dir(&φάκελος_τοπ).expect("ἀνάγνωσις docs/citations/Top") {
        let ὄνομα = ἐγγραφή.expect("ἐγγραφὴ Top").file_name();
        let ὄνομα = ὄνομα.to_str().expect("UTF-8 ὄνομα");
        let Some(κορμός) = ὄνομα.strip_suffix(".tsv") else {
            continue;
        };
        let (βιβλίον, κεφάλαιον) = κορμός.split_once('.').expect("βιβλίον.κεφάλαιον");
        if βιβλίον == "5" {
            let κ: u8 = κεφάλαιον.parse().expect("ἀριθμὸς κεφαλαίου Τοπ. Ε");
            assert!(ἀναμενόμενα_τοπ_ε.insert(κ));
        }
    }
    assert_eq!(ἀναμενόμενα_τοπ_ε.len(), 9);
    assert_eq!(
        καλυπτόμενα_τοπ_ε, ἀναμενόμενα_τοπ_ε,
        "ἀκάλυπτα κεφάλαια Τοπ. Ε: {:?}",
        ἀναμενόμενα_τοπ_ε
            .difference(&καλυπτόμενα_τοπ_ε)
            .collect::<Vec<_>>()
    );
    assert!(τοπ_ε_σ.contains("  Τοπ. Ε.1 · Top. V.1: 2 διαιρέσεις (ἸδίουΕἶδος, ΠρὸςἝτερονἸδίουΠρόβλημα)\n"));
    assert!(τοπ_ε_σ.contains("  Τοπ. Ε.2 · Top. V.2: 2 διαιρέσεις (ΜὴΔιὰΓνωριμωτέρωνΤρόπος, ΠλεονάκιςΕἰπεῖνΤρόπος)\n"));
    assert!(τοπ_ε_σ.contains("  Τοπ. Ε.3 · Top. V.3: 2 διαιρέσεις (ΠρὸςΑὑτὸἸδίουΧρῆσις, ΑἰσθητοῦἸδίουΚρίσις)\n"));
    assert!(τοπ_ε_σ.contains("  Τοπ. Ε.4 · Top. V.4: 2 διαιρέσεις (ἸδίουΠρὸςὙποκείμενονΤάξις, ἸδίουΧρονικὴΤάξις)\n"));
    assert!(τοπ_ε_σ.contains("  Τοπ. Ε.5 · Top. V.5: 1 διαίρεσις (ὉμοιομεροῦςἸδίουΣχέσις)\n"));
    assert!(τοπ_ε_σ.contains("  Τοπ. Ε.6 · Top. V.6: 1 διαίρεσις (ΦάσεωςΚαὶἈποφάσεωςΤόπος)\n"));
    assert!(τοπ_ε_σ.contains("  Τοπ. Ε.7 · Top. V.7: 2 διαιρέσεις (ὉμοίωςΚαὶὩσαύτωςἜχοντα, ΕἶναιΓίνεσθαιΦθείρεσθαι)\n"));
    assert!(τοπ_ε_σ.contains("  Τοπ. Ε.8 · Top. V.8: 3 διαιρέσεις (ἘκΤοῦΜᾶλλονἸδίουΤόπος, ἘκΤῶνὉμοίωςὙπαρχόντωνΤόπος, ὉμοίωςἘχόντωνΚαὶὙπαρχόντωνΔιαφορά)\n"));
    assert!(τοπ_ε_σ.contains("  Τοπ. Ε.9 · Top. V.9: 2 διαιρέσεις (ΔυνάμειἸδίουΚρίσις, ὙπερβολῇἸδίουΚρίσις)\n"));

    let τοπ_η = ethos(&["inspect", "--divisions", "--chapters", "--book", "Top. VII"]);
    assert!(τοπ_η.status.success());
    let τοπ_η_σ = κείμενον(τοπ_η.stdout);
    let τοπ_η_γραμμαί: Vec<&str> = τοπ_η_σ.lines().collect();
    assert_eq!(
        τοπ_η_γραμμαί.first().copied(),
        Some("κεφάλαια (5, 8 διαιρέσεις):")
    );
    assert_eq!(τοπ_η_γραμμαί.len(), 6);

    let mut καλυπτόμενα_τοπ_η: BTreeSet<u8> = BTreeSet::new();
    for γραμμή in &τοπ_η_γραμμαί[1..] {
        let (κεφάλαιον_μέρος, _) = γραμμή.trim_start().split_once(": ").expect("κεφάλαιον: διαιρέσεις");
        let (ἑλλ, _) = κεφάλαιον_μέρος.split_once(" · ").expect("ἑλληνικὴ · λατινική");
        let τόπος = Locus::parse(ἑλλ, Style::Greek).expect("ἑλληνικὸν κεφάλαιον Τοπ. Η");
        assert_eq!(τόπος.work(), ethica::Work::Top);
        let Some(ethica::Division::BookChapter(βκ)) = τόπος.division() else {
            panic!("ἀπροσδόκητος τόπος Τοπ. Η: {ἑλλ}");
        };
        assert_eq!(βκ.book().number(), 7);
        assert!(καλυπτόμενα_τοπ_η.insert(βκ.chapter()));
    }
    let mut ἀναμενόμενα_τοπ_η: BTreeSet<u8> = BTreeSet::new();
    for ἐγγραφή in fs::read_dir(&φάκελος_τοπ).expect("ἀνάγνωσις docs/citations/Top") {
        let ὄνομα = ἐγγραφή.expect("ἐγγραφὴ Top").file_name();
        let ὄνομα = ὄνομα.to_str().expect("UTF-8 ὄνομα");
        let Some(κορμός) = ὄνομα.strip_suffix(".tsv") else {
            continue;
        };
        let (βιβλίον, κεφάλαιον) = κορμός.split_once('.').expect("βιβλίον.κεφάλαιον");
        if βιβλίον == "7" {
            let κ: u8 = κεφάλαιον.parse().expect("ἀριθμὸς κεφαλαίου Τοπ. Η");
            assert!(ἀναμενόμενα_τοπ_η.insert(κ));
        }
    }
    assert_eq!(ἀναμενόμενα_τοπ_η.len(), 5);
    assert_eq!(
        καλυπτόμενα_τοπ_η, ἀναμενόμενα_τοπ_η,
        "ἀκάλυπτα κεφάλαια Τοπ. Η: {:?}",
        ἀναμενόμενα_τοπ_η
            .difference(&καλυπτόμενα_τοπ_η)
            .collect::<Vec<_>>()
    );
    assert!(τοπ_η_σ.contains("  Τοπ. Η.1 · Top. VII.1: 2 διαιρέσεις (ΜεγίστουΣυνέπεια, ΤαὐτοῦΔιαφωνία)\n"));
    assert!(τοπ_η_σ.contains("  Τοπ. Η.2 · Top. VII.2: 1 διαίρεσις (ΠρὸςΤαὐτὸνΤόπος)\n"));
    assert!(τοπ_η_σ.contains("  Τοπ. Η.3 · Top. VII.3: 2 διαιρέσεις (ἘναντίουὍρουΣύνθεσις, ὍρουΣύγκρισις)\n"));
    assert!(τοπ_η_σ.contains("  Τοπ. Η.4 · Top. VII.4: 1 διαίρεσις (ΠροχείρουΤόπουΕἶδος)\n"));
    assert!(τοπ_η_σ.contains("  Τοπ. Η.5 · Top. VII.5: 2 διαιρέσεις (ΣυμβεβηκότοςΠρόβλημα, ἈνασκευῆςΤρόποι)\n"));

    let τοπ_θ = ethos(&["inspect", "--divisions", "--chapters", "--book", "Top. VIII"]);
    assert!(τοπ_θ.status.success());
    let τοπ_θ_σ = κείμενον(τοπ_θ.stdout);
    let τοπ_θ_γραμμαί: Vec<&str> = τοπ_θ_σ.lines().collect();
    assert_eq!(
        τοπ_θ_γραμμαί.first().copied(),
        Some("κεφάλαια (14, 16 διαιρέσεις):")
    );
    assert_eq!(τοπ_θ_γραμμαί.len(), 15);

    let mut καλυπτόμενα_τοπ_θ: BTreeSet<u8> = BTreeSet::new();
    for γραμμή in &τοπ_θ_γραμμαί[1..] {
        let (κεφάλαιον_μέρος, _) = γραμμή.trim_start().split_once(": ").expect("κεφάλαιον: διαιρέσεις");
        let (ἑλλ, _) = κεφάλαιον_μέρος.split_once(" · ").expect("ἑλληνικὴ · λατινική");
        let τόπος = Locus::parse(ἑλλ, Style::Greek).expect("ἑλληνικὸν κεφάλαιον Τοπ. Θ");
        assert_eq!(τόπος.work(), ethica::Work::Top);
        let Some(ethica::Division::BookChapter(βκ)) = τόπος.division() else {
            panic!("ἀπροσδόκητος τόπος Τοπ. Θ: {ἑλλ}");
        };
        assert_eq!(βκ.book().number(), 8);
        assert!(καλυπτόμενα_τοπ_θ.insert(βκ.chapter()));
    }
    let mut ἀναμενόμενα_τοπ_θ: BTreeSet<u8> = BTreeSet::new();
    for ἐγγραφή in fs::read_dir(&φάκελος_τοπ).expect("ἀνάγνωσις docs/citations/Top") {
        let ὄνομα = ἐγγραφή.expect("ἐγγραφὴ Top").file_name();
        let ὄνομα = ὄνομα.to_str().expect("UTF-8 ὄνομα");
        let Some(κορμός) = ὄνομα.strip_suffix(".tsv") else {
            continue;
        };
        let (βιβλίον, κεφάλαιον) = κορμός.split_once('.').expect("βιβλίον.κεφάλαιον");
        if βιβλίον == "8" {
            let κ: u8 = κεφάλαιον.parse().expect("ἀριθμὸς κεφαλαίου Τοπ. Θ");
            assert!(ἀναμενόμενα_τοπ_θ.insert(κ));
        }
    }
    assert_eq!(ἀναμενόμενα_τοπ_θ.len(), 14);
    assert_eq!(
        καλυπτόμενα_τοπ_θ, ἀναμενόμενα_τοπ_θ,
        "ἀκάλυπτα κεφάλαια Τοπ. Θ: {:?}",
        ἀναμενόμενα_τοπ_θ
            .difference(&καλυπτόμενα_τοπ_θ)
            .collect::<Vec<_>>()
    );
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.1 · Top. VIII.1: 1 διαίρεσις (ΠαρὰΤὰςἈναγκαίαςΠρότασις)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.2 · Top. VIII.2: 1 διαίρεσις (ΣυλλογισμοῦἈγωγή)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.3 · Top. VIII.3: 1 διαίρεσις (ΔυσεπιχειρήτουΑἰτία)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.4 · Top. VIII.4: 1 διαίρεσις (ΔιαλεγομένουἜργον)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.5 · Top. VIII.5: 2 διαιρέσεις (ΣυνόδουΣκοπός, ΘέσεωςΔόξα)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.6 · Top. VIII.6: 1 διαίρεσις (ἈποκρίσεωςΚανών)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.7 · Top. VIII.7: 1 διαίρεσις (ἈσαφοῦςἈπάντησις)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.8 · Top. VIII.8: 1 διαίρεσις (ΣυλλογιστικῆςΠροτάσεωςΤάξις)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.9 · Top. VIII.9: 1 διαίρεσις (ἈδόξουὙποθέσεωςΕἶδος)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.10 · Top. VIII.10: 1 διαίρεσις (ἘνστάσεωςΕἶδος)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.11 · Top. VIII.11: 1 διαίρεσις (ΛόγουΕἶδος)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.12 · Top. VIII.12: 1 διαίρεσις (ΨευδοῦςΛόγουΤρόπος)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.13 · Top. VIII.13: 2 διαιρέσεις (ΤὸἘνἈρχῇΑἰτεῖσθαι, ΑἰτήσεωςἉμάρτημα)\n"));
    assert!(τοπ_θ_σ.contains("  Τοπ. Θ.14 · Top. VIII.14: 1 διαίρεσις (ΔιαλεκτικῆςἜργον)\n"));

    // Ἔγκυρον ἔργον ἄνευ διαιρέσεων.
    let ποιητική = ethos(&["inspect", "--divisions", "--chapters", "--book", "Poet."]);
    assert!(ποιητική.status.success());
    assert_eq!(κείμενον(ποιητική.stdout), "κεφάλαια (0, 0 διαιρέσεις):\n");

    // Ἀσύμβατα ἢ διπλᾶ ὀρίσματα --chapters ἀπορρίπτονται.
    for κακά in [
        &["inspect", "--divisions", "--chapters", "--chapters"][..],
        &["inspect", "--divisions", "--chapters", "--modules"][..],
        &["inspect", "--divisions", "--chapters", "--books"][..],
        &["inspect", "--divisions", "--chapters", "--module", "ψυχή"][..],
        &["inspect", "--divisions", "--chapters", "--locus", "I.1"][..],
        &["inspect", "--divisions", "--chapters", "--book"][..],
        &["inspect", "--divisions", "--chapters", "--book", "Α", "--book", "Β"][..],
    ] {
        let κακή = ethos(κακά);
        assert!(!κακή.status.success(), "ἔδει ἀπορρίψαι: {κακά:?}");
        assert!(κακή.stdout.is_empty());
        assert!(κείμενον(κακή.stderr).contains("--chapters"));
    }
}
