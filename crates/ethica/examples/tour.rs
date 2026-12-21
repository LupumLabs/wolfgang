//! Standalone tour of `ethica`: division bijections, the EN II.7 virtue table,
//! compile-time Bekker locators, and catalogue lookup across all 228 divisions.

use ethica::{
    Locus, Style, Work, ΔΙΑΓΡΑΦΗ, ΔΙΑΙΡΕΣΕΙΣ, Διάθεσις, Διαίρεσις, ΔιαφοραὶΠολιτείας, Κύριον,
    ΠΑΣΑΙ_ΑΙ_ΕΞΕΙΣ, Πολιτεία, Συμφέρον, ΣύμπτωσιςΔιαιρέσεως, ΤριαδικὴΣειρά, ΩΝΟΜΑΣΜΕΝΑΙ_ΕΞΕΙΣ,
    εὑρίσκειν_διαίρεσιν, ἐλέγχειν, ἐλέγχειν_πάσας, Ἑνότης, ἨθικὴἝξις, Ὀνομασία, Ὀρθή,
};

const POL_III_7: Locus = match Locus::parse("Πολ. Γ.7 1279a22-b10", Style::Greek) {
    Ok(locus) => locus,
    Err(_) => panic!("valid Greek Politics locus"),
};

const TOP_V_1: Locus = match Locus::parse("Top. V.1", Style::Latin) {
    Ok(locus) => locus,
    Err(_) => panic!("valid Latin Topics locus"),
};

fn main() {
    // 1. Verify every division bijection in the catalogue in one no_std call.
    ἐλέγχειν_πάσας().expect("every shipped division obeys Διαίρεσις laws");
    let total_species: usize = ΔΙΑΙΡΕΣΕΙΣ.iter().map(|entry| entry.εἴδη()).sum();
    println!(
        "1. Catalogue verified: {} divisions, {} species, {} modules",
        ΔΙΑΙΡΕΣΕΙΣ.len(),
        total_species,
        Ἑνότης::ΠΑΣΑΙ.len(),
    );

    // 2. Round-trip a closed Aristotelian division (EN VIII.10 / Pol. III.7).
    ἐλέγχειν::<Πολιτεία>().expect("Πολιτεία bijection holds");
    let kingship = Πολιτεία::Ὀρθή(Ὀρθή::Βασιλεία);
    let diff = kingship.διαφοραί();
    assert_eq!(
        diff,
        ΔιαφοραὶΠολιτείας {
            κύριον: Κύριον::Εἷς,
            συμφέρον: Συμφέρον::Κοινόν,
        }
    );
    assert_eq!(Πολιτεία::εἶδος(diff), kingship);
    println!("2. Division round-trip: {kingship:?} <-> {diff:?}");

    // 3. Inspect the EN II.7 virtue table (ΔΙΑΓΡΑΦΗ) including unnamed states.
    let small_honour_mean = ἨθικὴἝξις::Τριάδος {
        σειρά: ΤριαδικὴΣειρά::ΠερὶΜικρὰνΤιμήν,
        διάθεσις: Διάθεσις::Μέσον,
    };
    assert_eq!(small_honour_mean.ὀνομασία(), Ὀνομασία::Ἀνώνυμος);
    assert!(small_honour_mean.θέσις().ἐπαινετόν());
    println!(
        "3. EN II.7 table: {} rows, {} total states ({} named); small-honour mean = {:?}",
        ΔΙΑΓΡΑΦΗ.len(),
        ΠΑΣΑΙ_ΑΙ_ΕΞΕΙΣ.len(),
        ΩΝΟΜΑΣΜΕΝΑΙ_ΕΞΕΙΣ.len(),
        small_honour_mean.ὀνομασία(),
    );

    // 4. Query compile-time Bekker locators across Greek and Latin styles.
    assert_eq!(POL_III_7.work(), Work::Pol);
    let politeia = εὑρίσκειν_διαίρεσιν("Πολιτεία").expect("Πολιτεία present");
    assert_eq!(
        politeia.σύμπτωσις(POL_III_7),
        ΣύμπτωσιςΔιαιρέσεως::Συμπίπτει
    );
    println!(
        "4. Bekker locus: {} == {} (matches {} via {:?})",
        POL_III_7.display(Style::Greek),
        POL_III_7.display(Style::Latin),
        politeia.ὄνομα(),
        politeia.ἑνότης(),
    );

    println!(
        "   Divisions overlapping {} ({}):",
        TOP_V_1.display(Style::Latin),
        TOP_V_1.display(Style::Greek),
    );
    for entry in ΔΙΑΙΡΕΣΕΙΣ.iter().filter(|entry| {
        entry.σύμπτωσις(TOP_V_1) == ΣύμπτωσιςΔιαιρέσεως::Συμπίπτει
    }) {
        println!(
            "   - [{}] {} ({} species)",
            entry.ἑνότης(),
            entry.ὄνομα(),
            entry.εἴδη(),
        );
    }
}
