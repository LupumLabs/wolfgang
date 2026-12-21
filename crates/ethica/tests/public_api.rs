//! External-surface integration tests for `ethica`: exercises only crate-root
//! public re-exports, `const fn` Bekker parsing, stack-buffered allocation-free
//! `Display` formatting, custom external `Διαίρεσις` implementations, all three
//! plain `const` catalogues, and `core::error::Error` contracts.

use core::error::Error;
use core::fmt::{self, Write as _};

use ethica::{
    Bekker, BekkerRange, Book, Column, Locus, ParseError, Style, Work, ΔΙΑΓΡΑΦΗ, ΔΙΑΙΡΕΣΕΙΣ,
    Διάθεσις, Διαίρεσις, ΔιαιρέσεωςΛάθος, ΔιαφοραὶΠολιτείας, ΚατηγορίαςΓένος, ΚατηγορουμένουΛάθος,
    Κύριον, ΠΑΣΑΙ_ΑΙ_ΕΞΕΙΣ, Πολιτεία, ΠρὸςΤὸνὉρισμόν, Συμφέρον, ΣύμπτωσιςΔιαιρέσεως, ΤριαδικὴΣειρά,
    ΩΝΟΜΑΣΜΕΝΑΙ_ΕΞΕΙΣ, διαιρέσεις_ἑνότητος, εὑρίσκειν_διαίρεσιν, κρίνειν, ἐλέγχειν, ἐλέγχειν_πάσας,
    ἘλέγχουΛάθος, Ἑνότης, ἨθικὴἝξις, ἸδίουΔιορισμός, Ὀνομασία, Ὀρθή,
};

struct StackBuf<const N: usize> {
    buf: [u8; N],
    len: usize,
}

impl<const N: usize> StackBuf<N> {
    const fn new() -> Self {
        Self {
            buf: [0; N],
            len: 0,
        }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(&self.buf[..self.len]).expect("Display writes valid UTF-8")
    }
}

impl<const N: usize> fmt::Write for StackBuf<N> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let bytes = s.as_bytes();
        if self.len + bytes.len() > N {
            return Err(fmt::Error);
        }
        self.buf[self.len..self.len + bytes.len()].copy_from_slice(bytes);
        self.len += bytes.len();
        Ok(())
    }
}

const CONST_BEKKER: Bekker = match Bekker::parse("1279a22") {
    Ok(b) => b,
    Err(_) => panic!("valid Bekker coordinate"),
};

const CONST_RANGE: BekkerRange = match BekkerRange::parse("1279a22-b10") {
    Ok(r) => r,
    Err(_) => panic!("valid Bekker range"),
};

const CONST_BOOK: Book = match Book::parse("Γ", Style::Greek) {
    Some(b) => b,
    None => panic!("valid Greek book numeral"),
};

const CONST_WORK: Work = match Work::from_tag("Πολ.", Style::Greek) {
    Some(w) => w,
    None => panic!("valid Greek work tag"),
};

const CONST_LOCUS: Locus = match Locus::parse("Πολ. Γ.7 1279a22-b10", Style::Greek) {
    Ok(l) => l,
    Err(_) => panic!("valid Greek Politics locus"),
};

#[test]
fn catalogue_root_invariants_hold_from_external_crate() {
    assert_eq!(ἐλέγχειν_πάσας(), Ok(()));
    assert_eq!(ΔΙΑΙΡΕΣΕΙΣ.len(), 228);
    assert_eq!(Ἑνότης::ΠΑΣΑΙ.len(), 26);

    let total_species: usize = ΔΙΑΙΡΕΣΕΙΣ.iter().map(|entry| entry.εἴδη()).sum();
    assert_eq!(total_species, 614);

    let mut per_module_total = 0usize;
    for &module in Ἑνότης::ΠΑΣΑΙ {
        assert_eq!(Ἑνότης::ἐξ_ὀνόματος(module.ὄνομα()), Some(module));
        let count = διαιρέσεις_ἑνότητος(module).count();
        assert!(count > 0, "module {} has no divisions", module.ὄνομα());
        per_module_total += count;
    }
    assert_eq!(per_module_total, ΔΙΑΙΡΕΣΕΙΣ.len());

    for entry in ΔΙΑΙΡΕΣΕΙΣ {
        assert!(!entry.ὄνομα().is_empty());
        assert!(entry.εἴδη() > 0);
        let found = εὑρίσκειν_διαίρεσιν(entry.ὄνομα()).expect("entry resolves by exact name");
        assert_eq!(found.ὄνομα(), entry.ὄνομα());
        assert_eq!(found.ἑνότης(), entry.ἑνότης());
        assert_eq!(
            found.σύμπτωσις(entry.κύριος_τόπος()),
            ΣύμπτωσιςΔιαιρέσεως::Συμπίπτει
        );
    }
}

#[test]
fn plain_const_catalogues_are_exported_and_complete() {
    assert_eq!(ΔΙΑΓΡΑΦΗ.len(), 11);
    assert_eq!(ΠΑΣΑΙ_ΑΙ_ΕΞΕΙΣ.len(), 33);
    assert_eq!(ΩΝΟΜΑΣΜΕΝΑΙ_ΕΞΕΙΣ.len(), 29);
    assert_eq!(ΚατηγορίαςΓένος::ΠΑΝΤΑ.len(), 10);
    assert_eq!(ἸδίουΔιορισμός::ΠΑΝΤΕΣ.len(), 10);

    let small_honour_mean = ἨθικὴἝξις::Τριάδος {
        σειρά: ΤριαδικὴΣειρά::ΠερὶΜικρὰνΤιμήν,
        διάθεσις: Διάθεσις::Μέσον,
    };
    assert_eq!(small_honour_mean.ὀνομασία(), Ὀνομασία::Ἀνώνυμος);
    assert!(small_honour_mean.θέσις().ἐπαινετόν());
    assert_eq!(ἨθικὴἝξις::ἈφοβίαςὙπερβολή.ὀνομασία(), Ὀνομασία::Ἀνώνυμος);
}

#[test]
fn const_bekker_parsing_and_stack_buffered_display_work_without_alloc() {
    assert_eq!(CONST_BEKKER.page(), 1279);
    assert_eq!(CONST_BEKKER.column(), Column::Left);
    assert_eq!(CONST_BEKKER.line(), Some(22));
    assert_eq!(CONST_RANGE.start(), CONST_BEKKER);
    assert_eq!(CONST_BOOK.number(), 3);
    assert_eq!(CONST_WORK, Work::Pol);
    assert_eq!(CONST_LOCUS.work(), Work::Pol);

    let mut latin = StackBuf::<64>::new();
    write!(&mut latin, "{}", CONST_LOCUS.display(Style::Latin)).expect("fits in stack buffer");
    assert_eq!(latin.as_str(), "Pol. III.7 1279a22-b10");

    let mut greek = StackBuf::<64>::new();
    write!(&mut greek, "{}", CONST_LOCUS.display(Style::Greek)).expect("fits in stack buffer");
    assert_eq!(greek.as_str(), "Πολ. Γ.7 1279a22-b10");

    let reparsed = Locus::parse(latin.as_str(), Style::Latin).expect("Latin display round-trips");
    assert_eq!(reparsed, CONST_LOCUS);
}

#[test]
fn diairesis_is_publicly_implementable_and_checked_externally() {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Broken {
        A,
        B,
    }

    impl Διαίρεσις for Broken {
        type Διαφοραί = bool;
        const ΕΙΔΗ: &'static [Self] = &[Self::A, Self::B];
        const ΔΙΑΦΟΡΑΙ: &'static [bool] = &[true, false];
        fn εἶδος(_: bool) -> Self {
            Self::A
        }
        fn διαφοραί(self) -> bool {
            matches!(self, Self::A)
        }
    }

    assert_eq!(ἐλέγχειν::<Πολιτεία>(), Ok(()));
    let kingship = Πολιτεία::Ὀρθή(Ὀρθή::Βασιλεία);
    assert_eq!(
        kingship.διαφοραί(),
        ΔιαφοραὶΠολιτείας {
            κύριον: Κύριον::Εἷς,
            συμφέρον: Συμφέρον::Κοινόν,
        }
    );

    let err = ἐλέγχειν::<Broken>().expect_err("broken map must fail ἐλέγχειν");
    assert_error_display(&err);
    let erased = ἘλέγχουΛάθος::from(err);
    assert_error_display(&erased);
    assert!(matches!(erased, ἘλέγχουΛάθος::Ἀσύμφωνα));
}

#[test]
fn non_exhaustive_error_and_editorial_enums_work_externally() {
    let parse_err = Locus::parse("not a locus", Style::Latin).expect_err("malformed input");
    assert_error_display(&parse_err);
    assert!(matches!(parse_err, ParseError::Malformed));

    let pred_err = κρίνειν::<u8>(&[], |_| true, |_| true, ΠρὸςΤὸνὉρισμόν::ἘνΤῷὉρισμῷ)
        .expect_err("empty cases");
    assert_error_display(&pred_err);
    assert!(matches!(pred_err, ΚατηγορουμένουΛάθος::ΚενὸνΠρᾶγμα));

    let work_label = match CONST_LOCUS.work() {
        Work::Pol => "pol",
        _ => "other",
    };
    assert_eq!(work_label, "pol");

    let module_label = match εὑρίσκειν_διαίρεσιν("Πολιτεία")
        .expect("Πολιτεία exists")
        .ἑνότης()
    {
        Ἑνότης::Πολιτεία => "politeia",
        _ => "other",
    };
    assert_eq!(module_label, "politeia");

    let bad_len: ΔιαιρέσεωςΛάθος<Πολιτεία> =
        ΔιαιρέσεωςΛάθος::ἌνισαΤὸνἈριθμόν {
            εἴδη: 6,
            διαφοραί: 5,
        };
    assert_error_display(&bad_len);
}

fn assert_error_display(err: &dyn Error) {
    let mut buf = StackBuf::<256>::new();
    write!(&mut buf, "{err}").expect("error display fits");
    assert!(!buf.as_str().is_empty());
}
