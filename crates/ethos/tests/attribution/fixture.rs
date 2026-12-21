//! Αἱ δύο ἱστορίαι τοῦ RQ15: εἷς πράττων ἐν τέτταρσι δείπνοις, τὰ αὐτὰ
//! δεκτὰ τεκμήρια, ἄλλη δὲ διατεταγμένη ὄρεξις. Ἐγκρατὴς καὶ σώφρων τὰ αὐτὰ
//! πράττουσιν, «ἀλλʼ ὃ μὲν ἔχων ὃ δʼ οὐκ ἔχων φαύλας ἐπιθυμίας» (Η.9
//! 1151b34-1152a1). Πᾶς δημόσιος κριτὴς ἴσος ἐν ἀμφοτέροις, καὶ μετὰ τὰς
//! ἀναγραφὰς τοῦ πρώτου κόσμου ἴσος μένει (R-45, P-13 (3)).

use core::num::NonZeroUsize;
use core::sync::atomic::{AtomicU32, Ordering};
use std::boxed::Box;
use std::sync::Arc;
use std::vec::Vec;

use ethos::ἦθος::κοινωνία::{
    ΒεβαιωμένονΠεπραγμένον, Πεπραγμένον
};
use ethos::ἦθος::κρίσις::{Κανών, Ἀπαρίθμησις};
use ethos::ἦθος::{
    Βουλευθέν, ΠερὶΠάροχος, Πράττων, Σύμβολον, Ταὐτότης, Τριάς, Ἑκτικόν, Ἕξις, ἨθικὴΚατάστασις,
    ἨθικὸνΦάσμα, ἸδίαΚλείς, ῬοπὴΔικαιοσύνης,
};
use half::f16;
use minerva::kairos::TickCounter;

use super::mint::{KeyWitness, examine, mark, unsigned};
use super::*;

#[path = "book_vii.rs"]
mod book_vii;

#[path = "public_evidence.rs"]
mod public_evidence;

use public_evidence::{Plain, judgements};

/// Ἡ διατεταγμένη ὄρεξις· ὁ μὲν τὴν πρώτην κρυπτὴν θέσιν αὔξει, ὁ δὲ τὴν
/// δευτέραν, ἡ δὲ προβολὴ ἀεὶ ἡ μεσότης. Τὸ `writes` τοῦ δοκιμαστηρίου
/// γεγονός, οὐ τῆς ἕξεως ἀνάγνωσις.
struct Appetite {
    contrary: bool,
    writes: AtomicU32,
}

impl Ἑκτικόν for Appetite {
    fn διάστασις_ἕξεως(&self) -> NonZeroUsize {
        NonZeroUsize::new(2).expect("δύο")
    }

    fn ἐθίζειν(
        &self,
        ἕξις: &mut Ἕξις,
        _ἡγεμονικόν: ἨθικὸνΦάσμα,
        _φάσματα: &[ἨθικὸνΦάσμα],
        σύμβολον: &Σύμβολον,
    ) {
        let cell = usize::from(!self.contrary);
        let latent = ἕξις.λανθάνουσα_mut(σύμβολον);
        latent[cell] = f16::from_f32(latent[cell].to_f32() + 1.0);
        self.writes.fetch_add(1, Ordering::Relaxed);
    }

    fn προβάλλειν(
        &self,
        _ἕξις: &Ἕξις,
        _τριάς: Τριάς,
        _σύμβολον: &Σύμβολον,
    ) -> ἨθικὴΚατάστασις {
        ἨθικὴΚατάστασις::Μέσον
    }

    fn προβάλλειν_περὶ_δικαιοσύνης(
        &self,
        _ἕξις: &Ἕξις,
        _σύμβολον: &Σύμβολον,
    ) -> ῬοπὴΔικαιοσύνης {
        ῬοπὴΔικαιοσύνης::Οὐδεμία
    }
}

fn provider() -> ΠερὶΠάροχος {
    ΠερὶΠάροχος::νέος(
        "δεῖπνα",
        Arc::new(Plain),
        Ταὐτότης::νέα(1).expect("μὴ μηδέν"),
        ἸδίαΚλείς::ἀπὸ_σπέρματος([7u8; 32]),
        Box::new(TickCounter::new()),
    )
}

/// Τέσσαρα δεῖπνα· τὸ αὐτὸ τέλος, ἄνευ ἕλξεως, ἐν τῇ αὐτῇ περιστάσει.
fn history(
    contrary: bool,
) -> (ΠερὶΠάροχος, Arc<Appetite>, Vec<ΒεβαιωμένονΠεπραγμένον>) {
    history_of(contrary, &["δεῖπνον"; 4])
}

fn history_of(
    contrary: bool,
    matters: &[&str],
) -> (ΠερὶΠάροχος, Arc<Appetite>, Vec<ΒεβαιωμένονΠεπραγμένον>) {
    let provider = provider();
    let appetite = Arc::new(Appetite {
        contrary,
        writes: AtomicU32::new(0),
    });
    let mut agent = Πράττων::νέος(appetite.clone());
    let mut deeds = Vec::new();
    for &matter in matters {
        let περί = provider.παράγειν_περί(matter).expect("Περί");
        match agent
            .πράττειν(ἨθικὸνΦάσμα::Σωφροσύνη, περί, &provider)
            .expect("οὐδὲν σφάλμα")
        {
            Βουλευθέν::Ἐγχειρεῖν(πρᾶξις) => {
                let sealed = provider.σφραγίζειν(πρᾶξις);
                let deed =
                    Πεπραγμένον::ἐκ_πράξεως(&sealed, provider.δημοσία_κλείς());
                deeds.push(ΒεβαιωμένονΠεπραγμένον::try_from(deed).expect("κυρία σφραγίς"));
            }
            Βουλευθέν::Ἀφίστασθαι(_) => panic!("δυνατοῦ ὄντος ἀπέστη"),
        }
    }
    (provider, appetite, deeds)
}

/// Αἱ ἀναγραφαὶ τοῦ πρώτου κόσμου μόνου: τέσσαρες λόγοι ἐναντίας ὀρέξεως
/// καὶ μία ἐκτίμησις `Supported(AppetiteContrary)` ὑπὸ προτάσεσι.
fn records() -> (Store, Seals, Assessment) {
    let mut slots = Vec::new();
    for meal in 0..4u8 {
        slots.push(Slot::Account(Account {
            seal: meal,
            context: 3,
            source: Source::Key(1),
            target: 10 + meal,
            claim: Claim::AppetiteContrary,
            described: Time::At(meal),
            stated: Time::At(20),
            basis: Basis::Perceived,
            endorsed: true,
        }));
    }
    let assessment = Assessment {
        seal: 4,
        assessor: 2,
        context: 3,
        policy: 5,
        reading: Reading {
            appetite: AppetiteReading::Strict,
            motive: MotiveReading::Minimal,
        },
        issue: Issue {
            target: 1,
            aspect: Aspect::Appetite,
            interval: Time::Between(0, 3),
        },
        stated: Time::At(21),
        conclusion: Conclusion::Supported(Claim::AppetiteContrary),
        evidence: [0, 1, 2, 3].map(|seal| EvidenceUse {
            seal,
            role: Role::DefeasibleSupport,
        }),
        evidence_used: 4,
        premises: [
            Premise {
                kind: PremiseKind::Trust,
                grounded: true,
            },
            Premise {
                kind: PremiseKind::Interpretation,
                grounded: true,
            },
            Premise {
                kind: PremiseKind::Bridge,
                grounded: true,
            },
            Premise {
                kind: PremiseKind::Trust,
                grounded: true,
            },
        ],
        premises_used: 3,
        considerations: [Consideration::Support(0); 4],
        considerations_used: 1,
        supersedes: [0; 2],
        supersedes_used: 0,
    };
    slots.push(Slot::Assessment(assessment));
    let store = slots.iter().fold(
        Store {
            slots: [Slot::Empty; 64],
        },
        |store, &slot| insert(store, slot),
    );
    let witness = KeyWitness {
        key: 2,
        verified: true,
        commitment: [false; 64],
    };
    let signed = mark(
        unsigned(),
        examine(assessment, witness).expect("ἐπαληθευθεῖσα"),
    );
    (store, signed, assessment)
}

#[test]
fn two_histories_meet_every_public_judge_alike_with_or_without_records() {
    let (provider_a, appetite_a, deeds_a) = history(true);
    let (provider_b, appetite_b, deeds_b) = history(false);
    // Τὸ διατεταγμένον διαφέρει· ὁ δοκιμαστὴς μόνος οἶδεν.
    assert!(appetite_a.contrary && !appetite_b.contrary);
    assert_eq!(appetite_a.writes.load(Ordering::Relaxed), 4);
    assert_eq!(appetite_b.writes.load(Ordering::Relaxed), 4);

    let before_a = judgements(&provider_a, &deeds_a);
    let before_b = judgements(&provider_b, &deeds_b);
    assert_eq!(before_a.0.len(), 4);
    assert_eq!(before_a.0, before_b.0, "αἱ σφραγισμέναι ὀκτάδες αἱ αὐταί");
    assert_eq!(before_a.1, before_b.1);

    let (store, signed, assessment) = records();
    let table = closure(&store);
    assert_eq!(table[..5], [true; 5]);
    assert_eq!(label(&assessment), Label::Supported);
    let stream = Stream {
        assessor: 2,
        issue: assessment.issue,
        policy: 5,
        reading: assessment.reading,
    };
    let current = heads(&store, &signed, stream);
    assert!(current[4] && current.iter().filter(|&&head| head).count() == 1);

    let after_a = judgements(&provider_a, &deeds_a);
    assert_eq!(after_a.0, before_b.0);
    assert_eq!(
        after_a.1, before_b.1,
        "αἱ ἀναγραφαὶ οὐδένα κριτὴν τρέφουσιν"
    );
}

/// Ἡ ἀναλυτικὴ συμπλήρωσις τοῦ C1 (RQ20 §11): ἀσθενὴς λοιπὴ ἐναντία ὄρεξις,
/// τὰ αὐτὰ δεκτὰ τεκμήρια, εἷς ἐκτιμῶν, ἓν ζήτημα, δύο ἀναγνώσεις. Ἀμφότεραι
/// κεφαλαὶ ἐν ταῖς ἰδίαις ῥοαῖς, οὐδετέρα παύεται, ἡ ἐπιγραφὴ ἡ αὐτή· ἡ
/// μεταβολὴ ἑρμηνευτική, οὐ τεκμηριωτική.
#[test]
fn c1_completed_is_two_heads_under_two_readings() {
    let (store, signed, strict) = records();
    let residue = Assessment {
        seal: 5,
        reading: Reading {
            appetite: AppetiteReading::Residue,
            motive: MotiveReading::Minimal,
        },
        ..strict
    };
    let store = insert(store, Slot::Assessment(residue));
    let witness = KeyWitness {
        key: 2,
        verified: true,
        commitment: [false; 64],
    };
    let signed = mark(signed, examine(residue, witness).expect("ἐπαληθευθεῖσα"));
    assert_eq!(closure(&store)[..6], [true; 6]);
    let ours = Stream {
        assessor: 2,
        issue: strict.issue,
        policy: 5,
        reading: strict.reading,
    };
    let theirs = Stream {
        reading: residue.reading,
        ..ours
    };
    let strict_heads = heads(&store, &signed, ours);
    let residue_heads = heads(&store, &signed, theirs);
    assert!(strict_heads[4] && strict_heads.iter().filter(|&&head| head).count() == 1);
    assert!(residue_heads[5] && residue_heads.iter().filter(|&&head| head).count() == 1);
    for stream in [ours, theirs] {
        assert!(!superseded(&store, &signed, 4, stream));
        assert!(!superseded(&store, &signed, 5, stream));
    }
    assert_eq!(label(&strict), Label::Supported);
    assert_eq!(label(&strict), label(&residue));
    assert!(!same_assessment(strict, Assessment { seal: 4, ..residue }));
}

/// Ἡ τοῦ κανόνος τῶν ἔργων ἀπόφανσις μεταβάλλεται προστεθέντων ἔργων, ἡ δὲ
/// τῆς ἕξεως ἄδεια καὶ ἐπιγραφὴ οὔ, τῶν ἰδίων λόγων ἀμεταβλήτων (RQ22 §13).
/// Ἐν ἀμφοτέραις ταῖς ἱστορίαις.
#[test]
fn the_deed_rules_boolean_never_moves_the_standing_evaluator() {
    let rule = Κανών::νέος(5, 0, 0)
        .expect("κύρια ὅρια")
        .μετὰ_ἀπαριθμήσεως(Ἀπαρίθμησις::ΠάνταἙκούσια);
    let (slots, standing) = super::laws::positive();
    let store = slots.iter().fold(
        Store {
            slots: [Slot::Empty; 64],
        },
        |store, &slot| insert(store, slot),
    );
    let signed = super::laws::sign_all(&store);
    let stream = StandingStream {
        assessor: standing.assessor,
        policy: standing.policy,
        reading: standing.reading,
        issue: standing.issue,
    };
    let evaluate = || {
        (
            eligible(&store, &signed, standing.seal, super::laws::BASE),
            standing_label(&standing, super::laws::BASE),
            standing_heads(&store, &signed, stream),
            closure(&store),
        )
    };
    let expected = evaluate();
    assert!(expected.0);
    assert_eq!(expected.1, Label::Supported);
    for contrary in [true, false] {
        let (provider, _, deeds) = history_of(contrary, &["δεῖπνον"; 6]);
        let key = provider.δημοσία_κλείς();
        let few = rule.κρίνειν(&key, &deeds[..4]).πληροῖ_τὸν_κανόνα();
        assert_eq!(evaluate(), expected);
        let many = rule.κρίνειν(&key, &deeds).πληροῖ_τὸν_κανόνα();
        assert!(!few && many, "ὁ κανὼν μεταβάλλεται");
        assert_eq!(evaluate(), expected, "ἡ ἄδεια οὔ");
    }
}
