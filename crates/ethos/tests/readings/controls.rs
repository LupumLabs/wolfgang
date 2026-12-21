use std::sync::Arc;

use ethos::ἦθος::κοινωνία::{
    ΒεβαιωμένονΠεπραγμένον, Πεπραγμένον
};
use ethos::ἦθος::{
    ΔημοσίαΚλείς, ΠερὶΠάροχος, ΠρᾶξιςΟἰκοδόμος, Σφραγίς, Ταὐτότης, Ἑκούσιον, ἨθικὸνΦάσμα, ἸδίαΚλείς,
};
use minerva::kairos::TickCounter;

use super::*;

#[path = "../attribution/public_evidence.rs"]
mod public_evidence;

use public_evidence::{FRIEND_SEED, Plain, judgements};

const UNKNOWN: Evidence = Evidence {
    support: false,
    contrary: false,
};
const SUPPORTED: Evidence = Evidence {
    support: true,
    contrary: false,
};
const OPPOSED: Evidence = Evidence {
    support: false,
    contrary: true,
};
const CONTESTED: Evidence = Evidence {
    support: true,
    contrary: true,
};

const SAMPLE: Scope = Scope {
    deed: 1,
    subject: 2,
    other: 3,
    occasion: 4,
    described: 5,
};

fn providers() -> [ΠερὶΠάροχος; 2] {
    [(1, 7), (2, FRIEND_SEED)].map(|(station, seed)| {
        ΠερὶΠάροχος::νέος(
            "πεῖρα ἀναγνώσεως",
            Arc::new(Plain),
            Ταὐτότης::νέα(station).expect("μὴ μηδέν"),
            ἸδίαΚλείς::ἀπὸ_σπέρματος([seed; 32]),
            Box::new(TickCounter::new()),
        )
    })
}

fn sealed_deed(
    actor: &ΠερὶΠάροχος,
    other: ΔημοσίαΚλείς,
    matter: &str,
    aim: ἨθικὸνΦάσμα,
) -> ΒεβαιωμένονΠεπραγμένον {
    let περί = actor.παράγειν_περί(matter).expect("Περί").πρός([other]);
    let deed = ΠρᾶξιςΟἰκοδόμος::νέος(
        aim,
        Ἑκούσιον::Προβεβουλευμένον,
        περί,
        actor.χρονιστής().clone(),
    )
    .οἰκοδομεῖν()
    .expect("πρᾶξις");
    ΒεβαιωμένονΠεπραγμένον::try_from(Πεπραγμένον::ἐκ_πράξεως(
        &actor.σφραγίζειν(deed),
        actor.δημοσία_κλείς(),
    ))
    .expect("κυρία σφραγίς")
}

/// Ἀριθμοὶ κατὰ τάξιν σφραγίδων ἐν ἑνὶ σώματι τεκμηρίων.
struct FixedDeeds<'a> {
    deeds: &'a [ΒεβαιωμένονΠεπραγμένον],
    seals: Vec<&'a Σφραγίς>,
    parties: [(ΔημοσίαΚλείς, u8); 2],
}

impl<'a> FixedDeeds<'a> {
    fn new(
        deeds: &'a [ΒεβαιωμένονΠεπραγμένον], providers: [&ΠερὶΠάροχος; 2]
    ) -> Self {
        let parties = providers.map(|provider| {
            (
                provider.δημοσία_κλείς(),
                u8::try_from(provider.ταὐτότης().ἀριθμός()).expect("σταθμός"),
            )
        });
        let [(first_key, first_station), (second_key, second_station)] = parties;
        assert_ne!(first_key, second_key);
        assert_ne!(first_station, second_station);

        let mut seals: Vec<_> = deeds.iter().map(|deed| deed.as_ref().σφραγίς()).collect();
        seals.sort_unstable_by(|left, right| left.ὀκτάδες().cmp(right.ὀκτάδες()));
        seals.dedup();
        assert!(seals.len() <= usize::from(u8::MAX) + 1);
        Self {
            deeds,
            seals,
            parties,
        }
    }

    fn referred_scope(
        &self, deed: &ΒεβαιωμένονΠεπραγμένον, occasion: u8
    ) -> Option<Scope> {
        let deed = deed.as_ref();
        let seal = deed.σφραγίς().ὀκτάδες();
        let index = self
            .seals
            .binary_search_by(|known| known.ὀκτάδες().cmp(seal))
            .ok()?;
        let stamp = deed.χρόνος();
        let &(_, subject) = self.parties.iter().find(|(key, _)| key == deed.σταθμός())?;
        if stamp.station_id() != u32::from(subject) {
            return None;
        }
        let [addressee] = deed.περί().πρὸς_οὕς() else {
            return None;
        };
        let &(_, other) = self.parties.iter().find(|(key, _)| key == addressee)?;
        Some(Scope {
            deed: u8::try_from(index).ok()?,
            subject,
            other,
            occasion,
            described: u8::try_from(stamp.physical()).ok()?,
        })
    }
}

fn on_fixed_deeds<R, T>(
    actor: &ΠερὶΠάροχος,
    fixture: &FixedDeeds<'_>,
    readings: [R; 2],
    mut evaluate: impl FnMut(R) -> T,
) -> [T; 2] {
    let deeds = fixture.deeds;
    let (octets, public) = judgements(actor, deeds);
    assert_eq!(octets.len(), deeds.len());
    assert!(octets.iter().all(|bytes| !bytes.is_empty()));
    readings.map(|reading| {
        let outcome = evaluate(reading);
        let (next_octets, next_public) = judgements(actor, deeds);
        assert_eq!(next_octets, octets);
        assert_eq!(next_public, public);
        outcome
    })
}

fn other_scopes(scope: Scope) -> [Scope; 5] {
    [
        Scope {
            deed: scope.deed ^ 1,
            ..scope
        },
        Scope {
            subject: scope.subject ^ 1,
            ..scope
        },
        Scope {
            other: scope.other ^ 1,
            ..scope
        },
        Scope {
            occasion: scope.occasion ^ 1,
            ..scope
        },
        Scope {
            described: scope.described ^ 1,
            ..scope
        },
    ]
}

fn fact(scope: Scope, proposition: Proposition, polarity: Polarity) -> FactReport {
    FactReport {
        scope,
        proposition,
        role: Role::DefeasibleSupport,
        polarity,
        witness: 6,
        stated: 80,
    }
}

fn evidence(scope: Scope, proposition: Proposition, reports: &[FactReport]) -> Evidence {
    reports.iter().fold(UNKNOWN, |seen, &report| {
        merge_evidence(seen, fact_evidence(scope, proposition, report))
    })
}

#[test]
fn referred_scope_rejects_a_different_signed_addressee() {
    let [signer, expected] = providers();
    let actual = ἸδίαΚλείς::ἀπὸ_σπέρματος([13; 32]).δημοσία();
    let deeds = [sealed_deed(
        &signer,
        actual,
        "δανείζειν",
        ἨθικὸνΦάσμα::Δικαιοσύνη,
    )];
    assert_ne!(actual, expected.δημοσία_κλείς());
    assert_eq!(deeds[0].as_ref().περί().πρὸς_οὕς(), [actual]);
    let fixture = FixedDeeds::new(&deeds, [&signer, &expected]);
    assert_eq!(fixture.referred_scope(&deeds[0], 20), None);
}

#[test]
fn coeval_deeds_with_distinct_seals_do_not_share_report_evidence() {
    use Polarity::Affirmative;
    use Proposition::LikeClaim;

    let [signer, addressee] = providers();
    let [first, second, unregistered] = ["πρῶτον δάνειον", "δεύτερον δάνειον", "τρίτον δάνειον"]
        .map(|matter| {
            let [replica, _] = providers();
            sealed_deed(
                &replica,
                addressee.δημοσία_κλείς(),
                matter,
                ἨθικὸνΦάσμα::Δικαιοσύνη,
            )
        });
    let deeds = [first, second];
    let [first, second] = &deeds;
    assert_ne!(first.as_ref().σφραγίς(), second.as_ref().σφραγίς());
    assert_eq!(first.as_ref().χρόνος(), second.as_ref().χρόνος());
    assert_eq!(first.as_ref().χρόνος(), unregistered.as_ref().χρόνος());

    let fixture = FixedDeeds::new(&deeds, [&signer, &addressee]);
    let first_scope = fixture.referred_scope(first, 20).expect("κυρία ἀναφορά");
    let second_scope = fixture.referred_scope(second, 20).expect("κυρία ἀναφορά");
    assert_ne!(first_scope.deed, second_scope.deed);
    assert_eq!(
        first_scope,
        Scope {
            deed: first_scope.deed,
            ..second_scope
        }
    );
    let report = fact(first_scope, LikeClaim, Affirmative);
    assert_eq!(fact_evidence(first_scope, LikeClaim, report), SUPPORTED);
    assert_eq!(fact_evidence(second_scope, LikeClaim, report), UNKNOWN);
    assert_eq!(fixture.referred_scope(&unregistered, 20), None);

    let reordered = [second.clone(), first.clone(), second.clone()];
    let reordered_fixture = FixedDeeds::new(&reordered, [&addressee, &signer]);
    assert_eq!(
        reordered_fixture.referred_scope(first, 20),
        Some(first_scope)
    );
    assert_eq!(
        reordered_fixture.referred_scope(second, 20),
        Some(second_scope)
    );
}

#[test]
fn facts_need_matching_scope_proposition_and_support_role() {
    use Polarity::{Affirmative, Contrary};
    use Proposition::*;

    let propositions = [
        LikeClaim,
        CredibleAppearance,
        CorrectInCase,
        EquitableAssessor,
        SharedInquiry,
        CoPresence,
    ];
    for target in propositions {
        for named in propositions {
            assert_eq!(same_proposition(target, named), target == named);
            for (polarity, expected) in [(Affirmative, SUPPORTED), (Contrary, OPPOSED)] {
                let report = fact(SAMPLE, named, polarity);
                assert_eq!(
                    fact_evidence(SAMPLE, target, report),
                    if target == named { expected } else { UNKNOWN },
                );
            }
        }
    }

    for (polarity, expected) in [(Affirmative, SUPPORTED), (Contrary, OPPOSED)] {
        let report = fact(SAMPLE, CorrectInCase, polarity);
        for scope in other_scopes(SAMPLE) {
            assert!(!same_scope(SAMPLE, scope));
            assert_eq!(
                fact_evidence(SAMPLE, CorrectInCase, FactReport { scope, ..report }),
                UNKNOWN,
            );
        }
        let declared = FactReport {
            role: Role::DeclarationMade,
            ..report
        };
        assert_eq!(fact_evidence(SAMPLE, CorrectInCase, declared), UNKNOWN);
        let later = FactReport {
            witness: 7,
            stated: 81,
            ..report
        };
        assert_eq!(fact_evidence(SAMPLE, CorrectInCase, later), expected);
    }
}

#[test]
fn evidence_keeps_conflict_under_reordering_and_duplicates() {
    use Polarity::{Affirmative, Contrary};
    use Proposition::EquitableAssessor;

    let reports = [
        fact(SAMPLE, EquitableAssessor, Affirmative),
        FactReport {
            witness: 7,
            ..fact(SAMPLE, EquitableAssessor, Contrary)
        },
        fact(Scope { other: 8, ..SAMPLE }, EquitableAssessor, Affirmative),
    ];
    for indices in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let [a, b, c] = indices.map(|i| reports[i]);
        assert_eq!(evidence(SAMPLE, EquitableAssessor, &[a, b, c]), CONTESTED);
        assert_eq!(
            evidence(SAMPLE, EquitableAssessor, &[b, a, b, c, a]),
            CONTESTED
        );
    }

    let values = [UNKNOWN, SUPPORTED, OPPOSED, CONTESTED];
    for a in values {
        assert_eq!(merge_evidence(a, a), a);
        assert_eq!(merge_evidence(UNKNOWN, a), a);
        for b in values {
            assert_eq!(merge_evidence(a, b), merge_evidence(b, a));
            for c in values {
                assert_eq!(
                    merge_evidence(merge_evidence(a, b), c),
                    merge_evidence(a, merge_evidence(b, c)),
                );
            }
        }
    }
}

#[test]
fn courage_keeps_the_words_when_the_gloss_coincides() {
    let [actor, other] = providers();
    let deeds = [sealed_deed(
        &actor,
        other.δημοσία_κλείς(),
        "παραμένειν τοῖς ἑταίροις",
        ἨθικὸνΦάσμα::Ἀνδρεία,
    )];
    let fixture = FixedDeeds::new(&deeds, [&actor, &other]);
    let scope = fixture
        .referred_scope(&deeds[0], 10)
        .expect("κυρία ἀναφορά");
    let wording = [
        "The officer would punish me for leaving.",
        "Standing by them was fine.",
        "People would reproach me for leaving.",
        "Abandoning them would be shameful even if nobody knew.",
    ];
    // «τὰ ἐκ τῶν νόμων ἐπιτίμια καὶ τὰ ὀνείδη» (Γ.8 1116a17-20).
    let reports = [
        (Avowal::DoingFine, 1),
        (Avowal::ShamefulOmission, 3),
        (Avowal::PublicReproach, 2),
        (Avowal::ThreatenedPenalty, 0),
    ]
    .map(|(avowal, wording)| AvowalReport {
        scope,
        avowal,
        wording,
        witness: 8,
        stated: 80 + wording,
        role: Role::DeclarationMade,
    });
    let [separate, single] = on_fixed_deeds(
        &actor,
        &fixture,
        [
            CourageReading::SeparateGrounds,
            CourageReading::SingleNobleEnd,
        ],
        |reading| reports.map(|report| assess_courage(scope, reading, report).expect("δήλωσις")),
    );
    for assessments in [separate, single] {
        assert_eq!(assessments.map(|assessment| assessment.source), reports);
    }
    assert_eq!(
        separate.map(|assessment| assessment.gloss),
        [
            Gloss::DoingFine,
            Gloss::ShamefulOmission,
            Gloss::PublicReproach,
            Gloss::ThreatenedPenalty
        ],
    );
    assert_eq!(
        single.map(|assessment| assessment.gloss),
        [
            Gloss::NobleEnd,
            Gloss::NobleEnd,
            Gloss::PublicReproach,
            Gloss::ThreatenedPenalty
        ],
    );
    let [fine, omission, ..] = single;
    assert_ne!(
        wording[usize::from(fine.source.wording)],
        wording[usize::from(omission.source.wording)]
    );
}

#[test]
fn courage_requires_a_matching_declaration() {
    let report = AvowalReport {
        scope: SAMPLE,
        avowal: Avowal::ShamefulOmission,
        wording: 8,
        witness: 6,
        stated: 70,
        role: Role::DeclarationMade,
    };
    for reading in [
        CourageReading::SeparateGrounds,
        CourageReading::SingleNobleEnd,
    ] {
        assert_eq!(
            assess_courage(
                SAMPLE,
                reading,
                AvowalReport {
                    role: Role::DefeasibleSupport,
                    ..report
                }
            ),
            None,
        );
        for scope in other_scopes(SAMPLE) {
            assert_eq!(
                assess_courage(SAMPLE, reading, AvowalReport { scope, ..report }),
                None
            );
        }
        let later = AvowalReport {
            stated: 72,
            ..report
        };
        let original = assess_courage(SAMPLE, reading, report).expect("δήλωσις");
        assert_eq!(
            assess_courage(SAMPLE, reading, later),
            Some(CourageAssessment {
                source: later,
                gloss: original.gloss
            }),
        );
    }
}

#[test]
fn requital_keeps_the_like_claim_apart_from_refusal_on_apparent_grounds() {
    use Polarity::{Affirmative, Contrary};
    use Proposition::{CredibleAppearance, LikeClaim};

    let [lender, borrower] = providers();
    let deeds = [sealed_deed(
        &lender,
        borrower.δημοσία_κλείς(),
        "δανείζειν",
        ἨθικὸνΦάσμα::Δικαιοσύνη,
    )];
    let fixture = FixedDeeds::new(&deeds, [&lender, &borrower]);
    let loan = fixture
        .referred_scope(&deeds[0], 20)
        .expect("κυρία ἀναφορά");
    let lender_station = lender.ταὐτότης().ἀριθμός();
    let borrower_station = borrower.ταὐτότης().ἀριθμός();
    assert_eq!(
        (u32::from(loan.subject), u32::from(loan.other)),
        (lender_station, borrower_station)
    );
    // Τὸ ἀντιδανείζειν ἀπελείφθη· ἡ σφραγὶς τοῦ προτέρου δανείου (R-33).
    let request = Scope {
        occasion: 21,
        described: 20,
        ..loan
    };
    let refusal = Scope {
        subject: request.other,
        other: request.subject,
        ..request
    };
    assert_eq!(
        (u32::from(refusal.subject), u32::from(refusal.other)),
        (borrower_station, lender_station)
    );
    assert!(loan.described < request.described);
    let claim = fact(request, LikeClaim, Affirmative);
    let unequal = fact(request, LikeClaim, Contrary);
    let second_request = Scope {
        occasion: 22,
        described: 30,
        ..request
    };
    let second_claim = fact(second_request, LikeClaim, Affirmative);
    assert_eq!(
        fact_evidence(second_request, LikeClaim, second_claim),
        SUPPORTED
    );
    let credible = fact(refusal, CredibleAppearance, Affirmative);
    let wrong_direction = fact(request, CredibleAppearance, Affirmative);
    let incredible = fact(refusal, CredibleAppearance, Contrary);
    let wrong_person = FactReport {
        scope: Scope {
            other: 3,
            ..refusal
        },
        ..credible
    };
    let wrong_time = FactReport {
        scope: Scope {
            described: loan.described,
            ..refusal
        },
        ..credible
    };
    let cases: [(&[FactReport], Evidence, Evidence); 10] = [
        (&[claim, credible], SUPPORTED, SUPPORTED),
        (&[claim], SUPPORTED, UNKNOWN),
        (&[claim, wrong_direction], SUPPORTED, UNKNOWN),
        (&[claim, wrong_person, wrong_time], SUPPORTED, UNKNOWN),
        (&[claim, incredible], SUPPORTED, OPPOSED),
        (&[claim, credible, incredible], SUPPORTED, CONTESTED),
        (&[unequal, credible], OPPOSED, SUPPORTED),
        (&[credible], UNKNOWN, SUPPORTED),
        (&[second_claim, credible], UNKNOWN, SUPPORTED),
        (&[], UNKNOWN, UNKNOWN),
    ];
    let [justification, excuse] = on_fixed_deeds(
        &lender,
        &fixture,
        [
            RequitalReading::ApparentJustification,
            RequitalReading::ExcuseOnly,
        ],
        |reading| {
            cases.map(|(reports, _, _)| {
                assess_requital(
                    reading,
                    evidence(request, LikeClaim, reports),
                    evidence(refusal, CredibleAppearance, reports),
                )
            })
        },
    );
    for (index, (_, like_claim, appearance)) in cases.into_iter().enumerate() {
        assert_eq!(
            justification[index],
            RequitalAssessment {
                like_claim,
                refusal: RefusalAssessment::ApparentJustification(appearance),
            }
        );
        assert_eq!(
            excuse[index],
            RequitalAssessment {
                like_claim,
                refusal: RefusalAssessment::Excuse(appearance)
            }
        );
    }
}

#[test]
fn equity_keeps_case_correctness_when_standing_varies() {
    use Polarity::{Affirmative, Contrary};
    use Proposition::{CorrectInCase, EquitableAssessor};

    let [novice, other] = providers();
    let deeds = [sealed_deed(
        &novice,
        other.δημοσία_κλείς(),
        "συγγνώμη",
        ἨθικὸνΦάσμα::Δικαιοσύνη,
    )];
    let fixture = FixedDeeds::new(&deeds, [&novice, &other]);
    let scope = fixture
        .referred_scope(&deeds[0], 30)
        .expect("κυρία ἀναφορά");
    let correct = fact(scope, CorrectInCase, Affirmative);
    let equitable = fact(scope, EquitableAssessor, Affirmative);
    let opposed = FactReport {
        witness: 7,
        ..fact(scope, EquitableAssessor, Contrary)
    };
    let cases: [(&[FactReport], Evidence, Evidence, Evidence); 5] = [
        (&[correct, equitable], SUPPORTED, SUPPORTED, SUPPORTED),
        (&[correct], SUPPORTED, UNKNOWN, UNKNOWN),
        (&[correct, opposed], SUPPORTED, OPPOSED, OPPOSED),
        (
            &[correct, equitable, opposed],
            SUPPORTED,
            CONTESTED,
            CONTESTED,
        ),
        (&[equitable], UNKNOWN, SUPPORTED, UNKNOWN),
    ];
    let [object, person] = on_fixed_deeds(
        &novice,
        &fixture,
        [EquityReading::JudgedObject, EquityReading::JudgingPerson],
        |reading| {
            cases.map(|(reports, _, _, _)| {
                assess_equity(
                    reading,
                    evidence(scope, CorrectInCase, reports),
                    evidence(scope, EquitableAssessor, reports),
                )
            })
        },
    );
    for (index, (_, correctness, standing, gnome)) in cases.into_iter().enumerate() {
        assert_eq!(
            object[index],
            EquityAssessment {
                correctness,
                standing,
                gnome: correctness
            }
        );
        assert_eq!(
            person[index],
            EquityAssessment {
                correctness,
                standing,
                gnome
            }
        );
    }
}

#[test]
fn shared_life_needs_joint_inquiry_and_may_need_presence() {
    use Polarity::{Affirmative, Contrary};
    use Proposition::{CoPresence, SharedInquiry};

    let [actor, other] = providers();
    let deeds = [sealed_deed(
        &actor,
        other.δημοσία_κλείς(),
        "ἐπιστολή",
        ἨθικὸνΦάσμα::Σωφροσύνη,
    )];
    let fixture = FixedDeeds::new(&deeds, [&actor, &other]);
    let scope = fixture
        .referred_scope(&deeds[0], 40)
        .expect("κυρία ἀναφορά");
    let inquiry = fact(scope, SharedInquiry, Affirmative);
    let co_present = fact(scope, CoPresence, Affirmative);
    let separated = FactReport {
        witness: 7,
        ..fact(scope, CoPresence, Contrary)
    };
    let separate_reports = [
        FactReport {
            scope: Scope {
                occasion: 41,
                ..scope
            },
            role: Role::DeclarationMade,
            ..inquiry
        },
        FactReport {
            scope: Scope {
                subject: scope.other,
                other: scope.subject,
                occasion: 42,
                ..scope
            },
            role: Role::DeclarationMade,
            witness: 7,
            ..inquiry
        },
        separated,
    ];
    let cases: [(&[FactReport], Evidence, Evidence, Evidence); 6] = [
        (&[inquiry, co_present], SUPPORTED, SUPPORTED, SUPPORTED),
        (&[inquiry], SUPPORTED, UNKNOWN, UNKNOWN),
        (&[inquiry, separated], SUPPORTED, OPPOSED, OPPOSED),
        (
            &[inquiry, separated, co_present],
            SUPPORTED,
            CONTESTED,
            CONTESTED,
        ),
        (&[co_present], UNKNOWN, SUPPORTED, UNKNOWN),
        (&separate_reports, UNKNOWN, OPPOSED, OPPOSED),
    ];
    let [sharing, presence_required] = on_fixed_deeds(
        &actor,
        &fixture,
        [
            SharedLifeReading::SharingExplains,
            SharedLifeReading::RequiresPresence,
        ],
        |reading| {
            cases.map(|(reports, _, _, _)| {
                assess_shared_life(
                    reading,
                    evidence(scope, SharedInquiry, reports),
                    evidence(scope, CoPresence, reports),
                )
            })
        },
    );
    for (index, (_, inquiry, presence, shared_life)) in cases.into_iter().enumerate() {
        assert_eq!(
            sharing[index],
            SharedLifeAssessment {
                inquiry,
                presence,
                shared_life: inquiry
            }
        );
        assert_eq!(
            presence_required[index],
            SharedLifeAssessment {
                inquiry,
                presence,
                shared_life
            }
        );
    }
}
