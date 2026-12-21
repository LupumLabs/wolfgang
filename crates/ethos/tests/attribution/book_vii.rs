//! «ἡ τελευταία πρότασις» (Η.3 1147b9-12). Ἄλλο ἡ τοῦ καθʼ ἕκαστον
//! γνῶσις, ἄλλο τὸ πρακτικὸν συμπέρασμα.

use ethos::ἦθος::Σφραγίς;
use ethos::ἦθος::κοινωνία::ΒεβαιωμένονΠεπραγμένον;
use minerva::kairos::Kairos;

use super::super::Role;
use super::{history_of, judgements};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Particular {
    FirstDessert,
    SecondDessert,
    WaterSample,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MiddleTerm {
    Sweet,
    Heavy,
    Brackish,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Directive {
    AvoidTasting,
    AvoidDrinking,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Rule {
    middle_term: MiddleTerm,
    directive: Directive,
}

const AVOID_SWEET: Rule = Rule {
    middle_term: MiddleTerm::Sweet,
    directive: Directive::AvoidTasting,
};

const AVOID_HEAVY_WATER: Rule = Rule {
    middle_term: MiddleTerm::Heavy,
    directive: Directive::AvoidDrinking,
};

const AVOID_BRACKISH_WATER: Rule = Rule {
    middle_term: MiddleTerm::Brackish,
    directive: Directive::AvoidDrinking,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Occasion {
    deed: Σφραγίς,
    described: Kairos,
    particular: Particular,
}

impl Occasion {
    fn of(deed: &ΒεβαιωμένονΠεπραγμένον, particular: Particular) -> Self {
        let deed = deed.as_ref();
        Self {
            deed: *deed.σφραγίς(),
            described: *deed.χρόνος(),
            particular,
        }
    }

    fn report(self, claim: Claim) -> Report {
        Report {
            occasion: self,
            claim,
            role: Role::DefeasibleSupport,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Premise {
    General,
    Particular,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Accuracy {
    Correct,
    Mistaken,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Claim {
    RecitedRule(Rule),
    RecognizedUnder(Rule),
    AppliedRule(Rule),
    ReachedDirective(Directive),
    PremiseAssessment {
        rule: Rule,
        premise: Premise,
        accuracy: Accuracy,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Report {
    occasion: Occasion,
    claim: Claim,
    role: Role,
}

fn supports(occasion: &Occasion, reports: &[Report], claim: Claim) -> bool {
    reports.iter().any(|report| {
        report.occasion == *occasion
            && report.claim == claim
            && report.role == Role::DefeasibleSupport
    })
}

#[derive(Debug, PartialEq, Eq)]
enum Inference {
    Supported(Rule),
    MissingRecognition,
    MissingApplication,
    MissingRecognitionAndApplication,
}

#[derive(Debug, PartialEq, Eq)]
struct DirectiveWarrant {
    direct_report: bool,
    inference: Inference,
}

fn directive_warrant(occasion: &Occasion, reports: &[Report], rule: Rule) -> DirectiveWarrant {
    let inference = match (
        supports(occasion, reports, Claim::RecognizedUnder(rule)),
        supports(occasion, reports, Claim::AppliedRule(rule)),
    ) {
        (true, true) => Inference::Supported(rule),
        (false, true) => Inference::MissingRecognition,
        (true, false) => Inference::MissingApplication,
        (false, false) => Inference::MissingRecognitionAndApplication,
    };
    DirectiveWarrant {
        direct_report: supports(occasion, reports, Claim::ReachedDirective(rule.directive)),
        inference,
    }
}

#[derive(Debug, PartialEq, Eq)]
enum ParticularCognition {
    Absent,
    PossessedWithoutExercise,
}

#[test]
fn reciting_the_same_rule_leaves_both_histories_open() {
    // «τὸ δὲ λέγειν τοὺς λόγους τοὺς ἀπὸ τῆς ἐπιστήμης οὐδὲν σημεῖον» (Η.3 1147a18-23).
    // Τὸ ἔχειν ἢ μὴ ἔχειν ὑποτίθεται χωρὶς τῶν τεκμηρίων.
    let histories = [
        ParticularCognition::Absent,
        ParticularCognition::PossessedWithoutExercise,
    ];
    let [
        (absence, recited_in_absence, public_in_absence, warrant_in_absence),
        (possession, recited_in_possession, public_in_possession, warrant_in_possession),
    ] = histories.map(|cognition| {
        let (provider, _, deeds) = history_of(false, &["γλυκύ"]);
        let occasion = Occasion::of(&deeds[0], Particular::FirstDessert);
        let recitation = occasion.report(Claim::RecitedRule(AVOID_SWEET));
        let warrant = directive_warrant(&occasion, &[recitation], AVOID_SWEET);
        (
            cognition,
            recitation,
            judgements(&provider, &deeds),
            warrant,
        )
    });

    assert_ne!(absence, possession);
    assert_eq!(recited_in_absence, recited_in_possession);
    assert_eq!(public_in_absence, public_in_possession);
    assert_eq!(warrant_in_absence, warrant_in_possession);
    assert_eq!(
        warrant_in_absence.inference,
        Inference::MissingRecognitionAndApplication
    );
    assert!(!warrant_in_absence.direct_report);
}

#[test]
fn recognition_requires_a_separate_application_to_support_the_directive() {
    let (_, _, deeds) = history_of(false, &["γλυκύ"]);
    let occasion = Occasion::of(&deeds[0], Particular::FirstDessert);
    let recitation = occasion.report(Claim::RecitedRule(AVOID_SWEET));
    let recognition = occasion.report(Claim::RecognizedUnder(AVOID_SWEET));
    let application = occasion.report(Claim::AppliedRule(AVOID_SWEET));
    let directive = occasion.report(Claim::ReachedDirective(Directive::AvoidTasting));
    let other_directive = occasion.report(Claim::ReachedDirective(Directive::AvoidDrinking));

    let cases: [(&[Report], bool, Inference); 9] = [
        (&[], false, Inference::MissingRecognitionAndApplication),
        (&[recognition], false, Inference::MissingApplication),
        (&[application], false, Inference::MissingRecognition),
        (
            &[recognition, application],
            false,
            Inference::Supported(AVOID_SWEET),
        ),
        (
            &[directive],
            true,
            Inference::MissingRecognitionAndApplication,
        ),
        (
            &[directive, recognition],
            true,
            Inference::MissingApplication,
        ),
        (
            &[directive, application],
            true,
            Inference::MissingRecognition,
        ),
        (
            &[directive, recognition, application],
            true,
            Inference::Supported(AVOID_SWEET),
        ),
        (
            &[other_directive],
            false,
            Inference::MissingRecognitionAndApplication,
        ),
    ];
    for (additional_reports, direct_report, inference) in cases {
        let expected = DirectiveWarrant {
            direct_report,
            inference,
        };
        for recital in [
            None,
            Some(recitation),
            Some(Report {
                role: Role::DeclarationMade,
                ..recitation
            }),
        ] {
            let mut reports = additional_reports.to_vec();
            reports.extend(recital);
            assert_eq!(
                directive_warrant(&occasion, &reports, AVOID_SWEET),
                expected,
                "{reports:?}"
            );
            reports.reverse();
            assert_eq!(
                directive_warrant(&occasion, &reports, AVOID_SWEET),
                expected,
                "{reports:?}"
            );
        }
    }

    assert!(!supports(
        &occasion,
        &[directive],
        Claim::RecognizedUnder(AVOID_SWEET)
    ));
}

#[test]
fn evidence_must_match_the_occasion_rule_and_role() {
    let (_, _, deeds) = history_of(false, &["δεῖπνον", "δεῖπνον"]);
    let occasion = Occasion::of(&deeds[0], Particular::FirstDessert);
    let other_deed = Occasion::of(&deeds[1], Particular::FirstDessert);
    assert_ne!(occasion.deed, other_deed.deed);
    assert_ne!(occasion.described, other_deed.described);

    let recognition = occasion.report(Claim::RecognizedUnder(AVOID_SWEET));
    let application = occasion.report(Claim::AppliedRule(AVOID_SWEET));
    let wrong_deed = Occasion {
        deed: other_deed.deed,
        ..occasion
    };
    let wrong_time = Occasion {
        described: other_deed.described,
        ..occasion
    };
    let wrong_particular = Occasion {
        particular: Particular::SecondDessert,
        ..occasion
    };
    let wrong_scope_or_role = |report: Report| {
        [
            Report {
                occasion: wrong_deed,
                ..report
            },
            Report {
                occasion: wrong_time,
                ..report
            },
            Report {
                occasion: wrong_particular,
                ..report
            },
            Report {
                role: Role::DeclarationMade,
                ..report
            },
        ]
    };
    let wrong_rules = [
        Rule {
            middle_term: MiddleTerm::Heavy,
            ..AVOID_SWEET
        },
        Rule {
            directive: Directive::AvoidDrinking,
            ..AVOID_SWEET
        },
    ];

    let directive = occasion.report(Claim::ReachedDirective(Directive::AvoidTasting));
    let late_recitation = wrong_time.report(Claim::RecitedRule(AVOID_SWEET));
    for report in wrong_scope_or_role(application)
        .into_iter()
        .chain(wrong_scope_or_role(directive))
        .chain(wrong_rules.map(|rule| occasion.report(Claim::AppliedRule(rule))))
        .chain([late_recitation])
    {
        assert_eq!(
            directive_warrant(&occasion, &[recognition, report], AVOID_SWEET),
            DirectiveWarrant {
                direct_report: false,
                inference: Inference::MissingApplication
            },
            "{report:?}",
        );
    }

    for report in wrong_scope_or_role(recognition)
        .into_iter()
        .chain(wrong_rules.map(|rule| occasion.report(Claim::RecognizedUnder(rule))))
    {
        assert_eq!(
            directive_warrant(&occasion, &[application, report], AVOID_SWEET),
            DirectiveWarrant {
                direct_report: false,
                inference: Inference::MissingRecognition,
            },
            "{report:?}",
        );
    }

    for premise in [Premise::General, Premise::Particular] {
        for accuracy in [Accuracy::Correct, Accuracy::Mistaken] {
            let assessment = occasion.report(Claim::PremiseAssessment {
                rule: AVOID_SWEET,
                premise,
                accuracy,
            });
            assert!(supports(&occasion, &[assessment], assessment.claim));
            for report in wrong_scope_or_role(assessment) {
                assert!(
                    !supports(&occasion, &[report], assessment.claim),
                    "{report:?}"
                );
            }
        }
    }
}

#[test]
fn book_vi_distinguishes_routes_to_the_same_directive() {
    // Ἡ ἁμαρτία ἢ τοῦ καθόλου ἢ τοῦ καθʼ ἕκαστον (Ζ.8 1142a20-24).
    // «ψευδεῖ συλλογισμῷ τυχεῖν» (Ζ.9 1142b22-25).
    let (_, _, deeds) = history_of(false, &["ἀπέχεσθαι τοῦ ὕδατος"]);
    let occasion = Occasion::of(&deeds[0], Particular::WaterSample);
    let assessment = |rule, premise, accuracy| {
        occasion.report(Claim::PremiseAssessment {
            rule,
            premise,
            accuracy,
        })
    };
    let assert_accuracy = |reports: &[Report], rule, general, particular| {
        for (premise, accuracy) in [
            (Premise::General, general),
            (Premise::Particular, particular),
        ] {
            for candidate in [Accuracy::Correct, Accuracy::Mistaken] {
                assert_eq!(
                    supports(
                        &occasion,
                        reports,
                        assessment(rule, premise, candidate).claim
                    ),
                    Some(candidate) == accuracy,
                    "{rule:?} {premise:?} {candidate:?}",
                );
            }
        }
    };
    let cases = [
        (AVOID_HEAVY_WATER, Accuracy::Correct, Accuracy::Correct),
        (AVOID_HEAVY_WATER, Accuracy::Mistaken, Accuracy::Correct),
        (AVOID_BRACKISH_WATER, Accuracy::Correct, Accuracy::Mistaken),
    ];

    for (rule, general, particular) in cases {
        let recognition = occasion.report(Claim::RecognizedUnder(rule));
        let application = occasion.report(Claim::AppliedRule(rule));
        let reports = [
            recognition,
            application,
            assessment(rule, Premise::General, general),
            assessment(rule, Premise::Particular, particular),
        ];
        let warrant = directive_warrant(&occasion, &reports, rule);
        let Inference::Supported(used_rule) = warrant.inference else {
            panic!("{warrant:?}");
        };
        assert_eq!(used_rule.middle_term, rule.middle_term);
        assert_eq!(used_rule.directive, Directive::AvoidDrinking);
        assert!(!warrant.direct_report);

        let route_only = [recognition, application];
        assert_eq!(directive_warrant(&occasion, &route_only, rule), warrant);
        assert_accuracy(&route_only, used_rule, None, None);
        assert_accuracy(&reports, used_rule, Some(general), Some(particular));
    }

    let different_routes = [
        occasion.report(Claim::RecognizedUnder(AVOID_HEAVY_WATER)),
        occasion.report(Claim::AppliedRule(AVOID_BRACKISH_WATER)),
        assessment(AVOID_HEAVY_WATER, Premise::General, Accuracy::Correct),
        assessment(AVOID_HEAVY_WATER, Premise::Particular, Accuracy::Correct),
        assessment(AVOID_BRACKISH_WATER, Premise::General, Accuracy::Mistaken),
        assessment(
            AVOID_BRACKISH_WATER,
            Premise::Particular,
            Accuracy::Mistaken,
        ),
    ];
    assert_accuracy(
        &different_routes,
        AVOID_HEAVY_WATER,
        Some(Accuracy::Correct),
        Some(Accuracy::Correct),
    );
    assert_accuracy(
        &different_routes,
        AVOID_BRACKISH_WATER,
        Some(Accuracy::Mistaken),
        Some(Accuracy::Mistaken),
    );
    assert_eq!(
        directive_warrant(&occasion, &different_routes, AVOID_HEAVY_WATER),
        DirectiveWarrant {
            direct_report: false,
            inference: Inference::MissingApplication
        },
    );
    assert_eq!(
        directive_warrant(&occasion, &different_routes, AVOID_BRACKISH_WATER),
        DirectiveWarrant {
            direct_report: false,
            inference: Inference::MissingRecognition
        },
    );
}
