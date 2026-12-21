use super::{
    JointObservation, ReportAssessment, ReportCase, ReportFault, ReportSources, assess_reports,
    find_joint_observation,
};

use ReportFault::{First, Fourth, NoFault, Second, Third};

// ΑΒ, ΑΓ, ΑΔ, ΒΓ, ΒΔ, ΓΔ κατὰ τάξιν.
const K4_SOURCES: ReportSources = ReportSources {
    first: 0b00_0111,
    second: 0b01_1001,
    third: 0b10_1010,
    fourth: 0b11_0100,
};
const K4_CASE: ReportCase = ReportCase {
    active: 0b11_1111,
    first: 0,
    second: 0b11_1111,
};

#[test]
fn k4_three_each_supports_only_the_first_hypothesis() {
    let observed = 0b00_0111_u8;
    assert_eq!(observed.count_ones(), 3);
    assert_eq!((K4_CASE.active ^ observed).count_ones(), 3);
    assert_eq!(
        assess_reports(K4_SOURCES, K4_CASE, observed),
        ReportAssessment {
            first: Some(First),
            second: None,
        },
    );
    assert_eq!(find_joint_observation(K4_SOURCES, K4_CASE), None);
}

#[test]
fn k4_complement_supports_only_the_second_hypothesis() {
    let observed = K4_CASE.active ^ 0b00_0111;
    assert_eq!(
        assess_reports(K4_SOURCES, K4_CASE, observed),
        ReportAssessment {
            first: None,
            second: Some(First),
        },
    );
}

#[test]
fn omitting_any_k4_report_allows_a_common_observation() {
    let dependencies = [
        (First, Second),
        (First, Third),
        (First, Fourth),
        (Second, Third),
        (Second, Fourth),
        (Third, Fourth),
    ];
    for removed in 0..dependencies.len() {
        let case = ReportCase {
            active: K4_CASE.active ^ (1 << removed),
            ..K4_CASE
        };
        let joint = find_joint_observation(K4_SOURCES, case).unwrap();
        assert_eq!(joint.observed & !case.active, 0);
        for (index, (left, right)) in dependencies.into_iter().enumerate() {
            if index == removed {
                continue;
            }
            let report = 1 << index;
            if joint.first != left && joint.first != right {
                assert_eq!(joint.observed & report, 0, "{removed} {joint:?}");
            }
            if joint.second != left && joint.second != right {
                assert_eq!(joint.observed & report, report, "{removed} {joint:?}");
            }
        }
    }
}

#[test]
fn k4_path_is_incompatible_with_both_hypotheses() {
    let observed = 0b10_1001;
    assert_eq!(
        assess_reports(K4_SOURCES, K4_CASE, observed),
        ReportAssessment {
            first: None,
            second: None,
        },
    );
}

#[test]
fn no_active_reports_need_no_faults() {
    let case = ReportCase {
        active: 0,
        first: 0b0101_0101,
        second: 0b1010_1010,
    };
    assert_eq!(
        assess_reports(K4_SOURCES, case, u8::MAX),
        ReportAssessment {
            first: Some(NoFault),
            second: Some(NoFault),
        },
    );
    assert_eq!(
        find_joint_observation(K4_SOURCES, case),
        Some(JointObservation {
            first: NoFault,
            second: NoFault,
            observed: 0,
        }),
    );
}

#[test]
fn inactive_high_bits_do_not_change_the_result() {
    let sources = ReportSources {
        first: K4_SOURCES.first | 0b1100_0000,
        second: K4_SOURCES.second | 0b1000_0000,
        third: K4_SOURCES.third | 0b0100_0000,
        ..K4_SOURCES
    };
    let case = ReportCase {
        active: 0b01_1111,
        first: 0,
        second: 0b01_1111,
    };
    let noisy_case = ReportCase {
        first: 0b0100_0000,
        second: u8::MAX,
        ..case
    };
    let observation = K4_SOURCES.first;
    assert_eq!(
        assess_reports(sources, noisy_case, observation | 0b1000_0000),
        assess_reports(K4_SOURCES, case, observation),
    );
    assert_eq!(
        find_joint_observation(sources, noisy_case),
        find_joint_observation(K4_SOURCES, case),
    );
}

#[test]
fn the_highest_report_with_no_source_must_keep_its_prediction() {
    let case = ReportCase {
        active: 0b1000_0000,
        first: 0,
        second: 0b1000_0000,
    };
    assert_eq!(
        assess_reports(K4_SOURCES, case, 0),
        ReportAssessment {
            first: Some(NoFault),
            second: None,
        },
    );
    assert_eq!(
        assess_reports(K4_SOURCES, case, 0b1000_0000),
        ReportAssessment {
            first: None,
            second: Some(NoFault),
        },
    );
    assert_eq!(find_joint_observation(K4_SOURCES, case), None);
}

#[test]
fn k4_joint_witness_carries_both_faults_and_the_active_bits() {
    let sources = ReportSources {
        first: K4_SOURCES.first.rotate_left(5),
        second: K4_SOURCES.second.rotate_left(5),
        third: K4_SOURCES.third.rotate_left(5),
        fourth: K4_SOURCES.fourth.rotate_left(5),
    };
    let case = ReportCase {
        active: 0b1110_0011,
        first: 0b0011_0011,
        second: 0b1100_1100,
    };
    assert_eq!(
        find_joint_observation(sources, case),
        Some(JointObservation {
            first: First,
            second: Second,
            observed: 0b1100_0011,
        }),
    );
}

fn sources_for(dependencies: [u8; 3]) -> ReportSources {
    let reports_for = |source| {
        let mut touched = 0;
        for (index, uses) in dependencies.into_iter().enumerate() {
            if uses & source != 0 {
                touched |= 1 << index;
            }
        }
        touched
    };
    ReportSources {
        first: reports_for(1),
        second: reports_for(2),
        third: reports_for(4),
        fourth: reports_for(8),
    }
}

// Καθʼ ἕκαστον μαρτύριον αἱ δυναταὶ τιμαί.
fn oracle_transcripts(dependencies: [u8; 3], active: u8, prediction: u8) -> [u8; 8] {
    let mut admitted_faults = [0; 8];
    for (fault_index, source) in [0, 1, 2, 4, 8].into_iter().enumerate() {
        let mut prefixes = [false; 8];
        prefixes[0] = true;
        for (index, uses) in dependencies.into_iter().enumerate() {
            let report = 1 << index;
            if active & report == 0 {
                continue;
            }
            let can_change = uses & source != 0;
            let expects_one = prediction & report != 0;
            let mut next = [false; 8];
            for (prefix, reachable) in prefixes.into_iter().enumerate() {
                if reachable {
                    if can_change || !expects_one {
                        next[prefix] = true;
                    }
                    if can_change || expects_one {
                        next[prefix | (1 << index)] = true;
                    }
                }
            }
            prefixes = next;
        }
        for (observation, reachable) in prefixes.into_iter().enumerate() {
            if reachable {
                admitted_faults[observation] |= 1 << fault_index;
            }
        }
    }
    admitted_faults
}

fn oracle_allows_assessment(fault: Option<ReportFault>, admitted_faults: u8) -> bool {
    let index = match fault {
        None => return admitted_faults == 0,
        Some(NoFault) => 0,
        Some(First) => 1,
        Some(Second) => 2,
        Some(Third) => 3,
        Some(Fourth) => 4,
    };
    admitted_faults & (1 << index) != 0
}

fn check_small_case(
    sources: ReportSources,
    case: ReportCase,
    first_transcripts: [u8; 8],
    second_transcripts: [u8; 8],
) {
    let joint_exists = first_transcripts
        .into_iter()
        .zip(second_transcripts)
        .any(|(first, second)| first != 0 && second != 0);
    let joint = find_joint_observation(sources, case);
    assert_eq!(joint.is_some(), joint_exists, "{sources:?} {case:?}");
    if let Some(joint) = joint {
        assert_eq!(joint.observed & !case.active, 0, "{case:?} {joint:?}");
        let observed = usize::from(joint.observed);
        assert!(
            oracle_allows_assessment(Some(joint.first), first_transcripts[observed])
                && oracle_allows_assessment(Some(joint.second), second_transcripts[observed]),
            "{sources:?} {case:?} {joint:?}",
        );
    }
    for observed in 0..8 {
        let assessment = assess_reports(sources, case, observed);
        let normalized = usize::from(observed & case.active);
        assert!(
            oracle_allows_assessment(assessment.first, first_transcripts[normalized])
                && oracle_allows_assessment(assessment.second, second_transcripts[normalized]),
            "{sources:?} {case:?} {observed:03b} {assessment:?}",
        );
    }
}

#[test]
fn all_three_report_cases_match_enumerated_transcripts() {
    for dependency_map in 0..4_096_u16 {
        let dependencies = std::array::from_fn(|index| {
            u8::try_from((dependency_map >> (4 * index)) & 0xf).unwrap()
        });
        let sources = sources_for(dependencies);
        for active in 0..8 {
            let transcripts: [[u8; 8]; 8] = std::array::from_fn(|prediction| {
                oracle_transcripts(dependencies, active, u8::try_from(prediction).unwrap())
            });
            for first in 0..8 {
                for second in 0..8 {
                    check_small_case(
                        sources,
                        ReportCase {
                            active,
                            first,
                            second,
                        },
                        transcripts[usize::from(first)],
                        transcripts[usize::from(second)],
                    );
                }
            }
        }
    }
}
