use super::*;

const DISPLAYS: [Display; 3] = [Display::First, Display::Second, Display::Third];
const OCCASIONS: [Occasion; 3] = [Occasion::First, Occasion::Second, Occasion::Third];
const RANK_PERMUTATIONS: [[u8; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

const UNREPORTED: FitJudgment = FitJudgment {
    accepts: false,
    rejects: false,
};
const ACCEPTED: FitJudgment = FitJudgment {
    accepts: true,
    rejects: false,
};
const REJECTED: FitJudgment = FitJudgment {
    accepts: false,
    rejects: true,
};
const CONTRADICTORY: FitJudgment = FitJudgment {
    accepts: true,
    rejects: true,
};

#[derive(Debug)]
enum DisplayCertificate {
    Ranking {
        ranks: DisplayRanks,
        thresholds: OccasionThresholds,
    },
    Cycle(DisplayCycle),
}

type Edges = [[Option<Occasion>; 3]; 3];

fn find_cycle(edges: &Edges) -> Option<DisplayCycle> {
    for (index, row) in edges.iter().enumerate() {
        if let Some(occasion) = row[index] {
            return Some(DisplayCycle::Loop {
                display: DISPLAYS[index],
                occasion,
            });
        }
    }

    for (first, row) in edges.iter().enumerate() {
        for (second, &forward) in row.iter().enumerate().skip(first + 1) {
            if let (Some(forward), Some(back)) = (forward, edges[second][first]) {
                return Some(DisplayCycle::Pair {
                    first: DISPLAYS[first],
                    second: DISPLAYS[second],
                    forward,
                    back,
                });
            }
        }
    }

    for [first, second, third] in [[0, 1, 2], [0, 2, 1]] {
        if let [
            Some(first_occasion),
            Some(second_occasion),
            Some(third_occasion),
        ] = [
            edges[first][second],
            edges[second][third],
            edges[third][first],
        ] {
            return Some(DisplayCycle::Triple {
                first: DISPLAYS[first],
                second: DISPLAYS[second],
                third: DISPLAYS[third],
                first_occasion,
                second_occasion,
                third_occasion,
            });
        }
    }

    None
}

fn certificate(judgments: DisplayJudgments) -> DisplayCertificate {
    let rows = [judgments.first, judgments.second, judgments.third]
        .map(|row| [row.first, row.second, row.third]);

    let edges = std::array::from_fn(|from| {
        std::array::from_fn(|to| {
            rows.iter().zip(OCCASIONS).find_map(|(row, occasion)| {
                (row[from].rejects && row[to].accepts).then_some(occasion)
            })
        })
    });
    if let Some(cycle) = find_cycle(&edges) {
        return DisplayCertificate::Cycle(cycle);
    }

    let scores = RANK_PERMUTATIONS
        .into_iter()
        .find(|ranks| {
            edges.iter().zip(ranks).all(|(row, rank)| {
                row.iter()
                    .zip(ranks)
                    .all(|(edge, higher)| edge.is_none() || rank < higher)
            })
        })
        .expect("τάξις ἄνευ κύκλου");
    let [first, second, third] = scores;
    let ranks = DisplayRanks {
        first,
        second,
        third,
    };

    let [first, second, third] = rows.map(|row| {
        row.into_iter()
            .zip(scores)
            .filter(|(cell, _)| cell.rejects)
            .map(|(_, rank)| rank + 1)
            .max()
            .unwrap_or(0)
    });
    let thresholds = OccasionThresholds {
        first,
        second,
        third,
    };
    DisplayCertificate::Ranking { ranks, thresholds }
}

fn table(rows: [[FitJudgment; 3]; 3]) -> DisplayJudgments {
    let [first, second, third] = rows.map(|[first, second, third]| OccasionJudgments {
        first,
        second,
        third,
    });
    DisplayJudgments {
        first,
        second,
        third,
    }
}

fn compatible_ranks(row: [FitJudgment; 3]) -> u32 {
    let mut compatible = 0;
    for first in 0..=2 {
        for second in 0..=2 {
            for third in 0..=2 {
                let ranks = [first, second, third];
                let fits = (0..=3).any(|threshold| {
                    row.into_iter().zip(ranks).all(|(cell, rank)| {
                        (!cell.accepts || threshold <= rank) && (!cell.rejects || rank < threshold)
                    })
                });
                if fits {
                    compatible |= 1 << (9 * first + 3 * second + third);
                }
            }
        }
    }
    compatible
}

#[test]
fn every_table_has_the_certificate_that_threshold_enumeration_predicts() {
    let choices = [UNREPORTED, ACCEPTED, REJECTED, CONTRADICTORY];
    let rows: [([FitJudgment; 3], u32); 64] = std::array::from_fn(|code| {
        let row = [
            choices[code % 4],
            choices[(code / 4) % 4],
            choices[code / 16],
        ];
        (row, compatible_ranks(row))
    });

    for &(first, first_ranks) in &rows {
        for &(second, second_ranks) in &rows {
            for &(third, third_ranks) in &rows {
                let judgments = table([first, second, third]);
                let expected_ranking = first_ranks & second_ranks & third_ranks != 0;
                match certificate(judgments) {
                    DisplayCertificate::Ranking { ranks, thresholds } => {
                        assert!(expected_ranking, "{judgments:?}");
                        assert!(
                            display_ranking_fits(judgments, ranks, thresholds),
                            "{judgments:?} {ranks:?} {thresholds:?}"
                        );
                    }
                    DisplayCertificate::Cycle(cycle) => {
                        assert!(!expected_ranking, "{judgments:?} {cycle:?}");
                        assert!(
                            display_cycle_valid(judgments, cycle),
                            "{judgments:?} {cycle:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn opposite_occasion_judgments_give_a_two_cycle() {
    let judgments = table([
        [REJECTED, ACCEPTED, UNREPORTED],
        [ACCEPTED, REJECTED, UNREPORTED],
        [UNREPORTED; 3],
    ]);
    let DisplayCertificate::Cycle(cycle) = certificate(judgments) else {
        panic!("κύκλος δυοῖν");
    };
    let DisplayCycle::Pair {
        first,
        second,
        forward,
        ..
    } = cycle
    else {
        panic!("κύκλος δυοῖν");
    };
    assert!(display_cycle_valid(judgments, cycle));
    assert!(!display_cycle_valid(
        judgments,
        DisplayCycle::Pair {
            first,
            second,
            forward,
            back: Occasion::Third
        }
    ));
}

#[test]
fn three_occasions_can_make_a_cycle_without_a_reversed_pair() {
    let judgments = table([
        [REJECTED, ACCEPTED, UNREPORTED],
        [UNREPORTED, REJECTED, ACCEPTED],
        [ACCEPTED, UNREPORTED, REJECTED],
    ]);

    for first in DISPLAYS {
        for second in DISPLAYS {
            let forward = OCCASIONS
                .into_iter()
                .any(|occasion| display_edge(judgments, first, second, occasion));
            let back = OCCASIONS
                .into_iter()
                .any(|occasion| display_edge(judgments, second, first, occasion));
            assert!(!(forward && back));
        }
    }
    let DisplayCertificate::Cycle(cycle) = certificate(judgments) else {
        panic!("κύκλος τριῶν");
    };
    assert!(matches!(cycle, DisplayCycle::Triple { .. }));
    assert!(display_cycle_valid(judgments, cycle));
}

#[test]
fn contradictory_reports_give_a_loop_and_allow_repeated_vertices() {
    let judgments = table([
        [UNREPORTED; 3],
        [UNREPORTED; 3],
        [UNREPORTED, CONTRADICTORY, UNREPORTED],
    ]);
    let DisplayCertificate::Cycle(cycle) = certificate(judgments) else {
        panic!("κύκλος ἑνός");
    };
    let display = Display::Second;
    let occasion = Occasion::Third;
    assert_eq!(cycle, DisplayCycle::Loop { display, occasion });
    assert!(display_cycle_valid(judgments, cycle));
    assert!(!display_cycle_valid(
        judgments,
        DisplayCycle::Loop {
            display,
            occasion: Occasion::First
        }
    ));
    assert!(display_cycle_valid(
        judgments,
        DisplayCycle::Pair {
            first: display,
            second: display,
            forward: occasion,
            back: occasion,
        }
    ));
    assert!(display_cycle_valid(
        judgments,
        DisplayCycle::Triple {
            first: display,
            second: display,
            third: display,
            first_occasion: occasion,
            second_occasion: occasion,
            third_occasion: occasion,
        }
    ));
}

#[test]
fn unreported_cells_leave_rank_and_threshold_free() {
    let judgments = table([[UNREPORTED; 3]; 3]);
    let ranks = DisplayRanks {
        first: u8::MAX,
        second: u8::MAX,
        third: 0,
    };
    let thresholds = OccasionThresholds {
        first: 0,
        second: 3,
        third: u8::MAX,
    };
    assert!(display_ranking_fits(judgments, ranks, thresholds));

    let DisplayCertificate::Ranking { ranks, thresholds } = certificate(judgments) else {
        panic!("τάξις");
    };
    assert!(display_ranking_fits(judgments, ranks, thresholds));
}

#[test]
fn threshold_endpoints_cover_all_and_no_rejections() {
    let judgments = table([
        [ACCEPTED; 3],
        [REJECTED; 3],
        [UNREPORTED, REJECTED, ACCEPTED],
    ]);
    let DisplayCertificate::Ranking { ranks, thresholds } = certificate(judgments) else {
        panic!("τάξις");
    };
    assert_eq!(thresholds.first, 0);
    assert_eq!(thresholds.second, 3);
    assert!(display_ranking_fits(judgments, ranks, thresholds));
    assert!(!display_ranking_fits(
        judgments,
        ranks,
        OccasionThresholds {
            first: 1,
            ..thresholds
        }
    ));
    assert!(!display_ranking_fits(
        judgments,
        ranks,
        OccasionThresholds {
            second: 2,
            ..thresholds
        }
    ));
    assert!(!display_ranking_fits(
        judgments,
        ranks,
        OccasionThresholds {
            third: 0,
            ..thresholds
        }
    ));
}

#[test]
fn acceptance_includes_the_threshold_and_rejection_is_strict() {
    let threshold = u8::MAX;
    assert!(display_cell_fits(ACCEPTED, threshold, threshold));
    assert!(!display_cell_fits(REJECTED, threshold, threshold));
    assert!(!display_cell_fits(ACCEPTED, threshold - 1, threshold));
    assert!(display_cell_fits(REJECTED, threshold - 1, threshold));
    assert!(!display_cell_fits(CONTRADICTORY, threshold, threshold));
    assert!(!display_cell_fits(CONTRADICTORY, threshold - 1, threshold));
}

#[test]
fn a_cycle_checker_requires_each_claimed_display_and_occasion() {
    let judgments = table([
        [REJECTED, ACCEPTED, UNREPORTED],
        [UNREPORTED, REJECTED, ACCEPTED],
        [ACCEPTED, UNREPORTED, REJECTED],
    ]);
    let claimed =
        |[first, second, third]: [Display; 3],
         [first_occasion, second_occasion, third_occasion]: [Occasion; 3]| {
            DisplayCycle::Triple {
                first,
                second,
                third,
                first_occasion,
                second_occasion,
                third_occasion,
            }
        };
    assert!(display_cycle_valid(judgments, claimed(DISPLAYS, OCCASIONS)));
    for index in 0..3 {
        let replacement = (index + 1) % 3;
        let mut wrong_occasions = OCCASIONS;
        wrong_occasions[index] = OCCASIONS[replacement];
        assert!(!display_cycle_valid(
            judgments,
            claimed(DISPLAYS, wrong_occasions)
        ));

        let mut wrong_displays = DISPLAYS;
        wrong_displays[index] = DISPLAYS[replacement];
        assert!(!display_cycle_valid(
            judgments,
            claimed(wrong_displays, OCCASIONS)
        ));
    }
}

#[test]
fn a_cycle_edge_cannot_combine_reports_from_separate_occasions() {
    let judgments = table([
        [REJECTED, UNREPORTED, UNREPORTED],
        [UNREPORTED, ACCEPTED, UNREPORTED],
        [ACCEPTED, REJECTED, UNREPORTED],
    ]);
    let first = Display::First;
    let second = Display::Second;
    assert!(display_edge(judgments, second, first, Occasion::Third));
    for forward in OCCASIONS {
        assert!(!display_edge(judgments, first, second, forward));
        assert!(!display_cycle_valid(
            judgments,
            DisplayCycle::Pair {
                first,
                second,
                forward,
                back: Occasion::Third,
            }
        ));
    }
    let DisplayCertificate::Ranking { ranks, thresholds } = certificate(judgments) else {
        panic!("τάξις");
    };
    assert!(display_ranking_fits(judgments, ranks, thresholds));
}
