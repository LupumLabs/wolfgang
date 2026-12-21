use super::{
    VerdictChangeAssessment::{Cancellation, Stable},
    VerdictChanges, VerdictCycle, VerdictOrder, VerdictTotals, assess_verdict_changes,
    find_verdict_cycle, restrict_verdict_changes,
};

const NO_CHANGES: VerdictChanges = changes(0);
const ALL_CHANGES: VerdictChanges = changes(0b11_1111);
const THREE_CYCLE: VerdictChanges = VerdictChanges {
    first_to_second: true,
    second_to_third: true,
    third_to_first: true,
    ..NO_CHANGES
};

const CYCLES: [(VerdictCycle, &[usize]); 5] = [
    (VerdictCycle::FirstSecond, &[0, 1]),
    (VerdictCycle::FirstThird, &[0, 2]),
    (VerdictCycle::SecondThird, &[1, 2]),
    (VerdictCycle::FirstSecondThird, &[0, 1, 2]),
    (VerdictCycle::FirstThirdSecond, &[0, 2, 1]),
];

const ORDERS: [(VerdictOrder, [usize; 3]); 6] = [
    (VerdictOrder::FirstSecondThird, [0, 1, 2]),
    (VerdictOrder::FirstThirdSecond, [0, 2, 1]),
    (VerdictOrder::SecondFirstThird, [1, 0, 2]),
    (VerdictOrder::SecondThirdFirst, [1, 2, 0]),
    (VerdictOrder::ThirdFirstSecond, [2, 0, 1]),
    (VerdictOrder::ThirdSecondFirst, [2, 1, 0]),
];

const fn changes(mask: u8) -> VerdictChanges {
    VerdictChanges {
        first_to_second: mask & 0b00_0001 != 0,
        first_to_third: mask & 0b00_0010 != 0,
        second_to_first: mask & 0b00_0100 != 0,
        second_to_third: mask & 0b00_1000 != 0,
        third_to_first: mask & 0b01_0000 != 0,
        third_to_second: mask & 0b10_0000 != 0,
    }
}

const fn totals(first: u8, second: u8, third: u8) -> VerdictTotals {
    VerdictTotals {
        first,
        second,
        third,
    }
}

const fn moves(changes: VerdictChanges) -> [[bool; 3]; 3] {
    [
        [true, changes.first_to_second, changes.first_to_third],
        [changes.second_to_first, true, changes.second_to_third],
        [changes.third_to_first, changes.third_to_second, true],
    ]
}

fn before_profile(totals: VerdictTotals) -> Vec<usize> {
    [totals.first, totals.second, totals.third]
        .into_iter()
        .enumerate()
        .flat_map(|(verdict, count)| std::iter::repeat_n(verdict, usize::from(count)))
        .collect()
}

fn count_verdicts(profile: &[usize]) -> [usize; 3] {
    let mut counts = [0; 3];
    for &verdict in profile {
        counts[verdict] += 1;
    }
    counts
}

fn preserves_totals_with_a_change(
    before: &[usize],
    after: &[usize],
    moves: [[bool; 3]; 3],
) -> bool {
    before != after
        && count_verdicts(before) == count_verdicts(after)
        && before.iter().zip(after).all(|(&from, &to)| moves[from][to])
}

fn admits_reassignment(before: &[usize], moves: [[bool; 3]; 3]) -> bool {
    let panel_size = u32::try_from(before.len()).unwrap();
    (0..3usize.pow(panel_size)).any(|mut assignment| {
        let after: Vec<_> = before
            .iter()
            .map(|_| {
                let verdict = assignment % 3;
                assignment /= 3;
                verdict
            })
            .collect();
        preserves_totals_with_a_change(before, &after, moves)
    })
}

fn realizes_cycle(before: &[usize], cycle: &[usize], moves: [[bool; 3]; 3]) -> bool {
    let mut after = before.to_vec();
    for (&from, &to) in cycle.iter().zip(cycle.iter().cycle().skip(1)) {
        let Some(judge) = before.iter().position(|&verdict| verdict == from) else {
            return false;
        };
        after[judge] = to;
    }
    preserves_totals_with_a_change(before, &after, moves)
}

fn orders_occupied_verdicts(before: &[usize], order: [usize; 3], moves: [[bool; 3]; 3]) -> bool {
    for (later_position, &later) in order.iter().enumerate() {
        for &earlier in &order[..later_position] {
            if moves[later][earlier] && before.contains(&later) && before.contains(&earlier) {
                return false;
            }
        }
    }
    true
}

#[test]
fn balanced_two_way_swap_can_hide_changes() {
    let swap = VerdictChanges {
        first_to_second: true,
        second_to_first: true,
        ..NO_CHANGES
    };

    assert!(preserves_totals_with_a_change(
        &[0, 1],
        &[1, 0],
        moves(swap)
    ));
    assert_eq!(
        assess_verdict_changes(swap, totals(1, 1, 0)),
        Cancellation(VerdictCycle::FirstSecond),
    );
}

#[test]
fn three_cycle_can_hide_changes_without_reciprocal_moves() {
    assert!(preserves_totals_with_a_change(
        &[0, 1, 2],
        &[1, 2, 0],
        moves(THREE_CYCLE)
    ));
    assert_eq!(
        assess_verdict_changes(THREE_CYCLE, totals(1, 1, 1)),
        Cancellation(VerdictCycle::FirstSecondThird),
    );
}

#[test]
fn absent_verdict_breaks_a_cycle() {
    let totals = totals(1, 1, 0);

    assert_eq!(
        restrict_verdict_changes(THREE_CYCLE, totals),
        VerdictChanges {
            first_to_second: true,
            ..NO_CHANGES
        },
    );
    assert_eq!(
        assess_verdict_changes(THREE_CYCLE, totals),
        Stable(VerdictOrder::FirstSecondThird),
    );
}

#[test]
fn the_source_of_an_acyclic_chain_can_have_two_outgoing_moves() {
    let chain = VerdictChanges {
        first_to_second: true,
        third_to_first: true,
        third_to_second: true,
        ..NO_CHANGES
    };

    assert_eq!(
        assess_verdict_changes(chain, totals(1, 1, 1)),
        Stable(VerdictOrder::ThirdFirstSecond),
    );
}

#[test]
fn empty_and_singleton_panels_can_have_no_hidden_change() {
    for totals in [
        totals(0, 0, 0),
        totals(1, 0, 0),
        totals(0, 1, 0),
        totals(0, 0, 1),
    ] {
        assert_eq!(restrict_verdict_changes(ALL_CHANGES, totals), NO_CHANGES);
        assert_eq!(
            assess_verdict_changes(ALL_CHANGES, totals),
            Stable(VerdictOrder::FirstSecondThird),
        );
    }
}

#[test]
fn maximum_totals_keep_all_verdicts_occupied() {
    let max_totals = totals(u8::MAX, u8::MAX, u8::MAX);
    assert_eq!(
        restrict_verdict_changes(ALL_CHANGES, max_totals),
        ALL_CHANGES,
    );
    assert_eq!(
        assess_verdict_changes(ALL_CHANGES, max_totals),
        Cancellation(VerdictCycle::FirstSecond),
    );
    assert_eq!(
        assess_verdict_changes(THREE_CYCLE, max_totals),
        Cancellation(VerdictCycle::FirstSecondThird),
    );
}

#[test]
fn all_small_panels_match_concrete_paired_assignments() {
    for mask in 0..64 {
        let changes = changes(mask);
        let allowed = moves(changes);
        for first in 0..=2 {
            for second in 0..=2 {
                for third in 0..=2 {
                    let totals = totals(first, second, third);
                    let before = before_profile(totals);
                    let restricted = restrict_verdict_changes(changes, totals);
                    let expected_moves = std::array::from_fn(|from| {
                        std::array::from_fn(|to| {
                            from == to
                                || (allowed[from][to]
                                    && before.contains(&from)
                                    && before.contains(&to))
                        })
                    });
                    assert_eq!(moves(restricted), expected_moves, "{changes:?} {totals:?}");

                    let assessment = assess_verdict_changes(changes, totals);
                    assert_eq!(
                        matches!(assessment, Cancellation(_)),
                        admits_reassignment(&before, allowed),
                        "{changes:?} {totals:?}",
                    );

                    let expected_cycle = CYCLES.into_iter().find_map(|(cycle, labels)| {
                        realizes_cycle(&before, labels, allowed).then_some(cycle)
                    });
                    assert_eq!(
                        find_verdict_cycle(restricted),
                        expected_cycle,
                        "{changes:?} {totals:?}",
                    );
                    let expected_assessment = if let Some(cycle) = expected_cycle {
                        Some(Cancellation(cycle))
                    } else {
                        ORDERS.into_iter().find_map(|(order, sequence)| {
                            orders_occupied_verdicts(&before, sequence, allowed)
                                .then_some(Stable(order))
                        })
                    };
                    assert_eq!(
                        Some(assessment),
                        expected_assessment,
                        "{changes:?} {totals:?}"
                    );
                }
            }
        }
    }
}
