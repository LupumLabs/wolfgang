use std::collections::{HashMap, VecDeque, hash_map::Entry};

use super::{
    CorrectiveAssessment, CorrectiveLine,
    TransferDirection::{self, Blocked, ToLeft, ToRight},
    assess_correction,
};

fn line([left, middle, right]: [u8; 3]) -> CorrectiveLine {
    CorrectiveLine {
        left,
        middle,
        right,
    }
}

fn transfer(mut state: [u8; 3], from: usize, to: usize) -> Option<[u8; 3]> {
    state[from] = state[from].checked_sub(1)?;
    state[to] = state[to].checked_add(1)?;
    Some(state)
}

fn squares(state: [u8; 3], mean: u8) -> u32 {
    state
        .into_iter()
        .map(|balance| u32::from(balance.abs_diff(mean)).pow(2))
        .sum()
}

fn distances_to_equal(mean: u8, weak_squaring: bool) -> HashMap<[u8; 3], u16> {
    let target = [mean; 3];
    let mut distances = HashMap::from([(target, 0)]);
    let mut queue = VecDeque::from([target]);
    while let Some(state) = queue.pop_front() {
        let next_distance = distances[&state] + 1;
        // Ἀπὸ τοῦ ἴσου ζητοῦμεν τὰς προτέρας καταστάσεις.
        for (from, to) in [(0, 1), (1, 0), (1, 2), (2, 1)] {
            let Some(prior) = transfer(state, from, to) else {
                continue;
            };
            if weak_squaring && squares(prior, mean) < squares(state, mean) {
                continue;
            }
            if let Entry::Vacant(missing) = distances.entry(prior) {
                missing.insert(next_distance);
                queue.push_back(prior);
            }
        }
    }
    distances
}

fn assert_correction(
    state: [u8; 3],
    minimum_transfers: u16,
    left_cut: TransferDirection,
    right_cut: TransferDirection,
) {
    assert_eq!(
        assess_correction(line(state)),
        Some(CorrectiveAssessment {
            minimum_transfers,
            left_cut,
            right_cut
        }),
        "{state:?}",
    );
}

#[test]
fn bounded_lines_agree_with_both_shortest_path_oracles() {
    for total in 0_u8..=18 {
        let mean = total / 3;
        let distances = total.is_multiple_of(3).then(|| {
            (
                distances_to_equal(mean, false),
                distances_to_equal(mean, true),
            )
        });
        for left in 0..=total {
            for middle in 0..=total - left {
                let state = [left, middle, total - left - middle];
                let assessment = assess_correction(line(state));
                let Some((all, weak)) = &distances else {
                    assert_eq!(assessment, None, "{state:?}");
                    continue;
                };
                let assessment = assessment.unwrap();
                let distance = all[&state];
                assert_eq!(assessment.minimum_transfers, distance, "{state:?}");
                assert_eq!(weak.get(&state), Some(&distance), "{state:?}");

                for (from, to, cut, direction) in [
                    (0, 1, assessment.left_cut, ToRight),
                    (1, 0, assessment.left_cut, ToLeft),
                    (1, 2, assessment.right_cut, ToRight),
                    (2, 1, assessment.right_cut, ToLeft),
                ] {
                    let qualifies = transfer(state, from, to).is_some_and(|next| {
                        squares(next, mean) <= squares(state, mean) && all[&next] + 1 == distance
                    });
                    assert_eq!(cut == direction, qualifies, "{state:?} {from} → {to}");
                }
            }
        }
    }
}

#[test]
fn equal_balances_and_nonintegral_totals_have_distinct_results() {
    for balance in [0, 42, u8::MAX] {
        assert_correction([balance; 3], 0, Blocked, Blocked);
    }
    for state in [[0, 0, 1], [0, 1, 1], [253, 255, 255], [254, 255, 255]] {
        assert_eq!(assess_correction(line(state)), None, "{state:?}");
    }
}

#[test]
fn a_plateau_move_can_start_a_shortest_correction() {
    let start = [2, 1, 0];
    assert_correction(start, 2, ToRight, ToRight);
    let after = transfer(start, 0, 1).unwrap();
    assert_eq!(squares(after, 1), squares(start, 1));
    assert_correction(after, 1, Blocked, ToRight);
    assert_eq!(transfer(after, 1, 2), Some([1, 1, 1]));
}

#[test]
fn opposite_flows_can_leave_or_enter_the_middle() {
    assert_correction([0, 255, 0], 170, ToLeft, ToRight);
    assert_correction([255, 0, 255], 170, ToRight, ToLeft);
}

#[test]
fn full_width_distances_can_start_at_either_end() {
    assert_correction([255, 0, 0], 255, ToRight, Blocked);
    assert_correction([0, 0, 255], 255, Blocked, ToLeft);
    assert_correction([255, 255, 0], 255, Blocked, ToRight);
    assert_correction([0, 255, 255], 255, ToLeft, Blocked);
}
