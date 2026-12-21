use std::cmp::Ordering;

use super::{VoteErrorWeights, five_vote_errors};

const VOTERS: u32 = 5;

fn sealed_histories(correct: u64, incorrect: u64) -> [[u64; 2]; 1 << VOTERS] {
    std::array::from_fn(|private_signs| {
        let ones = private_signs.count_ones();
        let zeros = VOTERS - ones;
        [
            correct.pow(zeros) * incorrect.pow(ones),
            correct.pow(ones) * incorrect.pow(zeros),
        ]
    })
}

fn sequential_histories(correct: u64, incorrect: u64) -> Vec<[u64; 2]> {
    let signal_likelihoods = [[correct, incorrect], [incorrect, correct]];
    let mut histories = vec![[1, 1]];
    for _ in 0..VOTERS {
        let mut successors = vec![[0, 0]; 2 * histories.len()];
        for (history, public_mass) in histories.into_iter().enumerate() {
            for (sign, likelihoods) in signal_likelihoods.into_iter().enumerate() {
                let with_sign = [
                    public_mass[0] * likelihoods[0],
                    public_mass[1] * likelihoods[1],
                ];
                let vote = match with_sign[0].cmp(&with_sign[1]) {
                    Ordering::Greater => 0,
                    Ordering::Less => 1,
                    Ordering::Equal => sign,
                };
                let next = &mut successors[2 * history + vote];
                next[0] += with_sign[0];
                next[1] += with_sign[1];
            }
        }
        histories = successors;
    }
    histories
}

fn majority_weights(histories: &[[u64; 2]]) -> ([u64; 2], [u64; 2]) {
    let mut errors = [0, 0];
    let mut total = [0, 0];
    for (record, &masses) in histories.iter().enumerate() {
        let losing_state = if record.count_ones() > VOTERS / 2 {
            0
        } else {
            1
        };
        errors[losing_state] += masses[losing_state];
        total[0] += masses[0];
        total[1] += masses[1];
    }
    (errors, total)
}

fn assert_matches_ballot_oracles(correct: u8, incorrect: u8) {
    let actual = five_vote_errors(correct, incorrect).expect("positive informative weights");
    let p = u64::from(correct);
    let q = u64::from(incorrect);
    assert_eq!(
        majority_weights(&sealed_histories(p, q)),
        ([actual.sealed; 2], [actual.total; 2]),
        "{correct}:{incorrect}",
    );
    assert_eq!(
        majority_weights(&sequential_histories(p, q)),
        ([actual.sequential; 2], [actual.total; 2]),
        "{correct}:{incorrect}",
    );
}

#[test]
fn two_to_one_signals_give_the_exact_five_vote_counts() {
    assert_eq!(
        five_vote_errors(2, 1),
        Some(VoteErrorWeights {
            sealed: 51,
            sequential: 55,
            total: 243,
        })
    );
    assert_eq!(
        five_vote_errors(4, 2),
        Some(VoteErrorWeights {
            sealed: 1_632,
            sequential: 1_760,
            total: 7_776,
        })
    );
}

#[test]
fn positive_weight_grid_matches_both_ballot_oracles() {
    for correct in 2..=32 {
        for incorrect in 1..correct {
            assert_matches_ballot_oracles(correct, incorrect);
        }
    }
}

#[test]
fn maximum_correct_weight_matches_both_ballot_oracles() {
    for incorrect in [1, 127, u8::MAX - 1] {
        assert_matches_ballot_oracles(u8::MAX, incorrect);
    }
}

#[test]
fn invalid_signal_weights_are_rejected() {
    for (correct, incorrect) in [
        (0, 0),
        (2, 0),
        (u8::MAX, 0),
        (0, 1),
        (1, 1),
        (1, 2),
        (u8::MAX - 1, u8::MAX),
        (u8::MAX, u8::MAX),
    ] {
        assert_eq!(five_vote_errors(correct, incorrect), None);
    }
}
