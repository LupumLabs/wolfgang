//! Ἰδία πεῖρα κλήρου ἐκ τεταγμένων ὀνομάτων καὶ δεδομένων ψηφίων.

use proptest::prelude::*;

#[path = "sortition/draw.rs"]
mod draw;

use draw::{
    CandidateId, Checkpoint, DrawId, DrawSpec, RosterError, ScopeError, State, Transcript,
    VerificationError,
};

const THREE: [CandidateId; 3] = [CandidateId(10), CandidateId(20), CandidateId(30)];
const DRAW: DrawId = DrawId(7);

fn draw_for(roster: &[CandidateId]) -> DrawSpec<'_> {
    DrawSpec::new(DRAW, roster).expect("canonical fixture roster")
}

#[test]
fn roster_rejects_empty_repeated_and_out_of_order_candidates() {
    let id = DrawId(1);
    assert_eq!(DrawSpec::new(id, &[]), Err(RosterError::Empty));
    for (previous, next) in [(THREE[0], THREE[0]), (THREE[1], THREE[0])] {
        assert_eq!(
            DrawSpec::new(id, &[previous, next]),
            Err(RosterError::NotStrictlyIncreasing { previous, next })
        );
    }
}

#[test]
fn singleton_wins_without_consuming_input() {
    let draw = draw_for(&THREE[..1]);
    let start = Checkpoint::start(draw);
    let replay = start.resume(draw.transcript(&[true, false])).unwrap();
    assert_eq!(replay.consumed, 0);
    assert_eq!(replay.end, start);
    assert_eq!(replay.end.winner(), Some(THREE[0]));
    assert_eq!(
        start.verify_exact(draw.transcript(&[]), State::Won(0)),
        Ok(start)
    );
    assert_eq!(
        start.verify_exact(draw.transcript(&[true]), State::Won(0)),
        Err(VerificationError::UnusedSuffix { consumed: 0 })
    );
}

#[test]
fn the_remainder_is_reused_and_the_first_win_stops_consumption() {
    let draw = draw_for(&THREE);
    let start = Checkpoint::start(draw);
    assert_eq!(start.state(), State::Pending { width: 1, code: 0 });
    let first = start.resume(draw.transcript(&[true])).unwrap();
    assert_eq!(first.consumed, 1);
    assert_eq!(first.end.state(), State::Pending { width: 2, code: 1 });
    let second = first.end.resume(draw.transcript(&[true])).unwrap();
    assert_eq!(second.consumed, 1);
    assert_eq!(second.end.state(), State::Pending { width: 1, code: 0 });
    let third = second.end.resume(draw.transcript(&[false])).unwrap();
    assert_eq!(third.consumed, 1);
    assert_eq!(third.end.state(), State::Pending { width: 2, code: 0 });
    let last = third.end.resume(draw.transcript(&[true, false])).unwrap();
    assert_eq!(last.consumed, 1);
    assert_eq!(last.end.winner(), Some(THREE[1]));
    let suffix = last.end.resume(draw.transcript(&[false, true])).unwrap();
    assert_eq!(suffix.consumed, 0);
    assert_eq!(suffix.end, last.end);
}

#[test]
fn exact_verification_checks_the_residual_or_winner_and_consumed_length() {
    let draw = draw_for(&THREE);
    let start = Checkpoint::start(draw);
    let first = draw.transcript(&[true]);
    let pending = State::Pending { width: 2, code: 1 };
    let checked = start.verify_exact(first, pending).unwrap();
    assert_eq!(checked.winner(), None);
    assert_eq!(
        start.verify_exact(first, State::Pending { width: 2, code: 0 }),
        Err(VerificationError::StateMismatch {
            computed: pending,
            claimed: State::Pending { width: 2, code: 0 },
        })
    );
    let winning = draw.transcript(&[true, false]);
    assert_eq!(
        start.verify_exact(winning, State::Won(1)),
        Err(VerificationError::StateMismatch {
            computed: State::Won(2),
            claimed: State::Won(1),
        })
    );
    assert_eq!(
        start.verify_exact(draw.transcript(&[true, false, false]), State::Won(2)),
        Err(VerificationError::UnusedSuffix { consumed: 2 })
    );
    let whole = start.verify_exact(winning, State::Won(2)).unwrap();
    let next = draw.transcript(&[false]);
    assert_eq!(
        start.verify_exact(next, State::Won(2)),
        Err(VerificationError::StateMismatch {
            computed: State::Pending { width: 2, code: 0 },
            claimed: State::Won(2),
        })
    );
    assert_eq!(checked.verify_exact(next, State::Won(2)), Ok(whole));
    assert_eq!(whole.winner(), Some(THREE[2]));
}

#[test]
fn even_a_terminal_checkpoint_checks_the_draw_and_ordered_roster() {
    let draw = draw_for(&THREE);
    let start = Checkpoint::start(draw);
    let winning = [true, true, false, true];
    let claim = State::Won(1);
    let selected = start
        .verify_exact(draw.transcript(&winning), claim)
        .unwrap();
    let same_roster = THREE.to_vec();
    let same_draw = draw_for(&same_roster);
    assert_eq!(
        selected.verify_exact(same_draw.transcript(&[]), claim),
        Ok(selected)
    );

    let different_id = Transcript::new(DrawId(8), &THREE, &[]);
    assert_eq!(
        selected.verify_exact(different_id, claim),
        Err(VerificationError::Scope(ScopeError::DifferentDraw {
            expected: DRAW,
            actual: DrawId(8),
        }))
    );
    let reordered = [THREE[2], THREE[1], THREE[0]];
    assert_eq!(
        start.verify_exact(Transcript::new(DRAW, &reordered, &winning), claim),
        Err(VerificationError::Scope(ScopeError::DifferentRoster))
    );

    let changed_roster = [THREE[0], THREE[1], CandidateId(50)];
    assert_eq!(
        selected.verify_exact(draw_for(&changed_roster).transcript(&[]), claim),
        Err(VerificationError::Scope(ScopeError::DifferentRoster))
    );
}

fn expected_word(size: usize, budget: usize, word: usize) -> (State, usize) {
    for consumed in 0..=budget {
        let prefix = word >> (budget - consumed);
        let prefixes = 1_usize << consumed;
        if prefix < prefixes - prefixes % size {
            return (State::Won(prefix % size), consumed);
        }
    }

    let transcripts = 1_usize << budget;
    let width = transcripts % size;
    let code = word - (transcripts - width);
    (State::Pending { width, code }, budget)
}

#[test]
fn every_small_word_matches_the_winner_and_first_consumed_prefix() {
    for size in 1..=17 {
        let roster = (0..size)
            .map(|index| CandidateId(2 * index + 7))
            .collect::<Vec<_>>();
        let draw = draw_for(&roster);
        let start = Checkpoint::start(draw);
        for budget in 0..=12 {
            let transcripts = 1_usize << budget;
            let mut winners = vec![0; size];
            for word in 0..transcripts {
                let bits = (0..budget)
                    .rev()
                    .map(|shift| word & (1 << shift) != 0)
                    .collect::<Vec<_>>();
                let replay = start.resume(draw.transcript(&bits)).unwrap();
                let expected = expected_word(size, budget, word);
                assert_eq!(
                    (replay.end.state(), replay.consumed),
                    expected,
                    "roster size {size}, bit budget {budget}, word {word:#b}"
                );
                if let State::Won(index) = expected.0 {
                    assert_eq!(replay.end.winner(), Some(roster[index]));
                    winners[index] += 1;
                }
            }
            assert!(winners.iter().all(|count| *count == transcripts / size));
        }
    }
}

proptest! {
    #[test]
    fn resuming_across_a_split_preserves_the_checkpoint_and_first_winning_prefix(
        half_size in 1_usize..512,
        pending_bits in 0_usize..512,
        tail in prop::collection::vec(any::<bool>(), 0..40),
        split_seed in any::<usize>(),
    ) {
        let roster = (0..(2 * half_size + 1)).map(CandidateId).collect::<Vec<_>>();
        let draw = draw_for(&roster);
        let start = Checkpoint::start(draw);
        let mut bits = vec![true; pending_bits];
        prop_assert_eq!(start.resume(draw.transcript(&bits)).unwrap().end.winner(), None);
        bits.extend(tail);
        let split = split_seed % (bits.len() + 1);
        let (prefix, suffix) = bits.split_at(split);

        let whole = start.resume(draw.transcript(&bits)).unwrap();
        let first = start.resume(draw.transcript(prefix)).unwrap();
        let second = first.end.resume(draw.transcript(suffix)).unwrap();
        prop_assert_eq!(first.consumed + second.consumed, whole.consumed);
        prop_assert_eq!(second.end, whole.end);
        prop_assert!(prefix[..first.consumed].iter().chain(&suffix[..second.consumed])
            .eq(&bits[..whole.consumed]));
        prop_assert_eq!(
            start.verify_exact(draw.transcript(&bits[..whole.consumed]), whole.end.state()),
            Ok(whole.end)
        );
        if whole.end.winner().is_some() {
            let shorter = draw.transcript(&bits[..whole.consumed - 1]);
            prop_assert_eq!(start.resume(shorter).unwrap().end.winner(), None);
        }
    }
}
