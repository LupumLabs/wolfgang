use super::{FirstDisplay, FirstEvidence, Route, starter_masks};
use proptest::prelude::*;
use std::collections::BTreeSet;

fn display(steps: &[u32]) -> FirstDisplay {
    Route::new(steps, &[]).unwrap().display()
}

#[test]
fn a_fourth_start_can_be_invisible_under_all_eight_priorities() {
    let small = display(&[0, 2, 16]);
    let large = display(&[0, 1, 2, 16]);
    assert_eq!(small, large);
    assert_eq!(small.evidence(1), FirstEvidence::Open);
    assert_eq!(small.evidence(2), FirstEvidence::Established);
    assert_eq!(large.evidence(u32::MAX), FirstEvidence::Excluded);
}

#[test]
fn each_route_keeps_its_own_first_actions_after_observation() {
    use crate::order::Cut;
    let steps = [0, 1, 2, 16, u32::MAX];
    let before = [16];
    let after = [2];
    let left = Route::observed(
        &steps,
        &[(0, u32::MAX)],
        &[Cut {
            before: &before,
            after: &after,
        }],
    )
    .unwrap()
    .unwrap();
    let right = Route::new(&steps, &[(1, 0), (16, 2)]).unwrap();
    assert_eq!(
        left.display().shown().collect::<BTreeSet<_>>(),
        BTreeSet::from([0, 1, 16])
    );
    assert_eq!(
        right.display().shown().collect::<BTreeSet<_>>(),
        BTreeSet::from([1, 16, u32::MAX])
    );
}

#[test]
fn all_pairs_of_bit_positions_realize_every_orientation() {
    for a in 0..u32::BITS {
        for b in 0..a {
            let orientations = starter_masks().map(|m| ((m >> a) & 1, (m >> b) & 1));
            assert_eq!(BTreeSet::from(orientations).len(), 4);
        }
    }
}

#[test]
fn answers_match_all_indistinguishable_sets_of_starters() {
    let labels = [0, 1, 2, 7, 16, 1 << 31, u32::MAX - 1, u32::MAX];
    let possibilities: Vec<_> = (1..1_usize << labels.len())
        .map(|bits| {
            let steps: Vec<_> = labels
                .iter()
                .enumerate()
                .filter_map(|(i, &x)| (bits & (1 << i) != 0).then_some(x))
                .collect();
            (display(&steps), steps)
        })
        .collect();

    for (trace, actual) in &possibilities {
        let same: Vec<_> = possibilities
            .iter()
            .filter_map(|(other, steps)| (trace == other).then_some(steps))
            .collect();
        let shown: BTreeSet<_> = trace.shown().collect();
        assert_eq!(trace.shown().count(), shown.len());
        if shown.len() <= 2 {
            assert_eq!(same.len(), 1);
        }
        if actual.len() <= 3 {
            assert!(same.iter().filter(|s| s.len() <= 3).all(|&s| s == actual));
        }
        for x in labels {
            let required = same.iter().all(|s| s.contains(&x));
            let possible = same.iter().any(|s| s.contains(&x));
            let expected = if required {
                FirstEvidence::Established
            } else if possible {
                FirstEvidence::Open
            } else {
                FirstEvidence::Excluded
            };
            assert_eq!(trace.evidence(x), expected);
            assert_eq!(shown.contains(&x), required);
        }
    }
}

proptest! {
    #[test]
    fn all_starts_survive_on_narrow_routes(starts in prop::collection::btree_set(any::<u32>(), 1..=3)) {
        let steps: Vec<_> = starts.iter().copied().collect();
        let trace = display(&steps);
        prop_assert_eq!(trace.shown().collect::<BTreeSet<_>>(), starts);
    }

    #[test]
    fn a_missing_candidate_is_possible_exactly_when_adding_it_preserves_the_display(
        steps in prop::collection::btree_set(any::<u32>(), 1..=50), candidate in any::<u32>()
    ) {
        let mut steps: Vec<_> = steps.into_iter().collect();
        let trace = display(&steps);
        if !steps.contains(&candidate) {
            steps.push(candidate);
            prop_assert_eq!(trace.evidence(candidate) == FirstEvidence::Open, trace == display(&steps));
        }
    }
}
