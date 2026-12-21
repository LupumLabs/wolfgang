use std::collections::BTreeSet;

use super::{
    DecisionObservations, DecisionWitness, smallest_warning_witness, warning_contains,
    warning_distinguishes,
};

use DecisionWitness::{All, First, FirstSecond, FirstThird, Second, SecondThird, Third};

const SILENCE: [u8; 3] = [0b111, 0, 0];
const EXCLUSION: [u8; 3] = [0b110, 0b101, 0b011];
const PARTITION: [u8; 3] = [0b001, 0b110, 0];

const fn observations([first, second, third]: [u8; 3]) -> DecisionObservations {
    DecisionObservations {
        first,
        second,
        third,
    }
}

fn members(mask: u8) -> impl Iterator<Item = usize> {
    (0..3).filter(move |&world| mask & (1 << world) != 0)
}

fn has_safe_policy(cells: [u8; 3], actions: &[[bool; 3]]) -> bool {
    cells.into_iter().all(|cell| {
        actions
            .iter()
            .any(|action| members(cell).all(|world| action[world]))
    })
}

fn distinguishing_menu_exists(original: [u8; 3], replacement: [u8; 3], arity: usize) -> bool {
    (0..1 << (3 * arity)).any(|table| {
        let actions: [[bool; 3]; 3] = std::array::from_fn(|action| {
            std::array::from_fn(|world| table & (1 << (3 * action + world)) != 0)
        });
        has_safe_policy(original, &actions[..arity])
            && !has_safe_policy(replacement, &actions[..arity])
    })
}

#[test]
fn witness_sizes_match_enumerated_safety_tables() {
    for (original, replacement, witness, separates) in [
        (EXCLUSION, SILENCE, Some(All), [false, false, true]),
        (PARTITION, SILENCE, Some(FirstSecond), [false, true, true]),
        (SILENCE, EXCLUSION, None, [false; 3]),
        (SILENCE, PARTITION, None, [false; 3]),
        ([0b010, 0, 0b100], SILENCE, Some(First), [true; 3]),
    ] {
        assert_eq!(
            smallest_warning_witness(observations(original), observations(replacement)),
            witness,
        );
        assert_eq!(
            [1, 2, 3].map(|arity| distinguishing_menu_exists(original, replacement, arity)),
            separates,
            "{original:?} -> {replacement:?}",
        );
    }
}

#[test]
fn every_ordered_pair_of_three_cell_tables_matches_the_set_oracle() {
    let sets: Vec<_> = (0..8)
        .map(|mask| members(mask).collect::<BTreeSet<_>>())
        .collect();
    let mut tables = Vec::new();
    for first in 0..8 {
        for second in 0..8 {
            for third in 0..8 {
                let rows = [first, second, third];
                let fixture = observations(rows);
                let cells = rows.map(|row| &sets[usize::from(row)]);
                let admitted: [bool; 8] =
                    std::array::from_fn(|mask| cells.iter().any(|cell| sets[mask].is_subset(cell)));
                for mask in 0..8 {
                    assert_eq!(
                        warning_contains(fixture, mask),
                        admitted[usize::from(mask)],
                        "{fixture:?} at {mask}",
                    );
                }
                tables.push((fixture, admitted));
            }
        }
    }

    let witnesses = [
        First,
        Second,
        FirstSecond,
        Third,
        FirstThird,
        SecondThird,
        All,
    ];
    for &(original, original_admitted) in &tables {
        for &(replacement, replacement_admitted) in &tables {
            let separates = |mask| {
                let index = usize::from(mask);
                replacement_admitted[index] && !original_admitted[index]
            };
            for mask in 0..8 {
                assert_eq!(
                    warning_distinguishes(original, replacement, mask),
                    separates(mask),
                    "{original:?} -> {replacement:?} at {mask}",
                );
            }
            let smallest = (1..8)
                .filter(|&mask| separates(mask))
                .min_by_key(|&mask| (sets[usize::from(mask)].len(), mask))
                .map(|mask| witnesses[usize::from(mask - 1)]);
            assert_eq!(
                smallest_warning_witness(original, replacement),
                smallest,
                "{original:?} -> {replacement:?}",
            );
        }
    }
}

#[test]
fn high_bits_do_not_add_worlds_to_the_witness_search() {
    let empty = observations([0; 3]);
    let high_only = observations([0b1000_0000, 0b0100_0000, 0b0011_1000]);
    assert!(warning_contains(empty, 0));
    assert_eq!(smallest_warning_witness(empty, high_only), None);
    assert_eq!(smallest_warning_witness(high_only, empty), None);

    let noisy_exclusion = observations([0b1000_0110, 0b0100_0101, 0b0011_1011]);
    let noisy_silence = observations([0b1000_0111, 0b0100_0000, 0b0011_1000]);
    for mask in 0..8 {
        assert_eq!(
            warning_contains(noisy_exclusion, mask),
            warning_contains(observations(EXCLUSION), mask),
        );
        assert_eq!(
            warning_contains(noisy_silence, mask),
            warning_contains(observations(SILENCE), mask),
        );
    }
    assert_eq!(
        smallest_warning_witness(noisy_exclusion, noisy_silence),
        Some(All)
    );
}
