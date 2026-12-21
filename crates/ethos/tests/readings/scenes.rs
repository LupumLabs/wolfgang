use super::{Attainability, SceneAlternative, SceneAlternatives, SceneDefense, scene_defense};

use Attainability::{Confirmed, Excluded, PossibleOnly};
use SceneDefense::{Fails, Open, Survives};

const EMPTY: SceneAlternative = alternative(Excluded, false, false);
const EXCLUDED_MATCH: SceneAlternative = alternative(Excluded, true, true);
const OPEN_MATCH: SceneAlternative = alternative(PossibleOnly, true, true);
const CONFIRMED_MATCH: SceneAlternative = alternative(Confirmed, true, true);

const fn alternative(
    attainability: Attainability,
    technically_correct: bool,
    at_least_as_effective: bool,
) -> SceneAlternative {
    SceneAlternative {
        attainability,
        technically_correct,
        at_least_as_effective,
    }
}

fn defense([first, second, third]: [SceneAlternative; 3]) -> SceneDefense {
    scene_defense(SceneAlternatives {
        first,
        second,
        third,
    })
}

#[test]
fn empty_inventory_survives() {
    assert_eq!(defense([EMPTY; 3]), Survives);
}

#[test]
fn an_excluded_match_cannot_defeat_the_defense() {
    assert_eq!(defense([EXCLUDED_MATCH, EMPTY, EMPTY]), Survives);
}

#[test]
fn a_confirmed_match_defeats_the_defense() {
    assert_eq!(defense([EMPTY, CONFIRMED_MATCH, EMPTY]), Fails);
}

#[test]
fn a_possible_match_leaves_the_defense_open() {
    assert_eq!(defense([EMPTY, EMPTY, OPEN_MATCH]), Open);
}

#[test]
fn both_merits_must_belong_to_the_same_alternative() {
    let correct = alternative(Confirmed, true, false);
    let effective = alternative(Confirmed, false, true);
    assert_eq!(defense([correct, effective, EMPTY]), Survives);
}

#[test]
fn a_confirmed_match_defeats_the_defense_in_either_order() {
    assert_eq!(defense([CONFIRMED_MATCH, OPEN_MATCH, EMPTY]), Fails);
    assert_eq!(defense([OPEN_MATCH, EMPTY, CONFIRMED_MATCH]), Fails);
}

fn valid_completion(alternatives: [SceneAlternative; 3], attained: [bool; 3]) -> bool {
    alternatives
        .into_iter()
        .zip(attained)
        .all(|(alternative, attained)| match alternative.attainability {
            Excluded => !attained,
            PossibleOnly => true,
            Confirmed => attained,
        })
}

fn match_in_completion(alternatives: [SceneAlternative; 3], attained: [bool; 3]) -> bool {
    alternatives
        .into_iter()
        .zip(attained)
        .any(|(alternative, attained)| {
            attained && alternative.technically_correct && alternative.at_least_as_effective
        })
}

fn completion_oracle(alternatives: [SceneAlternative; 3]) -> SceneDefense {
    let mut some_survive = false;
    let mut some_fail = false;
    for mask in 0_u8..8 {
        let attained = std::array::from_fn(|index| mask & (1 << index) != 0);
        if valid_completion(alternatives, attained) {
            let has_match = match_in_completion(alternatives, attained);
            some_survive |= !has_match;
            some_fail |= has_match;
        }
    }

    match (some_survive, some_fail) {
        (true, false) => Survives,
        (true, true) => Open,
        (false, true) => Fails,
        (false, false) => panic!("no valid completion: {alternatives:?}"),
    }
}

#[test]
fn every_small_profile_matches_its_completions_and_endpoints() {
    let mut rows = Vec::new();
    for attainability in [Excluded, PossibleOnly, Confirmed] {
        for technically_correct in [false, true] {
            for at_least_as_effective in [false, true] {
                rows.push(alternative(
                    attainability,
                    technically_correct,
                    at_least_as_effective,
                ));
            }
        }
    }

    for &first in &rows {
        for &second in &rows {
            for &third in &rows {
                let alternatives = [first, second, third];
                let actual = defense(alternatives);
                assert_eq!(actual, completion_oracle(alternatives), "{alternatives:?}");

                let lower = alternatives.map(|alternative| alternative.attainability == Confirmed);
                let upper = alternatives.map(|alternative| alternative.attainability != Excluded);
                assert!(valid_completion(alternatives, lower), "{alternatives:?}");
                assert!(valid_completion(alternatives, upper), "{alternatives:?}");
                assert_eq!(
                    actual == Fails,
                    match_in_completion(alternatives, lower),
                    "{alternatives:?}",
                );
                assert_eq!(
                    actual == Survives,
                    !match_in_completion(alternatives, upper),
                    "{alternatives:?}",
                );
            }
        }
    }
}
