use super::{
    AnalogyDescription, AnalogyMap, AnalogyObject, AnalogyPair, AnalogyScope,
    analogy_map_preserves, find_analogy_map,
};

use AnalogyObject::{First, Second};

const NEITHER: [bool; 2] = [false, false];
const FIRST_ONLY: [bool; 2] = [true, false];
const SECOND_ONLY: [bool; 2] = [false, true];
const BOTH: [bool; 2] = [true, true];

const EMPTY_SCOPE: AnalogyScope = AnalogyScope {
    unary: false,
    binary: false,
};
const UNARY_SCOPE: AnalogyScope = AnalogyScope {
    unary: true,
    binary: false,
};
const BINARY_SCOPE: AnalogyScope = AnalogyScope {
    unary: false,
    binary: true,
};
const FULL_SCOPE: AnalogyScope = AnalogyScope {
    unary: true,
    binary: true,
};

const fn pair([first, second]: [bool; 2]) -> AnalogyPair {
    AnalogyPair { first, second }
}

const fn description(
    [first_name, second_name]: [AnalogyObject; 2],
    unary: [bool; 2],
    [binary_first, binary_second]: [[bool; 2]; 2],
) -> AnalogyDescription {
    AnalogyDescription {
        first_name,
        second_name,
        unary: pair(unary),
        binary_first: pair(binary_first),
        binary_second: pair(binary_second),
    }
}

#[test]
fn split_witnesses_satisfy_separate_scopes_only() {
    let source = description([First, First], SECOND_ONLY, [NEITHER, FIRST_ONLY]);
    let split = description([First, First], FIRST_ONLY, [NEITHER, FIRST_ONLY]);
    assert_eq!(
        find_analogy_map(UNARY_SCOPE, source, split),
        Some(AnalogyMap {
            first: First,
            second: First,
        }),
    );
    assert_eq!(
        find_analogy_map(BINARY_SCOPE, source, split),
        Some(AnalogyMap {
            first: First,
            second: Second,
        }),
    );
    assert_eq!(find_analogy_map(FULL_SCOPE, source, split), None);

    let shared = AnalogyDescription {
        unary: pair(SECOND_ONLY),
        ..split
    };
    assert_eq!(
        find_analogy_map(FULL_SCOPE, source, shared),
        Some(AnalogyMap {
            first: First,
            second: Second,
        }),
    );
}

#[test]
fn repeated_binary_argument_requires_a_loop() {
    let source = description([First, First], NEITHER, [NEITHER, SECOND_ONLY]);
    let cross_edges = description([First, First], NEITHER, [SECOND_ONLY, FIRST_ONLY]);
    assert_eq!(find_analogy_map(BINARY_SCOPE, source, cross_edges), None);

    let with_loop = AnalogyDescription {
        binary_second: pair(BOTH),
        ..cross_edges
    };
    assert_eq!(
        find_analogy_map(BINARY_SCOPE, source, with_loop),
        Some(AnalogyMap {
            first: First,
            second: Second,
        }),
    );
}

#[test]
fn directed_binary_fact_keeps_argument_order_under_the_map() {
    let source = description([First, Second], NEITHER, [SECOND_ONLY, NEITHER]);
    let reverse_edge = description([First, Second], NEITHER, [NEITHER, FIRST_ONLY]);
    assert_eq!(find_analogy_map(BINARY_SCOPE, source, reverse_edge), None);

    let renamed = AnalogyDescription {
        first_name: Second,
        second_name: First,
        ..reverse_edge
    };
    assert_eq!(
        find_analogy_map(BINARY_SCOPE, source, renamed),
        Some(AnalogyMap {
            first: Second,
            second: First,
        }),
    );
}

#[test]
fn adding_positive_target_facts_preserves_support() {
    let source = description([First, Second], FIRST_ONLY, [SECOND_ONLY, NEITHER]);
    let extended = description([First, Second], BOTH, [BOTH, BOTH]);
    assert_eq!(
        find_analogy_map(FULL_SCOPE, source, extended),
        Some(AnalogyMap {
            first: First,
            second: Second,
        }),
    );
    assert_eq!(find_analogy_map(FULL_SCOPE, extended, source), None);
}

#[test]
fn co_denoting_source_names_require_co_denoting_target_names() {
    let source = description([Second, Second], NEITHER, [NEITHER, NEITHER]);
    let split = description([First, Second], NEITHER, [NEITHER, NEITHER]);
    assert_eq!(find_analogy_map(EMPTY_SCOPE, source, split), None);

    let co_denoting = AnalogyDescription {
        second_name: First,
        ..split
    };
    assert_eq!(
        find_analogy_map(EMPTY_SCOPE, source, co_denoting),
        Some(AnalogyMap {
            first: First,
            second: First,
        }),
    );
}

#[test]
fn distinct_source_objects_can_share_an_image() {
    let source = description([First, Second], BOTH, [SECOND_ONLY, NEITHER]);
    let target = description([Second, Second], SECOND_ONLY, [NEITHER, SECOND_ONLY]);
    assert_eq!(
        find_analogy_map(FULL_SCOPE, source, target),
        Some(AnalogyMap {
            first: Second,
            second: Second,
        }),
    );
}

#[test]
fn search_prefers_the_first_of_multiple_valid_maps() {
    let source = description([First, First], FIRST_ONLY, [NEITHER, NEITHER]);
    let target = description([Second, Second], NEITHER, [NEITHER, NEITHER]);
    let first = AnalogyMap {
        first: Second,
        second: First,
    };
    let second = AnalogyMap {
        first: Second,
        second: Second,
    };
    assert!(analogy_map_preserves(EMPTY_SCOPE, source, target, first));
    assert!(analogy_map_preserves(EMPTY_SCOPE, source, target, second));
    assert_eq!(find_analogy_map(EMPTY_SCOPE, source, target), Some(first));
}

const OBJECTS: [AnalogyObject; 2] = [First, Second];
const ASSIGNMENTS: [[usize; 2]; 4] = [[0, 0], [0, 1], [1, 0], [1, 1]];

const fn bit(table: u8, index: usize) -> bool {
    table & (1 << index) != 0
}

fn from_bits(names: [usize; 2], table: u8) -> AnalogyDescription {
    description(
        names.map(|name| OBJECTS[name]),
        [bit(table, 0), bit(table, 1)],
        [
            [bit(table, 2), bit(table, 3)],
            [bit(table, 4), bit(table, 5)],
        ],
    )
}

fn reconstructs(
    source_names: [usize; 2],
    target_names: [usize; 2],
    source_atoms: u8,
    target_atoms: u8,
    images: [usize; 2],
) -> bool {
    source_names.map(|name| images[name]) == target_names
        && (0..6).filter(|&atom| bit(source_atoms, atom)).all(|atom| {
            let required = if atom < 2 {
                images[atom]
            } else {
                let coordinates = atom - 2;
                2 + 2 * images[coordinates / 2] + images[coordinates % 2]
            };
            bit(target_atoms, required)
        })
}

#[test]
fn every_description_and_scope_matches_indexed_reconstruction() {
    let scopes = [
        (EMPTY_SCOPE, 0b00_00_00),
        (UNARY_SCOPE, 0b00_00_11),
        (BINARY_SCOPE, 0b11_11_00),
        (FULL_SCOPE, 0b11_11_11),
    ];
    for source_bits in 0..64 {
        for target_bits in 0..64 {
            for source_names in ASSIGNMENTS {
                let source = from_bits(source_names, source_bits);
                for target_names in ASSIGNMENTS {
                    let target = from_bits(target_names, target_bits);
                    for (scope, mask) in scopes {
                        let expected = ASSIGNMENTS
                            .into_iter()
                            .find(|&images| {
                                reconstructs(
                                    source_names,
                                    target_names,
                                    source_bits & mask,
                                    target_bits,
                                    images,
                                )
                            })
                            .map(|[first, second]| AnalogyMap {
                                first: OBJECTS[first],
                                second: OBJECTS[second],
                            });
                        assert_eq!(
                            find_analogy_map(scope, source, target),
                            expected,
                            "{source_names:?} {source_bits:06b}, {target_names:?} {target_bits:06b}, {scope:?}",
                        );
                    }
                }
            }
        }
    }
}
