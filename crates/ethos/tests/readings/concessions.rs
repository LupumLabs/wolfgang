use super::{
    ConcessionBundle, ConcessionRestatement, ConcessionSlot, ConcessionWitnesses, ConcessionWorlds,
    RestatementMismatch, analyze_concessions,
};

use ConcessionRestatement::{Minimal, NotRestating, Redundant};
use ConcessionSlot::{First, Second, Third};

const FIRST: usize = 0b001;
const SECOND: usize = 0b010;
const THIRD: usize = 0b100;

// Κατὰ τάξιν· ἄμφω, ὑγιεινὸν μόνον, νοσῶδες μόνον, οὐδέτερον.
const MEDICINE: ConcessionWorlds = ConcessionWorlds {
    admissible: 0b1111,
    thesis: 0b0001,
    first_refused: 0b1100,
    second_refused: 0b1010,
    third_refused: 0,
};

const MEDICINE_WITNESSES: ConcessionWitnesses = ConcessionWitnesses {
    first: 0b0100,
    second: 0b0010,
    third: 0,
};

const NO_WITNESSES: ConcessionWitnesses = ConcessionWitnesses {
    first: 0,
    second: 0,
    third: 0,
};

const NO_MISMATCH: RestatementMismatch = RestatementMismatch {
    thesis_refused: 0,
    non_thesis_accepted: 0,
};

const fn bundle(selected: usize) -> ConcessionBundle {
    ConcessionBundle {
        first: selected & FIRST != 0,
        second: selected & SECOND != 0,
        third: selected & THIRD != 0,
    }
}

#[test]
fn the_two_medicine_concessions_jointly_restate_the_thesis() {
    assert_eq!(
        analyze_concessions(MEDICINE, bundle(FIRST | SECOND)),
        Minimal(MEDICINE_WITNESSES),
    );
    assert_eq!(
        analyze_concessions(MEDICINE, bundle(FIRST)),
        NotRestating(RestatementMismatch {
            thesis_refused: 0,
            non_thesis_accepted: 0b0010,
        }),
    );
    assert_eq!(
        analyze_concessions(MEDICINE, bundle(SECOND)),
        NotRestating(RestatementMismatch {
            thesis_refused: 0,
            non_thesis_accepted: 0b0100,
        }),
    );
}

#[test]
fn both_mismatch_masks_list_every_disagreeing_world() {
    let worlds = ConcessionWorlds {
        admissible: 0b11_1111,
        thesis: 0b00_0111,
        first_refused: 0b00_0101,
        second_refused: 0b00_1000,
        third_refused: 0,
    };
    assert_eq!(
        analyze_concessions(worlds, bundle(FIRST | SECOND)),
        NotRestating(RestatementMismatch {
            thesis_refused: 0b00_0101,
            non_thesis_accepted: 0b11_0000,
        }),
    );
}

#[test]
fn a_stronger_concession_does_not_restate_the_thesis() {
    let worlds = ConcessionWorlds {
        thesis: 0b0011,
        first_refused: 0b1110,
        ..MEDICINE
    };
    assert_eq!(
        analyze_concessions(worlds, bundle(FIRST)),
        NotRestating(RestatementMismatch {
            thesis_refused: 0b0010,
            non_thesis_accepted: 0,
        }),
    );
}

#[test]
fn the_empty_bundle_accepts_every_admissible_world() {
    assert_eq!(
        analyze_concessions(MEDICINE, bundle(0)),
        NotRestating(RestatementMismatch {
            thesis_refused: 0,
            non_thesis_accepted: 0b1110,
        }),
    );
    assert_eq!(
        analyze_concessions(
            ConcessionWorlds {
                thesis: MEDICINE.admissible,
                ..MEDICINE
            },
            bundle(0),
        ),
        Minimal(NO_WITNESSES),
    );
}

#[test]
fn the_empty_view_has_a_vacuous_restatement() {
    let worlds = ConcessionWorlds {
        admissible: 0,
        ..MEDICINE
    };
    assert_eq!(
        analyze_concessions(worlds, bundle(0)),
        Minimal(NO_WITNESSES),
    );
    assert_eq!(
        analyze_concessions(worlds, bundle(FIRST | SECOND | THIRD)),
        Redundant(First),
    );
    assert_eq!(analyze_concessions(worlds, bundle(THIRD)), Redundant(Third),);
}

#[test]
fn unselected_concessions_and_inadmissible_worlds_do_not_count() {
    let worlds = ConcessionWorlds {
        thesis: MEDICINE.thesis | 0b0001_0000,
        first_refused: MEDICINE.first_refused | 0b0111_0000,
        second_refused: MEDICINE.second_refused | 0b1101_0000,
        third_refused: u8::MAX,
        ..MEDICINE
    };
    assert_eq!(
        analyze_concessions(worlds, bundle(FIRST | SECOND)),
        Minimal(MEDICINE_WITNESSES),
    );
}

#[test]
fn duplicate_concessions_report_the_first_removable_slot() {
    let worlds = ConcessionWorlds {
        third_refused: MEDICINE.second_refused,
        ..MEDICINE
    };
    assert_eq!(
        analyze_concessions(worlds, bundle(FIRST | SECOND | THIRD)),
        Redundant(Second),
    );
    assert_eq!(
        analyze_concessions(worlds, bundle(FIRST | THIRD)),
        Minimal(ConcessionWitnesses {
            first: 0b0100,
            second: 0,
            third: 0b0010,
        }),
    );
}

#[test]
fn an_incomparable_smaller_restatement_preserves_inclusion_minimality() {
    let worlds = ConcessionWorlds {
        third_refused: 0b1110,
        ..MEDICINE
    };
    assert_eq!(
        analyze_concessions(worlds, bundle(FIRST | SECOND)),
        Minimal(MEDICINE_WITNESSES),
    );
    assert_eq!(
        analyze_concessions(worlds, bundle(THIRD)),
        Minimal(ConcessionWitnesses {
            first: 0,
            second: 0,
            third: 0b1110,
        }),
    );
}

#[test]
fn the_highest_world_bit_can_witness_either_result() {
    let worlds = ConcessionWorlds {
        admissible: 0b1000_0001,
        thesis: 0b0000_0001,
        first_refused: 0b1000_0000,
        second_refused: 0,
        third_refused: 0,
    };
    assert_eq!(
        analyze_concessions(worlds, bundle(FIRST)),
        Minimal(ConcessionWitnesses {
            first: 0b1000_0000,
            ..NO_WITNESSES
        }),
    );
    assert_eq!(
        analyze_concessions(
            ConcessionWorlds {
                thesis: 0b1000_0000,
                ..worlds
            },
            bundle(FIRST),
        ),
        NotRestating(RestatementMismatch {
            thesis_refused: 0b1000_0000,
            non_thesis_accepted: 0b0000_0001,
        }),
    );
}

#[derive(Clone, Copy)]
struct World {
    admissible: bool,
    thesis: bool,
    affirmative: [bool; 3],
}

fn world_mask(worlds: [World; 3], holds: impl Fn(World) -> bool) -> u8 {
    let mut mask = 0;
    for (position, world) in worlds.into_iter().enumerate() {
        if holds(world) {
            mask |= 1 << position;
        }
    }
    mask
}

fn per_world_mismatch(worlds: [World; 3], selected: usize) -> RestatementMismatch {
    let mut mismatch = NO_MISMATCH;
    for (position, world) in worlds.into_iter().enumerate() {
        if !world.admissible {
            continue;
        }
        let accepted = world
            .affirmative
            .into_iter()
            .enumerate()
            .filter(|(index, _)| selected & (1 << index) != 0)
            .all(|(_, affirmative)| affirmative);
        match (world.thesis, accepted) {
            (true, false) => mismatch.thesis_refused |= 1 << position,
            (false, true) => mismatch.non_thesis_accepted |= 1 << position,
            _ => {}
        }
    }
    mismatch
}

fn oracle_restatement(
    mismatches: [RestatementMismatch; 8],
    selected: usize,
) -> ConcessionRestatement {
    let mismatch = mismatches[selected];
    if mismatch != NO_MISMATCH {
        return NotRestating(mismatch);
    }

    let mut witnesses = [0; 3];
    for (index, slot) in [First, Second, Third].into_iter().enumerate() {
        let concession = 1 << index;
        if selected & concession == 0 {
            continue;
        }
        let without = mismatches[selected ^ concession];
        if without == NO_MISMATCH {
            return Redundant(slot);
        }
        witnesses[index] = without.non_thesis_accepted;
    }
    assert!(
        mismatches
            .into_iter()
            .enumerate()
            .all(|(subset, mismatch)| {
                subset == selected || subset & selected != subset || mismatch != NO_MISMATCH
            })
    );
    let [first, second, third] = witnesses;
    Minimal(ConcessionWitnesses {
        first,
        second,
        third,
    })
}

#[test]
fn every_three_world_table_matches_the_affirmative_conjunction_oracle() {
    for mut code in 0..32u16.pow(3) {
        let worlds = std::array::from_fn(|_| {
            let fields = code % 32;
            code /= 32;
            World {
                admissible: fields & 1 != 0,
                thesis: fields & 2 != 0,
                affirmative: [fields & 4 != 0, fields & 8 != 0, fields & 16 != 0],
            }
        });
        let facts = ConcessionWorlds {
            admissible: world_mask(worlds, |world| world.admissible),
            thesis: world_mask(worlds, |world| world.thesis),
            first_refused: world_mask(worlds, |world| !world.affirmative[0]),
            second_refused: world_mask(worlds, |world| !world.affirmative[1]),
            third_refused: world_mask(worlds, |world| !world.affirmative[2]),
        };
        let mismatches = std::array::from_fn(|selected| per_world_mismatch(worlds, selected));
        for selected in 0..mismatches.len() {
            let expected = oracle_restatement(mismatches, selected);
            let requests = bundle(selected);
            assert_eq!(
                analyze_concessions(facts, requests),
                expected,
                "{facts:?} {requests:?}"
            );
        }
    }
}
