use super::{
    PairWins, ProbeAssessment, ProbeModel, ProbeResult, ProbeState, TrainingProbe, assess_probes,
    probe_resolves_pair,
};

const A: usize = 0;
const B: usize = 1;
const C: usize = 2;
type ProbeTable = [[(bool, usize); 3]; 2];

const RESET: ProbeTable = [
    [(true, C), (false, C), (false, C)],
    [(false, C), (true, C), (false, C)],
];

fn typed_model(table: ProbeTable) -> ProbeModel {
    let [first, second] = table.map(|probe| {
        let [a, b, c] = probe.map(|(answer, next)| ProbeResult {
            answer,
            next: [ProbeState::A, ProbeState::B, ProbeState::C][next],
        });
        TrainingProbe { a, b, c }
    });
    ProbeModel { first, second }
}

fn fresh_signatures(table: ProbeTable) -> bool {
    let mut signatures = [false; 4];
    for state in 0..3 {
        let [first, second] = table.map(|probe| usize::from(probe[state].0));
        signatures[2 * first + second] = true;
    }
    signatures.into_iter().filter(|&present| present).count() == 3
}

// Καθʼ ἑκάστην ἀρχὴν τὸ ψηφίον ἢ κενόν (0) ἢ τὴν παροῦσαν κατάστασιν (1–3) σημαίνει.
const PLACES: [usize; 3] = [1, 4, 16];
const BELIEFS: usize = 64;

fn branch_beliefs(probe: [(bool, usize); 3], belief: usize) -> [usize; 2] {
    let mut branches = [0; 2];
    for place in PLACES {
        let current = belief / place % 4;
        if current != 0 {
            let (answer, next) = probe[current - 1];
            branches[usize::from(answer)] += (next + 1) * place;
        }
    }
    branches
}

fn identification_depth(table: ProbeTable) -> Option<usize> {
    let mut wins = 0_u64;
    let mut required = [[0_u64; 2]; BELIEFS];
    for (belief, needs) in required.iter_mut().enumerate() {
        let candidates = PLACES
            .into_iter()
            .filter(|&place| belief / place % 4 != 0)
            .count();
        if candidates <= 1 {
            wins |= 1 << belief;
        } else {
            *needs = table.map(|probe| {
                let [no, yes] = branch_beliefs(probe, belief);
                (1 << no) | (1 << yes)
            });
        }
    }

    let all_starts = PLACES[0] + 2 * PLACES[1] + 3 * PLACES[2];
    for depth in 1..BELIEFS {
        let mut next_wins = wins;
        for (belief, needs) in required.iter().enumerate() {
            if needs.iter().any(|&branches| wins & branches == branches) {
                next_wins |= 1 << belief;
            }
        }
        if next_wins & (1 << all_starts) != 0 {
            return Some(depth);
        }
        if next_wins == wins {
            return None;
        }
        wins = next_wins;
    }
    unreachable!("strict growth from nonempty terminal beliefs must stabilize");
}

#[test]
fn all_probe_tables_match_the_partial_belief_fixed_point() {
    let mut max_depth = 0;
    for machine in 0..6_usize.pow(6) {
        let mut encoded = machine;
        let table = std::array::from_fn(|_| {
            std::array::from_fn(|_| {
                let cell = encoded % 6;
                encoded /= 6;
                (cell % 2 == 1, cell / 2)
            })
        });
        let depth = identification_depth(table);
        let expected = ProbeAssessment {
            fresh_identifies: fresh_signatures(table),
            single_identifies: depth.is_some(),
        };
        assert_eq!(assess_probes(typed_model(table)), expected, "{table:?}");
        max_depth = max_depth.max(depth.unwrap_or(0));
    }
    assert_eq!(max_depth, 3);
}

#[test]
fn a_reset_defeats_single_identification_until_one_successor_changes() {
    let mut repaired = RESET;
    repaired[0][B].1 = B;
    for (table, depth) in [(RESET, None), (repaired, Some(2))] {
        assert_eq!(identification_depth(table), depth);
        assert_eq!(
            assess_probes(typed_model(table)),
            ProbeAssessment {
                fresh_identifies: true,
                single_identifies: depth.is_some(),
            }
        );
    }
}

#[test]
fn changed_state_can_reveal_originals_with_equal_fresh_signatures() {
    let table = [
        [(true, A), (false, B), (false, A)],
        [(false, A), (false, A), (false, A)],
    ];
    assert_eq!(identification_depth(table), Some(2));
    assert_eq!(
        assess_probes(typed_model(table)),
        ProbeAssessment {
            fresh_identifies: false,
            single_identifies: true,
        }
    );
}

#[test]
fn answers_separate_before_equal_successors_merge() {
    let probe = typed_model(RESET).first;
    let empty = PairWins {
        ab: false,
        ac: false,
        bc: false,
    };
    assert!(probe_resolves_pair(probe, empty, ProbeState::A, ProbeState::B));
    let all = PairWins {
        ab: true,
        ac: true,
        bc: true,
    };
    assert!(!probe_resolves_pair(probe, all, ProbeState::B, ProbeState::C));
}

#[test]
fn a_constant_probe_can_prepare_the_final_split() {
    let table = [
        [(false, C), (true, A), (false, A)],
        [(false, B), (false, A), (false, A)],
    ];
    assert_eq!(identification_depth(table), Some(3));
    assert_eq!(
        assess_probes(typed_model(table)),
        ProbeAssessment {
            fresh_identifies: false,
            single_identifies: true,
        }
    );
}
