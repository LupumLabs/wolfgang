use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::*;

type OracleState = (i8, i8);
type OracleReport = (i8, u8, i8);
type OracleBelief = BTreeSet<OracleState>;
type GraphEdge = (u16, i8, OracleReport, u16);

const LEANS: [i8; 3] = [-1, 0, 1];
const MODELS: [Model; 3] = [Model::Frozen, Model::Assimilation, Model::Disturbed];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct OracleEdge {
    source: OracleState,
    applied: i8,
    target: OracleState,
    report: OracleReport,
}

#[derive(Debug, PartialEq, Eq)]
struct Graph {
    beliefs: BTreeSet<u16>,
    edges: BTreeSet<GraphEdge>,
}

fn lean(value: i8) -> ἨθικὴΚατάστασις {
    match value {
        -1 => Ἔλλειψις,
        0 => Μέσον,
        1 => Ὑπερβολή,
        _ => panic!("outside the declared ternary experiment"),
    }
}

fn number(value: ἨθικὴΚατάστασις) -> i8 {
    match value {
        Ἔλλειψις => -1,
        Μέσον => 0,
        Ὑπερβολή => 1,
    }
}

fn pull(value: i8) -> Option<Ἕλξις> {
    match value {
        -1 => Some(Ἕλξις::ΠρὸςἜλλειψιν),
        0 => None,
        1 => Some(Ἕλξις::ΠρὸςὙπερβολήν),
        _ => panic!("outside the declared ternary experiment"),
    }
}

fn rows() -> Vec<Τριάς> {
    ethos::ἦθος::ΠΑΣΑΙ_ΑΙ_ΑΡΕΤΑΙ.into_iter().filter_map(|row| row.τριάς()).collect()
}

fn report(row: Τριάς, (output, stage, value): OracleReport) -> Report {
    Report {
        output: row.κατὰ_κατάστασιν(lean(output)),
        stage: if stage == 0 { Stage::Now } else { Stage::OneBack },
        lean: lean(value),
    }
}

fn reports() -> Vec<OracleReport> {
    let mut result = Vec::new();
    for output in LEANS {
        for stage in [0, 1] {
            for value in LEANS {
                result.push((output, stage, value));
            }
        }
    }
    result
}

fn oracle_relation(model: Model) -> Vec<OracleEdge> {
    let mut result = Vec::new();
    for old in LEANS {
        for current in LEANS {
            for applied in LEANS {
                let output = (current + applied).clamp(-1, 1);
                let disturbances: &[i8] = if model == Model::Disturbed { &LEANS } else { &[0] };
                for &disturbance in disturbances {
                    let next = match model {
                        Model::Frozen => current,
                        Model::Assimilation => output,
                        Model::Disturbed => (output + disturbance).clamp(-1, 1),
                    };
                    for stage in [0, 1] {
                        result.push(OracleEdge {
                            source: (old, current),
                            applied,
                            target: (current, next),
                            report: (output, stage, if stage == 0 { next } else { current }),
                        });
                    }
                }
            }
        }
    }
    result
}

fn oracle_image(
    relation: &[OracleEdge],
    belief: &OracleBelief,
    applied: i8,
) -> BTreeMap<OracleReport, OracleBelief> {
    let mut images: BTreeMap<OracleReport, OracleBelief> = BTreeMap::new();
    for edge in relation {
        if edge.applied == applied && belief.contains(&edge.source) {
            images.entry(edge.report).or_default().insert(edge.target);
        }
    }
    images
}

fn belief_from_mask(mask: u16) -> Belief {
    let row = |offset: u32| LeanSet {
        deficiency: mask & (1_u16 << offset) != 0,
        mean: mask & (1_u16 << (offset + 1)) != 0,
        excess: mask & (1_u16 << (offset + 2)) != 0,
    };
    Belief { old_deficiency: row(0), old_mean: row(3), old_excess: row(6) }
}

fn oracle_belief(mask: u16) -> OracleBelief {
    let mut result = OracleBelief::new();
    for (old_index, old) in LEANS.into_iter().enumerate() {
        for (current_index, current) in LEANS.into_iter().enumerate() {
            if mask & (1 << (old_index * 3 + current_index)) != 0 {
                result.insert((old, current));
            }
        }
    }
    result
}

fn oracle_mask(belief: &OracleBelief) -> u16 {
    let mut mask = 0;
    for (old_index, old) in LEANS.into_iter().enumerate() {
        for (current_index, current) in LEANS.into_iter().enumerate() {
            if belief.contains(&(old, current)) {
                mask |= 1 << (old_index * 3 + current_index);
            }
        }
    }
    mask
}

fn actual_mask(belief: Belief) -> u16 {
    let mut mask = 0;
    for (old_index, old) in LEANS.into_iter().enumerate() {
        for (current_index, current) in LEANS.into_iter().enumerate() {
            if contains(belief, State { old: lean(old), current: lean(current) }) {
                mask |= 1 << (old_index * 3 + current_index);
            }
        }
    }
    mask
}

fn oracle_graph(model: Model) -> Graph {
    let relation = oracle_relation(model);
    let initial: Vec<_> = LEANS.into_iter().map(|old| {
        oracle_mask(&LEANS.into_iter().map(|current| (old, current)).collect())
    }).collect();
    let mut graph = Graph { beliefs: initial.iter().copied().collect(), edges: BTreeSet::new() };
    let mut pending: VecDeque<_> = initial.into_iter().collect();
    while let Some(mask) = pending.pop_front() {
        for applied in LEANS {
            for (observation, next) in oracle_image(&relation, &oracle_belief(mask), applied) {
                let next_mask = oracle_mask(&next);
                graph.edges.insert((mask, applied, observation, next_mask));
                if graph.beliefs.insert(next_mask) {
                    pending.push_back(next_mask);
                }
            }
        }
    }
    graph
}

fn actual_graph(model: Model, row: Τριάς) -> Graph {
    let initial: Vec<_> = LEANS.into_iter().map(|sample| initial(model, row, lean(sample))).collect();
    let mut graph = Graph {
        beliefs: initial.iter().map(|session| actual_mask(session.belief)).collect(),
        edges: BTreeSet::new(),
    };
    let mut pending: VecDeque<_> = initial.into_iter().collect();
    while let Some(session) = pending.pop_front() {
        let mask = actual_mask(session.belief);
        for applied in LEANS {
            for observation in reports() {
                let next = consume(session, pull(applied), report(row, observation));
                let next_mask = actual_mask(next.belief);
                if next_mask == 0 {
                    continue;
                }
                graph.edges.insert((mask, applied, observation, next_mask));
                if graph.beliefs.insert(next_mask) {
                    pending.push_back(next);
                }
            }
        }
    }
    graph
}

#[test]
fn matrix_membership_and_lookup_cover_all_512_relations() {
    for mask in 0..512 {
        let belief = belief_from_mask(mask);
        let expected = oracle_belief(mask);
        assert_eq!(actual_mask(belief), mask);
        assert_eq!(nonempty(belief), mask != 0);
        for current in LEANS {
            let present = expected.iter().any(|&(_, value)| value == current);
            assert_eq!(current_possible(belief, lean(current)), present);
            let selected = witness(belief, lean(current));
            assert_eq!(selected.is_some(), present);
            if let Some(state) = selected {
                assert_eq!(number(state.current), current);
                assert!(expected.contains(&(number(state.old), number(state.current))));
            }
        }
    }
}

#[test]
fn actual_catalogue_realization_matches_integer_composition_for_every_triad() {
    let rows = rows();
    assert_eq!(rows.len(), 9);
    for row in rows {
        for current in LEANS {
            for applied in LEANS {
                assert_eq!(realize(row, lean(current), pull(applied)),
                    row.κατὰ_κατάστασιν(lean((current + applied).clamp(-1, 1))));
            }
        }
    }
}

#[test]
fn exact_filter_matches_every_integer_relation_image() {
    let empty = OracleBelief::new();
    for model in MODELS {
        let relation = oracle_relation(model);
        for mask in 0..512 {
            let belief = belief_from_mask(mask);
            let expected = oracle_belief(mask);
            for applied in LEANS {
                let images = oracle_image(&relation, &expected, applied);
                for observation in reports() {
                    let expected_mask = oracle_mask(images.get(&observation).unwrap_or(&empty));
                    for row in rows() {
                        let session = Session { model, row, belief };
                        let next = consume(session, pull(applied), report(row, observation));
                        assert_eq!(next.model, model);
                        assert_eq!(next.row, row);
                        assert_eq!(actual_mask(next.belief), expected_mask,
                            "{model:?} {row:?} mask={mask} applied={applied} report={observation:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn robust_query_is_nonempty_universal_and_refutations_are_admitted() {
    for mask in 0..512 {
        let expected = oracle_belief(mask);
        for applied in LEANS {
            let established = !expected.is_empty()
                && expected.iter().all(|&(_, current)| (current + applied).clamp(-1, 1) == 0);
            for model in MODELS {
                for row in rows() {
                    let result = query(Session { model, row, belief: belief_from_mask(mask) }, pull(applied));
                    assert_eq!(result == Assessment::Established, established);
                    match result {
                        Assessment::Established => assert!(mask != 0),
                        Assessment::InconsistentHistory => assert_eq!(mask, 0),
                        Assessment::AdmittedRefutation(state) => {
                            assert!(expected.contains(&(number(state.old), number(state.current))));
                            assert_ne!((number(state.current) + applied).clamp(-1, 1), 0);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn independent_reachability_matches_all_three_declared_models() {
    for (model, expected_raw, expected_unique, expected_beliefs, expected_edges) in [
        (Model::Frozen, 54, 54, 6, 72),
        (Model::Assimilation, 54, 54, 12, 102),
        (Model::Disturbed, 162, 126, 20, 280),
    ] {
        let raw = oracle_relation(model);
        assert_eq!(raw.len(), expected_raw);
        assert_eq!(raw.into_iter().collect::<BTreeSet<_>>().len(), expected_unique);
        let expected = oracle_graph(model);
        assert_eq!(expected.beliefs.len(), expected_beliefs);
        assert_eq!(expected.edges.len(), expected_edges);
        for row in rows() {
            assert_eq!(actual_graph(model, row), expected, "{model:?} {row:?}");
        }
    }
}

#[test]
fn old_sample_and_current_sample_keep_their_different_relational_meanings() {
    let row = Τριάς::Ἀνδρεία;
    let applied = Some(Ἕλξις::ΠρὸςἜλλειψιν);
    let one_back = report(row, (0, 1, 1));
    let frozen = consume(initial(Model::Frozen, row, Ἔλλειψις), applied, one_back);
    let assimilated = consume(initial(Model::Assimilation, row, Ἔλλειψις), applied, one_back);
    let disturbed = consume(initial(Model::Disturbed, row, Ἔλλειψις), applied, one_back);
    assert_eq!(oracle_belief(actual_mask(frozen.belief)), BTreeSet::from([(1, 1)]));
    assert_eq!(oracle_belief(actual_mask(assimilated.belief)), BTreeSet::from([(1, 0)]));
    assert_eq!(oracle_belief(actual_mask(disturbed.belief)), BTreeSet::from([(1, -1), (1, 0), (1, 1)]));
    let now = consume(initial(Model::Disturbed, row, Ἔλλειψις), applied, report(row, (0, 0, 0)));
    assert_eq!(oracle_belief(actual_mask(now.belief)), BTreeSet::from([(1, 0)]));
    assert_eq!(query(assimilated, None), Assessment::Established);
    assert!(matches!(query(disturbed, applied), Assessment::AdmittedRefutation(_)));
}

#[test]
fn completed_output_is_consumed_and_the_applied_pull_is_the_input() {
    let row = Τριάς::Ἀνδρεία;
    let session = initial(Model::Disturbed, row, Μέσον);
    for output in LEANS {
        let next = consume(session, None, report(row, (output, 0, 0)));
        assert_eq!(oracle_belief(actual_mask(next.belief)), BTreeSet::from([(output, 0)]));
    }
    let issued_pull = Some(Ἕλξις::ΠρὸςἜλλειψιν);
    let accepted_pull = issued_pull;
    let applied_pull = None;
    let session = initial(Model::Frozen, row, Μέσον);
    let observation = report(row, (1, 1, 1));
    let completed = consume(session, applied_pull, observation);
    assert_eq!(oracle_belief(actual_mask(completed.belief)), BTreeSet::from([(1, 1)]));
    assert_eq!(query(completed, issued_pull), Assessment::Established);
    assert!(matches!(query(completed, applied_pull), Assessment::AdmittedRefutation(_)));
    assert!(!nonempty(consume(session, accepted_pull, observation).belief));
}

#[test]
fn inconsistent_consumed_history_is_distinct_absorbing_and_bound_to_its_row_and_model() {
    for model in MODELS {
        for row in rows() {
            let session = consume(
                initial(model, row, Μέσον),
                None,
                Report {
                    output: ἨθικὸνΦάσμα::Δικαιοσύνη,
                    stage: Stage::OneBack,
                    lean: Μέσον,
                },
            );
            assert_eq!(actual_mask(session.belief), 0);
            for applied in LEANS {
                assert_eq!(
                    query(session, pull(applied)),
                    Assessment::InconsistentHistory
                );
                for observation in reports() {
                    let next = consume(session, pull(applied), report(row, observation));
                    assert_eq!(next, session);
                }
            }
        }
    }
}

#[path = "samples.rs"]
mod samples;

#[path = "regulation.rs"]
mod regulation;

#[path = "family.rs"]
mod family;
