use super::*;

type OracleSample = (u8, i8);
type BeliefPair = (u16, u16);
type PairedEdge = (BeliefPair, i8, OracleReport, BeliefPair);

#[derive(Debug, PartialEq, Eq)]
struct PairedGraph {
    pairs: BTreeSet<BeliefPair>,
    edges: BTreeSet<PairedEdge>,
}

fn sample((stage, value): OracleSample) -> Sample {
    Sample {
        stage: if stage == 0 { Stage::Now } else { Stage::OneBack },
        lean: lean(value),
    }
}

fn samples() -> Vec<OracleSample> {
    let mut result = Vec::new();
    for stage in [0, 1] {
        for value in LEANS {
            result.push((stage, value));
        }
    }
    result
}

fn oracle_sample_image(
    relation: &[OracleEdge],
    belief: &OracleBelief,
    applied: i8,
) -> BTreeMap<OracleSample, OracleBelief> {
    let mut images: BTreeMap<OracleSample, OracleBelief> = BTreeMap::new();
    for edge in relation {
        if edge.applied == applied && belief.contains(&edge.source) {
            images.entry((edge.report.1, edge.report.2)).or_default().insert(edge.target);
        }
    }
    images
}

fn initial_pairs(model: Model, row: Τριάς) -> Vec<(Session, Session)> {
    LEANS.into_iter().map(|value| {
        let session = initial(model, row, lean(value));
        (session, session)
    }).collect()
}

fn oracle_paired_graph(model: Model) -> PairedGraph {
    let relation = oracle_relation(model);
    let initial: Vec<_> = LEANS.into_iter().map(|old| {
        let mask = oracle_mask(&LEANS.into_iter().map(|current| (old, current)).collect());
        (mask, mask)
    }).collect();
    let mut graph = PairedGraph { pairs: initial.iter().copied().collect(), edges: BTreeSet::new() };
    let mut pending: VecDeque<_> = initial.into_iter().collect();
    while let Some(pair) = pending.pop_front() {
        for applied in LEANS {
            let rich_images = oracle_image(&relation, &oracle_belief(pair.0), applied);
            let coarse_images = oracle_sample_image(&relation, &oracle_belief(pair.1), applied);
            for (observation, next_rich) in rich_images {
                let next_coarse = coarse_images.get(&(observation.1, observation.2)).unwrap();
                let next_pair = (oracle_mask(&next_rich), oracle_mask(next_coarse));
                graph.edges.insert((pair, applied, observation, next_pair));
                if graph.pairs.insert(next_pair) {
                    pending.push_back(next_pair);
                }
            }
        }
    }
    graph
}

fn assessment_class(assessment: Assessment) -> u8 {
    match assessment {
        Assessment::Established => 0,
        Assessment::AdmittedRefutation(_) => 1,
        Assessment::InconsistentHistory => 2,
    }
}

fn check_compatible_pair(rich: Session, coarse: Session) {
    assert_eq!(rich.model, coarse.model);
    assert_eq!(rich.row, coarse.row);
    let rich_mask = actual_mask(rich.belief);
    let coarse_mask = actual_mask(coarse.belief);
    assert_ne!(rich_mask, 0);
    assert_eq!(rich_mask & coarse_mask, rich_mask);
    for current in LEANS {
        assert_eq!(current_possible(rich.belief, lean(current)),
            current_possible(coarse.belief, lean(current)));
    }
    for applied in LEANS {
        assert_eq!(assessment_class(query(rich, pull(applied))),
            assessment_class(query(coarse, pull(applied))));
    }
}

fn actual_paired_graph(model: Model, row: Τριάς) -> PairedGraph {
    let initial = initial_pairs(model, row);
    let mut graph = PairedGraph {
        pairs: initial.iter().map(|(rich, coarse)| {
            (actual_mask(rich.belief), actual_mask(coarse.belief))
        }).collect(),
        edges: BTreeSet::new(),
    };
    let mut pending: VecDeque<_> = initial.into_iter().collect();
    while let Some((rich, coarse)) = pending.pop_front() {
        check_compatible_pair(rich, coarse);
        let pair = (actual_mask(rich.belief), actual_mask(coarse.belief));
        for applied in LEANS {
            for observation in reports() {
                let rich_report = report(row, observation);
                let next_rich = consume(rich, pull(applied), rich_report);
                if !nonempty(next_rich.belief) {
                    continue;
                }
                let next_coarse = consume_sample(coarse, pull(applied), forget_output(rich_report));
                check_compatible_pair(next_rich, next_coarse);
                let next_pair = (actual_mask(next_rich.belief), actual_mask(next_coarse.belief));
                graph.edges.insert((pair, applied, observation, next_pair));
                if graph.pairs.insert(next_pair) {
                    pending.push_back((next_rich, next_coarse));
                }
            }
        }
    }
    graph
}

#[test]
fn sample_filter_matches_every_output_erased_integer_relation_image() {
    let empty = OracleBelief::new();
    let rows = rows();
    for model in MODELS {
        let relation = oracle_relation(model);
        for mask in 0..512 {
            let belief = belief_from_mask(mask);
            let expected = oracle_belief(mask);
            for applied in LEANS {
                let images = oracle_sample_image(&relation, &expected, applied);
                for observation in samples() {
                    let expected_mask = oracle_mask(images.get(&observation).unwrap_or(&empty));
                    for &row in &rows {
                        let session = Session { model, row, belief };
                        let next = consume_sample(session, pull(applied), sample(observation));
                        assert_eq!(next.model, model);
                        assert_eq!(next.row, row);
                        assert_eq!(actual_mask(next.belief), expected_mask,
                            "{model:?} {row:?} mask={mask} applied={applied} sample={observation:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn paired_reachability_preserves_current_marginals_and_query_classes() {
    for (model, expected_pairs, expected_edges, expected_unequal_joints) in [
        (Model::Frozen, 6, 72, 0),
        (Model::Assimilation, 12, 102, 0),
        (Model::Disturbed, 41, 490, 21),
    ] {
        let expected = oracle_paired_graph(model);
        assert_eq!(expected.pairs.len(), expected_pairs);
        assert_eq!(expected.edges.len(), expected_edges);
        assert_eq!(expected.pairs.iter().filter(|(rich, coarse)| rich != coarse).count(),
            expected_unequal_joints);
        for row in rows() {
            assert_eq!(actual_paired_graph(model, row), expected, "{model:?} {row:?}");
        }
    }
}

#[test]
fn compatible_disturbed_history_can_have_unequal_joint_beliefs() {
    for row in rows() {
        let start = initial(Model::Disturbed, row, Μέσον);
        let observation = report(row, (0, 0, 0));
        let rich = consume(start, None, observation);
        let coarse = consume_sample(start, None, forget_output(observation));
        assert_eq!(oracle_belief(actual_mask(rich.belief)), BTreeSet::from([(0, 0)]));
        assert_eq!(oracle_belief(actual_mask(coarse.belief)),
            BTreeSet::from([(-1, 0), (0, 0), (1, 0)]));
        check_compatible_pair(rich, coarse);
    }
}

#[test]
fn equal_query_class_does_not_require_equal_returned_refutation() {
    for row in rows() {
        let start = initial(Model::Disturbed, row, Μέσον);
        let observation = report(row, (0, 0, 0));
        let rich = consume(start, None, observation);
        let coarse = consume_sample(start, None, forget_output(observation));
        let rich_witness = State {
            old: Μέσον,
            current: Μέσον,
        };
        let coarse_witness = State {
            old: Ἔλλειψις,
            current: Μέσον,
        };
        assert_eq!(
            query(rich, pull(-1)),
            Assessment::AdmittedRefutation(rich_witness)
        );
        assert_eq!(
            query(coarse, pull(-1)),
            Assessment::AdmittedRefutation(coarse_witness)
        );
        assert!(contains(rich.belief, rich_witness));
        assert!(contains(coarse.belief, coarse_witness));
        assert!(!contains(rich.belief, coarse_witness));
    }
}

#[test]
fn erasing_output_can_mask_a_contradictory_rich_record_at_either_stage() {
    for model in MODELS {
        for row in rows() {
            let start = initial(model, row, Μέσον);
            let prefix = report(row, (0, 0, 0));
            let rich = consume(start, None, prefix);
            let coarse = consume_sample(start, None, forget_output(prefix));
            for stage in [0, 1] {
                let contradictory = report(row, (1, stage, 0));
                let next_rich = consume(rich, None, contradictory);
                let next_coarse = consume_sample(coarse, None, forget_output(contradictory));
                assert_eq!(actual_mask(next_rich.belief), 0);
                assert!(nonempty(next_coarse.belief));
                for applied in LEANS {
                    assert_eq!(query(next_rich, pull(applied)), Assessment::InconsistentHistory);
                    assert_ne!(query(next_coarse, pull(applied)), Assessment::InconsistentHistory);
                }
            }
        }
    }
}

#[test]
fn sample_filter_uses_the_applied_input_and_empty_relation_stays_canonical() {
    for row in rows() {
        let session = initial(Model::Assimilation, row, Μέσον);
        let observation = sample((1, 1));
        let issued_pull = pull(-1);
        let applied_pull = None;
        let actual = consume_sample(session, applied_pull, observation);
        let issued = consume_sample(session, issued_pull, observation);
        assert_eq!(oracle_belief(actual_mask(actual.belief)), BTreeSet::from([(1, 1)]));
        assert_eq!(oracle_belief(actual_mask(issued.belief)), BTreeSet::from([(1, 0)]));
        for model in MODELS {
            let empty = Session { model, row, belief: belief_from_mask(0) };
            for applied in LEANS {
                for observation in samples() {
                    assert_eq!(consume_sample(empty, pull(applied), sample(observation)), empty);
                }
            }
        }
    }
}
