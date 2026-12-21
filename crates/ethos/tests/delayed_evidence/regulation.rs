use super::*;

type RankedBelief = (u16, u8);
type ClosedEdge = (RankedBelief, i8, OracleReport, RankedBelief);

#[derive(Debug, PartialEq, Eq)]
struct ClosedGraph {
    beliefs: BTreeSet<RankedBelief>,
    edges: BTreeSet<ClosedEdge>,
}

fn oracle_choice(belief: &OracleBelief) -> Option<(bool, i8)> {
    let currents: BTreeSet<_> = belief.iter().map(|&(_, current)| current).collect();
    match currents.len() {
        0 => None,
        1 => Some((true, -*currents.first().unwrap())),
        _ => Some((false, 0)),
    }
}

fn oracle_closed_graph(model: Model) -> ClosedGraph {
    let relation = oracle_relation(model);
    let initial: Vec<_> = LEANS.into_iter().map(|old| {
        (oracle_mask(&LEANS.into_iter().map(|current| (old, current)).collect()), 1)
    }).collect();
    let mut graph = ClosedGraph { beliefs: initial.iter().copied().collect(), edges: BTreeSet::new() };
    let mut pending: VecDeque<_> = initial.into_iter().collect();
    while let Some(node) = pending.pop_front() {
        let belief = oracle_belief(node.0);
        let (certified, applied) = oracle_choice(&belief).unwrap();
        assert_eq!(certified, node.1 == 0);
        for (observation, full) in oracle_image(&relation, &belief, applied) {
            let projected: OracleBelief = relation.iter().filter(|edge| {
                edge.applied == applied && belief.contains(&edge.source)
                    && edge.report.1 == observation.1 && edge.report.2 == observation.2
            }).map(|edge| edge.target).collect();
            assert_eq!(full, projected);
            let next = (oracle_mask(&projected), 0);
            graph.edges.insert((node, applied, observation, next));
            if graph.beliefs.insert(next) {
                pending.push_back(next);
            }
        }
    }
    graph
}

fn actual_closed_graph(model: Model, row: Τριάς) -> ClosedGraph {
    let initial: Vec<_> = LEANS.into_iter().map(|value| (initial(model, row, lean(value)), 1)).collect();
    let mut graph = ClosedGraph {
        beliefs: initial.iter().map(|(session, rank)| (actual_mask(session.belief), *rank)).collect(),
        edges: BTreeSet::new(),
    };
    let mut pending: VecDeque<_> = initial.into_iter().collect();
    while let Some((session, rank)) = pending.pop_front() {
        let node = (actual_mask(session.belief), rank);
        let choice = regulate(session).expect("reachable history must admit an activity");
        let applied = regulation_pull(choice);
        if rank == 1 {
            assert_eq!(choice, Regulation::Prepare);
            assert_eq!(applied, None);
        } else {
            assert!(matches!(choice, Regulation::Apply(_)));
            assert_eq!(query(session, applied), Assessment::Established);
            for (_, current) in oracle_belief(node.0) {
                assert_eq!(
                    realize(row, lean(current), applied),
                    row.κατὰ_κατάστασιν(Μέσον)
                );
            }
        }
        let mut stages = BTreeSet::new();
        for observation in reports() {
            let completed = report(row, observation);
            let full = consume(session, applied, completed);
            if !nonempty(full.belief) {
                continue;
            }
            let projected = consume_sample(session, applied, forget_output(completed));
            assert_eq!(projected.model, model);
            assert_eq!(projected.row, row);
            assert_eq!(projected.belief, full.belief);
            assert!(nonempty(projected.belief));
            assert!(matches!(regulate(projected), Some(Regulation::Apply(_))));
            if rank == 0 {
                assert_eq!(observation.0, 0);
            }
            stages.insert(observation.1);
            let next = (actual_mask(projected.belief), 0);
            graph.edges.insert((
                node,
                number(applied.map_or(Μέσον, Ἕλξις::κατάστασις)),
                observation,
                next,
            ));
            if graph.beliefs.insert(next) {
                pending.push_back((projected, 0));
            }
        }
        assert_eq!(stages, BTreeSet::from([0, 1]));
    }
    graph
}

#[test]
fn every_concrete_transition_matches_the_independent_relation() {
    let rows = rows();
    let observations = reports();
    let mut compared = 0;
    for model in MODELS {
        let relation: BTreeSet<_> = oracle_relation(model).into_iter().collect();
        for source_old in LEANS {
            for source_current in LEANS {
                for target_old in LEANS {
                    for target_current in LEANS {
                        for applied in LEANS {
                            for &observation in &observations {
                                let expected = relation.contains(&OracleEdge {
                                    source: (source_old, source_current), applied,
                                    target: (target_old, target_current), report: observation,
                                });
                                for &row in &rows {
                                    assert_eq!(transition(model, row,
                                        State { old: lean(source_old), current: lean(source_current) },
                                        State { old: lean(target_old), current: lean(target_current) },
                                        pull(applied), report(row, observation)), expected,
                                        "{model:?} {row:?} source=({source_old},{source_current}) target=({target_old},{target_current}) applied={applied} report={observation:?}");
                                    compared += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(compared, 118_098);
}

#[test]
fn regulation_requires_admission_and_certifies_exactly_singleton_current_projections() {
    let mut compared = 0;
    for mask in 0..512 {
        let expected = oracle_choice(&oracle_belief(mask));
        for model in MODELS {
            for row in rows() {
                let session = Session { model, row, belief: belief_from_mask(mask) };
                let choice = regulate(session);
                match expected {
                    None => assert_eq!(choice, None),
                    Some((true, applied)) => {
                        let expected = Regulation::Apply(pull(applied));
                        assert_eq!(choice, Some(expected));
                        assert_eq!(regulation_pull(expected), pull(applied));
                        for candidate in LEANS {
                            assert_eq!(query(session, pull(candidate)) == Assessment::Established,
                                candidate == applied);
                        }
                    }
                    Some((false, applied)) => {
                        assert_eq!(choice, Some(Regulation::Prepare));
                        assert_eq!(applied, 0);
                        assert_eq!(regulation_pull(Regulation::Prepare), None);
                        for candidate in LEANS {
                            assert!(matches!(query(session, pull(candidate)), Assessment::AdmittedRefutation(_)));
                        }
                    }
                }
                compared += 1;
            }
        }
    }
    assert_eq!(compared, 13_824);
}

#[test]
fn positive_closed_loops_reach_rank_zero_after_one_actual_preparation_at_every_label_and_stage() {
    for (model, beliefs, edges) in [(Model::Frozen, 6, 24), (Model::Assimilation, 8, 28)] {
        let expected = oracle_closed_graph(model);
        assert_eq!(expected.beliefs.len(), beliefs);
        assert_eq!(expected.edges.len(), edges);
        assert_eq!(expected.beliefs.iter().filter(|node| node.1 == 1).count(), 3);
        assert_eq!(expected.edges.iter().filter(|edge| edge.0.1 == 1).count(), 18);
        for old in LEANS {
            let start = (oracle_mask(&LEANS.into_iter().map(|current| (old, current)).collect()), 1);
            for current in LEANS {
                for stage in [0, 1] {
                    assert!(expected.edges.iter().any(|edge| {
                        edge.0 == start && edge.1 == 0 && edge.2 == (current, stage, current)
                            && edge.3.1 == 0
                    }));
                }
            }
        }
        for row in rows() {
            assert_eq!(actual_closed_graph(model, row), expected, "{model:?} {row:?}");
        }
    }
}

#[test]
fn compensated_frozen_output_and_assimilated_latent_mean_remain_distinct() {
    for row in rows() {
        for current in [-1, 1] {
            let sample = Sample {
                stage: Stage::OneBack,
                lean: lean(current),
            };
            let frozen = consume_sample(initial(Model::Frozen, row, Μέσον), None, sample);
            let assimilated =
                consume_sample(initial(Model::Assimilation, row, Μέσον), None, sample);
            for session in [frozen, assimilated] {
                assert_eq!(regulate(session), Some(Regulation::Apply(pull(-current))));
            }
            for stage in [0, 1] {
                let choice = regulate(frozen).unwrap();
                let frozen_report = report(row, (0, stage, current));
                let still_frozen = consume_sample(
                    frozen,
                    regulation_pull(choice),
                    forget_output(frozen_report),
                );
                assert_eq!(
                    oracle_belief(actual_mask(still_frozen.belief)),
                    BTreeSet::from([(current, current)])
                );
                assert_eq!(regulate(still_frozen), Some(choice));
                assert_eq!(
                    realize(row, lean(current), regulation_pull(choice)),
                    row.κατὰ_κατάστασιν(Μέσον)
                );
                assert_ne!(
                    realize(row, lean(current), None),
                    row.κατὰ_κατάστασιν(Μέσον)
                );

                let choice = regulate(assimilated).unwrap();
                let assimilated_report =
                    report(row, (0, stage, if stage == 0 { 0 } else { current }));
                let now_mean = consume_sample(
                    assimilated,
                    regulation_pull(choice),
                    forget_output(assimilated_report),
                );
                assert_eq!(
                    oracle_belief(actual_mask(now_mean.belief)),
                    BTreeSet::from([(current, 0)])
                );
                assert_eq!(regulate(now_mean), Some(Regulation::Apply(None)));
                let remains_mean = consume_sample(
                    now_mean,
                    None,
                    Sample {
                        stage: sample.stage,
                        lean: Μέσον,
                    },
                );
                assert_eq!(
                    oracle_belief(actual_mask(remains_mean.belief)),
                    BTreeSet::from([(0, 0)])
                );
                assert_eq!(regulate(remains_mean), Some(Regulation::Apply(None)));
            }
        }
    }
}

#[test]
fn a_certified_middle_output_can_leave_every_disturbed_latent_lean_possible() {
    for row in rows() {
        let session = consume(
            initial(Model::Disturbed, row, Μέσον),
            None,
            report(row, (0, 0, 1)),
        );
        assert_eq!(
            oracle_belief(actual_mask(session.belief)),
            BTreeSet::from([(0, 1)])
        );
        let choice = regulate(session).unwrap();
        assert_eq!(choice, Regulation::Apply(pull(-1)));
        let completed = report(row, (0, 1, 1));
        let applied = regulation_pull(choice);
        for current in LEANS {
            let target = State {
                old: Ὑπερβολή,
                current: lean(current),
            };
            assert!(transition(
                Model::Disturbed,
                row,
                State {
                    old: Μέσον,
                    current: Ὑπερβολή
                },
                target,
                applied,
                completed
            ));
        }
        let next = consume(session, applied, completed);
        assert_eq!(
            oracle_belief(actual_mask(next.belief)),
            BTreeSet::from([(1, -1), (1, 0), (1, 1)])
        );
        assert_eq!(regulate(next), Some(Regulation::Prepare));
        for candidate in LEANS {
            assert!(matches!(
                query(next, pull(candidate)),
                Assessment::AdmittedRefutation(_)
            ));
        }
    }
}

#[test]
fn mean_latent_states_can_accompany_a_nonmiddle_completed_output() {
    for row in rows() {
        let source = State {
            old: Μέσον,
            current: Μέσον,
        };
        let target = State {
            old: Μέσον,
            current: Μέσον,
        };
        for applied in [-1, 1] {
            let completed = report(row, (applied, 0, 0));
            assert_ne!(completed.output, row.κατὰ_κατάστασιν(Μέσον));
            for model in [Model::Frozen, Model::Disturbed] {
                assert!(transition(model, row, source, target, pull(applied), completed));
            }
        }
    }
}
