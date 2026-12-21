use super::*;

type FamilyMask = (u16, u16, u16);
type OracleSample = (u8, i8);

fn coarse_sample((stage, value): OracleSample) -> Sample {
    Sample {
        stage: if stage == 0 {
            Stage::Now
        } else {
            Stage::OneBack
        },
        lean: lean(value),
    }
}

fn coarse_samples() -> Vec<OracleSample> {
    let mut result = Vec::new();
    for stage in [0, 1] {
        for value in LEANS {
            result.push((stage, value));
        }
    }
    result
}

fn family_mask(family: Family) -> FamilyMask {
    (
        actual_mask(family.frozen),
        actual_mask(family.assimilation),
        actual_mask(family.disturbed),
    )
}

fn family_from_masks((frozen, assimilation, disturbed): FamilyMask) -> Family {
    Family {
        frozen: belief_from_mask(frozen),
        assimilation: belief_from_mask(assimilation),
        disturbed: belief_from_mask(disturbed),
    }
}

fn component_mask(masks: FamilyMask, model: Model) -> u16 {
    match model {
        Model::Frozen => masks.0,
        Model::Assimilation => masks.1,
        Model::Disturbed => masks.2,
    }
}

fn full_start(row: Τριάς) -> Inquiry {
    family_initial(row, Μέσον)
}

fn restricted_start(row: Τριάς) -> Inquiry {
    let inquiry = full_start(row);
    Inquiry {
        row,
        family: Family {
            disturbed: belief_from_mask(0),
            ..inquiry.family
        },
    }
}

/// The oracle image of one component under its own relation, keyed by the
/// controller-visible observation of the chosen interface.
fn oracle_component_image(
    relation: &[OracleEdge],
    mask: u16,
    applied: i8,
    interface: Interface,
) -> BTreeMap<OracleReport, OracleBelief> {
    let images = oracle_image(relation, &oracle_belief(mask), applied);
    match interface {
        Interface::Rich => images,
        Interface::Coarse => {
            let mut erased: BTreeMap<OracleReport, OracleBelief> = BTreeMap::new();
            for ((_, stage, value), targets) in images {
                erased.entry((0, stage, value)).or_default().extend(targets);
            }
            erased
        }
    }
}

fn oracle_family_graph(start: FamilyMask, interface: Interface) -> BTreeSet<FamilyMask> {
    let relations = MODELS.map(oracle_relation);
    let mut seen = BTreeSet::from([start]);
    let mut pending = VecDeque::from([start]);
    while let Some(masks) = pending.pop_front() {
        for applied in LEANS {
            let images: Vec<_> = MODELS
                .into_iter()
                .zip(&relations)
                .map(|(model, relation)| {
                    oracle_component_image(
                        relation,
                        component_mask(masks, model),
                        applied,
                        interface,
                    )
                })
                .collect();
            let observations: BTreeSet<_> = images
                .iter()
                .flat_map(|image| image.keys().copied())
                .collect();
            for observation in observations {
                let empty = OracleBelief::new();
                let next = (
                    oracle_mask(images[0].get(&observation).unwrap_or(&empty)),
                    oracle_mask(images[1].get(&observation).unwrap_or(&empty)),
                    oracle_mask(images[2].get(&observation).unwrap_or(&empty)),
                );
                if seen.insert(next) {
                    pending.push_back(next);
                }
            }
        }
    }
    seen
}

fn actual_family_graph(start: Inquiry, interface: Interface) -> BTreeSet<FamilyMask> {
    let mut seen = BTreeSet::from([family_mask(start.family)]);
    let mut pending = VecDeque::from([start]);
    while let Some(inquiry) = pending.pop_front() {
        for applied in LEANS {
            let successors: Vec<Inquiry> = match interface {
                Interface::Rich => reports()
                    .into_iter()
                    .map(|observation| {
                        family_consume(inquiry, pull(applied), report(inquiry.row, observation))
                    })
                    .collect(),
                Interface::Coarse => coarse_samples()
                    .into_iter()
                    .map(|observation| {
                        family_consume_sample(inquiry, pull(applied), coarse_sample(observation))
                    })
                    .collect(),
            };
            for next in successors {
                assert_eq!(next.row, inquiry.row);
                if !family_nonempty(next.family) {
                    continue;
                }
                if seen.insert(family_mask(next.family)) {
                    pending.push_back(next);
                }
            }
        }
    }
    seen
}

fn oracle_current(masks: FamilyMask) -> Option<i8> {
    let mut currents = BTreeSet::new();
    for model in MODELS {
        for (_, current) in oracle_belief(component_mask(masks, model)) {
            currents.insert(current);
        }
    }
    if currents.len() == 1 {
        currents.pop_first()
    } else {
        None
    }
}

fn oracle_identification(masks: FamilyMask) -> Identification {
    let inhabited: Vec<Model> = MODELS
        .into_iter()
        .filter(|&model| component_mask(masks, model) != 0)
        .collect();
    match inhabited.as_slice() {
        [] => Identification::InconsistentHistory,
        [model] => Identification::Named(*model),
        _ => Identification::Unresolved,
    }
}

#[test]
fn family_filters_are_componentwise_exact_and_never_mix_laws() {
    let relations = MODELS.map(oracle_relation);
    let rows = rows();
    let empty = OracleBelief::new();
    for mask in 0..512_u16 {
        // Three bijections of the 512 masks, so each component meets every relation.
        let masks = (mask, (mask * 5 + 77) % 512, 511 - mask);
        let family = family_from_masks(masks);
        assert_eq!(family_mask(family), masks);
        for model in MODELS {
            assert_eq!(
                actual_mask(component(family, model)),
                component_mask(masks, model)
            );
        }
        for applied in LEANS {
            let rich: Vec<_> = MODELS
                .into_iter()
                .zip(&relations)
                .map(|(model, relation)| {
                    oracle_component_image(
                        relation,
                        component_mask(masks, model),
                        applied,
                        Interface::Rich,
                    )
                })
                .collect();
            let coarse: Vec<_> = MODELS
                .into_iter()
                .zip(&relations)
                .map(|(model, relation)| {
                    oracle_component_image(
                        relation,
                        component_mask(masks, model),
                        applied,
                        Interface::Coarse,
                    )
                })
                .collect();
            for &row in &rows {
                for observation in reports() {
                    let delivered = report(row, observation);
                    let next = family_update(row, family, pull(applied), delivered);
                    let inquiry = family_consume(Inquiry { row, family }, pull(applied), delivered);
                    assert_eq!(inquiry, Inquiry { row, family: next });
                    for (index, model) in MODELS.into_iter().enumerate() {
                        let alone = update(
                            model,
                            row,
                            component(family, model),
                            pull(applied),
                            delivered,
                        );
                        assert_eq!(component(next, model), alone);
                        assert_eq!(
                            actual_mask(alone),
                            oracle_mask(rich[index].get(&observation).unwrap_or(&empty)),
                            "{model:?} {row:?} mask={mask} applied={applied} report={observation:?}"
                        );
                    }
                }
                for observation in coarse_samples() {
                    let delivered = coarse_sample(observation);
                    let next = family_update_sample(row, family, pull(applied), delivered);
                    let inquiry =
                        family_consume_sample(Inquiry { row, family }, pull(applied), delivered);
                    assert_eq!(inquiry, Inquiry { row, family: next });
                    for (index, model) in MODELS.into_iter().enumerate() {
                        let alone = update_sample(
                            model,
                            row,
                            component(family, model),
                            pull(applied),
                            delivered,
                        );
                        assert_eq!(component(next, model), alone);
                        assert_eq!(
                            actual_mask(alone),
                            oracle_mask(
                                coarse[index]
                                    .get(&(0, observation.0, observation.1))
                                    .unwrap_or(&empty)
                            ),
                            "{model:?} {row:?} mask={mask} applied={applied} sample={observation:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn family_initial_gives_every_law_the_same_startup_relation() {
    for row in rows() {
        for sample in LEANS {
            let inquiry = family_initial(row, lean(sample));
            assert_eq!(inquiry.row, row);
            for model in MODELS {
                assert_eq!(
                    component(inquiry.family, model),
                    initial(model, row, lean(sample)).belief
                );
            }
        }
    }
}

#[test]
fn family_projections_match_the_oracle_on_every_carrier() {
    for mask in 0..512_u16 {
        for masks in [
            (mask, 0, 0),
            (0, mask, 0),
            (0, 0, mask),
            (mask, 511 - mask, (mask * 5 + 77) % 512),
        ] {
            let family = family_from_masks(masks);
            assert_eq!(family_nonempty(family), masks != (0, 0, 0));
            assert_eq!(identify(family), oracle_identification(masks));
            assert_eq!(family_current(family).map(number), oracle_current(masks));
            for current in LEANS {
                let present = MODELS.into_iter().any(|model| {
                    oracle_belief(component_mask(masks, model))
                        .iter()
                        .any(|&(_, value)| value == current)
                });
                assert_eq!(family_current_possible(family, lean(current)), present);
            }
        }
    }
}

#[test]
fn reachable_families_match_the_bundle_on_every_triad() {
    // RQ14 finite_results.json, startup p = 0: F/A rich 22, coarse 24; F/A/D rich 69, coarse 85.
    let full_start_mask = family_mask(full_start(Τριάς::Ἀνδρεία).family);
    let restricted_start_mask = family_mask(restricted_start(Τριάς::Ἀνδρεία).family);
    for (interface, start, restricted, expected) in [
        (Interface::Rich, full_start_mask, false, 69),
        (Interface::Coarse, full_start_mask, false, 85),
        (Interface::Rich, restricted_start_mask, true, 22),
        (Interface::Coarse, restricted_start_mask, true, 24),
    ] {
        let oracle = oracle_family_graph(start, interface);
        assert_eq!(oracle.len(), expected);
        for row in rows() {
            let begun = if restricted {
                restricted_start(row)
            } else {
                full_start(row)
            };
            let actual = actual_family_graph(begun, interface);
            assert_eq!(actual.len(), expected, "{row:?} restricted={restricted}");
            assert_eq!(actual, oracle, "{row:?} restricted={restricted}");
        }
    }
}

#[test]
fn disturbed_dominates_and_only_the_restricted_pair_can_be_named() {
    // Rank-zero goal sets of the bundle: regime 20 rich / 25 coarse, current lean 40 / 56.
    for row in rows() {
        for (interface, expected_disturbed, expected_current) in
            [(Interface::Rich, 20, 40), (Interface::Coarse, 25, 56)]
        {
            let mut disturbed = 0;
            let mut current = 0;
            for masks in actual_family_graph(full_start(row), interface) {
                assert_eq!(masks.0 & masks.2, masks.0);
                assert_eq!(masks.1 & masks.2, masks.1);
                let family = family_from_masks(masks);
                let identified = identify(family);
                assert_ne!(identified, Identification::Named(Model::Frozen));
                assert_ne!(identified, Identification::Named(Model::Assimilation));
                assert_ne!(identified, Identification::InconsistentHistory);
                disturbed += usize::from(identified == Identification::Named(Model::Disturbed));
                current += usize::from(family_current(family).is_some());
                assert_eq!(family_current(family).map(number), oracle_current(masks));
            }
            assert_eq!(
                (disturbed, current),
                (expected_disturbed, expected_current),
                "{row:?}"
            );
            let mut named = 0;
            for masks in actual_family_graph(restricted_start(row), interface) {
                assert_eq!(masks.2, 0);
                let family = family_from_masks(masks);
                let identified = identify(family);
                assert_ne!(identified, Identification::Named(Model::Disturbed));
                if matches!(identified, Identification::Named(_)) {
                    named += 1;
                }
                assert_eq!(family_current(family).map(number), oracle_current(masks));
            }
            assert_eq!(named, 10, "{row:?}");
        }
    }
}

#[test]
fn one_departure_from_the_mean_names_the_disturbed_law() {
    for row in rows() {
        // RQ14 §8.2: zero pull, mean output, then an excess current lean.
        let rich = family_consume(full_start(row), None, report(row, (0, 0, 1)));
        assert_eq!(
            identify(rich.family),
            Identification::Named(Model::Disturbed)
        );
        assert_eq!(family_current(rich.family), Some(Ὑπερβολή));
        let first = family_consume_sample(full_start(row), None, coarse_sample((1, 0)));
        assert_eq!(identify(first.family), Identification::Unresolved);
        let second = family_consume_sample(first, None, coarse_sample((0, 1)));
        assert_eq!(
            identify(second.family),
            Identification::Named(Model::Disturbed)
        );
        assert_eq!(family_current(second.family), Some(Ὑπερβολή));
    }
}

#[test]
fn at_the_mean_under_zero_pull_only_the_disturbed_law_departs() {
    // RQ14 §10.1: no robust zero-pull invariant at the mean under Disturbed.
    for row in rows() {
        let output = realize(row, Μέσον, None).κατάστασις();
        assert_eq!(output, Μέσον);
        for next in LEANS {
            let expected = next == 0;
            assert_eq!(
                model_admits(Model::Frozen, Μέσον, output, lean(next)),
                expected
            );
            assert_eq!(
                model_admits(Model::Assimilation, Μέσον, output, lean(next)),
                expected
            );
            assert!(model_admits(Model::Disturbed, Μέσον, output, lean(next)));
        }
    }
}

#[path = "certificate.rs"]
mod certificate;
