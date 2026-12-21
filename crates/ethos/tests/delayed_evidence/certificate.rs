use super::*;

#[path = "certificates.rs"]
mod certificates;

use certificates::{
    COARSE, COARSE_ANNOTATIONS, COARSE_DAG, COARSE_LONGER, COARSE_RANK_ASSERT_ASSIMILATION,
    COARSE_RANK_ASSERT_DEFICIENCY, COARSE_RANK_ASSERT_DISTURBED, COARSE_RANK_ASSERT_EXCESS,
    COARSE_RANK_ASSERT_FROZEN, COARSE_RANK_ASSERT_MEAN, COARSE_RANK_IDENTIFY_LEAN,
    COARSE_RANK_IDENTIFY_REGIME, COARSE_SELECTED_ASSERT_ASSIMILATION_SAMPLED,
    COARSE_SELECTED_ASSERT_ASSIMILATION_UNKNOWN, COARSE_SELECTED_ASSERT_DEFICIENCY_SAMPLED,
    COARSE_SELECTED_ASSERT_DEFICIENCY_UNKNOWN, COARSE_SELECTED_ASSERT_DISTURBED_SAMPLED,
    COARSE_SELECTED_ASSERT_DISTURBED_UNKNOWN, COARSE_SELECTED_ASSERT_EXCESS_SAMPLED,
    COARSE_SELECTED_ASSERT_EXCESS_UNKNOWN, COARSE_SELECTED_ASSERT_FROZEN_SAMPLED,
    COARSE_SELECTED_ASSERT_FROZEN_UNKNOWN, COARSE_SELECTED_ASSERT_MEAN_SAMPLED,
    COARSE_SELECTED_ASSERT_MEAN_UNKNOWN, COARSE_SELECTED_IDENTIFY_LEAN_SAMPLED,
    COARSE_SELECTED_IDENTIFY_LEAN_UNKNOWN, COARSE_SELECTED_IDENTIFY_REGIME_SAMPLED,
    COARSE_SELECTED_IDENTIFY_REGIME_UNKNOWN, COARSE_TRAP, FixtureClaim, FixtureNode, FixtureRow,
    RICH, RICH_ANNOTATIONS, RICH_DAG, RICH_DISTURBED_ASSERT_FROZEN, RICH_LONGER,
    RICH_RANK_ASSERT_ASSIMILATION, RICH_RANK_ASSERT_DEFICIENCY, RICH_RANK_ASSERT_DISTURBED,
    RICH_RANK_ASSERT_EXCESS, RICH_RANK_ASSERT_FROZEN, RICH_RANK_ASSERT_MEAN,
    RICH_RANK_IDENTIFY_LEAN, RICH_RANK_IDENTIFY_REGIME, RICH_SELECTED_ASSERT_ASSIMILATION_SAMPLED,
    RICH_SELECTED_ASSERT_ASSIMILATION_UNKNOWN, RICH_SELECTED_ASSERT_DEFICIENCY_SAMPLED,
    RICH_SELECTED_ASSERT_DEFICIENCY_UNKNOWN, RICH_SELECTED_ASSERT_DISTURBED_SAMPLED,
    RICH_SELECTED_ASSERT_DISTURBED_UNKNOWN, RICH_SELECTED_ASSERT_EXCESS_SAMPLED,
    RICH_SELECTED_ASSERT_EXCESS_UNKNOWN, RICH_SELECTED_ASSERT_FROZEN_SAMPLED,
    RICH_SELECTED_ASSERT_FROZEN_UNKNOWN, RICH_SELECTED_ASSERT_MEAN_SAMPLED,
    RICH_SELECTED_ASSERT_MEAN_UNKNOWN, RICH_SELECTED_IDENTIFY_LEAN_SAMPLED,
    RICH_SELECTED_IDENTIFY_LEAN_UNKNOWN, RICH_SELECTED_IDENTIFY_REGIME_SAMPLED,
    RICH_SELECTED_IDENTIFY_REGIME_UNKNOWN, RICH_TRAP, RankFixture, RankNode,
};

const NO_CHILD: u8 = 255;
const SLOTS: usize = 18;
const CAPACITY: usize = 64;
const INTERFACES: [Interface; 2] = [Interface::Rich, Interface::Coarse];
const INPUTS: [i8; 3] = [0, -1, 1];
const SHARINGS: [Sharing; 2] = [Sharing::Tree, Sharing::Dag];

type Ranks = BTreeMap<FamilyMask, (u8, Option<i8>)>;

fn goals() -> Vec<Goal> {
    let mut goals = vec![Goal::IdentifyRegime, Goal::IdentifyLean];
    goals.extend(MODELS.map(Goal::AssertRegime));
    goals.extend(LEANS.map(|value| Goal::AssertLean(lean(value))));
    goals
}

fn context(row: Τριάς, interface: Interface, goal: Goal) -> Context {
    Context {
        row,
        interface,
        goal,
    }
}

fn regime(row: Τριάς, interface: Interface) -> Context {
    context(row, interface, Goal::IdentifyRegime)
}

fn blank() -> Node {
    Node {
        kind: Kind::Stop,
        input: None,
        claim: Claim::Regime(Model::Frozen),
        children: [NO_CHILD; SLOTS],
    }
}

fn empty_certificate() -> Certificate {
    Certificate {
        nodes: [blank(); CAPACITY],
        used: 0,
    }
}

fn node(fixture: &FixtureNode) -> Node {
    match fixture.claim {
        Some(model) => Node {
            claim: Claim::Regime(model),
            children: fixture.children,
            ..blank()
        },
        None => Node {
            kind: Kind::Act,
            input: pull(fixture.input.unwrap()),
            children: fixture.children,
            ..blank()
        },
    }
}

fn fixture(nodes: &[FixtureNode]) -> Certificate {
    let mut certificate = empty_certificate();
    for (slot, fixture) in certificate.nodes.iter_mut().zip(nodes) {
        *slot = node(fixture);
    }
    certificate.used = u8::try_from(nodes.len()).unwrap();
    certificate
}

fn table(masks: &[FamilyMask]) -> [Family; CAPACITY] {
    let mut table = [family_from_masks((0, 0, 0)); CAPACITY];
    for (slot, &masks) in table.iter_mut().zip(masks) {
        *slot = family_from_masks(masks);
    }
    table
}

fn trap_fixture(rows: &[FixtureRow]) -> Trap {
    let blank = TrapRow {
        family: family_from_masks((0, 0, 0)),
        cells: [(0, 0); 3],
    };
    let mut trap = Trap {
        rows: [blank; CAPACITY],
        used: u8::try_from(rows.len()).unwrap(),
    };
    for (slot, row) in trap.rows.iter_mut().zip(rows) {
        *slot = TrapRow {
            family: family_from_masks(row.masks),
            cells: row.cells,
        };
    }
    trap
}

fn bundle(interface: Interface) -> Certificate {
    match interface {
        Interface::Rich => fixture(&RICH),
        Interface::Coarse => fixture(&COARSE),
    }
}

fn bundle_annotations(interface: Interface) -> [Family; CAPACITY] {
    match interface {
        Interface::Rich => table(&RICH_ANNOTATIONS),
        Interface::Coarse => table(&COARSE_ANNOTATIONS),
    }
}

fn dag(interface: Interface) -> Certificate {
    match interface {
        Interface::Rich => fixture(&RICH_DAG),
        Interface::Coarse => fixture(&COARSE_DAG),
    }
}

fn full_trap(interface: Interface) -> Trap {
    match interface {
        Interface::Rich => trap_fixture(&RICH_TRAP),
        Interface::Coarse => trap_fixture(&COARSE_TRAP),
    }
}

fn pair(row: Τριάς) -> Family {
    restricted_start(row).family
}

fn full(row: Τριάς) -> Family {
    full_start(row).family
}

/// The checker's slot of an oracle observation; coarse keys carry output 0.
fn observation_slot(interface: Interface, (output, stage, value): OracleReport) -> usize {
    let index = |lean: i8| usize::try_from(lean + 1).unwrap();
    match interface {
        Interface::Rich => index(output) * 6 + usize::from(stage) * 3 + index(value),
        Interface::Coarse => usize::from(stage) * 3 + index(value),
    }
}

/// Nonempty successor families by slot, from the integer relation alone.
fn oracle_successors(
    masks: FamilyMask,
    applied: i8,
    interface: Interface,
) -> BTreeMap<usize, FamilyMask> {
    let relations = MODELS.map(oracle_relation);
    let images: Vec<_> = MODELS
        .into_iter()
        .zip(&relations)
        .map(|(model, relation)| {
            oracle_component_image(relation, component_mask(masks, model), applied, interface)
        })
        .collect();
    let observations: BTreeSet<_> = images
        .iter()
        .flat_map(|image| image.keys().copied())
        .collect();
    let empty = OracleBelief::new();
    let mut successors = BTreeMap::new();
    for observation in observations {
        let next = (
            oracle_mask(images[0].get(&observation).unwrap_or(&empty)),
            oracle_mask(images[1].get(&observation).unwrap_or(&empty)),
            oracle_mask(images[2].get(&observation).unwrap_or(&empty)),
        );
        assert_ne!(next, (0, 0, 0));
        successors.insert(observation_slot(interface, observation), next);
    }
    successors
}

/// The oracle's terminal claim of a belief for a goal, if any (RQ18 §2.3 `G`).
fn oracle_goal(masks: FamilyMask, goal: Goal) -> Option<Claim> {
    let named = match oracle_identification(masks) {
        Identification::Named(model) => Some(model),
        Identification::Unresolved | Identification::InconsistentHistory => None,
    };
    let current = oracle_current(masks);
    match goal {
        Goal::IdentifyRegime => named.map(Claim::Regime),
        Goal::AssertRegime(model) => (named == Some(model)).then_some(Claim::Regime(model)),
        Goal::IdentifyLean => current.map(|value| Claim::Current(lean(value))),
        Goal::AssertLean(wanted) => {
            (current == Some(number(wanted))).then_some(Claim::Current(wanted))
        }
    }
}

/// RQ18 §2.4 (RQ14 T1): the least fixed point `W_*` over the reachable arena,
/// with each belief's least rank and, above rank 0, an input whose successors
/// all have smaller rank. Synthesis, not a root.
fn attractor(start: FamilyMask, interface: Interface, goal: Goal) -> Ranks {
    layers(&oracle_family_graph(start, interface), interface, goal)
}

/// The layers over any successor-closed arena.
fn layers(arena: &BTreeSet<FamilyMask>, interface: Interface, goal: Goal) -> Ranks {
    let mut ranks: Ranks = arena
        .iter()
        .filter(|&&masks| oracle_goal(masks, goal).is_some())
        .map(|&masks| (masks, (0, None)))
        .collect();
    for layer in 1.. {
        let mut added = Vec::new();
        for &masks in arena {
            if ranks.contains_key(&masks) {
                continue;
            }
            for applied in INPUTS {
                let successors = oracle_successors(masks, applied, interface);
                if !successors.is_empty()
                    && successors.values().all(|next| ranks.contains_key(next))
                {
                    added.push((masks, applied));
                    break;
                }
            }
        }
        if added.is_empty() {
            break;
        }
        for (masks, applied) in added {
            ranks.insert(masks, (layer, Some(applied)));
        }
    }
    ranks
}

fn oracle_node(masks: FamilyMask, ranks: &Ranks, goal: Goal) -> Node {
    match ranks[&masks].1 {
        None => Node {
            claim: oracle_goal(masks, goal).unwrap(),
            ..blank()
        },
        Some(applied) => Node {
            kind: Kind::Act,
            input: pull(applied),
            ..blank()
        },
    }
}

/// A T0 tree unfolding the attractor policy in preorder, every child above its
/// parent, with the belief of every node; `None` when the start is not
/// winning or the unfolding exceeds the capacity.
fn synthesize_tree(
    start: FamilyMask,
    interface: Interface,
    goal: Goal,
) -> Option<(Certificate, Vec<FamilyMask>)> {
    fn emit(
        masks: FamilyMask,
        ranks: &Ranks,
        interface: Interface,
        goal: Goal,
        nodes: &mut Vec<(Node, FamilyMask)>,
    ) -> usize {
        let index = nodes.len();
        nodes.push((oracle_node(masks, ranks, goal), masks));
        if let Some(applied) = ranks[&masks].1 {
            for (slot, next) in oracle_successors(masks, applied, interface) {
                let child = emit(next, ranks, interface, goal, nodes);
                nodes[index].0.children[slot] = u8::try_from(child).unwrap_or(NO_CHILD);
            }
        }
        index
    }
    let ranks = attractor(start, interface, goal);
    ranks.get(&start)?;
    let mut nodes = Vec::new();
    emit(start, &ranks, interface, goal, &mut nodes);
    if nodes.len() > CAPACITY {
        return None;
    }
    let mut certificate = empty_certificate();
    for (slot, (node, _)) in certificate.nodes.iter_mut().zip(&nodes) {
        *slot = *node;
    }
    certificate.used = u8::try_from(nodes.len()).unwrap();
    Some((
        certificate,
        nodes.into_iter().map(|(_, masks)| masks).collect(),
    ))
}

/// A D0 DAG: one node per belief the attractor policy reaches, in decreasing
/// rank, so every child lies above its parent (RQ18 §8.C, PT5).
fn synthesize_dag(
    start: FamilyMask,
    interface: Interface,
    goal: Goal,
) -> Option<(Certificate, Vec<FamilyMask>)> {
    let ranks = attractor(start, interface, goal);
    ranks.get(&start)?;
    let mut reached = BTreeSet::from([start]);
    let mut pending = vec![start];
    while let Some(masks) = pending.pop() {
        if let Some(applied) = ranks[&masks].1 {
            for next in oracle_successors(masks, applied, interface).into_values() {
                if reached.insert(next) {
                    pending.push(next);
                }
            }
        }
    }
    let mut order: Vec<FamilyMask> = reached.into_iter().collect();
    order.sort_by_key(|masks| (std::cmp::Reverse(ranks[masks].0), *masks));
    assert_eq!(order[0], start);
    if order.len() > CAPACITY {
        return None;
    }
    let mut certificate = empty_certificate();
    for (index, &masks) in order.iter().enumerate() {
        let mut node = oracle_node(masks, &ranks, goal);
        if let Some(applied) = ranks[&masks].1 {
            for (slot, next) in oracle_successors(masks, applied, interface) {
                let child = order.iter().position(|&other| other == next).unwrap();
                assert!(child > index);
                node.children[slot] = u8::try_from(child).unwrap();
            }
        }
        certificate.nodes[index] = node;
    }
    certificate.used = u8::try_from(order.len()).unwrap();
    Some((certificate, order))
}

/// A trap: the start and the reachable complement of the attractor, one
/// witness report per input (RQ18 N4); `None` when the start is winning.
fn synthesize_trap(start: FamilyMask, interface: Interface, goal: Goal) -> Option<Trap> {
    let ranks = attractor(start, interface, goal);
    if ranks.contains_key(&start) {
        return None;
    }
    let mut rows = vec![start];
    rows.extend(
        oracle_family_graph(start, interface)
            .into_iter()
            .filter(|masks| *masks != start && !ranks.contains_key(masks)),
    );
    let mut fixture = Vec::new();
    for &masks in &rows {
        let mut cells = [(0, 0); 3];
        for (cell, applied) in cells.iter_mut().zip(INPUTS) {
            let (slot, next) = oracle_successors(masks, applied, interface)
                .into_iter()
                .find(|(_, next)| rows.contains(next))
                .unwrap();
            let destination = rows.iter().position(|&other| other == next).unwrap();
            *cell = (
                u8::try_from(slot).unwrap(),
                u8::try_from(destination).unwrap(),
            );
        }
        fixture.push(FixtureRow { masks, cells });
    }
    (fixture.len() <= CAPACITY).then(|| trap_fixture(&fixture))
}

/// The inputs in the order the RQ27 producer discovers rows, its files' order.
const REPORT_INPUTS: [i8; 3] = [-1, 0, 1];

fn popcount((frozen, assimilation, disturbed): FamilyMask) -> u32 {
    frozen.count_ones() + assimilation.count_ones() + disturbed.count_ones()
}

/// RQ27 §5.1, `T_f(s)`: the start and the closure of row 0 under one losing
/// successor per input, the least by (popcount, masks, slot), the report's
/// tie-break. Rows are discovered over `REPORT_INPUTS`, so they match the
/// report's files; cells are in the harness order. `None` when the start is
/// not losing or the support exceeds the capacity. Whether the selection is
/// minimal is not claimed.
fn select_trap(
    start: FamilyMask,
    interface: Interface,
    losing: impl Fn(&FamilyMask) -> bool,
) -> Option<Trap> {
    if !losing(&start) {
        return None;
    }
    let choose = |masks: FamilyMask, applied: i8| {
        oracle_successors(masks, applied, interface)
            .into_iter()
            .filter(|(_, next)| losing(next))
            .min_by_key(|&(slot, next)| (popcount(next), next, slot))
            .expect("a losing family has a losing successor under every input")
    };
    let mut rows = vec![start];
    let mut chosen = Vec::new();
    while let Some(&masks) = rows.get(chosen.len()) {
        let cells = REPORT_INPUTS.map(|applied| (applied, choose(masks, applied)));
        for (_, (_, next)) in cells {
            if !rows.contains(&next) {
                rows.push(next);
            }
        }
        chosen.push(cells);
    }
    if rows.len() > CAPACITY {
        return None;
    }
    let position = |next: FamilyMask| {
        u8::try_from(rows.iter().position(|&other| other == next).unwrap()).unwrap()
    };
    let fixture: Vec<FixtureRow> = rows
        .iter()
        .zip(&chosen)
        .map(|(&masks, cells)| FixtureRow {
            masks,
            cells: INPUTS.map(|applied| {
                let (_, (slot, next)) = cells.iter().find(|(input, _)| *input == applied).unwrap();
                (u8::try_from(*slot).unwrap(), position(*next))
            }),
        })
        .collect();
    Some(trap_fixture(&fixture))
}

/// The selected support against the start's own attractor.
fn synthesize_selected_trap(start: FamilyMask, interface: Interface, goal: Goal) -> Option<Trap> {
    let ranks = attractor(start, interface, goal);
    select_trap(start, interface, |masks| !ranks.contains_key(masks))
}

/// The reviewer's shared chain: `internal` zero-pull nodes, each listing the
/// next at the two reports that keep the Frozen singleton (rich slots 7, 10),
/// then a Frozen leaf. Its unfolding has `2^internal` leaves.
fn shared_chain(internal: u8) -> Certificate {
    let mut certificate = empty_certificate();
    for index in 0..internal {
        let node = &mut certificate.nodes[usize::from(index)];
        node.kind = Kind::Act;
        node.children[7] = index + 1;
        node.children[10] = index + 1;
    }
    certificate.used = internal + 1;
    certificate
}

fn frozen_singleton() -> Family {
    family_from_masks((16, 0, 0))
}

#[test]
fn report_and_sample_alphabets_are_indexed_bijectively() {
    for row in rows() {
        for observation in reports() {
            let delivered = report(row, observation);
            let index = report_index(delivered);
            assert_eq!(index, observation_slot(Interface::Rich, observation));
            assert_eq!(report_at(row, index), Some(delivered));
        }
        for index in 0..SLOTS {
            assert_eq!(report_index(report_at(row, index).unwrap()), index);
        }
        assert_eq!(report_at(row, SLOTS), None);
        assert_eq!(report_at(row, usize::MAX), None);
    }
    for observation in coarse_samples() {
        let sample = coarse_sample(observation);
        let index = sample_index(sample);
        assert_eq!(
            index,
            observation_slot(Interface::Coarse, (0, observation.0, observation.1))
        );
        assert_eq!(sample_at(index), Some(sample));
    }
    for index in 0..6 {
        assert_eq!(sample_index(sample_at(index).unwrap()), index);
    }
    assert_eq!(sample_at(6), None);
}

#[test]
fn claims_goals_and_the_terminal_set_agree_with_the_oracle() {
    for interface in INTERFACES {
        for start in [full_start(Τριάς::Ἀνδρεία), restricted_start(Τριάς::Ἀνδρεία)]
        {
            for masks in oracle_family_graph(family_mask(start.family), interface) {
                let family = family_from_masks(masks);
                let mut claims: Vec<Claim> = MODELS.map(Claim::Regime).to_vec();
                claims.extend(LEANS.map(|value| Claim::Current(lean(value))));
                for model in MODELS {
                    assert_eq!(
                        claim_holds(Claim::Regime(model), family),
                        oracle_identification(masks) == Identification::Named(model)
                    );
                }
                for value in LEANS {
                    assert_eq!(
                        claim_holds(Claim::Current(lean(value)), family),
                        oracle_current(masks) == Some(value)
                    );
                }
                for goal in goals() {
                    let expected = oracle_goal(masks, goal);
                    assert_eq!(reached(goal, family), expected, "{goal:?} {masks:?}");
                    // The complete terminal test is the finite disjunction over claims.
                    let any = claims.iter().any(|&claim| terminal(goal, claim, family));
                    assert_eq!(any, expected.is_some());
                    // The brief's characterization, goal by goal.
                    let open = match goal {
                        Goal::IdentifyRegime => {
                            !matches!(identify(family), Identification::Named(_))
                        }
                        Goal::IdentifyLean => family_current(family).is_none(),
                        Goal::AssertRegime(model) => !claim_holds(Claim::Regime(model), family),
                        Goal::AssertLean(wanted) => !claim_holds(Claim::Current(wanted), family),
                    };
                    assert_eq!(open, expected.is_none());
                    for &claim in &claims {
                        assert_eq!(
                            terminal(goal, claim, family),
                            claim_allowed(goal, claim) && claim_holds(claim, family)
                        );
                    }
                }
            }
        }
    }
    // Allowed claims, independent of any belief.
    let allowed = |goal, claim| claim_allowed(goal, claim);
    assert!(allowed(
        Goal::IdentifyRegime,
        Claim::Regime(Model::Disturbed)
    ));
    assert!(!allowed(Goal::IdentifyRegime, Claim::Current(Μέσον)));
    assert!(allowed(Goal::IdentifyLean, Claim::Current(Ὑπερβολή)));
    assert!(!allowed(Goal::IdentifyLean, Claim::Regime(Model::Frozen)));
    assert!(allowed(
        Goal::AssertRegime(Model::Frozen),
        Claim::Regime(Model::Frozen)
    ));
    assert!(!allowed(
        Goal::AssertRegime(Model::Frozen),
        Claim::Regime(Model::Assimilation)
    ));
    assert!(allowed(
        Goal::AssertLean(Ἔλλειψις),
        Claim::Current(Ἔλλειψις)
    ));
    assert!(!allowed(Goal::AssertLean(Ἔλλειψις), Claim::Current(Μέσον)));
}

#[test]
fn stripped_bundle_trees_are_accepted_from_the_pair_at_height_three() {
    // RQ14 §9.1, RQ18 §13: 49 nodes, 36 leaves; T0 computes the depth itself.
    for interface in INTERFACES {
        let certificate = bundle(interface);
        assert_eq!(certificate.used, 49);
        let leaves = certificate.nodes[..49]
            .iter()
            .filter(|node| node.kind == Kind::Stop)
            .count();
        assert_eq!(leaves, 36);
        for row in rows() {
            for sharing in SHARINGS {
                assert_eq!(
                    check_positive(&certificate, regime(row, interface), sharing, pair(row)),
                    Verdict::Accepted(3),
                    "{row:?} {interface:?} {sharing:?}"
                );
            }
        }
    }
}

#[test]
fn annotated_bundle_trees_are_accepted_and_each_annotation_is_compared() {
    for interface in INTERFACES {
        let certificate = bundle(interface);
        let annotations = bundle_annotations(interface);
        for row in rows() {
            let ctx = regime(row, interface);
            assert_eq!(
                check_annotated(&certificate, &annotations, ctx, Sharing::Tree, pair(row)),
                Verdict::Accepted(3)
            );
            for index in [0, 1, 17, 48] {
                let mut changed = annotations;
                changed[index].frozen.old_excess.excess ^= true;
                assert_eq!(
                    check_annotated(&certificate, &changed, ctx, Sharing::Tree, pair(row)),
                    Verdict::AnnotationMismatch(u8::try_from(index).unwrap())
                );
            }
            // Entries past the active count are never read.
            let mut tail = annotations;
            tail[49].disturbed.old_mean.mean = true;
            assert_eq!(
                check_annotated(&certificate, &tail, ctx, Sharing::Tree, pair(row)),
                Verdict::Accepted(3)
            );
        }
    }
}

#[test]
fn the_rq18_dags_are_accepted_at_height_three_and_only_with_joins() {
    // RQ18 §8.C, §13: 15 nodes, 7 internal, 8 leaves, 27 edges.
    for interface in INTERFACES {
        let certificate = dag(interface);
        assert_eq!(certificate.used, 15);
        let leaves = certificate.nodes[..15]
            .iter()
            .filter(|node| node.kind == Kind::Stop)
            .count();
        let edges: usize = certificate.nodes[..15]
            .iter()
            .map(|node| node.children.iter().filter(|&&c| c != NO_CHILD).count())
            .sum();
        assert_eq!((leaves, edges), (8, 27));
        for row in rows() {
            let ctx = regime(row, interface);
            assert_eq!(
                check_positive(&certificate, ctx, Sharing::Dag, pair(row)),
                Verdict::Accepted(3)
            );
            assert!(matches!(
                check_positive(&certificate, ctx, Sharing::Tree, pair(row)),
                Verdict::MultipleParents(_)
            ));
        }
    }
}

#[test]
fn the_shared_chain_is_linear_as_a_dag_and_rejected_as_a_tree() {
    let begun = std::time::Instant::now();
    for row in rows() {
        let ctx = regime(row, Interface::Rich);
        let chain = shared_chain(63);
        assert_eq!(chain.used, 64);
        assert_eq!(
            check_positive(&chain, ctx, Sharing::Dag, frozen_singleton()),
            Verdict::Accepted(63)
        );
        assert_eq!(
            check_positive(&chain, ctx, Sharing::Tree, frozen_singleton()),
            Verdict::MultipleParents(1)
        );
        assert_eq!(
            check_positive(&shared_chain(3), ctx, Sharing::Dag, frozen_singleton()),
            Verdict::Accepted(3)
        );
    }
    assert!(begun.elapsed() < std::time::Duration::from_secs(1));
}

#[test]
fn each_reachable_defect_has_its_own_rejection() {
    for interface in INTERFACES {
        let row = Τριάς::Ἀλήθεια;
        let start = pair(row);
        let ctx = regime(row, interface);
        let original = bundle(interface);
        let check =
            |certificate: &Certificate| check_positive(certificate, ctx, Sharing::Tree, start);
        assert_eq!(check(&original), Verdict::Accepted(3));
        // Node 1 is the root's first branch; node 2 its first leaf; node 3 a leaf
        // naming Assimilation.
        let first = original.nodes[0]
            .children
            .iter()
            .position(|&child| child == 1)
            .unwrap();
        let first_slot = u8::try_from(first).unwrap();
        for used in [0, 65, 255] {
            let mut changed = original;
            changed.used = used;
            assert_eq!(check(&changed), Verdict::NodeCount);
        }
        assert_eq!(
            check_positive(&original, ctx, Sharing::Tree, family_from_masks((0, 0, 0))),
            Verdict::EmptyStart
        );
        let mut changed = original;
        changed.nodes[2].input = Some(Ἕλξις::ΠρὸςὙπερβολήν);
        assert_eq!(check(&changed), Verdict::NodeTag(2));
        let mut changed = original;
        changed.nodes[1].claim = Claim::Current(Μέσον);
        assert_eq!(check(&changed), Verdict::Payload(1));
        let mut changed = original;
        changed.nodes[0].children[first] = 49;
        assert_eq!(check(&changed), Verdict::IndexBound(0, first_slot));
        // An orphan appended past the tree.
        let mut changed = original;
        changed.used = 50;
        assert_eq!(check(&changed), Verdict::Unreached(49));
        let mut changed = original;
        changed.nodes[2].children[0] = 3;
        assert_eq!(check(&changed), Verdict::LeafChild(2));
        let mut changed = original;
        changed.nodes[2].claim = Claim::Current(Μέσον);
        assert_eq!(check(&changed), Verdict::ClaimNotAllowed(2));
        let mut changed = original;
        changed.nodes[2].claim = Claim::Regime(Model::Assimilation);
        assert_eq!(check(&changed), Verdict::TerminalClaim(2));
        let spurious = (0..SLOTS)
            .find(|&slot| {
                original.nodes[1].children[slot] == NO_CHILD
                    && successor_at(
                        row,
                        interface,
                        bundle_annotations(interface)[1],
                        original.nodes[1].input,
                        u8::try_from(slot).unwrap(),
                    )
                    .is_none()
            })
            .unwrap();
        let mut changed = original;
        changed.nodes[1].children[spurious] = 48;
        assert_eq!(
            check(&changed),
            Verdict::ImpossibleReport(1, u8::try_from(spurious).unwrap())
        );
        let mut changed = original;
        changed.nodes[0].children[first] = NO_CHILD;
        assert_eq!(check(&changed), Verdict::MissingReport(0, first_slot));
        let mut changed = original;
        changed.nodes[1].children[original.nodes[1]
            .children
            .iter()
            .position(|&child| child != NO_CHILD)
            .unwrap()] = 0;
        assert!(matches!(check(&changed), Verdict::BackwardChild(1, _)));
        // Two branches of the root share node 1: a second parent in a tree, a
        // join of unequal beliefs in a DAG.
        let second = original.nodes[0]
            .children
            .iter()
            .rposition(|&child| child != NO_CHILD)
            .unwrap();
        let mut changed = original;
        changed.nodes[0].children[second] = 1;
        assert_eq!(check(&changed), Verdict::MultipleParents(1));
        assert_eq!(
            check_positive(&changed, ctx, Sharing::Dag, start),
            Verdict::MergeMismatch(1)
        );
    }
}

#[test]
fn the_three_defensive_verdicts_cannot_fire_after_the_earlier_checks() {
    // EmptyBelief: every child receives a nonempty successor and the start is
    // checked. NonTotalRound: a nonempty family has some nonempty successor
    // under every input. HeightOverflow: forward order bounds every height by
    // `used - 1 - index` (RQ18 intake, three limits).
    for row in rows() {
        for interface in INTERFACES {
            for start in [pair(row), full(row)] {
                for masks in oracle_family_graph(family_mask(start), interface) {
                    for applied in INPUTS {
                        let any = (0..18).any(|slot| {
                            successor_at(
                                row,
                                interface,
                                family_from_masks(masks),
                                pull(applied),
                                slot,
                            )
                            .is_some()
                        });
                        assert!(any);
                    }
                }
            }
        }
    }
}

#[test]
fn the_goal_is_bound_by_the_caller_not_the_certificate() {
    for interface in INTERFACES {
        let start = family_mask(pair(Τριάς::Ἀνδρεία));
        let (current, _) = synthesize_dag(start, interface, Goal::IdentifyLean).unwrap();
        assert_eq!(current.used, 4);
        let leaf = (0..4)
            .find(|&i| current.nodes[i].kind == Kind::Stop)
            .unwrap();
        for row in rows() {
            let check = |goal| {
                check_positive(
                    &current,
                    context(row, interface, goal),
                    Sharing::Dag,
                    pair(row),
                )
            };
            assert_eq!(check(Goal::IdentifyLean), Verdict::Accepted(1));
            assert_eq!(
                check(Goal::IdentifyRegime),
                Verdict::ClaimNotAllowed(u8::try_from(leaf).unwrap())
            );
            // Asserting Frozen rejects the bundle tree at its first Assimilation leaf.
            let tree = bundle(interface);
            let ctx = context(row, interface, Goal::AssertRegime(Model::Frozen));
            assert_eq!(
                check_positive(&tree, ctx, Sharing::Tree, pair(row)),
                Verdict::ClaimNotAllowed(3)
            );
        }
    }
}

#[test]
fn the_interface_is_bound_by_the_caller_not_the_certificate() {
    for row in rows() {
        let coarse = regime(row, Interface::Coarse);
        // The rich tree's slots past six name no coarse sample; its first such
        // child is an impossible report, unless a coarse report is missing first.
        let verdict = check_positive(&bundle(Interface::Rich), coarse, Sharing::Tree, pair(row));
        assert_eq!(verdict, Verdict::MissingReport(0, 1), "{row:?}");
        let verdict = check_positive(&dag(Interface::Rich), coarse, Sharing::Dag, pair(row));
        assert_eq!(verdict, Verdict::MissingReport(0, 1), "{row:?}");
        // A coarse tree read richly: its sample slots are rich reports with a
        // deficiency output.
        let rich = regime(row, Interface::Rich);
        let verdict = check_positive(&bundle(Interface::Coarse), rich, Sharing::Tree, pair(row));
        assert!(matches!(
            verdict,
            Verdict::ImpossibleReport(0, _) | Verdict::MissingReport(0, _)
        ));
        // A rich certificate whose children at slots 6..18 are removed is still
        // not a coarse one; a child at slot 6 or above is an impossible report.
        let mut chain = shared_chain(1);
        chain.nodes[0].children[7] = NO_CHILD;
        chain.nodes[0].children[10] = NO_CHILD;
        chain.nodes[0].children[1] = 1;
        chain.nodes[0].children[4] = 1;
        chain.nodes[0].children[13] = 1;
        assert_eq!(
            check_positive(&chain, coarse, Sharing::Dag, frozen_singleton()),
            Verdict::ImpossibleReport(0, 13)
        );
    }
}

#[test]
fn the_full_family_traps_are_accepted_and_the_pair_has_none() {
    // RQ18 §13: 49 rich and 60 coarse rows, 147 and 180 witnesses.
    for (interface, expected) in [(Interface::Rich, 49), (Interface::Coarse, 60)] {
        let trap = full_trap(interface);
        assert_eq!(usize::from(trap.used), expected);
        for row in rows() {
            let ctx = regime(row, interface);
            assert_eq!(check_trap(&trap, ctx, full(row)), TrapVerdict::Accepted);
            assert_eq!(
                check_trap(&trap, ctx, pair(row)),
                TrapVerdict::StartMismatch
            );
            let synthesized =
                synthesize_trap(family_mask(full(row)), interface, Goal::IdentifyRegime).unwrap();
            assert_eq!(synthesized.used, trap.used);
            assert_eq!(
                check_trap(&synthesized, ctx, full(row)),
                TrapVerdict::Accepted
            );
            // No positive certificate for the full start: it is outside every layer.
            assert!(
                synthesize_tree(family_mask(full(row)), interface, Goal::IdentifyRegime).is_none()
            );
            assert!(!matches!(
                check_positive(&bundle(interface), ctx, Sharing::Tree, full(row)),
                Verdict::Accepted(_)
            ));
            // The pair start is winning: its attractor complement holds no start,
            // and the start alone, its own witness under every input, is no trap.
            assert!(
                synthesize_trap(family_mask(pair(row)), interface, Goal::IdentifyRegime).is_none()
            );
            let alone = trap_fixture(&[FixtureRow {
                masks: family_mask(pair(row)),
                cells: [(0, 0); 3],
            }]);
            assert_ne!(check_trap(&alone, ctx, pair(row)), TrapVerdict::Accepted);
            // The same rows trap the assertion of either undisturbed law, and not
            // of Disturbed, which the full family can name.
            for model in [Model::Frozen, Model::Assimilation] {
                let ctx = context(row, interface, Goal::AssertRegime(model));
                assert_eq!(check_trap(&trap, ctx, full(row)), TrapVerdict::Accepted);
            }
        }
    }
}

#[test]
fn each_trap_defect_has_its_own_rejection() {
    for interface in INTERFACES {
        let row = Τριάς::Ἀνδρεία;
        let ctx = regime(row, interface);
        let start = full(row);
        let original = full_trap(interface);
        let check = |trap: &Trap| check_trap(trap, ctx, start);
        assert_eq!(check(&original), TrapVerdict::Accepted);
        for used in [0, 65] {
            let mut changed = original;
            changed.used = used;
            assert_eq!(check(&changed), TrapVerdict::RowCount);
        }
        let mut changed = original;
        changed.rows[0].family.disturbed.old_mean.mean ^= true;
        assert_eq!(check(&changed), TrapVerdict::StartMismatch);
        let mut changed = original;
        changed.rows[3].family = family_from_masks((0, 0, 0));
        assert_eq!(check(&changed), TrapVerdict::EmptyRow(3));
        // A row naming Disturbed is terminal for identification.
        let named = attractor(family_mask(start), interface, Goal::IdentifyRegime)
            .into_keys()
            .next()
            .unwrap();
        let mut changed = original;
        changed.rows[3].family = family_from_masks(named);
        assert_eq!(check(&changed), TrapVerdict::TerminalRow(3));
        let mut changed = original;
        changed.rows[2].cells[1].0 = width(interface);
        assert_eq!(check(&changed), TrapVerdict::CellIndex(2, 1));
        let mut changed = original;
        changed.rows[2].cells[2].1 = original.used;
        assert_eq!(check(&changed), TrapVerdict::CellIndex(2, 2));
        let impossible = (0..width(interface))
            .find(|&slot| {
                successor_at(row, interface, original.rows[1].family, None, slot).is_none()
            })
            .unwrap();
        let mut changed = original;
        changed.rows[1].cells[0].0 = impossible;
        assert_eq!(check(&changed), TrapVerdict::EmptySuccessor(1, 0));
        let mut changed = original;
        let (report, destination) = original.rows[1].cells[2];
        let other = (0..original.used)
            .find(|&index| {
                !same_family(
                    original.rows[usize::from(index)].family,
                    original.rows[usize::from(destination)].family,
                )
            })
            .unwrap();
        changed.rows[1].cells[2] = (report, other);
        assert_eq!(check(&changed), TrapVerdict::DestinationMismatch(1, 2));
    }
}

#[test]
fn the_standing_is_exact_and_never_moved_by_a_rejection() {
    for interface in INTERFACES {
        for row in rows() {
            let ctx = regime(row, interface);
            // The pair is winning but unresolved; after the tree's first branch and
            // leaf it is named.
            let tree = bundle(interface);
            let height = match check_positive(&tree, ctx, Sharing::Tree, pair(row)) {
                Verdict::Accepted(height) => Some(height),
                _ => None,
            };
            assert_eq!(
                standing(ctx, pair(row), height, false),
                Standing::WinningUnresolved(3)
            );
            let leaf = family_from_masks(match interface {
                Interface::Rich => RICH_ANNOTATIONS[2],
                Interface::Coarse => COARSE_ANNOTATIONS[2],
            });
            assert_eq!(
                standing(ctx, leaf, None, false),
                Standing::Named(Model::Frozen)
            );
            // The full start is trapped; a rejected positive leaves it so.
            let trapped =
                check_trap(&full_trap(interface), ctx, full(row)) == TrapVerdict::Accepted;
            assert!(trapped);
            assert_eq!(standing(ctx, full(row), None, trapped), Standing::Trapped);
            assert_eq!(
                standing(ctx, full(row), None, false),
                Standing::BudgetStopped
            );
            assert_eq!(
                standing(ctx, pair(row), None, false),
                Standing::BudgetStopped
            );
            let empty = family_from_masks((0, 0, 0));
            assert_eq!(standing(ctx, empty, Some(3), true), Standing::Inconsistent);
            assert_eq!(standing(ctx, empty, None, false), Standing::Inconsistent);
            // Both kinds of evidence on one belief is a fault of the caller.
            assert_eq!(standing(ctx, pair(row), Some(3), true), Standing::Conflict);
            let lean_ctx = context(row, interface, Goal::IdentifyLean);
            assert_eq!(
                standing(lean_ctx, frozen_singleton(), None, false),
                Standing::Settled(Μέσον)
            );
        }
    }
}

#[test]
fn synthesized_certificates_agree_with_the_oracle_on_every_node_and_slot() {
    let mut examined = 0;
    for row in rows() {
        for interface in INTERFACES {
            for goal in goals() {
                let start = family_mask(pair(row));
                let ranks = attractor(start, interface, goal);
                for (sharing, synthesized) in [
                    (Sharing::Tree, synthesize_tree(start, interface, goal)),
                    (Sharing::Dag, synthesize_dag(start, interface, goal)),
                ] {
                    let Some((certificate, beliefs)) = synthesized else {
                        assert!(!ranks.contains_key(&start) || sharing == Sharing::Tree);
                        continue;
                    };
                    let ctx = context(row, interface, goal);
                    assert_eq!(
                        check_positive(&certificate, ctx, sharing, pair(row)),
                        Verdict::Accepted(ranks[&start].0)
                    );
                    for (index, &masks) in beliefs.iter().enumerate() {
                        // Every node's own subproblem has height its least rank.
                        let (sub, _) = synthesize_dag(masks, interface, goal).unwrap();
                        assert_eq!(
                            check_positive(&sub, ctx, Sharing::Dag, family_from_masks(masks)),
                            Verdict::Accepted(ranks[&masks].0)
                        );
                        let node = certificate.nodes[index];
                        if node.kind == Kind::Stop {
                            continue;
                        }
                        let expected = oracle_successors(masks, number_of(node.input), interface);
                        for slot in 0..SLOTS {
                            let actual = successor_at(
                                row,
                                interface,
                                family_from_masks(masks),
                                node.input,
                                u8::try_from(slot).unwrap(),
                            );
                            assert_eq!(actual.map(family_mask), expected.get(&slot).copied());
                            assert_eq!(node.children[slot] != NO_CHILD, actual.is_some());
                            if let Some(next) = expected.get(&slot) {
                                let child = usize::from(node.children[slot]);
                                assert_eq!(beliefs[child], *next);
                                assert!(ranks[next].0 < ranks[&masks].0);
                            }
                            examined += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(examined > 0);
}

fn number_of(input: Option<Ἕλξις>) -> i8 {
    match input {
        None => 0,
        Some(Ἕλξις::ΠρὸςἜλλειψιν) => -1,
        Some(Ἕλξις::ΠρὸςὙπερβολήν) => 1,
    }
}

#[test]
fn the_fixtures_are_the_synthesizer_s_shapes() {
    for interface in INTERFACES {
        let start = family_mask(pair(Τριάς::Ἀνδρεία));
        let (tree, beliefs) = synthesize_tree(start, interface, Goal::IdentifyRegime).unwrap();
        let (dag_synthesized, _) = synthesize_dag(start, interface, Goal::IdentifyRegime).unwrap();
        assert_eq!(tree.used, 49);
        assert_eq!(dag_synthesized.used, 15);
        // The tracked annotations are the exact beliefs of the tracked tree,
        // and the synthesizer reproduces it node by node.
        let annotations: Vec<FamilyMask> = match interface {
            Interface::Rich => RICH_ANNOTATIONS.to_vec(),
            Interface::Coarse => COARSE_ANNOTATIONS.to_vec(),
        };
        assert_eq!(beliefs, annotations);
        assert_eq!(tree.nodes[..49], bundle(interface).nodes[..49]);
        // Merging the tracked tree by belief gives the DAG's fifteen nodes; RQ18's
        // own DAG separates at two mean reports with the other pull.
        assert_eq!(beliefs.iter().collect::<BTreeSet<_>>().len(), 15);
    }
}

fn rank_fixture(nodes: &[RankNode]) -> Certificate {
    let mut certificate = empty_certificate();
    for (slot, fixture) in certificate.nodes.iter_mut().zip(nodes) {
        *slot = match fixture.claim {
            Some(claim) => Node {
                claim: match claim {
                    FixtureClaim::Regime(model) => Claim::Regime(model),
                    FixtureClaim::Current(value) => Claim::Current(lean(value)),
                },
                children: fixture.children,
                ..blank()
            },
            None => Node {
                kind: Kind::Act,
                input: pull(fixture.input.unwrap()),
                children: fixture.children,
                ..blank()
            },
        };
    }
    certificate.used = u8::try_from(nodes.len()).unwrap();
    certificate
}

/// Every start that is a law subset of one startup sample, by name.
fn law_subsets(row: Τριάς, sample: i8) -> [(&'static str, FamilyMask); 7] {
    let (frozen, assimilation, disturbed) = family_mask(family_initial(row, lean(sample)).family);
    [
        ("FAD", (frozen, assimilation, disturbed)),
        ("FA", (frozen, assimilation, 0)),
        ("FD", (frozen, 0, disturbed)),
        ("AD", (0, assimilation, disturbed)),
        ("F", (frozen, 0, 0)),
        ("A", (0, assimilation, 0)),
        ("D", (0, 0, disturbed)),
    ]
}

/// The scout's measurement (RQ32 intake): which law subsets win a goal, with
/// their rank, rank-policy DAG and tree sizes, on either interface and at
/// every startup sample.
fn winning_subset(goal: Goal, name: &str) -> Option<(u8, u8, u8)> {
    match goal {
        Goal::IdentifyRegime => match name {
            "FA" => Some((3, 15, 49)),
            "F" | "A" | "D" => Some((0, 1, 1)),
            _ => None,
        },
        Goal::IdentifyLean => matches!(name, "FA" | "F" | "A").then_some((1, 4, 7)),
        Goal::AssertRegime(model) => {
            let matching = match model {
                Model::Frozen => "F",
                Model::Assimilation => "A",
                Model::Disturbed => "D",
            };
            (name == matching).then_some((0, 1, 1))
        }
        Goal::AssertLean(wanted) => (name == "A").then_some(if wanted == Μέσον {
            (2, 6, 15)
        } else {
            (2, 5, 10)
        }),
    }
}

/// One context's enumeration: the least rank, if any, of every law-subset
/// start at every startup sample, and the least rank of every winning family
/// their arenas reach. Ranks do not depend on the arena they are computed in.
struct ContextSweep {
    starts: Vec<(i8, &'static str, FamilyMask, Option<u8>)>,
    winners: BTreeMap<FamilyMask, u8>,
}

fn enumerate_context(interface: Interface, goal: Goal) -> ContextSweep {
    let mut sweep = ContextSweep {
        starts: Vec::new(),
        winners: BTreeMap::new(),
    };
    for sample in LEANS {
        let subsets = law_subsets(Τριάς::Ἀνδρεία, sample);
        for row in rows() {
            assert_eq!(law_subsets(row, sample), subsets);
        }
        for (name, start) in subsets {
            let ranks = attractor(start, interface, goal);
            sweep.starts.push((
                sample,
                name,
                start,
                ranks.get(&start).map(|&(rank, _)| rank),
            ));
            for (&masks, &(rank, _)) in &ranks {
                assert_eq!(*sweep.winners.entry(masks).or_insert(rank), rank);
            }
        }
    }
    sweep
}

/// A winning family's rank-policy DAG and tree, and how many winning families
/// it reaches.
struct Synthesized {
    rank: u8,
    dag: Certificate,
    tree: Certificate,
    winning_reach: usize,
}

fn synthesize_winners(
    sweep: &ContextSweep,
    interface: Interface,
    goal: Goal,
) -> BTreeMap<FamilyMask, Synthesized> {
    let mut synthesized = BTreeMap::new();
    for (&masks, &rank) in &sweep.winners {
        let (dag, beliefs) = synthesize_dag(masks, interface, goal).unwrap();
        let (tree, _) = synthesize_tree(masks, interface, goal).unwrap();
        assert_eq!(beliefs[0], masks);
        let winning_reach = oracle_family_graph(masks, interface)
            .iter()
            .filter(|next| sweep.winners.contains_key(next))
            .count();
        synthesized.insert(
            masks,
            Synthesized {
                rank,
                dag,
                tree,
                winning_reach,
            },
        );
    }
    synthesized
}

#[test]
fn rank_policy_dags_are_accepted_from_every_winning_family() {
    // RQ32 §3.4, P2. Invariants: every winning family's rank-policy DAG and its
    // tree are accepted at the family's least rank on every row; no DAG exceeds
    // 15 nodes and no tree 49, so capacity 64 never binds; the pair start wins
    // exactly four contexts and the all-law start none.
    let (mut largest_dag, mut largest_tree, mut largest_reach) = (0, 0, 0);
    let (mut pair_wins, mut full_wins) = (0, 0);
    for interface in INTERFACES {
        for goal in goals() {
            let sweep = enumerate_context(interface, goal);
            let synthesized = synthesize_winners(&sweep, interface, goal);
            for (&masks, family) in &synthesized {
                assert!(family.dag.used <= 15 && family.tree.used <= 49, "{masks:?}");
                largest_dag = largest_dag.max(family.dag.used);
                largest_tree = largest_tree.max(family.tree.used);
                largest_reach = largest_reach.max(family.winning_reach);
                for row in rows() {
                    let ctx = context(row, interface, goal);
                    let start = family_from_masks(masks);
                    assert_eq!(
                        check_positive(&family.dag, ctx, Sharing::Dag, start),
                        Verdict::Accepted(family.rank),
                        "{row:?} {interface:?} {goal:?} {masks:?}"
                    );
                    assert_eq!(
                        check_positive(&family.tree, ctx, Sharing::Tree, start),
                        Verdict::Accepted(family.rank)
                    );
                }
            }
            for &(sample, name, start, rank) in &sweep.starts {
                let measured = rank.map(|rank| {
                    let family = &synthesized[&start];
                    (rank, family.dag.used, family.tree.used)
                });
                assert_eq!(
                    measured,
                    winning_subset(goal, name),
                    "{interface:?} {goal:?} {sample} {name}"
                );
                pair_wins += usize::from(sample == 0 && name == "FA" && rank.is_some());
                full_wins += usize::from(name == "FAD" && rank.is_some());
            }
        }
    }
    assert_eq!((pair_wins, full_wins), (4, 0));
    assert_eq!((largest_dag, largest_tree, largest_reach), (15, 49, 41));
}

/// The RQ32 rank DAG of each context's representative winning start.
fn rank_dag(interface: Interface, goal: Goal) -> RankFixture {
    match (interface, goal) {
        (Interface::Rich, Goal::IdentifyRegime) => RICH_RANK_IDENTIFY_REGIME,
        (Interface::Rich, Goal::AssertRegime(Model::Frozen)) => RICH_RANK_ASSERT_FROZEN,
        (Interface::Rich, Goal::AssertRegime(Model::Assimilation)) => RICH_RANK_ASSERT_ASSIMILATION,
        (Interface::Rich, Goal::AssertRegime(Model::Disturbed)) => RICH_RANK_ASSERT_DISTURBED,
        (Interface::Rich, Goal::IdentifyLean) => RICH_RANK_IDENTIFY_LEAN,
        (Interface::Rich, Goal::AssertLean(Ἔλλειψις)) => RICH_RANK_ASSERT_DEFICIENCY,
        (Interface::Rich, Goal::AssertLean(Μέσον)) => RICH_RANK_ASSERT_MEAN,
        (Interface::Rich, Goal::AssertLean(Ὑπερβολή)) => RICH_RANK_ASSERT_EXCESS,
        (Interface::Coarse, Goal::IdentifyRegime) => COARSE_RANK_IDENTIFY_REGIME,
        (Interface::Coarse, Goal::AssertRegime(Model::Frozen)) => COARSE_RANK_ASSERT_FROZEN,
        (Interface::Coarse, Goal::AssertRegime(Model::Assimilation)) => {
            COARSE_RANK_ASSERT_ASSIMILATION
        }
        (Interface::Coarse, Goal::AssertRegime(Model::Disturbed)) => COARSE_RANK_ASSERT_DISTURBED,
        (Interface::Coarse, Goal::IdentifyLean) => COARSE_RANK_IDENTIFY_LEAN,
        (Interface::Coarse, Goal::AssertLean(Ἔλλειψις)) => COARSE_RANK_ASSERT_DEFICIENCY,
        (Interface::Coarse, Goal::AssertLean(Μέσον)) => COARSE_RANK_ASSERT_MEAN,
        (Interface::Coarse, Goal::AssertLean(Ὑπερβολή)) => COARSE_RANK_ASSERT_EXCESS,
    }
}

#[test]
fn the_rank_fixtures_are_the_synthesizer_s_dags_in_all_sixteen_contexts() {
    // The pair for both identifications, the matching singleton for each law
    // assertion, the Assimilation singleton for each lean assertion.
    let (frozen, assimilation, disturbed) = family_mask(full(Τριάς::Ἀνδρεία));
    for interface in INTERFACES {
        let mut sizes = Vec::new();
        for goal in goals() {
            let fixture = rank_dag(interface, goal);
            let expected = match goal {
                Goal::IdentifyRegime | Goal::IdentifyLean => (frozen, assimilation, 0),
                Goal::AssertRegime(Model::Frozen) => (frozen, 0, 0),
                Goal::AssertRegime(Model::Disturbed) => (0, 0, disturbed),
                Goal::AssertRegime(Model::Assimilation) | Goal::AssertLean(_) => {
                    (0, assimilation, 0)
                }
            };
            assert_eq!(fixture.start, expected);
            let certificate = rank_fixture(fixture.nodes);
            let (synthesized, beliefs) = synthesize_dag(fixture.start, interface, goal).unwrap();
            assert_eq!(certificate, synthesized, "{interface:?} {goal:?}");
            assert_eq!(beliefs[0], fixture.start);
            let ranks = attractor(fixture.start, interface, goal);
            assert_eq!(ranks[&fixture.start].0, fixture.height);
            for row in rows() {
                let ctx = context(row, interface, goal);
                let start = family_from_masks(fixture.start);
                assert_eq!(
                    check_positive(&certificate, ctx, Sharing::Dag, start),
                    Verdict::Accepted(fixture.height)
                );
            }
            sizes.push((certificate.used, fixture.height));
        }
        // In the order of `goals()`.
        let expected = [
            (15, 3),
            (4, 1),
            (1, 0),
            (1, 0),
            (1, 0),
            (5, 2),
            (6, 2),
            (5, 2),
        ];
        assert_eq!(sizes, expected);
    }
}

#[test]
fn shorter_dags_at_height_four_are_accepted_from_the_pair() {
    // RQ32 §10: these refute node-minimality of the rank policy, not
    // height-minimality. Both have fewer nodes than its 15, and both are higher
    // than the height 3 it attains, the pair's least rank.
    let start = family_mask(pair(Τριάς::Ἀνδρεία));
    for (interface, nodes) in [
        (Interface::Rich, &RICH_LONGER[..]),
        (Interface::Coarse, &COARSE_LONGER[..]),
    ] {
        let certificate = rank_fixture(nodes);
        let (rank_dag, _) = synthesize_dag(start, interface, Goal::IdentifyRegime).unwrap();
        let expected = match interface {
            Interface::Rich => 12,
            Interface::Coarse => 14,
        };
        assert_eq!((certificate.used, rank_dag.used), (expected, 15));
        // The root pulls toward deficiency where the rank policy pulls nothing.
        assert_eq!(certificate.nodes[0].input, Some(Ἕλξις::ΠρὸςἜλλειψιν));
        assert_eq!(rank_dag.nodes[0].input, None);
        for row in rows() {
            let ctx = regime(row, interface);
            assert_eq!(
                check_positive(&certificate, ctx, Sharing::Dag, pair(row)),
                Verdict::Accepted(4)
            );
            assert_eq!(
                check_positive(&rank_dag, ctx, Sharing::Dag, pair(row)),
                Verdict::Accepted(3)
            );
        }
    }
}

/// The RQ27 selected-support traps of the all-law start, from the fully
/// unknown start and from the mean startup sample.
fn selected_fixture(
    interface: Interface,
    goal: Goal,
) -> (&'static [FixtureRow], &'static [FixtureRow]) {
    match (interface, goal) {
        (Interface::Rich, Goal::IdentifyRegime) => (
            &RICH_SELECTED_IDENTIFY_REGIME_UNKNOWN,
            &RICH_SELECTED_IDENTIFY_REGIME_SAMPLED,
        ),
        (Interface::Rich, Goal::AssertRegime(Model::Frozen)) => (
            &RICH_SELECTED_ASSERT_FROZEN_UNKNOWN,
            &RICH_SELECTED_ASSERT_FROZEN_SAMPLED,
        ),
        (Interface::Rich, Goal::AssertRegime(Model::Assimilation)) => (
            &RICH_SELECTED_ASSERT_ASSIMILATION_UNKNOWN,
            &RICH_SELECTED_ASSERT_ASSIMILATION_SAMPLED,
        ),
        (Interface::Rich, Goal::AssertRegime(Model::Disturbed)) => (
            &RICH_SELECTED_ASSERT_DISTURBED_UNKNOWN,
            &RICH_SELECTED_ASSERT_DISTURBED_SAMPLED,
        ),
        (Interface::Rich, Goal::IdentifyLean) => (
            &RICH_SELECTED_IDENTIFY_LEAN_UNKNOWN,
            &RICH_SELECTED_IDENTIFY_LEAN_SAMPLED,
        ),
        (Interface::Rich, Goal::AssertLean(Ἔλλειψις)) => (
            &RICH_SELECTED_ASSERT_DEFICIENCY_UNKNOWN,
            &RICH_SELECTED_ASSERT_DEFICIENCY_SAMPLED,
        ),
        (Interface::Rich, Goal::AssertLean(Μέσον)) => (
            &RICH_SELECTED_ASSERT_MEAN_UNKNOWN,
            &RICH_SELECTED_ASSERT_MEAN_SAMPLED,
        ),
        (Interface::Rich, Goal::AssertLean(Ὑπερβολή)) => (
            &RICH_SELECTED_ASSERT_EXCESS_UNKNOWN,
            &RICH_SELECTED_ASSERT_EXCESS_SAMPLED,
        ),
        (Interface::Coarse, Goal::IdentifyRegime) => (
            &COARSE_SELECTED_IDENTIFY_REGIME_UNKNOWN,
            &COARSE_SELECTED_IDENTIFY_REGIME_SAMPLED,
        ),
        (Interface::Coarse, Goal::AssertRegime(Model::Frozen)) => (
            &COARSE_SELECTED_ASSERT_FROZEN_UNKNOWN,
            &COARSE_SELECTED_ASSERT_FROZEN_SAMPLED,
        ),
        (Interface::Coarse, Goal::AssertRegime(Model::Assimilation)) => (
            &COARSE_SELECTED_ASSERT_ASSIMILATION_UNKNOWN,
            &COARSE_SELECTED_ASSERT_ASSIMILATION_SAMPLED,
        ),
        (Interface::Coarse, Goal::AssertRegime(Model::Disturbed)) => (
            &COARSE_SELECTED_ASSERT_DISTURBED_UNKNOWN,
            &COARSE_SELECTED_ASSERT_DISTURBED_SAMPLED,
        ),
        (Interface::Coarse, Goal::IdentifyLean) => (
            &COARSE_SELECTED_IDENTIFY_LEAN_UNKNOWN,
            &COARSE_SELECTED_IDENTIFY_LEAN_SAMPLED,
        ),
        (Interface::Coarse, Goal::AssertLean(Ἔλλειψις)) => (
            &COARSE_SELECTED_ASSERT_DEFICIENCY_UNKNOWN,
            &COARSE_SELECTED_ASSERT_DEFICIENCY_SAMPLED,
        ),
        (Interface::Coarse, Goal::AssertLean(Μέσον)) => (
            &COARSE_SELECTED_ASSERT_MEAN_UNKNOWN,
            &COARSE_SELECTED_ASSERT_MEAN_SAMPLED,
        ),
        (Interface::Coarse, Goal::AssertLean(Ὑπερβολή)) => (
            &COARSE_SELECTED_ASSERT_EXCESS_UNKNOWN,
            &COARSE_SELECTED_ASSERT_EXCESS_SAMPLED,
        ),
    }
}

/// RQ27's fully unknown startup: every state of every law possible.
const UNKNOWN: FamilyMask = (511, 511, 511);

/// RQ27 §6.1: the computed universal bound of the selected support.
const SELECTED_BOUND: u8 = 19;

#[test]
fn selected_traps_are_the_report_s_in_all_sixteen_contexts() {
    // RQ27 §6.6. Invariants: the producer reproduces the report's file from
    // the unknown start and the catalogue's tail from the mean sample, row for
    // row; both are accepted on every row; the whole reachable complement fits
    // only the two goals whose losing region is 49 or 60 families.
    for interface in INTERFACES {
        let mut sizes = Vec::new();
        for goal in goals() {
            let (unknown, sampled) = selected_fixture(interface, goal);
            for (masks, fixture) in [
                (UNKNOWN, unknown),
                (family_mask(full(Τριάς::Ἀνδρεία)), sampled),
            ] {
                let trap = trap_fixture(fixture);
                assert_eq!(fixture[0].masks, masks);
                assert_eq!(
                    synthesize_selected_trap(masks, interface, goal),
                    Some(trap),
                    "{interface:?} {goal:?} {masks:?}"
                );
                for row in rows() {
                    let ctx = context(row, interface, goal);
                    assert_eq!(
                        check_trap(&trap, ctx, family_from_masks(masks)),
                        TrapVerdict::Accepted
                    );
                }
            }
            // The two conventions differ only in the start's belief (RQ27 Q1).
            let shape = |rows: &[FixtureRow]| -> Vec<_> {
                rows.iter()
                    .skip(1)
                    .map(|row| (row.masks, row.cells))
                    .collect()
            };
            assert_eq!(shape(unknown), shape(sampled));
            assert_eq!(unknown[0].cells, sampled[0].cells);
            let whole = synthesize_trap(family_mask(full(Τριάς::Ἀνδρεία)), interface, goal);
            sizes.push((unknown.len(), whole.map(|trap| trap.used)));
        }
        // In the order of `goals()`.
        let expected = match interface {
            Interface::Rich => [
                (9, Some(49)),
                (11, Some(29)),
                (8, None),
                (8, None),
                (9, Some(49)),
                (7, Some(55)),
                (6, Some(57)),
                (7, Some(55)),
            ],
            Interface::Coarse => [
                (4, Some(60)),
                (11, Some(29)),
                (13, None),
                (13, None),
                (4, Some(60)),
                (11, None),
                (12, Some(63)),
                (11, None),
            ],
        };
        assert_eq!(sizes, expected, "{interface:?}");
    }
}

/// One context's losing families: those the law-subset starts reach at
/// every startup sample that no layer holds, each with the number of losing
/// families it reaches.
fn enumerate_losers(sweep: &ContextSweep, interface: Interface) -> BTreeMap<FamilyMask, usize> {
    let mut arena = BTreeSet::new();
    for &(_, _, start, _) in &sweep.starts {
        arena.extend(oracle_family_graph(start, interface));
    }
    arena
        .into_iter()
        .filter(|masks| !sweep.winners.contains_key(masks))
        .map(|masks| {
            let reach = oracle_family_graph(masks, interface)
                .iter()
                .filter(|next| !sweep.winners.contains_key(next))
                .count();
            (masks, reach)
        })
        .collect()
}

/// A losing family's selected-support trap and, where it fits, the trap of
/// its whole reachable losing region.
struct Trapped {
    selected: Trap,
    whole: Option<Trap>,
}

fn synthesize_losers(
    losers: &BTreeMap<FamilyMask, usize>,
    winners: &BTreeMap<FamilyMask, u8>,
    interface: Interface,
    goal: Goal,
) -> BTreeMap<FamilyMask, Trapped> {
    losers
        .keys()
        .map(|&masks| {
            let selected =
                select_trap(masks, interface, |next| !winners.contains_key(next)).unwrap();
            let whole = synthesize_trap(masks, interface, goal);
            (masks, Trapped { selected, whole })
        })
        .collect()
}

#[test]
fn selected_traps_are_accepted_from_every_losing_family() {
    // RQ27 §5.1, E1 and E2. Invariants: every losing family the law-subset
    // starts reach at any startup sample has a selected-support trap that the
    // checker accepts on every row, with at most the report's 19 rows and at
    // most its reachable losing region; its rows are distinct and losing; the
    // whole-region trap is accepted exactly where that region fits 64 rows.
    let mut largest = Vec::new();
    let mut examined = 0;
    for interface in INTERFACES {
        for goal in goals() {
            let sweep = enumerate_context(interface, goal);
            let losers = enumerate_losers(&sweep, interface);
            let traps = synthesize_losers(&losers, &sweep.winners, interface, goal);
            let mut most = 0;
            for (&masks, trapped) in &traps {
                let selected = &trapped.selected;
                let used = usize::from(selected.used);
                assert!(
                    selected.used <= SELECTED_BOUND,
                    "{interface:?} {goal:?} {masks:?}"
                );
                assert!(used <= losers[&masks]);
                let members: BTreeSet<_> = selected.rows[..used]
                    .iter()
                    .map(|row| family_mask(row.family))
                    .collect();
                assert_eq!(members.len(), used);
                assert!(members.iter().all(|member| losers.contains_key(member)));
                assert_eq!(trapped.whole.is_some(), losers[&masks] <= CAPACITY);
                for row in rows() {
                    let ctx = context(row, interface, goal);
                    let start = family_from_masks(masks);
                    assert_eq!(check_trap(selected, ctx, start), TrapVerdict::Accepted);
                    if let Some(whole) = &trapped.whole {
                        assert_eq!(usize::from(whole.used), losers[&masks]);
                        assert_eq!(check_trap(whole, ctx, start), TrapVerdict::Accepted);
                    }
                }
                most = most.max(selected.used);
                examined += 1;
            }
            largest.push(most);
        }
    }
    // Rich then coarse, each in the order of `goals()`; the rich and coarse
    // maxima 11 and 15 are the report's over the all-law closure (§6.6).
    assert_eq!(examined, 1372);
    assert_eq!(
        largest,
        [11, 11, 9, 9, 11, 7, 8, 7, 15, 11, 13, 13, 15, 11, 12, 11]
    );
}

/// RQ27 Q1's canonical sources: each nonempty triple of current marginals,
/// placed at the mean old lean.
fn canonical_sources() -> impl Iterator<Item = FamilyMask> {
    (1_u16..512).map(|bits| ((bits & 7) << 3, (bits >> 3 & 7) << 3, (bits >> 6 & 7) << 3))
}

/// The closure of every canonical source under the interface: RQ27's 599 rich
/// and 705 coarse families.
fn canonical_arena(interface: Interface) -> BTreeSet<FamilyMask> {
    let mut arena = BTreeSet::new();
    for source in canonical_sources() {
        if !arena.contains(&source) {
            arena.extend(oracle_family_graph(source, interface));
        }
    }
    arena
}

/// RQ27 §6.2, by context in the order of `goals()`: the per-goal universal
/// bound, one plus the selected tail of a canonical source.
fn report_bound(interface: Interface) -> [u8; 8] {
    match interface {
        Interface::Rich => [12, 15, 15, 10, 19, 8, 10, 8],
        Interface::Coarse => [19, 15, 18, 15, 19, 14, 13, 13],
    }
}

#[test]
fn selected_traps_from_every_canonical_source_fit_the_report_s_bound() {
    // RQ27 §6.1, §6.2. Invariants: the closure of the 511 canonical sources
    // has the report's 599 and 705 families; every losing source's selected
    // trap is accepted on every row; the largest per goal is exactly the
    // report's bound, at most 19. Every other family of a source's fiber has
    // the source's trap with itself prepended, one row more (RQ40,
    // `MarginalTransport.trap_prepend`); a bound without that row is not
    // checked here.
    for interface in INTERFACES {
        let arena = canonical_arena(interface);
        assert_eq!(
            arena.len(),
            if interface == Interface::Rich {
                599
            } else {
                705
            }
        );
        let mut largest = Vec::new();
        for goal in goals() {
            let ranks = layers(&arena, interface, goal);
            let mut most = 0;
            for source in canonical_sources().filter(|source| !ranks.contains_key(source)) {
                let trap =
                    select_trap(source, interface, |masks| !ranks.contains_key(masks)).unwrap();
                for row in rows() {
                    let ctx = context(row, interface, goal);
                    assert_eq!(
                        check_trap(&trap, ctx, family_from_masks(source)),
                        TrapVerdict::Accepted
                    );
                }
                most = most.max(trap.used);
            }
            largest.push(most);
        }
        assert_eq!(largest, report_bound(interface), "{interface:?}");
        assert_eq!(largest.iter().max(), Some(&SELECTED_BOUND));
    }
}

/// RQ40: the current marginal of a family, one three-bit set of current leans
/// per law.
fn marginal(masks: FamilyMask) -> FamilyMask {
    let current = |mask: u16| (mask | mask >> 3 | mask >> 6) & 7;
    (current(masks.0), current(masks.1), current(masks.2))
}

/// RQ40 §16: three members of a family's fiber, every state moved to the
/// deficiency old lean, to the excess old lean, and to all three.
fn alternative_fibers(masks: FamilyMask) -> [FamilyMask; 3] {
    let (frozen, assimilation, disturbed) = marginal(masks);
    let place = |old: fn(u16) -> u16| (old(frozen), old(assimilation), old(disturbed));
    [
        place(|set| set),
        place(|set| set << 6),
        place(|set| set | set << 3 | set << 6),
    ]
}

/// RQ40 `trap_prepend`: `start` as a new row 0 with row 0's cells, every
/// destination one row later. Recurrent rows keep the canonical source.
fn prepend_trap(trap: &Trap, start: Family) -> Trap {
    let used = usize::from(trap.used);
    assert!(used < CAPACITY);
    let mut prepended = *trap;
    prepended.rows[1..=used].copy_from_slice(&trap.rows[..used]);
    prepended.rows[0].family = start;
    for row in &mut prepended.rows[..=used] {
        for cell in &mut row.cells {
            cell.1 += 1;
        }
    }
    prepended.used += 1;
    prepended
}

/// `start` in place of row 0, as many rows; sound only when no cell returns
/// to row 0.
fn reroot_trap(trap: &Trap, start: Family) -> Trap {
    let mut rerooted = *trap;
    rerooted.rows[0].family = start;
    rerooted
}

/// RQ40 E1: the families reached from a source under every rank-decreasing
/// input, goals not expanded; every rank selector's support lies inside.
fn envelope(source: FamilyMask, ranks: &Ranks, interface: Interface) -> BTreeSet<FamilyMask> {
    let mut reached = BTreeSet::from([source]);
    let mut pending = vec![source];
    while let Some(masks) = pending.pop() {
        let rank = ranks[&masks].0;
        if rank == 0 {
            continue;
        }
        for applied in INPUTS {
            let successors = oracle_successors(masks, applied, interface);
            let decreasing = !successors.is_empty()
                && successors
                    .values()
                    .all(|next| ranks.get(next).is_some_and(|&(lower, _)| lower < rank));
            if decreasing {
                for next in successors.into_values() {
                    if reached.insert(next) {
                        pending.push(next);
                    }
                }
            }
        }
    }
    reached
}

#[test]
fn rank_dags_are_accepted_across_the_current_marginal() {
    // RQ40 Route A, B2, E1. Invariants: every winning canonical source's rank
    // DAG, unchanged, is accepted at the source's rank from the source and
    // from three members of its fiber on every row, since no node carries a
    // family; of the 510 winning source contexts the largest DAG has the
    // report's 15 nodes and the largest rank-decreasing envelope its 22
    // families.
    let (mut winners, mut largest, mut widest) = (0, 0, 0);
    for interface in INTERFACES {
        let arena = canonical_arena(interface);
        for goal in goals() {
            let ranks = layers(&arena, interface, goal);
            for source in canonical_sources().filter(|source| ranks.contains_key(source)) {
                let (dag, _) = synthesize_dag(source, interface, goal).unwrap();
                let rank = ranks[&source].0;
                for start in [source].into_iter().chain(alternative_fibers(source)) {
                    assert_eq!(marginal(start), marginal(source));
                    for row in rows() {
                        let ctx = context(row, interface, goal);
                        assert_eq!(
                            check_positive(&dag, ctx, Sharing::Dag, family_from_masks(start)),
                            Verdict::Accepted(rank),
                            "{row:?} {interface:?} {goal:?} {source:?} {start:?}"
                        );
                    }
                }
                largest = largest.max(dag.used);
                widest = widest.max(envelope(source, &ranks, interface).len());
                winners += 1;
            }
        }
    }
    assert_eq!((winners, largest, widest), (510, 15, 22));
}

#[test]
fn selected_traps_are_accepted_across_the_current_marginal() {
    // RQ40 `trap_prepend`, N1, N2. Invariants: every losing canonical source's
    // selected trap with a fiber member prepended is accepted from that member
    // on every row; rerooted in place it is accepted exactly when no cell
    // returns to row 0, and otherwise rejected at a destination, since that
    // cell's successor is the canonical source itself. Of the 7,666 losing
    // source contexts 86 recur; a prepended trap has at most 20 rows, and the
    // cheaper lift, rerooting where no cell recurs, at most 19.
    let (mut losers, mut prepended_most, mut lifted_most) = (0, 0, 0);
    let mut recurrent = Vec::new();
    for interface in INTERFACES {
        let mut returning = 0;
        let arena = canonical_arena(interface);
        for goal in goals() {
            let ranks = layers(&arena, interface, goal);
            for source in canonical_sources().filter(|source| !ranks.contains_key(source)) {
                let trap =
                    select_trap(source, interface, |masks| !ranks.contains_key(masks)).unwrap();
                let used = usize::from(trap.used);
                let recurs = trap.rows[..used]
                    .iter()
                    .any(|row| row.cells.iter().any(|&(_, destination)| destination == 0));
                for start in alternative_fibers(source) {
                    let family = family_from_masks(start);
                    let prepended = prepend_trap(&trap, family);
                    let rerooted = reroot_trap(&trap, family);
                    for row in rows() {
                        let ctx = context(row, interface, goal);
                        assert_eq!(
                            check_trap(&prepended, ctx, family),
                            TrapVerdict::Accepted,
                            "{row:?} {interface:?} {goal:?} {source:?} {start:?}"
                        );
                        let verdict = check_trap(&rerooted, ctx, family);
                        if recurs {
                            assert!(matches!(verdict, TrapVerdict::DestinationMismatch(..)));
                        } else {
                            assert_eq!(verdict, TrapVerdict::Accepted);
                        }
                    }
                }
                losers += 1;
                returning += usize::from(recurs);
                prepended_most = prepended_most.max(trap.used + 1);
                lifted_most = lifted_most.max(trap.used + u8::from(recurs));
            }
        }
        recurrent.push(returning);
    }
    // Rich then coarse; the report's own selector has 41 and 41.
    assert_eq!(
        (losers, recurrent, prepended_most, lifted_most),
        (7666, vec![40, 46], 20, 19)
    );
}

#[test]
fn the_report_s_trap_mutants_are_rejected() {
    // RQ27 §11.4: three mutants of the rich all-law identification trap and
    // one trap reused under the wrong goal, cells in the harness order (the
    // report's input -1 is position 1).
    let original = trap_fixture(&RICH_SELECTED_IDENTIFY_REGIME_UNKNOWN);
    let start = family_from_masks(UNKNOWN);
    let disturbed = trap_fixture(&RICH_DISTURBED_ASSERT_FROZEN);
    let disturbed_start = family_from_masks((0, 0, 511));
    for row in rows() {
        let ctx = regime(row, Interface::Rich);
        assert_eq!(check_trap(&original, ctx, start), TrapVerdict::Accepted);
        // A non-root row's Frozen mask gains its first state.
        let mut changed = original;
        changed.rows[1].family.frozen.old_deficiency.deficiency ^= true;
        assert_eq!(
            check_trap(&changed, ctx, start),
            TrapVerdict::DestinationMismatch(0, 1)
        );
        // The root's input -1 cites an in-range report it cannot receive.
        let unadmitted = (0..width(Interface::Rich))
            .find(|&slot| successor_at(row, Interface::Rich, start, deficiency(), slot).is_none())
            .unwrap();
        let mut changed = original;
        changed.rows[0].cells[1].0 = unadmitted;
        assert_eq!(
            check_trap(&changed, ctx, start),
            TrapVerdict::EmptySuccessor(0, 1)
        );
        // The same cell's destination moves to the next row.
        let mut changed = original;
        changed.rows[0].cells[1].1 = (changed.rows[0].cells[1].1 + 1) % changed.used;
        assert_eq!(
            check_trap(&changed, ctx, start),
            TrapVerdict::DestinationMismatch(0, 1)
        );
        // A known-Disturbed start loses Frozen's assertion but names Disturbed.
        let frozen = context(row, Interface::Rich, Goal::AssertRegime(Model::Frozen));
        let named = context(row, Interface::Rich, Goal::AssertRegime(Model::Disturbed));
        assert_eq!(
            check_trap(&disturbed, frozen, disturbed_start),
            TrapVerdict::Accepted
        );
        assert_eq!(
            check_trap(&disturbed, named, disturbed_start),
            TrapVerdict::TerminalRow(0)
        );
    }
}

fn deficiency() -> Option<Ἕλξις> {
    Some(Ἕλξις::ΠρὸςἜλλειψιν)
}
