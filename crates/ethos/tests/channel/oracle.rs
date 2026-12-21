use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::*;

/// (εἶδος, ἕλξις, ἀναμονή)· ἠρεμία (0, 0, 0), ἐπιβολή (1, u, j), ἀγγελία (2, 0, j).
type OraclePhase = (u8, i8, u8);
/// (παλαιά, νῦν, ἐκκρεμές)· 0 οὐδέν, 1 νῦν, 2 πρότερον.
type OracleHidden = (i8, i8, u8);
type OracleChannel = (OraclePhase, OracleHidden);
type Key = (OraclePhase, u32);
type FamilyKey = (OraclePhase, [u32; 3]);

const LEANS: [i8; 3] = [-1, 0, 1];
const MODELS: [Law; 3] = [Law::Frozen, Law::Assimilation, Law::Disturbed];
const ALPHABET: usize = 13;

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

fn pull_number(value: Option<Ἕλξις>) -> i8 {
    match value {
        None => 0,
        Some(Ἕλξις::ΠρὸςἜλλειψιν) => -1,
        Some(Ἕλξις::ΠρὸςὙπερβολήν) => 1,
    }
}

fn rows() -> Vec<Τριάς> {
    ethos::ἦθος::ΠΑΣΑΙ_ΑΙ_ΑΡΕΤΑΙ
        .into_iter()
        .filter_map(|row| row.τριάς())
        .collect()
}

fn stage(value: u8) -> Option<Sampling> {
    match value {
        0 => None,
        1 => Some(Sampling::Now),
        2 => Some(Sampling::OneBack),
        _ => panic!("outside the declared pending stages"),
    }
}

fn phase(value: OraclePhase) -> Phase {
    match value {
        (0, _, _) => Phase::Idle,
        (1, u, j) => Phase::Command(pull(u), j),
        (2, _, j) => Phase::Report(j),
        _ => panic!("outside the declared phases"),
    }
}

fn phase_number(value: Phase) -> OraclePhase {
    match value {
        Phase::Idle => (0, 0, 0),
        Phase::Command(u, j) => (1, pull_number(u), j),
        Phase::Report(j) => (2, 0, j),
    }
}

fn hidden((old, current, pending): OracleHidden) -> Hidden {
    Hidden {
        plant: State {
            old: lean(old),
            current: lean(current),
        },
        pending: stage(pending),
    }
}

fn hiddens() -> Vec<OracleHidden> {
    let mut result = Vec::new();
    for pending in 0..3 {
        for old in LEANS {
            for current in LEANS {
                result.push((old, current, pending));
            }
        }
    }
    result
}

/// Πᾶν περιεστός, καὶ ἀναμοναὶ μιᾷ πέρα τοῦ ὅρου, ἵνα καὶ οἱ ὅροι ἐλέγχωνται.
fn phases() -> Vec<OraclePhase> {
    let mut result = vec![(0, 0, 0)];
    for u in LEANS {
        for j in 0..3 {
            result.push((1, u, j));
        }
    }
    for j in 0..3 {
        result.push((2, 0, j));
    }
    result
}

fn bit(hidden: OracleHidden) -> u32 {
    let (old, current, pending) = hidden;
    let index = u32::from(pending) * 9 + u32::try_from((old + 1) * 3 + current + 1).unwrap();
    1 << index
}

fn mask(belief: Belief) -> u32 {
    hiddens()
        .into_iter()
        .filter(|&h| contains(belief, hidden(h)))
        .map(bit)
        .sum()
}

fn set_of(mask: u32) -> BTreeSet<OracleHidden> {
    hiddens()
        .into_iter()
        .filter(|&h| mask & bit(h) != 0)
        .collect()
}

fn plant_of(mask: u32) -> Plant {
    let row = |offset: u32| LeanSet {
        deficiency: mask & (1 << offset) != 0,
        mean: mask & (1 << (offset + 1)) != 0,
        excess: mask & (1 << (offset + 2)) != 0,
    };
    Plant {
        old_deficiency: row(0),
        old_mean: row(3),
        old_excess: row(6),
    }
}

fn belief_of(mask: u32) -> Belief {
    Belief {
        quiescent: plant_of(mask & 0x1ff),
        now: plant_of((mask >> 9) & 0x1ff),
        one_back: plant_of((mask >> 18) & 0x1ff),
    }
}

/// Ὁ τῆς συναλλαγῆς κατάλογος, χωρὶς τοῦ `step` γεγραμμένος (§3.9)· πέμψις
/// ἐξ ἠρεμίας, ἀναμονὴ ἐντὸς τοῦ ὅρου, ἐφαρμογὴ μετὰ νέου κρυπτοῦ σταδίου,
/// ἀναμονὴ ἐντὸς τοῦ ὅρου, λῆψις τοῦ (σταδίου, ῥοπῆς).
fn oracle_edges(model: Law, row: Τριάς) -> BTreeSet<(OracleChannel, usize, OracleChannel)> {
    let mut edges = BTreeSet::new();
    for source_phase in phases() {
        for (old, current, pending) in hiddens() {
            let source = (source_phase, (old, current, pending));
            match source_phase {
                (0, _, _) if pending == 0 => {
                    for u in LEANS {
                        let index = microevent_index(Microevent::Send(pull(u)));
                        edges.insert((source, index, ((1, u, 0), (old, current, 0))));
                    }
                }
                (1, u, j) if pending == 0 => {
                    if j < 1 {
                        edges.insert((source, 3, ((1, u, j + 1), (old, current, 0))));
                    }
                    let output = (current + u).clamp(-1, 1);
                    let nexts: Vec<i8> = match model {
                        Law::Frozen => vec![current],
                        Law::Assimilation => vec![output],
                        Law::Disturbed => LEANS.iter().map(|w| (output + w).clamp(-1, 1)).collect(),
                    };
                    let index =
                        microevent_index(Microevent::Apply(row.κατὰ_κατάστασιν(lean(output))));
                    for next in nexts {
                        for fresh in [1, 2] {
                            edges.insert((source, index, ((2, 0, 0), (current, next, fresh))));
                        }
                    }
                }
                (2, _, j) if pending != 0 => {
                    if j < 1 {
                        edges.insert((source, 3, ((2, 0, j + 1), (old, current, pending))));
                    }
                    let value = if pending == 1 { current } else { old };
                    let sample = Sample {
                        stage: stage(pending).unwrap(),
                        lean: lean(value),
                    };
                    let index = microevent_index(Microevent::Receive(sample));
                    edges.insert((source, index, ((0, 0, 0), (old, current, 0))));
                }
                _ => {}
            }
        }
    }
    edges
}

fn event(row: Τριάς, index: usize) -> Microevent {
    microevent_at(row, index).expect("inside the thirteen-symbol alphabet")
}

#[test]
fn alphabet_index_and_lookup_are_a_bijection_of_thirteen_symbols() {
    for row in rows() {
        for index in 0..ALPHABET {
            assert_eq!(microevent_index(event(row, index)), index);
        }
        assert_eq!(microevent_at(row, ALPHABET), None);
    }
}

#[test]
fn realization_matches_integer_composition_for_every_triad() {
    for row in rows() {
        for current in LEANS {
            for applied in LEANS {
                assert_eq!(
                    realize(row, lean(current), pull(applied)),
                    row.κατὰ_κατάστασιν(lean((current + applied).clamp(-1, 1)))
                );
            }
        }
    }
}

#[test]
fn step_is_exactly_the_declared_transaction_relation() {
    let row = Τριάς::Ἀνδρεία;
    for model in MODELS {
        let expected = oracle_edges(model, row);
        for source_phase in phases() {
            for source_hidden in hiddens() {
                let source = Channel {
                    phase: phase(source_phase),
                    hidden: hidden(source_hidden),
                };
                for index in 0..ALPHABET {
                    for target_phase in phases() {
                        for target_hidden in hiddens() {
                            let target = Channel {
                                phase: phase(target_phase),
                                hidden: hidden(target_hidden),
                            };
                            let edge = (
                                (source_phase, source_hidden),
                                index,
                                (target_phase, target_hidden),
                            );
                            assert_eq!(
                                step(model, row, source, event(row, index), target),
                                expected.contains(&edge),
                                "{model:?} {edge:?}"
                            );
                            if expected.contains(&edge) {
                                assert_eq!(advance(source.phase, event(row, index)), target.phase);
                            }
                        }
                    }
                }
            }
        }
    }
}

fn image(
    edges: &BTreeSet<(OracleChannel, usize, OracleChannel)>,
    source_phase: OraclePhase,
    belief: &BTreeSet<OracleHidden>,
    index: usize,
) -> BTreeSet<OracleChannel> {
    edges
        .iter()
        .filter(|(source, label, _)| {
            source.0 == source_phase && *label == index && belief.contains(&source.1)
        })
        .map(|&(_, _, target)| target)
        .collect()
}

fn check_update(
    model: Law,
    row: Τριάς,
    edges: &BTreeSet<(OracleChannel, usize, OracleChannel)>,
    source_phase: OraclePhase,
    belief_mask: u32,
) {
    let session = Session {
        model,
        row,
        phase: phase(source_phase),
        belief: belief_of(belief_mask),
    };
    assert_eq!(mask(session.belief), belief_mask);
    for index in 0..ALPHABET {
        let next = consume(session, event(row, index));
        let expected = image(edges, source_phase, &set_of(belief_mask), index);
        let actual: BTreeSet<OracleChannel> = set_of(mask(next.belief))
            .into_iter()
            .map(|h| (phase_number(next.phase), h))
            .collect();
        assert_eq!(
            actual, expected,
            "{model:?} {source_phase:?} {belief_mask:#x} {index}"
        );
        assert_eq!(next.model, model);
        assert_eq!(next.row, row);
    }
}

#[test]
fn update_is_the_relational_image_on_every_quiescent_and_report_fiber() {
    let row = Τριάς::Σωφροσύνη;
    for model in MODELS {
        let edges = oracle_edges(model, row);
        for source_phase in phases() {
            for low in 0..512_u32 {
                let shifted = match source_phase.0 {
                    2 => [
                        low << 9,
                        low << 18,
                        (low << 9) | ((low.reverse_bits() >> 23) << 18),
                    ],
                    _ => [low, low, low],
                };
                for belief_mask in shifted {
                    check_update(model, row, &edges, source_phase, belief_mask);
                }
            }
        }
    }
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Graph {
    beliefs: BTreeSet<Key>,
    edges: BTreeSet<(Key, usize, Key)>,
}

impl Graph {
    fn concrete(&self) -> BTreeSet<OracleChannel> {
        self.beliefs
            .iter()
            .flat_map(|&(p, m)| set_of(m).into_iter().map(move |h| (p, h)))
            .collect()
    }

    fn in_phase(&self, kind: u8) -> (usize, usize, usize) {
        let concrete = self
            .concrete()
            .into_iter()
            .filter(|c| c.0.0 == kind)
            .count();
        let beliefs = self.beliefs.iter().filter(|b| b.0.0 == kind).count();
        let edges = self.edges.iter().filter(|e| e.0.0.0 == kind).count();
        (concrete, beliefs, edges)
    }
}

fn starts(model: Law, row: Τριάς) -> Vec<Session> {
    LEANS
        .into_iter()
        .map(|sample| initial(model, row, lean(sample)))
        .collect()
}

fn actual_graph(model: Law, row: Τριάς) -> Graph {
    let mut graph = Graph::default();
    let mut pending: VecDeque<Session> = VecDeque::new();
    for session in starts(model, row) {
        if graph
            .beliefs
            .insert((phase_number(session.phase), mask(session.belief)))
        {
            pending.push_back(session);
        }
    }
    while let Some(session) = pending.pop_front() {
        let key = (phase_number(session.phase), mask(session.belief));
        for index in 0..ALPHABET {
            let next = consume(session, event(row, index));
            if !nonempty(next.belief) {
                continue;
            }
            let target = (phase_number(next.phase), mask(next.belief));
            graph.edges.insert((key, index, target));
            if graph.beliefs.insert(target) {
                pending.push_back(next);
            }
        }
    }
    graph
}

fn oracle_graph(model: Law, row: Τριάς) -> Graph {
    let edges = oracle_edges(model, row);
    let mut graph = Graph::default();
    let mut pending = VecDeque::new();
    for sample in LEANS {
        let start: BTreeSet<OracleHidden> = LEANS
            .into_iter()
            .map(|current| (sample, current, 0))
            .collect();
        let key = ((0, 0, 0), start.iter().map(|&h| bit(h)).sum());
        graph.beliefs.insert(key);
        pending.push_back(key);
    }
    while let Some(key) = pending.pop_front() {
        for index in 0..ALPHABET {
            let next = image(&edges, key.0, &set_of(key.1), index);
            let Some(&(next_phase, _)) = next.first() else {
                continue;
            };
            assert!(
                next.iter().all(|c| c.0 == next_phase),
                "public phase is determined"
            );
            let target = (next_phase, next.iter().map(|c| bit(c.1)).sum());
            graph.edges.insert((key, index, target));
            if graph.beliefs.insert(target) {
                pending.push_back(target);
            }
        }
    }
    graph
}

#[test]
fn known_law_counts_match_the_report_table_and_closed_forms() {
    // Οἱ κλειστοὶ τύποι (§4.4)· S = 9 + 27(D + 1) + 2r(M + 1); B = b[1 + 3(D + 1)] + q(M + 1);
    // E = 3b + (D + 1)e_apply + 3bD + (M + 1)e_receive + qM, at D = M = 1.
    for (model, r, b, q, e_apply, e_receive, table) in [
        (Law::Frozen, 3, 6, 5, 30, 14, (75, 52, 129)),
        (Law::Assimilation, 7, 12, 9, 48, 20, (91, 102, 217)),
        (Law::Disturbed, 9, 20, 9, 80, 32, (99, 158, 353)),
    ] {
        let expected = oracle_graph(model, Τριάς::Ἀνδρεία);
        let closed = (
            9 + 27 * 2 + 2 * r * 2,
            b * (1 + 3 * 2) + q * 2,
            3 * b + 2 * e_apply + 3 * b + 2 * e_receive + q,
        );
        let counted = (
            expected.concrete().len(),
            expected.beliefs.len(),
            expected.edges.len(),
        );
        assert_eq!(counted, table, "{model:?}");
        assert_eq!(counted, closed, "{model:?}");
        assert_eq!(expected.in_phase(0), (9, b, 3 * b));
        assert_eq!(expected.in_phase(1), (54, 6 * b, 2 * e_apply + 3 * b));
        assert_eq!(expected.in_phase(2), (4 * r, 2 * q, 2 * e_receive + q));
        for row in rows() {
            let actual = actual_graph(model, row);
            assert_eq!(
                (
                    actual.concrete().len(),
                    actual.beliefs.len(),
                    actual.edges.len()
                ),
                table
            );
            // Αἱ ἐπιγραφαὶ τὰ τοῦ καταλόγου ἔργα ὀνομάζουσιν· πλὴν τούτων ὁ αὐτὸς γράφος.
            if row == Τριάς::Ἀνδρεία {
                assert_eq!(actual, expected);
            }
        }
    }
}

#[derive(Debug, Default)]
struct FamilyGraph {
    beliefs: BTreeSet<FamilyKey>,
    edges: BTreeSet<(FamilyKey, usize, FamilyKey)>,
    successors: BTreeMap<FamilyKey, Vec<(usize, FamilyKey)>>,
}

impl FamilyGraph {
    fn concrete(&self) -> usize {
        let mut states = BTreeSet::new();
        for &(p, masks) in &self.beliefs {
            for (law, &m) in masks.iter().enumerate() {
                for h in set_of(m) {
                    states.insert((law, p, h));
                }
            }
        }
        states.len()
    }
}

fn named(masks: [u32; 3]) -> bool {
    masks.iter().filter(|&&m| m != 0).count() == 1
}

/// Ἀγνώστου τοῦ νόμου ἓν μέρος καθ' ἕκαστον ἐφειμένον νόμον, ὑπὸ τοῦ ἀληθοῦς
/// `consume` κατὰ τὸν ἑαυτοῦ νόμον ἀνανεούμενον, οὐδέποτε συναπτόμενον (§4.2).
fn family_graph(laws: &[Law], row: Τριάς) -> FamilyGraph {
    let mut graph = FamilyGraph::default();
    let mut pending = VecDeque::new();
    for sample in LEANS {
        let sessions: Vec<Session> = MODELS
            .iter()
            .map(|&model| {
                let mut session = initial(model, row, lean(sample));
                if !laws.contains(&model) {
                    session.belief = belief_of(0);
                }
                session
            })
            .collect();
        let key = (
            phase_number(sessions[0].phase),
            [0, 1, 2].map(|i| mask(sessions[i].belief)),
        );
        graph.beliefs.insert(key);
        pending.push_back((key, sessions));
    }
    while let Some((key, sessions)) = pending.pop_front() {
        let mut out = Vec::new();
        for index in 0..ALPHABET {
            let next: Vec<Session> = sessions
                .iter()
                .map(|&s| consume(s, event(row, index)))
                .collect();
            let masks = [0, 1, 2].map(|i| mask(next[i].belief));
            if masks == [0, 0, 0] {
                continue;
            }
            let target = (phase_number(next[0].phase), masks);
            out.push((index, target));
            graph.edges.insert((key, index, target));
            if graph.beliefs.insert(target) {
                pending.push_back((target, next));
            }
        }
        graph.successors.insert(key, out);
    }
    graph
}

/// Ὁ ἐλάχιστος ἑλκυστὴρ πρὸς ὠνομασμένον νόμον (§7). Ἐν ἠρεμίᾳ ἑκάστη πέμψις
/// ἡμετέρα αἵρεσις· ἀλλαχοῦ πᾶν ἐφειμένον γεγονὸς τοῦ περιβάλλοντος. Τὸ βάρος ἢ
/// πᾶν γεγονὸς ἢ τὰς ἐφαρμογὰς μόνας ἀριθμεῖ.
fn ranks(graph: &FamilyGraph, applications_only: bool) -> BTreeMap<FamilyKey, u32> {
    let infinite = u32::MAX;
    let mut value: BTreeMap<FamilyKey, u32> = graph
        .beliefs
        .iter()
        .map(|&b| (b, if named(b.1) { 0 } else { infinite }))
        .collect();
    loop {
        let mut changed = false;
        for &belief in &graph.beliefs {
            if named(belief.1) {
                continue;
            }
            let successors = &graph.successors[&belief];
            let cost = |(index, target): &(usize, FamilyKey)| {
                let weight = if applications_only {
                    u32::from((4..7).contains(index))
                } else {
                    1
                };
                value[target].saturating_add(weight)
            };
            let best = if belief.0.0 == 0 {
                successors.iter().map(cost).min().unwrap_or(infinite)
            } else {
                successors.iter().map(cost).max().unwrap_or(infinite)
            };
            if best < value[&belief] {
                value.insert(belief, best);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    value.retain(|_, v| *v != infinite);
    value
}

fn initial_keys(laws: &[Law], row: Τριάς) -> Vec<FamilyKey> {
    LEANS
        .into_iter()
        .map(|sample| {
            let masks = MODELS.map(|model| {
                if laws.contains(&model) {
                    mask(initial(model, row, lean(sample)).belief)
                } else {
                    0
                }
            });
            ((0, 0, 0), masks)
        })
        .collect()
}

#[test]
fn unknown_pair_counts_identify_in_three_applications_and_thirteen_microevents() {
    let laws = [Law::Frozen, Law::Assimilation];
    for row in rows() {
        let graph = family_graph(&laws, row);
        assert_eq!(
            (graph.concrete(), graph.beliefs.len(), graph.edges.len()),
            (166, 214, 471)
        );
        let micro = ranks(&graph, false);
        let applied = ranks(&graph, true);
        assert_eq!(micro.len(), 214, "no trapped pair belief");
        let (d, m) = (u32::from(command_deadline()), u32::from(report_deadline()));
        for start in initial_keys(&laws, row) {
            assert_eq!(micro[&start], 3 * d + 2 * m + 8);
            assert_eq!(micro[&start], 13);
            assert_eq!(applied[&start], 3);
        }
    }
}

#[test]
fn all_three_laws_trap_every_initial_belief() {
    for row in rows() {
        let graph = family_graph(&MODELS, row);
        assert_eq!(
            (graph.concrete(), graph.beliefs.len(), graph.edges.len()),
            (265, 593, 1436)
        );
        let micro = ranks(&graph, false);
        assert_eq!((micro.len(), graph.beliefs.len() - micro.len()), (158, 435));
        for start in initial_keys(&MODELS, row) {
            assert!(!micro.contains_key(&start));
        }
    }
}

type PlantSet = BTreeSet<(i8, i8)>;

/// Ἡ ἀκριβὴς τῆς βάσεως εἰκών, δι' ἀριθμῶν ἀναγεγραμμένη (RQ14 §4.1).
fn baseline_image(
    model: Law,
    plant: &PlantSet,
    applied: i8,
    report: (i8, Sampling, i8),
) -> PlantSet {
    let mut result = PlantSet::new();
    for &(_, current) in plant {
        let output = (current + applied).clamp(-1, 1);
        if output != report.0 {
            continue;
        }
        let nexts: Vec<i8> = match model {
            Law::Frozen => vec![current],
            Law::Assimilation => vec![output],
            Law::Disturbed => LEANS.iter().map(|w| (output + w).clamp(-1, 1)).collect(),
        };
        for next in nexts {
            let value = match report.1 {
                Sampling::Now => next,
                Sampling::OneBack => current,
            };
            if value == report.2 {
                result.insert((current, next));
            }
        }
    }
    result
}

fn quiescent(mask: u32) -> PlantSet {
    set_of(mask)
        .into_iter()
        .filter(|h| h.2 == 0)
        .map(|h| (h.0, h.1))
        .collect()
}

#[test]
fn erasure_recovers_the_baseline_boundary_beliefs_and_application_sequence() {
    for (model, baseline_beliefs) in [
        (Law::Frozen, 6),
        (Law::Assimilation, 12),
        (Law::Disturbed, 20),
    ] {
        for row in rows() {
            let mut boundary = BTreeSet::new();
            let mut seen = BTreeSet::new();
            let mut pending = VecDeque::new();
            for session in starts(model, row) {
                let plant = quiescent(mask(session.belief));
                let ledger = Ledger {
                    pull: None,
                    output: None,
                };
                pending.push_back((session, ledger, plant, Vec::<(i8, i8)>::new()));
            }
            while let Some((session, ledger, plant, applied)) = pending.pop_front() {
                let key = (
                    phase_number(session.phase),
                    mask(session.belief),
                    plant.clone(),
                    pull_number(ledger.pull),
                    ledger.output.map(|o| number(o.κατάστασις())),
                );
                if !seen.insert(key) {
                    continue;
                }
                if session.phase == Phase::Idle {
                    assert_eq!(quiescent(mask(session.belief)), plant);
                    boundary.insert(mask(session.belief));
                }
                for index in 0..ALPHABET {
                    let microevent = event(row, index);
                    let next = consume(session, microevent);
                    if !nonempty(next.belief) {
                        continue;
                    }
                    let mut applied = applied.clone();
                    if let (Phase::Command(u, _), Microevent::Apply(output)) =
                        (session.phase, microevent)
                    {
                        applied.push((pull_number(u), number(output.κατάστασις())));
                    }
                    let (ledger, completed) = erase(ledger, microevent);
                    let plant = match completed {
                        None => plant.clone(),
                        Some((drawn, report)) => {
                            let (u, y) = *applied.last().unwrap();
                            assert_eq!(
                                (pull_number(drawn), number(report.output.κατάστασις())),
                                (u, y)
                            );
                            baseline_image(model, &plant, u, (y, report.stage, number(report.lean)))
                        }
                    };
                    if applied.len() <= 4 {
                        pending.push_back((next, ledger, plant, applied));
                    }
                }
            }
            assert_eq!(boundary.len(), baseline_beliefs, "{model:?} {row:?}");
        }
    }
}

#[test]
fn regulation_awaits_while_outstanding_and_corrects_from_the_second_application() {
    for model in [Law::Frozen, Law::Assimilation] {
        for row in rows() {
            let mut seen = BTreeSet::new();
            let mut pending: VecDeque<(Session, u32)> =
                starts(model, row).into_iter().map(|s| (s, 0)).collect();
            while let Some((session, applications)) = pending.pop_front() {
                if !seen.insert((
                    phase_number(session.phase),
                    mask(session.belief),
                    applications.min(2),
                )) {
                    continue;
                }
                let choice = regulate(session).expect("reachable history admits a choice");
                let events: Vec<Microevent> = match issue(choice) {
                    Some(send) => {
                        assert_eq!(session.phase, Phase::Idle);
                        if applications == 0 {
                            assert_eq!(choice, Choice::Prepare);
                        }
                        vec![send]
                    }
                    None => {
                        assert_eq!(choice, Choice::Await);
                        assert_ne!(session.phase, Phase::Idle);
                        (3..ALPHABET).map(|index| event(row, index)).collect()
                    }
                };
                for microevent in events {
                    let next = consume(session, microevent);
                    if !nonempty(next.belief) {
                        continue;
                    }
                    let mut count = applications;
                    if let Microevent::Apply(output) = microevent {
                        if applications >= 1 {
                            assert_eq!(output, row.κατὰ_κατάστασιν(Μέσον), "{model:?} {row:?}");
                        }
                        count += 1;
                    }
                    pending.push_back((next, count));
                }
            }
        }
    }
}

#[test]
fn waits_preserve_the_plant_and_deadlines_force_progress() {
    let row = Τριάς::Ἀνδρεία;
    let session = initial(Law::Disturbed, row, Μέσον);
    let sent = consume(session, Microevent::Send(None));
    assert_eq!(sent.phase, Phase::Command(None, 0));
    let waited = consume(sent, Microevent::Wait);
    assert_eq!(waited.belief, sent.belief);
    assert!(!nonempty(consume(waited, Microevent::Wait).belief));
    let applied = consume(waited, Microevent::Apply(row.κατὰ_κατάστασιν(Μέσον)));
    assert_eq!(applied.phase, Phase::Report(0));
    assert!(!nonempty(consume(applied, Microevent::Send(None)).belief));
    let late = consume(consume(applied, Microevent::Wait), Microevent::Wait);
    assert!(!nonempty(late.belief));
    let received = consume(
        applied,
        Microevent::Receive(Sample {
            stage: Sampling::OneBack,
            lean: Μέσον,
        }),
    );
    assert_eq!(received.phase, Phase::Idle);
    assert_eq!(
        quiescent(mask(received.belief)),
        BTreeSet::from([(0, -1), (0, 0), (0, 1)])
    );
}

#[path = "export.rs"]
mod export;
