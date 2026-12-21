//! Ἡ τοῦ ἀγῶνος τῆς γνώσεως ἐξαγωγὴ πρὸς τὸν ἐλεγκτὴν τοῦ RQ31
//! (`rq31-knowledge-audit-v1`). Πεῖρα μόνον, ἐκ τῆς ἐντολῆς ἀνοιγομένη·
//! οὐδὲν τῶν ἐξηγμένων ἀλλοιοῦται.

use std::fmt::Write as _;

use super::*;

/// Οἱ νόμοι ὡς ἐν τῇ βάσει, οἷς χρῶνται τὰ γεγραμμένα δένδρα καὶ αἱ παγίδες.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Model {
    Frozen,
    Assimilation,
    Disturbed,
}

#[allow(dead_code)]
#[path = "../delayed_evidence/certificates.rs"]
mod certificates;

/// (εἶδος, ἕλξις, ἀναμονή) καὶ τὰ τρία προσωπεῖα· ἐν τῇ ἀγγελίᾳ ἡ πεμφθεῖσα
/// ἕλξις μένει, φανερὰ γὰρ ἐπέμφθη.
type ArenaKey = ((u8, i8, u8), [u32; 3]);
type BaseKey = [u32; 3];
type BaseReport = (i8, Sampling, i8);

const RECEIPT: usize = 7;

/// Ἡ ἐλαχίστη κλείς, ἀρχὴ τῶν ἀκμῶν ἑκάστου κόμβου.
const LOWEST: ArenaKey = ((0, i8::MIN, 0), [0; 3]);

fn signed(value: i8) -> String {
    match value {
        -1 => "-1".to_owned(),
        0 => "0".to_owned(),
        1 => "+1".to_owned(),
        _ => panic!("outside the declared ternary experiment"),
    }
}

fn stage_name(stage: Sampling) -> &'static str {
    match stage {
        Sampling::Now => "now",
        Sampling::OneBack => "oneback",
    }
}

fn law_name(index: usize) -> &'static str {
    ["Frozen", "Assimilation", "Disturbed"][index]
}

fn report_name((output, stage, value): BaseReport) -> String {
    format!(
        "report:{}:{}:{}",
        signed(output),
        stage_name(stage),
        signed(value)
    )
}

fn pull_name(u: i8) -> String {
    format!("pull:{}", signed(u))
}

fn microevent_name(microevent: Microevent) -> String {
    match microevent {
        Microevent::Send(u) => format!("send:{}", signed(pull_number(u))),
        Microevent::Wait => "wait".to_owned(),
        Microevent::Apply(output) => format!("apply:{}", signed(number(output.κατάστασις()))),
        Microevent::Receive(sample) => format!(
            "receive:{}:{}",
            stage_name(sample.stage),
            signed(number(sample.lean))
        ),
    }
}

/// Ἡ τῆς βάσεως ἀγγελία τῆς θέσεως `q`, ὡς `reportAtN`· ἔργον, στάδιον, ῥοπή.
fn slot_report(q: u8) -> BaseReport {
    let stage = if (q % 6) / 3 == 0 {
        Sampling::Now
    } else {
        Sampling::OneBack
    };
    (LEANS[usize::from(q / 6)], stage, LEANS[usize::from(q % 3)])
}

fn slot_of((output, stage, value): BaseReport) -> usize {
    let index = |v: i8| usize::try_from(v + 1).unwrap();
    let staged = match stage {
        Sampling::Now => 0,
        Sampling::OneBack => 3,
    };
    index(output) * 6 + staged + index(value)
}

/// Τὸ ὠνομασμένον ἀπόφασμα, εἰ μόνον ἓν προσωπεῖον μένει.
fn claims(masks: [u32; 3]) -> Vec<String> {
    if named(masks) {
        let law = masks.iter().position(|&m| m != 0).unwrap();
        vec![format!("regime:{}", law_name(law))]
    } else {
        Vec::new()
    }
}

#[derive(Debug, Default)]
struct ChannelArena {
    nodes: BTreeSet<ArenaKey>,
    edges: BTreeSet<(ArenaKey, usize, ArenaKey)>,
    initial: Vec<ArenaKey>,
}

/// Ὁ τῆς γνώσεως ἀγὼν τοῦ διαύλου, ὡς `family_graph`, ἀλλ' ἐκ τῶν δοθέντων
/// δειγμάτων· εἰ `carry`, μετὰ τῆς ἐκκρεμοῦς ἕλξεως ἐν τῇ ἀγγελίᾳ, ἄλλως ὡς ὁ
/// χρησμός, ἀφῃρημένης αὐτῆς.
fn channel_arena(laws: &[Law], row: Τριάς, samples: &[i8], carry: bool) -> ChannelArena {
    let mut arena = ChannelArena::default();
    let mut pending = VecDeque::new();
    for &sample in samples {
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
        let key = ((0, 0, 0), [0, 1, 2].map(|i| mask(sessions[i].belief)));
        if arena.nodes.insert(key) {
            arena.initial.push(key);
            pending.push_back((key, sessions));
        }
    }
    while let Some((key, sessions)) = pending.pop_front() {
        for index in 0..ALPHABET {
            let microevent = event(row, index);
            let next: Vec<Session> = sessions.iter().map(|&s| consume(s, microevent)).collect();
            let masks = [0, 1, 2].map(|i| mask(next[i].belief));
            if masks == [0, 0, 0] {
                continue;
            }
            let carried = match (key.0, microevent) {
                (_, Microevent::Send(u)) => pull_number(u),
                ((0, _, _), _) => 0,
                ((_, u, _), _) => u,
            };
            let phased = match phase_number(next[0].phase) {
                (0, _, _) => (0, 0, 0),
                (2, _, j) if !carry => (2, 0, j),
                (kind, _, j) => (kind, carried, j),
            };
            let target = (phased, masks);
            arena.edges.insert((key, index, target));
            if arena.nodes.insert(target) {
                pending.push_back((target, next));
            }
        }
    }
    arena
}

fn plant_mask(plant: &PlantSet) -> u32 {
    plant
        .iter()
        .map(|&(old, current)| bit((old, current, 0)))
        .sum()
}

#[derive(Debug, Default)]
struct BaseArena {
    nodes: BTreeSet<BaseKey>,
    edges: BTreeSet<(BaseKey, i8, u8, BaseKey)>,
    initial: BaseKey,
}

/// Ὁ τῆς βάσεως ἀγὼν ἐπὶ τῆς πλουσίας διεπαφῆς ἐκ τοῦ μέσου δείγματος
/// (`fullStart`, `pairStart`), ὑπὸ τῆς ἀκριβοῦς εἰκόνος `baseline_image`.
fn base_arena(laws: &[Law]) -> BaseArena {
    let start: PlantSet = LEANS.into_iter().map(|current| (0, current)).collect();
    let initial = MODELS.map(|model| {
        if laws.contains(&model) {
            plant_mask(&start)
        } else {
            0
        }
    });
    let mut arena = BaseArena {
        initial,
        ..BaseArena::default()
    };
    arena.nodes.insert(initial);
    let mut pending = VecDeque::from([initial]);
    while let Some(key) = pending.pop_front() {
        for applied in LEANS {
            for q in 0..18 {
                let report = slot_report(q);
                let mut target = [0; 3];
                for (index, &model) in MODELS.iter().enumerate() {
                    target[index] = plant_mask(&baseline_image(
                        model,
                        &quiescent(key[index]),
                        applied,
                        report,
                    ));
                }
                if target == [0, 0, 0] {
                    continue;
                }
                arena.edges.insert((key, applied, q, target));
                if arena.nodes.insert(target) {
                    pending.push_back(target);
                }
            }
        }
    }
    arena
}

fn channel_id(key: ArenaKey) -> String {
    let ((kind, u, j), [a, b, c]) = key;
    format!("c:{kind}:{}:{j}:{a}:{b}:{c}", signed(u))
}

fn base_id(key: BaseKey) -> String {
    format!("b:{}:{}:{}", key[0], key[1], key[2])
}

fn quoted(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|s| format!("\"{s}\"")).collect();
    format!("[{}]", inner.join(", "))
}

/// Ἡ τοῦ ἔργου ῥοπὴ ἐν τῇ ἀγγελίᾳ· ἡ παλαιὰ τῆς ἐφαρμογῆς ῥοπὴ μετὰ τῆς
/// ἕλξεως συντεθεῖσα, πᾶσι τοῖς κρυπτοῖς ἡ αὐτή.
fn report_output(key: ArenaKey) -> i8 {
    let ((_, u, _), masks) = key;
    let outputs: BTreeSet<i8> = masks
        .iter()
        .flat_map(|&m| set_of(m))
        .map(|(old, _, _)| (old + u).clamp(-1, 1))
        .collect();
    assert_eq!(outputs.len(), 1, "the report phase knows its output");
    *outputs.first().unwrap()
}

fn channel_json(
    name: &str,
    laws: &[&str],
    reference: Option<&str>,
    arena: &ChannelArena,
    row: Τριάς,
    annotated: bool,
    note: &str,
) -> String {
    let mut out = String::new();
    let initial: Vec<String> = arena.initial.iter().map(|&k| channel_id(k)).collect();
    write!(
        out,
        "{{\"name\": \"{name}\", \"kind\": \"channel\", \"initial\": {}, \
         \"action_alphabet\": [\"send:-1\", \"send:0\", \"send:+1\", \"continue\"], ",
        quoted(&initial)
    )
    .unwrap();
    if let Some(reference) = reference {
        write!(out, "\"reference_fixture\": \"{reference}\", ").unwrap();
    }
    let law_list: Vec<String> = laws.iter().map(|&l| l.to_owned()).collect();
    write!(
        out,
        "\"metadata\": {{\"interface\": \"rich\", \"goal\": \"identify_law\", \"laws\": {}, \
         \"row\": \"{row:?}\", \"note\": \"{note}\"}}, \"nodes\": [",
        quoted(&law_list)
    )
    .unwrap();
    let mut first = true;
    for &key in &arena.nodes {
        let ((kind, u, _), masks) = key;
        let mut actions: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for &(source, index, target) in arena.edges.range((key, 0, LOWEST)..) {
            if source != key {
                break;
            }
            let microevent = event(row, index);
            let action = if kind == 0 {
                microevent_name(microevent)
            } else {
                "continue".to_owned()
            };
            let receipt = index >= RECEIPT;
            let mut arc = format!(
                "{{\"obs\": \"{}\", \"to\": \"{}\", \"applications\": {}",
                microevent_name(microevent),
                channel_id(target),
                u8::from(receipt)
            );
            if let (true, Microevent::Receive(sample)) = (annotated, microevent) {
                let report = (report_output(key), sample.stage, number(sample.lean));
                write!(
                    arc,
                    ", \"baseline_event\": {{\"action\": \"{}\", \"report\": \"{}\"}}",
                    pull_name(u),
                    report_name(report)
                )
                .unwrap();
            }
            arc.push('}');
            actions.entry(action).or_default().push(arc);
        }
        let action_text: Vec<String> = actions
            .iter()
            .map(|(a, arcs)| format!("\"{a}\": [{}]", arcs.join(", ")))
            .collect();
        let valid = claims(masks);
        if !first {
            out.push_str(", ");
        }
        first = false;
        write!(
            out,
            "{{\"id\": \"{}\", \"phase\": \"{}\", \"goal\": {}, \"valid_claims\": {}, \"actions\": {{{}}}",
            channel_id(key),
            ["idle", "command", "report"][usize::from(kind)],
            !valid.is_empty(),
            quoted(&valid),
            action_text.join(", ")
        )
        .unwrap();
        if kind == 0 {
            let projected = masks.map(|m| m & 0x1ff);
            write!(
                out,
                ", \"projected_family\": [{}, {}, {}]",
                projected[0], projected[1], projected[2]
            )
            .unwrap();
        } else if annotated {
            write!(
                out,
                ", \"continuation_action\": \"continue\", \"pending_input\": \"{}\"",
                pull_name(u)
            )
            .unwrap();
        } else {
            out.push_str(", \"continuation_action\": \"continue\"");
        }
        out.push('}');
    }
    out.push_str("]}");
    out
}

fn base_json(name: &str, laws: &[&str], reference: &str, arena: &BaseArena) -> String {
    let mut out = String::new();
    let law_list: Vec<String> = laws.iter().map(|&l| l.to_owned()).collect();
    write!(
        out,
        "{{\"name\": \"{name}\", \"kind\": \"baseline\", \"initial\": [\"{}\"], \
         \"action_alphabet\": [\"pull:-1\", \"pull:0\", \"pull:+1\"], \
         \"reference_fixture\": \"{reference}\", \"metadata\": {{\"interface\": \"rich\", \
         \"goal\": \"identify_law\", \"laws\": {}, \"start\": \"mean sample\"}}, \"nodes\": [",
        base_id(arena.initial),
        quoted(&law_list)
    )
    .unwrap();
    let mut first = true;
    for &key in &arena.nodes {
        let mut actions: BTreeMap<i8, Vec<String>> = BTreeMap::new();
        for &(source, applied, q, target) in &arena.edges {
            if source == key {
                actions.entry(applied).or_default().push(format!(
                    "{{\"obs\": \"{}\", \"to\": \"{}\", \"applications\": 1}}",
                    report_name(slot_report(q)),
                    base_id(target)
                ));
            }
        }
        let action_text: Vec<String> = actions
            .iter()
            .map(|(&u, arcs)| format!("\"{}\": [{}]", pull_name(u), arcs.join(", ")))
            .collect();
        let valid = claims(key);
        if !first {
            out.push_str(", ");
        }
        first = false;
        write!(
            out,
            "{{\"id\": \"{}\", \"phase\": \"idle\", \"goal\": {}, \"valid_claims\": {}, \
             \"family\": [{}, {}, {}], \"actions\": {{{}}}}}",
            base_id(key),
            !valid.is_empty(),
            quoted(&valid),
            key[0],
            key[1],
            key[2],
            action_text.join(", ")
        )
        .unwrap();
    }
    out.push_str("]}");
    out
}

/// Ἡ τῶν ἠρεμιῶν ἀπεικόνισις· πᾶσα ἠρεμία τοῦ διαύλου εἰς τὴν τῆς βάσεως
/// οἰκογένειαν τῆς ἠρέμου προβολῆς, ἣν ἡ βάσις ἔχειν ὀφείλει.
fn comparison_json(
    name: &str,
    base: &str,
    channel: &str,
    arena: &ChannelArena,
    baseline: &BaseArena,
) -> String {
    let mut pairs = Vec::new();
    for &key in &arena.nodes {
        if key.0.0 == 0 {
            let projected = key.1.map(|m| m & 0x1ff);
            assert!(
                baseline.nodes.contains(&projected),
                "{name}: idle projection {projected:?} outside the baseline arena"
            );
            pairs.push(format!(
                "\"{}\": \"{}\"",
                channel_id(key),
                base_id(projected)
            ));
        }
    }
    format!(
        "{{\"name\": \"{name}\", \"baseline\": \"{base}\", \"channel\": \"{channel}\", \
         \"idle_map\": {{{}}}, \"action_map\": {{\"send:-1\": \"pull:-1\", \"send:0\": \"pull:0\", \
         \"send:+1\": \"pull:+1\"}}, \"block_bound\": 5}}",
        pairs.join(", ")
    )
}

/// Ἡ παγὶς τοῦ RQ18 (49 σειραί)· καθ' ἐπιβολὴν ἡ μάρτυς ἀγγελία καὶ ἡ σειρά.
fn trap_json(base: &str) -> String {
    let rows: Vec<String> = certificates::RICH_TRAP
        .iter()
        .map(|row| {
            let (a, b, c) = row.masks;
            let cells: Vec<String> = [0, -1, 1]
                .into_iter()
                .zip(row.cells)
                .map(|(u, (q, d))| {
                    format!(
                        "\"{}\": {{\"observation\": \"{}\", \"successor_row\": {d}}}",
                        pull_name(u),
                        report_name(slot_report(q))
                    )
                })
                .collect();
            format!(
                "{{\"node\": \"{}\", \"cells\": {{{}}}}}",
                base_id([a, b, c].map(u32::from)),
                cells.join(", ")
            )
        })
        .collect();
    format!(
        "{{\"name\": \"rq18_rich_full_trap\", \"arena\": \"{base}\", \"rows\": [{}], \
         \"shipped_checker_receipt\": {{\"lean\": \"Certificate.trap_rich_accepted\"}}}}",
        rows.join(", ")
    )
}

/// Τὸ πλούσιον δένδρον ἐπὶ τοῦ διαύλου ἠρμοσμένον (`liftPolicy`)· μνήμη ὁ
/// κόμβος, ἐν ἠρεμίᾳ ἡ τοῦ κόμβου πρᾶξις ἢ παῦλα, ἀλλαχοῦ συνέχεια, καὶ τῇ
/// λήψει τὸ τέκνον τῆς θέσεως.
fn lifted_policy_json(channel: &str, arena: &ChannelArena, row: Τριάς) -> String {
    let start = arena.initial[0];
    let mut seen = BTreeSet::from([(0_usize, start)]);
    let mut work = VecDeque::from([(0_usize, start)]);
    let mut decisions = Vec::new();
    let mut updates = Vec::new();
    while let Some((k, key)) = work.pop_front() {
        let node = certificates::RICH[k];
        let memory = format!("k{k}");
        let action = if key.0.0 == 0 {
            if let Some(model) = node.claim {
                decisions.push(format!(
                    "{{\"node\": \"{}\", \"memory\": \"{memory}\", \"kind\": \"stop\", \
                     \"claim\": \"regime:{model:?}\"}}",
                    channel_id(key)
                ));
                continue;
            }
            let u = node.input.expect("an act node has an input");
            format!("send:{}", signed(u))
        } else {
            "continue".to_owned()
        };
        decisions.push(format!(
            "{{\"node\": \"{}\", \"memory\": \"{memory}\", \"kind\": \"act\", \"action\": \"{action}\"}}",
            channel_id(key)
        ));
        for &(source, index, target) in arena.edges.range((key, 0, LOWEST)..) {
            if source != key {
                break;
            }
            let microevent = event(row, index);
            let chosen = if key.0.0 == 0 {
                microevent_name(microevent)
            } else {
                "continue".to_owned()
            };
            if chosen != action {
                continue;
            }
            let next = match microevent {
                Microevent::Receive(sample) => {
                    let report = (report_output(key), sample.stage, number(sample.lean));
                    let child = node.children[slot_of(report)];
                    assert_ne!(child, 255, "the accepted tree covers every admitted report");
                    usize::from(child)
                }
                _ => k,
            };
            updates.push(format!(
                "{{\"node\": \"{}\", \"memory\": \"{memory}\", \"action\": \"{action}\", \
                 \"obs\": \"{}\", \"next_memory\": \"k{next}\"}}",
                channel_id(key),
                microevent_name(microevent)
            ));
            if seen.insert((next, target)) {
                work.push_back((next, target));
            }
        }
    }
    let memories: Vec<String> = (0..certificates::RICH.len())
        .map(|k| format!("k{k}"))
        .collect();
    format!(
        "{{\"name\": \"lifted_rich_certificate\", \"arena\": \"{channel}\", \"memories\": {}, \
         \"starts\": [{{\"node\": \"{}\", \"memory\": \"k0\"}}], \"decisions\": [{}], \
         \"updates\": [{}], \"expected_bounds\": {{\"microevents\": 15, \"applications\": 3}}}}",
        quoted(&memories),
        channel_id(start),
        decisions.join(", "),
        updates.join(", ")
    )
}

/// Ἡ ἐξαγωγὴ ὅλη· οἱ ἀγῶνες, αἱ ἀπεικονίσεις, ἡ παγὶς καὶ τὸ ἠρμοσμένον δένδρον.
fn export_json(row: Τριάς) -> String {
    let full = [Law::Frozen, Law::Assimilation, Law::Disturbed];
    let pair = [Law::Frozen, Law::Assimilation];
    let full_names = ["Frozen", "Assimilation", "Disturbed"];
    let pair_names = ["Frozen", "Assimilation"];
    let channel_full = channel_arena(&full, row, &[0], true);
    let channel_pair = channel_arena(&pair, row, &[0], true);
    let channel_full_all = channel_arena(&full, row, &LEANS, false);
    let channel_pair_all = channel_arena(&pair, row, &LEANS, false);
    let base_full = base_arena(&full);
    let base_pair = base_arena(&pair);
    let mean = "startup at the mean sample only, matched to the baseline fullStart and pairStart; \
                the report phase key carries the sent pull";
    let every = "startup from all three samples, keyed as the oracle's family_graph (the report \
                 phase pull projected out, so no pending_input or baseline_event); for counts";
    let arenas = [
        base_json(
            "baseline_rich_full",
            &full_names,
            "baseline_rich_identify_law",
            &base_full,
        ),
        base_json(
            "baseline_rich_pair",
            &pair_names,
            "baseline_pair_rich_identify_law",
            &base_pair,
        ),
        channel_json(
            "channel_full_mean",
            &full_names,
            None,
            &channel_full,
            row,
            true,
            mean,
        ),
        channel_json(
            "channel_pair_mean",
            &pair_names,
            None,
            &channel_pair,
            row,
            true,
            mean,
        ),
        channel_json(
            "channel_full_all_samples",
            &full_names,
            Some("channel_identify_law"),
            &channel_full_all,
            row,
            false,
            every,
        ),
        channel_json(
            "channel_pair_all_samples",
            &pair_names,
            Some("channel_pair_identify_law"),
            &channel_pair_all,
            row,
            false,
            every,
        ),
    ];
    let comparisons = [
        comparison_json(
            "full_mean",
            "baseline_rich_full",
            "channel_full_mean",
            &channel_full,
            &base_full,
        ),
        comparison_json(
            "pair_mean",
            "baseline_rich_pair",
            "channel_pair_mean",
            &channel_pair,
            &base_pair,
        ),
    ];
    format!(
        "{{\"format\": \"rq31-knowledge-audit-v1\", \"provenance\": {{\"kind\": \"ethos channel oracle\", \
         \"source\": \"crates/ethos/tests/channel/export.rs\", \"row\": \"{row:?}\", \
         \"conventions\": \"one edge per distinct (source, action, observation, target); the report \
         phase key carries the sent pull; applications is 1 on receipt edges, where the erasure emits \
         the completed baseline event (Sim lags the baseline until receipt), the physical application \
         is the apply edge; trap observations are the rich slot reports of reportAtN\"}}, \
         \"arenas\": [{}], \"comparisons\": [{}], \"traps\": [{}], \"policies\": [{}]}}\n",
        arenas.join(", "),
        comparisons.join(", "),
        trap_json("baseline_rich_full"),
        lifted_policy_json("channel_pair_mean", &channel_pair, row)
    )
}

fn projected(key: ArenaKey) -> ArenaKey {
    match key {
        ((2, _, j), masks) => ((2, 0, j), masks),
        other => other,
    }
}

/// Ἄνευ τῆς ἐκκρεμοῦς ἕλξεως ὁ ἀγὼν ὁ τοῦ χρησμοῦ ἐστιν (593, 1436 ἢ 214, 471)·
/// μετ' αὐτῆς ὁ μὲν πλήρης ἑκκαίδεκα κόμβοις πλείων, ὁ δὲ τοῦ ζεύγους εἴκοσι,
/// τῶν ἀγγελιῶν κατὰ τὴν ἕλξιν διαιρουμένων, καὶ εἰς τὸν τοῦ χρησμοῦ ἀγῶνα
/// ἀκριβῶς προβάλλεται. Ἡ βάσις ἐκ τοῦ μέσου 69 καὶ 22.
#[test]
fn matched_arenas_project_onto_the_oracle_and_the_bundle_counts() {
    let row = Τριάς::Ἀνδρεία;
    for (laws, oracle, carried) in [
        (&MODELS[..], (593, 1436), (609, 1492)),
        (&MODELS[..2], (214, 471), (234, 521)),
    ] {
        let plain = channel_arena(laws, row, &LEANS, false);
        assert_eq!((plain.nodes.len(), plain.edges.len()), oracle);
        let graph = family_graph(laws, row);
        assert_eq!(plain.nodes, graph.beliefs);
        assert_eq!(plain.edges, graph.edges);
        let every = channel_arena(laws, row, &LEANS, true);
        assert_eq!((every.nodes.len(), every.edges.len()), carried);
        let nodes: BTreeSet<ArenaKey> = every.nodes.iter().map(|&k| projected(k)).collect();
        let edges: BTreeSet<(ArenaKey, usize, ArenaKey)> = every
            .edges
            .iter()
            .map(|&(a, i, b)| (projected(a), i, projected(b)))
            .collect();
        assert_eq!((nodes, edges), (plain.nodes, plain.edges));
    }
    assert_eq!(base_arena(&MODELS).nodes.len(), 69);
    assert_eq!(base_arena(&MODELS[..2]).nodes.len(), 22);
}

/// Ἐκ τῆς ἐντολῆς· `RQ31_ARENA_EXPORT` ἢ ἐντὸς τοῦ `target/`.
#[test]
#[ignore = "opt-in export for the RQ31 audit harness"]
fn export_knowledge_arena_for_the_rq31_audit() {
    let path = std::env::var_os("RQ31_ARENA_EXPORT").map_or_else(
        || std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("rq31-knowledge-audit.json"),
        std::path::PathBuf::from,
    );
    std::fs::write(&path, export_json(Τριάς::Ἀνδρεία)).expect("the export path is writable");
    println!("{}", path.display());
}
