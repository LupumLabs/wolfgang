//! Οἱ νόμοι τῶν σταδίων (RQ34 §13): τὸ ἔγκυρον, ἡ ἐποχή, ἡ σύνταξις, ἡ
//! ἐπιγραφὴ καὶ ἡ προβολή, ἑκάστη χωρίς.

use proptest::prelude::*;

use super::fixture::{
    A_REQUISITES, B_REQUISITES, EPISODE, Episode, Sheet, W_REQUISITES, defeater_of_defeater,
    excused, fixtures, query, shown,
};
use super::minting::{entry, mint};
use super::proof::{rooted, stage_proof};
use super::*;

fn blank() -> Docket {
    Docket {
        entries: [Entry::Vacant; 64],
    }
}

fn argument_of(scheme: Scheme, premises: &[u8], support: &[u8]) -> Argument {
    let mut held = [255; 8];
    held[..premises.len()].copy_from_slice(premises);
    let mut under = [255; 4];
    under[..support.len()].copy_from_slice(support);
    Argument {
        seal: 0,
        episode: EPISODE,
        scheme,
        premises: held,
        premises_used: u8::try_from(premises.len()).expect("ὀκτώ"),
        support: under,
        support_used: u8::try_from(support.len()).expect("τέσσαρα"),
        suspended: false,
    }
}

fn subset(small: &[bool; 64], large: &[bool; 64]) -> bool {
    (0..64).all(|k| !small[k] || large[k])
}

#[test]
fn the_mint_rejects_rather_than_truncates() {
    let good = argument_of(Scheme::Objection, &[1], &[]);
    assert!(mint(Entry::Argument(good)).is_some());
    assert_eq!(
        entry(mint(Entry::Argument(good)).expect("δεκτόν")),
        Entry::Argument(good)
    );
    assert!(mint(Entry::Vacant).is_none());
    let short = argument_of(Scheme::Nonadherence, &[1, 2, 3, 4, 5, 6], &[]);
    assert!(mint(Entry::Argument(short)).is_none(), "ἓξ ἀντὶ ἑπτά");
    let over = Argument {
        premises_used: 9,
        ..argument_of(Scheme::Abandonment, &[1, 2, 3, 4, 5, 6, 7, 8], &[])
    };
    assert!(mint(Entry::Argument(over)).is_none(), "ὑπὲρ τὰς θέσεις");
    let bare = argument_of(Scheme::Weakness, &[1, 2, 3, 4], &[]);
    assert!(mint(Entry::Argument(bare)).is_none(), "W ἄνευ λόγου A");
    let mut stray = good;
    stray.premises[3] = 7;
    assert!(
        mint(Entry::Argument(stray)).is_none(),
        "ἀχρησιμοποίητος θέσις ὀνομάζει"
    );
    let far = Argument { seal: 64, ..good };
    assert!(mint(Entry::Argument(far)).is_none());
    let crowded = Finding {
        seal: 0,
        episode: EPISODE,
        requisite: Requisite::Identity,
        form: Form::Found,
        rests: [1, 2],
        rests_used: 3,
    };
    assert!(mint(Entry::Finding(crowded)).is_none());
    let wild = Attack {
        seal: 0,
        from: 1,
        to: 64,
        thrust: Thrust::Rebuttal,
        question: 0,
        burden: Burden::Challenger,
    };
    assert!(mint(Entry::Attack(wild)).is_none());
}

#[test]
fn a_cycle_without_a_base_is_invalid() {
    let mut s = Sheet::new();
    let first = s.seal();
    let second = s.seal();
    for (seal, rest) in [(first, second), (second, first)] {
        s.put(Entry::Finding(Finding {
            seal,
            episode: EPISODE,
            requisite: Requisite::Grounds,
            form: Form::Found,
            rests: [rest, 255],
            rests_used: 1,
        }));
    }
    assert_eq!(validity(&s.docket), [false; 64]);
}

#[test]
fn validity_only_grows_as_records_arrive() {
    let (_, full, _) = fixtures().swap_remove(11);
    let mut partial = blank();
    let mut before = validity(&partial);
    for (k, &arrived) in full.entries.iter().enumerate() {
        if let Some(minted) = mint(arrived) {
            partial = insert(partial, minted);
        }
        let after = validity(&partial);
        assert!(subset(&before, &after), "{k}");
        before = after;
    }
    assert_eq!(partial, full);
}

#[test]
fn suspension_keeps_validity_and_removes_eligibility() {
    let mut e = Episode::new();
    e.found(&A_REQUISITES).found(&W_REQUISITES);
    let r = e.close(true, false);
    let valid = validity(&e.sheet.docket);
    let eligible = eligibility(&e.sheet.docket, &valid);
    assert!(valid[r.a as usize] && valid[r.w as usize]);
    assert!(!eligible[r.a as usize], "ἐπεχόμενον");
    assert!(!eligible[r.w as usize], "ἐπὶ ἐπεχομένῳ κείμενον");
    assert!(subset(&eligible, &valid));
}

#[test]
fn a_declaration_or_silence_never_discharges_a_premise() {
    for form in [Form::Declared, Form::Silent] {
        let mut e = Episode::new();
        let kept = e.sheet.finding(Requisite::Deviation, form);
        e.seated(Requisite::Deviation, kept).found(&A_REQUISITES);
        let r = e.close(false, false);
        let valid = validity(&e.sheet.docket);
        assert!(valid[kept as usize], "ἡ ἀναγραφὴ αὐτὴ ἔγκυρος");
        assert!(!valid[r.a as usize]);
        assert_eq!(
            status(&e.sheet.docket, query(Scheme::Nonadherence)),
            Shown::Undetermined
        );
    }
}

#[test]
fn a_missing_premise_is_undetermined_never_contested() {
    let mut e = Episode::new();
    let rest: Vec<Requisite> = A_REQUISITES
        .into_iter()
        .filter(|&r| r != Requisite::Opportunity)
        .collect();
    e.found(&rest);
    let r = e.close(false, false);
    let objection = e.sheet.objection();
    e.sheet
        .attack(objection, r.a, Thrust::Rebuttal, Burden::Challenger);
    for q in [Scheme::Nonadherence, Scheme::Weakness, Scheme::Abandonment] {
        assert_eq!(status(&e.sheet.docket, query(q)), Shown::Undetermined);
        assert_eq!(raw_status(&e.sheet.docket, query(q)), Shown::Undetermined);
    }
}

#[test]
fn an_attack_on_a_premise_reaches_every_dependent_argument() {
    let e = defeater_of_defeater();
    let d = e.sheet.docket;
    let valid = validity(&d);
    let eligible = eligibility(&d, &valid);
    let graph = compile(&d, &valid, &eligible);
    let attackers = |a: usize| (0..64).filter(|&b| graph[a][b]).collect::<Vec<_>>();
    let of = |objection: bool| -> Vec<usize> {
        (0..64)
            .filter(|&k| {
                matches!(d.entries[k], Entry::Argument(x)
                    if matches!(x.scheme, Scheme::Objection) == objection)
            })
            .collect()
    };
    let routes = of(false);
    let (challenge, defense) = (of(true)[0], of(true)[1]);
    let a = routes[0];
    let w = routes[1];
    assert_eq!(attackers(a), vec![challenge]);
    assert_eq!(attackers(w), vec![challenge], "W ἐπὶ τῷ A κεῖται");
    assert_eq!(attackers(challenge), vec![defense]);
    assert!(attackers(routes[2]).is_empty(), "B ἀνεπιλεκτός");
    let dependents = dependence(&d, e.at(Requisite::Priority));
    assert!(dependents[a] && dependents[w] && dependents[routes[2]]);
}

#[test]
fn a_misdirected_or_ineligible_attack_compiles_to_nothing() {
    let cases: [(Thrust, bool, bool); 4] = [
        (Thrust::Undermining, false, true),
        (Thrust::Rebuttal, true, false),
        (Thrust::Undercutting, true, false),
        (Thrust::Rebuttal, false, true),
    ];
    for (thrust, at_finding, suspended) in cases {
        let mut e = Episode::new();
        e.found(&A_REQUISITES).found(&W_REQUISITES);
        let r = e.close(false, false);
        let grounds = e.sheet.finding(Requisite::Grounds, Form::Found);
        let from = e
            .sheet
            .argument(Scheme::Objection, &[grounds], &[], suspended);
        let to = if at_finding {
            e.at(Requisite::Identity)
        } else {
            r.a
        };
        e.sheet.attack(from, to, thrust, Burden::Challenger);
        let d = e.sheet.docket;
        let valid = validity(&d);
        let eligible = eligibility(&d, &valid);
        assert_eq!(compile(&d, &valid, &eligible), [[false; 64]; 64]);
        assert_eq!(
            shown(&d),
            [Shown::Supported, Shown::Supported, Shown::Undetermined]
        );
    }
}

#[test]
fn burden_never_changes_the_graph() {
    let mut seen = Vec::new();
    for burden in [Burden::Proponent, Burden::Challenger, Burden::Exception] {
        let mut e = Episode::new();
        e.found(&A_REQUISITES);
        let r = e.close(false, false);
        let objection = e.sheet.objection();
        let seal = e.sheet.attack(objection, r.a, Thrust::Undercutting, burden);
        let d = e.sheet.docket;
        assert!(
            matches!(d.entries[seal as usize], Entry::Attack(x) if x.burden == burden && x.question == seal)
        );
        let valid = validity(&d);
        let eligible = eligibility(&d, &valid);
        seen.push((compile(&d, &valid, &eligible), shown(&d)));
    }
    assert!(seen.windows(2).all(|w| w[0] == w[1]));
    assert_eq!(seen[0].1[0], Shown::Contested);
}

pub(super) fn graph_of(edges: u16, n: usize) -> (Graph, [bool; 64]) {
    let mut graph = [[false; 64]; 64];
    let mut nodes = [false; 64];
    for (a, row) in graph.iter_mut().enumerate().take(n) {
        nodes[a] = true;
        for (b, cell) in row.iter_mut().enumerate().take(n) {
            *cell = edges & (1 << (a * n + b)) != 0;
        }
    }
    (graph, nodes)
}

// Ὁρισμὸς ἀνεξάρτητος τῆς ἐπαναλήψεως: σύνολον ἀστασίαστον ὃ ἴσον ἐστὶ τοῖς
// ὑπ' αὐτοῦ ἀμυνομένοις.
fn complete(graph: &Graph, n: usize, set: u8) -> bool {
    let inside = |k: usize| set & (1 << k) != 0;
    let attacks = |b: usize, a: usize| graph[a][b];
    let free = (0..n).all(|a| (0..n).all(|b| !(inside(a) && inside(b) && attacks(b, a))));
    let defends =
        |a: usize| (0..n).all(|b| !attacks(b, a) || (0..n).any(|c| inside(c) && attacks(c, b)));
    free && (0..n).all(|a| inside(a) == defends(a))
}

#[test]
fn the_labeling_is_the_least_complete_extension_on_four_nodes() {
    for edges in 0..=u16::MAX {
        let (graph, nodes) = graph_of(edges, 4);
        let accepted = labeling(&graph, &nodes);
        let out = rejected(&graph, &nodes, &accepted);
        let set = (0..4).fold(0u8, |m, k| if accepted[k] { m | (1 << k) } else { m });
        assert!(complete(&graph, 4, set), "{edges}");
        for other in 0..16u8 {
            if complete(&graph, 4, other) {
                assert_eq!(set & !other, 0, "{edges}: ἐλάχιστον");
            }
        }
        assert_eq!(characteristic(&graph, &nodes, &accepted), accepted);
        for a in 0..64 {
            assert!(!(accepted[a] && out[a]), "ἀστασίαστον");
            assert!(subset(&accepted, &nodes) && subset(&out, &nodes));
        }
    }
}

#[test]
fn mutual_and_self_attack_stay_undecided() {
    let (mutual, nodes) = graph_of(0b0110, 2);
    let accepted = labeling(&mutual, &nodes);
    assert_eq!(accepted, [false; 64]);
    assert_eq!(rejected(&mutual, &nodes, &accepted), [false; 64]);
    let (selfish, nodes) = graph_of(1, 1);
    assert_eq!(labeling(&selfish, &nodes), [false; 64]);
}

/// Θ. N (laws.rs τοῦ `attribution`, 435-460): σημεῖον ἑνώσεως μόνον, ἅπαξ
/// τεθέν, οὐκ ἀναιρεῖται ὅταν ὁ b ἔλθῃ· ἡ ζῶσα δικαίωσις ἀναιρεῖται καὶ
/// ἐπανέρχεται.
#[test]
fn a_defeater_defeater_makes_live_warrant_nonmonotone() {
    let mut e = Episode::new();
    e.found(&A_REQUISITES);
    let r = e.close(false, false);
    let q = query(Scheme::Nonadherence);
    let mut trace = vec![(status(&e.sheet.docket, q), raw_status(&e.sheet.docket, q))];
    let b = e.sheet.objection();
    e.sheet
        .attack(b, r.a, Thrust::Undercutting, Burden::Challenger);
    trace.push((status(&e.sheet.docket, q), raw_status(&e.sheet.docket, q)));
    let c = e.sheet.objection();
    e.sheet.attack(c, b, Thrust::Rebuttal, Burden::Proponent);
    trace.push((status(&e.sheet.docket, q), raw_status(&e.sheet.docket, q)));
    assert_eq!(
        trace,
        [
            (Shown::Supported, Shown::Supported),
            (Shown::Contested, Shown::Contested),
            (Shown::Supported, Shown::Contested),
        ]
    );
}

/// Θ. U ἐπὶ πάντων τῶν γραφημάτων τριῶν κόμβων (§13.4).
#[test]
fn a_fresh_undercutter_rejects_its_target() {
    for edges in 0..512u16 {
        for target in 0..3 {
            let (mut graph, mut nodes) = graph_of(edges, 3);
            nodes[3] = true;
            graph[target][3] = true;
            let accepted = labeling(&graph, &nodes);
            assert!(accepted[3], "ἀπρόσβλητος");
            assert!(!accepted[target]);
            assert!(rejected(&graph, &nodes, &accepted)[target]);
        }
    }
}

fn two_routes(undercut_both: bool) -> (Docket, Docket) {
    let mut s = Sheet::new();
    let old: Vec<u8> = A_REQUISITES
        .into_iter()
        .map(|r| s.finding(r, Form::Found))
        .collect();
    let old = s.argument(Scheme::Nonadherence, &old, &[], false);
    let challenge = s.objection();
    s.attack(challenge, old, Thrust::Undercutting, Burden::Challenger);
    let before = s.docket;
    let fresh: Vec<u8> = A_REQUISITES
        .into_iter()
        .map(|r| s.finding(r, Form::Found))
        .collect();
    let fresh = s.argument(Scheme::Nonadherence, &fresh, &[], false);
    if undercut_both {
        let second = s.objection();
        s.attack(second, fresh, Thrust::Undercutting, Burden::Challenger);
    }
    (before, s.docket)
}

/// Ἡ ἀνεξάρτητος ὁδὸς ἀπὸ ἀμφισβητουμένου εἰς ἠρεισμένον (Θ. D, §13.5), καὶ τὸ
/// ὅριον τοῦ Θ. U: ὁ ὑποτέμνων πάσας τὰς ἐπιλεκτὰς ὁδοὺς ὀφείλει προσβάλλειν.
#[test]
fn independent_support_and_the_undercutter_boundary() {
    let q = query(Scheme::Nonadherence);
    let (before, after) = two_routes(false);
    assert_eq!(status(&before, q), Shown::Contested);
    assert_eq!(status(&after, q), Shown::Supported);
    let (_, both) = two_routes(true);
    assert_eq!(status(&both, q), Shown::Contested);
}

#[test]
fn reminting_changes_nothing() {
    for (name, docket, expected) in fixtures() {
        let mut again = docket;
        for minted in minted_entries(&docket) {
            again = insert(again, minted);
        }
        assert_eq!(again, docket, "{name}");
        assert_eq!(shown(&again), expected, "{name}");
    }
}

#[test]
fn a_seal_keeps_its_first_content() {
    let (_, docket, expected) = fixtures().swap_remove(1);
    let a = docket
        .entries
        .iter()
        .find_map(|&e| match e {
            Entry::Argument(a) if a.scheme == Scheme::Nonadherence => Some(a),
            _ => None,
        })
        .expect("ὁ λόγος A");
    let rival = Argument {
        suspended: true,
        ..a
    };
    let kept = insert(docket, mint(Entry::Argument(rival)).expect("δεκτόν"));
    assert_eq!(kept, docket);
    assert_eq!(shown(&kept), expected);
}

/// Θ. R: ἄνευ ἐγκύρου εὑρήματος `Discharge` οὐδεὶς ἔγκυρος λόγος W.
#[test]
fn no_weakness_argument_without_a_discharge() {
    for (name, docket, _) in fixtures() {
        let valid = validity(&docket);
        let discharged = (0..64).any(|k| {
            valid[k]
                && matches!(docket.entries[k], Entry::Finding(f)
                    if f.requisite == Requisite::Discharge && f.form == Form::Found)
        });
        let weak = (0..64).any(|k| {
            valid[k]
                && matches!(docket.entries[k], Entry::Argument(a) if a.scheme == Scheme::Weakness)
        });
        assert!(discharged || !weak, "{name}");
    }
}

/// Θ. AB: ἐν ἑνὶ ἐπεισοδίῳ τὸ A καὶ τὸ B ἀμφότερα ἠρεισμένα.
#[test]
fn a_and_b_coexist() {
    let (name, docket, _) = fixtures().swap_remove(3);
    assert_eq!(name, "fitting_revision");
    assert_eq!(
        status(&docket, query(Scheme::Nonadherence)),
        Shown::Supported
    );
    assert_eq!(
        status(&docket, query(Scheme::Abandonment)),
        Shown::Supported
    );
}

#[test]
fn the_excuse_needs_its_resistance() {
    let with = excused(true).sheet.docket;
    let without = excused(false).sheet.docket;
    assert_eq!(status(&with, query(Scheme::Weakness)), Shown::Contested);
    assert_eq!(status(&without, query(Scheme::Weakness)), Shown::Supported);
    assert_eq!(status(&with, query(Scheme::Excuse)), Shown::Supported);
    assert_eq!(status(&without, query(Scheme::Excuse)), Shown::Undetermined);
}

#[test]
fn another_episode_is_another_question() {
    let (_, docket, _) = fixtures().swap_remove(1);
    let other = Query {
        scheme: Scheme::Nonadherence,
        episode: EPISODE + 1,
    };
    assert_eq!(status(&docket, other), Shown::Undetermined);
    let mut e = Episode::new();
    e.found(&B_REQUISITES);
    e.close(false, false);
    assert_eq!(
        status(&e.sheet.docket, query(Scheme::Abandonment)),
        Shown::Supported
    );
}

fn minted_entries(docket: &Docket) -> Vec<Minted> {
    docket.entries.iter().filter_map(|&e| mint(e)).collect()
}

fn compiled(docket: &Docket) -> (Graph, [bool; 64]) {
    let valid = validity(docket);
    let eligible = eligibility(docket, &valid);
    (compile(docket, &valid, &eligible), eligible)
}

fn included(old: &Graph, old_nodes: &[bool; 64], graph: &Graph, nodes: &[bool; 64]) -> bool {
    subset(old_nodes, nodes) && (0..64).all(|a| subset(&old[a], &graph[a]))
}

/// Ἡ αὔξησις ἐγκλείει τὸ παλαιόν· ἡ `relabel` ἴση τῇ `labeling` τοῦ νέου, καὶ
/// ἔξω τοῦ ἐπηρεασμένου IN καὶ OUT μένουσιν (L2)· ἡ παλαιὰ ἀπόδειξις ἐκ τῶν
/// ἔξω ῥιζῶν τετμημένη αὐτολεξεὶ δεκτὴ μένει (Θ. H).
fn relabels(old: &Graph, old_nodes: &[bool; 64], graph: &Graph, nodes: &[bool; 64]) -> [bool; 64] {
    assert!(included(old, old_nodes, graph, nodes), "αὔξησις");
    let before = labeling(old, old_nodes);
    let region = affected(old, old_nodes, graph, nodes);
    let after = labeling(graph, nodes);
    assert_eq!(relabel(graph, nodes, &before, &region), after);
    let (out_before, out_after) = (
        rejected(old, old_nodes, &before),
        rejected(graph, nodes, &after),
    );
    for k in (0..64).filter(|&k| !region[k]) {
        assert_eq!((before[k], out_before[k]), (after[k], out_after[k]), "{k}");
    }
    let outside: [bool; 64] = core::array::from_fn(|k| !region[k]);
    let cut = rooted(old, old_nodes, &stage_proof(old, old_nodes), &outside);
    assert!(certified(graph, nodes, &cut), "Θ. H");
    region
}

fn grows(old: &Docket, new: &Docket) -> [bool; 64] {
    let (og, on) = compiled(old);
    let (ng, nn) = compiled(new);
    relabels(&og, &on, &ng, &nn)
}

#[test]
fn relabel_equals_labeling_on_every_fixture_prefix() {
    for (name, docket, _) in fixtures() {
        let minted = minted_entries(&docket);
        let mut prefix = blank();
        let mut prefixes = vec![prefix];
        for &m in &minted {
            prefix = insert(prefix, m);
            prefixes.push(prefix);
        }
        assert_eq!(prefix, docket, "{name}");
        for pair in prefixes.windows(2) {
            grows(&pair[0], &pair[1]);
        }
        for old in &prefixes {
            grows(old, &docket);
        }
    }
}

#[test]
fn a_premise_that_activates_an_old_argument_seeds_it() {
    let mut e = Episode::new();
    let rest: Vec<Requisite> = A_REQUISITES
        .into_iter()
        .filter(|&r| r != Requisite::Opportunity)
        .collect();
    e.found(&rest).found(&W_REQUISITES);
    let missing = e.sheet.seal();
    e.seated(Requisite::Opportunity, missing);
    let r = e.close(false, false);
    let objection = e.sheet.objection();
    e.sheet
        .attack(objection, r.a, Thrust::Undercutting, Burden::Challenger);
    let before = e.sheet.docket;
    e.sheet.put(Entry::Finding(Finding {
        seal: missing,
        episode: EPISODE,
        requisite: Requisite::Opportunity,
        form: Form::Found,
        rests: [255; 2],
        rests_used: 0,
    }));
    let (og, on) = compiled(&before);
    assert!(!on[r.a as usize] && on[objection as usize]);
    let region = grows(&before, &e.sheet.docket);
    let (ng, nn) = compiled(&e.sheet.docket);
    assert!(
        nn[r.a as usize]
            && ng[r.a as usize][objection as usize]
            && !og[r.a as usize][objection as usize]
    );
    assert!(
        region[r.a as usize] && region[r.w as usize],
        "ὁ ἐπὶ τῷ A κείμενος"
    );
    assert!(!region[objection as usize]);
}

#[test]
fn an_attack_on_a_shared_premise_seeds_every_dependent() {
    let mut e = Episode::new();
    e.found(&A_REQUISITES)
        .found(&W_REQUISITES)
        .found(&B_REQUISITES);
    let r = e.close(false, false);
    let before = e.sheet.docket;
    let challenge = e.sheet.objection();
    let prior = e.at(Requisite::Priority);
    e.sheet
        .attack(challenge, prior, Thrust::Undermining, Burden::Challenger);
    let region = grows(&before, &e.sheet.docket);
    for route in [r.a, r.w, r.b] {
        assert!(region[route as usize], "{route}");
    }
    assert!(region[challenge as usize], "νέος κόμβος");
    let q = query(Scheme::Nonadherence);
    assert_eq!(status(&before, q), Shown::Supported);
    assert_eq!(status(&e.sheet.docket, q), Shown::Contested);
}

#[test]
fn an_attack_between_old_records_seeds_only_its_target_onward() {
    let mut e = Episode::new();
    e.found(&A_REQUISITES).found(&W_REQUISITES);
    let r = e.close(false, false);
    let objection = e.sheet.objection();
    let before = e.sheet.docket;
    e.sheet
        .attack(objection, r.a, Thrust::Rebuttal, Burden::Challenger);
    let (_, on) = compiled(&before);
    assert!(
        on[r.a as usize] && on[objection as usize],
        "ἀμφότεροι παλαιοί"
    );
    let region = grows(&before, &e.sheet.docket);
    assert!(region[r.a as usize] && region[r.w as usize]);
    assert!(!region[objection as usize]);
}

fn edges_of(nodes: &[usize], edges: &[(usize, usize)]) -> (Graph, [bool; 64]) {
    let mut graph = [[false; 64]; 64];
    let mut held = [false; 64];
    for &k in nodes {
        held[k] = true;
    }
    for &(from, to) in edges {
        graph[to][from] = true;
    }
    (graph, held)
}

/// Οἱ μάρτυρες τοῦ RQ37 (§10.2) ἐπὶ γραφημάτων.
#[test]
fn the_report_witnesses_relabel_exactly() {
    // Ὅριον ἀνεπίκριτον: b→b, προστεθείσης b→a.
    let (og, on) = edges_of(&[0, 1], &[(1, 1)]);
    let (ng, nn) = edges_of(&[0, 1], &[(1, 1), (1, 0)]);
    let region = relabels(&og, &on, &ng, &nn);
    assert_eq!(labeling(&ng, &nn), [false; 64]);
    assert!(region[0] && !region[1]);
    let (cut, alone) = edges_of(&[0], &[]);
    assert!(
        labeling(&cut, &alone)[0],
        "τὸ ὅριον ἀφαιρεθὲν ψευδῶς δέχεται"
    );
    // Παλαιὰ τελεία λύσις: a→b, προστεθείσης b→a.
    let (og, on) = edges_of(&[0, 1], &[(0, 1)]);
    let (ng, nn) = edges_of(&[0, 1], &[(0, 1), (1, 0)]);
    let stale = labeling(&og, &on);
    assert_eq!(characteristic(&ng, &nn, &stale), stale);
    assert_eq!(
        relabel(&ng, &nn, &stale, &[false; 64]),
        stale,
        "σπόρος ἐλλιπής"
    );
    relabels(&og, &on, &ng, &nn);
    assert_eq!(labeling(&ng, &nn), [false; 64]);
    // Πλάγιος ἀπώλεια: a→d→b, προστεθέντος c→a.
    let (og, on) = edges_of(&[0, 1, 2], &[(0, 2), (2, 1)]);
    let (ng, nn) = edges_of(&[0, 1, 2, 3], &[(0, 2), (2, 1), (3, 0)]);
    relabels(&og, &on, &ng, &nn);
    let after = labeling(&ng, &nn);
    assert!(labeling(&og, &on)[0] && labeling(&og, &on)[1]);
    assert!(!after[0] && !after[1] && after[2] && after[3]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// Ἡ `relabel` ἴση τῇ `labeling` ἐπὶ πάσης αὐξήσεως, καὶ ἔξω τοῦ
    /// `affected` ἡ παλαιὰ ἐπιγραφὴ μένει.
    #[test]
    fn relabel_equals_labeling_under_growth(
        old_nodes in proptest::collection::vec(0..12usize, 0..10),
        old_edges in proptest::collection::vec((0..12usize, 0..12usize), 0..24),
        new_nodes in proptest::collection::vec(0..12usize, 0..4),
        new_edges in proptest::collection::vec((0..12usize, 0..12usize), 0..6),
    ) {
        let (og, on) = edges_of(&old_nodes, &old_edges);
        let nodes: Vec<usize> = old_nodes.iter().chain(&new_nodes).copied().collect();
        let edges: Vec<(usize, usize)> = old_edges.iter().chain(&new_edges).copied().collect();
        let (ng, nn) = edges_of(&nodes, &edges);
        let region = relabels(&og, &on, &ng, &nn);
        if new_nodes.iter().all(|k| on[*k]) && new_edges.iter().all(|&(b, a)| og[a][b]) {
            prop_assert_eq!(region, [false; 64]);
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// Ἡ τάξις τῆς ἀφίξεως καὶ ἡ ἐπανάληψις οὐδὲν μεταβάλλουσιν.
    #[test]
    fn arrival_order_and_repetition_change_nothing(
        case in 0..21usize,
        order in Just((0..64usize).collect::<Vec<_>>()).prop_shuffle(),
        repeats in proptest::collection::vec(0..64usize, 0..16),
    ) {
        let (_, docket, expected) = fixtures().swap_remove(case);
        let minted = minted_entries(&docket);
        let mut replayed = blank();
        for &k in order.iter().chain(repeats.iter()) {
            if let Some(&m) = minted.get(k % minted.len().max(1)) {
                replayed = insert(replayed, m);
            }
        }
        prop_assert_eq!(replayed, docket);
        prop_assert_eq!(shown(&replayed), expected);
    }
}
