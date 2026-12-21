//! Ἡ γένεσις τῶν ἀποδείξεων καὶ ἡ ἐκ ῥιζῶν τομή (RQ42 §6), ἐνταῦθα μόνον·
//! ὁ ἔλεγχος `certified` ὁ ἐξαχθείς. Ἡ τάξις κατὰ στάδιον τῆς ἐπαναλήψεως:
//! IN ἐν τῷ σταδίῳ `s` ἔχει 2s - 2, OUT ὑπὸ τοῦ σταδίου `t` ἡττηθὲν 2t - 1.

use super::fixture::{A_REQUISITES, Episode, W_REQUISITES, fixtures, query, shown};
use super::laws::graph_of;
use super::*;

use Mark::{Accepted, Rejected, Unmarked, Unresolved};

const BLANK: Proof = Proof {
    marks: [Unmarked; 64],
    order: [255; 64],
    reason: [255; 64],
};

// Τὰ στάδια ἐκ τοῦ κενοῦ μέχρι τοῦ σταθεροῦ σημείου.
fn iterates(graph: &Graph, nodes: &[bool; 64]) -> Vec<[bool; 64]> {
    let mut stages = vec![[false; 64]];
    loop {
        let last = *stages.last().expect("τὸ κενόν");
        let next = characteristic(graph, nodes, &last);
        if next == last {
            return stages;
        }
        stages.push(next);
    }
}

fn first(stages: &[[bool; 64]], hit: impl Fn(&[bool; 64]) -> bool) -> usize {
    stages.iter().position(hit).expect("ἐν τῷ σταθερῷ")
}

/// Ἡ πλήρης ἀπόδειξις κατὰ στάδιον (RQ42 §6.1): ὁ αἴτιος τοῦ OUT ὁ ἐλάχιστος
/// IN τοῦ σταδίου ἐν ᾧ ἡττήθη, ὁ τοῦ UNDEC ὁ ἐλάχιστος UNDEC προσβάλλων.
pub(super) fn stage_proof(graph: &Graph, nodes: &[bool; 64]) -> Proof {
    let stages = iterates(graph, nodes);
    let accepted = *stages.last().expect("τὸ κενόν");
    let out = rejected(graph, nodes, &accepted);
    let undec: [bool; 64] = core::array::from_fn(|k| nodes[k] && !accepted[k] && !out[k]);
    let mut proof = BLANK;
    for k in 0..64 {
        if accepted[k] {
            let s = first(&stages, |t| t[k]);
            proof.marks[k] = Accepted;
            proof.order[k] = u8::try_from(2 * s - 2).expect("ἐν u8");
        } else if out[k] {
            let t = first(&stages, |t| beaten(&graph[k], t, 0));
            let cause = (0..64).find(|&j| graph[k][j] && stages[t][j]).expect("IN");
            proof.marks[k] = Rejected;
            proof.order[k] = u8::try_from(2 * t - 1).expect("ἐν u8");
            proof.reason[k] = u8::try_from(cause).expect("ἐν u8");
        } else if undec[k] {
            let cause = (0..64)
                .find(|&j| graph[k][j] && nodes[j] && undec[j])
                .expect("UNDEC");
            proof.marks[k] = Unresolved;
            proof.reason[k] = u8::try_from(cause).expect("ἐν u8");
        }
    }
    proof
}

/// Ἡ τομὴ ἐκ ῥιζῶν (RQ42 §6.2): ἃ αἱ ῥίζαι ἀπαιτοῦσι μένει, τὰ λοιπὰ
/// ἀνεπίγραφα.
pub(super) fn rooted(
    graph: &Graph,
    nodes: &[bool; 64],
    proof: &Proof,
    roots: &[bool; 64],
) -> Proof {
    let mut keep: [bool; 64] = core::array::from_fn(|k| roots[k] && proof.marks[k] != Unmarked);
    let mut grown = true;
    while grown {
        grown = false;
        for k in 0..64 {
            if !keep[k] {
                continue;
            }
            let attackers = (0..64).filter(|&j| graph[k][j] && nodes[j]);
            let needed: Vec<usize> = match proof.marks[k] {
                Accepted => attackers.collect(),
                Rejected => vec![proof.reason[k] as usize],
                Unresolved => attackers.chain([proof.reason[k] as usize]).collect(),
                Unmarked => Vec::new(),
            };
            for j in needed {
                if !keep[j] {
                    keep[j] = true;
                    grown = true;
                }
            }
        }
    }
    let mut cut = BLANK;
    for k in (0..64).filter(|&k| keep[k]) {
        cut.marks[k] = proof.marks[k];
        cut.order[k] = proof.order[k];
        cut.reason[k] = proof.reason[k];
    }
    cut
}

fn only(k: usize) -> [bool; 64] {
    core::array::from_fn(|j| j == k)
}

// Αἱ ἀληθεῖς ἐπιγραφαί.
fn truth(graph: &Graph, nodes: &[bool; 64]) -> [Mark; 64] {
    let accepted = labeling(graph, nodes);
    let out = rejected(graph, nodes, &accepted);
    core::array::from_fn(|k| {
        if accepted[k] {
            Accepted
        } else if out[k] {
            Rejected
        } else if nodes[k] {
            Unresolved
        } else {
            Unmarked
        }
    })
}

// Δεκτὴ ἀπόδειξις οὐδὲν ψεῦδος ἐπιγράφει.
fn sound(graph: &Graph, nodes: &[bool; 64], proof: &Proof) -> bool {
    let true_marks = truth(graph, nodes);
    (0..64).all(|k| proof.marks[k] == Unmarked || proof.marks[k] == true_marks[k])
}

fn proof_of(entries: &[(usize, Mark, u8, u8)]) -> Proof {
    let mut proof = BLANK;
    for &(k, mark, rank, cause) in entries {
        proof.marks[k] = mark;
        proof.order[k] = rank;
        proof.reason[k] = cause;
    }
    proof
}

// Αἱ ἀκμαὶ ὡς (ὁ προσβάλλων, ὁ προσβαλλόμενος).
fn edges(nodes: &[usize], pairs: &[(usize, usize)]) -> (Graph, [bool; 64]) {
    let mut graph = [[false; 64]; 64];
    let mut held = [false; 64];
    for &k in nodes {
        held[k] = true;
    }
    for &(from, to) in pairs {
        graph[to][from] = true;
    }
    (graph, held)
}

#[test]
fn every_four_node_graph_has_an_accepted_exact_proof_and_rooted_slices() {
    for code in 0..=u16::MAX {
        let (graph, nodes) = graph_of(code, 4);
        let proof = stage_proof(&graph, &nodes);
        assert!(certified(&graph, &nodes, &proof), "{code}");
        assert_eq!(proof.marks, truth(&graph, &nodes), "{code}");
        for k in 0..4 {
            let cut = rooted(&graph, &nodes, &proof, &only(k));
            assert!(certified(&graph, &nodes, &cut), "{code}: {k}");
            assert_eq!(cut.marks[k], proof.marks[k]);
        }
    }
}

/// Αἱ 1.296 κανονικαὶ ἀποδείξεις ἐπὶ τῶν 16 γραφημάτων δύο κόμβων (RQ42
/// §12.1)· ἡ δεκτὴ ἀληθής. Ἄνευ μοναδικότητος τῆς τάξεως πλείους δέχεται.
#[test]
fn every_normalized_two_node_proof_that_is_accepted_is_true() {
    let options: Vec<(Mark, u8, u8)> = [(Unmarked, 255, 255)]
        .into_iter()
        .chain((0..2).map(|p| (Accepted, p, 255)))
        .chain((0..2).flat_map(|p| (0..2).map(move |r| (Rejected, p, r))))
        .chain((0..2).map(|r| (Unresolved, 255, r)))
        .collect();
    assert_eq!(options.len(), 9);
    let (mut seen, mut accepted) = (0, 0);
    for code in 0..16u16 {
        let (graph, nodes) = graph_of(code, 2);
        for &(m0, p0, r0) in &options {
            for &(m1, p1, r1) in &options {
                let proof = proof_of(&[(0, m0, p0, r0), (1, m1, p1, r1)]);
                seen += 1;
                if certified(&graph, &nodes, &proof) {
                    accepted += 1;
                    assert!(sound(&graph, &nodes, &proof), "{code}: {proof:?}");
                }
            }
        }
    }
    assert_eq!(seen, 1296);
    assert_eq!(accepted, ACCEPTED_TWO_NODE);
}

// Ἡ ἔκθεσις 66 δέχεται μετὰ τῆς μοναδικότητος· αἱ δύο πλείους ἰσότιμοι
// τάξεις ἀνεξαρτήτων IN.
const ACCEPTED_TWO_NODE: usize = 68;

type Case = (
    &'static str,
    &'static [usize],
    &'static [(usize, usize)],
    &'static [(usize, Mark, u8, u8)],
);

const CHAIN: &[(usize, usize)] = &[(0, 1), (1, 2)];
const MUTUAL: &[(usize, usize)] = &[(1, 0), (0, 1)];
const SELFISH: &[(usize, usize)] = &[(0, 0), (2, 0), (1, 1), (1, 2)];
const LOOPED: &[(usize, usize)] = &[(0, 0), (1, 0)];

/// Αἱ ὀκτὼ τῆς ἐκθέσεως ἀποδείξεις (`validation/fixtures.json`).
const REPORTED: [Case; 9] = [
    (
        "reinstatement_chain",
        &[0, 1, 2],
        CHAIN,
        &[
            (0, Accepted, 0, 255),
            (1, Rejected, 1, 0),
            (2, Accepted, 2, 255),
        ],
    ),
    (
        "mutual_attack",
        &[0, 1],
        MUTUAL,
        &[(0, Unresolved, 255, 1), (1, Unresolved, 255, 0)],
    ),
    (
        "self_attacking_boundary_attacker",
        &[0, 1, 2],
        SELFISH,
        &[
            (0, Unresolved, 255, 0),
            (1, Unresolved, 255, 1),
            (2, Unresolved, 255, 1),
        ],
    ),
    (
        "self_loop_with_in_boundary",
        &[0, 1],
        LOOPED,
        &[(0, Rejected, 1, 1), (1, Accepted, 0, 255)],
    ),
    (
        "indirect_two_route_loss_before",
        &[0, 1, 2, 3],
        &[(0, 1), (1, 2), (1, 3)],
        &[
            (0, Accepted, 0, 255),
            (1, Rejected, 1, 0),
            (2, Accepted, 2, 255),
            (3, Accepted, 3, 255),
        ],
    ),
    (
        "indirect_two_route_loss_after",
        &[0, 1, 2, 3, 4],
        &[(4, 0), (0, 1), (1, 2), (1, 3)],
        &[
            (0, Rejected, 1, 4),
            (1, Accepted, 2, 255),
            (2, Rejected, 3, 1),
            (3, Rejected, 4, 1),
            (4, Accepted, 0, 255),
        ],
    ),
    (
        "propagated_undermining_graph",
        &[1, 2],
        &[(2, 1)],
        &[(1, Rejected, 1, 2), (2, Accepted, 0, 255)],
    ),
    (
        "stage_order_not_support_minimal",
        &[0, 1, 2, 3, 4],
        &[(1, 0), (2, 0), (3, 1), (4, 1), (4, 2)],
        &[
            (0, Accepted, 4, 255),
            (1, Rejected, 2, 3),
            (2, Rejected, 3, 4),
            (3, Accepted, 0, 255),
            (4, Accepted, 1, 255),
        ],
    ),
    (
        "stage_order_not_support_minimal_smaller",
        &[0, 1, 2, 3, 4],
        &[(1, 0), (2, 0), (3, 1), (4, 1), (4, 2)],
        &[
            (0, Accepted, 4, 255),
            (1, Rejected, 2, 4),
            (2, Rejected, 3, 4),
            (4, Accepted, 1, 255),
        ],
    ),
];

/// Αἱ δεκαέξ τῶν δεκαοκτὼ νοθεύσεων (`negative_suite`) ἃς ὁ τύπος ἐκφράζει.
/// Τὸ `unknown_tag` ὁ τύπος οὐκ ἐκφράζει· τὰ δύο τῆς καθαρότητος τοῦ
/// γραφήματος κατωτέρω, ὅτι ὁ ἔλεγχος τοὺς στίχους τοῖς κόμβοις περιορίζει.
const TAMPERED: [Case; 15] = [
    (
        "omitted_incoming_attacker",
        &[0, 1, 2],
        CHAIN,
        &[(0, Accepted, 0, 255), (2, Accepted, 2, 255)],
    ),
    (
        "out_reason_is_out",
        &[0, 1, 2],
        CHAIN,
        &[
            (0, Accepted, 0, 255),
            (1, Rejected, 1, 1),
            (2, Accepted, 2, 255),
        ],
    ),
    (
        "out_reason_is_non_attacker",
        &[0, 1, 2],
        CHAIN,
        &[
            (0, Accepted, 0, 255),
            (1, Rejected, 1, 2),
            (2, Accepted, 2, 255),
        ],
    ),
    (
        "duplicate_proof_position",
        &[0, 1, 2],
        CHAIN,
        &[
            (0, Accepted, 0, 255),
            (1, Rejected, 1, 0),
            (2, Accepted, 0, 255),
        ],
    ),
    (
        "non_padding_absent_reason",
        &[0, 1, 2],
        CHAIN,
        &[
            (0, Accepted, 0, 255),
            (1, Rejected, 1, 0),
            (2, Accepted, 2, 255),
            (63, Unmarked, 255, 0),
        ],
    ),
    (
        "tag_outside_node_set",
        &[0, 1, 2],
        CHAIN,
        &[
            (0, Accepted, 0, 255),
            (1, Rejected, 1, 0),
            (2, Accepted, 2, 255),
            (63, Accepted, 255, 255),
        ],
    ),
    (
        "complete_but_nongrounded_mutual_attack",
        &[0, 1],
        MUTUAL,
        &[(0, Accepted, 0, 255), (1, Rejected, 1, 0)],
    ),
    (
        "undec_missing_internal_predecessor",
        &[0, 1],
        MUTUAL,
        &[(0, Unresolved, 255, 1)],
    ),
    (
        "undec_false_internal_reason",
        &[0, 1],
        MUTUAL,
        &[(0, Unresolved, 255, 0), (1, Unresolved, 255, 0)],
    ),
    (
        "self_loop_core_ignores_boundary",
        &[0, 1, 2],
        SELFISH,
        &[(0, Unresolved, 255, 0)],
    ),
    (
        "undec_has_in_attacker",
        &[0, 1],
        LOOPED,
        &[(0, Unresolved, 255, 0), (1, Accepted, 0, 255)],
    ),
    ("unattacked_undec", &[0], &[], &[(0, Unresolved, 255, 0)]),
    (
        "in_has_nonpadding_reason",
        &[0],
        &[],
        &[(0, Accepted, 0, 0)],
    ),
    (
        "in_has_padding_position",
        &[0],
        &[],
        &[(0, Accepted, 255, 255)],
    ),
    // Τὸ `backwards_proof_position` τῆς ἐκθέσεως ταὐτὸν τῷ `duplicate_proof_position`.
    (
        "backwards_proof_position",
        &[0, 1, 2],
        CHAIN,
        &[
            (0, Accepted, 0, 255),
            (1, Rejected, 1, 0),
            (2, Accepted, 0, 255),
        ],
    ),
];

#[test]
fn the_reported_proofs_are_accepted_and_true() {
    for (name, held, pairs, entries) in REPORTED {
        let (graph, nodes) = edges(held, pairs);
        let proof = proof_of(entries);
        assert!(certified(&graph, &nodes, &proof), "{name}");
        assert!(sound(&graph, &nodes, &proof), "{name}");
        let full = stage_proof(&graph, &nodes);
        assert!(certified(&graph, &nodes, &full), "{name}");
    }
}

#[test]
fn every_tampered_proof_is_rejected() {
    for (name, held, pairs, entries) in TAMPERED {
        let (graph, nodes) = edges(held, pairs);
        assert!(!certified(&graph, &nodes, &proof_of(entries)), "{name}");
    }
}

/// Ἡ ἔκθεσις ἀκμὰς ἔξω τῶν κόμβων ἀπορρίπτει· ὁ ἔλεγχος, ὡς ἡ ἐπιγραφή,
/// αὐτὰς παρορᾷ, καὶ ἡ δεκτὴ ἀπόδειξις ἀληθὴς μένει.
#[test]
fn an_edge_outside_the_nodes_is_masked_not_rejected() {
    let lone = proof_of(&[(0, Accepted, 0, 255)]);
    for pairs in [&[(1, 0)][..], &[(0, 1)][..]] {
        let (graph, nodes) = edges(&[0], pairs);
        assert!(certified(&graph, &nodes, &lone));
        assert!(sound(&graph, &nodes, &lone));
    }
}

fn routes(docket: &Docket, eligible: &[bool; 64], scheme: Scheme) -> Vec<usize> {
    (0..64)
        .filter(|&k| {
            candidate(
                docket,
                eligible,
                query(scheme),
                u8::try_from(k).expect("ἐν u8"),
            )
        })
        .collect()
}

const SCHEMES: [Scheme; 3] = [Scheme::Nonadherence, Scheme::Weakness, Scheme::Abandonment];

// Ἡ πλήρης ἀπόδειξις καὶ αἱ τῶν ὁδῶν τομαὶ δεκταί, καὶ ἡ ἐπιγραφὴ ἐκ τῶν
// ὁδῶν ἀναγιγνώσκεται.
fn proves(docket: &Docket) -> [Shown; 3] {
    let valid = validity(docket);
    let eligible = eligibility(docket, &valid);
    let graph = compile(docket, &valid, &eligible);
    let proof = stage_proof(&graph, &eligible);
    assert!(certified(&graph, &eligible, &proof));
    assert_eq!(proof.marks, truth(&graph, &eligible));
    SCHEMES.map(|scheme| {
        let found = routes(docket, &eligible, scheme);
        for &r in &found {
            let cut = rooted(&graph, &eligible, &proof, &only(r));
            assert!(certified(&graph, &eligible, &cut));
            assert_eq!(cut.marks[r], proof.marks[r]);
        }
        if found.is_empty() {
            Shown::Undetermined
        } else if found.iter().any(|&r| proof.marks[r] == Accepted) {
            Shown::Supported
        } else {
            assert!(
                found
                    .iter()
                    .all(|&r| matches!(proof.marks[r], Rejected | Unresolved))
            );
            Shown::Contested
        }
    })
}

#[test]
fn the_twenty_one_fixtures_carry_accepted_proofs_and_route_slices() {
    for (name, docket, expected) in fixtures() {
        assert_eq!(proves(&docket), expected, "{name}");
    }
}

/// Ἀντισυλλογισμὸς ἀμοιβαῖος: τὸ A καὶ ἡ ἔνστασις ἀλλήλους ἀντιλέγουσιν, καὶ
/// ἀμφότερα UNDEC ἐν τῷ ἀποθέματι, τὸ W σὺν αὐτοῖς.
#[test]
fn a_mutual_rebuttal_is_unresolved_at_record_level() {
    let mut e = Episode::new();
    e.found(&A_REQUISITES).found(&W_REQUISITES);
    let r = e.close(false, false);
    let objection = e.sheet.objection();
    e.sheet
        .attack(objection, r.a, Thrust::Rebuttal, Burden::Challenger);
    e.sheet
        .attack(r.a, objection, Thrust::Rebuttal, Burden::Proponent);
    let d = e.sheet.docket;
    assert_eq!(
        proves(&d),
        [Shown::Contested, Shown::Contested, Shown::Undetermined]
    );
    assert_eq!(shown(&d), proves(&d));
    let valid = validity(&d);
    let eligible = eligibility(&d, &valid);
    let proof = stage_proof(&compile(&d, &valid, &eligible), &eligible);
    for k in [r.a, r.w, objection] {
        assert_eq!(proof.marks[k as usize], Unresolved, "{k}");
    }
}

/// Ἔνστασις ἑαυτὴν ὑποτέμνουσα καὶ τὸ A· ἀμφότερα UNDEC.
#[test]
fn a_self_undercutting_objection_leaves_its_target_unresolved() {
    let mut e = Episode::new();
    e.found(&A_REQUISITES);
    let r = e.close(false, false);
    let objection = e.sheet.objection();
    e.sheet.attack(
        objection,
        objection,
        Thrust::Undercutting,
        Burden::Challenger,
    );
    e.sheet
        .attack(objection, r.a, Thrust::Undercutting, Burden::Challenger);
    let d = e.sheet.docket;
    assert_eq!(proves(&d), shown(&d));
    assert_eq!(shown(&d)[0], Shown::Contested);
    let valid = validity(&d);
    let eligible = eligibility(&d, &valid);
    let graph = compile(&d, &valid, &eligible);
    let proof = stage_proof(&graph, &eligible);
    assert_eq!(proof.marks[objection as usize], Unresolved);
    assert_eq!(proof.reason[objection as usize], objection);
    assert_eq!(proof.marks[r.a as usize], Unresolved);
}
