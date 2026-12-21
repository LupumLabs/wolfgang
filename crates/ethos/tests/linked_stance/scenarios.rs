//! Οἱ μάρτυρες τῆς RQ30 (§9.1 ἕως §9.4) καὶ τῆς RQ36 (§7.1, §7.2), αἱ
//! ὀνομασταὶ ἐσχατιαί, καὶ ἡ ἀνεξαρτησία τῆς τάξεως καὶ τοῦ μάρτυρος ἐν τυχαίαις
//! ἀκολουθίαις.

use std::collections::BTreeMap;

use proptest::prelude::*;

use super::*;

const ALICE: u8 = 0;
const BOB: u8 = 1;
const P: u8 = 7;

fn record(seal: u8, party: u8, operation: Operation, context: Context, stamp: u8) -> Record {
    Record {
        body: Body {
            party,
            proposal: P,
            operation,
            context,
        },
        seal,
        stamp,
        valid: true,
    }
}

fn first(party: u8, seal: u8, stamp: u8) -> Record {
    record(seal, party, Operation::Endorse, Context::First, stamp)
}

fn after(seal: u8, party: u8, operation: Operation, predecessor: u8, stamp: u8) -> Record {
    record(
        seal,
        party,
        operation,
        Context::Successor(predecessor),
        stamp,
    )
}

fn legacy(seal: u8, party: u8, operation: Operation, stamp: u8) -> Record {
    record(seal, party, operation, Context::Legacy, stamp)
}

/// Ὁ αὐτὸς σῶμα, ἄλλος μάρτυς καὶ ἄλλη σημείωσις.
fn resigned(r: Record, seal: u8, stamp: u8) -> Record {
    Record { seal, stamp, ..r }
}

fn id(r: Record) -> u8 {
    ident(r.body)
}

fn build(records: &[Record]) -> Store {
    records.iter().fold(mint::empty(), |store, r| {
        deliver(store, *r).unwrap_or(store)
    })
}

fn log(records: &[Record]) -> Log {
    let mut events = [legacy(0, 0, Operation::Endorse, 0); 16];
    events[..records.len()].copy_from_slice(records);
    Log {
        events,
        used: u8::try_from(records.len()).expect("short log"),
    }
}

fn members(table: [bool; 64]) -> Vec<u8> {
    (0..64u8).filter(|k| table[usize::from(*k)]).collect()
}

/// Τὸ πεδίον τῆς ταυτότητος, πλεῖον τοῦ κωδικοποιουμένου· μερίδες 0..3,
/// προτάσεις 7 καὶ 8, πᾶς προκάτοχος.
fn domain() -> Vec<Body> {
    let mut bodies = Vec::new();
    for party in 0..3u8 {
        for proposal in [P, P + 1] {
            for operation in [Operation::Endorse, Operation::Retract] {
                let mut contexts = vec![Context::Legacy, Context::First];
                contexts.extend((0..=255u8).map(Context::Successor));
                for context in contexts {
                    bodies.push(Body {
                        party,
                        proposal,
                        operation,
                        context,
                    });
                }
            }
        }
    }
    bodies
}

/// Ἡ ταυτότης ἐνική· δύο σώματα, δύο θέσεις, ἐντὸς 0..64, καὶ τὸ ἔξω 255.
#[test]
fn ident_injective_on_domain() {
    let mut seen = BTreeMap::new();
    for body in domain() {
        let key = ident(body);
        if key == 255 {
            continue;
        }
        assert!(key < 64, "{body:?} at {key}");
        assert_eq!(*seen.entry(key).or_insert(body), body, "collision at {key}");
    }
    assert_eq!(seen.len(), 62);
}

/// Ἡ ἀλυσὶς ἑκάστης μερίδος ὀκτωκαίδεκα στάσεων· ἡ ἐσχάτη ἄνευ διαδόχου.
#[test]
fn honest_chain_spans_eighteen() {
    for party in [ALICE, BOB] {
        let mut current = first(party, 0, 0);
        let mut chain = vec![current];
        loop {
            let operation = if is_retract(current.body.operation) {
                Operation::Endorse
            } else {
                Operation::Retract
            };
            let next = after(0, party, operation, id(current), 0);
            if id(next) == 255 {
                assert_eq!(verify(next), Err(Defect::Unencodable));
                break;
            }
            chain.push(next);
            current = next;
        }
        assert_eq!(chain.len(), 18);
        let store = build(&chain);
        assert_eq!(members(heads(&view(&store), party, P)), vec![id(current)]);
        assert_eq!(effect(&view(&store), party, P), Outcome::Withdrawn);
    }
}

/// Ἐσχατιά· σῶμα ὃ ἡ κωδικοποίησις οὐ φέρει, τῷ ὀνομαστῷ ἐλαττώματι ἀπορριπτόμενον.
#[test]
fn unencodable_body_refused() {
    for body in [
        first(2, 0, 1).body,
        Body {
            proposal: P + 1,
            ..first(ALICE, 0, 1).body
        },
        after(0, ALICE, Operation::Retract, 63, 1).body,
        after(0, ALICE, Operation::Endorse, 21, 1).body,
    ] {
        let r = Record {
            body,
            seal: 3,
            stamp: 1,
            valid: true,
        };
        assert_eq!(ident(body), 255);
        assert_eq!(verify(r), Err(Defect::Unencodable));
        assert_eq!(deliver(mint::empty(), r), Err(Defect::Unencodable));
        let empty = view(&mint::empty());
        assert_eq!(first_wins(empty, Digest::Exact, Stance { body }), empty);
        // Τὸ ἀπόθεμα κατὰ σῶμα πᾶν σῶμα δέχεται· τὸ εὑρετήριον τὸ ἄσημον παραλείπει.
        let held = mint::insert(mint::empty(), Stance { body }).expect("room");
        assert_eq!(view(&held), empty);
    }
}

/// §9.1: ὁ νῦν κανὼν τὴν ἀναδιπλωθεῖσαν ἐπικύρωσιν νικᾶν ἐᾷ, ὁ νέος οὔ.
#[test]
fn legacy_replay_defeats_lww_only() {
    let endorse = legacy(10, ALICE, Operation::Endorse, 1);
    let retract = legacy(11, ALICE, Operation::Retract, 2);
    let replay = resigned(endorse, 12, 3);
    let events = [endorse, retract, replay];
    assert_eq!(lww(&log(&events[..2]), ALICE, P), Outcome::Withdrawn);
    assert_eq!(lww(&log(&events), ALICE, P), Outcome::Upheld);
    assert_eq!(build(&events), build(&events[..2]));
    assert_eq!(effect(&view(&build(&events)), ALICE, P), Outcome::Unsettled);
}

/// §9.2: πρώτη, ἀναίρεσις, ἀνανέωσις· ἡ ἀναδίπλωσις τῆς πρώτης, ὁποιῳοῦν
/// μάρτυρι, οὐδέν.
#[test]
fn linked_chain_renewal_is_head() {
    let e_a = first(ALICE, 30, 1);
    let r_b = after(31, ALICE, Operation::Retract, id(e_a), 2);
    let e_c = after(32, ALICE, Operation::Endorse, id(r_b), 3);
    let replay = resigned(e_a, 99, 9);
    let two = build(&[e_a, r_b]);
    assert_eq!(members(heads(&view(&two), ALICE, P)), vec![id(r_b)]);
    assert_eq!(effect(&view(&two), ALICE, P), Outcome::Withdrawn);
    assert_eq!(deliver(two, replay), Ok(two));
    let three = build(&[e_a, r_b, e_c, replay]);
    assert_eq!(members(closure(&view(&three))), vec![4, 5, 13]);
    assert_eq!(members(heads(&view(&three), ALICE, P)), vec![id(e_c)]);
    assert_eq!(effect(&view(&three), ALICE, P), Outcome::Upheld);
}

/// §9.4: ἡ ἀναίρεσις πρὸ τῆς ἐπικυρώσεως ἐκκρεμής, εἶτα δεκτή.
#[test]
fn absent_then_present_predecessor() {
    let e_a = first(ALICE, 30, 2);
    let r_b = after(31, ALICE, Operation::Retract, id(e_a), 1);
    let early = build(&[r_b]);
    assert!(members(closure(&view(&early))).is_empty());
    assert_eq!(effect(&view(&early), ALICE, P), Outcome::Silent);
    let both = deliver(early, e_a).expect("room");
    assert_eq!(members(closure(&view(&both))), vec![id(e_a), id(r_b)]);
    assert_eq!(members(heads(&view(&both), ALICE, P)), vec![id(r_b)]);
    assert_eq!(effect(&view(&both), ALICE, P), Outcome::Withdrawn);
}

/// I3: δύο συσκευαὶ τὴν αὐτὴν πρώτην ἄλλοις μάρτυσιν ὑπογράφουσι· μία ἀναγραφή.
/// Δύο δὲ μερίδων αἱ πρῶται δύο.
#[test]
fn two_devices_one_first() {
    let device_a = first(ALICE, 30, 1);
    let device_b = resigned(device_a, 77, 5);
    let store = build(&[device_a, device_b]);
    assert_eq!(store, build(&[device_a]));
    assert_eq!(store, build(&[device_b]));
    assert_eq!(members(heads(&view(&store), ALICE, P)), vec![4]);
    let parties = build(&[first(ALICE, 30, 1), first(BOB, 30, 1)]);
    assert_eq!(members(heads(&view(&parties), ALICE, P)), vec![4]);
    assert_eq!(members(heads(&view(&parties), BOB, P)), vec![22]);
}

/// Ἐσχατιά, §7.1· μία ἀναίρεσις δὶς ὑπογραφεῖσα. Ἡ κατὰ σφραγῖδα ἀνάγνωσις δύο
/// κεφαλάς, ἡ κατὰ σῶμα μίαν.
#[test]
fn withdrawal_signed_twice() {
    let root = first(ALICE, 4, 1);
    let once = after(10, ALICE, Operation::Retract, id(root), 2);
    let twice = resigned(once, 11, 3);
    let events = [root, once, twice];
    assert_eq!(
        members(ref_heads(&log(&events), Naming::BySeal, ALICE, P)),
        vec![10, 11]
    );
    assert_eq!(build(&events), build(&events[..2]));
    assert_eq!(
        members(heads(&view(&build(&events)), ALICE, P)),
        vec![id(once)]
    );
    assert_eq!(effect(&view(&build(&events)), ALICE, P), Outcome::Withdrawn);
}

/// Ἐσχατιά· δύο ῥίζαι ἐκ δύο μαρτύρων. Ἡ κατὰ σφραγῖδα δύο, ἡ κατὰ σῶμα μία.
#[test]
fn two_roots_from_two_witnesses() {
    let root = first(ALICE, 4, 1);
    let again = resigned(root, 9, 2);
    let events = [root, again];
    assert_eq!(
        members(ref_closure(&log(&events), Naming::BySeal)),
        vec![4, 9]
    );
    assert_eq!(
        members(ref_heads(&log(&events), Naming::BySeal, ALICE, P)),
        vec![4, 9]
    );
    assert_eq!(
        members(ref_heads(&log(&events), Naming::Hybrid, ALICE, P)),
        vec![4]
    );
    assert_eq!(members(closure(&view(&build(&events)))), vec![4]);
}

/// Ἐσχατιά, §7.2· ἀναιρέσεις μάρτυρας ὀνομάζουσαι. Ἡ μικτὴ ἀμφοτέρας δέχεται,
/// ἡ κατὰ σῶμα μόνην τὴν ταυτότητα ὀνομάζουσαν· ἡ ἑτέρα ἐκκρεμής.
#[test]
fn withdrawal_naming_witness() {
    let root = first(ALICE, 4, 1);
    let again = resigned(root, 2, 2);
    let by_ident = after(20, ALICE, Operation::Retract, 4, 3);
    let by_witness = after(21, ALICE, Operation::Retract, 2, 4);
    assert_ne!(id(by_ident), id(by_witness));
    let events = [root, again, by_ident, by_witness];
    assert_eq!(
        members(ref_closure(&log(&events), Naming::Hybrid)),
        vec![4, 13, id(by_witness)]
    );
    assert_eq!(
        members(ref_heads(&log(&events), Naming::Hybrid, ALICE, P)),
        vec![13, id(by_witness)]
    );
    let store = build(&events);
    assert_eq!(members(closure(&view(&store))), vec![4, 13]);
    assert_eq!(members(heads(&view(&store), ALICE, P)), vec![13]);
}

/// Τὸ ὅριον ἀπορρίπτει· ἡ ἀνεπαλήθευτος, ἡ ἔπειτα ἐπαληθευθεῖσα κεῖται.
#[test]
fn boundary_rejects_first_retraction_and_unsigned() {
    let first_retract = record(0, ALICE, Operation::Retract, Context::First, 1);
    assert_eq!(verify(first_retract), Err(Defect::FirstRetraction));
    assert_eq!(build(&[first_retract]), mint::empty());
    let unsigned = Record {
        valid: false,
        ..first(ALICE, 0, 1)
    };
    assert_eq!(verify(unsigned), Err(Defect::Unsigned));
    assert_eq!(build(&[unsigned]), mint::empty());
    assert_eq!(
        build(&[unsigned, first(ALICE, 5, 2)]),
        build(&[first(ALICE, 0, 1)])
    );
}

/// Ἀλλοτρία μερίς, ὁμοία πρᾶξις, παλαιὸς προκάτοχος· κωδικοποιούμεναι, οὐδέποτε
/// δὲ δεκταί.
#[test]
fn malformed_successors_never_admitted() {
    let alice = first(ALICE, 0, 1);
    let foreign = [alice, after(1, BOB, Operation::Retract, id(alice), 2)];
    assert!(id(foreign[1]) < 64);
    assert_eq!(members(closure(&view(&build(&foreign)))), vec![4]);
    let same = [alice, after(1, ALICE, Operation::Endorse, id(alice), 2)];
    assert!(id(same[1]) < 64);
    assert_eq!(members(closure(&view(&build(&same)))), vec![4]);
    let old = legacy(10, ALICE, Operation::Endorse, 1);
    let anchored = [old, after(1, ALICE, Operation::Retract, id(old), 2)];
    assert!(id(anchored[1]) < 64);
    assert!(members(closure(&view(&build(&anchored)))).is_empty());
}

/// P8 καὶ ὁ παλαιὸς κανών· ἐπὶ ἀμφοτέροις οὐδεμία θετικὴ ψῆφος.
#[test]
fn legacy_both_kinds_and_isolation() {
    let e_a = first(ALICE, 0, 1);
    let base = build(&[e_a, after(1, ALICE, Operation::Retract, id(e_a), 2)]);
    for old in [
        legacy(10, ALICE, Operation::Endorse, 9),
        legacy(11, ALICE, Operation::Retract, 9),
    ] {
        let grown = deliver(base, old).expect("room");
        assert_eq!(closure(&view(&grown)), closure(&view(&base)));
        assert_eq!(
            heads(&view(&grown), ALICE, P),
            heads(&view(&base), ALICE, P)
        );
        assert_eq!(effect(&view(&grown), ALICE, P), Outcome::Withdrawn);
    }
    let endorse = legacy(10, ALICE, Operation::Endorse, 1);
    let retract = legacy(11, ALICE, Operation::Retract, 1);
    assert_eq!(effect(&view(&build(&[endorse])), ALICE, P), Outcome::Upheld);
    assert_eq!(
        effect(&view(&build(&[retract])), ALICE, P),
        Outcome::Withdrawn
    );
    assert_eq!(
        effect(&view(&build(&[retract, endorse])), ALICE, P),
        Outcome::Unsettled
    );
    assert_eq!(effect(&view(&mint::empty()), ALICE, P), Outcome::Silent);
}

// Αἱ θέσεις τῶν δεκτῶν σωμάτων, κατὰ τὴν ταυτότητα τῆς ὀνομασίας.
fn admitted_keys(store: &Store, naming: Digest) -> Vec<u8> {
    let mut keys: Vec<u8> = members(admitted(store, naming))
        .into_iter()
        .filter_map(|j| match mint::slot(store, j) {
            Entry::Kept(s) => Some(digest(naming, s.body)),
            Entry::Vacant => None,
        })
        .collect();
    keys.sort_unstable();
    keys
}

fn slot_of(store: &Store, body: Body) -> u8 {
    (0..64u8)
        .find(|j| matches!(mint::slot(store, *j), Entry::Kept(s) if s.body == body))
        .expect("held")
}

fn stance(r: Record) -> Stance {
    verify(r).expect("verified")
}

/// RQ45 §4.1, R10· ὁ ἀκέφαλος κύκλος. Ῥίζα q, ἀναίρεσις r τὴν q ὀνομάζουσα,
/// ἐπικύρωσις ὑπὸ τῇ q τὴν r ὀνομάζουσα· δεκταὶ q, q, r, οὐδεμία κεφαλή,
/// οὐδεὶς διχασμός. Ἡ φυλακὴ κωλύει πρὸ τῶν κεφαλῶν.
#[test]
fn headless_collision_cycle() {
    let root = first(ALICE, 1, 1);
    let retract = after(2, ALICE, Operation::Retract, id(root), 2);
    let again = after(3, ALICE, Operation::Endorse, id(retract), 3);
    let naming = Digest::Aliased(root.body, again.body);
    let store = build(&[root, retract, again]);
    assert_eq!(digest(naming, again.body), id(root));
    assert_eq!(
        admitted_keys(&store, naming),
        vec![id(root), id(root), id(retract)]
    );
    assert_eq!(
        members(admit_iterate(&store, naming, [false; 64], 2)).len(),
        2
    );
    assert_eq!(
        admit_iterate(&store, naming, [false; 64], 3),
        admitted(&store, naming)
    );
    assert!(members(tops(&store, naming, ALICE, P)).is_empty());
    assert!(!forked(&store, &admitted(&store, naming), ALICE, P));
    assert_eq!(members(collisions(&store, naming)), vec![id(root)]);
    let outcome = guarded(&store, naming, ALICE, P);
    assert_eq!(outcome, Guarded::Blocked(Cause::DigestCollision));
    assert!(!positive(outcome));
}

/// RQ45 §4.2, R11· ἡ μονοκέφαλος σύγκρουσις. Ῥίζα q, ἀναίρεσις ὑπὸ τῇ q τὴν q
/// ὀνομάζουσα, ἐπικύρωσις z τὴν q ὀνομάζουσα· διχασμός, μία κεφαλή, κώλυμα.
#[test]
fn one_head_collision() {
    let root = first(ALICE, 1, 1);
    let retract = after(2, ALICE, Operation::Retract, id(root), 2);
    let z = after(3, ALICE, Operation::Endorse, id(root), 3);
    let naming = Digest::Aliased(root.body, retract.body);
    let store = build(&[root, retract, z]);
    assert_eq!(
        admitted_keys(&store, naming),
        vec![id(root), id(root), id(z)]
    );
    assert!(forked(&store, &admitted(&store, naming), ALICE, P));
    assert_eq!(
        members(tops(&store, naming, ALICE, P)),
        vec![slot_of(&store, z.body)]
    );
    assert_eq!(
        guarded(&store, naming, ALICE, P),
        Guarded::Blocked(Cause::DigestCollision)
    );
}

/// RQ45 §4.3, R12· τὸ κώλυμα κατὰ θέσιν. Τὸ πεδίον δύο μερίδας φέρει, ὥστε ἡ
/// τρίτη τῆς ἐκθέσεως ἡ ἀσύγκρουστος μερὶς μονομεροῦς συγκρούσεως.
#[test]
fn collision_scope() {
    let alice = first(ALICE, 1, 1);
    let bob = first(BOB, 2, 1);
    let across = Digest::Aliased(alice.body, bob.body);
    let both = build(&[alice, bob]);
    for party in [ALICE, BOB] {
        assert_eq!(
            guarded(&both, across, party, P),
            Guarded::Blocked(Cause::DigestCollision)
        );
    }
    let retract = after(3, ALICE, Operation::Retract, id(alice), 2);
    let within = Digest::Aliased(alice.body, retract.body);
    let store = build(&[alice, retract, bob]);
    let clean = Guarded::Clean(Outcome::Upheld, Some(slot_of(&store, bob.body)));
    assert_eq!(
        guarded(&store, within, ALICE, P),
        Guarded::Blocked(Cause::DigestCollision)
    );
    assert_eq!(guarded(&store, within, BOB, P), clean);
    let invalid = Record {
        valid: false,
        ..after(4, ALICE, Operation::Retract, id(bob), 3)
    };
    assert_eq!(deliver(store, invalid), Err(Defect::Unsigned));
    let malformed = record(5, ALICE, Operation::Retract, Context::First, 3);
    assert_eq!(deliver(store, malformed), Err(Defect::FirstRetraction));
    assert_eq!(guarded(&store, within, BOB, P), clean);
    let naming_ambiguous = after(6, BOB, Operation::Retract, id(alice), 4);
    let grown = deliver(store, naming_ambiguous).expect("room");
    assert_eq!(
        guarded(&grown, within, BOB, P),
        Guarded::Blocked(Cause::DigestCollision)
    );
}

/// RQ45 §4.2· ὁ ἀπορριφθεὶς γραφεὺς τῆς τάξεως ἐξαρτᾶται· πρόσω ἡ ἀναίρεσις
/// κεφαλή, ἀνάπαλιν οὐδὲν δεκτόν. Τὸ κατὰ σῶμα ἀπόθεμα ἓν καὶ κωλυόμενον.
#[test]
fn first_wins_order_dependence() {
    let root = first(ALICE, 1, 1);
    let retract = after(2, ALICE, Operation::Retract, id(root), 2);
    let again = after(3, ALICE, Operation::Endorse, id(retract), 3);
    let naming = Digest::Aliased(root.body, again.body);
    let write = |events: &[Record]| {
        events.iter().fold(view(&mint::empty()), |index, r| {
            first_wins(index, naming, stance(*r))
        })
    };
    let forward = write(&[root, retract, again]);
    let reverse = write(&[again, retract, root]);
    assert_eq!(members(heads(&forward, ALICE, P)), vec![id(retract)]);
    assert_eq!(effect(&forward, ALICE, P), Outcome::Withdrawn);
    assert!(members(closure(&reverse)).is_empty());
    let store = build(&[root, retract, again]);
    assert_eq!(store, build(&[again, retract, root]));
    assert_eq!(
        guarded(&store, naming, ALICE, P),
        Guarded::Blocked(Cause::DigestCollision)
    );
}

/// RQ45 §8.2, §8.3, R21· τὸ κώλυμα μένει αὐξανομένου τοῦ ἀποθέματος, καὶ
/// μετὰ δεκτὴν συνδεδεμένην στάσιν ὁ παλαιὸς κανὼν οὐδέποτε ἀναγιγνώσκεται.
#[test]
fn guard_persists_and_never_reads_legacy() {
    let old = legacy(9, ALICE, Operation::Endorse, 0);
    let root = first(ALICE, 1, 1);
    let retract = after(2, ALICE, Operation::Retract, id(root), 2);
    let again = after(3, ALICE, Operation::Endorse, id(retract), 3);
    assert_eq!(
        guarded(&build(&[old]), Digest::Exact, ALICE, P),
        Guarded::Clean(Outcome::Upheld, None)
    );
    let linked = build(&[old, root, retract]);
    let head = Some(slot_of(&linked, retract.body));
    assert_eq!(
        guarded(&linked, Digest::Exact, ALICE, P),
        Guarded::Clean(Outcome::Withdrawn, head)
    );
    let naming = Digest::Aliased(root.body, again.body);
    let mut store = build(&[old, root, retract, again]);
    for r in [
        first(BOB, 4, 4),
        legacy(5, ALICE, Operation::Endorse, 5),
        legacy(6, ALICE, Operation::Retract, 6),
        after(7, ALICE, Operation::Retract, id(again), 7),
    ] {
        let outcome = guarded(&store, naming, ALICE, P);
        assert_eq!(outcome, Guarded::Blocked(Cause::DigestCollision));
        assert!(!positive(outcome));
        store = deliver(store, r).expect("room");
    }
    assert_eq!(
        guarded(&store, naming, ALICE, P),
        Guarded::Blocked(Cause::DigestCollision)
    );
}

/// RQ45 §10.3· πᾶν κωδικοποιούμενον σῶμα χωρεῖ (ἑξήκοντα δύο ἐν ἑξήκοντα
/// τέσσαρσι)· πλήρες δ' ἀπόθεμα νέον σῶμα τῷ `Full` ἀπορρίπτει.
#[test]
fn capacity_is_a_defect() {
    let mut store = mint::empty();
    for body in domain() {
        let r = Record {
            body,
            seal: 0,
            stamp: 0,
            valid: true,
        };
        if let Ok(s) = verify(r) {
            store = mint::insert(store, s).expect("every encodable body fits");
        }
    }
    let held = (0..64u8)
        .filter(|j| matches!(mint::slot(&store, *j), Entry::Kept(_)))
        .count();
    assert_eq!(held, 62);
    let stray = |p: u8| Stance {
        body: Body {
            party: 2,
            proposal: P,
            operation: Operation::Endorse,
            context: Context::Successor(p),
        },
    };
    let full = (0..64u8).fold(mint::empty(), |store, p| {
        mint::insert(store, stray(p)).expect("room")
    });
    assert_eq!(mint::insert(full, stray(64)), Err(Defect::Full));
    assert_eq!(mint::insert(full, stray(3)), Ok(full));
}

// Σώματα ἐπὶ τοῦ πεδίου καὶ ἔξω (μερὶς 2, προκάτοχοι ἐκτὸς τῶν ἀλύσεων),
// μάρτυρες ἐλεύθεροι.
fn arbitrary_body() -> impl Strategy<Value = Body> {
    let context = prop_oneof![
        Just(Context::Legacy),
        Just(Context::First),
        (0u8..42).prop_map(Context::Successor),
    ];
    let party = prop_oneof![4 => 0u8..2, 1 => Just(2u8)];
    (party, any::<bool>(), context).prop_map(|(party, retract, context)| Body {
        party,
        proposal: P,
        operation: if retract {
            Operation::Retract
        } else {
            Operation::Endorse
        },
        context,
    })
}

fn arbitrary_record() -> impl Strategy<Value = Record> {
    (arbitrary_body(), any::<u8>(), any::<u8>(), any::<bool>()).prop_map(
        |(body, seal, stamp, valid)| Record {
            body,
            seal,
            stamp,
            valid,
        },
    )
}

// Ἡ ὑπόθεσις τῆς ἀσυγκρουστίας ἐπὶ τῶν δοθέντων· μία ταυτότης, ἓν σῶμα.
fn collisionless(records: &[Record]) -> bool {
    records.iter().all(|x| {
        records
            .iter()
            .all(|y| id(*x) >= 64 || id(*x) != id(*y) || x.body == y.body)
    })
}

proptest! {
    /// P3, P4, Θεώρημα A: πᾶσα τάξις, πᾶσα ἀναδίπλωσις καὶ πᾶς δεύτερος μάρτυς ἡ
    /// αὐτὴ ἀνάγνωσις· αἱ σημειώσεις οὐδέν. Μία κεφαλὴ καθ' ἑκάστην μερίδα.
    #[test]
    fn delivery_order_replay_and_witnesses(
        records in prop::collection::vec(arbitrary_record(), 0..12),
        order in any::<u64>(),
        restamp in any::<u8>(),
        witnesses in prop::collection::vec(any::<u8>(), 12),
    ) {
        prop_assert!(collisionless(&records));
        let reference = build(&records);
        let mut shuffled = records.clone();
        let mut state = order;
        for i in (1..shuffled.len()).rev() {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let j = usize::try_from(state >> 33).expect("index") % (i + 1);
            shuffled.swap(i, j);
        }
        let mut replayed = shuffled.clone();
        replayed.extend(
            records
                .iter()
                .zip(&witnesses)
                .map(|(r, w)| resigned(*r, *w, r.stamp ^ restamp)),
        );
        let rewitnessed: Vec<Record> = records
            .iter()
            .zip(&witnesses)
            .map(|(r, w)| resigned(*r, *w, r.stamp))
            .collect();
        for other in [build(&shuffled), build(&replayed), build(&rewitnessed)] {
            prop_assert_eq!(other, reference);
            for party in 0..2 {
                prop_assert_eq!(effect(&view(&other), party, P), effect(&view(&reference), party, P));
                prop_assert_eq!(heads(&view(&other), party, P), heads(&view(&reference), party, P));
            }
        }
        for party in 0..2 {
            let head_count = members(heads(&view(&reference), party, P)).len();
            let index = view(&reference);
            let linked = members(closure(&index)).iter().any(|k| {
                matches!(lookup(&index, *k), Entry::Kept(s) if s.body.party == party)
            });
            prop_assert_eq!(head_count, usize::from(linked));
        }
    }

    /// Τῶν μαρτύρων κανονικῶν ὄντων (σφραγὶς ἡ ταυτότης, εἷς ἑκάστου σώματος) αἱ
    /// ἀπορριφθεῖσαι ἀναγνώσεις τῇ κατὰ σῶμα συμφωνοῦσιν· ἡ διχασία ἐκ τοῦ
    /// δευτέρου μάρτυρος μόνον.
    #[test]
    fn reference_folds_agree_on_canonical_witnesses(
        bodies in prop::collection::vec(arbitrary_body(), 0..16),
    ) {
        let records: Vec<Record> = bodies
            .iter()
            .map(|body| Record { body: *body, seal: ident(*body), stamp: 0, valid: true })
            .collect();
        let events = log(&records);
        let store = build(&records);
        for naming in [Naming::BySeal, Naming::Hybrid] {
            prop_assert_eq!(ref_closure(&events, naming), closure(&view(&store)));
            for party in 0..2 {
                prop_assert_eq!(ref_heads(&events, naming, party, P), heads(&view(&store), party, P));
            }
        }
    }

    /// RQ45 §10.2, T6, T7· ὑπὸ συγκρουούσῃ ὀνομασίᾳ πᾶσα τάξις μία φυλαττομένη
    /// ἀνάγνωσις. Ἀσυγκρούστου τοῦ ἀποθέματος καθαρά· τῆς ὀνομασίας τῇ `ident`
    /// ἐπὶ τῶν κειμένων συμφωνούσης ἡ τοῦ εὑρετηρίου `effect` καὶ ἡ αὐτὴ κεφαλή.
    #[test]
    fn guarded_order_and_clean_agreement(
        records in prop::collection::vec(arbitrary_record(), 1..12),
        pick in (any::<usize>(), any::<usize>()),
        order in any::<u64>(),
    ) {
        let a = records[pick.0 % records.len()].body;
        let b = records[pick.1 % records.len()].body;
        let store = build(&records);
        let mut shuffled = records.clone();
        let mut state = order;
        for i in (1..shuffled.len()).rev() {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let j = usize::try_from(state >> 33).expect("index") % (i + 1);
            shuffled.swap(i, j);
        }
        let other = build(&shuffled);
        let index = view(&store);
        for naming in [Digest::Exact, Digest::Aliased(a, b)] {
            let exact = naming == Digest::Exact
                || (0..64u8).all(|j| match mint::slot(&store, j) {
                    Entry::Kept(s) => digest(naming, s.body) == ident(s.body),
                    Entry::Vacant => true,
                });
            let clear = members(collisions(&store, naming)).is_empty();
            for party in 0..2 {
                let outcome = guarded(&store, naming, party, P);
                prop_assert_eq!(guarded(&other, naming, party, P), outcome);
                if clear {
                    prop_assert!(matches!(outcome, Guarded::Clean(..)));
                }
                if exact {
                    let heads = members(heads(&index, party, P));
                    let head = heads.first().map(|k| match lookup(&index, *k) {
                        Entry::Kept(s) => slot_of(&store, s.body),
                        Entry::Vacant => unreachable!("a head is held"),
                    });
                    prop_assert_eq!(
                        outcome,
                        Guarded::Clean(effect(&index, party, P), head)
                    );
                }
            }
        }
    }
}
