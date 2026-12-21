//! Οἱ νόμοι τῆς συγχωνεύσεως, ἡ κλειστότης, αἱ κεφαλαί, καὶ τὸ σχῆμα
//! (RQ17 §7, §10, §14), ἐξαντλητικῶς ἐπὶ μικροῖς ἀποθέμασιν.

use super::mint::{
    KeyWitness, assessment, examine, examine_standing, mark, mark_standing, masked, signed_at,
    standing, unsigned,
};
use super::*;

const ISSUE: Issue = Issue {
    target: 9,
    aspect: Aspect::Appetite,
    interval: Time::Between(1, 4),
};
const OTHER: Issue = Issue {
    target: 9,
    aspect: Aspect::Guidance,
    interval: Time::Between(1, 4),
};
const STRICT: Reading = Reading {
    appetite: AppetiteReading::Strict,
    motive: MotiveReading::Minimal,
};
const RESIDUE: Reading = Reading {
    appetite: AppetiteReading::Residue,
    motive: MotiveReading::Minimal,
};
const READINGS: [Reading; 6] = [
    STRICT,
    Reading {
        appetite: AppetiteReading::Strict,
        motive: MotiveReading::Demanding,
    },
    Reading {
        appetite: AppetiteReading::Developmental,
        motive: MotiveReading::Minimal,
    },
    Reading {
        appetite: AppetiteReading::Developmental,
        motive: MotiveReading::Demanding,
    },
    RESIDUE,
    Reading {
        appetite: AppetiteReading::Residue,
        motive: MotiveReading::Demanding,
    },
];
const STREAM: Stream = Stream {
    assessor: 1,
    issue: ISSUE,
    policy: 5,
    reading: STRICT,
};

fn empty() -> Store {
    Store {
        slots: [Slot::Empty; 64],
    }
}

fn account(seal: u8, claim: Claim) -> Account {
    Account {
        seal,
        context: 3,
        source: Source::Key(7),
        target: 9,
        claim,
        described: Time::At(2),
        stated: Time::At(6),
        basis: Basis::Perceived,
        endorsed: false,
    }
}

fn record(seal: u8, assessor: u8, issue: Issue, supersedes: &[u8]) -> Assessment {
    let mut prior = [0; 2];
    prior[..supersedes.len()].copy_from_slice(supersedes);
    Assessment {
        seal,
        assessor,
        context: 3,
        policy: 5,
        reading: STRICT,
        issue,
        stated: Time::Unspecified,
        conclusion: Conclusion::Supported(Claim::AppetiteContrary),
        evidence: [EvidenceUse {
            seal: 0,
            role: Role::DeclarationMade,
        }; 4],
        evidence_used: 0,
        premises: [Premise {
            kind: PremiseKind::Trust,
            grounded: true,
        }; 4],
        premises_used: 0,
        considerations: [Consideration::Support(0); 4],
        considerations_used: 0,
        supersedes: prior,
        supersedes_used: u8::try_from(supersedes.len()).expect("δύο τὸ πλεῖστον"),
    }
}

fn with_considerations(seal: u8, considerations: &[Consideration]) -> Assessment {
    let mut a = record(seal, 1, ISSUE, &[]);
    a.considerations[..considerations.len()].copy_from_slice(considerations);
    a.considerations_used = u8::try_from(considerations.len()).expect("τέσσαρες τὸ πλεῖστον");
    a
}

fn witness(a: Assessment) -> KeyWitness {
    KeyWitness {
        key: a.assessor,
        verified: true,
        commitment: [false; 64],
    }
}

fn sign(seals: Seals, a: Assessment) -> Seals {
    mark(seals, examine(a, witness(a)).expect("ἐπαληθευθεῖσα"))
}

fn store_of(slots: &[Slot]) -> Store {
    slots
        .iter()
        .fold(empty(), |store, &slot| insert(store, slot))
}

fn set(table: [bool; 64]) -> Vec<u8> {
    (0..64u8).filter(|&i| table[usize::from(i)]).collect()
}

/// Αἱ ἓξ ἀναγραφαὶ τοῦ `convergence_checks.py`: a, b, c, d ἐν τῇ ῥοῇ (b καὶ c
/// τὴν a, d τὰς b καὶ c), e ἄλλου ἐκτιμῶντος, f ἄλλου ζητήματος.
fn universe() -> [Assessment; 6] {
    [
        record(0, 1, ISSUE, &[]),
        record(1, 1, ISSUE, &[0]),
        record(2, 1, ISSUE, &[0]),
        record(3, 1, ISSUE, &[1, 2]),
        record(4, 2, ISSUE, &[]),
        record(5, 1, OTHER, &[]),
    ]
}

fn all_signed() -> Seals {
    universe().into_iter().fold(unsigned(), sign)
}

fn subset(mask: u8) -> Store {
    let records = universe();
    let slots: Vec<Slot> = (0..6)
        .filter(|i| mask & (1 << i) != 0)
        .map(|i| Slot::Assessment(records[i]))
        .collect();
    store_of(&slots)
}

#[test]
fn merge_is_a_join_on_seal_keyed_sets() {
    for x in 0..64 {
        let a = subset(x);
        assert_eq!(merge(a, a), a);
        assert_eq!(merge(a, empty()), a);
        assert_eq!(merge(empty(), a), a);
        for y in 0..64 {
            let b = subset(y);
            assert!(!conflicts(a, b));
            assert_eq!(merge(a, b), merge(b, a));
            assert_eq!(merge(a, b), subset(x | y));
            let wide = closure(&merge(a, b));
            for (narrow, broad) in closure(&a).into_iter().zip(wide) {
                assert!(!narrow || broad, "ἡ κλειστότης μονότονος");
            }
        }
    }
    for x in 0..16 {
        for y in 0..16 {
            for z in 0..16 {
                let (a, b, c) = (subset(x), subset(y), subset(z));
                assert_eq!(merge(merge(a, b), c), merge(a, merge(b, c)));
            }
        }
    }
}

#[test]
fn a_seal_with_other_content_is_a_conflict_kept_out() {
    let first = Slot::Assessment(record(0, 1, ISSUE, &[]));
    let second = Slot::Account(account(0, Claim::ReasonGuided));
    let store = store_of(&[first]);
    assert!(conflict(&store, second));
    assert!(!conflict(&store, first));
    assert!(!conflict(&empty(), second));
    assert_eq!(insert(store, second), store);
    assert_eq!(insert(store, first), store);
    let other = store_of(&[second]);
    assert!(conflicts(store, other));
    assert!(conflicts(other, store));
    assert_ne!(merge(store, other), merge(other, store));
    // Ἡ προσεταιριστικότης καὶ τὸ ταυτοδύναμον ἄνευ ὑποθέσεως μένουσιν.
    let third = subset(0b11_0110);
    assert_eq!(
        merge(merge(store, other), third),
        merge(store, merge(other, third))
    );
    // Σφραγὶς ἐκτὸς τῶν ἑξήκοντα τεσσάρων οὐδέποτε κεῖται.
    let far = Slot::Account(account(64, Claim::ReasonGuided));
    assert_eq!(insert(empty(), far), empty());
    assert!(!conflict(&empty(), far));
    assert_eq!(insert(empty(), Slot::Empty), empty());
}

fn permutations(items: &[Slot]) -> Vec<Vec<Slot>> {
    if items.len() <= 1 {
        return vec![items.to_vec()];
    }
    let mut all = Vec::new();
    for i in 0..items.len() {
        let mut rest = items.to_vec();
        let first = rest.remove(i);
        for mut tail in permutations(&rest) {
            tail.insert(0, first);
            all.push(tail);
        }
    }
    all
}

#[test]
fn every_delivery_order_gives_one_store_and_one_head_set() {
    let slots: Vec<Slot> = universe().into_iter().map(Slot::Assessment).collect();
    let signed = all_signed();
    let expected = store_of(&slots);
    let expected_heads = heads(&expected, &signed, STREAM);
    assert_eq!(set(expected_heads), vec![3]);
    let orders = permutations(&slots);
    assert_eq!(orders.len(), 720);
    for order in orders {
        let mut replayed = order.clone();
        replayed.extend_from_slice(&order[..2]);
        let store = store_of(&replayed);
        assert_eq!(store, expected);
        assert_eq!(heads(&store, &signed, STREAM), expected_heads);
    }
}

#[test]
fn a_successor_before_its_parent_waits_and_is_never_rejected() {
    let [a, b, ..] = universe();
    let early = store_of(&[Slot::Assessment(b)]);
    assert!(!valid(&early, 1, 64));
    assert_eq!(set(closure(&early)), Vec::<u8>::new());
    assert_eq!(
        early.slots[1],
        Slot::Assessment(b),
        "ἐκκρεμές, οὐκ ἀπορριφθέν"
    );
    let late = insert(early, Slot::Assessment(a));
    assert!(valid(&late, 0, 64));
    assert!(valid(&late, 1, 64));
    assert_eq!(set(closure(&late)), vec![0, 1]);
    // Ὁ γονεὺς ἐν τῷ πρώτῳ γύρῳ, ὁ διάδοχος ἐν τῷ δευτέρῳ.
    assert!(valid(&late, 0, 1));
    assert!(!valid(&late, 1, 1));
    assert!(valid(&late, 1, 2));
    assert!(!valid(&late, 64, 64));
}

#[test]
fn evidence_must_be_present_and_valid() {
    let mut cites = record(2, 1, ISSUE, &[]);
    cites.evidence[0] = EvidenceUse {
        seal: 1,
        role: Role::DefeasibleSupport,
    };
    cites.evidence_used = 1;
    let alone = store_of(&[Slot::Assessment(cites)]);
    assert!(!valid(&alone, 2, 64));
    let cited = insert(alone, Slot::Account(account(1, Claim::AppetiteContrary)));
    assert!(valid(&cited, 1, 64));
    assert!(valid(&cited, 2, 64));
    cites.evidence_used = 5;
    assert!(!valid(&store_of(&[Slot::Assessment(cites)]), 2, 64));
    let mut misplaced = empty();
    misplaced.slots[4] = Slot::Account(account(1, Claim::ReasonGuided));
    assert!(!valid(&misplaced, 4, 64), "ἡ θέσις ἡ σφραγίς");
}

#[test]
fn a_cycle_cannot_be_built_from_existing_references() {
    // Ἀναφορὰ μόνον εἰς ἤδη ὄντα (§10.3)· ἡ αὐτοαναφορὰ καὶ ὁ κύκλος οὐδέποτε
    // ἐν τῇ ἐλαχίστῃ κλειστότητι.
    let own = record(0, 1, ISSUE, &[0]);
    assert!(!valid(&store_of(&[Slot::Assessment(own)]), 0, 64));
    let u = record(0, 1, ISSUE, &[1]);
    let v = record(1, 1, ISSUE, &[0]);
    let store = store_of(&[Slot::Assessment(u), Slot::Assessment(v)]);
    assert_eq!(set(closure(&store)), Vec::<u8>::new());
}

#[test]
fn the_reports_head_examples() {
    let [a, b, c, d, ..] = universe();
    let signed = all_signed();
    let abc = store_of(&[
        Slot::Assessment(a),
        Slot::Assessment(b),
        Slot::Assessment(c),
    ]);
    assert_eq!(set(heads(&abc, &signed, STREAM)), vec![1, 2]);
    assert!(superseded(&abc, &signed, 0, STREAM));
    assert!(!superseded(&abc, &signed, 1, STREAM));
    let abcd = insert(abc, Slot::Assessment(d));
    assert_eq!(set(heads(&abcd, &signed, STREAM)), vec![3]);
    let only_b = record(3, 1, ISSUE, &[1]);
    let abcb = insert(abc, Slot::Assessment(only_b));
    assert_eq!(set(heads(&abcb, &sign(signed, only_b), STREAM)), vec![2, 3]);
    assert_eq!(
        set(heads(&store_of(&[Slot::Assessment(a)]), &signed, STREAM)),
        vec![0]
    );
    // Ἡ ἀνάγνωσις οὐ μονότονος: {a} μὲν {a}, {a, b} δὲ {b}.
    let ab = store_of(&[Slot::Assessment(a), Slot::Assessment(b)]);
    assert_eq!(set(heads(&ab, &signed, STREAM)), vec![1]);
}

#[test]
fn an_unsigned_supersession_retires_nothing() {
    let [a, b, ..] = universe();
    let only_a = sign(unsigned(), a);
    let ab = store_of(&[Slot::Assessment(a), Slot::Assessment(b)]);
    assert_eq!(set(heads(&ab, &only_a, STREAM)), vec![0]);
    assert!(!superseded(&ab, &only_a, 0, STREAM));
    assert!(!signed_at(&only_a, 1));
    // Ἀνεπαλήθευτος μάρτυς ἢ ἀλλοτρία κλεὶς οὐδὲν κόπτει.
    assert_eq!(
        examine(
            b,
            KeyWitness {
                key: 1,
                verified: false,
                commitment: [false; 64],
            }
        ),
        None
    );
    assert_eq!(
        examine(
            b,
            KeyWitness {
                key: 2,
                verified: true,
                commitment: [false; 64],
            }
        ),
        None
    );
    let minted = examine(b, witness(b)).expect("ἐπαληθευθεῖσα");
    assert_eq!(assessment(minted), b);
    let mut far = b;
    far.seal = 64;
    let beyond = mark(
        unsigned(),
        examine(far, witness(far)).expect("ἐπαληθευθεῖσα"),
    );
    assert_eq!(beyond, unsigned());
}

#[test]
fn another_stream_retires_nothing() {
    let [a, ..] = universe();
    let rival = record(1, 2, ISSUE, &[0]);
    let elsewhere = record(2, 1, OTHER, &[0]);
    let signed = sign(sign(sign(unsigned(), a), rival), elsewhere);
    let store = store_of(&[
        Slot::Assessment(a),
        Slot::Assessment(rival),
        Slot::Assessment(elsewhere),
    ]);
    assert_eq!(set(closure(&store)), vec![0, 1, 2]);
    assert_eq!(set(heads(&store, &signed, STREAM)), vec![0]);
    assert!(!superseded(&store, &signed, 0, STREAM));
    let theirs = Stream {
        assessor: 2,
        ..STREAM
    };
    assert_eq!(set(heads(&store, &signed, theirs)), vec![1]);
    let mut wider = STREAM;
    wider.policy = 6;
    assert_eq!(set(heads(&store, &signed, wider)), Vec::<u8>::new());
    assert!(in_stream(&a, STREAM) && !in_stream(&rival, STREAM) && !in_stream(&elsewhere, STREAM));
}

const ROUTES: [Consideration; 6] = [
    Consideration::Support(0),
    Consideration::Support(1),
    Consideration::Rebut(0),
    Consideration::Rebut(1),
    Consideration::Undercut(0),
    Consideration::Undercut(1),
];

fn chosen(mask: u8) -> Vec<Consideration> {
    (0..6)
        .filter(|i| mask & (1 << i) != 0)
        .map(|i| ROUTES[i])
        .collect()
}

#[test]
fn the_profile_of_a_union_is_the_join_of_profiles() {
    let bottom = Profile {
        support: false,
        rebutter: false,
        undercutter: false,
    };
    for x in 0..64u8 {
        for y in 0..64u8 {
            let union = chosen(x | y);
            if union.len() > 4 || chosen(x).len() > 4 || chosen(y).len() > 4 {
                continue;
            }
            let px = profile(&with_considerations(0, &chosen(x)));
            let py = profile(&with_considerations(1, &chosen(y)));
            let pu = profile(&with_considerations(2, &union));
            assert_eq!(pu, profile_join(px, py));
            assert_eq!(profile_join(px, py), profile_join(py, px));
            assert_eq!(profile_join(px, px), px);
            assert_eq!(profile_join(px, bottom), px);
        }
    }
}

/// Ἡ ζῶσα ὑποτομὴ οὐ μόνῃ τῇ ἑνώσει (§7.3): ὑπὸ τοῦ `uu` ἀντιτεμνομένη ἡ `u`
/// ἰσχὺν ἀπόλλυσιν, ἐνῷ τὸ σχῆμα ἀεὶ αὔξει. Δοκιμὴ μόνον.
#[test]
fn a_defeater_defeater_makes_live_warrant_nonmonotone() {
    // (ὑποτέμνων, ὑποτεμνόμενος)· 0 ἡ ὁδός, 1 ἡ u, 2 ἡ uu.
    fn live_route(attacks: &[(u8, u8)]) -> bool {
        let attacked = |target: u8, by: &dyn Fn(u8) -> bool| {
            attacks.iter().any(|&(from, to)| to == target && by(from))
        };
        let uu_live = |_: u8| true;
        let u_live = |from: u8| from != 1 || !attacked(1, &uu_live);
        !attacked(0, &u_live)
    }
    assert!(live_route(&[]));
    assert!(!live_route(&[(1, 0)]));
    assert!(live_route(&[(1, 0), (2, 1)]));
    let first = profile(&with_considerations(0, &[Consideration::Undercut(0)]));
    let both = profile(&with_considerations(
        0,
        &[Consideration::Undercut(0), Consideration::Undercut(1)],
    ));
    assert_eq!(
        profile_join(first, both),
        both,
        "τὸ σχῆμα αὔξει, ἡ δικαίωσις οὐ"
    );
}

#[test]
fn the_label_names_suspension_missing_premises_and_contest() {
    let mut a = with_considerations(0, &[Consideration::Support(0)]);
    assert_eq!(label(&a), Label::Supported);
    a.considerations[1] = Consideration::Undercut(0);
    a.considerations_used = 2;
    assert_eq!(label(&a), Label::Contested);
    a.premises[2].grounded = false;
    a.premises_used = 2;
    assert_eq!(label(&a), Label::Contested, "ἐκτὸς τῶν χρωμένων");
    a.premises_used = 3;
    assert_eq!(label(&a), Label::Undetermined);
    a.premises_used = 0;
    a.conclusion = Conclusion::Suspended;
    assert_eq!(label(&a), Label::Undetermined);
    let rebutted = with_considerations(0, &[Consideration::Rebut(1)]);
    assert_eq!(label(&rebutted), Label::Contested);
}

/// Ὁ κόσμος τοῦ πειράζοντος· ἐν τῷ δοκιμαστηρίῳ μόνον, οὐδέποτε εἰς πτύξιν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum World {
    ContraryAppetite,
    ConcordantAppetite,
}

#[test]
fn a_world_fact_never_reaches_a_fold() {
    // Οὐδεὶς `Slot` διάταγμα φέρει· ἡ ἀντιστοιχία ἐξαντλητική.
    let kinds = |slot: Slot| match slot {
        Slot::Empty => 0,
        Slot::Account(_) => 1,
        Slot::Assessment(_) => 2,
        Slot::Standing(_) => 3,
    };
    let records = universe();
    let run = |world: World| {
        // Τὸ γεγονὸς τοῦ κόσμου ὁ δοκιμαστὴς ἔχει, οὐκ ὁ ἐκτιμῶν.
        let _fact = world;
        let mut slots: Vec<Slot> = records.iter().copied().map(Slot::Assessment).collect();
        slots.push(Slot::Account(account(6, Claim::AppetiteContrary)));
        let store = store_of(&slots);
        let signed = all_signed();
        (
            store,
            closure(&store),
            heads(&store, &signed, STREAM),
            records.map(|a| (profile(&a), label(&a))),
            slots.iter().map(|&slot| kinds(slot)).collect::<Vec<_>>(),
        )
    };
    assert_ne!(World::ContraryAppetite, World::ConcordantAppetite);
    assert_eq!(run(World::ContraryAppetite), run(World::ConcordantAppetite));
}

/// Παραλλαγαὶ ἑκάστου πεδίου· ἡ σύγκρισις τοῦ περιεχομένου ἡ ἀκριβὴς ἰσότης.
fn variants() -> Vec<Slot> {
    let base = account(0, Claim::AppetiteContrary);
    let mut accounts = vec![base];
    for claim in [
        Claim::AppetiteConcordant,
        Claim::ReasonGuided,
        Claim::ReasonNotGuiding,
        Claim::NoAccountOffered,
    ] {
        accounts.push(Account { claim, ..base });
    }
    for basis in [Basis::Received, Basis::Interpreted, Basis::Unspecified] {
        accounts.push(Account { basis, ..base });
    }
    for time in [
        Time::At(3),
        Time::Between(2, 3),
        Time::Between(1, 3),
        Time::Unspecified,
    ] {
        accounts.push(Account {
            described: time,
            ..base
        });
        accounts.push(Account {
            stated: time,
            ..base
        });
    }
    accounts.push(Account {
        source: Source::Unknown,
        ..base
    });
    accounts.push(Account {
        source: Source::Key(8),
        ..base
    });
    accounts.push(Account { seal: 1, ..base });
    accounts.push(Account { context: 4, ..base });
    accounts.push(Account { target: 8, ..base });
    accounts.push(Account {
        endorsed: true,
        ..base
    });
    let first = record(0, 1, ISSUE, &[]);
    let mut assessments = vec![first, record(0, 1, OTHER, &[]), record(0, 1, ISSUE, &[1])];
    let mut changed = first;
    changed.conclusion = Conclusion::Suspended;
    assessments.push(changed);
    changed.conclusion = Conclusion::Supported(Claim::ReasonGuided);
    assessments.push(changed);
    let mut changed = first;
    changed.evidence[3].role = Role::DefeasibleSupport;
    assessments.push(changed);
    let mut changed = first;
    changed.premises[2].kind = PremiseKind::Bridge;
    assessments.push(changed);
    changed.premises[2].kind = PremiseKind::Interpretation;
    assessments.push(changed);
    let mut changed = first;
    changed.considerations[1] = Consideration::Rebut(0);
    assessments.push(changed);
    changed.considerations[1] = Consideration::Undercut(0);
    assessments.push(changed);
    changed.considerations[1] = Consideration::Undercut(1);
    assessments.push(changed);
    let mut changed = first;
    changed.supersedes[1] = 7;
    assessments.push(changed);
    let mut changed = first;
    changed.issue.interval = Time::At(1);
    assessments.push(changed);
    for reading in &READINGS[1..] {
        let mut changed = first;
        changed.reading = *reading;
        assessments.push(changed);
    }
    let mut slots = vec![Slot::Empty];
    slots.extend(accounts.into_iter().map(Slot::Account));
    slots.extend(assessments.into_iter().map(Slot::Assessment));
    slots.extend(standing_variants().into_iter().map(Slot::Standing));
    slots
}

/// Παραλλαγαὶ ἑκάστου πεδίου τῆς ἕξεως.
fn standing_variants() -> Vec<StandingRecord> {
    let base = Draft::of(0).record();
    let mut all = vec![base];
    let mut push = |change: &dyn Fn(&mut StandingRecord)| {
        let mut changed = base;
        change(&mut changed);
        all.push(changed);
    };
    push(&|a| a.seal = 1);
    push(&|a| a.assessor = 2);
    push(&|a| a.policy = 6);
    for reading in &READINGS[1..] {
        let reading = *reading;
        push(&move |a| a.reading = reading);
    }
    push(&|a| a.issue.target = 8);
    push(&|a| a.issue.aspect = Aspect::Appetite);
    push(&|a| a.issue.domain = 22);
    push(&|a| a.issue.frame = 23);
    push(&|a| a.issue.interval = Time::At(1));
    push(&|a| a.view[5] = false);
    push(&|a| a.cutoff = Time::Unspecified);
    push(&|a| a.stated = Time::Between(1, 2));
    push(&|a| a.conclusion = StandingConclusion::Suspended);
    for lifted in [
        Lifted::ReasonNotGuiding,
        Lifted::AppetiteContrary,
        Lifted::AppetiteConcordant,
    ] {
        push(&move |a| a.conclusion = StandingConclusion::Lifted(lifted));
    }
    for obligation in OBLIGATIONS {
        push(&move |a| a.witnesses[5].obligation = obligation);
    }
    for ground in GROUNDS {
        push(&move |a| a.witnesses[5].ground = ground);
    }
    push(&|a| a.witnesses[5].seal = 7);
    push(&|a| a.witnesses[5].grounded = true);
    push(&|a| a.witnesses_used = 5);
    push(&|a| a.evidence[3].role = Role::DefeasibleSupport);
    push(&|a| a.evidence_used = 0);
    push(&|a| a.premises[3].kind = PremiseKind::Bridge);
    push(&|a| a.premises_used = 2);
    push(&|a| a.considerations[3] = Consideration::Rebut(0));
    push(&|a| a.considerations_used = 2);
    push(&|a| a.supersedes[0] = 7);
    push(&|a| a.supersedes[1] = 7);
    push(&|a| a.supersedes_used = 1);
    push(&|a| a.continuation = Some(0));
    push(&|a| a.continuation = Some(1));
    all
}

#[test]
fn content_equality_is_exact_equality() {
    let all = variants();
    for &x in &all {
        for &y in &all {
            assert_eq!(same_slot(x, y), x == y, "{x:?} {y:?}");
        }
    }
    // «Οὐκ ἔχω λόγον» κοινὸν λεχθέν, ἔγκυρος ἀναγραφή (RQ17 H5).
    let none = store_of(&[Slot::Account(account(0, Claim::NoAccountOffered))]);
    assert!(valid(&none, 0, 1));
}

/// Ἀριθμὸς ὑπὲρ τὰς θέσεις ἀπορρίπτεται, οὐ περικόπτεται· οὔτε ἔγκυρος οὔτε
/// κεφαλή.
#[test]
fn a_malformed_count_is_never_admitted() {
    let base = Slot::Account(account(0, Claim::ReasonGuided));
    let mut good = record(1, 1, ISSUE, &[]);
    good.supersedes = [0, 0];
    for field in 0..4 {
        for count in [0u8, 4, 5, 255] {
            let mut a = good;
            match field {
                0 => a.evidence_used = count,
                1 => a.supersedes_used = count,
                2 => a.premises_used = count,
                _ => a.considerations_used = count,
            }
            let bound = if field == 1 { 2 } else { 4 };
            let store = store_of(&[base, Slot::Assessment(a)]);
            let signed = sign(unsigned(), a);
            let admitted = count <= bound;
            assert_eq!(valid(&store, 1, 64), admitted, "{field} {count}");
            assert_eq!(closure(&store)[1], admitted);
            assert_eq!(
                heads(&store, &signed, STREAM)[1],
                admitted,
                "{field} {count}"
            );
        }
    }
}

#[test]
fn a_successor_naming_a_foreign_record_retires_nothing() {
    let theirs = Stream {
        issue: OTHER,
        ..STREAM
    };
    let foreign = record(0, 1, OTHER, &[]);
    let b = record(1, 1, ISSUE, &[0]);
    let signed = sign(sign(unsigned(), foreign), b);
    let store = store_of(&[Slot::Assessment(foreign), Slot::Assessment(b)]);
    assert_eq!(set(closure(&store)), vec![0, 1]);
    assert!(!superseded(&store, &signed, 0, STREAM));
    assert!(!superseded(&store, &signed, 0, theirs));
    assert_eq!(set(heads(&store, &signed, theirs)), vec![0]);
    assert_eq!(set(heads(&store, &signed, STREAM)), vec![1]);
    // Λόγος οὐδέποτε παύεται, οὐδὲ ἡ ἀνυπόγραφος ἐκτίμησις.
    let named = store_of(&[
        Slot::Account(account(0, Claim::AppetiteContrary)),
        Slot::Assessment(b),
    ]);
    assert!(valid(&named, 1, 64));
    assert!(!superseded(&named, &signed, 0, STREAM));
    let [a, ..] = universe();
    let ab = store_of(&[Slot::Assessment(a), Slot::Assessment(b)]);
    assert!(superseded(&ab, &sign(sign(unsigned(), a), b), 0, STREAM));
    assert!(!superseded(&ab, &sign(unsigned(), b), 0, STREAM));
}

/// Αἱ κεφαλαὶ τῆς ἀναφορᾶς ὑπὸ πάσῃ ἀναγνώσει αἱ αὐταί· ἡ δὲ ἄλλης ἀναγνώσεως
/// ῥοὴ κενή (RQ20 §3).
#[test]
fn the_head_examples_hold_under_every_reading() {
    for reading in READINGS {
        let [a, b, c, d, ..] = universe().map(|r| Assessment { reading, ..r });
        let signed = [a, b, c, d].into_iter().fold(unsigned(), sign);
        let stream = Stream { reading, ..STREAM };
        let abc = store_of(&[
            Slot::Assessment(a),
            Slot::Assessment(b),
            Slot::Assessment(c),
        ]);
        let abcd = insert(abc, Slot::Assessment(d));
        assert_eq!(set(heads(&abc, &signed, stream)), vec![1, 2]);
        assert_eq!(set(heads(&abcd, &signed, stream)), vec![3]);
        assert!(superseded(&abc, &signed, 0, stream));
        for other in READINGS {
            let theirs = Stream {
                reading: other,
                ..STREAM
            };
            if other != reading {
                assert_eq!(set(heads(&abcd, &signed, theirs)), Vec::<u8>::new());
                assert!(!superseded(&abcd, &signed, 0, theirs));
            }
        }
        // Αἱ κεφαλαὶ ἀλλήλας οὐ παύουσιν.
        let current = heads(&abc, &signed, stream);
        for x in set(current) {
            for y in set(current) {
                let named = [a, b, c][usize::from(y)];
                assert!(x == y || !names(&named, x));
            }
        }
    }
}

/// Διάδοχος ὑπὸ `Residue` τὴν `Strict` ὀνομάζων οὐδὲν παύει (RQ20 §3, §14).
#[test]
fn a_residue_successor_naming_a_strict_record_retires_nothing() {
    let strict = record(0, 1, ISSUE, &[]);
    let residue = Assessment {
        reading: RESIDUE,
        ..record(1, 1, ISSUE, &[0])
    };
    let theirs = Stream {
        reading: RESIDUE,
        ..STREAM
    };
    let signed = sign(sign(unsigned(), strict), residue);
    let store = store_of(&[Slot::Assessment(strict), Slot::Assessment(residue)]);
    assert_eq!(set(closure(&store)), vec![0, 1]);
    assert!(!superseded(&store, &signed, 0, STREAM));
    assert!(!superseded(&store, &signed, 0, theirs));
    assert_eq!(set(heads(&store, &signed, STREAM)), vec![0]);
    assert_eq!(set(heads(&store, &signed, theirs)), vec![1]);
    assert!(in_stream(&strict, STREAM) && !in_stream(&strict, theirs));
    assert!(in_stream(&residue, theirs) && !in_stream(&residue, STREAM));
    assert_eq!(label(&strict), label(&residue));
}

// Ἡ ἐκτίμησις τῆς ἕξεως (RQ22 §7, §9, §10): τὸ τέταρτον εἶδος καὶ τὸ
// ἀρνητικὸν παράδειγμα.

const UNUSED: Witness = Witness {
    obligation: Obligation::Coverage(3),
    ground: Ground::Episode,
    seal: 0,
    grounded: false,
};
const S_ISSUE: StandingIssue = StandingIssue {
    target: 9,
    aspect: Aspect::Guidance,
    domain: 20,
    frame: 21,
    interval: Time::Between(1, 5),
};
const DEVELOPMENTAL: Reading = Reading {
    appetite: AppetiteReading::Developmental,
    motive: MotiveReading::Minimal,
};
/// Ἡ τοῦ `fixture.json` πολιτεία: δύο καλύψεις, συνέχεια, χρόνου σύγκρισις.
pub(super) const BASE: PolicyRequirements = PolicyRequirements {
    coverage: [true, true, false, false],
    stability: [true, true],
    completeness: [false; 6],
    rivals: [false; 3],
};
/// Ἡ αὐστηροτέρα· καὶ αἱ πέντε τῆς τελειότητος (P8).
const COMPLETE: PolicyRequirements = PolicyRequirements {
    completeness: [true, true, true, true, true, false],
    ..BASE
};
const NOTHING: PolicyRequirements = PolicyRequirements {
    coverage: [false; 4],
    stability: [false; 2],
    completeness: [false; 6],
    rivals: [false; 3],
};
const CONTINUITY: Obligation = Obligation::Stability(Stability::Continuity);
const COMPARISON: Obligation = Obligation::Stability(Stability::TemporalComparison);
const COMPLETENESS: [Completeness; 6] = [
    Completeness::Knowledge,
    Completeness::Choice,
    Completeness::OwnSake,
    Completeness::FittingReason,
    Completeness::Affective,
    Completeness::PracticalWisdom,
];
const OBLIGATIONS: [Obligation; 14] = [
    Obligation::Coverage(0),
    Obligation::Coverage(1),
    Obligation::Coverage(2),
    CONTINUITY,
    COMPARISON,
    Obligation::Completeness(Completeness::Knowledge),
    Obligation::Completeness(Completeness::Choice),
    Obligation::Completeness(Completeness::OwnSake),
    Obligation::Completeness(Completeness::FittingReason),
    Obligation::Completeness(Completeness::Affective),
    Obligation::Completeness(Completeness::PracticalWisdom),
    Obligation::Rival(Rival::Mask),
    Obligation::Rival(Rival::Mimic),
    Obligation::Rival(Rival::Fink),
];
const GROUNDS: [Ground; 6] = [
    Ground::Episode,
    Ground::ConflictAccount,
    Ground::SanctionAbsent,
    Ground::Before,
    Ground::During,
    Ground::After,
];

/// Σχέδιον ἐκτιμήσεως ἕξεως· ἐκτιμῶν 1, πολιτεία 5, ἀνάγνωσις αὐστηρά.
#[derive(Debug, Clone, Copy)]
pub(super) struct Draft(StandingRecord);

impl Draft {
    pub(super) fn of(seal: u8) -> Self {
        let premise = |kind| Premise {
            kind,
            grounded: true,
        };
        Draft(StandingRecord {
            seal,
            assessor: 1,
            policy: 5,
            reading: STRICT,
            issue: S_ISSUE,
            view: [true; 64],
            mode: ViewMode::SelectedEvidence,
            stamp_profile: false,
            cutoff: Time::At(30),
            stated: Time::At(31),
            conclusion: StandingConclusion::Lifted(Lifted::ReasonGuided),
            witnesses: [UNUSED; 6],
            witnesses_used: 0,
            evidence: [EvidenceUse {
                seal: 0,
                role: Role::DeclarationMade,
            }; 4],
            evidence_used: 0,
            premises: [
                premise(PremiseKind::Trust),
                premise(PremiseKind::Interpretation),
                premise(PremiseKind::Bridge),
                premise(PremiseKind::Trust),
            ],
            premises_used: 3,
            considerations: [Consideration::Support(0); 4],
            considerations_used: 1,
            supersedes: [0; 2],
            supersedes_used: 0,
            continuation: None,
        })
    }

    fn put(mut self, obligation: Obligation, ground: Ground, seal: u8, grounded: bool) -> Self {
        let at = usize::from(self.0.witnesses_used);
        self.0.witnesses[at] = Witness {
            obligation,
            ground,
            seal,
            grounded,
        };
        self.0.witnesses_used += 1;
        self
    }

    fn witness(self, obligation: Obligation, ground: Ground, seal: u8) -> Self {
        self.put(obligation, ground, seal, true)
    }

    fn episode(self, obligation: Obligation, seal: u8) -> Self {
        self.witness(obligation, Ground::Episode, seal)
    }

    fn gap(self, obligation: Obligation) -> Self {
        self.put(obligation, Ground::Episode, 0, false)
    }

    fn evidence(mut self, seal: u8) -> Self {
        let at = usize::from(self.0.evidence_used);
        self.0.evidence[at] = EvidenceUse {
            seal,
            role: Role::DefeasibleSupport,
        };
        self.0.evidence_used += 1;
        self
    }

    fn concluding(mut self, lifted: Lifted) -> Self {
        self.0.conclusion = StandingConclusion::Lifted(lifted);
        self
    }

    fn viewing(mut self, seals: &[u8]) -> Self {
        self.0.view = view_of(seals);
        self
    }

    fn reading(mut self, reading: Reading) -> Self {
        self.0.reading = reading;
        self
    }

    fn issue(mut self, issue: StandingIssue) -> Self {
        self.0.issue = issue;
        self
    }

    fn superseding(mut self, seal: u8) -> Self {
        let at = usize::from(self.0.supersedes_used);
        self.0.supersedes[at] = seal;
        self.0.supersedes_used += 1;
        self
    }

    fn considering(mut self, consideration: Consideration) -> Self {
        let at = usize::from(self.0.considerations_used);
        self.0.considerations[at] = consideration;
        self.0.considerations_used += 1;
        self
    }

    pub(super) fn record(self) -> StandingRecord {
        self.0
    }
}

/// Αἱ ἐν τῇ δηλώσει παροῦσαι σφραγῖδες.
fn view_of(seals: &[u8]) -> [bool; 64] {
    let mut view = [false; 64];
    for &seal in seals {
        view[usize::from(seal)] = true;
    }
    view
}

fn reported(seal: u8, claim: Claim, at: u8) -> Account {
    Account {
        seal,
        context: 3,
        source: Source::Key(9),
        target: 9,
        claim,
        described: Time::At(at),
        stated: Time::At(at),
        basis: Basis::Perceived,
        endorsed: true,
    }
}

fn aspect_of(claim: Claim) -> Aspect {
    match claim {
        Claim::ReasonGuided | Claim::ReasonNotGuiding => Aspect::Guidance,
        Claim::AppetiteContrary | Claim::AppetiteConcordant | Claim::NoAccountOffered => {
            Aspect::Appetite
        }
    }
}

/// Ἐκτίμησις ἐπεισοδίου ὑπὸ ταῖς τρισὶ προτάσεσιν, ἐκ τοῦ λόγου `account`.
fn episode(seal: u8, account: u8, claim: Claim, at: u8) -> Assessment {
    let mut a = record(seal, 1, ISSUE, &[]);
    a.issue = Issue {
        target: 9,
        aspect: aspect_of(claim),
        interval: Time::At(at),
    };
    a.stated = Time::At(at);
    a.conclusion = Conclusion::Supported(claim);
    a.evidence[0] = EvidenceUse {
        seal: account,
        role: Role::DefeasibleSupport,
    };
    a.evidence_used = 1;
    a.premises = [
        PremiseKind::Trust,
        PremiseKind::Interpretation,
        PremiseKind::Bridge,
        PremiseKind::Trust,
    ]
    .map(|kind| Premise {
        kind,
        grounded: true,
    });
    a.premises_used = 3;
    a.considerations_used = 1;
    a
}

/// Ἡ κλεὶς ἐπαληθευθεῖσα, ἡ δὲ ὑπογραφὴ τὴν ὄψιν `view` δεσμεύουσα.
fn signer(key: u8, view: &[bool; 64]) -> KeyWitness {
    KeyWitness {
        key,
        verified: true,
        commitment: commit(view),
    }
}

pub(super) fn sign_standing(seals: Seals, a: StandingRecord) -> Seals {
    mark_standing(
        seals,
        examine_standing(a, signer(a.assessor, &a.view)).expect("ἐπαληθευθεῖσα"),
    )
}

/// Πάντα ὑπογεγραμμένα, ἐπεισόδια καὶ ἕξεις.
pub(super) fn sign_all(store: &Store) -> Seals {
    store
        .slots
        .iter()
        .fold(unsigned(), |seals, &slot| match slot {
            Slot::Assessment(a) => sign(seals, a),
            Slot::Standing(a) => sign_standing(seals, a),
            Slot::Empty | Slot::Account(_) => seals,
        })
}

fn standing_stream(a: &StandingRecord) -> StandingStream {
    StandingStream {
        assessor: a.assessor,
        policy: a.policy,
        reading: a.reading,
        issue: a.issue,
    }
}

fn lift(claim: Claim) -> Lifted {
    match claim {
        Claim::ReasonGuided => Lifted::ReasonGuided,
        Claim::ReasonNotGuiding => Lifted::ReasonNotGuiding,
        Claim::AppetiteContrary => Lifted::AppetiteContrary,
        Claim::AppetiteConcordant => Lifted::AppetiteConcordant,
        Claim::NoAccountOffered => unreachable!("οὐκ ἀνάγεται"),
    }
}

/// Τὰ δώδεκα τοῦ RQ22 §9, F01 ἕως F12, κατὰ τὸ ὑπὸ τῆς πηγῆς λεχθέν.
const CASES: [Claim; 12] = [
    Claim::AppetiteContrary,
    Claim::AppetiteConcordant,
    Claim::AppetiteContrary,
    Claim::ReasonGuided,
    Claim::ReasonGuided,
    Claim::ReasonGuided,
    Claim::AppetiteConcordant,
    Claim::AppetiteContrary,
    Claim::ReasonGuided,
    Claim::ReasonNotGuiding,
    Claim::ReasonGuided,
    Claim::AppetiteConcordant,
];

/// Ἑκάστη περίπτωσις μόνη: λόγος, ἐπεισόδιον, ἕξις μετὰ τοῦ κενοῦ τῆς
/// μεταβληθείσης περιστάσεως καὶ ἄνευ μονιμότητος. Ἡ ἀναπτυξιακὴ ἀνάγνωσις
/// ἐν ταῖς θέσεσι 36 ἕως 47.
fn twelve() -> (Store, [StandingRecord; 24]) {
    let mut slots = Vec::new();
    let mut standings = [Draft::of(0).record(); 24];
    for (case, &claim) in (0u8..).zip(CASES.iter()) {
        let base = 3 * case;
        let mut account = reported(base, claim, case);
        if case == 8 {
            // F09: ἄγνωστος πηγή, οὐκ ἐπικυρωθεῖσα.
            account.source = Source::Unknown;
            account.endorsed = false;
        }
        slots.push(Slot::Account(account));
        slots.push(Slot::Assessment(episode(base + 1, base, claim, case)));
        let issue = StandingIssue {
            aspect: aspect_of(claim),
            interval: Time::At(case),
            ..S_ISSUE
        };
        for (offset, seal, reading) in [(0, base + 2, STRICT), (12, 36 + case, DEVELOPMENTAL)] {
            let standing = Draft::of(seal)
                .issue(issue)
                .reading(reading)
                .concluding(lift(claim))
                .evidence(base + 1)
                .episode(Obligation::Coverage(0), base + 1)
                .gap(Obligation::Coverage(1))
                .gap(CONTINUITY)
                .gap(COMPARISON)
                .record();
            standings[usize::from(case) + offset] = standing;
            slots.push(Slot::Standing(standing));
        }
    }
    (store_of(&slots), standings)
}

#[test]
fn the_twelve_isolated_cases_stay_undetermined_under_both_readings() {
    let (store, standings) = twelve();
    let signed = sign_all(&store);
    assert_eq!(set(closure(&store)), (0..48).collect::<Vec<u8>>());
    for (index, a) in standings.iter().enumerate() {
        for policy in [BASE, COMPLETE] {
            assert_eq!(standing_label(a, policy), Label::Undetermined, "{index}");
            assert!(!eligible(&store, &signed, a.seal, policy), "{index}");
        }
        // Τὸ ἐπεισόδιον αὐτὸ ἐρείδεται· ἡ ἕξις οὔ.
        let Slot::Assessment(e) = store.slots[usize::from(a.evidence[0].seal)] else {
            panic!("ἐπεισόδιον");
        };
        assert_eq!(label(&e), Label::Supported);
        // Τὸ κενὸν μόνον πληρωθὲν οὐκ ἀρκεῖ· ἡ μονιμότης ἔτι λείπει.
        let mut filled = *a;
        filled.witnesses[1] = Witness {
            grounded: true,
            seal: a.evidence[0].seal,
            ..filled.witnesses[1]
        };
        assert_eq!(standing_label(&filled, BASE), Label::Undetermined);
        assert!(held(&filled, Obligation::Coverage(1)) && !held(&filled, CONTINUITY));
        // Ἑκατέρα ἀνάγνωσις ἰδία ῥοή, μία κεφαλή.
        let current = standing_heads(&store, &signed, standing_stream(a));
        assert_eq!(set(current), vec![a.seal]);
    }
    assert_eq!(standings[12].reading, DEVELOPMENTAL);
    assert_eq!(standings[0].reading, STRICT);
}

/// Ἐπεισόδια λογικῶς ἠγμένα ἐν χρόνοις 1 καὶ 5, τὸ δεύτερον ἐν ἄλλῃ
/// περιστάσει, καὶ ἡ ἕξις ἐπ' αὐτοῖς (S2).
pub(super) fn positive() -> (Vec<Slot>, StandingRecord) {
    let mut later = reported(2, Claim::ReasonGuided, 5);
    later.context = 4;
    let standing = Draft::of(4)
        .viewing(&[0, 1, 2, 3])
        .evidence(1)
        .evidence(3)
        .episode(Obligation::Coverage(0), 1)
        .episode(Obligation::Coverage(1), 3)
        .episode(CONTINUITY, 1)
        .episode(COMPARISON, 3)
        .record();
    let slots = vec![
        Slot::Account(reported(0, Claim::ReasonGuided, 1)),
        Slot::Assessment(episode(1, 0, Claim::ReasonGuided, 1)),
        Slot::Account(later),
        Slot::Assessment(episode(3, 2, Claim::ReasonGuided, 5)),
        Slot::Standing(standing),
    ];
    (slots, standing)
}

#[test]
fn s2_two_dated_reason_guided_episodes_license_the_standing_claim() {
    let (slots, s2) = positive();
    let store = store_of(&slots);
    let signed = sign_all(&store);
    assert!(eligible(&store, &signed, 4, BASE));
    assert_eq!(standing_label(&s2, BASE), Label::Supported);
    // Ἀνυπόγραφος οὐ λαμβάνει ἄδειαν· οὐδὲ ἐπεισόδιον οὐδὲ λόγος.
    let episodes_only = sign(unsigned(), episode(1, 0, Claim::ReasonGuided, 1));
    assert!(!eligible(&store, &episodes_only, 4, BASE));
    assert!(!eligible(&store, &signed, 1, BASE) && !eligible(&store, &signed, 0, BASE));
    assert!(!eligible(&store, &signed, 64, BASE));
    // P5: πᾶσα τάξις ἀφίξεως, καὶ ἡ ἐπανάληψις, τὸ αὐτό.
    for order in permutations(&slots) {
        let mut replayed = order.clone();
        replayed.push(order[0]);
        let again = store_of(&replayed);
        assert_eq!(again, store);
        assert!(eligible(&again, &signed, 4, BASE));
    }
    // P5: ἀντίγραφα τῆς πρώτης πράξεως ἐν νέαις σφραγῖσιν, καὶ λόγος ἄσχετος.
    let copy = episode(6, 5, Claim::ReasonGuided, 1);
    let copies = insert(
        insert(store, Slot::Account(reported(5, Claim::ReasonGuided, 1))),
        Slot::Assessment(copy),
    );
    let mut stranger = reported(7, Claim::AppetiteConcordant, 2);
    stranger.target = 11;
    let appended = insert(copies, Slot::Account(stranger));
    let signed_more = sign(signed, copy);
    assert_eq!(set(closure(&appended)), vec![0, 1, 2, 3, 4, 5, 6, 7]);
    assert!(eligible(&appended, &signed_more, 4, BASE));
    assert_eq!(
        standing_heads(&appended, &signed_more, standing_stream(&s2)),
        standing_heads(&store, &signed, standing_stream(&s2))
    );
}

/// Οὐδεμία προαγωγὴ κατ' ἀριθμόν (P5): πλείονες μάρτυρες τῆς αὐτῆς
/// καλύψεως ἄλλην οὐ πληροῦσιν.
#[test]
fn more_witnesses_of_one_obligation_never_fill_another() {
    let (slots, _) = positive();
    let mut store = store_of(&slots[..4]);
    let mut seals = Vec::new();
    for copy in 0..3u8 {
        let seal = 10 + 2 * copy;
        store = insert(store, Slot::Account(reported(seal, Claim::ReasonGuided, 1)));
        store = insert(
            store,
            Slot::Assessment(episode(seal + 1, seal, Claim::ReasonGuided, 1)),
        );
        seals.push(seal + 1);
    }
    let start = Draft::of(4)
        .evidence(1)
        .episode(Obligation::Coverage(0), 1)
        .gap(Obligation::Coverage(1));
    let crowded = seals
        .iter()
        .fold(start, |draft, &seal| {
            draft.episode(Obligation::Coverage(0), seal)
        })
        .episode(CONTINUITY, 1)
        .record();
    assert_eq!(crowded.witnesses_used, 6);
    let store = insert(store, Slot::Standing(crowded));
    let signed = sign_all(&store);
    assert!(valid(&store, 4, 64));
    assert!(!held(&crowded, Obligation::Coverage(1)) && !held(&crowded, COMPARISON));
    assert_eq!(standing_label(&crowded, BASE), Label::Undetermined);
    assert!(!eligible(&store, &signed, 4, BASE));
}

/// S3 (P6, τὸ πρῶτον): ἡ μονιμότης ἠρεισμένη, αἱ τῆς τελειότητος λείπουσιν.
/// Τὸ περιγραφικὸν ἐρείδεται, τὸ τῆς τελείας ἀρετῆς οὔ.
#[test]
fn s3_stability_holds_while_completeness_is_reported_missing() {
    let (slots, s2) = positive();
    let store = store_of(&slots);
    let signed = sign_all(&store);
    assert!(eligible(&store, &signed, 4, BASE));
    assert_eq!(standing_label(&s2, BASE), Label::Supported);
    let missing: Vec<Completeness> = COMPLETENESS
        .into_iter()
        .filter(|&c| !held(&s2, Obligation::Completeness(c)))
        .collect();
    assert_eq!(missing, COMPLETENESS.to_vec());
    assert!(held(&s2, CONTINUITY) && held(&s2, COMPARISON));
    assert_eq!(standing_label(&s2, COMPLETE), Label::Undetermined);
    assert!(!eligible(&store, &signed, 4, COMPLETE));
}

/// Ἡ ἄδεια ὁρᾷ ὅσα ἡ ὄψις καὶ αἱ ὑπογραφαί.
fn window_of(store: &Store, a: &StandingRecord, signed: Seals) -> Window {
    Window {
        seen: closure(&restrict(store, &a.view)),
        signed,
    }
}

/// P6, τὸ δεύτερον: ἡ μόνη τῆς τελειότητος ὑποχρέωσις ἣν ἀναγραφὴ λέγει, ἡ
/// σύμφωνος ὄρεξις, ἠρεισμένη, οὐδεμία δὲ μονιμότης· ἀόριστος. Αἱ λοιπαὶ
/// τῆς τελειότητος, καίπερ δηλωθεῖσαι ἐπὶ ἐπεισοδίῳ λόγου, οὐδέποτε πληροῦνται.
#[test]
fn p6_the_one_groundable_completeness_obligation_is_no_standing_state() {
    let single = COMPLETENESS[..4]
        .iter()
        .fold(
            Draft::of(4).evidence(1).episode(Obligation::Coverage(0), 1),
            |draft, &c| draft.episode(Obligation::Completeness(c), 1),
        )
        .episode(Obligation::Completeness(Completeness::Affective), 3)
        .record();
    let store = store_of(&[
        Slot::Account(reported(0, Claim::ReasonGuided, 1)),
        Slot::Assessment(episode(1, 0, Claim::ReasonGuided, 1)),
        Slot::Account(reported(2, Claim::AppetiteConcordant, 1)),
        Slot::Assessment(episode(3, 2, Claim::AppetiteConcordant, 1)),
        Slot::Standing(single),
    ]);
    let signed = sign_all(&store);
    assert!(valid(&store, 4, 64));
    let window = window_of(&store, &single, signed);
    let affective = Obligation::Completeness(Completeness::Affective);
    assert!(held(&single, affective) && held_in(&store, &window, &single, affective));
    for c in &COMPLETENESS[..4] {
        let o = Obligation::Completeness(*c);
        assert!(held(&single, o), "δεδηλωμένη");
        assert!(!held_in(&store, &window, &single, o), "οὐ λέγεται");
    }
    assert!(!held_in(&store, &window, &single, CONTINUITY));
    let affective_only = PolicyRequirements {
        completeness: [false, false, false, false, true, false],
        ..NOTHING
    };
    for policy in [BASE, COMPLETE, affective_only] {
        assert!(!eligible(&store, &signed, 4, policy));
    }
    assert_eq!(standing_label(&single, BASE), Label::Undetermined);
}

/// S4 (P7, R4): ὑποτομὴ τῆς προτάσεως τῆς προελεύσεως· ὁ διάδοχος
/// ἀμφισβητεῖται, ἡ προτέρα ἀναγραφὴ ἀμετάβλητος μένει.
#[test]
fn s4_a_provenance_undercutter_contests_without_touching_the_earlier_record() {
    let (slots, s2) = positive();
    let store = store_of(&slots);
    let signed = sign_all(&store);
    let mut foreign = reported(5, Claim::ReasonGuided, 1);
    foreign.source = Source::Unknown;
    foreign.endorsed = false;
    let corrected = Draft(StandingRecord {
        seal: 6,
        stated: Time::At(40),
        view: view_of(&[0, 1, 2, 3, 5]),
        ..s2
    })
    .evidence(5)
    .considering(Consideration::Undercut(0))
    .superseding(4)
    .record();
    let later = insert(
        insert(store, Slot::Account(foreign)),
        Slot::Standing(corrected),
    );
    let signed_later = sign_standing(signed, corrected);
    assert_eq!(later.slots[4], store.slots[4], "αἱ ὀκτάδες αἱ αὐταί");
    assert_eq!(later.slots[4], Slot::Standing(s2));
    assert_eq!(standing_label(&corrected, BASE), Label::Contested);
    assert!(!eligible(&later, &signed_later, 6, BASE));
    let stream = standing_stream(&s2);
    assert_eq!(set(standing_heads(&later, &signed_later, stream)), vec![6]);
    assert!(standing_superseded(&later, &signed_later, 4, stream));
    // Ἡ προτέρα ἐπὶ ταῖς ἰδίαις προτάσεσιν ἔτι ἀξιολογεῖται.
    assert!(eligible(&later, &signed_later, 4, BASE));
}

const MASK_ONLY: PolicyRequirements = PolicyRequirements {
    rivals: [true, false, false],
    ..NOTHING
};
const MIMIC_ONLY: PolicyRequirements = PolicyRequirements {
    rivals: [false, true, false],
    ..NOTHING
};
const FINK_ONLY: PolicyRequirements = PolicyRequirements {
    rivals: [false, false, true],
    ..NOTHING
};

/// Λόγος συγκρούσεως 0 (περὶ τοῦ 9, χρόνου 2) καὶ ἐπεισόδιον 1 ἐξ αὐτοῦ, λόγοι
/// 2 ἕως 4, λόγος συμφώνου 5, ἐπεισόδιον 6 ἐκ τοῦ 2 (χρόνου 1) πρὸς τὴν
/// μονιμότητα, λόγοι συγκρούσεως 7 ἄλλου πράττοντος καὶ 8 ἄλλου χρόνου.
fn discriminators() -> Store {
    let mut slots = vec![
        Slot::Account(reported(0, Claim::AppetiteContrary, 2)),
        Slot::Assessment(episode(1, 0, Claim::ReasonGuided, 2)),
    ];
    for (seal, at) in [(2, 1), (3, 2), (4, 3)] {
        slots.push(Slot::Account(reported(seal, Claim::ReasonGuided, at)));
    }
    slots.push(Slot::Account(reported(5, Claim::AppetiteConcordant, 2)));
    slots.push(Slot::Assessment(episode(6, 2, Claim::ReasonGuided, 1)));
    let mut elsewhere = reported(7, Claim::AppetiteContrary, 2);
    elsewhere.target = 8;
    slots.push(Slot::Account(elsewhere));
    slots.push(Slot::Account(reported(8, Claim::AppetiteContrary, 3)));
    store_of(&slots)
}

/// Ἐπεισόδιον βοηθοῦν καὶ ἀντίθεσις δύο ἐπεισοδίων.
fn rival(seal: u8) -> Draft {
    Draft::of(seal)
        .evidence(1)
        .episode(CONTINUITY, 1)
        .episode(COMPARISON, 6)
}

/// Συντηρητικῶς (RQ22 §8): ἡ ἀπόκρυψις τῷ ἰδίῳ διακρίνοντι λέγεται, λόγῳ
/// συγκρούσεως τοῦ αὐτοῦ πράττοντος καὶ χρόνου· ἡ μίμησις καὶ ἡ ἀπώλεια τῷ
/// νῦν λεξιλογίῳ οὐ λέγονται, ὥστε πολιτεία αὐτὰς ἀπαιτοῦσα οὐδέποτε πληροῦται.
#[test]
fn only_the_mask_is_discriminable_and_mimic_and_fink_never_are() {
    let mask = Obligation::Rival(Rival::Mask);
    let mimic = Obligation::Rival(Rival::Mimic);
    let fink = Obligation::Rival(Rival::Fink);
    let records = [
        rival(10).witness(mask, Ground::ConflictAccount, 0).record(),
        rival(11).witness(mimic, Ground::SanctionAbsent, 1).record(),
        rival(12)
            .witness(fink, Ground::Before, 2)
            .witness(fink, Ground::During, 3)
            .witness(fink, Ground::After, 4)
            .record(),
    ];
    let store = records
        .iter()
        .fold(discriminators(), |s, &a| insert(s, Slot::Standing(a)));
    let signed = sign_all(&store);
    for a in &records {
        assert!(eligible(&store, &signed, a.seal, NOTHING), "{}", a.seal);
        assert!(!eligible(&store, &signed, a.seal, MIMIC_ONLY));
        assert!(!eligible(&store, &signed, a.seal, FINK_ONLY));
    }
    assert!(eligible(&store, &signed, 10, MASK_ONLY));
    assert!(!eligible(&store, &signed, 11, MASK_ONLY));
    assert!(!eligible(&store, &signed, 12, MASK_ONLY));
    // Ἡ ἐπιγραφὴ ἐκτὸς ἀποθέματος τὰ δεδηλωμένα δέχεται· ἡ ἄδεια οὔ.
    assert_eq!(standing_label(&records[1], MIMIC_ONLY), Label::Supported);
    assert_eq!(standing_label(&records[2], FINK_ONLY), Label::Supported);
    // Πᾶν εἶδος ἐπὶ πάσῃ σφραγῖδι· μόνος ὁ λόγος συγκρούσεως 0 τὴν ἀπόκρυψιν.
    for (obligation, policy) in [(mask, MASK_ONLY), (mimic, MIMIC_ONLY), (fink, FINK_ONLY)] {
        for ground in GROUNDS {
            for seal in 0..9u8 {
                let a = rival(20).witness(obligation, ground, seal).record();
                let tried = insert(store, Slot::Standing(a));
                let fits = obligation == mask && ground == Ground::ConflictAccount && seal == 0;
                assert_eq!(
                    eligible(&tried, &sign_standing(signed, a), 20, policy),
                    fits,
                    "{obligation:?} {ground:?} {seal}"
                );
            }
        }
    }
    // Ἡ ἀπώλεια οὐδὲ τριάδι λόγων.
    for x in [0u8, 2, 3, 4, 5, 7, 8] {
        let triple = rival(21)
            .witness(fink, Ground::Before, x)
            .witness(fink, Ground::During, x)
            .witness(fink, Ground::After, x)
            .record();
        let tried = insert(store, Slot::Standing(triple));
        assert!(!eligible(
            &tried,
            &sign_standing(signed, triple),
            21,
            FINK_ONLY
        ));
    }
}

/// Ἕξις ἐπεισόδιον ὀνομάζουσα δέχεται μέν, οὐδὲν δὲ παύει· οὐδὲ ἐπεισόδιον
/// ἕξιν (P3). Ὡς λόγος ὑπὸ ἐκτιμήσεως ὀνομαζόμενος.
#[test]
fn a_standing_record_naming_an_episode_retires_nothing() {
    let e = episode(1, 0, Claim::ReasonGuided, 1);
    let over = Draft::of(2).superseding(1).record();
    let back = Assessment {
        issue: e.issue,
        ..record(3, 1, ISSUE, &[2])
    };
    let store = store_of(&[
        Slot::Account(reported(0, Claim::ReasonGuided, 1)),
        Slot::Assessment(e),
        Slot::Standing(over),
        Slot::Assessment(back),
    ]);
    let signed = sign_all(&store);
    assert_eq!(set(closure(&store)), vec![0, 1, 2, 3]);
    let episodes = Stream {
        assessor: 1,
        issue: e.issue,
        policy: 5,
        reading: STRICT,
    };
    assert!(!superseded(&store, &signed, 1, episodes));
    assert!(!superseded(&store, &signed, 2, episodes));
    let ours = standing_stream(&over);
    assert!(!standing_superseded(&store, &signed, 2, ours));
    assert!(!standing_superseded(&store, &signed, 1, ours));
    assert_eq!(set(heads(&store, &signed, episodes)), vec![1, 3]);
    assert_eq!(set(standing_heads(&store, &signed, ours)), vec![2]);
}

/// Ἀντίπαλος ἀνάγνωσις καὶ ἑτέρα πολιτεία ῥοαὶ ἕτεραι (P3, P8)· ἡ αὐστηροτέρα
/// πολιτεία τὴν ἄδειαν ἀφαιρεῖ, τὰς ὀκτάδας οὐ μεταβάλλει.
#[test]
fn rival_readings_and_tighter_policies_are_their_own_streams() {
    let (slots, s2) = positive();
    let store = store_of(&slots);
    let rival = StandingRecord {
        seal: 5,
        ..Draft(s2).reading(DEVELOPMENTAL).superseding(4).record()
    };
    let stricter = StandingRecord {
        seal: 6,
        policy: 6,
        ..Draft(s2).superseding(4).record()
    };
    let store = insert(
        insert(store, Slot::Standing(rival)),
        Slot::Standing(stricter),
    );
    let signed = sign_all(&store);
    let ours = standing_stream(&s2);
    assert_eq!(set(closure(&store)), vec![0, 1, 2, 3, 4, 5, 6]);
    assert!(!standing_superseded(&store, &signed, 4, ours));
    assert_eq!(set(standing_heads(&store, &signed, ours)), vec![4]);
    assert_eq!(
        set(standing_heads(&store, &signed, standing_stream(&rival))),
        vec![5]
    );
    assert_eq!(
        set(standing_heads(&store, &signed, standing_stream(&stricter))),
        vec![6]
    );
    let before = store;
    assert!(eligible(&store, &signed, 4, BASE));
    assert!(!eligible(&store, &signed, 4, COMPLETE));
    assert_eq!(store, before);
    assert_eq!(standing_label(&s2, BASE), standing_label(&rival, BASE));
}

/// Ἡ συνέχεια (P7): ἄλλο διάστημα, ἄλλη ῥοή, οὐδὲν παύει. Τὸ αὐτὸ διάστημα,
/// ἐπεισόδιον, ἢ ἄλλος ἐκτιμῶν οὐ δέχεται.
#[test]
fn a_temporal_continuation_retires_nothing() {
    let (slots, s2) = positive();
    let store = store_of(&slots);
    let later_issue = StandingIssue {
        interval: Time::Between(6, 9),
        ..S_ISSUE
    };
    let mut next = Draft::of(5).issue(later_issue).superseding(4).record();
    next.continuation = Some(4);
    let joined = insert(store, Slot::Standing(next));
    let signed = sign_all(&joined);
    assert!(valid(&joined, 5, 64));
    assert!(!standing_superseded(
        &joined,
        &signed,
        4,
        standing_stream(&s2)
    ));
    assert_eq!(
        set(standing_heads(&joined, &signed, standing_stream(&s2))),
        vec![4]
    );
    assert_eq!(
        set(standing_heads(&joined, &signed, standing_stream(&next))),
        vec![5]
    );
    for (seal, assessor, interval) in [
        (4, 1, S_ISSUE.interval),
        (4, 1, Time::Unspecified),
        (4, 1, Time::Between(9, 6)),
        (4, 1, Time::Between(0, 0)),
        (4, 1, Time::Between(5, 9)),
        (4, 1, Time::At(3)),
        (1, 1, later_issue.interval),
        (4, 2, later_issue.interval),
        (9, 1, later_issue.interval),
    ] {
        let bad = StandingRecord {
            continuation: Some(seal),
            assessor,
            issue: StandingIssue {
                interval,
                ..later_issue
            },
            ..next
        };
        assert!(
            !valid(&insert(store, Slot::Standing(bad)), 5, 64),
            "{seal} {assessor}"
        );
    }
    // Ἡ ἐκκρεμὴς συνέχεια ἀναμένει τὴν προτέραν.
    let early = store_of(&[Slot::Standing(next)]);
    assert!(!valid(&early, 5, 64));
    assert!(valid(
        &slots.iter().fold(early, |s, &slot| insert(s, slot)),
        5,
        64
    ));
}

#[test]
fn a_malformed_standing_count_is_never_admitted() {
    let (slots, s2) = positive();
    for field in 0..5 {
        for count in [2u8, 4, 5, 6, 7, 255] {
            let mut a = s2;
            match field {
                0 => a.witnesses_used = count,
                1 => a.evidence_used = count,
                2 => a.premises_used = count,
                3 => a.considerations_used = count,
                _ => a.supersedes_used = count,
            }
            let bound = [6, 4, 4, 4, 2][field];
            let store = insert(store_of(&slots[..4]), Slot::Standing(a));
            assert_eq!(valid(&store, 4, 64), count <= bound, "{field} {count}");
        }
    }
    // Ὁ ἠρεισμένος μάρτυς ἀπόντα ὀνομάζων ἀναμένει· ὁ κενὸς οὐδέν.
    let grounded = Draft::of(4).episode(Obligation::Coverage(0), 30).record();
    assert!(!valid(&store_of(&[Slot::Standing(grounded)]), 4, 64));
    let empty_gap = Draft::of(4)
        .put(Obligation::Coverage(0), Ground::Episode, 30, false)
        .record();
    assert!(valid(&store_of(&[Slot::Standing(empty_gap)]), 4, 64));
    // Δύο ἕξεις ἀλλήλας ὡς μάρτυρας ὀνομάζουσαι οὐδέποτε εἰσέρχονται (P4).
    let u = Draft::of(0).episode(CONTINUITY, 1).record();
    let v = Draft::of(1).episode(CONTINUITY, 0).record();
    let cycle = store_of(&[Slot::Standing(u), Slot::Standing(v)]);
    assert_eq!(set(closure(&cycle)), Vec::<u8>::new());
}

#[test]
fn the_standing_mint_is_the_same_door() {
    let (slots, s2) = positive();
    let unverified = KeyWitness {
        verified: false,
        ..signer(1, &s2.view)
    };
    assert_eq!(examine_standing(s2, unverified), None);
    assert_eq!(examine_standing(s2, signer(2, &s2.view)), None);
    // Ἡ ὑπογραφὴ ἄλλην ὄψιν δεσμεύουσα οὐ κόπτει (RQ25 §4.3).
    assert_eq!(examine_standing(s2, signer(1, &[true; 64])), None);
    assert_eq!(examine_standing(s2, signer(1, &view_of(&[0, 1, 2]))), None);
    let minted = examine_standing(s2, signer(1, &s2.view)).expect("ἐπαληθευθεῖσα");
    assert_eq!(standing(minted), s2);
    assert!(signed_at(&mark_standing(unsigned(), minted), 4));
    let far = StandingRecord { seal: 64, ..s2 };
    let beyond = mark_standing(
        unsigned(),
        examine_standing(far, signer(1, &far.view)).expect("ἐπαληθευθεῖσα"),
    );
    assert_eq!(beyond, unsigned());
    let store = store_of(&slots);
    let episodes = sign_all(&store_of(&slots[..4]));
    assert!(eligible(&store, &mark_standing(episodes, minted), 4, BASE));
    assert!(!eligible(
        &store,
        &mark_standing(unsigned(), minted),
        4,
        BASE
    ));
}

/// Ἡ βοήθεια ἐξετάζεται (RQ22 §7.3): ἐπεισόδια τὸ ἐναντίον συμπεραίνοντα, ἢ
/// ἄλλης ἀναγνώσεως, ἢ δηλώσεως μόνον χρῆσις, οὐδεμίαν ἄδειαν διδόασιν.
#[test]
fn support_must_conclude_the_same_and_never_by_declaration_alone() {
    let (slots, s2) = positive();
    let base = store_of(&slots[..4]);
    let check = |a: StandingRecord| {
        let store = insert(base, Slot::Standing(a));
        let signed = sign_all(&store);
        assert!(valid(&store, 4, 64));
        eligible(&store, &signed, 4, BASE)
    };
    assert!(check(s2));
    let opposite = Draft(s2).concluding(Lifted::ReasonNotGuiding).record();
    assert_eq!(standing_label(&opposite, BASE), Label::Supported);
    assert!(!check(opposite), "τὸ ἐναντίον");
    for lifted in [Lifted::AppetiteContrary, Lifted::AppetiteConcordant] {
        assert!(!check(Draft(s2).concluding(lifted).record()));
    }
    assert!(
        !check(Draft(s2).reading(DEVELOPMENTAL).record()),
        "ἄλλη ἀνάγνωσις"
    );
    let mut declared_only = s2;
    for evidence in &mut declared_only.evidence {
        evidence.role = Role::DeclarationMade;
    }
    assert!(!check(declared_only), "δήλωσις μόνον");
    let mut one = s2;
    one.evidence[1].role = Role::DeclarationMade;
    assert!(check(one), "μία βοήθεια ἀρκεῖ");
    let mut elsewhere = s2;
    elsewhere.issue.target = 8;
    assert!(!check(elsewhere), "ἄλλος πράττων");
    let mut nothing = s2;
    nothing.evidence_used = 0;
    assert!(!check(nothing), "οὐδὲν ἐπεισόδιον");
}

/// Ἡ ὄψις (RQ22 §10.1): λόγος ὕστερον ἀφικόμενος, ἐκτὸς τῆς ὄψεως, τὴν ἕξιν
/// οὐκ ἐπανορθοῖ· διάδοχος μετὰ νέας ὄψεως ἄδειαν λαμβάνει καὶ παύει τὴν
/// προτέραν ἐν τῇ ῥοῇ.
#[test]
fn a_late_record_outside_the_view_repairs_nothing() {
    let (slots, s2) = positive();
    let narrow = Draft(s2).viewing(&[0, 1, 3]).record();
    let early = store_of(&[slots[0], slots[1], slots[3], Slot::Standing(narrow)]);
    assert!(!valid(&early, 4, 64), "ἐκκρεμής");
    let late = insert(early, slots[2]);
    let signed = sign_all(&late);
    assert!(valid(&late, 4, 64));
    assert!(!eligible(&late, &signed, 4, BASE), "ἡ ὄψις οὐκ ηὐξήθη");
    let successor = Draft(StandingRecord { seal: 5, ..s2 })
        .viewing(&[0, 1, 2, 3, 4])
        .superseding(4)
        .record();
    // Ὁ διάδοχος ὁ τὴν προτέραν ἐκτὸς τῆς ὄψεως ἔχων οὐ λαμβάνει ἄδειαν (RQ25 P6).
    let blind = Draft(StandingRecord { seal: 5, ..s2 })
        .superseding(4)
        .record();
    let blinded = insert(late, Slot::Standing(blind));
    assert!(valid(&blinded, 5, 64));
    assert!(!eligible(&blinded, &sign_all(&blinded), 5, BASE));
    let revised = insert(late, Slot::Standing(successor));
    let signed = sign_all(&revised);
    assert!(eligible(&revised, &signed, 5, BASE));
    assert!(!eligible(&revised, &signed, 4, BASE));
    let stream = standing_stream(&s2);
    assert_eq!(set(standing_heads(&revised, &signed, stream)), vec![5]);
    assert!(standing_superseded(&revised, &signed, 4, stream));
    assert_eq!(revised.slots[4], Slot::Standing(narrow));
}

/// Ἡ ὄψις τοῦ ζητήματος (RQ22 §10.1): λόγου συμπέρασμα ἐν ζητήματι ὀρέξεως
/// οὐδέποτε ἄδειαν λαμβάνει, οὐδὲ ἐπιγραφὴν ἐρειδομένην.
#[test]
fn a_reason_conclusion_in_an_appetite_stream_is_never_licensed() {
    let (slots, s2) = positive();
    let mut mismatched = s2;
    mismatched.issue.aspect = Aspect::Appetite;
    let store = insert(store_of(&slots[..4]), Slot::Standing(mismatched));
    let signed = sign_all(&store);
    assert!(valid(&store, 4, 64));
    assert!(!eligible(&store, &signed, 4, BASE));
    assert_eq!(standing_label(&mismatched, BASE), Label::Undetermined);
    assert!(!lifted(&mismatched) && lifted(&s2));
}

/// Ἓν ἐπεισόδιον οὐδέποτε ἀρκεῖ (R-45): πάσας τὰς ὑποχρεώσεις ἓν ἐπεισόδιον
/// πληροῦν οὐδεμίαν μονιμότητα δείκνυσιν, οὐδὲ δύο ἐκτιμήσεις ἑνὸς λόγου, οὐδὲ
/// δύο λόγοι περὶ τοῦ αὐτοῦ χρόνου· δύο δὲ λόγοι περὶ ἑτέρων χρόνων, καίπερ ἐν
/// τῷ αὐτῷ χρόνῳ ἐκτιμηθέντες, ἀντίθεσις.
#[test]
fn one_episode_never_grounds_stability() {
    let single = Draft::of(2)
        .viewing(&[0, 1])
        .evidence(1)
        .episode(Obligation::Coverage(0), 1)
        .episode(Obligation::Coverage(1), 1)
        .episode(CONTINUITY, 1)
        .episode(COMPARISON, 1)
        .record();
    let store = store_of(&[
        Slot::Account(reported(0, Claim::ReasonGuided, 1)),
        Slot::Assessment(episode(1, 0, Claim::ReasonGuided, 1)),
        Slot::Standing(single),
    ]);
    let signed = sign_all(&store);
    assert!(valid(&store, 2, 64));
    assert_eq!(standing_label(&single, BASE), Label::Supported);
    assert!(!eligible(&store, &signed, 2, BASE), "ἓν ἐπεισόδιον");
    let (slots, s2) = positive();
    let licensed = |slots: &[Slot]| {
        let store = store_of(slots);
        assert!(valid(&store, 4, 64));
        eligible(&store, &sign_all(&store), 4, BASE)
    };
    assert!(licensed(&slots), "S2");
    let mut reassessed = slots.clone();
    reassessed[3] = Slot::Assessment(episode(3, 0, Claim::ReasonGuided, 5));
    assert!(!licensed(&reassessed), "δύο ἐκτιμήσεις ἑνὸς λόγου");
    let mut stated = slots.clone();
    let Slot::Assessment(mut later) = stated[3] else {
        panic!("ἐπεισόδιον");
    };
    later.stated = Time::At(1);
    stated[3] = Slot::Assessment(later);
    assert!(licensed(&stated), "ὁ αὐτὸς χρόνος δηλώσεως");
    let mut described = slots.clone();
    let Slot::Account(mut account) = described[2] else {
        panic!("λόγος");
    };
    account.described = Time::At(1);
    described[2] = Slot::Account(account);
    assert!(!licensed(&described), "ὁ αὐτὸς χρόνος πράξεως");
    assert_eq!(s2.witnesses_used, 4);
}

/// Ἡ βοήθεια οὐδεμίαν ἰσχὺν κληρονομεῖ (RQ22 §7.3): ἐπεισόδιον ἀνέρειστον ἢ
/// ὑποτετμημένον ἢ ἀντιτεθειμένον οὐ βοηθεῖ.
#[test]
fn a_supporting_episode_must_itself_be_supported() {
    let (slots, _) = positive();
    let licensed = |slots: &[Slot]| {
        let store = store_of(slots);
        assert!(valid(&store, 4, 64));
        eligible(&store, &sign_all(&store), 4, BASE)
    };
    assert!(licensed(&slots));
    for (position, change) in [(1usize, 0u8), (3, 0), (1, 1), (3, 2)] {
        let Slot::Assessment(mut e) = slots[position] else {
            panic!("ἐπεισόδιον");
        };
        match change {
            0 => e.premises[1].grounded = false,
            1 => {
                e.considerations[1] = Consideration::Undercut(0);
                e.considerations_used = 2;
            }
            _ => {
                e.considerations[1] = Consideration::Rebut(0);
                e.considerations_used = 2;
            }
        }
        assert_ne!(label(&e), Label::Supported);
        let mut changed = slots.clone();
        changed[position] = Slot::Assessment(e);
        assert!(!licensed(&changed), "{position} {change}");
    }
}

/// Αἱ δύο σχέσεις τοῦ χρόνου, συντηρητικαί: τὸ ἀόριστον οὐδὲν βεβαιοῖ.
#[test]
fn within_and_apart_times_are_established_only() {
    let times = [
        Time::At(1),
        Time::At(3),
        Time::Between(1, 5),
        Time::Between(2, 3),
        Time::Between(6, 9),
        Time::Unspecified,
    ];
    for &t in &times {
        assert!(!within(t, Time::Unspecified) && !within(Time::Unspecified, t));
        assert!(!apart_times(t, Time::Unspecified) && !apart_times(Time::Unspecified, t));
        for &u in &times {
            assert_eq!(apart_times(t, u), apart_times(u, t), "{t:?} {u:?}");
        }
    }
    assert!(within(Time::At(1), Time::Between(1, 5)) && within(Time::At(3), Time::At(3)));
    assert!(within(Time::Between(2, 3), Time::Between(1, 5)));
    assert!(!within(Time::Between(1, 5), Time::At(1)) && !within(Time::At(6), Time::Between(1, 5)));
    assert!(apart_times(Time::At(1), Time::At(3)) && !apart_times(Time::At(1), Time::At(1)));
    assert!(apart_times(Time::At(1), Time::Between(2, 3)));
    assert!(!apart_times(Time::At(1), Time::Between(1, 5)));
    assert!(apart_times(Time::Between(1, 5), Time::Between(6, 9)));
    assert!(!apart_times(Time::Between(1, 5), Time::Between(2, 3)));
}

/// Τὸ διάστημα τοῦ ζητήματος (RQ22 §10.1): ὡρισμένον, καὶ πάντες οἱ λόγοι
/// ἐντὸς αὐτοῦ· ἄλλως οὐδεμία ἄδεια.
#[test]
fn the_claim_interval_bounds_every_account() {
    let (slots, s2) = positive();
    let licensed = |a: StandingRecord| {
        let store = insert(store_of(&slots[..4]), Slot::Standing(a));
        assert!(valid(&store, 4, 64));
        eligible(&store, &sign_all(&store), 4, BASE)
    };
    assert!(licensed(s2));
    for interval in [
        Time::Between(40, 50),
        Time::Unspecified,
        Time::At(1),
        Time::Between(5, 1),
        Time::Between(2, 5),
    ] {
        let moved = Draft(s2)
            .issue(StandingIssue {
                interval,
                ..s2.issue
            })
            .record();
        assert!(!licensed(moved), "{interval:?}");
    }
    assert!(bounded(&s2));
}

/// Ἡ ἀντίθεσις ἐπὶ χωρισμῷ βεβαίῳ (RQ22 §7, N4): λόγος ἀορίστου χρόνου ἢ
/// διάστημα ἐπικαλύπτον οὐκ ἀντίθεσις· στιγμαὶ ἕτεραι ἐντὸς τοῦ διαστήματος ναί.
#[test]
fn overlapping_or_unspecified_times_are_no_contrast() {
    let (slots, _) = positive();
    let with = |seal: usize, described: Time| {
        let mut changed = slots.clone();
        let Slot::Account(mut account) = changed[seal] else {
            panic!("λόγος");
        };
        account.described = described;
        changed[seal] = Slot::Account(account);
        // Τὸ ἐπεισόδιον περὶ τοῦ αὐτοῦ χρόνου ὃν ὁ λόγος αὐτοῦ λέγει.
        let Slot::Assessment(mut e) = changed[seal + 1] else {
            panic!("ἐπεισόδιον");
        };
        e.issue.interval = described;
        changed[seal + 1] = Slot::Assessment(e);
        let store = store_of(&changed);
        assert!(valid(&store, 4, 64));
        eligible(&store, &sign_all(&store), 4, BASE)
    };
    assert!(!with(0, Time::Unspecified), "ἀόριστον");
    assert!(!with(2, Time::Between(1, 5)), "ἐπικάλυψις");
    assert!(with(2, Time::At(3)), "ἕτεραι στιγμαί");
    assert!(with(2, Time::Between(3, 5)), "διάστημα κεχωρισμένον");
}

/// Διάστημα ἀνεστραμμένον οὐδὲν βεβαιοῖ, καὶ ἐπεισόδιον ἐκτὸς τοῦ διαστήματος
/// τοῦ ζητήματος οὐδὲν παρέχει (RQ22 §10.1).
#[test]
fn malformed_times_and_out_of_scope_episodes_supply_nothing() {
    let reversed = Time::Between(200, 0);
    assert!(!well_formed(reversed) && well_formed(Time::Between(1, 1)));
    assert!(!within(reversed, Time::Between(1, 5)));
    assert!(!within(Time::At(3), reversed));
    assert!(!apart_times(reversed, Time::At(5)) && !apart_times(Time::At(5), reversed));
    let (slots, _) = positive();
    let licensed = |slots: &[Slot]| {
        let store = store_of(slots);
        assert!(valid(&store, 4, 64));
        eligible(&store, &sign_all(&store), 4, BASE)
    };
    assert!(licensed(&slots), "S2: ἐπεισόδια ἐν At(1) καὶ At(5)");
    let mut malformed = slots.clone();
    let Slot::Account(mut account) = malformed[2] else {
        panic!("λόγος");
    };
    account.described = reversed;
    malformed[2] = Slot::Account(account);
    assert!(!licensed(&malformed), "ἀνεστραμμένον");
    for interval in [Time::At(200), Time::Unspecified] {
        let mut moved = slots.clone();
        for position in [1, 3] {
            let Slot::Assessment(mut e) = moved[position] else {
                panic!("ἐπεισόδιον");
            };
            e.issue.interval = interval;
            moved[position] = Slot::Assessment(e);
        }
        assert!(!licensed(&moved), "{interval:?}");
    }
    let mut one = slots.clone();
    let Slot::Assessment(mut e) = one[3] else {
        panic!("ἐπεισόδιον");
    };
    e.issue.interval = Time::Unspecified;
    one[3] = Slot::Assessment(e);
    assert!(!licensed(&one), "ἓν ἐκτός");
}

/// Ἡ γέφυρα εἴρηται (P-17 N8; R-45): ἑκάστου εἴδους προτάσεως μία
/// τοὐλάχιστον ἠρεισμένη ἐν χρήσει. Ἡ παραλειφθεῖσα οὐ σιωπῇ πληροῦται,
/// οὐδ' εἶδος ἕτερον διπλασιαζόμενον· ἡ τάξις οὐδέν.
#[test]
fn a_standing_conclusion_states_every_premise_kind() {
    let (slots, s2) = positive();
    let base = store_of(&slots[..4]);
    let check = |a: StandingRecord| {
        let store = insert(base, Slot::Standing(a));
        let signed = sign_all(&store);
        assert!(valid(&store, 4, 64));
        eligible(&store, &signed, 4, BASE)
    };
    assert!(check(s2) && standing_grounded(&s2));
    let mut omitted = s2;
    omitted.premises_used = 0;
    assert!(!check(omitted), "οὐδεμία πρότασις");
    assert_eq!(standing_label(&omitted, BASE), Label::Undetermined);
    let mut no_bridge = s2;
    no_bridge.premises_used = 2;
    assert!(!check(no_bridge), "ἄνευ γεφύρας");
    assert_eq!(standing_label(&no_bridge, BASE), Label::Undetermined);
    let kinds = [
        PremiseKind::Trust,
        PremiseKind::Interpretation,
        PremiseKind::Bridge,
    ];
    for position in 0..3 {
        for &kind in &kinds {
            let mut doubled = s2;
            doubled.premises[position].kind = kind;
            let kept = same_kind(kind, kinds[position]);
            assert_eq!(check(doubled), kept, "{position} {kind:?}");
        }
    }
    let mut trusted = s2;
    for premise in &mut trusted.premises {
        premise.kind = PremiseKind::Trust;
    }
    trusted.premises_used = 4;
    assert!(!check(trusted), "πίστις μόνη");
    let mut reordered = s2;
    reordered.premises = [kinds[2], kinds[0], kinds[1], kinds[2]].map(|kind| Premise {
        kind,
        grounded: true,
    });
    reordered.premises_used = 4;
    assert!(check(reordered), "ἡ τάξις οὐδέν");
    let mut unstated = reordered;
    unstated.premises[0].grounded = false;
    unstated.premises[3].grounded = false;
    assert!(!check(unstated), "ἀνέρειστος γέφυρα");
}

/// Ἡ δήλωσις μόνη οὐδὲ διὰ μέσης ἐκτιμήσεως βοήθειαν παρέχει (R-45): ἐπεισόδιον
/// ἐκ δηλώσεως μόνης οὔτε βοηθεῖ οὔτε σύμφωνον ὄρεξιν ἐρείδει.
#[test]
fn declaration_only_episodes_supply_no_support() {
    let (slots, s2) = positive();
    let licensed = |slots: &[Slot]| {
        let store = store_of(slots);
        assert!(valid(&store, 4, 64));
        eligible(&store, &sign_all(&store), 4, BASE)
    };
    assert!(licensed(&slots));
    let declared = |slots: &[Slot], positions: &[usize]| {
        let mut changed = slots.to_vec();
        for &position in positions {
            let Slot::Assessment(mut e) = changed[position] else {
                panic!("ἐπεισόδιον");
            };
            e.evidence[0].role = Role::DeclarationMade;
            assert_eq!(label(&e), Label::Supported);
            changed[position] = Slot::Assessment(e);
        }
        changed
    };
    for positions in [&[1usize, 3][..], &[1], &[3]] {
        let changed = declared(&slots, positions);
        assert!(!licensed(&changed), "{positions:?}");
        let store = store_of(&changed);
        for &position in positions {
            let Slot::Assessment(e) = changed[position] else {
                panic!("ἐπεισόδιον");
            };
            assert!(in_scope(&store, &e, s2.issue.interval) && !rests(&store, &e));
            assert!(!backs(&store, &e, &s2), "{position}");
        }
    }
    let affective = Draft::of(4)
        .concluding(Lifted::AppetiteConcordant)
        .issue(StandingIssue {
            aspect: Aspect::Appetite,
            ..S_ISSUE
        })
        .record();
    let concordant_slots = [
        Slot::Account(reported(2, Claim::AppetiteConcordant, 1)),
        Slot::Assessment(episode(3, 2, Claim::AppetiteConcordant, 1)),
    ];
    let store = store_of(&concordant_slots);
    let Slot::Assessment(e) = concordant_slots[1] else {
        panic!("ἐπεισόδιον");
    };
    assert!(concordant(&store, &e, &affective) && backs(&store, &e, &affective));
    let changed = declared(&concordant_slots, &[1]);
    let store = store_of(&changed);
    let Slot::Assessment(e) = changed[1] else {
        panic!("ἐπεισόδιον");
    };
    assert!(!concordant(&store, &e, &affective) && !backs(&store, &e, &affective));
}

/// Καὶ τὸ ἐπεισόδιον τὸ βοηθοῦν τὰς προτάσεις λέγει (P-17 N8; R-45): ἄνευ
/// προτάσεων, ἢ ἄνευ γεφύρας, ἐπιγράφεται μὲν ἐρειδόμενον, οὐ βοηθεῖ δέ, οὐδὲ
/// σύμφωνον ὄρεξιν ἐρείδει.
#[test]
fn supporting_episodes_state_their_premises() {
    let (slots, s2) = positive();
    let licensed = |slots: &[Slot]| {
        let store = store_of(slots);
        assert!(valid(&store, 4, 64));
        eligible(&store, &sign_all(&store), 4, BASE)
    };
    assert!(licensed(&slots));
    let changed = |positions: &[usize], change: fn(&mut Assessment)| {
        let mut changed = slots.clone();
        for &position in positions {
            let Slot::Assessment(mut e) = changed[position] else {
                panic!("ἐπεισόδιον");
            };
            change(&mut e);
            assert_eq!(label(&e), Label::Supported);
            assert!(!premised(e.premises, e.premises_used));
            assert!(!backs(&store_of(&changed), &e, &s2));
            changed[position] = Slot::Assessment(e);
        }
        changed
    };
    assert!(
        !licensed(&changed(&[1, 3], |e| e.premises_used = 0)),
        "οὐδεμία"
    );
    assert!(
        !licensed(&changed(&[3], |e| e.premises_used = 2)),
        "ἄνευ γεφύρας"
    );
    assert!(
        !licensed(&changed(&[1], |e| e.premises[2].kind = PremiseKind::Trust)),
        "πίστις διπλῆ"
    );
    let affective = Draft::of(4)
        .concluding(Lifted::AppetiteConcordant)
        .issue(StandingIssue {
            aspect: Aspect::Appetite,
            ..S_ISSUE
        })
        .record();
    let store = store_of(&[Slot::Account(reported(2, Claim::AppetiteConcordant, 1))]);
    let mut e = episode(3, 2, Claim::AppetiteConcordant, 1);
    assert!(concordant(&store, &e, &affective));
    e.premises_used = 0;
    assert_eq!(label(&e), Label::Supported);
    assert!(!concordant(&store, &e, &affective) && !backs(&store, &e, &affective));
}

/// Ἡ ἀπόκρυψις ἐπὶ χρόνῳ τοῦ ἐπεισοδίου αὐτοῦ (RQ22 §8): λόγος περὶ διαστήματος
/// εὐρυτέρου τοῦ ἐπεισοδίου οὐκ ἐκτείνει αὐτό, ἀλλὰ τὸ ἐπεισόδιον οὐδὲ βοηθεῖ·
/// ἐπεισόδιον περὶ ὅλου τοῦ διαστήματος τοῦ λόγου πᾶσαν ἐν αὐτῷ σύγκρουσιν
/// δέχεται.
#[test]
fn a_mask_lies_within_its_supporting_episode() {
    let (slots, s2) = positive();
    let mask = Obligation::Rival(Rival::Mask);
    let mask_policy = PolicyRequirements {
        rivals: [true, false, false],
        ..BASE
    };
    let licensed = |episode_at: Time, at: u8, policy: PolicyRequirements| {
        let mut changed = slots.clone();
        let Slot::Account(mut broad) = changed[0] else {
            panic!("λόγος");
        };
        broad.described = Time::Between(1, 4);
        changed[0] = Slot::Account(broad);
        let Slot::Assessment(mut e) = changed[1] else {
            panic!("ἐπεισόδιον");
        };
        e.issue.interval = episode_at;
        changed[1] = Slot::Assessment(e);
        changed.push(Slot::Account(reported(5, Claim::AppetiteContrary, at)));
        let a = Draft(s2)
            .viewing(&[0, 1, 2, 3, 5])
            .witness(mask, Ground::ConflictAccount, 5)
            .record();
        changed[4] = Slot::Standing(a);
        let store = store_of(&changed);
        assert!(valid(&store, 4, 64));
        eligible(&store, &sign_all(&store), 4, policy)
    };
    assert!(!licensed(Time::At(1), 1, BASE), "ὁ λόγος εὐρύτερος");
    assert!(!licensed(Time::At(1), 3, mask_policy), "ἔξω τοῦ ἐπεισοδίου");
    assert!(licensed(Time::Between(1, 4), 1, BASE));
    for at in [1, 2, 3, 4] {
        assert!(licensed(Time::Between(1, 4), at, mask_policy), "{at}");
    }
}

/// Δύο ἐκτιμήσεις ἑνὸς ἐπεισοδίου οὐκ ἀντίθεσις (R-45): ἡ ὑστέρα ἐκτίμησις
/// περὶ τοῦ χρόνου τοῦ προτέρου ἐπεισοδίου, καίπερ λόγον ἑτέρου χρόνου
/// ὀνομάζουσα, τὴν μονιμότητα οὐκ ἐρείδει.
#[test]
fn two_assessments_of_one_episode_are_no_contrast() {
    let (slots, _) = positive();
    let licensed = |slots: &[Slot]| {
        let store = store_of(slots);
        assert!(valid(&store, 4, 64));
        eligible(&store, &sign_all(&store), 4, BASE)
    };
    assert!(licensed(&slots));
    for interval in [Time::At(1), Time::Between(1, 5), Time::Unspecified] {
        let mut same = slots.clone();
        let Slot::Assessment(mut e) = same[3] else {
            panic!("ἐπεισόδιον");
        };
        e.issue.interval = interval;
        same[3] = Slot::Assessment(e);
        assert!(!licensed(&same), "{interval:?}");
    }
}

/// Ὁ λόγος τοῦ ἐπεισοδίου περὶ τοῦ χρόνου αὐτοῦ (RQ22 §10.1): ἐπεισόδιον περὶ
/// τοῦ 1 ἐκ λόγου περὶ τοῦ 5 οὐ βοηθεῖ, καίπερ ἀμφοτέρων ἐντὸς τοῦ ζητήματος.
#[test]
fn an_episode_rests_on_accounts_of_its_own_time() {
    let (slots, s2) = positive();
    let store = store_of(&slots);
    let mut e = episode(3, 2, Claim::ReasonGuided, 5);
    assert!(in_scope(&store, &e, s2.issue.interval) && backs(&store, &e, &s2));
    e.issue.interval = Time::At(4);
    assert!(within(e.issue.interval, s2.issue.interval));
    assert!(!in_scope(&store, &e, s2.issue.interval) && !backs(&store, &e, &s2));
    e.issue.interval = Time::Between(4, 5);
    assert!(in_scope(&store, &e, s2.issue.interval) && backs(&store, &e, &s2));
    let mut moved = slots.clone();
    moved[3] = Slot::Assessment(Assessment {
        issue: Issue {
            interval: Time::At(4),
            ..e.issue
        },
        ..e
    });
    let store = store_of(&moved);
    assert!(valid(&store, 4, 64));
    assert!(!eligible(&store, &sign_all(&store), 4, BASE));
}

/// Ὁ ἐκδοὺς τὴν S2 ἐν τρόπῳ καὶ ὄψει, μετὰ τῶν σημειώσεων χρόνου.
fn issued(mode: ViewMode, view: &[u8]) -> StandingRecord {
    let (_, s2) = positive();
    StandingRecord {
        mode,
        ..Draft(s2).viewing(view).record()
    }
}

/// Σημειώσεις χρόνου διάφοροι, ἡ σφραγὶς ἑκάστης ἡ τάξις αὐτῆς.
fn stamped() -> Stamps {
    let mut at = [0u8; 64];
    for (stamp, seal) in (1u8..).zip(0..64) {
        at[seal] = stamp;
    }
    Stamps(at)
}

fn defects(table: [bool; 8]) -> Vec<usize> {
    (0..8).filter(|&d| table[d]).collect()
}

/// Ὁ πίναξ τῶν ἐλλειμμάτων (RQ25 §6.6): ἕκαστον ἐξ ἰδίας αἰτίας, καὶ ὁ
/// καθαρὸς πίναξ μετὰ τῆς ἴσης δεσμεύσεως καὶ τῆς ἀδείας ὁ ἐπαληθεύων.
#[test]
fn the_legitimacy_table_names_each_defect() {
    let (slots, _) = positive();
    let base = store_of(&slots[..4]);
    let stamps = stamped();
    let table = |a: StandingRecord, extra: &[Slot]| {
        let store = extra
            .iter()
            .fold(insert(base, Slot::Standing(a)), |s, &x| insert(s, x));
        defects(legitimacy(&store, &stamps, &a))
    };
    let clean = issued(ViewMode::SelectedEvidence, &[0, 1, 2, 3]);
    assert_eq!(table(clean, &[]), Vec::<usize>::new());
    let store = insert(base, Slot::Standing(clean));
    let signed = sign_all(&store);
    assert!(verify(&store, &stamps, &signed, 4, &clean.view, BASE));
    assert!(!verify(&store, &stamps, &signed, 4, &[true; 64], BASE));
    assert!(!verify(&store, &stamps, &signed, 1, &clean.view, BASE));
    // 0: ἡ ὄψις κενὴν θέσιν ὀνομάζει.
    let absent = issued(ViewMode::SelectedEvidence, &[0, 1, 2, 3, 9]);
    assert_eq!(table(absent, &[]), vec![0]);
    // 1: ἡ ἰδία σφραγὶς ἐν τῇ ὄψει.
    let own = issued(ViewMode::SelectedEvidence, &[0, 1, 2, 3, 4]);
    assert_eq!(table(own, &[]), vec![1]);
    // 2: ἐπεισόδιον ὁρώμενον, ὁ δὲ λόγος αὐτοῦ ἔξω.
    let cut = issued(ViewMode::SelectedEvidence, &[1, 2, 3]);
    assert_eq!(table(cut, &[]), vec![2]);
    // 3: κύκλος ὅλος ἐντός· οὐδεμία ἀναφορὰ ἔξω, οὐδεμία ἔρεισις.
    let mut x = record(10, 1, ISSUE, &[]);
    x.evidence[0].seal = 11;
    x.evidence_used = 1;
    let mut y = record(11, 1, ISSUE, &[]);
    y.evidence[0].seal = 10;
    y.evidence_used = 1;
    let cycle = [Slot::Assessment(x), Slot::Assessment(y)];
    for mode in [
        ViewMode::RawHoldings,
        ViewMode::SelectedEvidence,
        ViewMode::RawPlusClosure,
    ] {
        let looped = issued(mode, &[0, 1, 2, 3, 10, 11]);
        assert_eq!(table(looped, &cycle), vec![3], "{mode:?}");
    }
    // 4: ὁ προκάτοχος ἔξω τῆς ὄψεως· 6: ὁ προκάτοχος ἄλλου εἴδους.
    let blind = Draft(clean).superseding(7).record();
    assert_eq!(table(blind, &[]), vec![4]);
    let foreign = Draft(clean).superseding(1).record();
    assert_eq!(table(foreign, &[]), vec![6]);
    // 5: ἡ συνέχεια ἔξω τῆς ὄψεως.
    let continuing = StandingRecord {
        continuation: Some(8),
        ..clean
    };
    assert_eq!(table(continuing, &[]), vec![5]);
    // 7: ὑπὸ τὸ ὑπόδειγμα, ὁρώμενον οὐ πρὸ τῆς ἐκτιμήσεως σημειωθέν.
    let bounded_by = StandingRecord {
        stamp_profile: true,
        ..clean
    };
    assert_eq!(table(bounded_by, &[]), Vec::<usize>::new(), "πάντα πρότερα");
    let mut at = stamps.0;
    at[2] = at[4];
    at[4] = 3;
    let reversed = Stamps(at);
    let store = insert(base, Slot::Standing(bounded_by));
    assert_eq!(defects(legitimacy(&store, &reversed, &bounded_by)), vec![7]);
    assert_eq!(
        defects(legitimacy(&store, &reversed, &clean)),
        Vec::<usize>::new()
    );
}

/// Οἱ τρεῖς τρόποι ἐπὶ ἑνὸς ἀποθέματος (RQ25 §1.2): ἐκκρεμὴς ἐν τῇ ὄψει. Ἡ
/// αὐστηρὰ ἀρνεῖται (ἀναφορὰ ἔξω καὶ κλειστότης ἄνισος), ἡ ἐπιλογὴ ἀρνεῖται
/// (ἀναφορὰ ἔξω), ἡ ἀκατέργαστος μετὰ κλειστότητος δέχεται· ἡ ἐπιλογὴ τὸν
/// ἐκκρεμῆ παραλείπουσα δέχεται, καὶ ἡ αὐστηρὰ ὡσαύτως, ὅτι ἡ ἀπογραφὴ
/// ἀνεξέλεγκτος.
#[test]
fn the_three_modes_claim_differently_on_one_store() {
    let (slots, _) = positive();
    let mut pending = record(10, 1, ISSUE, &[]);
    pending.evidence[0].seal = 50;
    pending.evidence_used = 1;
    // Καὶ ἕξις ἐκκρεμής, συνέχειαν τῆς μήπω κειμένης 50 ὀνομάζουσα.
    let continuing = StandingRecord {
        continuation: Some(50),
        ..Draft::of(11).record()
    };
    let base = insert(
        insert(store_of(&slots[..4]), Slot::Assessment(pending)),
        Slot::Standing(continuing),
    );
    let stamps = stamped();
    let verdict = |mode: ViewMode, view: &[u8]| {
        let a = issued(mode, view);
        let store = insert(base, Slot::Standing(a));
        let signed = sign_all(&store);
        (
            defects(legitimacy(&store, &stamps, &a)),
            verify(&store, &stamps, &signed, 4, &a.view, BASE),
        )
    };
    let raw = [0, 1, 2, 3, 10, 11];
    assert_eq!(verdict(ViewMode::RawHoldings, &raw), (vec![2, 3], false));
    assert_eq!(verdict(ViewMode::SelectedEvidence, &raw), (vec![2], false));
    assert_eq!(verdict(ViewMode::RawPlusClosure, &raw), (vec![], true));
    for mode in [ViewMode::RawHoldings, ViewMode::SelectedEvidence] {
        assert_eq!(verdict(mode, &[0, 1, 2, 3]), (vec![], true));
    }
    // Συνέχεια ἀδύνατος οὐκ ἐκκρεμής: διάστημα ἀνεστραμμένον, ἀόριστον, ἢ ἐν τῷ
    // πρώτῳ χρόνῳ ἀρχόμενον οὐδένα προκάτοχον δέχεται.
    for interval in [Time::Between(9, 6), Time::Unspecified, Time::Between(0, 3)] {
        let impossible = StandingRecord {
            issue: StandingIssue {
                interval,
                ..continuing.issue
            },
            ..continuing
        };
        let a = issued(ViewMode::RawPlusClosure, &raw);
        let store = insert(
            insert(
                insert(store_of(&slots[..4]), Slot::Assessment(pending)),
                Slot::Standing(impossible),
            ),
            Slot::Standing(a),
        );
        let signed = sign_all(&store);
        assert_eq!(
            defects(legitimacy(&store, &stamps, &a)),
            vec![3],
            "{interval:?}"
        );
        assert!(!verify(&store, &stamps, &signed, 4, &a.view, BASE));
    }
}

/// Αἱ σημειώσεις ὑπόδειγμα, οὐ τάξις (RQ25 §3.6): ἀναστροφή, κείμενον ὑπὸ τοῦ
/// ἐκδόντος ὕστερον δὲ σημειωθέν, ὑπὸ τὸ ὑπόδειγμα ἀρνεῖται· τὸ χάσμα,
/// λόγος πρότερον σημειωθεὶς ἔξω τῆς ὄψεως, οὐδὲν δείκνυσιν.
#[test]
fn stamps_are_a_profile_and_never_an_inventory() {
    let (slots, _) = positive();
    let mut at = stamped().0;
    at[3] = 200;
    at[6] = 0;
    let stamps = Stamps(at);
    for i in 0..64 {
        for j in 0..64 {
            assert!(i == j || stamps.0[i] != stamps.0[j], "ἀμφίσημος");
        }
    }
    let honest = issued(ViewMode::SelectedEvidence, &[0, 1, 2, 3]);
    let profiled = StandingRecord {
        stamp_profile: true,
        ..honest
    };
    let gap = Slot::Account(reported(6, Claim::ReasonGuided, 2));
    for a in [honest, profiled] {
        let store = store_of(&slots[..4]);
        let store = insert(insert(store, gap), Slot::Standing(a));
        let signed = sign_all(&store);
        let expected = if a.stamp_profile { vec![7] } else { vec![] };
        assert_eq!(defects(legitimacy(&store, &stamps, &a)), expected);
        assert_eq!(
            verify(&store, &stamps, &signed, 4, &a.view, BASE),
            !a.stamp_profile
        );
        assert!(stamps.0[6] < stamps.0[4] && !a.view[6]);
    }
}

/// Ἡ ἐπαλήθευσις τοπικὴ τῇ ὄψει (RQ25 P3): ἀναγραφαί, ὑπογραφαὶ καὶ
/// σημειώσεις ἔξω τῆς ὄψεως οὐδὲν μεταβάλλουσιν.
#[test]
fn verification_is_local_to_the_view() {
    let (slots, _) = positive();
    let a = issued(ViewMode::SelectedEvidence, &[0, 1, 2, 3]);
    let issuer = insert(store_of(&slots[..4]), Slot::Standing(a));
    let stamps = stamped();
    let signed = sign_all(&issuer);
    assert!(verify(&issuer, &stamps, &signed, 4, &a.view, BASE));
    let mut other = issuer;
    for seal in 20..30 {
        other = insert(
            other,
            Slot::Account(reported(seal, Claim::ReasonNotGuiding, 3)),
        );
    }
    let rebuttal = episode(31, 20, Claim::ReasonNotGuiding, 3);
    other = insert(other, Slot::Assessment(rebuttal));
    let mut at = stamps.0;
    for (stamp, slot) in (100u8..).zip(at.iter_mut().skip(5)) {
        *slot = stamp;
    }
    let resigned = sign(signed, rebuttal);
    assert_eq!(
        verify(&other, &Stamps(at), &resigned, 4, &a.view, BASE),
        verify(&issuer, &stamps, &signed, 4, &a.view, BASE)
    );
    assert_eq!(
        eligible(&other, &resigned, 4, BASE),
        eligible(&issuer, &signed, 4, BASE)
    );
    assert_eq!(masked(resigned, &a.view), masked(signed, &a.view));
    // Ἡ ἐντὸς τῆς ὄψεως ὑπογραφὴ ἀφαιρεθεῖσα τὴν ἄδειαν ἀφαιρεῖ.
    let bare = sign_standing(sign(unsigned(), episode(1, 0, Claim::ReasonGuided, 1)), a);
    assert!(!eligible(&issuer, &bare, 4, BASE));
}

/// Πᾶν τὸ ὁρώμενον ὑπογεγραμμένον (RQ25 L2): ἐκτίμησις ἔγκυρος ἐν τῇ ὄψει,
/// ἀνυπόγραφος δέ, τὸν ἐπαληθεύοντα ἀρνεῖται· ὁ λόγος οὐδέποτε ὑπογράφεται.
#[test]
fn every_viewed_assessment_is_signed() {
    let (slots, _) = positive();
    let extra = record(10, 1, ISSUE, &[]);
    let base = insert(store_of(&slots[..4]), Slot::Assessment(extra));
    let stamps = stamped();
    for mode in [
        ViewMode::RawHoldings,
        ViewMode::SelectedEvidence,
        ViewMode::RawPlusClosure,
    ] {
        let a = issued(mode, &[0, 1, 2, 3, 10]);
        let store = insert(base, Slot::Standing(a));
        assert!(valid(&store, 10, 64));
        assert_eq!(
            defects(legitimacy(&store, &stamps, &a)),
            Vec::<usize>::new()
        );
        let all = sign_all(&store);
        assert!(verify(&store, &stamps, &all, 4, &a.view, BASE), "{mode:?}");
        let partial = sign_standing(sign_all(&store_of(&slots[..4])), a);
        assert!(eligible(&store, &partial, 4, BASE));
        assert!(!authenticated(&store, &partial, &a));
        assert!(
            !verify(&store, &stamps, &partial, 4, &a.view, BASE),
            "{mode:?}"
        );
    }
}
