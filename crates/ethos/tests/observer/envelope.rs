//! Τὸ ἀνεπιτάκτως ὑγιὲς περίβλημα (RQ41)· πᾶν μέλος τῶν ἀκριβῶν συνόλων μέχρι
//! τριῶν δημοσίων ἔργων ἐντὸς αὐτοῦ, αἱ μοναδικαὶ προβολαὶ ἐπὶ τῇ τομῇ αἱ τοῦ
//! μέσου ἀνέλκτου, αἱ τιμαὶ τῶν ἀποτυχιῶν, καὶ ἡ ἀπουσία ὅρου ἔνθα τὸ ἀκριβὲς
//! σύνολον ἄλυτον.

use std::collections::BTreeSet;

use proptest::prelude::*;

use super::grid::commands;
use super::hidden::{
    Key, act_from, deep, histories, key, leading, mean, members, pair, plus, r, seen, set_of, word,
    zero,
};
use super::*;

use Position::{Deficiency as D, Excess as E, Mean as M};

fn marks(deficiency: bool, mean: bool, excess: bool) -> Projections {
    Projections {
        deficiency,
        mean,
        excess,
    }
}

fn marked(seen: Projections, position: Position) -> bool {
    match position {
        D => seen.deficiency,
        M => seen.mean,
        E => seen.excess,
    }
}

fn unkey(key: Key) -> Pair {
    pair(
        Ratio {
            num: key.0,
            den: key.1,
        },
        Ratio {
            num: key.2,
            den: key.3,
        },
    )
}

/// Ἡ οὐρὰ ἑνὸς κρυπτοῦ, ἀνεξαρτήτως τῆς `widen`.
fn trailing(ends: &BTreeSet<Key>) -> BTreeSet<Key> {
    let mut live = ends.clone();
    for end in ends {
        let state = unkey(*end);
        for command in commands() {
            let act = act_from(state, command);
            live.insert(key(step(defaults(), state, act).expect("hidden")));
        }
    }
    live
}

fn within(value: Ratio, low: Ratio, high: Ratio) -> bool {
    less(value, low) == Some(false) && less(high, value) == Some(false)
}

/// Τὰ τῆς ῥοπῆς ὅρια κατὰ τὴν ἐσχάτην κατηγορίαν (RQ41 §6.6)· U = 1 − ἔδαφος,
/// A(U) = 49/125 − 16U/125.
fn lean_bounds(category: Category, unfirmness: Ratio) -> (Ratio, Ratio) {
    let slack = sub(r(49, 125), mul(r(16, 125), unfirmness).expect("A")).expect("A");
    match category {
        Category::Disclosed(D) => (r(-1, 1), r(-103, 250)),
        Category::Disclosed(M) => (r(-49, 125), r(49, 125)),
        Category::Disclosed(E) => (r(103, 250), r(1, 1)),
        Category::Corrected(Direction::Raise) => (r(-49, 50), sub(r(0, 1), slack).expect("−A")),
        Category::Corrected(Direction::Lower) => (slack, r(49, 50)),
        Category::Shifted(Direction::Raise) => (r(-93, 250), r(1, 1)),
        Category::Shifted(Direction::Lower) => (r(-1, 1), r(93, 250)),
    }
}

fn envelope_of(record: &[Act]) -> Envelope {
    unrestricted(defaults(), set_of(&[zero()]), word(record)).expect("envelope")
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Containment {
    records: usize,
    boundary: usize,
    live: usize,
}

/// `conditional_within_unrestricted` ἐπὶ πεπερασμένου· ἑκάστης ἀναγραφῆς μήκους
/// `length` μεθ' ἑνὸς κρυπτοῦ ἀνὰ διάλειμμα πᾶν τέλος καὶ πᾶν ζῶν μέλος ἐν ταῖς
/// προβολαῖς, ὑπὲρ τὸ ἔδαφος, καὶ ἐντὸς τῶν ὁρίων τῆς ῥοπῆς.
fn containment(length: usize) -> Containment {
    let mut census = Containment::default();
    for (record, ends) in histories(1, length).into_values() {
        let envelope = envelope_of(&record);
        let unfirmness = sub(r(1, 1), envelope.firmness_floor).expect("U");
        let bounds = lean_bounds(
            category(*record.last().expect("public act")).expect("valid"),
            unfirmness,
        );
        for end in &ends {
            let state = unkey(*end);
            assert!(marked(envelope.boundary, seen(state)), "{record:?}");
            assert_eq!(less(state.firmness, envelope.firmness_floor), Some(false));
            assert!(
                within(state.lean, bounds.0, bounds.1),
                "{record:?} {state:?}"
            );
        }
        let live = trailing(&ends);
        for end in &live {
            let state = unkey(*end);
            assert!(marked(envelope.live, seen(state)), "{record:?}");
            assert_eq!(less(state.firmness, envelope.firmness_floor), Some(false));
        }
        census.records += 1;
        census.boundary += ends.len();
        census.live += live.len();
    }
    census
}

#[test]
fn every_short_exact_member_lies_in_the_envelope() {
    assert_eq!(
        [containment(1), containment(2), containment(3)],
        [
            Containment {
                records: 5,
                boundary: 20,
                live: 71,
            },
            Containment {
                records: 43,
                boundary: 355,
                live: 1202,
            },
            Containment {
                records: 323,
                boundary: 6010,
                live: 20321,
            },
        ]
    );
}

/// Αἱ μοναδικαὶ προβολαὶ τοῦ περιβλήματος ἐπὶ τῇ τομῇ· 79 ἀναγραφαί, αἱ τοῦ
/// μέσου ἀνέλκτου ἐσχάτου, ὅσαι καὶ τοῦ φυτοῦ τῶν 93 καταστάσεων (μόνον ἐν Lean)·
/// τὸ ἀκριβὲς 123. Ἐν τῷ ζῶντι οὐδεμία μοναδική.
#[test]
fn the_singleton_boundaries_are_the_unpulled_mean_records() {
    let mut envelope_singletons = 0;
    let mut exact_singletons = 0;
    let mut live_singletons = 0;
    for (record, ends) in histories(1, 3).into_values() {
        let envelope = envelope_of(&record);
        let last = record.last().expect("public act");
        let unpulled_mean = last.aim == M && last.pull.is_none();
        let cells: Vec<Position> = ends.iter().map(|end| seen(unkey(*end))).collect();
        let exact = marks(cells.contains(&D), cells.contains(&M), cells.contains(&E));
        if let Some(position) = singleton(envelope.boundary) {
            assert!(unpulled_mean, "{record:?}");
            assert_eq!(singleton(exact), Some(position));
            envelope_singletons += 1;
        } else {
            assert!(!unpulled_mean, "{record:?}");
        }
        exact_singletons += usize::from(singleton(exact).is_some());
        live_singletons += usize::from(singleton(envelope.live).is_some());
    }
    assert_eq!(
        (envelope_singletons, exact_singletons, live_singletons),
        (79, 123, 0)
    );
}

fn lowered() -> Act {
    leading(M, Some(Direction::Lower), M)
}

fn exact_lean(record: &[Act]) -> Ratio {
    let set = observe_record(defaults(), set_of(&[zero()]), word(record), 0).expect("public set");
    assert_eq!(set.used, 1);
    set.pairs[0].lean
}

/// Αἱ ἀποτυχίαι A, B, δύο μέσοι, καὶ ἡ δημοσία ἀναγραφὴ τοῦ R14.
#[test]
fn the_fixtures_have_the_reported_envelopes() {
    let a = [plus(), plus(), lowered()];
    let envelope = envelope_of(&a);
    assert_eq!(envelope.boundary, marks(false, true, true));
    assert_eq!(envelope.live, marks(true, true, true));
    assert_eq!((envelope.likes, envelope.firmness_floor), (0, r(0, 1)));
    assert_eq!(
        lean_bounds(category(lowered()).expect("valid"), r(1, 1)),
        (r(33, 125), r(49, 50))
    );
    assert!(within(exact_lean(&a), r(33, 125), r(49, 50)));
    let b = [mean(M), plus(), plus()];
    let envelope = envelope_of(&b);
    assert_eq!(envelope.boundary, marks(false, true, true));
    assert_eq!((envelope.likes, envelope.firmness_floor), (1, r(3, 10)));
    assert!(within(exact_lean(&b), r(-93, 250), r(1, 1)));
    let means = envelope_of(&[mean(M), mean(M)]);
    assert_eq!(means.boundary, marks(false, true, false));
    assert_eq!((means.likes, means.firmness_floor), (2, r(51, 100)));
    let corrections = [
        plus(),
        plus(),
        plus(),
        lowered(),
        lowered(),
        lowered(),
        lowered(),
    ];
    let envelope = envelope_of(&corrections);
    assert_eq!(envelope.boundary, marks(false, true, true));
    assert_eq!((envelope.likes, envelope.firmness_floor), (0, r(0, 1)));
    let empty_record = envelope_of(&[]);
    assert_eq!(empty_record.boundary, marks(false, true, false));
    assert_eq!(empty_record.live, marks(true, true, true));
}

/// Ἕνδεκα ἄκροι σκοποὶ +1 ἄνευ κρυπτοῦ· τὸ ἀκριβὲς ὑπερχειλίζει (`CapReached`), τὸ
/// δὲ περίβλημα {0, +1}.
#[test]
fn eleven_extreme_aims_cap_the_exact_set_but_not_the_envelope() {
    let record = [plus(); 11];
    assert_eq!(
        advise_current(defaults(), set_of(&[zero()]), word(&record), 0),
        Counsel::CapReached
    );
    let envelope = envelope_of(&record);
    assert_eq!(envelope.boundary, marks(false, true, true));
    assert_eq!(envelope.live, marks(true, true, true));
    assert_eq!((envelope.likes, envelope.firmness_floor), (0, r(0, 1)));
}

/// Ἀδύνατον ἔργον κενοῖ, καὶ τὸ κενὸν μένει· συνεργὸς ἢ ἕλξις ἐπ' ἄκρῳ οὐδεμία
/// κατηγορία.
#[test]
fn an_invalid_category_is_the_absorbing_empty_sink() {
    let impossible = leading(E, None, D);
    assert_eq!(category(impossible), None);
    assert_eq!(category(unpulled(M, Weight::Support)), None);
    assert_eq!(category(leading(E, Some(Direction::Lower), E)), None);
    for record in [vec![impossible], vec![plus(), impossible, mean(M)]] {
        let envelope = envelope_of(&record);
        assert_eq!(envelope.boundary, unmarked());
        assert_eq!(envelope.live, unmarked());
    }
    let nothing = unrestricted(defaults(), empty(), word(&[plus()])).expect("envelope");
    assert_eq!((nothing.boundary, nothing.live), (unmarked(), unmarked()));
}

/// Ἑπτὰ αἱ κατηγορίαι, καὶ ἑκάστη ἐξ ὧν προβολῶν ἡ `realize` αὐτὴν δίδωσιν·
/// χίλια (0, +1) {+1} μένει.
#[test]
fn seven_categories_and_a_thousand_disclosures_stay_put() {
    let mut found = BTreeSet::new();
    for command in [
        Command { aim: D, pull: None },
        Command { aim: M, pull: None },
        Command { aim: E, pull: None },
        Command {
            aim: M,
            pull: Some(Direction::Lower),
        },
        Command {
            aim: M,
            pull: Some(Direction::Raise),
        },
    ] {
        for realized in [D, M, E] {
            let act = leading(command.aim, command.pull, realized);
            let reachable = [D, M, E]
                .into_iter()
                .any(|cell| realize(command.aim, command.pull, cell) == Some(realized));
            assert_eq!(category(act).is_some(), reachable, "{act:?}");
            if let Some(kind) = category(act) {
                found.insert(format!("{kind:?}"));
            }
        }
    }
    assert_eq!(found.len(), 7);
    let mut state = marks(false, false, true);
    for _ in 0..1000 {
        state = unrestricted_step(state, Some(Category::Disclosed(E)));
    }
    assert_eq!(state, marks(false, false, true));
    let disclosed = envelope_of(&[mean(E); 11]);
    assert_eq!(disclosed.boundary, marks(false, false, true));
    assert_eq!(disclosed.likes, 11);
    assert_eq!(
        disclosed.firmness_floor,
        r(100_000_000_000 - 1_977_326_743, 100_000_000_000)
    );
}

/// Ἡ ἐκ τῆς ἐντολῆς πρᾶξις, `None` ἐπὶ ὑπερχειλίσεως τῆς προβολῆς.
fn checked_act(state: Pair, command: Command) -> Option<Act> {
    let cell = project(state.lean, defaults().dead_zone)?;
    let realized = realize(command.aim, command.pull, cell)?;
    Some(leading(command.aim, command.pull, realized))
}

fn event_strategy() -> impl Strategy<Value = (Option<usize>, usize)> {
    (proptest::option::of(0..5usize), 0..5usize)
}

/// Ἡ ἀληθὴς πορεία ἐκ τῶν διαλειμμάτων, ἡ ἀναγραφὴ καὶ τὸ τέλος· `None` ἐπὶ
/// ὑπερχειλίσεως.
fn realized(gaps: &[(Option<usize>, usize)]) -> Option<(Vec<Act>, Pair)> {
    let curve = defaults();
    let alphabet = commands();
    let mut state = zero();
    let mut record = Vec::new();
    for &(hidden, public) in gaps {
        if let Some(command) = hidden {
            let act = checked_act(state, alphabet[command])?;
            state = step(curve, state, act)?;
        }
        let act = checked_act(state, alphabet[public])?;
        record.push(act);
        state = step(curve, state, act)?;
    }
    Some((record, state))
}

/// Οὐδέποτε `None` ἐντὸς ἕνδεκα ἔργων, καὶ τὸ ἀκριβὲς σύνολον, ὅταν ὑπάρχῃ, ἐντός.
fn envelope_holds(record: &[Act], state: Pair) -> Result<(), TestCaseError> {
    let curve = defaults();
    let start = set_of(&[zero()]);
    let envelope = unrestricted(curve, start, word(record));
    prop_assert!(envelope.is_some());
    let envelope = envelope.expect("envelope");
    if let Some(cell) = project(state.lean, curve.dead_zone) {
        prop_assert!(marked(envelope.boundary, cell));
    }
    prop_assert_ne!(less(state.firmness, envelope.firmness_floor), Some(true));
    if let Some(set) = observe_record(curve, start, word(record), 1) {
        for end in members(set) {
            let member = unkey(end);
            if let Some(cell) = project(member.lean, curve.dead_zone) {
                prop_assert!(marked(envelope.boundary, cell));
            }
            prop_assert_ne!(less(member.firmness, envelope.firmness_floor), Some(true));
        }
    }
    if let Some(set) = live_estimate(curve, start, word(record), 1) {
        for end in members(set) {
            if let Some(cell) = project(unkey(end).lean, curve.dead_zone) {
                prop_assert!(marked(envelope.live, cell));
            }
        }
    }
    Ok(())
}

/// Ἡ βραχυτάτη ἀναγραφὴ ἡ τὸ νῆμα τῶν 2 MiB ὑπερχειλίζουσα (≈ 2.11 MB ἐν debug)·
/// ἓξ δημόσια καὶ δύο κρυπτά, ἡ τομὴ τῶν 18 εὐρυνθεῖσα εἰς 63, ὥστε ἡ `observe_from`
/// 64 πλαίσια ἀνὰ ≈ 25 KiB καὶ ἡ `contains_from` 63.
#[test]
fn the_shortest_overflowing_record_holds_on_the_deep_stack() {
    let gaps = [
        (None, 0),
        (None, 3),
        (Some(3), 0),
        (Some(3), 0),
        (None, 0),
        (None, 0),
    ];
    let (record, state) = realized(&gaps).expect("realized");
    deep(|| {
        let boundary = observe_record(defaults(), set_of(&[zero()]), word(&record), 1);
        assert_eq!(boundary.map(|set| set.used), Some(63));
        envelope_holds(&record, state)
    })
    .expect("the envelope holds");
}

proptest! {
    /// Ἡ `envelope_holds` διὰ τῆς `deep`.
    #[test]
    fn the_envelope_never_fails_and_holds_the_exact_sets(
        gaps in proptest::collection::vec(event_strategy(), 1..=11)
    ) {
        if let Some((record, state)) = realized(&gaps) {
            deep(|| envelope_holds(&record, state))?;
        }
    }
}
