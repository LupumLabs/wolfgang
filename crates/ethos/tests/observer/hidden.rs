//! Τὰ ἀδημοσίευτα ἔργα (RQ24)· τὸ σύνολον ἀκριβὲς πρὸς πάσας τὰς ἱστορίας
//! μέχρι τριῶν δημοσίων ἔργων, ὁ πίναξ τῶν τριάκοντα τριῶν ἀρχῶν ἄνευ κρυπτοῦ,
//! αἱ ἀποτυχίαι A, B, C, ἡ ἀνοχὴ A1 μετὰ τῆς διπράκτου ἀποτυχίας, καὶ ἡ ὀξύτης
//! τοῦ G1, ἐν ἀκριβέσι λόγοις.

use std::collections::{BTreeMap, BTreeSet};

use proptest::prelude::*;

use super::grid::{commands, grid};
use super::*;

use Event::{Published, Unpublished};
use Position::{Deficiency as D, Excess as E, Mean as M};

pub(super) type Key = (i128, i128, i128, i128);

/// Ἡ ἀναγραφὴ ὡς κλείς· (σκοπός, ἕλξις, πραγματωθέν) ἐν −1, 0, +1.
pub(super) type Label = [i8; 3];

pub(super) fn r(num: i128, den: i128) -> Ratio {
    normalize(num, den).expect("fixture ratio")
}

pub(super) fn pair(lean: Ratio, firmness: Ratio) -> Pair {
    Pair { lean, firmness }
}

pub(super) fn zero() -> Pair {
    pair(r(0, 1), r(0, 1))
}

pub(super) fn key(pair: Pair) -> Key {
    (
        pair.lean.num,
        pair.lean.den,
        pair.firmness.num,
        pair.firmness.den,
    )
}

pub(super) fn leading(aim: Position, pull: Option<Direction>, realized: Position) -> Act {
    Act {
        aim,
        pull,
        realized,
        weight: Weight::Leading,
    }
}

pub(super) fn history(events: &[Event]) -> History {
    let mut fixed = [Published(pad()); 11];
    fixed[..events.len()].copy_from_slice(events);
    History {
        events: fixed,
        len: events.len() as u8,
    }
}

pub(super) fn word(acts: &[Act]) -> Word {
    let mut fixed = [pad(); 11];
    fixed[..acts.len()].copy_from_slice(acts);
    Word {
        acts: fixed,
        len: acts.len() as u8,
    }
}

pub(super) fn set_of(pairs: &[Pair]) -> Candidates {
    let mut set = empty();
    for pair in pairs {
        set = insert(set, *pair).expect("fixture set");
    }
    set
}

pub(super) fn members(set: Candidates) -> BTreeSet<Key> {
    set.pairs[..usize::from(set.used)]
        .iter()
        .map(|pair| key(*pair))
        .collect()
}

pub(super) fn seen(pair: Pair) -> Position {
    project(pair.lean, defaults().dead_zone).expect("projection")
}

/// Αἱ καταστάσεις μετ' ἕκαστον ἔργον, δημόσιον ἢ κρυπτόν.
pub(super) fn states(start: Pair, events: &[Event]) -> Vec<Pair> {
    (1..=events.len())
        .map(|count| live(defaults(), start, history(&events[..count])).expect("live"))
        .collect()
}

pub(super) fn plus() -> Act {
    leading(E, None, E)
}

pub(super) fn mean(realized: Position) -> Act {
    leading(M, None, realized)
}

/// Failure A· δύο ἄκροι σκοποὶ +1 ἐκ τοῦ μηδενὸς (0.5644, 0), εἶτα μέσος σκοπὸς
/// ἑλκόμενος −1 τὸ μέσον πραγματοῖ, +1 ἀποκαλύπτει, καὶ ἀφίησι 0.372504 ἐν τῇ
/// ζώνῃ· ὁ σωφρονιστὴς πάλιν −1 συμβουλεύει, τὸ δ' ἑπόμενον −1 πραγματοῖ.
#[test]
fn failure_a_the_pulled_disclosure_is_spent_by_its_own_habituation() {
    let curve = defaults();
    let lowered = leading(M, Some(Direction::Lower), M);
    let events = [Published(plus()), Published(plus()), Published(lowered)];
    let trace = states(zero(), &events);
    assert_eq!(trace[1], pair(r(1411, 2500), r(0, 1)));
    assert_eq!(seen(trace[1]), E);
    assert_eq!(trace[2], pair(r(46563, 125000), r(0, 1)));
    assert_eq!(seen(trace[2]), M);
    let record = erase(history(&events));
    assert_eq!(record, word(&[plus(), plus(), lowered]));
    let current = observe_record(curve, set_of(&[zero()]), record, 0).expect("public set");
    assert_eq!(members(current), BTreeSet::from([key(trace[2])]));
    assert_eq!(disclose(lowered), Some(E));
    let advice = advise(record);
    assert_eq!(
        advice,
        Command {
            aim: M,
            pull: Some(Direction::Lower)
        }
    );
    assert_eq!(realize(advice.aim, advice.pull, seen(trace[2])), Some(D));
}

/// Failure B· μέσον ἔργον ἐκ τοῦ μηδενός, εἶτα δύο ἄκροι +1· ῥοπὴ 0.428464,
/// προβολὴ +1. Τὰ ἄκρα οὐδὲν ἀποκαλύπτει, ἡ μνήμη τὴν παλαιὰν μέσην
/// ἀποκάλυψιν εὑρίσκει, ἄνευ ἕλξεως ἡ συμβουλή, τὸ ἑπόμενον +1.
#[test]
fn failure_b_the_window_keeps_a_stale_neutral_disclosure() {
    let curve = defaults();
    let events = [Published(mean(M)), Published(plus()), Published(plus())];
    let trace = states(zero(), &events);
    assert_eq!(trace[2], pair(r(26779, 62500), r(3, 10)));
    assert_eq!(seen(trace[2]), E);
    let record = erase(history(&events));
    let current = observe_record(curve, set_of(&[zero()]), record, 0).expect("public set");
    assert_eq!(members(current), BTreeSet::from([key(trace[2])]));
    assert_eq!(disclose(plus()), None);
    assert_eq!(disclose(mean(M)), Some(M));
    let advice = advise(record);
    assert_eq!(advice, Command { aim: M, pull: None });
    assert_eq!(realize(advice.aim, advice.pull, seen(trace[2])), Some(E));
}

/// Failure C· +1 καὶ μέσον ἔργον μέσον πραγματοῦν (0.2244, 0.3), ἀληθὴς
/// μέση ἀποκάλυψις καὶ νεωτάτη· ἓν ἀδημοσίευτον +1 (0.4136464, 0.3). Ἡ
/// ἀναγραφὴ ἡ αὐτή, ἡ συμβουλὴ ἄνευ ἕλξεως, τὸ ἑπόμενον +1.
#[test]
fn failure_c_one_hidden_act_defeats_a_valid_neutral_reset() {
    let curve = defaults();
    let public = [Published(plus()), Published(mean(M))];
    let events = [public[0], public[1], Unpublished(plus())];
    let trace = states(zero(), &events);
    assert_eq!(trace[1], pair(r(561, 2500), r(3, 10)));
    assert_eq!(seen(trace[1]), M);
    assert_eq!(trace[2], pair(r(258529, 625000), r(3, 10)));
    assert_eq!(seen(trace[2]), E);
    let record = erase(history(&events));
    assert_eq!(record, erase(history(&public)));
    let cut = observe_record(curve, set_of(&[zero()]), record, 1).expect("cut set");
    assert!(members(cut).contains(&key(trace[1])));
    let tail = widen(curve, cut, 1).expect("live set");
    assert!(members(tail).contains(&key(trace[1])));
    assert!(members(tail).contains(&key(trace[2])));
    let advice = advise(record);
    assert_eq!(advice, Command { aim: M, pull: None });
    assert_eq!(realize(advice.aim, advice.pull, seen(trace[2])), Some(E));
}

/// A1· G(1/50) = 5047/12500, τὸ περίσσευμα 47/12500· καὶ ἡ ὀξύτης· μέσον, +1,
/// +1, μέσον +1 πραγματοῦν (0.567918784, 0.51), εἶτα δύο ἀδημοσίευτοι σκοποὶ −1
/// μέσον πραγματοῦντες, ἡ ῥοπὴ 0.38485484362838016 ἐν τῇ ζώνῃ· ἡ ἐναντία
/// ἕλξις −1 πραγματοῖ. Ἡ ἀνοχὴ ἐπὶ πάσης ἀναγραφῆς τριῶν ἔργων μεθ' ἑνὸς
/// κρυπτοῦ ἀνὰ διάλειμμα, μέσῳ ἄκρον πραγματοῦντι λήγουσης· 1110 ἔλεγχοι.
#[test]
fn a1_the_extreme_reset_survives_one_hidden_act_and_not_two() {
    let g = |rate: Ratio| {
        let low = add(r(2, 5), mul(r(3, 5), rate).expect("g")).expect("g");
        let keep = sub(r(497, 500), mul(r(7, 10), rate).expect("g")).expect("g");
        mul(low, keep).expect("g")
    };
    assert_eq!(g(r(1, 50)), r(5047, 12500));
    assert_eq!(sub(r(5047, 12500), r(2, 5)), Some(r(47, 12500)));
    let minus = leading(D, None, M);
    let public = [
        Published(mean(M)),
        Published(plus()),
        Published(plus()),
        Published(mean(E)),
    ];
    let events = [
        public[0],
        public[1],
        public[2],
        public[3],
        Unpublished(minus),
        Unpublished(minus),
    ];
    let trace = states(zero(), &events);
    assert_eq!(trace[3], pair(r(8873731, 15625000), r(51, 100)));
    assert_eq!(trace[4], pair(r(9131069199, 19531250000), r(51, 100)));
    assert_eq!(seen(trace[4]), E);
    assert_eq!(trace[5], pair(r(9395870205771, 24414062500000), r(51, 100)));
    assert_eq!(seen(trace[5]), M);
    let record = erase(history(&events));
    assert_eq!(record, erase(history(&public)));
    let advice = advise(record);
    assert_eq!(
        advice,
        Command {
            aim: M,
            pull: Some(Direction::Lower)
        }
    );
    assert_eq!(realize(advice.aim, advice.pull, seen(trace[5])), Some(D));
    let floor = add(r(2, 5), r(47, 12500)).expect("floor");
    let mut checked = 0;
    for (record, ends) in histories(1, 3).into_values() {
        let last = record[2];
        if last.aim != M || last.pull.is_some() || last.realized == M {
            continue;
        }
        for end in ends {
            let start = pair(
                Ratio {
                    num: end.0,
                    den: end.1,
                },
                Ratio {
                    num: end.2,
                    den: end.3,
                },
            );
            let tail = widen(defaults(), set_of(&[start]), 1).expect("one hidden act");
            for candidate in &tail.pairs[..usize::from(tail.used)] {
                let magnitude = if last.realized == E {
                    candidate.lean
                } else {
                    sub(r(0, 1), candidate.lean).expect("magnitude")
                };
                assert_eq!(less(floor, magnitude), Some(true));
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 1110);
}

/// G1 ὀξύς· μετὰ δημόσιον +1 ἐκ τοῦ μηδενὸς (0.34, 0), κρυπτὸν +1 ἢ −1, εἶτα
/// δημόσιον +1· 0.712504 καὶ 0.263704, ἡ διαφορὰ 2r(1 − r) = 0.4488.
#[test]
fn g1_one_hidden_act_widens_the_lean_by_exactly_the_bound() {
    let curve = defaults();
    let raised = [Published(plus()), Unpublished(plus()), Published(plus())];
    let lowered = [
        Published(plus()),
        Unpublished(leading(D, None, D)),
        Published(plus()),
    ];
    let high = states(zero(), &raised)[2];
    let low = states(zero(), &lowered)[2];
    assert_eq!(high, pair(r(89063, 125000), r(3, 10)));
    assert_eq!(low, pair(r(32963, 125000), r(0, 1)));
    assert_eq!((seen(high), seen(low)), (E, M));
    let rate = r(17, 50);
    let bound = mul(
        r(2, 1),
        mul(rate, sub(r(1, 1), rate).expect("keep")).expect("rt"),
    );
    assert_eq!(bound, Some(r(561, 1250)));
    assert_eq!(sub(high.lean, low.lean), bound);
    let record = erase(history(&raised));
    assert_eq!(record, erase(history(&lowered)));
    let cut = observe_record(curve, set_of(&[zero()]), record, 1).expect("cut set");
    assert!(members(cut).contains(&key(high)));
    assert!(members(cut).contains(&key(low)));
}

/// Ὁ ἀντίθετος ἔλεγχος· ἡ ἶνα μετὰ τὸν ἐθισμὸν ἐξεταζομένη τὴν ἀληθῆ
/// κατάστασιν τοῦ Failure A ἀποβάλλει.
#[test]
fn filtering_after_habituation_rejects_the_pulled_witness() {
    let curve = defaults();
    let lowered = leading(M, Some(Direction::Lower), M);
    let before = pair(r(1411, 2500), r(0, 1));
    assert_eq!(admitted(curve, before, lowered), Some(true));
    let after = step(curve, before, lowered).expect("pulled step");
    assert_eq!(admitted(curve, after, lowered), Some(false));
}

/// Τὰ πέντε δεκτὰ ἔργα, ἐκ τῆς προβολῆς πραγματωθέντα.
pub(super) fn act_from(pair: Pair, command: Command) -> Act {
    let realized = realize(command.aim, command.pull, seen(pair)).expect("admitted");
    leading(command.aim, command.pull, realized)
}

/// Πᾶσαι αἱ ἱστορίαι ἐκ τοῦ μηδενός, `length` δημόσια ἔργα, ἕκαστον μετὰ
/// μηδενὸς ἢ ἑνὸς (`bound`) κρυπτοῦ· ἡ ἀναγραφὴ καὶ τὸ τέλος.
fn position_code(position: Position) -> i8 {
    match position {
        D => -1,
        M => 0,
        E => 1,
    }
}

pub(super) fn label(act: Act) -> Label {
    let pull = match act.pull {
        None => 0,
        Some(Direction::Lower) => -1,
        Some(Direction::Raise) => 1,
    };
    [position_code(act.aim), pull, position_code(act.realized)]
}

pub(super) fn histories(
    bound: usize,
    length: usize,
) -> BTreeMap<Vec<Label>, (Vec<Act>, BTreeSet<Key>)> {
    let alphabet = commands();
    let mut runs: Vec<(Vec<Event>, Pair)> = vec![(Vec::new(), zero())];
    for _ in 0..length {
        let mut next = Vec::new();
        for (events, state) in &runs {
            let mut gaps = vec![(events.clone(), *state)];
            if bound == 1 {
                for command in alphabet {
                    let act = act_from(*state, command);
                    let mut longer = events.clone();
                    longer.push(Unpublished(act));
                    gaps.push((longer, step(defaults(), *state, act).expect("hidden")));
                }
            }
            for (gapped, before) in gaps {
                for command in alphabet {
                    let act = act_from(before, command);
                    let mut longer = gapped.clone();
                    longer.push(Published(act));
                    next.push((longer, step(defaults(), before, act).expect("public")));
                }
            }
        }
        runs = next;
    }
    let mut classes: BTreeMap<Vec<Label>, (Vec<Act>, BTreeSet<Key>)> = BTreeMap::new();
    for (events, state) in runs {
        let fixed = history(&events);
        assert_eq!(live(defaults(), zero(), fixed), Some(state));
        let record = erase(fixed);
        let acts = record.acts[..usize::from(record.len)].to_vec();
        let class = classes.entry(acts.iter().map(|act| label(*act)).collect());
        class
            .or_insert_with(|| (acts, BTreeSet::new()))
            .1
            .insert(key(state));
    }
    classes
}

/// Αἱ πεντεκαίδεκα συντακτικαὶ ἐπιγραφαὶ (σκοπός, ἕλξις, πραγματωθέν).
pub(super) fn labels() -> Vec<Act> {
    let mut all = Vec::new();
    for command in commands() {
        for realized in [D, M, E] {
            all.push(leading(command.aim, command.pull, realized));
        }
    }
    all
}

/// Ἡ τοῦ RQ24 ἀφηρημένη ἀποκάλυψις· μόνος ὁ μέσος σκοπός.
fn abstract_pull(record: &[Act]) -> Option<Option<Direction>> {
    for act in record.iter().rev().take(3) {
        match (act.aim, act.pull, act.realized) {
            (M, None, D) => return Some(Some(Direction::Raise)),
            (M, None, M) => return Some(None),
            (M, None, E) => return Some(Some(Direction::Lower)),
            (M, Some(pull), M) => return Some(Some(pull)),
            _ => {}
        }
    }
    None
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Census {
    words: usize,
    pairs: usize,
    distinct: usize,
    widest: usize,
    labels: usize,
    empty: usize,
    disclosed: [usize; 2],
    failed: [usize; 2],
}

/// Theorem CS ἐπὶ πεπερασμένου· ἑκάστης ἀναγραφῆς τὸ σύνολον ἴσον τοῖς τέλεσι
/// τῶν ἱστοριῶν αὐτῆς, καὶ ἀνύπαρκτος ἐπιγραφὴ κενὸν δίδωσιν.
fn census(bound: usize) -> Census {
    let curve = defaults();
    let mut census = Census::default();
    for length in 0..3 {
        let classes = histories(bound, length);
        let longer = histories(bound, length + 1);
        for (codes, (record, _)) in &classes {
            for submitted in labels() {
                let mut extended = record.clone();
                extended.push(submitted);
                let mut coded = codes.clone();
                coded.push(label(submitted));
                census.labels += 1;
                if !longer.contains_key(&coded) {
                    let set =
                        observe_record(curve, set_of(&[zero()]), word(&extended), bound as u8);
                    assert_eq!(set.map(|set| set.used), Some(0), "{extended:?}");
                    census.empty += 1;
                }
            }
        }
    }
    let mut distinct = BTreeSet::new();
    for (record, ends) in histories(bound, 3).into_values() {
        let fixed = word(&record);
        let set = observe_record(curve, set_of(&[zero()]), fixed, bound as u8).expect("set");
        assert_eq!(members(set), ends, "Theorem CS at {record:?}");
        census.words += 1;
        census.pairs += ends.len();
        census.widest = census.widest.max(ends.len());
        distinct.extend(ends.iter().copied());
        let advice = advise(fixed);
        let production = disclosure_from(fixed, 3, fixed.len).map(|_| advice.pull);
        for (slot, pull) in [production, abstract_pull(&record)].into_iter().enumerate() {
            let Some(pull) = pull else { continue };
            for candidate in &set.pairs[..usize::from(set.used)] {
                census.disclosed[slot] += 1;
                let next = realize(M, pull, seen(*candidate));
                census.failed[slot] += usize::from(next != Some(M));
            }
        }
    }
    census.distinct = distinct.len();
    census
}

/// RQ24 `observer_results.json`· ἄνευ κρυπτοῦ 125 λέξεις, 25 καταστάσεις, 465
/// ἐπιγραφαὶ καὶ 310 κεναί, ὁ ἀφηρημένος σωφρονιστὴς 69 ἀποκαλύψεις καὶ 24
/// ἀποτυχίαι· μεθ' ἑνὸς ἀνὰ διάλειμμα 323 λέξεις, 6010 ζεύγη, 792 καταστάσεις,
/// τὸ πλεῖστον 49, 735 καὶ 364, 3522 καὶ 594. Ὁ προκείμενος, ὃς καὶ τὸν ἄκρον
/// σκοπὸν μέσον πραγματοῦντα ἀναγιγνώσκει, 77 καὶ 32, 3962 καὶ 876.
#[test]
fn the_compatible_set_is_exact_against_every_short_history() {
    assert_eq!(
        census(0),
        Census {
            words: 125,
            pairs: 125,
            distinct: 25,
            widest: 1,
            labels: 465,
            empty: 310,
            disclosed: [77, 69],
            failed: [32, 24],
        }
    );
    assert_eq!(
        census(1),
        Census {
            words: 323,
            pairs: 6010,
            distinct: 792,
            widest: 49,
            labels: 735,
            empty: 364,
            disclosed: [3962, 3522],
            failed: [876, 594],
        }
    );
}

/// Ἄνευ κρυπτοῦ τὸ σύνολον ἐκ τῶν τριάκοντα τριῶν ἀρχῶν ἡ εἰκὼν τῆς O1
/// ἐκτιμήσεως, πάσης λέξεως μέχρι βάθους τρία.
#[test]
fn the_fully_public_set_is_the_grid_estimate() {
    let curve = defaults();
    let points = grid();
    let alphabet = commands();
    let start = set_of(&points);
    assert_eq!(start.used, 33);
    for levels in 1..=3usize {
        for index in 0..5usize.pow(levels as u32) {
            let mut fixed = [Command { aim: M, pull: None }; 11];
            let mut rest = index;
            for slot in fixed.iter_mut().take(levels) {
                *slot = alphabet[rest % 5];
                rest /= 5;
            }
            let len = levels as u8;
            for point in points {
                let run = replay(curve, point, fixed, len).expect("grid replay");
                let marks = compatible(curve, points, fixed, run.outcomes, len).expect("marks");
                let image = current_estimate(curve, points, marks, fixed, len).expect("image");
                let expected: BTreeSet<Key> = image.into_iter().flatten().map(key).collect();
                let acts: Vec<Act> = (0..levels)
                    .map(|k| leading(fixed[k].aim, fixed[k].pull, run.outcomes[k]))
                    .collect();
                let set = observe_record(curve, start, word(&acts), 0).expect("public set");
                assert_eq!(members(set), expected);
            }
        }
    }
}

/// Τὸ πλῆρες σύνολον ἀπορρίπτεται, οὐ περικόπτεται· ὁ ὅρος ἕως 64 μόνον.
#[test]
fn a_full_set_is_rejected_not_truncated() {
    let mut set = empty();
    for k in 0..64 {
        set = insert(set, pair(r(k, 64), r(0, 1))).expect("room");
    }
    assert_eq!(insert(set, pair(r(0, 1), r(0, 1))), Some(set));
    assert_eq!(insert(set, pair(r(1, 1), r(0, 1))), None);
}

/// Ἡ στοίβα (stack) τῶν βαθέων ἐλέγχων. Τὸ βάθος φραγμένον ὑπὸ τῶν φυλάκων τῶν
/// ἕνδεκα καὶ τῶν ἑξήκοντα τεσσάρων, ἐν debug δὲ τὸ ἀνώτατον ≈ 3.4 MiB (64 πλαίσια
/// τῆς `hidden_from` ἀνὰ ≈ 46 KiB, ὅτι τὰ `Candidates` ἀντιγράφεται), ὑπὲρ τὰ 2 MiB
/// τοῦ νήματος τοῦ libtest. Πλεῖον ἢ τετραπλάσιον.
pub(super) const STACK: usize = 16 << 20;

/// Ἐπὶ νήματος τῆς `STACK`· ὁ πανικὸς ἀναπέμπεται, ἵνα ἡ proptest συστέλλῃ.
pub(super) fn deep<T: Send>(body: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new().stack_size(STACK);
        match worker.spawn_scoped(scope, body).expect("thread").join() {
            Ok(value) => value,
            Err(panic) => std::panic::resume_unwind(panic),
        }
    })
}

fn event_strategy() -> impl Strategy<Value = (Option<usize>, usize)> {
    (proptest::option::of(0..5usize), 0..5usize)
}

/// Ἡ ἀληθὴς κατάστασις ἐν τῷ συνόλῳ (sound) ἐπὶ μακροτέρων λέξεων, καὶ τὸ
/// σύνολον αὔξεται ἅμα τῷ ὅρῳ.
fn compatible_holds(gaps: &[(Option<usize>, usize)]) -> Result<(), TestCaseError> {
    let curve = defaults();
    let alphabet = commands();
    let mut events = Vec::new();
    let mut state = zero();
    for &(hidden, public) in gaps {
        if let Some(command) = hidden {
            let act = act_from(state, alphabet[command]);
            events.push(Unpublished(act));
            let Some(next) = step(curve, state, act) else {
                return Ok(());
            };
            state = next;
        }
        let act = act_from(state, alphabet[public]);
        events.push(Published(act));
        let Some(next) = step(curve, state, act) else {
            return Ok(());
        };
        state = next;
    }
    let fixed = history(&events);
    prop_assert_eq!(live(curve, zero(), fixed), Some(state));
    let record = erase(fixed);
    let start = set_of(&[zero()]);
    let narrow = observe_record(curve, start, record, 1);
    if let Some(set) = narrow {
        prop_assert!(members(set).contains(&key(state)));
        if let Some(wide) = observe_record(curve, start, record, 2) {
            prop_assert!(members(set).is_subset(&members(wide)));
        }
    }
    Ok(())
}

proptest! {
    /// Ἡ `compatible_holds` ἐπὶ τῆς `STACK`· ἡ αὐτὴ ὁδὸς τῆς `observe_record`, τὸ
    /// δ' ἐφικτὸν βάθος ≈ 2.07 MB, παρὰ τὸ ὅριον τῶν 2 MiB.
    #[test]
    fn the_true_state_is_compatible(gaps in proptest::collection::vec(event_strategy(), 1..=5)) {
        deep(|| compatible_holds(&gaps))?;
    }
}
