//! Τὸ ζῶν διάλειμμα (RQ38)· ἡ ζῶσα ἐκτίμησις ἀκριβὴς πρὸς πάσας τὰς ἱστορίας
//! μέχρι δύο δημοσίων ἔργων μεθ' ἑνὸς κρυπτοῦ ἀνὰ διάλειμμα καὶ ἐν τῇ οὐρᾷ, ὁ
//! σωφρονιστὴς ὁ ταύτην ἀναγιγνώσκων ἐν ταῖς τέσσαρσι καταστάσεσι, καὶ τὸ R14
//! ἐπὶ τρεῖς κύκλους.

use std::collections::BTreeSet;

use super::grid::commands;
use super::hidden::{
    Key, act_from, histories, history, key, label, labels, leading, mean, members, pair, plus, r,
    seen, set_of, states, word, zero,
};
use super::*;

use Event::{Published, Unpublished};
use Position::{Deficiency as D, Excess as E, Mean as M};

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

/// Ἡ οὐρὰ κατ' ἀπαρίθμησιν· ἕκαστον τέλος, εἶτα μηδὲν ἢ ἓν δεκτὸν κρυπτὸν ἐκ τῶν
/// πέντε ἐντολῶν, ἀνεξαρτήτως τῆς `widen`.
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

#[derive(Debug, Default, PartialEq, Eq)]
struct LiveCensus {
    words: usize,
    pairs: usize,
    widest: usize,
    certified: usize,
    abstained: usize,
    empty: usize,
    extreme: usize,
}

/// `live_set_exact` καὶ R12 ἐπὶ πεπερασμένου· ἑκάστης ἀναγραφῆς μέχρι δύο ἔργων ἡ
/// ζῶσα ἐκτίμησις ἴση τοῖς τέλεσι τῶν ἱστοριῶν αὐτῆς μετὰ τῆς οὐρᾶς· ἡ συμβουλὴ
/// βεβαία ὅταν μία ἡ προβολή, καὶ τότε ἡ μόνη ἕλξις ἡ πᾶν μέλος εἰς τὸ μέσον ἄγουσα·
/// ἄλλως οὐδεμία τοιαύτη. Μετὰ μέσου ἀνέλκτου ἄκρον ἀποκαλύπτοντος πᾶν μέλος
/// τὴν ἄκραν προβολὴν φυλάττει (A1)· ἀνύπαρκτος ἐπιγραφὴ κενὸν δίδωσιν. 49
/// ἀναγραφαί, 1277 ζεύγη, τὸ πλεῖστον 49 (ἐντὸς τῶν 64), 8 βέβαιαι καὶ 41
/// ἐποχαί, 42 κεναί, 6 ἄκραι ἀποκαλύψεις.
fn live_census() -> LiveCensus {
    let curve = defaults();
    let start = set_of(&[zero()]);
    let mut census = LiveCensus::default();
    let pulls = [None, Some(Direction::Lower), Some(Direction::Raise)];
    for length in 0..=2 {
        for (record, ends) in histories(1, length).into_values() {
            let fixed = word(&record);
            let expected = trailing(&ends);
            let current = live_estimate(curve, start, fixed, 1).expect("live set");
            assert_eq!(members(current), expected, "live set at {record:?}");
            census.words += 1;
            census.pairs += expected.len();
            census.widest = census.widest.max(expected.len());
            let found: Vec<Position> = [D, M, E]
                .into_iter()
                .filter(|position| expected.iter().any(|end| seen(unkey(*end)) == *position))
                .collect();
            let robust: Vec<Option<Direction>> = pulls
                .into_iter()
                .filter(|pull| {
                    expected
                        .iter()
                        .all(|end| realize(M, *pull, seen(unkey(*end))) == Some(M))
                })
                .collect();
            match advise_current(curve, start, fixed, 1) {
                Counsel::Certified(command) => {
                    assert_eq!(found.len(), 1, "{record:?}");
                    assert_eq!(command.aim, M);
                    assert_eq!(robust, vec![command.pull], "{record:?}");
                    census.certified += 1;
                }
                Counsel::Abstain => {
                    assert!(found.len() > 1, "{record:?}");
                    assert!(robust.is_empty(), "{record:?}");
                    census.abstained += 1;
                }
                other => panic!("{other:?} at {record:?}"),
            }
            if let Some(last) = record.last()
                && last.aim == M
                && last.pull.is_none()
                && last.realized != M
            {
                assert_eq!(found, vec![last.realized], "A1 at {record:?}");
                census.extreme += 1;
            }
        }
    }
    for length in 0..2 {
        let classes = histories(1, length);
        let longer = histories(1, length + 1);
        for (codes, (record, _)) in &classes {
            for submitted in labels() {
                let mut coded = codes.clone();
                coded.push(label(submitted));
                if longer.contains_key(&coded) {
                    continue;
                }
                let mut extended = record.clone();
                extended.push(submitted);
                let fixed = word(&extended);
                let current = live_estimate(curve, start, fixed, 1).expect("empty set");
                assert_eq!(current.used, 0);
                assert_eq!(
                    advise_current(curve, start, fixed, 1),
                    Counsel::EmptyEstimate
                );
                census.empty += 1;
            }
        }
    }
    census
}

#[test]
fn the_live_set_is_exact_and_the_adviser_certifies_only_a_singleton() {
    assert_eq!(
        live_census(),
        LiveCensus {
            words: 49,
            pairs: 1277,
            widest: 49,
            certified: 8,
            abstained: 41,
            empty: 42,
            extreme: 6,
        }
    );
}

/// Ὁ ὅρος τῶν θέσεων ἄλυτον δίδωσιν, οὐ περικοπήν· ἄνευ εὐρύνσεως τὸ αὐτὸ
/// σύνολον ἐπέχει.
#[test]
fn a_full_live_set_is_capped_not_truncated() {
    let curve = defaults();
    let mut crowded = empty();
    for k in 0..64 {
        crowded = insert(crowded, pair(r(k, 64), r(0, 1))).expect("room");
    }
    assert_eq!(live_estimate(curve, crowded, word(&[]), 1), None);
    assert_eq!(
        advise_current(curve, crowded, word(&[]), 1),
        Counsel::CapReached
    );
    assert_eq!(
        advise_current(curve, crowded, word(&[]), 0),
        Counsel::Abstain
    );
}

fn lowered() -> Act {
    leading(M, Some(Direction::Lower), M)
}

/// Αἱ ἀποτυχίαι A καὶ B ἐν πλήρει ἀναγραφῇ· ὁ τὴν ζῶσαν ἐκτίμησιν ἀναγιγνώσκων
/// τὸ μέσον πραγματοῖ. Ἡ C μεθ' ἑνὸς κρυπτοῦ· δύο προβολαί, ὥστε ἐπέχει.
#[test]
fn the_current_adviser_repairs_failures_a_and_b_and_abstains_on_c() {
    let curve = defaults();
    let start = set_of(&[zero()]);
    let a = [plus(), plus(), lowered()];
    let a_end = states(zero(), &a.map(Published))[2];
    let a_counsel = advise_current(curve, start, word(&a), 0);
    assert_eq!(
        a_counsel,
        Counsel::Certified(Command { aim: M, pull: None })
    );
    assert_eq!(realize(M, None, seen(a_end)), Some(M));
    let b = [mean(M), plus(), plus()];
    let b_end = states(zero(), &b.map(Published))[2];
    let lower = Command {
        aim: M,
        pull: Some(Direction::Lower),
    };
    assert_eq!(
        advise_current(curve, start, word(&b), 0),
        Counsel::Certified(lower)
    );
    assert_eq!(realize(M, lower.pull, seen(b_end)), Some(M));
    let c = [plus(), mean(M)];
    let c_trace = states(
        zero(),
        &[Published(c[0]), Published(c[1]), Unpublished(plus())],
    );
    let current = live_estimate(curve, start, word(&c), 1).expect("live set");
    assert!(members(current).contains(&key(c_trace[1])));
    assert!(members(current).contains(&key(c_trace[2])));
    assert_eq!((seen(c_trace[1]), seen(c_trace[2])), (M, E));
    assert_eq!(advise_current(curve, start, word(&c), 1), Counsel::Abstain);
    assert_eq!(
        advise_current(curve, start, word(&c), 0),
        Counsel::Certified(Command { aim: M, pull: None })
    );
}

/// R14 ἐπὶ τρεῖς κύκλους· τρία +1 ἐκ τοῦ μηδενὸς (89063/125000, 3/10), μία
/// διόρθωσις 16832907/31250000, ἓν κρυπτὸν ὅμοιον +1 (5087669423/7812500000,
/// 51/100)· ἔπειτα ἑκάστη διόρθωσις ῥοπὴν ≥ 1029/2500 ἀφίησι καὶ τὸ κρυπτὸν τὴν
/// ῥοπὴν ≥ 1/2 καὶ τὴν βεβαιότητα ≥ 51/100 ἀποδίδωσιν. Οὐδέποτε τὸ μέσον, ἡ
/// βεβαιότης ἀεὶ ὑπὸ τὸ ἕν· ἕνδεκα ἔργα, ὁ ὅρος τῆς ἱστορίας.
#[test]
fn r14_one_hidden_like_act_per_gap_keeps_the_correction_from_the_mean() {
    let mut events = vec![
        Published(plus()),
        Published(plus()),
        Published(plus()),
        Published(lowered()),
        Unpublished(plus()),
    ];
    for _ in 0..3 {
        events.push(Published(lowered()));
        events.push(Unpublished(plus()));
    }
    assert_eq!(events.len(), 11);
    let trace = states(zero(), &events);
    assert_eq!(trace[2], pair(r(89063, 125000), r(3, 10)));
    assert_eq!(trace[3], pair(r(16832907, 31250000), r(3, 10)));
    assert_eq!(trace[4], pair(r(5087669423, 7812500000), r(51, 100)));
    for (index, state) in trace.iter().enumerate().skip(2) {
        assert_eq!(seen(*state), E, "entry at {index}");
        assert_eq!(less(state.firmness, r(1, 1)), Some(true));
        if index >= 4 && index % 2 == 0 {
            assert_eq!(less(state.lean, r(1, 2)), Some(false), "lean at {index}");
            assert_eq!(
                less(state.firmness, r(51, 100)),
                Some(false),
                "firmness at {index}"
            );
            assert_eq!(less(trace[index - 2].firmness, state.firmness), Some(true));
        }
        if index >= 5 && index % 2 == 1 {
            assert_eq!(
                less(state.lean, r(1029, 2500)),
                Some(false),
                "correction at {index}"
            );
            assert_eq!(state.firmness, trace[index - 1].firmness);
        }
    }
    let record = erase(history(&events));
    let corrections = [
        plus(),
        plus(),
        plus(),
        lowered(),
        lowered(),
        lowered(),
        lowered(),
    ];
    assert_eq!(record, word(&corrections));
}
