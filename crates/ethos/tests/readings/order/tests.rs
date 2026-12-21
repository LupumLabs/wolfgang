use super::{
    Arrangement, Cut, Order, OrderAnswer, OrderError, Query,
    deliberation::{Independent, Priority, Route, RouteError, common_priority, independent, role},
};
use crate::StepRole;
use proptest::prelude::*;
use std::collections::BTreeSet;

pub(super) fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut result = vec![Vec::new()];
    for x in 0..n {
        result = result
            .into_iter()
            .flat_map(|xs| {
                (0..=x).map(move |i| {
                    let mut copy = xs.clone();
                    copy.insert(i, x);
                    copy
                })
            })
            .collect();
    }
    result
}

fn index(xs: &[usize], x: usize) -> usize {
    xs.iter().position(|&y| x == y).unwrap()
}

fn respects(xs: &[usize], edges: &[(usize, usize)]) -> bool {
    edges.iter().all(|&(x, y)| index(xs, x) < index(xs, y))
}

fn fits(xs: &[usize], t: usize, cut: Cut<'_>) -> bool {
    cut.before.iter().all(|x| xs[..t].contains(x)) && cut.after.iter().all(|x| xs[t..].contains(x))
}

fn graph(n: usize, bits: usize) -> Vec<(usize, usize)> {
    (0..n)
        .flat_map(|x| (0..n).map(move |y| (x, y)))
        .filter(|(x, y)| x != y)
        .enumerate()
        .filter_map(|(i, edge)| (bits & (1 << i) != 0).then_some(edge))
        .collect()
}

fn subsets(n: usize) -> Vec<Vec<usize>> {
    (0..1_usize << n)
        .map(|mask| (0..n).filter(|&x| mask & (1 << x) != 0).collect())
        .collect()
}

fn all_cuts(sets: &[Vec<usize>]) -> Vec<Cut<'_>> {
    sets.iter()
        .flat_map(|before| sets.iter().map(move |after| Cut { before, after }))
        .collect()
}

#[test]
fn every_four_report_graph_and_cut_matches_complete_orders_and_their_prefixes() {
    let orders = permutations(4);
    let sets = subsets(4);
    let cuts = all_cuts(&sets);
    let queries: Vec<_> = cuts
        .iter()
        .flat_map(|&cut| {
            (0..4).flat_map(move |first| (0..4).map(move |second| Query { cut, first, second }))
        })
        .collect();
    let mut dags = 0;
    for bits in 0..1 << 12 {
        let edges = graph(4, bits);
        let valid: Vec<_> = orders.iter().filter(|xs| respects(xs, &edges)).collect();
        let order = Order::new(4, &edges);
        if valid.is_empty() {
            assert_eq!(order.unwrap_err(), OrderError::Cycle);
            continue;
        }
        dags += 1;
        let order = order.unwrap();
        let mut answers = order.observe(&queries).unwrap();
        for &cut in &cuts {
            let mut possible = false;
            let mut earlier = [true; 16];
            let mut implied = [true; 16];
            for &xs in &valid {
                for t in 0..=4 {
                    if !fits(xs, t, cut) {
                        continue;
                    }
                    possible = true;
                    for (i, &x) in xs.iter().enumerate() {
                        for (j, &y) in xs.iter().enumerate() {
                            earlier[4 * x + y] &= i <= j;
                            implied[4 * x + y] &= j >= t || i < t;
                        }
                    }
                }
            }
            for i in 0..16 {
                let expected = if !possible {
                    OrderAnswer::Inconsistent
                } else if earlier[i] {
                    OrderAnswer::PrecedesOrEquals
                } else if implied[i] {
                    OrderAnswer::PrefixOnly
                } else {
                    OrderAnswer::Unforced
                };
                assert_eq!(answers.next(), Some(expected), "{edges:?} {cut:?} {i}");
            }
        }
        assert!(answers.next().is_none());
    }
    assert_eq!(dags, 543);
}

fn check_arrangement(plan: &Arrangement, n: usize, edges: &[(usize, usize)], cuts: &[Cut<'_>]) {
    let mut sorted = plan.reports.clone();
    sorted.sort_unstable();
    assert_eq!(sorted, (0..n).collect::<Vec<_>>());
    assert!(respects(&plan.reports, edges));
    assert_eq!(plan.prefixes.len(), cuts.len());
    for (&t, &cut) in plan.prefixes.iter().zip(cuts) {
        assert!(fits(&plan.reports, t, cut));
    }
}

#[test]
fn common_chronologies_match_all_pairs_of_cuts_on_three_reports() {
    let sets = subsets(3);
    let cuts = all_cuts(&sets);
    let orders = permutations(3);
    for bits in 0..64 {
        let edges = graph(3, bits);
        let Ok(order) = Order::new(3, &edges) else {
            continue;
        };
        let valid: Vec<_> = orders.iter().filter(|xs| respects(xs, &edges)).collect();
        for &left in &cuts {
            for &right in &cuts {
                let pair = [left, right];
                let possible = valid
                    .iter()
                    .any(|xs| pair.iter().all(|&c| (0..=3).any(|t| fits(xs, t, c))));
                let witness = order.arrange(&pair).unwrap();
                assert_eq!(witness.is_some(), possible, "{edges:?} {pair:?}");
                if let Some(plan) = witness {
                    check_arrangement(&plan, 3, &edges, &pair);
                }
            }
        }
    }
}

#[test]
fn any_two_of_three_alternatives_can_share_a_history_but_all_three_cannot() {
    let order = Order::new(3, &[]).unwrap();
    let cuts = [
        Cut {
            before: &[0],
            after: &[1],
        },
        Cut {
            before: &[1],
            after: &[2],
        },
        Cut {
            before: &[2],
            after: &[0],
        },
    ];
    for i in 0..3 {
        let two = [cuts[i], cuts[(i + 1) % 3]];
        let plan = order.arrange(&two).unwrap().unwrap();
        check_arrangement(&plan, 3, &[], &two);
    }
    assert_eq!(order.arrange(&cuts), Ok(None));
}

#[test]
fn a_cut_can_force_an_implication_without_fixing_the_chronology() {
    let order = Order::new(2, &[]).unwrap();
    let query = Query {
        cut: Cut {
            before: &[0],
            after: &[],
        },
        first: 0,
        second: 1,
    };
    let both = [
        query,
        Query {
            first: 1,
            second: 0,
            ..query
        },
    ];
    assert_eq!(
        order.observe(&both).unwrap().collect::<Vec<_>>(),
        [OrderAnswer::PrefixOnly, OrderAnswer::Unforced]
    );
}

#[test]
fn malformed_inputs_are_distinct_from_contradictions_and_empty_histories() {
    assert_eq!(Order::new(1, &[(0, 0)]).unwrap_err(), OrderError::Cycle);
    for edge in [(0, 1), (1, 0)] {
        assert_eq!(Order::new(1, &[edge]).unwrap_err(), OrderError::Unknown(1));
    }
    let order = Order::new(0, &[]).unwrap();
    assert_eq!(order.observe(&[]).unwrap().count(), 0);
    let empty = Cut {
        before: &[],
        after: &[],
    };
    assert_eq!(
        order.arrange(&[empty, empty]).unwrap().unwrap().prefixes,
        [0, 0]
    );
    assert_eq!(
        order.arrange(&[Cut {
            before: &[0],
            ..empty
        }]),
        Err(OrderError::Unknown(0))
    );
    let invalid = [Query {
        cut: empty,
        first: 0,
        second: 0,
    }];
    assert!(matches!(
        order.observe(&invalid),
        Err(OrderError::Unknown(0))
    ));
    assert_eq!(Route::new(&[], &[]).unwrap_err(), RouteError::Empty);
    assert_eq!(
        Route::new(&[5, 5], &[]).unwrap_err(),
        RouteError::Duplicate(5)
    );
    assert_eq!(
        Route::new(&[5], &[(5, 6)]).unwrap_err(),
        RouteError::Unknown(6)
    );
    assert_eq!(
        Route::new(&[5, 6], &[(5, 6), (6, 5)]).unwrap_err(),
        RouteError::Cycle
    );
}

#[test]
fn long_chains_and_partial_last_words_preserve_direction() {
    let n = usize::from(u16::MAX);
    let edges: Vec<_> = (1..n).rev().map(|i| (i, i - 1)).collect();
    let order = Order::new(u16::MAX, &edges).unwrap();
    let first = [n - 1];
    let forward = Query {
        cut: Cut {
            before: &first,
            after: &[0],
        },
        first: n - 1,
        second: 0,
    };
    let mut qs = [forward; 129];
    for i in [0, 63, 64, 127, 128] {
        qs[i].cut.before = &[0];
    }
    let answers: Vec<_> = order.observe(&qs).unwrap().collect();
    assert_eq!(answers.len(), 129);
    for (i, answer) in answers.into_iter().enumerate() {
        let expected = if [0, 63, 64, 127, 128].contains(&i) {
            OrderAnswer::Inconsistent
        } else {
            OrderAnswer::PrecedesOrEquals
        };
        assert_eq!(answer, expected);
    }
}

#[test]
fn the_same_two_firsts_can_be_retained_independently_but_not_by_one_priority() {
    let routes = [
        Route::new(&[0, 1, 2], &[(0, 2)]).unwrap(),
        Route::new(&[0, 1, 2], &[(1, 2)]).unwrap(),
    ];
    assert!(matches!(independent(&routes), Independent::Witness(_)));
    assert_eq!(
        common_priority(&routes),
        Priority::Obstruction(BTreeSet::from([0, 1]))
    );
    assert_eq!(role(&routes, 0), StepRole::NecessaryCanStart);
    assert_eq!(role(&routes, 1), StepRole::NecessaryCanStart);
    assert_eq!(role(&routes, 2), StepRole::NecessaryLater);
}

#[test]
fn alternatives_distinguish_necessity_omission_and_no_route() {
    let routes = [
        Route::new(&[0, 1, 2], &[(0, 2)]).unwrap(),
        Route::new(&[0, 3], &[(0, 3)]).unwrap(),
    ];
    assert_eq!(role(&[], 0), StepRole::NoRoute);
    assert_eq!(role(&routes, 4), StepRole::Absent);
    assert_eq!(role(&routes, 0), StepRole::NecessaryCanStart);
    assert_eq!(role(&routes[1..], 0), StepRole::NecessaryFirst);
    assert_eq!(role(&routes, 1), StepRole::OptionalCanStart);
    assert_eq!(role(&routes, 2), StepRole::OptionalLater);
    assert_eq!(common_priority(&routes), Priority::LowToHigh(vec![0, 1]));
}

#[test]
fn an_observation_before_any_action_does_not_disqualify_a_start() {
    let steps = [5, u32::MAX];
    let initial = Cut {
        before: &[],
        after: &steps,
    };
    let open = Route::observed(&steps, &[], &[initial]).unwrap().unwrap();
    assert_eq!(role(&[open], 5), StepRole::NecessaryCanStart);
    let later = Cut {
        before: &[5],
        after: &[u32::MAX],
    };
    let fixed = Route::observed(&steps, &[], &[later, initial])
        .unwrap()
        .unwrap();
    assert_eq!(role(&[fixed], 5), StepRole::NecessaryFirst);
    assert!(
        Route::observed(&steps, &[(u32::MAX, 5)], &[later])
            .unwrap()
            .is_none()
    );
    assert_eq!(
        Route::observed(
            &steps,
            &[],
            &[Cut {
                before: &[7],
                after: &[]
            }]
        )
        .unwrap_err(),
        RouteError::Unknown(7)
    );
}

#[test]
fn jointly_impossible_observations_remove_a_route_only_when_combined() {
    let claims = [
        Cut {
            before: &[10],
            after: &[20],
        },
        Cut {
            before: &[20],
            after: &[30],
        },
        Cut {
            before: &[30],
            after: &[10],
        },
    ];
    let read = |cuts: &[Cut<'_, u32>]| Route::observed(&[30, 10, 20], &[], cuts).unwrap();
    assert!(read(&claims).is_none());
    for i in 0..3 {
        let route = read(&[claims[i], claims[(i + 1) % 3]]).unwrap();
        assert_eq!(
            role(&[route], claims[i].before[0]),
            StepRole::NecessaryFirst
        );
    }
}

#[test]
fn retaining_the_last_start_can_require_reassigning_every_earlier_route() {
    let n = 4096;
    let mut routes: Vec<_> = (0..n - 1)
        .map(|x| Route::new(&[x, x + 1], &[]).unwrap())
        .collect();
    routes.push(Route::new(&[0], &[]).unwrap());
    let Independent::Witness(rows) = independent(&routes) else {
        panic!()
    };
    assert_eq!(rows[&0], routes.len() - 1);
    for x in 1..n {
        assert_eq!(rows[&x], usize::try_from(x - 1).unwrap());
    }
    assert_eq!(
        common_priority(&routes),
        Priority::LowToHigh((0..n).collect())
    );
}

#[test]
fn every_observed_first_action_has_a_complete_execution() {
    let sets = subsets(3);
    let named: Vec<_> = sets
        .iter()
        .map(|s| {
            s.iter()
                .map(|&i| u32::try_from(i).unwrap())
                .collect::<Vec<_>>()
        })
        .collect();
    let cuts = all_cuts(&sets);
    let orders = permutations(3);
    for bits in 0..64 {
        let edges = graph(3, bits);
        let valid: Vec<_> = orders.iter().filter(|xs| respects(xs, &edges)).collect();
        if valid.is_empty() {
            continue;
        }
        let prerequisites = edges
            .iter()
            .map(|&(x, y)| (u32::try_from(x).unwrap(), u32::try_from(y).unwrap()))
            .collect::<Vec<_>>();
        for (i, &cut) in cuts.iter().enumerate() {
            let seen = Cut {
                before: &named[i / 8],
                after: &named[i % 8],
            };
            let possible: BTreeSet<_> = valid
                .iter()
                .filter(|xs| (0..=3).any(|t| fits(xs, t, cut)))
                .map(|xs| u32::try_from(xs[0]).unwrap())
                .collect();
            let route = Route::observed(&[0, 1, 2], &prerequisites, &[seen]).unwrap();
            assert_eq!(route.is_none(), possible.is_empty());
            if let Some(route) = route {
                for x in 0..3 {
                    let expected = if !possible.contains(&x) {
                        StepRole::NecessaryLater
                    } else if possible.len() == 1 {
                        StepRole::NecessaryFirst
                    } else {
                        StepRole::NecessaryCanStart
                    };
                    assert_eq!(
                        role(std::slice::from_ref(&route), x),
                        expected,
                        "{edges:?} {cut:?}"
                    );
                }
            }
        }
    }
}

fn independently_visible(rows: &[Vec<u32>], mut needed: BTreeSet<u32>) -> bool {
    let Some((row, others)) = rows.split_first() else {
        return needed.is_empty();
    };
    for &x in row {
        if needed.remove(&x) {
            if independently_visible(others, needed.clone()) {
                return true;
            }
            needed.insert(x);
        }
    }
    independently_visible(others, needed)
}

fn visible_under(rows: &[Vec<u32>], priority: &[u32]) -> BTreeSet<u32> {
    rows.iter()
        .map(|row| *priority.iter().rev().find(|x| row.contains(x)).unwrap())
        .collect()
}

fn check_firsts(rows: &[Vec<u32>], priorities: &[Vec<u32>]) {
    let goals: BTreeSet<_> = rows.iter().flatten().copied().collect();
    let routes = rows
        .iter()
        .map(|row| Route::new(row, &[]).unwrap())
        .collect::<Vec<_>>();
    for x in 0..4 {
        let expected = if rows.is_empty() {
            StepRole::NoRoute
        } else if !goals.contains(&x) {
            StepRole::Absent
        } else if goals.len() == 1 {
            StepRole::NecessaryFirst
        } else if rows.iter().all(|row| row.contains(&x)) {
            StepRole::NecessaryCanStart
        } else {
            StepRole::OptionalCanStart
        };
        assert_eq!(role(&routes, x), expected);
    }
    let independent_exists = independently_visible(rows, goals.clone());
    match independent(&routes) {
        Independent::Witness(assignment) => {
            assert!(independent_exists);
            assert_eq!(assignment.keys().copied().collect::<BTreeSet<_>>(), goals);
            assert_eq!(
                assignment.values().collect::<BTreeSet<_>>().len(),
                goals.len()
            );
            assert!(assignment.iter().all(|(x, &i)| rows[i].contains(x)));
        }
        Independent::TooFewRoutes(stuck) => {
            assert!(!independent_exists);
            assert!(stuck.is_subset(&goals));
            assert!(
                rows.iter()
                    .filter(|row| row.iter().any(|x| stuck.contains(x)))
                    .count()
                    < stuck.len()
            );
        }
    }
    let shared_exists = priorities.iter().any(|p| visible_under(rows, p) == goals);
    match common_priority(&routes) {
        Priority::LowToHigh(p) => {
            assert!(shared_exists && independent_exists);
            assert_eq!(p.len(), goals.len());
            assert_eq!(visible_under(rows, &p), goals);
        }
        Priority::Obstruction(stuck) => {
            assert!(!shared_exists);
            assert!(!stuck.is_empty() && stuck.is_subset(&goals));
            assert!(
                rows.iter()
                    .all(|row| row.iter().filter(|x| stuck.contains(x)).count() != 1)
            );
            let reversed: Vec<_> = routes.into_iter().rev().collect();
            assert_eq!(common_priority(&reversed), Priority::Obstruction(stuck));
        }
    }
}

#[test]
fn all_three_route_families_match_enumerated_priorities_and_independent_choices() {
    let priority: Vec<Vec<u32>> = permutations(4)
        .into_iter()
        .map(|xs| xs.into_iter().map(|x| u32::try_from(x).unwrap()).collect())
        .collect();
    let rows: Vec<Vec<u32>> = subsets(4)
        .into_iter()
        .skip(1)
        .map(|xs| xs.into_iter().map(|x| u32::try_from(x).unwrap()).collect())
        .collect();
    check_firsts(&[], &priority);
    for a in &rows {
        for b in &rows {
            for c in &rows {
                check_firsts(&[a.clone(), b.clone(), c.clone()], &priority);
            }
        }
    }
}

proptest! {
    #[test]
    fn reordering_and_repeating_edges_and_observations_preserves_answers(
        raw in prop::collection::vec((0_usize..8, 0_usize..8), 0..40),
        left in prop::collection::vec(0_usize..8, 0..6),
        right in prop::collection::vec(0_usize..8, 0..6)
    ) {
        let edges: Vec<_> = raw.into_iter().filter(|(x,y)| x < y).collect();
        let repeated = edges.iter().rev().chain(&edges).copied().collect::<Vec<_>>();
        let order = Order::new(8, &edges).unwrap();
        let again = Order::new(8, &repeated).unwrap();
        let cut = Cut { before: &left, after: &right };
        let repeated_left = left.iter().rev().chain(&left).copied().collect::<Vec<_>>();
        let repeated_right = right.iter().rev().chain(&right).copied().collect::<Vec<_>>();
        let duplicate = Cut { before: &repeated_left, after: &repeated_right };
        let answers = |o: &Order, c: Cut<'_>| {
            let qs = (0..8).flat_map(|first| {
                (0..8).map(move |second| Query { cut: c, first, second })
            }).collect::<Vec<_>>();
            o.observe(&qs).unwrap().collect::<Vec<_>>()
        };
        prop_assert_eq!(answers(&order, cut), answers(&again, duplicate));
        prop_assert_eq!(order.arrange(&[cut]), again.arrange(&[duplicate]));
    }
}
