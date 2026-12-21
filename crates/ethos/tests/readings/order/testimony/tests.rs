use super::{Coverage, Error, LinkEvidence, Multiplicity, Testimony};
use crate::LabelPair;
use crate::order::deliberation::Route;
use crate::order::tests::permutations;
use proptest::prelude::*;

fn pair(action: u32, route: u32) -> LabelPair {
    LabelPair { action, route }
}

#[test]
fn an_allowed_link_can_be_impossible() {
    let reports = Testimony::new(&[1, 2], &[3, 4], [(0, 0), (0, 1), (1, 1)]).unwrap();
    assert_eq!(reports.link(0, 1), Ok(LinkEvidence::Excluded));
    assert_eq!(reports.link(0, 0), Ok(LinkEvidence::Established));
    assert!(matches!(reports.count(pair(1, 4)), Multiplicity::Fixed(0)));
}

#[test]
fn a_pair_can_be_necessary_while_every_link_is_open() {
    let reports = Testimony::new(
        &[1, 1, 2],
        &[3, 3, 4],
        (0..3).flat_map(|a| (0..3).map(move |r| (a, r))),
    )
    .unwrap();
    assert!(reports.links().all(|(_, _, e)| e == LinkEvidence::Open));
    let Multiplicity::Variable {
        least,
        most,
        coverage,
    } = reports.count(pair(1, 3))
    else {
        panic!()
    };
    assert_eq!(coverage, Coverage::Interval);
    assert_eq!((least.count, most.count), (1, 2));
    assert_eq!(least.given().link(2, 2), Ok(LinkEvidence::Excluded));
    assert_eq!(most.given().link(2, 2), Ok(LinkEvidence::Established));
    assert!(matches!(
        reports.requiring(&[(0, 0), (1, 0)]),
        Err(Error::Inconsistent(_))
    ));
}

#[test]
fn a_start_can_force_the_route_label_without_forcing_its_occurrence() {
    let ways = [
        Route::new(&[0, 1, 2], &[(2, 0)]).unwrap(),
        Route::new(&[0, 1, 2], &[(2, 1)]).unwrap(),
        Route::new(&[0, 1, 2], &[(0, 2), (1, 2)]).unwrap(),
    ];
    let reports = Testimony::from_routes(&[0, 1, 2], &[7, 7, 8], &ways).unwrap();
    assert_eq!(reports.link(0, 0), Ok(LinkEvidence::Excluded));
    assert_eq!(reports.link(2, 0), Ok(LinkEvidence::Open));
    assert!(reports.possible_routes(2).unwrap().eq([(0, 7), (1, 7)]));
    assert!(matches!(
        reports.possible_routes(3),
        Err(Error::UnknownAction(3))
    ));
    assert!(matches!(reports.count(pair(2, 7)), Multiplicity::Fixed(1)));
    assert!(matches!(reports.count(pair(2, 8)), Multiplicity::Fixed(0)));
}

#[test]
fn a_cut_applies_to_every_occurrence_of_the_same_first_action() {
    let mut ways: [_; 5] = std::array::from_fn(|_| Route::new(&[1, 2], &[]).unwrap());
    let cut = crate::order::Cut {
        before: &[2],
        after: &[1],
    };
    ways[2] = Route::observed(&[1, 2], &[], &[cut]).unwrap().unwrap();
    let reports = Testimony::from_routes(&[1, 2, 1, 2, 2], &[7, 8, 7, 8, 7], &ways).unwrap();

    for a in [0, 2] {
        assert!(
            reports
                .possible_routes(a)
                .unwrap()
                .eq([(0, 7), (1, 8), (3, 8), (4, 7)])
        );
    }
    for a in [1, 3, 4] {
        assert_eq!(reports.link(a, 2), Ok(LinkEvidence::Open));
    }
    let claim = pair(1, 7);
    let Multiplicity::Variable {
        least,
        most,
        coverage,
    } = reports.count(claim)
    else {
        panic!()
    };
    assert_eq!((least.count, most.count), (0, 2));
    assert_eq!(coverage, Coverage::Interval);
    let middle = reports.requiring(&[(0, 0), (2, 3)]).unwrap();
    assert!(matches!(middle.count(claim), Multiplicity::Fixed(1)));
}

#[test]
fn malformed_lists_and_inconsistency_are_distinct() {
    let empty = Testimony::new(&[], &[], []).unwrap();
    assert!(matches!(empty.count(pair(1, 2)), Multiplicity::Fixed(0)));
    assert_eq!(empty.link(0, 0), Err(Error::UnknownAction(0)));
    assert_eq!(
        Testimony::new(&[0], &[], []).unwrap_err(),
        Error::Unequal {
            actions: 1,
            routes: 0
        }
    );
    assert_eq!(
        Testimony::from_routes(&[0], &[1], &[]).unwrap_err(),
        Error::RouteCount { names: 1, ways: 0 }
    );
    assert_eq!(
        Testimony::new(&[0], &[1], [(usize::MAX, 0)]).unwrap_err(),
        Error::UnknownAction(usize::MAX)
    );
    assert_eq!(
        Testimony::new(&[0], &[1], [(0, 1)]).unwrap_err(),
        Error::UnknownRoute(1)
    );
    let Error::Inconsistent(cut) = Testimony::new(&[0, 0], &[1, 1], [(0, 1), (1, 1)]).unwrap_err()
    else {
        panic!()
    };
    assert_eq!(cut.neighbours, [1]);
    assert_eq!(cut.requests.len(), 2);
}

#[test]
fn individually_open_requests_can_fail_only_when_all_are_made() {
    let labels = [0; 9];
    let links = (0..9)
        .flat_map(|a| (0..9).map(move |r| (a, r)))
        .filter(|&e| e != (0, 0));
    let reports = Testimony::new(&labels, &labels, links).unwrap();
    let diagonal: Vec<_> = (1..9).map(|i| (i, i)).collect();
    for i in 0..diagonal.len() {
        let mut requests = diagonal.clone();
        requests.remove(i);
        let rest = reports.requiring(&requests).unwrap();
        assert_eq!(rest.link(0, i + 1), Ok(LinkEvidence::Established));
    }
    assert!(matches!(
        reports.requiring(&diagonal),
        Err(Error::Inconsistent(_))
    ));
    assert_eq!(
        reports.requiring(&[(0, 9)]).unwrap_err(),
        Error::UnknownRoute(9)
    );
}

#[test]
fn endpoints_do_not_assert_the_missing_counts() {
    for n in [4, 32, 4096] {
        let labels: Vec<_> = (0..n).map(|x| u32::from(x % 2 == 1)).collect();
        let links = (0..n).flat_map(|x| [(x, x), (x, (x + 1) % n)]);
        let reports = Testimony::new(&labels, &labels, links).unwrap();
        let Multiplicity::Variable {
            least,
            most,
            coverage,
        } = reports.count(pair(0, 0))
        else {
            panic!()
        };
        assert_eq!(coverage, Coverage::EndpointsOnly);
        assert_eq!((least.count, most.count), (0, n / 2));
        assert_eq!(least.given().link(0, 1), Ok(LinkEvidence::Established));
        assert_eq!(most.given().link(0, 0), Ok(LinkEvidence::Established));
    }
}

#[test]
fn restricting_links_cannot_always_preserve_an_interior_count() {
    let labels = [1, 1, 0, 0];
    let reports = Testimony::new(
        &labels,
        &labels,
        (0..4).flat_map(|a| (0..4).map(move |r| (a, r))),
    )
    .unwrap();
    let claim = pair(1, 1);
    let mut union = Vec::new();
    for assignment in [[2, 1, 0, 3], [0, 3, 2, 1]] {
        let pins: Vec<_> = assignment.into_iter().enumerate().collect();
        assert!(matches!(
            reports.requiring(&pins).unwrap().count(claim),
            Multiplicity::Fixed(1)
        ));
        union.extend(pins);
    }
    let retained = Testimony::new(&labels, &labels, union).unwrap();
    let Multiplicity::Variable { least, most, .. } = retained.count(claim) else {
        panic!()
    };
    assert_eq!((least.count, most.count), (0, 2));
}

#[test]
fn opposite_exchanges_can_cancel_exactly() {
    let links = (0..4).flat_map(|x| [(x, x), (x, (x + 1) % 4)]);
    let reports = Testimony::new(&[1, 1, 0, 0], &[1, 0, 1, 0], links).unwrap();
    assert!(reports.links().all(|(_, _, e)| e == LinkEvidence::Open));
    assert!(matches!(reports.count(pair(1, 1)), Multiplicity::Fixed(1)));
}

#[test]
fn a_uniform_rectangle_suffices_in_either_direction() {
    let labels = [1, 1, 1, 0, 0, 0];
    for transpose in [false, true] {
        let links = (0..6)
            .flat_map(|a| (0..6).map(move |r| (a, r)))
            .filter(|&(a, r)| a >= 3 || (r != 2 && r != a + 3))
            .map(|(a, r)| if transpose { (r, a) } else { (a, r) });
        let reports = Testimony::new(&labels, &labels, links).unwrap();
        let Multiplicity::Variable {
            least,
            most,
            coverage,
        } = reports.count(pair(1, 1))
        else {
            panic!()
        };
        assert_eq!((least.count, most.count), (0, 2));
        assert_eq!(coverage, Coverage::Interval);
        let pins = [(0, 0), (1, 5), (2, 3)].map(|(a, r)| if transpose { (r, a) } else { (a, r) });
        let one = reports.requiring(&pins).unwrap();
        assert!(matches!(one.count(pair(1, 1)), Multiplicity::Fixed(1)));
    }
}

#[test]
fn the_largest_price_can_still_be_compared_after_a_hit() {
    let start = crate::CountAudit {
        maximum: true,
        fixed: true,
    };
    assert_eq!(
        crate::audit_exchange(start, true, u32::MAX, u32::MAX, true, true),
        start
    );
    let loss = crate::audit_exchange(start, true, u32::MAX, u32::MAX, false, true);
    assert!(!loss.maximum && !loss.fixed);
}

fn verify(
    actions: &[u32],
    routes: &[u32],
    links: &[(usize, usize)],
    permutations: &[Vec<usize>],
    claim: LabelPair,
) {
    let accepts = |p: &[usize]| p.iter().enumerate().all(|(a, &r)| links.contains(&(a, r)));
    let worlds: Vec<_> = permutations.iter().filter(|p| accepts(p)).collect();
    let result = Testimony::new(actions, routes, links.iter().copied());
    if worlds.is_empty() {
        let Error::Inconsistent(cut) = result.unwrap_err() else {
            panic!()
        };
        let mut sources = cut.requests.clone();
        sources.sort_unstable();
        sources.dedup();
        assert!(cut.neighbours.len() < sources.len());
        assert!(
            links
                .iter()
                .all(|(a, r)| !sources.contains(a) || cut.neighbours.contains(r))
        );
        return;
    }
    let reports = result.unwrap();
    let n = actions.len();
    for a in 0..n {
        let possible = (0..n)
            .filter(|&r| worlds.iter().any(|p| p[a] == r))
            .map(|r| (r, routes[r]));
        assert!(reports.possible_routes(a).unwrap().eq(possible));
        for r in 0..n {
            let evidence = if worlds.iter().all(|p| p[a] == r) {
                LinkEvidence::Established
            } else if worlds.iter().any(|p| p[a] == r) {
                LinkEvidence::Open
            } else {
                LinkEvidence::Excluded
            };
            assert_eq!(reports.link(a, r), Ok(evidence));
        }
    }
    let score = |p: &[usize]| {
        p.iter()
            .enumerate()
            .filter(|&(a, &r)| actions[a] == claim.action && routes[r] == claim.route)
            .count()
    };
    let counts: Vec<_> = worlds.iter().map(|p| score(p)).collect();
    let min = *counts.iter().min().unwrap();
    let max = *counts.iter().max().unwrap();
    match reports.count(claim) {
        Multiplicity::Fixed(k) => assert_eq!((min, max), (k, k)),
        Multiplicity::Variable {
            least,
            most,
            coverage,
        } => {
            assert!(min < max);
            assert_eq!((least.count, most.count), (min, max));
            if coverage == Coverage::Interval {
                assert!((min..=max).all(|k| counts.contains(&k)));
            }
            for bound in [least, most] {
                let k = bound.count;
                let given = bound.given();
                assert!(accepts(&given.reference));
                assert_eq!(score(&given.reference), k);
                for p in permutations {
                    let retained = p.iter().enumerate().all(|(a, r)| given.rows[a].contains(r));
                    assert_eq!(retained, accepts(p) && score(p) == k);
                }
            }
        }
    }
}

#[test]
fn every_four_by_four_relation_matches_complete_pairings() {
    let orders = permutations(4);
    let labels = [0, 1, 0, 1];
    for bits in 0..=u16::MAX {
        let links: Vec<_> = (0..16)
            .filter(|i| bits & (1 << i) != 0)
            .map(|i| (i / 4, i % 4))
            .collect();
        verify(&labels, &labels, &links, &orders, pair(1, 1));
    }
}

proptest! {
    #[test]
    fn independent_reordering_and_repeated_links_preserve_answers(
        words in prop::collection::vec((0_u32..3,0_u32..3,any::<u8>()), 1..=6),
        query in (0_u32..3,0_u32..3)
    ) {
        let n = words.len();
        let claim = pair(query.0, query.1);
        let mut actions: Vec<_> = words.iter().map(|w| w.0).collect();
        let mut routes: Vec<_> = words.iter().map(|w| w.1).collect();
        let links: Vec<_> = words.iter().enumerate().flat_map(|(a,w)| {
            (0..n).filter(move |&r| a==r || w.2 & (1<<r) != 0).map(move |r| (a,r))
        }).collect();
        let orders = permutations(n);
        verify(&actions,&routes,&links,&orders,claim);
        let reversed: Vec<_> = links.iter().rev().flat_map(|&(a,r)| [(n-1-a,(r+1)%n);2]).collect();
        actions.reverse();
        routes.rotate_right(1);
        verify(&actions,&routes,&reversed,&orders,claim);
    }
}
