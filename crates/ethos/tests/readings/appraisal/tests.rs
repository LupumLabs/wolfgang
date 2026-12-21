use super::{
    AppraisalAnswer::{self, Excluded, Forced, Open},
    AppraisalFact::{Forbidden, Required},
    Claim, CutRange,
    CutRequest::{Any, Every},
    EvidenceError, History, Pair, RequestError, Table,
};
use proptest::prelude::*;

const fn pair(prior: u16, later: u16) -> Pair {
    Pair { prior, later }
}

const fn dates(first: u32, last: u32) -> CutRange {
    CutRange { first, last }
}

fn check_trace(evidence: &[Claim], trace: &[Claim], cycle: bool) -> u32 {
    assert!(!trace.is_empty());
    let mut previous = if cycle { trace.last() } else { None };
    let mut weight = 0;
    for claim @ (cell, fact) in trace {
        assert!(evidence.contains(claim));
        if let Some((last, earlier)) = previous {
            match (earlier, fact) {
                (Required, Forbidden) => assert_eq!(last.prior, cell.prior),
                (Forbidden, Required) => assert_eq!(last.later, cell.later),
                _ => panic!("ἀσύναπτα"),
            }
        }
        weight += u32::from(*fact == Forbidden);
        previous = Some(claim);
    }
    assert!(weight > 0);
    weight
}

#[derive(Clone, Copy, Default)]
struct Possibilities {
    dates: u32,
    omitted: u32,
    rejected: bool,
}

impl Possibilities {
    fn answer(self) -> AppraisalAnswer {
        if self.dates == 0 {
            assert!(self.rejected);
            return Excluded;
        }
        let interval = |mask: u32| {
            let first = mask.trailing_zeros();
            let last = u32::BITS - 1 - mask.leading_zeros();
            assert_eq!(mask, (1 << (last + 1)) - (1 << first));
            dates(first, last)
        };
        let possible = interval(self.dates);
        if self.rejected {
            Open(possible)
        } else {
            Forced {
                possible,
                common: (self.omitted != u32::MAX).then(|| interval(!self.omitted)),
            }
        }
    }
}

const TABLES: usize = 3_usize.pow(9);

/// Ἑκάστη τάξις ὅρων μαρτυρεῖ καὶ ὑπὲρ ἑκάστου μέρους τοῦ πίνακος.
fn oracle(reports: u32) -> Vec<[Possibilities; 9]> {
    let mut tables = vec![[Possibilities::default(); 9]; TABLES];
    for mut code in 0..(reports + 1).pow(6) {
        let levels: [u32; 6] = std::array::from_fn(|_| {
            let value = code % (reports + 1);
            code /= reports + 1;
            value
        });
        let mut masks = [0; 9];
        let mut indices = [0; 512];
        for (i, mask) in masks.iter_mut().enumerate() {
            for t in 0..=reports {
                if levels[3 + i % 3] <= t && t <= levels[i / 3] {
                    *mask |= 1 << t;
                }
            }
            let digit = if *mask == 0 { 2 } else { 1 };
            for j in 0..1 << i {
                indices[(1 << i) + j] = indices[j] + digit * 3_usize.pow(i.try_into().unwrap());
            }
        }
        for index in indices {
            for (cell, mask) in tables[index].iter_mut().zip(masks) {
                cell.dates |= mask;
                cell.omitted |= !mask;
                cell.rejected |= mask == 0;
            }
        }
    }
    tables
}

fn claims(mut code: usize) -> Vec<Claim> {
    let mut claims = Vec::new();
    for i in 0..9 {
        let cell = pair(i / 3, i % 3);
        match code % 3 {
            1 => claims.push((cell, Required)),
            2 => claims.push((cell, Forbidden)),
            _ => {}
        }
        code /= 3;
    }
    claims
}

#[test]
fn all_three_by_three_partial_tables_match_independent_threshold_enumeration() {
    let table = Table {
        priors: 3,
        laters: 3,
    };
    let oracles = (0..=3).map(oracle).collect::<Vec<_>>();
    for code in 0..TABLES {
        let evidence = claims(code);
        let solution = table.analyze(&evidence);
        for (n, tables) in oracles.iter().enumerate() {
            let reports = u32::try_from(n).unwrap();
            let expected = tables[code];
            let feasible = expected[0].rejected || expected[0].dates != 0;
            let analysis = match &solution {
                Err(EvidenceError::Cycle(trace)) => {
                    assert!(!feasible);
                    check_trace(&evidence, trace, true);
                    continue;
                }
                Err(e) => panic!("{e:?}"),
                Ok(analysis) => analysis,
            };
            assert!(analysis.minimum <= 3);
            let histories = match analysis.within(reports) {
                Err(trace) => {
                    assert!(!feasible);
                    assert_eq!(check_trace(&evidence, trace, false), analysis.minimum);
                    assert!(analysis.minimum > reports);
                    continue;
                }
                Ok(histories) => histories,
            };
            assert!(feasible);
            let witness = histories.witness(&[]).unwrap().unwrap();
            assert!(table.certifies_least(&witness, reports, &evidence, &[]));
            for prior in 0..3 {
                let row = histories.row(prior).unwrap();
                assert_eq!(row.len(), 3);
                for (later, answer) in (0..3).zip(row) {
                    let cell = pair(prior, later);
                    let wanted = expected[usize::from(3 * prior + later)].answer();
                    assert_eq!(answer, wanted, "{cell:?} {evidence:?} n={n}");
                    if let Forced {
                        possible: range, ..
                    }
                    | Open(range) = answer
                    {
                        let requests = [(cell, Every(range))];
                        let witness = histories.witness(&requests).unwrap().unwrap();
                        assert!(table.certifies_least(&witness, reports, &evidence, &requests));
                    }
                }
            }
        }
    }
}

#[test]
fn one_more_report_can_release_a_pair_without_changing_any_evidence() {
    let table = Table {
        priors: 2,
        laters: 2,
    };
    let claims = [(pair(0, 0), Forbidden), (pair(1, 0), Required)];
    let analysis = table.analyze(&claims).unwrap();
    let short = analysis.within(1).unwrap();
    assert_eq!(
        short.row(1).unwrap().last(),
        Some(Forced {
            possible: dates(0, 1),
            common: Some(dates(1, 1))
        })
    );
    let longer = analysis.within(2).unwrap();
    assert_eq!(longer.row(1).unwrap().last(), Some(Open(dates(0, 2))));

    let two_gaps = [(pair(0, 0), Forbidden), (pair(1, 1), Forbidden)];
    let analysis = table.analyze(&two_gaps).unwrap();
    assert_eq!(
        analysis.within(1).unwrap().row(0).unwrap().last(),
        Some(Excluded)
    );
    assert_eq!(
        analysis.within(2).unwrap().row(0).unwrap().last(),
        Some(Open(dates(1, 1)))
    );
}

#[test]
fn an_unused_window_endpoint_can_raise_the_minimum_input_budget() {
    let table = Table {
        priors: 1,
        laters: 1,
    };
    let analysis = table.analyze(&[]).unwrap();
    let cell = pair(0, 0);
    let request = Any(dates(0, 1));
    let wide = [(cell, request)];
    let history = analysis.within(1).unwrap().witness(&wide).unwrap().unwrap();
    assert!(table.certifies_least(&history, 1, &[], &wide));

    let zero = analysis.within(0).unwrap();
    assert_eq!(
        zero.witness(&wide).unwrap_err(),
        RequestError::InvalidDates {
            pair: cell,
            request
        }
    );
    let exact = [(cell, Any(dates(0, 0)))];
    assert!(table.certifies_least(&history, 0, &[], &exact));
    assert!(zero.witness(&exact).unwrap().is_some());
}

#[test]
fn a_required_pair_can_lack_any_date_in_common() {
    let table = Table {
        priors: 1,
        laters: 1,
    };
    let analysis = table.analyze(&[(pair(0, 0), Required)]).unwrap();
    let histories = analysis.within(1).unwrap();
    assert_eq!(
        histories.row(0).unwrap().next(),
        Some(Forced {
            possible: dates(0, 1),
            common: None
        })
    );
}

#[test]
fn separate_dates_may_not_share_one_history() {
    let table = Table {
        priors: 2,
        laters: 2,
    };
    let analysis = table.analyze(&[(pair(0, 0), Forbidden)]).unwrap();
    let histories = analysis.within(2).unwrap();
    let full = analysis.within(u32::MAX).unwrap();
    let at = |t| full.witness(&[(pair(0, 1), Every(dates(t, t)))]).unwrap();
    assert!(at(u32::MAX - 1).is_some());
    assert!(at(u32::MAX).is_none());
    let both = [
        (pair(0, 1), Every(dates(1, 1))),
        (pair(1, 0), Every(dates(1, 1))),
    ];
    for request in &both {
        assert!(histories.witness(&[*request]).unwrap().is_some());
    }
    assert!(histories.witness(&both).unwrap().is_none());
}

#[test]
fn unknown_invalid_and_contradictory_are_distinct_even_at_the_end_cuts() {
    let table = Table {
        priors: 1,
        laters: 1,
    };
    let only = pair(0, 0);
    let outside = pair(1, 0);
    let empty = table.analyze(&[]).unwrap();
    let zero = empty.within(0).unwrap();
    assert_eq!(
        zero.row(0).unwrap().next(),
        Some(Forced {
            possible: dates(0, 0),
            common: Some(dates(0, 0))
        })
    );
    assert!(zero.row(1).is_none());
    assert_eq!(
        zero.witness(&[(outside, Every(dates(0, 0)))]).unwrap_err(),
        RequestError::Outside(outside)
    );
    let full = empty.within(u32::MAX).unwrap();
    assert_eq!(full.row(0).unwrap().next(), Some(Open(dates(0, u32::MAX))));
    for range in [dates(1, 0), dates(0, 1)] {
        for request in [Any(range), Every(range)] {
            assert_eq!(
                zero.witness(&[(only, request)]).unwrap_err(),
                RequestError::InvalidDates {
                    pair: only,
                    request
                }
            );
        }
    }
    assert_eq!(
        table.analyze(&[(outside, Required)]).unwrap_err(),
        EvidenceError::Outside(outside)
    );
    let later_outside = pair(0, 1);
    assert_eq!(
        table.analyze(&[(later_outside, Forbidden)]).unwrap_err(),
        EvidenceError::Outside(later_outside)
    );
    let conflict = [(only, Forbidden), (only, Required)];
    let EvidenceError::Cycle(trace) = table.analyze(&conflict).unwrap_err() else {
        panic!()
    };
    assert_eq!(check_trace(&conflict, &trace, true), 1);
    for (priors, laters) in [(0, 0), (0, 1), (1, 0)] {
        let analysis = Table { priors, laters }.analyze(&[]).unwrap();
        let histories = analysis.within(0).unwrap();
        assert_eq!(
            histories.row(0).map(|row| row.len()),
            (priors > 0).then_some(0)
        );
    }
}

#[test]
fn long_alternating_chain_is_stack_safe_and_cannot_wrap_at_the_last_report() {
    let table = Table {
        priors: u16::MAX,
        laters: u16::MAX,
    };
    let mut chain = Vec::new();
    for i in 0..u16::MAX {
        chain.push((pair(i, i), Forbidden));
        if i + 1 < u16::MAX {
            chain.push((pair(i + 1, i), Required));
        }
    }
    let analysis = table.analyze(&chain).unwrap();
    let minimum = u32::from(u16::MAX);
    assert_eq!(analysis.within(minimum - 1).unwrap_err(), chain);
    let full = analysis.within(u32::MAX).unwrap();
    let request = [(pair(0, 1), Every(dates(u32::MAX, u32::MAX)))];
    assert!(full.witness(&request).unwrap().is_none());
    chain.push((pair(0, u16::MAX - 1), Required));
    assert_eq!(
        table.analyze(&chain).unwrap_err(),
        EvidenceError::Cycle(chain)
    );
}

#[test]
fn local_certificate_rejects_feasible_but_unexplained_slack() {
    let table = Table {
        priors: 2,
        laters: 2,
    };
    let evidence = [(pair(0, 0), Forbidden), (pair(1, 0), Required)];
    let requests = [(pair(0, 1), Every(dates(0, 1)))];
    let certifies = |levels| table.certifies_least(&History { levels }, 3, &evidence, &requests);
    assert!(certifies(vec![1, 2, 2, 0]));
    assert!(!certifies(vec![1, 3, 2, 0]));
    assert!(!certifies(vec![1, 3, 3, 0]));
    assert!(!certifies(vec![2, 3, 3, 0]));
    assert!(!certifies(vec![0, 1, 1, 0]));
    assert!(!certifies(vec![1, 2, 2, 1]));
    assert!(!certifies(vec![1, 2, 2]));
}

#[test]
fn every_proper_subset_of_an_undated_cycle_can_fit() {
    for size in 2..=12 {
        let table = Table {
            priors: size,
            laters: size,
        };
        let mut claims: Vec<_> = (0..size)
            .map(|i| (pair(i, (i + 1) % size), Forbidden))
            .collect();
        claims.extend((0..size).map(|i| (pair(i, i), Required)));
        let EvidenceError::Cycle(trace) = table.analyze(&claims).unwrap_err() else {
            panic!()
        };
        assert_eq!(check_trace(&claims, &trace, true), u32::from(size));
        for omitted in usize::from(size)..claims.len() {
            let mut subset = claims.clone();
            subset.swap_remove(omitted);
            let open = table.analyze(&subset).unwrap();
            assert_eq!(open.minimum, u32::from(size));
        }
    }
}

#[test]
fn two_adjacent_dates_per_request_can_require_the_entire_chain() {
    for size in 2..=12 {
        let table = Table {
            priors: size,
            laters: size,
        };
        let evidence = (0..size - 1)
            .map(|i| (pair(i, i + 1), Forbidden))
            .collect::<Vec<_>>();
        let analysis = table.analyze(&evidence).unwrap();
        let reports = u32::from(size);
        let histories = analysis.within(reports).unwrap();
        let requests = (0..size)
            .map(|i| {
                let t = u32::from(i);
                (pair(i, i), Any(dates(t.max(1), (t + 1).min(reports - 1))))
            })
            .collect::<Vec<_>>();
        assert!(histories.witness(&requests).unwrap().is_none());
        for omitted in 0..requests.len() {
            let mut subset = requests.clone();
            subset.swap_remove(omitted);
            let witness = histories.witness(&subset).unwrap().unwrap();
            assert!(table.certifies_least(&witness, reports, &evidence, &subset));
        }
    }
}

#[test]
fn overlapping_endpoints_do_not_make_a_forbidden_pair_possible() {
    let table = Table {
        priors: 1,
        laters: 1,
    };
    let evidence = [(pair(0, 0), Forbidden)];
    let analysis = table.analyze(&evidence).unwrap();
    let histories = analysis.within(1).unwrap();
    assert!(
        histories
            .witness(&[(pair(0, 0), Any(dates(0, 1)))])
            .unwrap()
            .is_none()
    );
}

proptest! {
    #[test]
    fn simultaneous_dates_match_direct_search_under_duplicates_and_reordering(
        reports in 0..=4_u32,
        source in prop::array::uniform5(0..=4_u32),
        mask in 0..64_u8,
        proposed in prop::collection::vec((0..2_u16, 0..3_u16, 0..=4_u32, 0..=4_u32, any::<bool>()), 0..=5),
    ) {
        let table = Table { priors: 2, laters: 3 };
        let radix = reports + 1;
        let source = source.map(|x| x % radix);
        let evidence: Vec<_> = (0..6).filter(|i| mask & (1 << i) != 0).map(|i| {
            let possible = source[2 + usize::from(i % 3)] <= source[usize::from(i / 3)];
            (pair(i / 3, i % 3), if possible { Required } else { Forbidden })
        }).collect();
        let requests: Vec<_> = proposed.iter().map(|&(p, l, a, b, one)| {
            let (x,y) = (a % radix, b % radix);
            let range = dates(x.min(y), x.max(y));
            (pair(p, l), if one { Any(range) } else { Every(range) })
        }).collect();
        let expected = (0..radix.pow(5)).any(|mut code| {
            let levels: [u32; 5] = std::array::from_fn(|_| {
                let level = code % radix;
                code /= radix;
                level
            });
            let accepts = |cell: Pair, date: u32| {
                levels[2 + usize::from(cell.later)] <= date && date <= levels[usize::from(cell.prior)]
            };
            evidence.iter().all(|&(cell, fact)| {
                (0..=reports).any(|d| accepts(cell, d)) == (fact == Required)
            }) && requests.iter().all(|&(cell, request)| match request {
                Every(r) => (r.first..=r.last).all(|d| accepts(cell, d)),
                Any(r) => (r.first..=r.last).any(|d| accepts(cell, d)),
            })
        });
        let repeated = evidence.iter().rev().chain(&evidence).copied().collect::<Vec<_>>();
        let original = table.analyze(&evidence).unwrap();
        let again = table.analyze(&repeated).unwrap();
        prop_assert_eq!(original.minimum, again.minimum);
        for analysis in [&original, &again] {
            let histories = analysis.within(reports).unwrap();
            let witness = histories.witness(&requests).unwrap();
            prop_assert_eq!(witness.is_some(), expected);
            if let Some(history) = witness {
                prop_assert!(table.certifies_least(&history, reports, &evidence, &requests));
            }
        }
    }
}
