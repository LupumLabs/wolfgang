use std::collections::BTreeMap;

use super::{
    HonourBenchmark, HonourBenchmarks, HonourComparison, honour_benchmarks_agree,
    honour_erasure_conflicts, honour_exceeds,
};

use HonourBenchmark::{Fitting, Most};

const SMALL_AMOUNTS: [u32; 4] = [0, 1, 2, 3];
const TAGS: [HonourBenchmark; 2] = [Most, Fitting];
const BENCHMARKS: HonourBenchmarks = HonourBenchmarks {
    most: 1,
    fitting: 3,
};

const fn compare(amount: u32, benchmark: HonourBenchmark) -> HonourComparison {
    HonourComparison { amount, benchmark }
}

fn small_comparisons() -> [HonourComparison; 8] {
    std::array::from_fn(|index| compare(SMALL_AMOUNTS[index / 2], TAGS[index % 2]))
}

fn in_disagreement_band(benchmarks: HonourBenchmarks, amount: u32) -> bool {
    benchmarks.most.min(benchmarks.fitting) < amount
        && amount <= benchmarks.most.max(benchmarks.fitting)
}

fn amount_readback(
    benchmarks: HonourBenchmarks,
    comparisons: &[HonourComparison],
) -> Option<BTreeMap<u32, bool>> {
    let mut readback = BTreeMap::new();
    for &comparison in comparisons {
        let verdict = honour_exceeds(benchmarks, comparison);
        if readback
            .insert(comparison.amount, verdict)
            .is_some_and(|seen| seen != verdict)
        {
            return None;
        }
    }
    Some(readback)
}

#[test]
fn agreement_and_conflict_match_the_disagreement_band() {
    let reports = small_comparisons();
    for most in SMALL_AMOUNTS {
        for fitting in SMALL_AMOUNTS {
            let benchmarks = HonourBenchmarks { most, fitting };
            for amount in SMALL_AMOUNTS {
                assert_eq!(
                    honour_exceeds(benchmarks, compare(amount, Most)),
                    most < amount
                );
                assert_eq!(
                    honour_exceeds(benchmarks, compare(amount, Fitting)),
                    fitting < amount
                );
                assert_eq!(
                    honour_benchmarks_agree(benchmarks, amount),
                    !in_disagreement_band(benchmarks, amount),
                    "{benchmarks:?} {amount}",
                );
            }
            for left in reports {
                for right in reports {
                    let conflict = left.amount == right.amount
                        && left.benchmark != right.benchmark
                        && in_disagreement_band(benchmarks, left.amount);
                    assert_eq!(
                        honour_erasure_conflicts(benchmarks, left, right),
                        conflict,
                        "{benchmarks:?} {left:?} {right:?}",
                    );
                }
            }
        }
    }
}

#[test]
fn observed_readback_exists_exactly_when_no_pair_conflicts() {
    let candidates = small_comparisons();
    for most in SMALL_AMOUNTS {
        for fitting in SMALL_AMOUNTS {
            let benchmarks = HonourBenchmarks { most, fitting };
            for mask in u8::MIN..=u8::MAX {
                let observed: Vec<_> = candidates
                    .into_iter()
                    .enumerate()
                    .filter_map(|(index, report)| (mask & (1 << index) != 0).then_some(report))
                    .collect();
                let has_readback = (0..(1 << SMALL_AMOUNTS.len())).any(|answers| {
                    observed.iter().all(|&report| {
                        (answers & (1 << report.amount) != 0) == honour_exceeds(benchmarks, report)
                    })
                });
                let has_conflict = observed.iter().enumerate().any(|(index, &left)| {
                    observed[index + 1..]
                        .iter()
                        .any(|&right| honour_erasure_conflicts(benchmarks, left, right))
                });
                assert_eq!(has_readback, !has_conflict, "{benchmarks:?} {observed:?}");

                let readback = amount_readback(benchmarks, &observed);
                assert_eq!(
                    readback.is_some(),
                    has_readback,
                    "{benchmarks:?} {observed:?}"
                );
                if let Some(answers) = readback {
                    for &report in &observed {
                        assert_eq!(
                            answers.get(&report.amount),
                            Some(&honour_exceeds(benchmarks, report))
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn the_lower_endpoint_agrees_and_the_upper_endpoint_can_disagree() {
    for (benchmarks, lower, upper) in [
        (BENCHMARKS, Most, Fitting),
        (
            HonourBenchmarks {
                most: 3,
                fitting: 1,
            },
            Fitting,
            Most,
        ),
    ] {
        assert!(honour_benchmarks_agree(benchmarks, 1));
        assert!(!honour_exceeds(benchmarks, compare(1, lower)));
        assert!(!honour_benchmarks_agree(benchmarks, 2));
        assert!(!honour_benchmarks_agree(benchmarks, 3));
        assert!(honour_exceeds(benchmarks, compare(3, lower)));
        assert!(!honour_exceeds(benchmarks, compare(3, upper)));
        assert!(honour_benchmarks_agree(benchmarks, 4));
        assert!(honour_exceeds(benchmarks, compare(4, upper)));
    }
}

#[test]
fn equal_benchmarks_agree_at_and_around_the_cutoff() {
    let benchmarks = HonourBenchmarks {
        most: 2,
        fitting: 2,
    };
    for (amount, expected) in [(1, false), (2, false), (3, true)] {
        let reports = TAGS.map(|tag| compare(amount, tag));
        assert!(honour_benchmarks_agree(benchmarks, amount));
        assert_eq!(
            amount_readback(benchmarks, &reports),
            Some(BTreeMap::from([(amount, expected)]))
        );
    }
}

#[test]
fn one_observed_tag_can_support_readback_inside_the_band() {
    let [most, fitting] = TAGS.map(|tag| compare(2, tag));
    assert!(!honour_benchmarks_agree(BENCHMARKS, 2));
    assert_eq!(
        amount_readback(BENCHMARKS, &[most]),
        Some(BTreeMap::from([(2, true)]))
    );
    assert_eq!(
        amount_readback(BENCHMARKS, &[fitting]),
        Some(BTreeMap::from([(2, false)]))
    );
    assert!(honour_erasure_conflicts(BENCHMARKS, most, fitting));
    assert_eq!(amount_readback(BENCHMARKS, &[most, fitting]), None);
}

#[test]
fn a_known_benchmark_supports_readback_across_the_band() {
    let amounts = [1, 2, 3, 4];
    for (tag, verdicts) in [
        (Most, [false, true, true, true]),
        (Fitting, [false, false, false, true]),
    ] {
        let observed = amounts.map(|amount| compare(amount, tag));
        let answers = amounts.into_iter().zip(verdicts).collect();
        assert_eq!(amount_readback(BENCHMARKS, &observed), Some(answers));
    }
}

#[test]
fn empty_observations_and_duplicate_reports_allow_readback() {
    assert_eq!(amount_readback(BENCHMARKS, &[]), Some(BTreeMap::new()));
    let report = compare(2, Most);
    assert!(!honour_erasure_conflicts(BENCHMARKS, report, report));
    assert_eq!(
        amount_readback(BENCHMARKS, &[report, report]),
        Some(BTreeMap::from([(2, true)]))
    );
    assert_eq!(
        amount_readback(BENCHMARKS, &[report, compare(2, Fitting), report]),
        None
    );
}

#[test]
fn different_amounts_can_retain_different_answers() {
    let first = compare(2, Most);
    let second = compare(3, Fitting);
    assert!(honour_exceeds(BENCHMARKS, first));
    assert!(!honour_exceeds(BENCHMARKS, second));
    assert!(!honour_erasure_conflicts(BENCHMARKS, first, second));
    assert_eq!(
        amount_readback(BENCHMARKS, &[first, second]),
        Some(BTreeMap::from([(2, true), (3, false)]))
    );
}

#[test]
fn the_maximum_amount_can_be_in_the_disagreement_band() {
    let maximum = u32::MAX;
    let benchmarks = HonourBenchmarks {
        most: maximum - 1,
        fitting: maximum,
    };
    let most = compare(maximum, Most);
    let fitting = compare(maximum, Fitting);
    assert!(honour_benchmarks_agree(benchmarks, maximum - 1));
    assert!(honour_exceeds(benchmarks, most));
    assert!(!honour_exceeds(benchmarks, fitting));
    assert!(!honour_benchmarks_agree(benchmarks, maximum));
    assert!(honour_erasure_conflicts(benchmarks, most, fitting));

    let equal = HonourBenchmarks {
        most: maximum,
        fitting: maximum,
    };
    assert!(honour_benchmarks_agree(equal, maximum));
    assert_eq!(
        amount_readback(equal, &[most, fitting]),
        Some(BTreeMap::from([(maximum, false)]))
    );
}
