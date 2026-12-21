use core::fmt::Debug;
use std::collections::{BTreeMap, BTreeSet};

use super::{MarginalCounts, OverlapInterval, attainable_overlap, cohort_overlap};

const MAX_ENUMERATED_POPULATION: u32 = 5;

fn assert_entire_interval(
    population: u32,
    actual: Option<OverlapInterval>,
    expected: Option<&BTreeSet<u32>>,
    counts: impl Debug,
) {
    let actual = actual.map(|OverlapInterval { lower, upper }| {
        assert!(
            lower <= upper && upper <= population,
            "{counts:?} [{lower}, {upper}]"
        );
        (lower..=upper).collect::<BTreeSet<_>>()
    });
    assert_eq!(actual.as_ref(), expected, "{counts:?}");
}

#[test]
fn cohort_overlap_matches_all_small_pair_fibres() {
    for population in 0..=MAX_ENUMERATED_POPULATION {
        let subsets = 0u32..(1 << population);
        let mut observed = BTreeMap::<_, BTreeSet<_>>::new();
        for a in subsets.clone() {
            for c in subsets.clone() {
                observed
                    .entry([a.count_ones(), c.count_ones()])
                    .or_default()
                    .insert((a & c).count_ones());
            }
        }

        for a in 0..=population + 1 {
            for c in 0..=population + 1 {
                assert_entire_interval(
                    population,
                    cohort_overlap(population, a, c),
                    observed.get(&[a, c]),
                    (population, a, c),
                );
            }
        }
    }
}

#[test]
fn attainable_overlap_matches_all_small_triple_fibres() {
    for population in 0..=MAX_ENUMERATED_POPULATION {
        let subsets = 0u32..(1 << population);
        let mut observed = BTreeMap::<_, BTreeSet<_>>::new();
        for a in subsets.clone() {
            for b in subsets.clone() {
                for c in subsets.clone() {
                    let counts = [
                        a.count_ones(),
                        b.count_ones(),
                        c.count_ones(),
                        (a & b).count_ones(),
                        (b & c).count_ones(),
                    ];
                    observed
                        .entry(counts)
                        .or_default()
                        .insert((a & c).count_ones());
                }
            }
        }

        let limit = population + 1;
        for a in 0..=limit {
            for b in 0..=limit {
                for c in 0..=limit {
                    for ab in 0..=limit {
                        for bc in 0..=limit {
                            let counts = MarginalCounts {
                                population,
                                a,
                                b,
                                c,
                                ab,
                                bc,
                            };
                            assert_entire_interval(
                                population,
                                attainable_overlap(counts),
                                observed.get(&[a, b, c, ab, bc]),
                                counts,
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn the_empty_universe_attains_zero() {
    let counts = MarginalCounts {
        population: 0,
        a: 0,
        b: 0,
        c: 0,
        ab: 0,
        bc: 0,
    };
    let zero = Some(OverlapInterval { lower: 0, upper: 0 });
    assert_eq!(cohort_overlap(0, 0, 0), zero);
    assert_eq!(attainable_overlap(counts), zero);
    assert_eq!(attainable_overlap(MarginalCounts { b: 1, ..counts }), None);
}

#[test]
fn impossible_margins_have_no_interval() {
    assert_eq!(cohort_overlap(3, 4, 0), None);
    assert_eq!(cohort_overlap(3, 0, 4), None);

    let counts = MarginalCounts {
        population: 4,
        a: 2,
        b: 2,
        c: 2,
        ab: 1,
        bc: 1,
    };
    for impossible in [
        MarginalCounts { b: 5, ..counts },
        MarginalCounts {
            a: 1,
            ab: 2,
            ..counts
        },
        MarginalCounts {
            c: 1,
            bc: 2,
            ..counts
        },
        MarginalCounts {
            a: 3,
            ab: 3,
            ..counts
        },
        MarginalCounts {
            c: 3,
            bc: 3,
            ..counts
        },
        MarginalCounts { a: 4, ..counts },
        MarginalCounts { c: 4, ..counts },
    ] {
        assert_eq!(attainable_overlap(impossible), None, "{impossible:?}");
    }
}

#[test]
fn overlap_can_be_confined_to_outside_b() {
    let counts = MarginalCounts {
        population: 7,
        a: 3,
        b: 3,
        c: 4,
        ab: 0,
        bc: 2,
    };
    assert_eq!(
        attainable_overlap(counts),
        Some(OverlapInterval { lower: 1, upper: 2 }),
    );
}

#[test]
fn the_lower_bound_includes_zero_when_disjoint_sets_fit() {
    assert_eq!(
        cohort_overlap(7, 3, 4),
        Some(OverlapInterval { lower: 0, upper: 3 }),
    );
}

#[test]
fn the_lower_bound_counts_forced_overlap_in_both_cohorts() {
    let counts = MarginalCounts {
        population: 9,
        a: 7,
        b: 4,
        c: 6,
        ab: 3,
        bc: 3,
    };
    assert_eq!(
        attainable_overlap(counts),
        Some(OverlapInterval { lower: 4, upper: 6 }),
    );
}

#[test]
fn the_upper_bound_uses_the_smaller_set_in_each_cohort() {
    let counts = MarginalCounts {
        population: 10,
        a: 5,
        b: 5,
        c: 5,
        ab: 1,
        bc: 4,
    };
    assert_eq!(
        attainable_overlap(counts),
        Some(OverlapInterval { lower: 0, upper: 2 }),
    );
}

#[test]
fn maximum_population_stays_exact_without_overflow() {
    let maximum = u32::MAX;
    let full = Some(OverlapInterval {
        lower: maximum,
        upper: maximum,
    });
    assert_eq!(cohort_overlap(maximum, maximum, maximum), full);
    assert_eq!(cohort_overlap(maximum - 1, maximum, 0), None);

    let b = maximum / 2;
    let counts = MarginalCounts {
        population: maximum,
        a: maximum,
        b,
        c: maximum,
        ab: b,
        bc: b,
    };
    assert_eq!(attainable_overlap(counts), full);
    assert_eq!(
        attainable_overlap(MarginalCounts {
            a: maximum - 1,
            c: maximum - 2,
            bc: b - 1,
            ..counts
        }),
        Some(OverlapInterval {
            lower: maximum - 3,
            upper: maximum - 2
        }),
    );
    assert_eq!(
        attainable_overlap(MarginalCounts {
            population: maximum - 1,
            ..counts
        }),
        None,
    );
}
