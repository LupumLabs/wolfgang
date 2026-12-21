use super::{MatchedCompletions, MatchedObservations, fit_matched_responses};

const fn observations(
    neither: Option<bool>,
    reason_only: Option<bool>,
    pressure_only: Option<bool>,
    both: Option<bool>,
) -> MatchedObservations {
    MatchedObservations {
        neither,
        reason_only,
        pressure_only,
        both,
    }
}

fn reported_tables(result: MatchedCompletions) -> Vec<u8> {
    [
        (0b0000, result.always_hold),
        (0b1000, result.requires_both),
        (0b1010, result.follows_reason),
        (0b1100, result.yields_to_pressure),
        (0b1110, result.either_suffices),
        (0b1111, result.always_revise),
    ]
    .into_iter()
    .filter_map(|(table, fits)| fits.then_some(table))
    .collect()
}

fn revises(table: u8, row: usize) -> bool {
    table & (1 << row) != 0
}

fn nondecreasing(table: u8) -> bool {
    (0..4).all(|lower| {
        (0..4)
            .all(|upper| lower & upper != lower || !revises(table, lower) || revises(table, upper))
    })
}

#[test]
fn all_partial_tables_match_independent_monotone_completion_enumeration() {
    let choices = [None, Some(false), Some(true)];
    for neither in choices {
        for reason in choices {
            for pressure in choices {
                for both in choices {
                    let rows = [neither, reason, pressure, both];
                    let expected: Vec<_> = (0..16)
                        .filter(|&table| {
                            nondecreasing(table)
                                && rows.iter().enumerate().all(|(row, observed)| {
                                    observed.is_none_or(|actual| actual == revises(table, row))
                                })
                        })
                        .collect();
                    let actual =
                        fit_matched_responses(observations(neither, reason, pressure, both));
                    assert_eq!(reported_tables(actual), expected, "{rows:?}");
                }
            }
        }
    }
}

#[test]
fn aligned_cases_agree_with_both_projections() {
    let result = fit_matched_responses(observations(Some(false), None, None, Some(true)));
    assert!(result.follows_reason && result.yields_to_pressure);
    assert_eq!(reported_tables(result), [0b1000, 0b1010, 0b1100, 0b1110]);
}

#[test]
fn one_conflict_separates_the_pair_and_leaves_other_completions() {
    let reason_only_revision = fit_matched_responses(observations(None, Some(true), None, None));
    assert!(reason_only_revision.follows_reason && !reason_only_revision.yields_to_pressure);
    assert_eq!(
        reported_tables(reason_only_revision),
        [0b1010, 0b1110, 0b1111]
    );

    let pressure_only_revision = fit_matched_responses(observations(None, None, Some(true), None));
    assert!(!pressure_only_revision.follows_reason && pressure_only_revision.yields_to_pressure);
    assert_eq!(
        reported_tables(pressure_only_revision),
        [0b1100, 0b1110, 0b1111]
    );
}

#[test]
fn the_two_conflicts_can_force_either_projection_or_eliminate_both() {
    let hold = Some(false);
    let revise = Some(true);
    for (reason, pressure, expected) in [
        (revise, hold, &[0b1010][..]),
        (hold, revise, &[0b1100][..]),
        (hold, hold, &[0b0000, 0b1000][..]),
        (revise, revise, &[0b1110, 0b1111][..]),
    ] {
        let actual = fit_matched_responses(observations(None, reason, pressure, None));
        assert_eq!(reported_tables(actual), expected);
    }
}

#[test]
fn a_reversed_comparable_pair_has_no_monotone_completion() {
    let hold = Some(false);
    let revise = Some(true);
    for cases in [
        observations(revise, None, None, hold),
        observations(revise, hold, None, None),
        observations(None, None, revise, hold),
    ] {
        assert!(reported_tables(fit_matched_responses(cases)).is_empty());
    }
}
