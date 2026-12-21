use std::ops::RangeInclusive;

use super::{
    QuotaAllocation, QuotaRecipient, QuotaShare, QuotaTotals, quota_increment_valid,
    quota_obstruction_valid, quota_share, quota_share_fits, quota_short, quota_totals, quota_valid,
};

use QuotaRecipient::{First, Fourth, Second, Third};

const RECIPIENTS: [QuotaRecipient; 4] = [First, Second, Third, Fourth];
const WEIGHTS: [u16; 4] = [1, 1, 2, 2];

fn allocation(weights: [u16; 4], awards: [u16; 4]) -> QuotaAllocation {
    let [first, second, third, fourth] = std::array::from_fn(|index| QuotaShare {
        weight: weights[index],
        awards: awards[index],
    });
    QuotaAllocation {
        first,
        second,
        third,
        fourth,
    }
}

fn certified_receivers(allocation: QuotaAllocation) -> [bool; 4] {
    RECIPIENTS.map(|recipient| quota_increment_valid(allocation, recipient))
}

fn next_shortages(allocation: QuotaAllocation) -> [bool; 4] {
    let totals = quota_totals(allocation, true);
    RECIPIENTS.map(|recipient| quota_short(quota_share(allocation, recipient), totals))
}

fn has_obstruction(allocation: QuotaAllocation) -> bool {
    RECIPIENTS.into_iter().any(|left| {
        RECIPIENTS
            .into_iter()
            .any(|right| quota_obstruction_valid(allocation, left, right))
    })
}

#[test]
fn at_the_same_house_two_shortages_block_only_one_allocation() {
    let blocked = allocation(WEIGHTS, [1, 1, 0, 0]);
    let extendable = allocation(WEIGHTS, [0, 0, 1, 1]);
    assert!(quota_valid(blocked));
    assert!(quota_valid(extendable));
    assert_eq!(
        quota_totals(blocked, false),
        quota_totals(extendable, false)
    );
    assert_eq!(next_shortages(blocked), [false, false, true, true]);
    assert_eq!(certified_receivers(blocked), [false; 4]);
    assert!(quota_obstruction_valid(blocked, Third, Fourth));
    assert!(quota_obstruction_valid(blocked, Fourth, Third));
    assert!(!quota_obstruction_valid(blocked, Third, Third));
    assert!(!quota_obstruction_valid(blocked, Fourth, Fourth));
    assert!(!quota_obstruction_valid(blocked, First, Third));

    assert_eq!(next_shortages(extendable), [false; 4]);
    assert_eq!(certified_receivers(extendable), [true, true, false, false]);
    assert!(!has_obstruction(extendable));
}

#[test]
fn one_shortage_forces_the_receiver() {
    let case = allocation(WEIGHTS, [1, 0, 0, 1]);
    assert!(quota_valid(case));
    assert_eq!(next_shortages(case), [false, false, true, false]);
    assert_eq!(certified_receivers(case), [false, false, true, false]);
    assert!(!has_obstruction(case));
}

#[test]
fn unbalanced_quotas_can_force_the_heaviest_receiver() {
    let case = allocation([1, 2, 3, 7], [0, 0, 1, 0]);
    assert!(quota_valid(case));
    assert_eq!(next_shortages(case), [false, false, false, true]);
    assert_eq!(certified_receivers(case), [false, false, false, true]);
    assert!(!has_obstruction(case));
}

#[test]
fn upper_quotas_can_exclude_receivers_with_no_shortage() {
    let case = allocation([1, 1, 1, 5], [0, 0, 1, 4]);
    assert!(quota_valid(case));
    assert_eq!(next_shortages(case), [false; 4]);
    assert_eq!(certified_receivers(case), [true, true, false, false]);
    assert!(!has_obstruction(case));
}

#[test]
fn zero_house_can_award_any_recipient() {
    let case = allocation(WEIGHTS, [0; 4]);
    assert!(quota_valid(case));
    assert_eq!(certified_receivers(case), [true; 4]);
    assert!(!has_obstruction(case));
}

#[test]
fn each_weight_must_be_positive() {
    for weights in [[1, 1, 2, 0], [0; 4]] {
        let case = allocation(weights, [0; 4]);
        assert!(!quota_valid(case));
        assert_eq!(certified_receivers(case), [false; 4]);
        assert!(!has_obstruction(case));
    }
}

#[test]
fn both_certificates_require_current_quota_validity() {
    let could_repair = allocation(WEIGHTS, [0, 0, 1, 2]);
    assert!(quota_valid(allocation(WEIGHTS, [1, 0, 1, 2])));
    assert!(!quota_valid(could_repair));
    assert_eq!(certified_receivers(could_repair), [false; 4]);
    assert!(!has_obstruction(could_repair));

    let two_short = allocation(WEIGHTS, [3, 0, 0, 0]);
    assert_eq!(next_shortages(two_short), [false, false, true, true]);
    assert!(!quota_valid(two_short));
    assert_eq!(certified_receivers(two_short), [false; 4]);
    assert!(!has_obstruction(two_short));
}

#[test]
fn full_width_totals_allow_a_recipient_to_pass_u16_max() {
    let case = allocation([u16::MAX; 4], [u16::MAX; 4]);
    assert_eq!(
        quota_totals(case, false),
        QuotaTotals {
            weight: 262_140,
            awards: 262_140,
        },
    );
    assert_eq!(
        quota_totals(case, true),
        QuotaTotals {
            weight: 262_140,
            awards: 262_141,
        },
    );
    assert!(quota_valid(case));
    assert_eq!(next_shortages(case), [false; 4]);
    assert_eq!(certified_receivers(case), [true; 4]);
    assert!(!has_obstruction(case));
}

#[test]
fn scaled_share_checks_accept_arbitrary_u32_totals() {
    let totals = QuotaTotals {
        weight: u32::MAX,
        awards: u32::MAX,
    };
    let share = QuotaShare {
        weight: u16::MAX,
        awards: u16::MAX,
    };
    assert!(quota_share_fits(share, totals, false));
    assert!(!quota_share_fits(share, totals, true));
    assert!(!quota_short(share, totals));

    let below = QuotaShare {
        awards: u16::MAX - 1,
        ..share
    };
    assert!(!quota_share_fits(below, totals, false));
    assert!(quota_share_fits(below, totals, true));
    assert!(quota_short(below, totals));
}

fn oracle_bounds(weights: [u16; 4], house: u64) -> [RangeInclusive<u64>; 4] {
    let weight_sum: u64 = weights.into_iter().map(u64::from).sum();
    weights.map(|weight| {
        let numerator = house * u64::from(weight);
        numerator / weight_sum..=numerator.div_ceil(weight_sum)
    })
}

fn oracle_valid(weights: [u16; 4], awards: [u64; 4]) -> bool {
    !weights.contains(&0)
        && oracle_bounds(weights, awards.iter().sum())
            .iter()
            .zip(awards)
            .all(|(bounds, award)| bounds.contains(&award))
}

fn small_rows() -> Vec<[u16; 4]> {
    let mut rows = Vec::new();
    for first in 0..=3 {
        for second in 0..=3 {
            for third in 0..=3 {
                for fourth in 0..=3 {
                    rows.push([first, second, third, fourth]);
                }
            }
        }
    }
    rows
}

#[test]
fn exhaustive_small_allocations_match_floor_and_ceiling() {
    let rows = small_rows();
    for &weights in &rows {
        for &awards in &rows {
            let case = allocation(weights, awards);
            let awards = awards.map(u64::from);
            let valid = oracle_valid(weights, awards);
            assert_eq!(quota_valid(case), valid, "{case:?}");

            let shortages = if valid {
                let bounds = oracle_bounds(weights, awards.iter().sum::<u64>() + 1);
                std::array::from_fn(|index| awards[index] < *bounds[index].start())
            } else {
                [false; 4]
            };
            if valid {
                assert_eq!(next_shortages(case), shortages, "{case:?}");
            }

            let mut extends = false;
            let mut obstructed = false;
            for (index, recipient) in RECIPIENTS.into_iter().enumerate() {
                let mut updated = awards;
                updated[index] += 1;
                let accepted = quota_increment_valid(case, recipient);
                assert_eq!(
                    accepted,
                    valid && oracle_valid(weights, updated),
                    "{case:?}, {recipient:?}",
                );
                extends |= accepted;

                for (other_index, other) in RECIPIENTS.into_iter().enumerate() {
                    let blocked = quota_obstruction_valid(case, recipient, other);
                    assert_eq!(
                        blocked,
                        index != other_index && shortages[index] && shortages[other_index],
                        "{case:?}, {recipient:?}, {other:?}",
                    );
                    obstructed |= blocked;
                }
            }
            assert_eq!(extends, valid && !obstructed, "{case:?}");
        }
    }
}
