use super::{
    ResourcePlan, ResourceStep, ResourceSummary, resource_replay, resource_replay_equivalent,
    resource_summary, resource_summary_replay,
};

const IDENTITY: (u16, u16) = (0, 0);
const SMALL_PLAN_STARTS: [u32; 10] = [0, 1, 2, 3, 4, 5, 6, 7, 8, u32::MAX];

const fn plan(
    (first_take, first_give): (u16, u16),
    (second_take, second_give): (u16, u16),
) -> ResourcePlan {
    ResourcePlan {
        first: ResourceStep {
            take: first_take,
            give: first_give,
        },
        second: ResourceStep {
            take: second_take,
            give: second_give,
        },
    }
}

fn assert_replays(plan: ResourcePlan, starting: u32, ending: Option<u64>) {
    assert_eq!(
        resource_replay(plan, starting),
        ending,
        "{plan:?} {starting}"
    );
    assert_eq!(
        resource_summary_replay(resource_summary(plan), starting),
        ending,
        "{plan:?} {starting}",
    );
}

#[test]
fn a_give_cannot_fund_its_own_take() {
    let first_short = plan((5, 9), (2, 1));
    assert_replays(first_short, 4, None);
    assert_replays(first_short, 5, Some(8));

    let second_short = plan((2, 1), (4, 6));
    assert_replays(second_short, 4, None);
    assert_replays(second_short, 5, Some(6));
}

#[test]
fn the_minimum_can_be_the_full_sum_of_both_takes() {
    let case = plan((u16::MAX, 0), (u16::MAX, 0));
    let minimum = 2 * u32::from(u16::MAX);
    assert_eq!(
        resource_summary(case),
        ResourceSummary {
            minimum,
            final_at_minimum: 0,
        },
    );
    assert_replays(case, minimum - 1, None);
    assert_replays(case, minimum, Some(0));
    assert_replays(case, minimum + 1, Some(1));
}

#[test]
fn the_widest_start_can_receive_both_maximum_gives() {
    let case = plan((0, u16::MAX), (0, u16::MAX));
    let total_give = 2 * u32::from(u16::MAX);
    assert_eq!(
        resource_summary(case),
        ResourceSummary {
            minimum: 0,
            final_at_minimum: total_give,
        },
    );
    assert_replays(case, 0, Some(u64::from(total_give)));
    assert_replays(
        case,
        u32::MAX,
        Some(u64::from(u32::MAX) + u64::from(total_give)),
    );
}

#[test]
fn raw_summaries_use_full_width_fields() {
    let summary = ResourceSummary {
        minimum: 1,
        final_at_minimum: u32::MAX,
    };
    assert_eq!(resource_summary_replay(summary, 0), None);
    assert_eq!(
        resource_summary_replay(summary, 1),
        Some(u64::from(u32::MAX)),
    );
    assert_eq!(
        resource_summary_replay(summary, u32::MAX),
        Some(2 * u64::from(u32::MAX) - 1),
    );

    let summary = ResourceSummary {
        minimum: u32::MAX,
        final_at_minimum: 0,
    };
    assert_eq!(resource_summary_replay(summary, u32::MAX - 1), None);
    assert_eq!(resource_summary_replay(summary, u32::MAX), Some(0));
}

#[test]
fn same_net_can_require_different_starting_stock() {
    let held = plan((3, 3), IDENTITY);
    let identity = plan(IDENTITY, IDENTITY);
    assert_replays(held, 3, Some(3));
    assert_replays(identity, 3, Some(3));
    assert_replays(held, 0, None);
    assert_replays(identity, 0, Some(0));
    assert!(!resource_replay_equivalent(held, identity));
}

#[test]
fn same_minimum_can_leave_different_stock() {
    let costs_stock = plan((2, 1), IDENTITY);
    let gains_stock = plan((2, 3), IDENTITY);
    assert_replays(costs_stock, 1, None);
    assert_replays(gains_stock, 1, None);
    assert_replays(costs_stock, 2, Some(1));
    assert_replays(gains_stock, 2, Some(3));
    assert!(!resource_replay_equivalent(costs_stock, gains_stock));
}

#[test]
fn reordering_can_change_the_minimum() {
    let early_income = plan((0, 3), (4, 2));
    let late_income = plan((4, 2), (0, 3));
    assert_replays(early_income, 1, Some(2));
    assert_replays(late_income, 1, None);
    assert_replays(early_income, 4, Some(5));
    assert_replays(late_income, 4, Some(5));
    assert!(!resource_replay_equivalent(early_income, late_income));
}

#[test]
fn identity_padding_preserves_replay() {
    let first = plan((4, 8), IDENTITY);
    let second = plan(IDENTITY, (4, 8));
    assert_replays(first, 3, None);
    assert_replays(second, 3, None);
    assert_replays(first, 4, Some(8));
    assert_replays(second, 4, Some(8));
    assert!(resource_replay_equivalent(first, second));
}

#[test]
fn different_intermediate_stocks_can_have_the_same_summary() {
    let left = plan((2, 3), (1, 1));
    let right = plan((2, 1), (0, 2));
    assert_replays(plan((2, 3), IDENTITY), 2, Some(3));
    assert_replays(plan((2, 1), IDENTITY), 2, Some(1));
    let summary = ResourceSummary {
        minimum: 2,
        final_at_minimum: 3,
    };
    assert_eq!(resource_summary(left), summary);
    assert_eq!(resource_summary(right), summary);
    assert!(resource_replay_equivalent(left, right));
}

fn signed_replay(plan: ResourcePlan, starting: u32) -> Option<u64> {
    let deltas = [
        -i64::from(plan.first.take),
        i64::from(plan.first.give),
        -i64::from(plan.second.take),
        i64::from(plan.second.give),
    ];
    let mut stock = i64::from(starting);
    for delta in deltas {
        stock += delta;
        if stock < 0 {
            return None;
        }
    }
    u64::try_from(stock).ok()
}

fn small_plans() -> Vec<ResourcePlan> {
    let mut plans = Vec::new();
    for first_take in 0..=3 {
        for first_give in 0..=3 {
            for second_take in 0..=3 {
                for second_give in 0..=3 {
                    plans.push(plan((first_take, first_give), (second_take, second_give)));
                }
            }
        }
    }
    plans
}

#[test]
fn exhaustive_small_plans_match_the_signed_replay_oracle() {
    for plan in small_plans() {
        let outcomes = SMALL_PLAN_STARTS.map(|starting| signed_replay(plan, starting));
        let first_success = outcomes.iter().position(Option::is_some).unwrap();
        let summary = ResourceSummary {
            minimum: SMALL_PLAN_STARTS[first_success],
            final_at_minimum: u32::try_from(outcomes[first_success].unwrap()).unwrap(),
        };
        assert_eq!(resource_summary(plan), summary, "{plan:?}");
        for (starting, expected) in SMALL_PLAN_STARTS.into_iter().zip(outcomes) {
            assert_replays(plan, starting, expected);
        }
    }
}

#[test]
fn exhaustive_small_plan_pairs_match_the_signed_replay_oracle() {
    // Καθʼ ἑκάστην πρᾶξιν ἀφαιρεῖται ἕως τριῶν, ὥστε ἓξ ἀρκεῖ πάσῃ τάξει.
    let outcomes: Vec<_> = small_plans()
        .into_iter()
        .map(|plan| {
            (
                plan,
                SMALL_PLAN_STARTS.map(|starting| signed_replay(plan, starting)),
            )
        })
        .collect();
    for &(left, left_outcomes) in &outcomes {
        for &(right, right_outcomes) in &outcomes {
            assert_eq!(
                resource_replay_equivalent(left, right),
                left_outcomes == right_outcomes,
                "{left:?} {right:?}",
            );
        }
    }
}
