use super::{
    DeletionSquare, SceneContributions, SceneDeletionFit, SceneDeletionTable,
    deletion_square_balanced, fit_scene_contributions,
};

use DeletionSquare::{
    FirstSecondWithThird, FirstSecondWithoutThird, FirstThirdWithSecond, FirstThirdWithoutSecond,
    SecondThirdWithFirst, SecondThirdWithoutFirst,
};
use SceneDeletionFit::{Fits, NonAdditive};

const SQUARES: [DeletionSquare; 6] = [
    FirstSecondWithoutThird,
    FirstSecondWithThird,
    FirstThirdWithoutSecond,
    FirstThirdWithSecond,
    SecondThirdWithoutFirst,
    SecondThirdWithFirst,
];

const fn table(rows: [i16; 8]) -> SceneDeletionTable {
    let [
        empty,
        first,
        second,
        first_second,
        third,
        first_third,
        second_third,
        all,
    ] = rows;
    SceneDeletionTable {
        empty,
        first,
        second,
        third,
        first_second,
        first_third,
        second_third,
        all,
    }
}

const fn canonical_contributions(rows: [i32; 8]) -> SceneContributions {
    let [baseline, first, second, _, third, ..] = rows;
    SceneContributions {
        baseline,
        first: first - baseline,
        second: second - baseline,
        third: third - baseline,
    }
}

const fn reconstruct(contributions: SceneContributions) -> [i32; 8] {
    let SceneContributions {
        baseline,
        first,
        second,
        third,
    } = contributions;
    [
        baseline,
        baseline + first,
        baseline + second,
        baseline + first + second,
        baseline + third,
        baseline + first + third,
        baseline + second + third,
        baseline + first + second + third,
    ]
}

const fn square_violates(rows: [i32; 8], square: DeletionSquare) -> bool {
    const FIRST: usize = 0b001;
    const SECOND: usize = 0b010;
    const THIRD: usize = 0b100;
    let (first, second, context) = match square {
        FirstSecondWithoutThird => (FIRST, SECOND, 0),
        FirstSecondWithThird => (FIRST, SECOND, THIRD),
        FirstThirdWithoutSecond => (FIRST, THIRD, 0),
        FirstThirdWithSecond => (FIRST, THIRD, SECOND),
        SecondThirdWithoutFirst => (SECOND, THIRD, 0),
        SecondThirdWithFirst => (SECOND, THIRD, FIRST),
    };
    rows[context | first | second] - rows[context | second] != rows[context | first] - rows[context]
}

#[test]
fn constant_observations_fit_zero_contributions() {
    for baseline in [i16::MIN, -4, 0, i16::MAX] {
        assert_eq!(
            fit_scene_contributions(table([baseline; 8])),
            Fits(SceneContributions {
                baseline: i32::from(baseline),
                first: 0,
                second: 0,
                third: 0,
            }),
        );
    }
}

#[test]
fn negative_observations_fit_signed_contributions() {
    assert_eq!(
        fit_scene_contributions(table([-5, -9, -2, -6, -7, -11, -4, -8])),
        Fits(SceneContributions {
            baseline: -5,
            first: -4,
            second: 3,
            third: -2,
        }),
    );
}

#[test]
fn redundant_disclosure_breaks_context_independence() {
    let deletion_table = table([0, 1, 1, 1, 0, 1, 1, 1]);
    assert_eq!(deletion_table.all, deletion_table.second_third);
    assert_eq!(deletion_table.all, deletion_table.first_third);
    assert_ne!(deletion_table.all, deletion_table.third);
    assert_eq!(
        fit_scene_contributions(deletion_table),
        NonAdditive(FirstSecondWithoutThird),
    );
}

#[test]
fn the_full_version_can_reveal_an_interaction() {
    assert_eq!(
        fit_scene_contributions(SceneDeletionTable {
            all: 1,
            ..table([0; 8])
        }),
        NonAdditive(FirstSecondWithThird),
    );
}

#[test]
fn square_sums_do_not_wrap_at_i16_extremes() {
    let min = i16::MIN;
    let max = i16::MAX;
    assert!(deletion_square_balanced(min, max, min, max));
    assert!(!deletion_square_balanced(min, 0, 0, min));
    assert!(!deletion_square_balanced(max, -1, -1, max));
}

#[test]
fn singleton_increments_can_exceed_i16() {
    let extremes = [(i16::MIN, i16::MAX, 65_535), (i16::MAX, i16::MIN, -65_535)];
    for (baseline, first, contribution) in extremes {
        assert_eq!(
            fit_scene_contributions(table([
                baseline, first, baseline, first, baseline, first, baseline, first
            ])),
            Fits(SceneContributions {
                baseline: i32::from(baseline),
                first: contribution,
                second: 0,
                third: 0,
            }),
        );
    }
}

#[test]
fn every_small_table_matches_canonical_reconstruction() {
    let observations = [-1, 0, 1];
    for mut code in 0..observations.len().pow(8) {
        let rows = std::array::from_fn(|_| {
            let value = observations[code % observations.len()];
            code /= observations.len();
            value
        });
        let widened = rows.map(i32::from);
        let canonical = canonical_contributions(widened);

        match fit_scene_contributions(table(rows)) {
            Fits(actual) => {
                assert_eq!(actual, canonical, "{rows:?}");
                assert_eq!(reconstruct(actual), widened, "{rows:?}");
            }
            NonAdditive(square) => {
                assert_ne!(reconstruct(canonical), widened, "{rows:?}");
                let first_violation = SQUARES
                    .into_iter()
                    .find(|&candidate| square_violates(widened, candidate));
                assert_eq!(first_violation, Some(square), "{rows:?}");
            }
        }
    }
}
