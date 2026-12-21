//! Ἡ ἀπαρίθμησις τοῦ πλέγματος (RQ21 §12.2)· τριάκοντα τρεῖς ἀρχαί, πᾶσαι
//! αἱ νόμιμοι λέξεις μέχρι βάθους τρία. Ὁ θεατὴς ὁ ἐξαγόμενος· ἡ ὁμαδοποίησις
//! κατὰ τὴν ἱστορίαν ἐνθάδε μόνον ἐλέγχει.

use std::collections::{BTreeMap, BTreeSet};

use super::*;

/// Αἱ πέντε δεκταὶ ἐντολαί (§2.1)· (−1, 0), (0, −1), (0, 0), (0, +1), (+1, 0).
pub(super) fn commands() -> [Command; 5] {
    [
        Command {
            aim: Position::Deficiency,
            pull: None,
        },
        Command {
            aim: Position::Mean,
            pull: Some(Direction::Lower),
        },
        Command {
            aim: Position::Mean,
            pull: None,
        },
        Command {
            aim: Position::Mean,
            pull: Some(Direction::Raise),
        },
        Command {
            aim: Position::Excess,
            pull: None,
        },
    ]
}

pub(super) fn grid() -> [Pair; 33] {
    let leans = [-10, -8, -5, -4, -2, 0, 2, 4, 5, 8, 10];
    let firmness = [ratio(0, 1), ratio(1, 2), ratio(1, 1)];
    let mut points = [Pair {
        lean: integer(0),
        firmness: integer(0),
    }; 33];
    for (i, lean) in leans.into_iter().enumerate() {
        for (j, f) in firmness.into_iter().enumerate() {
            points[3 * i + j] = Pair {
                lean: normalize(lean, 10).expect("grid lean"),
                firmness: f,
            };
        }
    }
    points
}

fn code(position: Position) -> i8 {
    match position {
        Position::Deficiency => -1,
        Position::Mean => 0,
        Position::Excess => 1,
    }
}

fn below(left: Ratio, right: Ratio) -> bool {
    less(left, right).expect("small grid comparison")
}

fn key(pair: Pair) -> (i128, i128, i128, i128) {
    (
        pair.lean.num,
        pair.lean.den,
        pair.firmness.num,
        pair.firmness.den,
    )
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Counts {
    histories: usize,
    projection_exact: usize,
    pair_exact: usize,
    initial_exact: usize,
    strip: [usize; 3],
    positive: [usize; 3],
    firm: [usize; 3],
    diameter: Option<Ratio>,
}

/// Ἀληθὲς πάντῃ, ψευδὲς πάντῃ, ἀμφίβολον.
fn tally(slot: &mut [usize; 3], values: &[bool]) {
    if values.iter().all(|value| *value) {
        slot[0] += 1;
    } else if !values.iter().any(|value| *value) {
        slot[1] += 1;
    } else {
        slot[2] += 1;
    }
}

fn depth(levels: usize) -> Counts {
    let curve = defaults();
    let points = grid();
    let zone = curve.dead_zone;
    let floor = sub(integer(0), zone).expect("negated zone");
    let mut counts = Counts::default();
    let alphabet = commands();
    for index in 0..5usize.pow(levels as u32) {
        let mut word = [Command {
            aim: Position::Mean,
            pull: None,
        }; 11];
        let mut rest = index;
        for slot in word.iter_mut().take(levels) {
            *slot = alphabet[rest % 5];
            rest /= 5;
        }
        let len = levels as u8;
        let mut classes: BTreeMap<Vec<i8>, Vec<usize>> = BTreeMap::new();
        let mut outcomes = Vec::new();
        for (k, point) in points.into_iter().enumerate() {
            let run = replay(curve, point, word, len).expect("grid replay");
            let produced: Vec<i8> = run.outcomes[..levels].iter().map(|p| code(*p)).collect();
            classes.entry(produced).or_default().push(k);
            outcomes.push(run.outcomes);
        }
        for members in classes.values() {
            let recorded = outcomes[members[0]];
            let marks = compatible(curve, points, word, recorded, len).expect("marks");
            for (k, mark) in marks.into_iter().enumerate() {
                assert_eq!(mark, members.contains(&k), "O1 marking");
            }
            let image = current_estimate(curve, points, marks, word, len).expect("image");
            let current: Vec<Pair> = image.into_iter().flatten().collect();
            assert_eq!(current.len(), members.len());
            counts.histories += 1;
            let labels: BTreeSet<i8> = current
                .iter()
                .map(|pair| code(project(pair.lean, zone).expect("projection")))
                .collect();
            counts.projection_exact += usize::from(labels.len() == 1);
            let distinct: BTreeSet<_> = current.iter().map(|pair| key(*pair)).collect();
            counts.pair_exact += usize::from(distinct.len() == 1);
            counts.initial_exact += usize::from(members.len() == 1);
            let strip: Vec<bool> = current
                .iter()
                .map(|pair| below(pair.lean, zone) && below(floor, pair.lean))
                .collect();
            tally(&mut counts.strip, &strip);
            let positive: Vec<bool> = current
                .iter()
                .map(|pair| below(integer(0), pair.lean))
                .collect();
            tally(&mut counts.positive, &positive);
            let firm: Vec<bool> = current
                .iter()
                .map(|pair| !below(pair.firmness, ratio(1, 2)))
                .collect();
            tally(&mut counts.firm, &firm);
            let high = current
                .iter()
                .map(|pair| pair.lean)
                .reduce(|a, b| if below(a, b) { b } else { a });
            let low = current
                .iter()
                .map(|pair| pair.lean)
                .reduce(|a, b| if below(a, b) { a } else { b });
            let width = sub(high.expect("high"), low.expect("low")).expect("width");
            counts.diameter = match counts.diameter {
                Some(widest) if !below(widest, width) => Some(widest),
                _ => Some(width),
            };
        }
    }
    counts
}

/// §12.2· 11 / 79 / 479 ἱστορίαι, ἡ νῦν προβολὴ ἀκριβὴς 3 / 51 / 359, τὸ
/// νῦν ζεῦγος ἐν τῷ πλέγματι 0 / 12 / 60, ἡ αὐστηρὰ ζώνη ἀμφίβολος 8 / 28 / 120·
/// ἐν βάθει τρία ἡ βεβαιότης ≥ 1/2 ἀληθὴς 95, ψευδὴς 80, ἀμφίβολος 304.
#[test]
fn the_grid_counts_match_the_report() {
    let expected = [
        Counts {
            histories: 11,
            projection_exact: 3,
            pair_exact: 0,
            initial_exact: 0,
            strip: [1, 2, 8],
            positive: [3, 3, 5],
            firm: [0, 0, 11],
            diameter: Some(ratio(343, 250)),
        },
        Counts {
            histories: 79,
            projection_exact: 51,
            pair_exact: 12,
            initial_exact: 12,
            strip: [25, 26, 28],
            positive: [27, 27, 25],
            firm: [7, 12, 60],
            diameter: Some(ratio(16807, 12500)),
        },
        Counts {
            histories: 479,
            projection_exact: 359,
            pair_exact: 60,
            initial_exact: 60,
            strip: [169, 190, 120],
            positive: [169, 169, 141],
            firm: [95, 80, 304],
            diameter: Some(ratio(823543, 625000)),
        },
    ];
    for (levels, counts) in expected.into_iter().enumerate() {
        assert_eq!(depth(levels + 1), counts, "depth {}", levels + 1);
    }
}
