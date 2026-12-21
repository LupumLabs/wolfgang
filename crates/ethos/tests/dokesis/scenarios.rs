//! Ὁ τῆς παραγωγῆς κατάλογος διὰ πάντων τῶν μερῶν, ὁ τῆς RQ47 §8.8 μάρτυς εἰς
//! ἑξήκοντα καὶ τέσσαρας θέσεις, ἡ μονοτονία, τὸ τῆς ἐναντιώσεως ὅριον, καὶ ἡ
//! πλήρης ἐξέτασις τῶν μέχρι ὀκτὼ μερίδων καταλόγων.

use proptest::prelude::*;

use super::*;

fn roster_of(seats: &[Seat]) -> Roster {
    seats
        .iter()
        .zip(0u8..)
        .fold(seating::empty(), |roster, (seat, party)| {
            seating::seated(roster, party, *seat)
        })
}

fn table_of(bits: u64) -> [bool; 64] {
    let mut table = [false; 64];
    for (k, cell) in table.iter_mut().enumerate() {
        *cell = bits >> k & 1 == 1;
    }
    table
}

fn parties(list: &[u8]) -> [bool; 64] {
    let mut table = [false; 64];
    for party in list {
        table[usize::from(*party)] = true;
    }
    table
}

/// Ὁ τῆς RQ47 §8.8 κατάλογος εἰς ἑξήκοντα καὶ τέσσαρας· ἓξ σοφοὶ ἐν 0..6, οἱ
/// λοιποὶ πεντήκοντα καὶ ὀκτὼ τῶν πολλῶν.
fn report_roster() -> Roster {
    let mut seats = [Seat::Ordinary; 64];
    for seat in &mut seats[..6] {
        *seat = Seat::Wise;
    }
    roster_of(&seats)
}

/// Αἱ ἀναγνώσεις ἑνὸς καταλόγου καὶ πίνακος· weighted, all, most, AllWise,
/// MostWise, Designated.
fn arms(roster: &Roster, table: &[bool; 64], few: [bool; 64]) -> [bool; 6] {
    [
        weighted(roster, table, production()),
        all(roster, table),
        most(roster, table),
        reputable(roster, table, WiseArm::AllWise),
        reputable(roster, table, WiseArm::MostWise),
        reputable(roster, table, WiseArm::Designated(few)),
    ]
}

/// Ὁ τῆς παραγωγῆς κατάλογος (`κυρία.rs`, `ἀκυρία.rs`)· σοφοὶ καὶ πολλοὶ οἱ
/// ἐπικυροῦντες. Πρῶτον ὁ κατάλογος αὐτῶν μόνων, τῆς `Designated` ὁ πρῶτος σοφός.
#[test]
fn production_corpus_on_the_endorsers_alone() {
    let cases: [((usize, usize), [bool; 6]); 5] = [
        ((2, 0), [true, true, true, true, true, true]),
        ((1, 3), [true, true, true, true, true, true]),
        ((0, 6), [false, true, true, false, false, false]),
        ((1, 0), [false, true, true, true, true, true]),
        ((0, 0), [false, false, false, false, false, false]),
    ];
    for ((wise, ordinary), expected) in cases {
        let mut seats = vec![Seat::Wise; wise];
        seats.extend(vec![Seat::Ordinary; ordinary]);
        let roster = roster_of(&seats);
        let everyone = table_of((1u64 << seats.len()) - 1);
        assert_eq!(
            arms(&roster, &everyone, parties(&[0])),
            expected,
            "{wise} wise, {ordinary} ordinary"
        );
    }
}

/// Ὁ αὐτὸς κατάλογος ἐν τῷ τῆς RQ47 καταλόγῳ· οἱ ἐπικυροῦντες οἱ πρῶτοι σοφοὶ
/// καὶ οἱ πρῶτοι τῶν πολλῶν, τῆς `Designated` οἱ σοφοὶ 0 καὶ 1.
#[test]
fn production_corpus_on_the_report_roster() {
    let roster = report_roster();
    let cases: [((u8, u8), [bool; 6]); 5] = [
        ((2, 0), [true, false, false, false, false, true]),
        ((1, 3), [true, false, false, false, false, false]),
        ((0, 6), [false, false, false, false, false, false]),
        ((1, 0), [false, false, false, false, false, false]),
        ((0, 0), [false, false, false, false, false, false]),
    ];
    for ((wise, ordinary), expected) in cases {
        let mut endorsers: Vec<u8> = (0..wise).collect();
        endorsers.extend(6..6 + ordinary);
        let table = parties(&endorsers);
        assert_eq!(
            arms(&roster, &table, parties(&[0, 1])),
            expected,
            "{wise} wise, {ordinary} ordinary"
        );
    }
}

/// RQ47 §8.8· δύο σοφοὶ τὸν κανόνα πληροῦσιν οὔτε τῶν πλείστων οὔτε τῶν
/// πλείστων σοφῶν ὄντες· τριάκοντα καὶ τρεῖς τῶν πολλῶν οἱ πλεῖστοι, ἀλλ' ἄκυροι.
#[test]
fn report_witness_scaled_to_sixty_four() {
    let roster = report_roster();
    let two_wise = parties(&[0, 1]);
    assert!(weighted(&roster, &two_wise, production()));
    assert!(!most(&roster, &two_wise));
    assert!(!reputable(&roster, &two_wise, WiseArm::MostWise));
    assert!(!reputable(&roster, &two_wise, WiseArm::AllWise));
    for arm in [WiseArm::AllWise, WiseArm::MostWise] {
        assert_eq!(
            compare(&roster, &two_wise, production(), arm),
            Class::WeightedOnly
        );
    }
    let majority: Vec<u8> = (6..39).collect();
    let many = parties(&majority);
    assert!(most(&roster, &many));
    assert!(!weighted(&roster, &many, production()));
    assert_eq!(
        compare(&roster, &many, production(), WiseArm::AllWise),
        Class::DokesisOnly
    );
}

/// Τοπ. Α.10· ὁ αὐτὸς κατάλογος καὶ ὁ αὐτὸς πίναξ, δύο πίνακες ἐναντιώσεων,
/// ἀντίθετα· ἡ συνθήκη οὐ συνάρτησις τοῦ πίνακος τῶν ἐπικυρούντων μόνου.
#[test]
fn nonopposition_is_not_read_from_endorsements() {
    let roster = report_roster();
    let table = parties(&[0, 1]);
    let silent = Dissent { marks: [false; 64] };
    let objecting = Dissent {
        marks: parties(&[10]),
    };
    assert!(nonopposed(&roster, &table, &silent));
    assert!(!nonopposed(&roster, &table, &objecting));
    // Ὁ ἐπικυρῶν οὐκ ἐναντιοῦται, οὐδ' ὁ σοφός, οὐδ' ἡ κενὴ θέσις.
    let endorsing = parties(&[0, 1, 10]);
    assert!(nonopposed(&roster, &endorsing, &objecting));
    let wise_objects = Dissent {
        marks: parties(&[3]),
    };
    assert!(nonopposed(&roster, &table, &wise_objects));
    let short = roster_of(&[Seat::Wise, Seat::Ordinary]);
    let beyond = Dissent {
        marks: parties(&[40]),
    };
    assert!(nonopposed(&short, &table, &beyond));
}

/// Αἱ θέσεις ἔξω τῶν ἑξήκοντα καὶ τεσσάρων οὐδὲν γράφουσιν· ἡ τάξις ἀντικαθίσταται.
#[test]
fn seating_keeps_one_rank_per_party() {
    let roster = seating::seated(seating::empty(), 3, Seat::Wise);
    let moved = seating::seated(roster, 3, Seat::Ordinary);
    assert_eq!(seating::seat(&moved, 3), Seat::Ordinary);
    assert_eq!(seating::seated(moved, 64, Seat::Wise), moved);
    assert_eq!(seating::seat(&moved, 200), Seat::Absent);
}

fn arbitrary_seat() -> impl Strategy<Value = Seat> {
    prop_oneof![Just(Seat::Absent), Just(Seat::Wise), Just(Seat::Ordinary)]
}

fn arbitrary_rule() -> impl Strategy<Value = Rule> {
    (any::<u8>(), any::<u8>(), any::<u8>(), any::<u8>()).prop_map(
        |(wise_weight, ordinary_weight, threshold, min_wise)| Rule {
            wise_weight,
            ordinary_weight,
            threshold,
            min_wise,
        },
    )
}

proptest! {
    /// Πλειόνων ἐπικυρούντων οὐδὲν μέρος ἀναιρεῖται, οὐδ' ὁ κανών, οἷοσδήποτε.
    #[test]
    fn every_arm_is_monotone_in_the_table(
        seats in prop::collection::vec(arbitrary_seat(), 64),
        bits in any::<u64>(),
        extra in any::<u64>(),
        mask in any::<u64>(),
        rule in arbitrary_rule(),
    ) {
        let roster = roster_of(&seats);
        let table = table_of(bits);
        let larger = table_of(bits | extra);
        let few = table_of(mask);
        let before = arms(&roster, &table, few);
        let after = arms(&roster, &larger, few);
        for (b, a) in before.iter().zip(after) {
            prop_assert!(!b || a);
        }
        prop_assert!(!weighted(&roster, &table, rule) || weighted(&roster, &larger, rule));
        for arm in [WiseArm::AllWise, WiseArm::MostWise, WiseArm::Designated(few)] {
            prop_assert!(!dokesis(&roster, &table, arm) || dokesis(&roster, &larger, arm));
        }
    }
}

/// Τὰ πεπηγμένα ἀριθμήματα· καθ' ἕκαστον `n` καὶ μέρος, Agree, `WeightedOnly`,
/// `DokesisOnly`, ἐν τοῖς Agree οἱ ἀμφότεροι κυροῦντες.
const SWEEP: [[[u32; 4]; 3]; 9] = [
    [[1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0]],
    [[2, 0, 2, 0], [2, 0, 2, 0], [2, 0, 2, 0]],
    [[11, 0, 5, 1], [11, 0, 5, 1], [10, 0, 6, 1]],
    [[39, 0, 25, 10], [39, 0, 25, 10], [35, 0, 29, 10]],
    [[189, 18, 49, 53], [201, 6, 49, 65], [173, 7, 76, 64]],
    [
        [758, 70, 196, 351],
        [788, 40, 196, 381],
        [716, 31, 277, 390],
    ],
    [
        [3142, 785, 169, 1430],
        [3502, 425, 169, 1790],
        [3203, 346, 547, 1869],
    ],
    [
        [13100, 2751, 533, 7974],
        [13975, 1876, 533, 8849],
        [13449, 1337, 1598, 9388],
    ],
    [
        [40269, 24458, 809, 24533],
        [47577, 17150, 809, 31841],
        [49449, 12475, 3612, 36516],
    ],
];

/// Πᾶς κατάλογος μέχρι ὀκτὼ παρόντων (2^n τάξεις, 2^n πίνακες) ὑπὸ τῷ
/// `production`· τῆς `Designated` ὁ πρῶτος σοφός.
#[test]
fn exhaustive_sweep_to_eight_parties() {
    let mut found = [[[0u32; 4]; 3]; 9];
    for n in 0..=8u32 {
        for ranks in 0..1u64 << n {
            let seats: Vec<Seat> = (0..n)
                .map(|k| {
                    if ranks >> k & 1 == 1 {
                        Seat::Wise
                    } else {
                        Seat::Ordinary
                    }
                })
                .collect();
            let roster = roster_of(&seats);
            let first_wise = (0..n).find(|k| ranks >> k & 1 == 1);
            let few = first_wise.map_or(0, |k| 1u64 << k);
            for bits in 0..1u64 << n {
                let table = table_of(bits);
                let by_weight = weighted(&roster, &table, production());
                for (row, arm) in [
                    WiseArm::AllWise,
                    WiseArm::MostWise,
                    WiseArm::Designated(table_of(few)),
                ]
                .into_iter()
                .enumerate()
                {
                    let cell = &mut found[n as usize][row];
                    match compare(&roster, &table, production(), arm) {
                        Class::Agree => {
                            cell[0] += 1;
                            if by_weight {
                                cell[3] += 1;
                            }
                        }
                        Class::WeightedOnly => cell[1] += 1,
                        Class::DokesisOnly => cell[2] += 1,
                    }
                }
            }
        }
    }
    println!(" n  arm         agree  weighted-only  dokesis-only  both-pass");
    for (n, rows) in found.iter().enumerate() {
        for (name, row) in ["AllWise", "MostWise", "Designated"].iter().zip(rows) {
            println!(
                "{n:>2}  {name:<10} {:>6} {:>14} {:>13} {:>10}",
                row[0], row[1], row[2], row[3]
            );
        }
    }
    assert_eq!(found, SWEEP);
}
