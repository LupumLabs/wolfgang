//! Ὁ τοῦ R-8 ὕστερος καὶ κουφότερος, ἡ τοῦ R-28 λοιπὴ τάξις, ἡ ἀκίνδυνος
//! `enact`, ἡ πτύξις ἀμετάθετος ὑπὸ μεταθέσεως καὶ ἀναδιπλώσεως, τὸ κρατοῦν
//! ὡς μέγιστον, ἡ ὁμόνοια (R-16), καὶ ὁ μάρτυς τῆς ἄνευ σφραγίσεως ἐξαρτήσεως.

use proptest::prelude::*;

use super::*;

/// Τὸ ψήφισμα ἐκ τῶν δέκα συμβόλων, κατὰ τὴν τοῦ `Decree` τάξιν.
#[allow(clippy::too_many_arguments)]
const fn decree(
    matter: u8,
    leading: u8,
    weight: u8,
    stamp: u8,
    seal: u8,
    wise: u8,
    many: u8,
    catalogue: u8,
    rule: u8,
    witnesses: u8,
) -> Decree {
    Decree {
        matter,
        leading,
        weight,
        stamp,
        seal,
        wise,
        many,
        catalogue,
        rule,
        witnesses,
    }
}

/// Τὰ πρῶτα ἕως ἑκκαίδεκα κατὰ τάξιν· τὰ λοιπὰ τοῦ πρώτου ἀντίγραφα, οὐδέποτε
/// ἀριθμούμενα.
fn log_of(decrees: &[Decree]) -> Decrees {
    let filler = decrees
        .first()
        .copied()
        .unwrap_or(decree(0, 0, 0, 0, 0, 0, 0, 0, 0, 0));
    let mut log = Decrees {
        decrees: [filler; 16],
        used: u8::try_from(decrees.len()).expect("ἑκκαίδεκα"),
    };
    log.decrees[..decrees.len()].copy_from_slice(decrees);
    log
}

fn marked(table: &[bool; 64]) -> usize {
    table.iter().filter(|cell| **cell).count()
}

/// Ἡ σφράγισις τοῦ δείγματος· ἡ σφραγὶς τὴν ὕλην καὶ τὸ ἡγεμονικὸν ὁρίζει.
fn sealed() -> impl Strategy<Value = Decree> {
    (
        0u8..8,
        0u8..3,
        0u8..3,
        0u8..2,
        0u8..2,
        0u8..2,
        0u8..2,
        0u8..2,
    )
        .prop_map(
            |(seal, weight, stamp, wise, many, catalogue, rule, witnesses)| {
                decree(
                    seal % 3,
                    seal % 2,
                    weight,
                    stamp,
                    seal,
                    wise,
                    many,
                    catalogue,
                    rule,
                    witnesses,
                )
            },
        )
}

fn sealed_log() -> impl Strategy<Value = Vec<Decree>> {
    prop::collection::vec(sealed(), 0..=8)
}

/// Τὸ μέγιστον τῆς ὕλης ὑπὸ τὴν `prevails`, ἢ οὐδέν.
fn maximum(decrees: &[Decree], matter: u8) -> Option<Decree> {
    decrees
        .iter()
        .copied()
        .filter(|d| d.matter == matter)
        .find(|d| {
            decrees
                .iter()
                .all(|e| e.matter != matter || !prevails(*e, *d))
        })
}

/// R-8: ὁ ὕστερος καὶ κουφότερος τὸν πρότερον καὶ βαρύτερον οὐ μετατίθησιν.
#[test]
fn later_lighter_decree_loses_to_the_earlier_heavier() {
    let heavier = decree(0, 0, 2, 0, 0, 2, 0, 0, 0, 0);
    let later = decree(0, 1, 1, 1, 1, 0, 1, 0, 0, 0);
    assert!(prevails(heavier, later));
    assert!(!prevails(later, heavier));
    for order in [[heavier, later], [later, heavier]] {
        assert_eq!(
            enactment::prevailing(&fold(&log_of(&order)), 0),
            Some(heavier)
        );
    }
}

/// R-28: ἰσορρόπων καὶ ἰσοχρόνων ὁ κατάλογος, εἶτα ὁ κανών, εἶτα οἱ μάρτυρες.
#[test]
fn a_tie_falls_to_the_catalogue_then_rule_then_witnesses() {
    let pairs = [
        (
            decree(0, 0, 1, 1, 1, 1, 1, 1, 0, 0),
            decree(0, 0, 1, 1, 1, 1, 1, 0, 5, 5),
        ),
        (
            decree(0, 0, 1, 1, 1, 1, 1, 0, 1, 0),
            decree(0, 0, 1, 1, 1, 1, 1, 0, 0, 5),
        ),
        (
            decree(0, 0, 1, 1, 1, 1, 1, 0, 0, 1),
            decree(0, 0, 1, 1, 1, 1, 1, 0, 0, 0),
        ),
    ];
    for (winner, loser) in pairs {
        assert!(prevails(winner, loser));
        assert!(!prevails(loser, winner));
    }
    let tie = decree(0, 0, 1, 1, 1, 1, 1, 1, 1, 1);
    assert!(!prevails(tie, tie));
}

/// Ἔξω τῶν ἑξήκοντα καὶ τεσσάρων ὑλῶν οὐδὲν τίθεται.
#[test]
fn a_matter_outside_the_register_is_refused() {
    let stray = decree(64, 0, 9, 9, 9, 9, 9, 9, 9, 9);
    let (register, enacted) = enactment::enact(enactment::empty(), stray);
    assert!(!enacted);
    assert_eq!(register, enactment::empty());
    assert_eq!(enactment::prevailing(&register, 64), None);
}

/// R-16: δύο κενοὶ οὐχ ὁμονοοῦσιν· τὸ αὐτὸ ἡγεμονικὸν ὑπὸ ἑτέρᾳ σφραγῖδι διάφορον.
#[test]
fn concord_needs_one_common_decree_and_the_same_provenance() {
    let empty = enactment::empty();
    assert!(!agree(&concord(&empty, &empty)));

    let first = decree(0, 3, 1, 0, 0, 1, 0, 0, 0, 0);
    let second = decree(0, 3, 1, 0, 1, 1, 0, 0, 0, 0);
    let (left, right) = (fold(&log_of(&[first])), fold(&log_of(&[second])));
    assert_eq!(accord(&left, &right, 0), Accord::Differ);
    let judged = concord(&left, &right);
    assert!(!agree(&judged));
    assert_eq!(marked(&judged.differ), 1);
    assert!(agree(&concord(&left, &left)));
}

/// Ἄνευ σφραγίσεως (ἴσαι κλεῖς, ἕτερον ἡγεμονικόν) ἡ πρώτη ἄφιξις μένει.
#[test]
fn unsealed_order_dependent() {
    let first = decree(0, 0, 1, 0, 0, 1, 0, 0, 0, 0);
    let second = decree(0, 1, 1, 0, 0, 1, 0, 0, 0, 0);
    assert!(!prevails(first, second) && !prevails(second, first));
    let forward = fold(&log_of(&[first, second]));
    let backward = fold(&log_of(&[second, first]));
    assert_ne!(forward, backward);
    assert_eq!(enactment::prevailing(&forward, 0), Some(first));
    assert_eq!(enactment::prevailing(&backward, 0), Some(second));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// Δὶς τιθέναι ἅπαξ τιθέναι, μετὰ τῆς αὐτῆς ἀποκρίσεως.
    #[test]
    fn enact_is_idempotent(decrees in sealed_log(), decree in sealed()) {
        let (once, reported) = enactment::enact(fold(&log_of(&decrees)), decree);
        prop_assert_eq!(enactment::enact(once, decree), (once, reported));
        prop_assert_eq!(reported, enactment::prevailing(&once, decree.matter) == Some(decree));
    }

    /// Ἡ `prevails` αὐστηρὰ ὁλικὴ τάξις ἐπὶ τῶν ὀκτὼ κλειδῶν.
    #[test]
    fn prevails_is_a_strict_total_order(a in sealed(), b in sealed(), c in sealed()) {
        prop_assert!(!prevails(a, a));
        prop_assert!(!(prevails(a, b) && prevails(b, a)));
        if prevails(a, b) && prevails(b, c) {
            prop_assert!(prevails(a, c));
        }
        if !prevails(a, b) && !prevails(b, a) {
            prop_assert!(same(a, b));
        }
    }

    /// Ὑπὸ σφραγίσει ἡ πτύξις οὔτε τῆς τάξεως οὔτε τῆς ἀναδιπλώσεως ἐξαρτᾶται.
    #[test]
    fn fold_ignores_order_and_duplication(
        decrees in sealed_log(),
        repeats in prop::collection::vec(any::<prop::sample::Index>(), 0..=8),
    ) {
        let mut altered: Vec<Decree> = decrees.clone();
        for index in &repeats {
            if !decrees.is_empty() {
                altered.push(decrees[index.index(decrees.len())]);
            }
        }
        altered.reverse();
        prop_assert_eq!(fold(&log_of(&decrees)), fold(&log_of(&altered)));
    }

    /// Ἡ μετάθεσις τυχαία, οὐ μόνον ἡ ἀντιστροφή.
    #[test]
    fn fold_ignores_any_permutation(
        (decrees, shuffled) in sealed_log().prop_flat_map(|v| (Just(v.clone()), Just(v).prop_shuffle())),
    ) {
        prop_assert_eq!(fold(&log_of(&decrees)), fold(&log_of(&shuffled)));
    }

    /// Τὸ κρατοῦν ἑκάστης ὕλης τὸ μέγιστον ὑπὸ τὴν `prevails`.
    #[test]
    fn prevailing_is_the_maximum(decrees in sealed_log()) {
        let register = fold(&log_of(&decrees));
        for matter in 0..4 {
            prop_assert_eq!(enactment::prevailing(&register, matter), maximum(&decrees, matter));
        }
    }

    /// Ἡ ἀντιμετάθεσις τὰς μονομερεῖς τάξεις ἀλλάσσει· ἑκάστη ὕλη ἐν μιᾷ.
    #[test]
    fn concord_swaps_and_partitions(first in sealed_log(), second in sealed_log()) {
        let (left, right) = (fold(&log_of(&first)), fold(&log_of(&second)));
        let forward = concord(&left, &right);
        let backward = concord(&right, &left);
        prop_assert_eq!(forward.common, backward.common);
        prop_assert_eq!(forward.differ, backward.differ);
        prop_assert_eq!(forward.only_first, backward.only_second);
        prop_assert_eq!(forward.only_second, backward.only_first);
        for matter in 0..64u8 {
            let k = usize::from(matter);
            let classes = [forward.common[k], forward.only_first[k], forward.only_second[k],
                forward.differ[k]];
            let present = enactment::prevailing(&left, matter).is_some()
                || enactment::prevailing(&right, matter).is_some();
            prop_assert_eq!(classes.iter().filter(|c| **c).count(), usize::from(present));
        }
        prop_assert_eq!(agree(&forward), left == right && left != enactment::empty());
    }

    /// Οἱ αὐτοὶ νόμοι, εἷς γε, ὁμονοοῦσιν.
    #[test]
    fn identical_nonempty_registers_agree(decrees in sealed_log()) {
        let register = fold(&log_of(&decrees));
        prop_assert_eq!(agree(&concord(&register, &register)), !decrees.is_empty());
    }
}
