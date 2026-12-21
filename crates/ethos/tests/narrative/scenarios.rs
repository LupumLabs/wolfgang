//! Ἡ ἀρχὴ καὶ αἱ συνέχειαι, ἡ μακροτάτη ἅλυσις, ἡ διχασία, ὁ ἀναμένων
//! σύνδεσμος, ὁ ἀλλότριος, ὁ ἀνεστραμμένος καὶ ὁ πρὸς ἑαυτόν, τὰ ἰσόχρονα, ὁ
//! κύκλος, τὸ τέλος ἐκ νέου τιθέμενον, ἡ πρὸς ἑαυτὸν ἀμοιβή, τὰ ἐφεξῆς
//! ἀσύνδετα, ἡ σύγκρουσις καὶ ἡ ἐν ἑκατέρῳ συνδέσμῳ, ἡ ἕνωσις συγκρουομένων,
//! ἡ θέσις τοῦ τέλους ἀναμένοντος τοῦ προτέρου, τὰ ἑνὶ πεδίῳ διαφέροντα, αἱ
//! ἰδιότητες I1 ἕως I10 ἐπὶ τυχαίων ἐφόδων, καὶ ἡ ἀνεξάρτητος ἀνάγνωσις.

use std::collections::BTreeMap;

use proptest::prelude::*;

use super::*;

/// Τὸ ἔργον ἐκ τῶν ἑπτὰ συμβόλων, κατὰ τὴν τοῦ `Deed` τάξιν.
const fn deed(
    seal: u8,
    sealer: u8,
    aim: u8,
    matter: u8,
    stamp: u8,
    continues: Option<u8>,
    answers: Option<u8>,
) -> Deed {
    Deed {
        seal,
        sealer,
        aim,
        matter,
        stamp,
        continues,
        answers,
    }
}

const fn opening(seal: u8, sealer: u8, stamp: u8) -> Deed {
    deed(seal, sealer, 0, 0, stamp, None, None)
}

const fn continuing(seal: u8, sealer: u8, stamp: u8, prior: u8) -> Deed {
    deed(seal, sealer, 0, 0, stamp, Some(prior), None)
}

fn fold(deeds: &[Deed]) -> Feed {
    deeds.iter().copied().fold(intake::empty(), intake::admit)
}

fn marked(table: &[bool; 64]) -> Vec<u8> {
    (0..64u8).filter(|k| table[usize::from(*k)]).collect()
}

/// Πάντες οἱ τῆς ἱστορίας ἀναγνῶσται, πλὴν τοῦ τῶν ἀμοιβῶν.
#[derive(Debug, PartialEq, Eq)]
struct Strands {
    rooted: [bool; 64],
    ties: Vec<Option<Tie>>,
    origins: Vec<Option<u8>>,
    histories: Vec<[bool; 64]>,
    heads: Vec<[bool; 64]>,
    reposits: Vec<bool>,
}

/// Αἱ σφραγῖδες καὶ οἱ σφραγίσαντες οὓς οἱ ἀναγνῶσται ἐξετάζουσιν· καὶ ἔξω
/// τοῦ πεδίου.
const SEALS: [u8; 66] = {
    let mut seals = [0u8; 66];
    let mut k = 0;
    while k < 64 {
        seals[k] = k as u8;
        k += 1;
    }
    seals[64] = 64;
    seals[65] = 200;
    seals
};

fn strands(feed: &Feed) -> Strands {
    Strands {
        rooted: rooted(feed),
        ties: SEALS.iter().map(|&k| tie(feed, k)).collect(),
        origins: SEALS.iter().map(|&k| origin(feed, k, 64)).collect(),
        histories: SEALS.iter().map(|&k| history(feed, k)).collect(),
        heads: (0..4).map(|s| heads(feed, s)).collect(),
        reposits: SEALS.iter().map(|&k| reposits(feed, k)).collect(),
    }
}

fn responses(feed: &Feed) -> Vec<[bool; 64]> {
    SEALS.iter().map(|&k| answered(feed, k)).collect()
}

/// Μία ἀρχή, δύο συνέχειαι· μία ἀρχή, μία κεφαλή, ἡ ἱστορία ἡ τῶν προτέρων.
#[test]
fn an_opening_and_two_continuations_have_one_origin_and_one_head() {
    let feed = fold(&[
        opening(0, 0, 1),
        continuing(1, 0, 2, 0),
        continuing(2, 0, 3, 1),
    ]);
    assert_eq!(marked(&rooted(&feed)), [0, 1, 2]);
    assert_eq!(tie(&feed, 0), Some(Tie::Opening));
    assert_eq!(tie(&feed, 1), Some(Tie::Attached(0)));
    assert_eq!(tie(&feed, 2), Some(Tie::Attached(1)));
    for k in 0..3 {
        assert_eq!(origin(&feed, k, 64), Some(0));
    }
    assert_eq!(marked(&heads(&feed, 0)), [2]);
    assert_eq!(marked(&history(&feed, 2)), [0, 1]);
    assert_eq!(marked(&history(&feed, 0)), Vec::<u8>::new());
    assert_eq!(marked(&heads(&feed, 1)), Vec::<u8>::new());
    // Ἡ θέσις 0 συνεχίζουσα· ἡ συνεχισθεῖσα οὐ κεφαλή.
    let low = fold(&[opening(5, 0, 1), continuing(0, 0, 2, 5)]);
    assert_eq!(tie(&low, 0), Some(Tie::Attached(5)));
    assert_eq!(marked(&heads(&low, 0)), [0]);
}

/// Ἀρχὴ καὶ ἑξήκοντα καὶ τρεῖς συνέχειαι, ἑκάστη τοῦ προτέρου· ἡ θέσις 63 ἐν τῷ
/// τελευταίῳ γύρῳ ἐρριζοῦται, ἡ ἀρχὴ ἑξήκοντα καὶ τριῶν συνδέσμων ἀπέχει, καὶ
/// μία κεφαλή. Ἑνὶ γύρῳ ἢ βήματι ἐλάττονι οὐκ ἐξικνεῖται. Δίχα τμηθεῖσα ἡ
/// ἅλυσις ἑνοῦται ἑκατέρᾳ τάξει εἰς τὴν αὐτήν, καὶ ἡ θέσις 63 τὴν ἀρχὴν
/// ἀμείβεται.
#[test]
fn a_chain_of_64_roots_slot_63_in_the_last_round() {
    let deeds: Vec<Deed> = (0..64u8)
        .map(|k| match k {
            0 => opening(0, 0, 0),
            63 => deed(63, 0, 0, 0, 63, Some(62), Some(0)),
            _ => continuing(k, 0, k, k - 1),
        })
        .collect();
    let feed = fold(&deeds);
    let (left, right) = deeds.split_at(32);
    assert_eq!(intake::merge(fold(left), fold(right)), feed);
    assert_eq!(intake::merge(fold(right), fold(left)), feed);
    assert_eq!(marked(&answered(&feed, 0)), [63]);
    let all: Vec<u8> = (0..64).collect();
    assert_eq!(marked(&rooted(&feed)), all);
    let short = rounds(&feed, [false; 64], 63);
    assert!(short[62] && !short[63], "ὁ ἑξηκοστὸς τέταρτος γύρος");
    assert_eq!(origin(&feed, 63, 63), Some(0));
    assert_eq!(origin(&feed, 63, 62), None);
    assert_eq!(marked(&history(&feed, 63)), &all[..63]);
    assert_eq!(marked(&heads(&feed, 0)), [63]);
}

/// Ἡ συνέχεια τὴν κεφαλὴν ἀντικαθίστησιν· μόνη ἡ ἀρχὴ κεφαλή, ἀφικομένης δὲ τῆς
/// συνεχείας αὕτη, ἐρριζωμένων ἀμφοῖν.
#[test]
fn a_continuation_replaces_its_head() {
    let lone = fold(&[opening(0, 0, 1)]);
    assert_eq!(marked(&heads(&lone, 0)), [0]);
    let continued = intake::admit(lone, continuing(1, 0, 2, 0));
    assert_eq!(marked(&rooted(&continued)), [0, 1]);
    assert_eq!(marked(&heads(&continued, 0)), [1]);
}

/// Δύο συνέχειαι μιᾶς ἀρχῆς· δύο κεφαλαί, οὐδετέρα κρατεῖ.
#[test]
fn branching_keeps_two_heads() {
    let feed = fold(&[
        opening(0, 0, 1),
        continuing(1, 0, 2, 0),
        continuing(2, 0, 3, 0),
    ]);
    assert_eq!(marked(&heads(&feed, 0)), [1, 2]);
    assert_eq!(origin(&feed, 1, 64), origin(&feed, 2, 64));
    assert!(!history(&feed, 1)[2] && !history(&feed, 2)[1]);
}

/// Ὡς τὸ R-15 (a) περὶ τοῦ ἀνθ' οὗ, ὁ σύνδεσμος ἀναμένει τὸ πρότερον, οὐκ
/// ἀπορρίπτεται.
#[test]
fn a_link_awaits_its_predecessor_then_attaches() {
    let early = fold(&[continuing(5, 1, 4, 3)]);
    assert_eq!(tie(&early, 5), Some(Tie::Awaiting(3)));
    assert!(!rooted(&early)[5]);
    assert_eq!(origin(&early, 5, 64), None);
    let late = intake::admit(early, opening(3, 1, 2));
    assert_eq!(tie(&late, 5), Some(Tie::Attached(3)));
    assert_eq!(marked(&rooted(&late)), [3, 5]);
    // Ἔξω τοῦ πεδίου ἀεὶ ἀναμένει.
    let stray = fold(&[continuing(6, 1, 4, 70)]);
    assert_eq!(tie(&stray, 6), Some(Tie::Awaiting(70)));
}

/// Ὁ ἄλλου σφραγίσαντος σύνδεσμος ἀλλότριος, οὐδέποτε ἐρριζωμένος, οὐδὲ τὸ
/// τέλος τίθησιν (AV pp. 216-218· ὡς τὸ R-24 τὰ τῆς κρίσεως τεκμήρια τῷ
/// ὑποκειμένῳ ἀποδίδωσιν).
#[test]
fn a_link_to_another_sealer_is_foreign_and_never_rooted() {
    let feed = fold(&[opening(0, 0, 1), deed(1, 1, 1, 0, 2, Some(0), None)]);
    assert_eq!(tie(&feed, 1), Some(Tie::Foreign(0)));
    assert_eq!(marked(&rooted(&feed)), [0]);
    assert!(!reposits(&feed, 1));
    let grown = fold(&[
        opening(0, 0, 1),
        continuing(1, 1, 2, 0),
        continuing(2, 1, 3, 1),
    ]);
    assert_eq!(tie(&grown, 1), Some(Tie::Foreign(0)));
    assert_eq!(marked(&rooted(&grown)), [0]);
    assert_eq!(marked(&heads(&grown, 1)), Vec::<u8>::new());
}

/// Τὸ ὕστερον οὐκ αἴτιον τοῦ προτέρου· ὁ ἀνεστραμμένος καὶ ὁ πρὸς ἑαυτὸν
/// σύνδεσμος οὐδέποτε συνάπτει, οὐδὲ τὸ τέλος τίθησιν.
#[test]
fn inverted_and_self_links_never_attach() {
    let feed = fold(&[
        opening(0, 0, 5),
        deed(1, 0, 1, 0, 2, Some(0), None),
        continuing(2, 0, 3, 2),
    ]);
    assert_eq!(tie(&feed, 1), Some(Tie::Inverted(0)));
    assert_eq!(tie(&feed, 2), Some(Tie::Inverted(2)));
    assert_eq!(marked(&rooted(&feed)), [0]);
    assert!(!reposits(&feed, 1));
}

/// Ἰσοχρόνων τοῦ αὐτοῦ σφραγίσαντος ὁ σύνδεσμος οὐδετέρως συνάπτει (`Coeval`),
/// οὔτε ὁ τῆς ἐλάττονος σφραγῖδος οὔτε ὁ τῆς μείζονος· εἰ τὸ ἰσόχρονον
/// συνεχίζεσθαι ἔξεστιν, οὐ κέκριται. Ἀφικνουμένων τῶν λοιπῶν μένει· ἡ δ' ἐν τῇ
/// τοῦ ὀνομαζομένου θέσει σύγκρουσις ἀναμένοντα ποιεῖ. Οὐδὲ τὸ τέλος τίθησιν.
#[test]
fn an_equal_stamp_attaches_neither_way() {
    let higher = fold(&[opening(2, 0, 5), deed(7, 0, 1, 0, 5, Some(2), None)]);
    assert_eq!(tie(&higher, 7), Some(Tie::Coeval(2)));
    assert_eq!(marked(&rooted(&higher)), [2]);
    assert!(!reposits(&higher, 7));
    let lower = fold(&[continuing(2, 0, 5, 7), opening(7, 0, 5)]);
    assert_eq!(tie(&lower, 2), Some(Tie::Coeval(7)));
    assert_eq!(marked(&rooted(&lower)), [7]);
    let grown = intake::admit(higher, opening(9, 0, 1));
    assert_eq!(tie(&grown, 7), Some(Tie::Coeval(2)));
    let rival = intake::admit(higher, deed(2, 0, 3, 0, 5, None, None));
    assert_eq!(tie(&rival, 7), Some(Tie::Awaiting(2)));
    assert_eq!(marked(&rooted(&rival)), Vec::<u8>::new());
}

/// Ὁ συμβολικὸς κύκλος οὐδέποτε ἐρριζωμένος· ὁ συνημμένος ἐλάττονος χρόνου, ὥστε
/// κύκλος οὐδεὶς συνάπτει.
#[test]
fn a_symbolic_cycle_is_never_rooted() {
    let feed = fold(&[continuing(0, 0, 1, 1), continuing(1, 0, 2, 0)]);
    assert_eq!(tie(&feed, 0), Some(Tie::Inverted(1)));
    assert_eq!(tie(&feed, 1), Some(Tie::Attached(0)));
    assert_eq!(marked(&rooted(&feed)), Vec::<u8>::new());
    assert_eq!(origin(&feed, 1, 64), None);
    assert_eq!(marked(&history(&feed, 1)), [0]);
}

/// Τὸ τέλος ἐκ νέου τιθέμενον γεγονός ἐστι τοῦ συνδέσμου, οὐ τῆς ἀρχῆς.
#[test]
fn reposition_reads_the_link_and_its_predecessor() {
    let feed = fold(&[
        deed(0, 0, 1, 0, 1, None, None),
        deed(1, 0, 2, 0, 2, Some(0), None),
        deed(2, 0, 2, 0, 3, Some(1), None),
        deed(3, 0, 1, 0, 4, Some(9), None),
    ]);
    assert!(reposits(&feed, 1));
    assert!(!reposits(&feed, 2));
    assert!(!reposits(&feed, 0));
    assert!(!reposits(&feed, 3), "ὁ ἀναμένων οὐδὲν τίθησιν");
}

/// Ἡ θέσις τοῦ τέλους ἐκ μόνων τοῦ ἔργου καὶ τοῦ προτέρου, καὶ τοῦ προτέρου ἔτι
/// ἀναμένοντος τὸ ἑαυτοῦ πρότερον· ἀφικομένου δὲ ἐκείνου ἡ αὐτή.
#[test]
fn reposition_does_not_wait_for_the_predecessor_to_be_rooted() {
    let earlier = deed(4, 0, 1, 0, 5, None, None);
    let awaiting = deed(5, 0, 1, 0, 6, Some(4), None);
    let reposited = deed(6, 0, 2, 0, 7, Some(5), None);
    let early = fold(&[awaiting, reposited]);
    assert_eq!(tie(&early, 5), Some(Tie::Awaiting(4)));
    assert_eq!(tie(&early, 6), Some(Tie::Attached(5)));
    assert!(!rooted(&early)[6]);
    assert!(reposits(&early, 6));
    let late = intake::admit(early, earlier);
    assert_eq!(marked(&rooted(&late)), [4, 5, 6]);
    assert!(reposits(&late, 6));
}

/// Ἡ πρὸς ἑαυτὸν ἀμοιβὴ καὶ ἡ πρὸς τὸ πρότερον ἴδιον ἀμοιβὴ οὐ συνέχεια.
#[test]
fn a_self_answer_is_not_a_tie() {
    let feed = fold(&[
        deed(0, 0, 0, 0, 1, None, Some(0)),
        deed(1, 0, 0, 0, 2, None, Some(0)),
    ]);
    assert_eq!(tie(&feed, 0), Some(Tie::Opening));
    assert_eq!(tie(&feed, 1), Some(Tie::Opening));
    assert_eq!(marked(&answered(&feed, 0)), [0, 1]);
    assert_eq!(marked(&heads(&feed, 0)), [0, 1]);
    assert_eq!(marked(&answered(&feed, 1)), Vec::<u8>::new());
    assert_eq!(marked(&answered(&feed, 7)), Vec::<u8>::new());
}

/// Ποιητ. 10· τὰ ἐφεξῆς τοῦ αὐτοῦ, τὸ αὐτὸ τέλος καὶ ἡ αὐτὴ ὕλη, μετὰ τάδε
/// μόνον· ὁ σύνδεσμος ἐκ τῆς δηλώσεως, καὶ διὰ ὑλῶν.
#[test]
fn adjacent_deeds_stay_untied_and_ties_cross_matters() {
    let feed = fold(&[
        deed(0, 0, 2, 1, 1, None, None),
        deed(1, 0, 2, 1, 2, None, None),
    ]);
    assert_eq!(tie(&feed, 0), Some(Tie::Opening));
    assert_eq!(tie(&feed, 1), Some(Tie::Opening));
    assert_eq!(marked(&heads(&feed, 0)), [0, 1]);
    let across = fold(&[
        deed(0, 0, 2, 1, 1, None, None),
        deed(1, 0, 2, 3, 2, Some(0), None),
    ]);
    assert_eq!(tie(&across, 1), Some(Tie::Attached(0)));
    assert!(!reposits(&across, 1));
}

/// Ἄνευ σφραγίσεως ἡ σύγκρουσις τὰ ἐπ' αὐτῇ ἀποσυνάπτει· ἡ ἔφοδος ὅμως σύνολον.
#[test]
fn a_clash_detaches_without_the_seal() {
    let root = opening(0, 0, 1);
    let rival = deed(0, 0, 3, 0, 1, None, None);
    let next = continuing(1, 0, 2, 0);
    let before_clash = fold(&[root, next]);
    assert_eq!(marked(&rooted(&before_clash)), [0, 1]);
    let after_clash = intake::admit(before_clash, rival);
    assert_eq!(intake::deed(&after_clash, 0), None);
    assert_eq!(tie(&after_clash, 1), Some(Tie::Awaiting(0)));
    assert_eq!(marked(&rooted(&after_clash)), Vec::<u8>::new());
    assert_eq!(fold(&[rival, next, root]), after_clash);
    assert_eq!(intake::admit(after_clash, root), after_clash);
}

/// Ἡ τῆς θέσεως ἰσότης ὅλον τὸ ἔργον συγκρίνει· δύο ἔργα μιᾶς σφραγῖδος, μόνῳ
/// τῷ ἀνθ' οὗ διαφέροντα, συγκρούονται, καὶ ἡ σύγκρουσις τὴν ἀρχὴν ἐκ τῶν
/// ἐρριζωμένων ἀφαιρεῖ, ἡ δ' ἐν τῷ `continues` τὴν ἀμοιβὴν ἐκ τῶν συνημμένων. Ἡ I8
/// ἄρα περὶ τῶν δεικνυμένων ἔργων, οὐ περὶ τῆς ἐφόδου.
#[test]
fn a_clash_in_either_link_moves_both_readers() {
    let root = opening(0, 0, 1);
    let reanswered = deed(0, 0, 0, 0, 1, None, Some(0));
    let next = continuing(1, 0, 2, 0);
    assert_eq!(marked(&rooted(&fold(&[root, next]))), [0, 1]);
    assert_eq!(marked(&rooted(&fold(&[reanswered, next]))), [0, 1]);
    let clashed = fold(&[root, reanswered, next]);
    assert_eq!(intake::deed(&clashed, 0), None);
    assert_eq!(marked(&rooted(&clashed)), Vec::<u8>::new());

    let answer = deed(1, 0, 0, 0, 2, None, Some(0));
    let relinked = deed(1, 0, 0, 0, 2, Some(0), Some(0));
    assert_eq!(marked(&answered(&fold(&[root, answer]), 0)), [1]);
    assert_eq!(marked(&answered(&fold(&[root, relinked]), 0)), [1]);
    let clashed = fold(&[root, answer, relinked]);
    assert_eq!(intake::deed(&clashed, 1), None);
    assert_eq!(marked(&answered(&clashed, 0)), Vec::<u8>::new());
}

/// Ἡ ἕνωσις δύο ἐφόδων ὡς ἡ ἀμφοῖν ἔφοδος, καὶ συγκρουομένων καὶ σὺν τῇ ἤδη
/// συγκρούσει, ἑκατέρᾳ τάξει.
#[test]
fn a_merge_of_conflicting_feeds_is_the_fold_of_both() {
    let (root, rival, next) = (
        opening(0, 0, 1),
        deed(0, 0, 3, 0, 1, None, None),
        continuing(1, 0, 2, 0),
    );
    for (left, right) in [
        (vec![root], vec![rival]),
        (vec![root, rival], vec![next]),
        (vec![root, rival], vec![root, next]),
        (vec![root, rival], vec![rival]),
        (vec![root, rival], vec![]),
    ] {
        let both: Vec<Deed> = left.iter().chain(&right).copied().collect();
        let (a, b) = (fold(&left), fold(&right));
        assert_eq!(intake::merge(a, b), fold(&both), "{left:?} {right:?}");
        assert_eq!(intake::merge(b, a), fold(&both), "{right:?} {left:?}");
        assert_eq!(intake::deed(&intake::merge(a, b), 0), None);
    }
}

/// Δύο ἔργα μιᾶς σφραγῖδος, ἑνὶ μόνῳ πεδίῳ διαφέροντα, συγκρούονται ἑκατέρᾳ
/// τάξει, καὶ ἐν τῇ ἀφίξει καὶ ἐν τῇ ἑνώσει· τὸ αὐτὸ δὶς ἓν μένει.
#[test]
fn same_seal_deeds_differing_in_any_one_field_clash() {
    let base = deed(3, 0, 0, 0, 1, Some(1), Some(1));
    let variants = [
        Deed { sealer: 1, ..base },
        Deed { aim: 1, ..base },
        Deed { matter: 1, ..base },
        Deed { stamp: 2, ..base },
        Deed {
            continues: None,
            ..base
        },
        Deed {
            continues: Some(2),
            ..base
        },
        Deed {
            answers: None,
            ..base
        },
        Deed {
            answers: Some(2),
            ..base
        },
    ];
    for other in variants {
        for (a, b) in [(base, other), (other, base)] {
            let admitted = fold(&[a, b]);
            assert_eq!(intake::deed(&admitted, 3), None, "{a:?} {b:?}");
            assert_eq!(
                intake::merge(fold(&[a]), fold(&[b])),
                admitted,
                "{a:?} {b:?}"
            );
        }
    }
    let twice = fold(&[base, base]);
    assert_eq!(intake::deed(&twice, 3), Some(base));
    assert_eq!(intake::merge(fold(&[base]), fold(&[base])), twice);
}

/// Ἔξω τῶν ἑξήκοντα καὶ τεσσάρων οὐδὲν τίθεται.
#[test]
fn a_seal_outside_the_feed_is_ignored() {
    let feed = intake::admit(intake::empty(), opening(64, 0, 1));
    assert_eq!(feed, intake::empty());
    assert_eq!(intake::deed(&feed, 64), None);
    assert_eq!(tie(&feed, 64), None);
}

fn sample() -> Vec<Deed> {
    vec![
        deed(0, 0, 0, 0, 1, None, None),
        deed(1, 0, 1, 1, 2, Some(0), Some(4)),
        deed(2, 0, 1, 0, 3, Some(1), None),
        deed(3, 0, 2, 2, 4, Some(1), None),
        deed(4, 1, 0, 0, 1, None, Some(0)),
        deed(5, 1, 0, 0, 2, Some(4), Some(5)),
        deed(6, 1, 0, 1, 3, Some(0), None),
        deed(7, 2, 1, 1, 1, None, Some(9)),
        deed(8, 2, 1, 1, 2, Some(7), None),
        deed(9, 2, 2, 2, 3, Some(8), Some(1)),
    ]
}

/// Ἑπτὰ τάξεις ἀφίξεως μετ' ἀναδιπλώσεων· οἱ αὐτοὶ ἀναγνῶσται.
#[test]
fn seven_arrival_orders_with_duplicates_agree() {
    let deeds = sample();
    let n = deeds.len();
    let mut orders: Vec<Vec<usize>> = vec![(0..n).collect(), (0..n).rev().collect()];
    for step in [3, 7, 9] {
        orders.push((0..n).map(|i| (i * step) % n).collect());
    }
    orders.push((0..n).chain([4, 0, 9]).collect());
    orders.push((0..n).rev().chain([1, 1, 7]).collect());
    let expected = strands(&fold(&deeds));
    let answers = responses(&fold(&deeds));
    assert_eq!(marked(&expected.rooted), [0, 1, 2, 3, 4, 5, 7, 8, 9]);
    assert_eq!(tie(&fold(&deeds), 6), Some(Tie::Foreign(0)));
    assert_eq!(marked(&heads(&fold(&deeds), 0)), [2, 3]);
    assert_eq!(marked(&heads(&fold(&deeds), 1)), [5]);
    assert_eq!(marked(&heads(&fold(&deeds), 2)), [9]);
    let positing: Vec<u8> = (0..10).filter(|&k| reposits(&fold(&deeds), k)).collect();
    assert_eq!(positing, [1, 3, 9]);
    for order in orders {
        let arrived: Vec<Deed> = order.iter().map(|&i| deeds[i]).collect();
        let feed = fold(&arrived);
        assert_eq!(strands(&feed), expected, "{order:?}");
        assert_eq!(responses(&feed), answers, "{order:?}");
        // Ἡ ἕνωσις δύο μερῶν ὡς ἡ ὅλη ἔφοδος.
        let (left, right) = arrived.split_at(arrived.len() / 2);
        assert_eq!(intake::merge(fold(left), fold(right)), feed);
        assert_eq!(intake::merge(fold(right), fold(left)), feed);
        assert_eq!(intake::merge(feed, feed), feed);
    }
}

/// Ἡ `before` χρόνος εἶτα σφραγίς· ἡ `same` πᾶν πεδίον, καὶ ἀμφοτέρους τοὺς συνδέσμους.
#[test]
fn before_is_stamp_then_seal() {
    let (a, b, c) = (opening(3, 0, 1), opening(1, 0, 2), opening(2, 1, 2));
    assert!(before(a, b) && before(b, c) && before(a, c));
    assert!(!before(b, a) && !before(c, b) && !before(a, a));
    assert!(same(a, a) && !same(a, deed(3, 0, 0, 0, 1, Some(1), None)));
    assert!(!same(a, Deed { seal: 4, ..a }));
    assert!(!same(a, deed(3, 0, 0, 0, 1, None, Some(1))));
}

// Ὁ κόσμος· ἑκάστη σφραγὶς ἓν ἔργον (ἡ σφράγισις), τρεῖς σφραγίσαντες,
// σύνδεσμοι τυχαῖοι, καὶ ἔνιοι ἔξω τοῦ κόσμου ἢ τοῦ πεδίου.
fn link() -> impl Strategy<Value = Option<u8>> {
    prop_oneof![
        3 => Just(None),
        6 => (0u8..26).prop_map(Some),
        1 => Just(Some(70)),
    ]
}

fn world() -> impl Strategy<Value = Vec<Deed>> {
    prop::collection::vec((0u8..3, 0u8..3, 0u8..3, 0u8..6, link(), link()), 24).prop_map(|rows| {
        rows.into_iter()
            .enumerate()
            .map(
                |(seal, (sealer, aim, matter, stamp, continues, answers))| Deed {
                    seal: u8::try_from(seal).expect("εἴκοσι τέσσαρες"),
                    sealer,
                    aim,
                    matter,
                    stamp,
                    continues,
                    answers,
                },
            )
            .collect()
    })
}

/// Ἀντίπαλα ἔργα ταῖς τοῦ κόσμου σφραγῖσιν, πᾶν πεδίον τυχαῖον· ἢ ταὐτὰ ἢ
/// συγκρουόμενα.
fn rivals() -> impl Strategy<Value = Vec<Deed>> {
    prop::collection::vec(
        (0u8..24, 0u8..3, 0u8..3, 0u8..3, 0u8..6, link(), link()),
        0..=6,
    )
    .prop_map(|rows| {
        rows.into_iter()
            .map(
                |(seal, sealer, aim, matter, stamp, continues, answers)| Deed {
                    seal,
                    sealer,
                    aim,
                    matter,
                    stamp,
                    continues,
                    answers,
                },
            )
            .collect()
    })
}

/// Ὁ κόσμος καὶ ἡ ἄφιξις· ἕως εἴκοσι τεσσάρων, μετ' ἀναδιπλώσεων.
fn delivery() -> impl Strategy<Value = (Vec<Deed>, Vec<usize>)> {
    (world(), prop::collection::vec(0usize..24, 0..=24))
}

/// Αἱ αὐταὶ ἀφίξεις μετ' ἀναδιπλώσεων, περιστραφεῖσαι καὶ ἀνάπαλιν.
fn reshuffled(deeds: &[Deed], repeats: &[prop::sample::Index], shuffle: u64) -> Vec<Deed> {
    let mut altered = deeds.to_vec();
    for index in repeats {
        if !deeds.is_empty() {
            altered.push(deeds[index.index(deeds.len())]);
        }
    }
    let len = altered.len().max(1);
    let turn = usize::try_from(shuffle % len as u64).expect("ὀλίγα");
    altered.rotate_left(turn);
    altered.reverse();
    altered
}

fn arrived(world: &[Deed], order: &[usize]) -> Vec<Deed> {
    order.iter().map(|&i| world[i]).collect()
}

/// Ἡ τοῦ ἔργου ἀκολουθία τῶν συνημμένων, αὐτὸ πρῶτον.
fn chain(feed: &Feed, seal: u8) -> Vec<u8> {
    let mut at = seal;
    let mut walked = vec![at];
    while let Some(Tie::Attached(p)) = tie(feed, at) {
        assert!(walked.len() <= 64, "οὐδεὶς κύκλος");
        walked.push(p);
        at = p;
    }
    walked
}

/// Ἡ ἀνεξάρτητος ἀνάγνωσις ἐκ τῶν ἀφιγμένων ἔργων καὶ τῶν δεδηλωμένων
/// προτέρων, κοινὸν οὐδὲν ἔχουσα τοῖς τῆς πείρας ἀναγνώσταις: ἓν ἔργον καθ'
/// ἑκάστην σφραγῖδα, τῶν συγκρουομένων ἀφαιρεθέντων, καὶ ὁ σύνδεσμος κατὰ τὸν
/// γεγραμμένον κανόνα.
struct Oracle {
    deeds: BTreeMap<u8, Deed>,
}

impl Oracle {
    fn new(arrived: &[Deed]) -> Self {
        let mut seen: BTreeMap<u8, Vec<Deed>> = BTreeMap::new();
        for d in arrived.iter().filter(|d| d.seal < 64) {
            let at = seen.entry(d.seal).or_default();
            if !at.contains(d) {
                at.push(*d);
            }
        }
        let deeds = seen
            .into_iter()
            .filter(|(_, held)| held.len() == 1)
            .map(|(seal, held)| (seal, held[0]))
            .collect();
        Self { deeds }
    }

    fn tie(&self, seal: u8) -> Option<Tie> {
        let d = self.deeds.get(&seal)?;
        let Some(p) = d.continues else {
            return Some(Tie::Opening);
        };
        let Some(q) = self.deeds.get(&p) else {
            return Some(Tie::Awaiting(p));
        };
        Some(if p == seal {
            Tie::Inverted(p)
        } else if q.sealer != d.sealer {
            Tie::Foreign(p)
        } else {
            match q.stamp.cmp(&d.stamp) {
                std::cmp::Ordering::Less => Tie::Attached(p),
                std::cmp::Ordering::Equal => Tie::Coeval(p),
                std::cmp::Ordering::Greater => Tie::Inverted(p),
            }
        })
    }

    /// Τὰ πρότερα κατὰ τοὺς συνημμένους, ἐγγύτατον πρῶτον.
    fn walk(&self, seal: u8) -> Vec<u8> {
        let mut walked = Vec::new();
        let mut at = seal;
        while let Some(Tie::Attached(p)) = self.tie(at) {
            walked.push(p);
            at = p;
        }
        walked
    }

    fn origin(&self, seal: u8) -> Option<u8> {
        let end = self.walk(seal).last().copied().unwrap_or(seal);
        (self.tie(end) == Some(Tie::Opening)).then_some(end)
    }

    fn heads(&self, sealer: u8) -> Vec<u8> {
        let continued: Vec<u8> = self
            .deeds
            .keys()
            .filter_map(|&j| match self.tie(j) {
                Some(Tie::Attached(p)) => Some(p),
                _ => None,
            })
            .collect();
        self.deeds
            .iter()
            .filter(|(seal, d)| {
                d.sealer == sealer && self.origin(**seal).is_some() && !continued.contains(seal)
            })
            .map(|(seal, _)| *seal)
            .collect()
    }

    fn reposits(&self, seal: u8) -> bool {
        match self.tie(seal) {
            Some(Tie::Attached(p)) => self.deeds[&p].aim != self.deeds[&seal].aim,
            _ => false,
        }
    }

    fn answered(&self, seal: u8) -> Vec<u8> {
        if !self.deeds.contains_key(&seal) {
            return Vec::new();
        }
        self.deeds
            .iter()
            .filter(|(_, d)| d.answers == Some(seal))
            .map(|(j, _)| *j)
            .collect()
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// I1. Ἡ ἔφοδος καὶ πᾶς ἀναγνώστης οὔτε τῆς τάξεως οὔτε τῆς ἀναδιπλώσεως.
    #[test]
    fn i1_the_feed_is_a_set_function(
        (world, order) in delivery(),
        repeats in prop::collection::vec(any::<prop::sample::Index>(), 0..=8),
        shuffle in any::<u64>(),
    ) {
        let deeds = arrived(&world, &order);
        let altered = reshuffled(&deeds, &repeats, shuffle);
        let (feed, other) = (fold(&deeds), fold(&altered));
        prop_assert_eq!(feed, other);
        prop_assert_eq!(strands(&feed), strands(&other));
        prop_assert_eq!(responses(&feed), responses(&other));
        let (left, right) = deeds.split_at(deeds.len() / 2);
        prop_assert_eq!(intake::merge(fold(left), fold(right)), feed);
    }

    /// I1. Καὶ ἄνευ σφραγίσεως ἡ ἔφοδος σύνολον, καὶ ἡ ἕνωσις ἡ ἀμφοῖν ἔφοδος
    /// ἑκατέρᾳ τάξει· ἡ σύγκρουσις ἀμετάθετος.
    #[test]
    fn i1_holds_even_with_clashing_seals(
        (world, order) in delivery(),
        rivals in rivals(),
        repeats in prop::collection::vec(any::<prop::sample::Index>(), 0..=8),
        shuffle in any::<u64>(),
    ) {
        let mut deeds = arrived(&world, &order);
        deeds.extend(rivals);
        let feed = fold(&deeds);
        let altered = reshuffled(&deeds, &repeats, shuffle);
        prop_assert_eq!(fold(&altered), feed);
        let (left, right) = altered.split_at(altered.len() / 2);
        prop_assert_eq!(intake::merge(fold(left), fold(right)), feed);
        prop_assert_eq!(intake::merge(fold(right), fold(left)), feed);
    }

    /// I2, I3, I4. Τὸ πρότερον τοῦ συνημμένου τοῦ αὐτοῦ σφραγίσαντος καὶ
    /// ἐλάττονος χρόνου· ἐρριζωμένον τότε καὶ μόνον ὅταν ἀρχὴν ἔχῃ, μίαν καὶ τοῦ
    /// αὐτοῦ σφραγίσαντος.
    #[test]
    fn i2_i3_i4_attachment_is_own_and_earlier_and_roots_at_one_opening(
        (world, order) in delivery(),
    ) {
        let feed = fold(&arrived(&world, &order));
        let table = rooted(&feed);
        for k in 0..64u8 {
            match tie(&feed, k) {
                Some(Tie::Attached(p)) => {
                    let (d, q) = (intake::deed(&feed, k).unwrap(), intake::deed(&feed, p).unwrap());
                    prop_assert_eq!(d.sealer, q.sealer);
                    prop_assert!(q.stamp < d.stamp);
                    prop_assert_eq!(d.continues, Some(p));
                }
                Some(Tie::Foreign(p)) => {
                    prop_assert!(!table[usize::from(k)]);
                    let q = intake::deed(&feed, p).unwrap();
                    prop_assert_ne!(q.sealer, intake::deed(&feed, k).unwrap().sealer);
                }
                Some(Tie::Inverted(_) | Tie::Coeval(_) | Tie::Awaiting(_)) | None => {
                    prop_assert!(!table[usize::from(k)]);
                }
                Some(Tie::Opening) => prop_assert!(table[usize::from(k)]),
            }
            let walked = chain(&feed, k);
            let found = origin(&feed, k, 64);
            prop_assert_eq!(found.is_some(), table[usize::from(k)]);
            if let Some(o) = found {
                prop_assert_eq!(walked.last().copied(), Some(o));
                prop_assert_eq!(tie(&feed, o), Some(Tie::Opening));
                prop_assert_eq!(
                    intake::deed(&feed, o).unwrap().sealer,
                    intake::deed(&feed, k).unwrap().sealer
                );
                for &j in &walked {
                    prop_assert!(table[usize::from(j)]);
                }
            }
            let mut sorted = walked[1..].to_vec();
            sorted.sort_unstable();
            prop_assert_eq!(marked(&history(&feed, k)), sorted);
        }
    }

    /// I5, I6. Ἑκάστης σφραγῖδος ἓν ἔργον ἐχούσης ἡ ἄφιξις τὰ δεικνύμενα ἔργα, τὰ
    /// ἐρριζωμένα, τὰς ἱστορίας, τὰς τοῦ τέλους θέσεις καὶ τὰς ἀμοιβὰς αὔξει
    /// μόνον, καὶ ἀρχὴ εὑρεθεῖσα μένει· μόνος ὁ ἀναμένων λύεται, καὶ κεφαλὴ
    /// μόνον ὑπὸ τοῦ ἀφικνουμένου αὐτῇ συναπτομένου παύεται.
    #[test]
    fn i5_i6_with_one_deed_per_seal_arrival_grows_all_but_heads((world, order) in delivery()) {
        let deeds = arrived(&world, &order);
        let mut feed = intake::empty();
        for d in deeds {
            let next = intake::admit(feed, d);
            let (was, now) = (strands(&feed), strands(&next));
            let (said, says) = (responses(&feed), responses(&next));
            for (i, &k) in SEALS.iter().enumerate() {
                if k < 64 {
                    prop_assert!(!was.rooted[usize::from(k)] || now.rooted[usize::from(k)]);
                }
                if let Some(x) = intake::deed(&feed, k) {
                    prop_assert_eq!(intake::deed(&next, k), Some(x));
                }
                match was.ties[i] {
                    Some(Tie::Awaiting(_)) | None => {}
                    held => prop_assert_eq!(now.ties[i], held),
                }
                if was.origins[i].is_some() {
                    prop_assert_eq!(now.origins[i], was.origins[i]);
                }
                for j in 0..64 {
                    prop_assert!(!was.histories[i][j] || now.histories[i][j]);
                    prop_assert!(!said[i][j] || says[i][j]);
                }
                prop_assert!(!was.reposits[i] || now.reposits[i]);
            }
            for (before, after) in was.heads.iter().zip(&now.heads) {
                for h in marked(before) {
                    if !after[usize::from(h)] {
                        prop_assert_eq!(tie(&next, d.seal), Some(Tie::Attached(h)));
                    }
                }
            }
            feed = next;
        }
    }

    /// I7. Οὐδεμία κεφαλὴ ἐν τῇ ἱστορίᾳ ἄλλης· ἑκάστῳ ἐρριζωμένῳ κεφαλή, ἢ αὐτὸ ἢ
    /// ὑπεράνω αὐτοῦ.
    #[test]
    fn i7_heads_are_an_antichain_and_never_absent((world, order) in delivery()) {
        let feed = fold(&arrived(&world, &order));
        let table = rooted(&feed);
        let all: Vec<[bool; 64]> = (0..3).map(|s| heads(&feed, s)).collect();
        for (s, current) in all.iter().enumerate() {
            for h in marked(current) {
                prop_assert!(table[usize::from(h)]);
                prop_assert_eq!(usize::from(intake::deed(&feed, h).unwrap().sealer), s);
                for other in all.iter().flat_map(marked) {
                    prop_assert!(!history(&feed, h)[usize::from(other)]);
                }
            }
        }
        for k in marked(&table) {
            let s = intake::deed(&feed, k).unwrap().sealer;
            let below = marked(&all[usize::from(s)])
                .into_iter()
                .any(|h| h == k || history(&feed, h)[usize::from(k)]);
            prop_assert!(below, "τὸ ἐρριζωμένον {} ὑπὸ κεφαλήν", k);
        }
    }

    /// I8. Δύο σύνδεσμοι· ἑκάστης σφραγῖδος ἓν ἔργον ἐχούσης, ὁ ἀνθ' οὗ οὐδένα
    /// τῆς ἱστορίας ἀναγνώστην κινεῖ, οὐδὲ ἡ συνέχεια τὸν τῶν ἀμοιβῶν. Ἡ δ' ἐν
    /// ἑκατέρῳ σύγκρουσις ἀμφοτέρους κινεῖ (`a_clash_in_either_link_moves_both_readers`).
    #[test]
    fn i8_the_two_relations_stay_apart(
        (world, order) in delivery(),
        answers in prop::collection::vec(link(), 24),
        continuations in prop::collection::vec(link(), 24),
    ) {
        let deeds = arrived(&world, &order);
        let reanswered: Vec<Deed> = deeds.iter()
            .map(|d| Deed { answers: answers[usize::from(d.seal)], ..*d })
            .collect();
        let relinked: Vec<Deed> = deeds.iter()
            .map(|d| Deed { continues: continuations[usize::from(d.seal)], ..*d })
            .collect();
        let feed = fold(&deeds);
        prop_assert_eq!(strands(&fold(&reanswered)), strands(&feed));
        prop_assert_eq!(responses(&fold(&relinked)), responses(&feed));
    }

    /// I9. Οὐδεὶς σύνδεσμος ἄνευ δηλώσεως· οὔτε ἐκ γειτνιάσεως οὔτε ἐκ τέλους
    /// οὔτε ἐξ ὕλης.
    #[test]
    fn i9_ties_are_declared_never_inferred((world, order) in delivery()) {
        let deeds: Vec<Deed> = arrived(&world, &order)
            .into_iter()
            .map(|d| Deed { continues: None, ..d })
            .collect();
        let feed = fold(&deeds);
        for k in 0..64u8 {
            if intake::deed(&feed, k).is_some() {
                prop_assert_eq!(tie(&feed, k), Some(Tie::Opening));
                prop_assert_eq!(marked(&history(&feed, k)), Vec::<u8>::new());
            }
        }
        prop_assert_eq!(rooted(&feed), core::array::from_fn(|i| intake::deed(&feed, u8::try_from(i).unwrap()).is_some()));
    }

    /// I10. Ἡ τοῦ τέλους θέσις τοπική· τὸ ἔργον καὶ τὸ πρότερον μόνα: ἄνευ τῶν
    /// ἄλλων ἔργων ἡ αὐτή.
    #[test]
    fn i10_reposition_reads_only_the_deed_and_its_predecessor((world, order) in delivery()) {
        let deeds = arrived(&world, &order);
        let feed = fold(&deeds);
        for k in 0..24u8 {
            let near: Vec<Deed> = deeds
                .iter()
                .copied()
                .filter(|d| d.seal == k || Some(d.seal) == world[usize::from(k)].continues)
                .collect();
            prop_assert_eq!(reposits(&fold(&near), k), reposits(&feed, k));
        }
    }

    /// Πᾶς ἀναγνώστης ὡς ἡ ἀνεξάρτητος ἀνάγνωσις, καὶ συγκρουομένων καὶ τῶν
    /// προτέρων ἔξω τοῦ κόσμου ἢ τοῦ πεδίου ὀνομαζόντων.
    #[test]
    fn every_reader_matches_an_independent_walk((world, order) in delivery(), rivals in rivals()) {
        let mut deeds = arrived(&world, &order);
        deeds.extend(rivals);
        let feed = fold(&deeds);
        let oracle = Oracle::new(&deeds);
        let table = rooted(&feed);
        for k in SEALS {
            prop_assert_eq!(tie(&feed, k), oracle.tie(k), "{}", k);
            let mut expected = oracle.walk(k);
            expected.sort_unstable();
            prop_assert_eq!(marked(&history(&feed, k)), expected, "{}", k);
            prop_assert_eq!(origin(&feed, k, 64), oracle.origin(k), "{}", k);
            prop_assert_eq!(reposits(&feed, k), oracle.reposits(k), "{}", k);
            prop_assert_eq!(marked(&answered(&feed, k)), oracle.answered(k), "{}", k);
            if k < 64 {
                prop_assert_eq!(table[usize::from(k)], oracle.origin(k).is_some(), "{}", k);
            }
        }
        for sealer in 0..4 {
            prop_assert_eq!(marked(&heads(&feed, sealer)), oracle.heads(sealer), "{}", sealer);
        }
    }
}
