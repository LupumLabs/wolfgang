//! Ἰδία πεῖρα τῆς τῶν Τοπικῶν διαζεύξεως πρὸς τὸν κανόνα τῆς κυρώσεως (RQ47
//! §8.8, §12 (6); P-21 (4), (10)(iii); S-27). «Ἔνδοξα δὲ τὰ δοκοῦντα πᾶσιν ἢ
//! τοῖς πλείστοις ἢ τοῖς σοφοῖς, καὶ τούτοις ἢ πᾶσιν ἢ τοῖς πλείστοις ἢ τοῖς
//! μάλιστα γνωρίμοις καὶ ἐνδόξοις» (Τοπ. Α.1; ὄνομα).
//!
//! Ὁ κατάλογος ἑξήκοντα καὶ τεσσάρων θέσεων, ἑκάστῃ μερίδι μία τάξις· ὁ πίναξ
//! τῶν ἐπικυρούντων ἑξήκοντα καὶ τέσσαρα σημεῖα. Ἡ `weighted` τὸ τοῦ
//! `ΚανὼνΚυρώσεως` σχῆμα· αἱ `all`, `most`, `reputable` τὰ τρία μέρη, ἡ
//! `dokesis` ἡ διάζευξις, ἡ `compare` ἡ σύγκρισις. Οὐδὲν δημόσιον εἶδος, οὐδὲν
//! ἀποτέλεσμα μεταβάλλεται· πίναξ γεγονότων τῷ κυρίῳ πρὸ τῆς κρίσεως.
//!
//! Ἑκάστη μερὶς μία θέσις, ὥστε ἑκάστη ἅπαξ μετρεῖται ἐκ κατασκευῆς.

/// Ἡ τάξις μιᾶς θέσεως· `Wise` ὁ σοφός, `Ordinary` εἷς τῶν πολλῶν, `Absent`
/// κενή, οὐδέποτε ἀριθμουμένη.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Seat {
    Absent,
    Wise,
    Ordinary,
}

/// Ποῖαι θέσεις ἀριθμοῦνται· `Present` πᾶσα μὴ κενή.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Among {
    Present,
    Wise,
    Ordinary,
}

/// Ὁ κατάλογος. Μία τάξις καθ' ἑκάστην θέσιν, ὥστε οὐδεμία μερὶς ἐν δυοῖν
/// τάξεσιν· τὸ πεδίον ἴδιον, ἡ `seated` ἡ μόνη γραφή.
mod seating {
    use super::Seat;

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Roster {
        seats: [Seat; 64],
    }

    pub fn empty() -> Roster {
        Roster {
            seats: [Seat::Absent; 64],
        }
    }

    /// Ἡ μερὶς τὴν νέαν τάξιν λαμβάνει, τὴν προτέραν ἀφεῖσα· ἔξω τῶν
    /// ἑξήκοντα καὶ τεσσάρων οὐδέν.
    pub fn seated(roster: Roster, party: u8, seat: Seat) -> Roster {
        if party >= 64 {
            return roster;
        }
        let mut next = roster;
        next.seats[party as usize] = seat;
        next
    }

    pub fn seat(roster: &Roster, party: u8) -> Seat {
        if party >= 64 {
            return Seat::Absent;
        }
        roster.seats[party as usize]
    }
}

use seating::Roster;

/// Τὸ τοῦ `ΚανὼνΚυρώσεως` σχῆμα· τὰ βάρη, τὸ κατώφλιον, τὸ τῶν σοφῶν ἐλάχιστον.
/// Ἐν `u8`, οὐχ ὡς τὸ παράδειγμα ἐν `u32`· 64 · 255 · 2 χωρεῖ, ὥστε οὐδὲν κορέννυται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Rule {
    wise_weight: u8,
    ordinary_weight: u8,
    threshold: u8,
    min_wise: u8,
}

/// Ὁ `ἀριστοτελικός`· 3, 1, 6, 1.
fn production() -> Rule {
    Rule {
        wise_weight: 3,
        ordinary_weight: 1,
        threshold: 6,
        min_wise: 1,
    }
}

/// Τὸ τῶν σοφῶν μέρος (Τοπ. Α.1)· ἢ πᾶσιν ἢ τοῖς πλείστοις ἢ τοῖς μάλιστα
/// γνωρίμοις. Ἡ `Designated` σημεῖα τῶν ὀλίγων· τὰ ἐπὶ μὴ σοφῶν θέσεων ἄκυρα.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WiseArm {
    AllWise,
    MostWise,
    Designated([bool; 64]),
}

/// Αἱ ἐναντιώσεις, πίναξ ἕτερος τοῦ τῶν ἐπικυρούντων. Ἡ παραγωγὴ οὐδεμίαν
/// ἀναγράφει (P-12· ἡ ἀντίρρησις ἔνστασις, οὐδέποτε ἀριθμουμένη).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Dissent {
    marks: [bool; 64],
}

/// Ἡ σύγκρισις τῶν δύο κανόνων ἐφ' ἑνὸς καταλόγου καὶ πίνακος· `Agree` καὶ
/// ὅταν ἀμφότεροι ἀρνῶνται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Class {
    Agree,
    WeightedOnly,
    DokesisOnly,
}

fn every() -> [bool; 64] {
    [true; 64]
}

fn counts(seat: Seat, among: Among) -> bool {
    match among {
        Among::Present => match seat {
            Seat::Absent => false,
            Seat::Wise => true,
            Seat::Ordinary => true,
        },
        Among::Wise => match seat {
            Seat::Wise => true,
            Seat::Absent => false,
            Seat::Ordinary => false,
        },
        Among::Ordinary => match seat {
            Seat::Ordinary => true,
            Seat::Absent => false,
            Seat::Wise => false,
        },
    }
}

/// Αἱ θέσεις ἀπὸ τῆς `index` τοῦ γένους, ἐν ἀμφοτέροις τοῖς πίναξι σημειωμέναι.
fn tally_from(
    roster: &Roster,
    first: &[bool; 64],
    second: &[bool; 64],
    among: Among,
    index: u8,
) -> u32 {
    if index >= 64 {
        return 0;
    }
    let rest = tally_from(roster, first, second, among, index + 1);
    let seat = seating::seat(roster, index);
    if counts(seat, among) && first[index as usize] && second[index as usize] {
        rest + 1
    } else {
        rest
    }
}

fn tally(roster: &Roster, first: &[bool; 64], second: &[bool; 64], among: Among) -> u32 {
    tally_from(roster, first, second, among, 0)
}

/// Τὸ τῆς παραγωγῆς σχῆμα· τὸ σταθμητὸν πλῆθος τοῦ κατωφλίου μὴ ἔλαττον καὶ οἱ
/// σοφοὶ τοῦ ἐλαχίστου μὴ ἐλάττους. Τὸ πλῆθος τοῦ καταλόγου οὐκ ἀναγινώσκεται.
fn weighted(roster: &Roster, table: &[bool; 64], rule: Rule) -> bool {
    let every = every();
    let wise = tally(roster, table, &every, Among::Wise);
    let ordinary = tally(roster, table, &every, Among::Ordinary);
    let weight = wise * rule.wise_weight as u32 + ordinary * rule.ordinary_weight as u32;
    weight >= rule.threshold as u32 && wise >= rule.min_wise as u32
}

/// Πάντες οἱ παρόντες ἐπικυροῦσι, καὶ εἷς γε· ὃ μηδενὶ δοκεῖ οὐ δοκεῖ πᾶσιν.
fn all(roster: &Roster, table: &[bool; 64]) -> bool {
    let every = every();
    let present = tally(roster, &every, &every, Among::Present);
    let endorsing = tally(roster, table, &every, Among::Present);
    endorsing >= 1 && endorsing == present
}

/// Πλείους ἢ οἱ ἡμίσεις τῶν παρόντων· ἡ τοῦ «τοῖς πλείστοις» ἀνάγνωσις πρὸς
/// τὸν κατάλογον δηλωθεῖσα, οὐχ ὑπὸ τοῦ κειμένου δεδομένη.
fn most(roster: &Roster, table: &[bool; 64]) -> bool {
    let every = every();
    let present = tally(roster, &every, &every, Among::Present);
    let endorsing = tally(roster, table, &every, Among::Present);
    2 * endorsing > present
}

/// Τὸ τῶν σοφῶν μέρος. Ἡ `Designated` πάντας τοὺς σημειωμένους σοφοὺς
/// ἀπαιτεῖ, καὶ ἕνα γε· δηλωθεῖσα ἀνάγνωσις τοῦ «τοῖς μάλιστα γνωρίμοις».
fn reputable(roster: &Roster, table: &[bool; 64], arm: WiseArm) -> bool {
    let every = every();
    match arm {
        WiseArm::AllWise => {
            let wise = tally(roster, &every, &every, Among::Wise);
            let endorsing = tally(roster, table, &every, Among::Wise);
            endorsing >= 1 && endorsing == wise
        }
        WiseArm::MostWise => {
            let wise = tally(roster, &every, &every, Among::Wise);
            let endorsing = tally(roster, table, &every, Among::Wise);
            2 * endorsing > wise
        }
        WiseArm::Designated(mask) => {
            let few = tally(roster, &mask, &every, Among::Wise);
            let endorsing = tally(roster, table, &mask, Among::Wise);
            endorsing >= 1 && endorsing == few
        }
    }
}

/// Ἡ διάζευξις· ἢ πᾶσιν ἢ τοῖς πλείστοις ἢ τοῖς σοφοῖς.
fn dokesis(roster: &Roster, table: &[bool; 64], arm: WiseArm) -> bool {
    all(roster, table) || most(roster, table) || reputable(roster, table, arm)
}

/// «θείη γὰρ ἄν τις τὸ δοκοῦν τοῖς σοφοῖς, ἐὰν μὴ ἐναντίον ταῖς τῶν πολλῶν
/// δόξαις ᾖ» (Τοπ. Α.10)· οὐδεὶς τῶν πολλῶν παρὼν ἐναντιοῦται. Ὁ
/// ἐπικυρῶν οὐκ ἐναντιοῦται. Ὅριον δηλωθέν: αἱ ἐναντιώσεις οὐκ ἐκ τοῦ πίνακος
/// τῶν ἐπικυρούντων, καὶ ἡ παραγωγὴ οὐδεμίαν ἀναγράφει.
fn nonopposed(roster: &Roster, table: &[bool; 64], dissent: &Dissent) -> bool {
    opposed_from(roster, table, dissent, 0) == 0
}

fn opposed_from(roster: &Roster, table: &[bool; 64], dissent: &Dissent, index: u8) -> u32 {
    if index >= 64 {
        return 0;
    }
    let rest = opposed_from(roster, table, dissent, index + 1);
    let seat = seating::seat(roster, index);
    if counts(seat, Among::Ordinary) && dissent.marks[index as usize] && !table[index as usize] {
        rest + 1
    } else {
        rest
    }
}

/// Συμφωνοῦσιν, ἢ μόνον τὸ σταθμητὸν δέχεται, ἢ μόνον ἡ διάζευξις.
fn compare(roster: &Roster, table: &[bool; 64], rule: Rule, arm: WiseArm) -> Class {
    let by_weight = weighted(roster, table, rule);
    let by_dokesis = dokesis(roster, table, arm);
    if by_weight == by_dokesis {
        Class::Agree
    } else if by_weight {
        Class::WeightedOnly
    } else {
        Class::DokesisOnly
    }
}

#[cfg(test)]
#[path = "dokesis/scenarios.rs"]
mod scenarios;
