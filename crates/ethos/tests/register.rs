//! Ἰδία πεῖρα τοῦ τῶν ψηφισμάτων καταλόγου (R-8, R-16, R-28). Ὁ καθαρὸς
//! πυρὴν τῆς `Ψήφισμα::κρατεῖ` τάξεως, τῆς `Νομοθεσία::τιθέναι` πτύξεως καὶ
//! τῆς `κρίνειν_ὁμόνοιαν` κρίσεως ἐπὶ πεπερασμένων πινάκων. Οὐδὲν δημόσιον
//! εἶδος· ἑκάστη κλεὶς σύμβολον `u8`, ἡ τάξις τῆς παραγωγῆς τιμῆς ἐν τῷ
//! δείγματι (`binding`).
//!
//! Ὑπόθεσις ἡ σφράγισις· ἡ αὐτὴ σφραγὶς τὴν αὐτὴν ὕλην καὶ τὸ αὐτὸ
//! ἡγεμονικὸν φέρει, ὡς ἐν τῇ παραγωγῇ διὰ τῆς ὑπογραφῆς. Ταύτης οὔσης ἡ
//! πτύξις οὔτε τῆς τάξεως ἀφίξεως οὔτε τῆς ἀναδιπλώσεως ἐξαρτᾶται· ἄνευ δὲ
//! ταύτης ἐξαρτᾶται (`unsealed_order_dependent`).

/// Ψήφισμα ἐν συμβόλοις. Τὸ `leading` τὸ ἡγεμονικόν· ἡ τάξις οὐδέποτε αὐτὸ
/// ἀναγινώσκει, ἐν δὲ τῇ παραγωγῇ τῇ σφραγῖδι διὰ τῆς ὑπογραφῆς συνδεῖται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Decree {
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
}

/// Ἡ ἰσότης κατὰ πᾶν πεδίον, ὡς ἡ τοῦ `Ψήφισμα` ἰσότης.
fn same(a: Decree, b: Decree) -> bool {
    a.matter == b.matter
        && a.leading == b.leading
        && a.weight == b.weight
        && a.stamp == b.stamp
        && a.seal == b.seal
        && a.wise == b.wise
        && a.many == b.many
        && a.catalogue == b.catalogue
        && a.rule == b.rule
        && a.witnesses == b.witnesses
}

/// Εἰ τὸ `a` τοῦ `b` κρατεῖ (αὐστηρῶς), ὡς ἡ `κρατεῖ`· τὸ μεῖζον κρατεῖ.
/// Πρῶτον τὸ βάρος, εἶτα ὁ χρόνος (lex posterior), εἶτα ἡ σφραγίς, οἱ σοφοί,
/// οἱ πολλοί (R-8), τέλος ὁ κατάλογος, ὁ κανών, οἱ μάρτυρες (R-28). Τὰ μετὰ
/// τὸν χρόνον λείψανον ἀμυντικὸν ὑπὲρ τῆς ὁλότητος (R-8), οὐ πρόσθετον βάρος.
fn prevails(a: Decree, b: Decree) -> bool {
    if a.weight != b.weight {
        return a.weight > b.weight;
    }
    if a.stamp != b.stamp {
        return a.stamp > b.stamp;
    }
    if a.seal != b.seal {
        return a.seal > b.seal;
    }
    if a.wise != b.wise {
        return a.wise > b.wise;
    }
    if a.many != b.many {
        return a.many > b.many;
    }
    if a.catalogue != b.catalogue {
        return a.catalogue > b.catalogue;
    }
    if a.rule != b.rule {
        return a.rule > b.rule;
    }
    a.witnesses > b.witnesses
}

/// Ὁ κατάλογος καθ' ὕλην. Τὸ πεδίον ἴδιον καὶ ἡ `enact` ὁ μόνος γραφεύς,
/// ὥστε ἑκάστη θέσις ἢ κενὴ ἢ τὸ ταύτης τῆς ὕλης κρατοῦν φέρει.
mod enactment {
    use super::{Decree, prevails, same};

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Register {
        decrees: [Option<Decree>; 64],
    }

    pub fn empty() -> Register {
        Register {
            decrees: [None; 64],
        }
    }

    /// Τὸ τῆς `τιθέναι` σῶμα. Κενῆς τῆς θέσεως τίθεται· κρατοῦν μετατίθησι τὸ
    /// κείμενον· ἄλλως μένει, ἀποδιδοὺς εἰ τὸ αὐτὸ ἤδη κεῖται. Ἔξω τῶν
    /// ἑξήκοντα καὶ τεσσάρων ὑλῶν οὐδέν.
    pub fn enact(register: Register, decree: Decree) -> (Register, bool) {
        if decree.matter >= 64 {
            return (register, false);
        }
        let standing = register.decrees[decree.matter as usize];
        match standing {
            None => {
                let mut next = register;
                next.decrees[decree.matter as usize] = Some(decree);
                (next, true)
            }
            Some(held) => {
                if prevails(decree, held) {
                    let mut next = register;
                    next.decrees[decree.matter as usize] = Some(decree);
                    (next, true)
                } else {
                    (register, same(held, decree))
                }
            }
        }
    }

    /// Τὸ περὶ τῆς ὕλης κρατοῦν, ὡς ἡ `νόμος(ὕλη)`.
    pub fn prevailing(register: &Register, matter: u8) -> Option<Decree> {
        if matter >= 64 {
            return None;
        }
        register.decrees[matter as usize]
    }
}

use enactment::Register;

/// Τὰ ψηφίσματα κατὰ τάξιν ἀφίξεως· μόνα τὰ πρῶτα `used` ἀριθμεῖται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Decrees {
    decrees: [Decree; 16],
    used: u8,
}

fn fold_from(register: Register, log: &Decrees, index: u8) -> Register {
    if index >= 16 || index >= log.used {
        return register;
    }
    let (next, _) = enactment::enact(register, log.decrees[index as usize]);
    fold_from(next, log, index + 1)
}

/// Ἡ πτύξις ἐκ κενοῦ καταλόγου, ὡς ἡ τῆς `Νομοθεσία` διαδοχικὴ `τιθέναι`.
fn fold(log: &Decrees) -> Register {
    fold_from(enactment::empty(), log, 0)
}

/// Ἡ μιᾶς ὕλης κρίσις (R-16)· ἀπών, κοινός, ἐν μιᾷ μόνῃ, διάφορος.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Accord {
    Absent,
    Common,
    OnlyFirst,
    OnlySecond,
    Differ,
}

/// Κοινὸς μόνον ὁ αὐτὸς νόμος· τὸ αὐτὸ ἡγεμονικὸν ὑπὸ ἑτέρᾳ σφραγῖδι διάφορον.
fn accord(first: &Register, second: &Register, matter: u8) -> Accord {
    let a = enactment::prevailing(first, matter);
    let b = enactment::prevailing(second, matter);
    match a {
        None => match b {
            None => Accord::Absent,
            Some(_) => Accord::OnlySecond,
        },
        Some(x) => match b {
            None => Accord::OnlyFirst,
            Some(y) => {
                if same(x, y) {
                    Accord::Common
                } else {
                    Accord::Differ
                }
            }
        },
    }
}

/// Αἱ τέσσαρες τάξεις τῆς `ΚρίσιςὉμονοίας` ὡς πίνακες ὑλῶν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Concord {
    common: [bool; 64],
    only_first: [bool; 64],
    only_second: [bool; 64],
    differ: [bool; 64],
}

fn concord_from(first: &Register, second: &Register, index: u8, out: Concord) -> Concord {
    if index >= 64 {
        return out;
    }
    let mut next = out;
    match accord(first, second, index) {
        Accord::Absent => {}
        Accord::Common => next.common[index as usize] = true,
        Accord::OnlyFirst => next.only_first[index as usize] = true,
        Accord::OnlySecond => next.only_second[index as usize] = true,
        Accord::Differ => next.differ[index as usize] = true,
    }
    concord_from(first, second, index + 1, next)
}

/// Πᾶσα ὕλη ἐξετάζεται, ὡς ἡ `κρίνειν_ὁμόνοιαν`.
fn concord(first: &Register, second: &Register) -> Concord {
    concord_from(
        first,
        second,
        0,
        Concord {
            common: [false; 64],
            only_first: [false; 64],
            only_second: [false; 64],
            differ: [false; 64],
        },
    )
}

fn any_from(table: &[bool; 64], index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if table[index as usize] {
        return true;
    }
    any_from(table, index + 1)
}

/// Ἡ `ὁμόνοια`· κοινὸς εἷς γε, ἀπὼν δὲ ἢ διάφορος μηδείς. Δύο κενοὶ
/// κατάλογοι οὐχ ὁμονοοῦσιν.
fn agree(concord: &Concord) -> bool {
    any_from(&concord.common, 0)
        && !any_from(&concord.only_first, 0)
        && !any_from(&concord.only_second, 0)
        && !any_from(&concord.differ, 0)
}

#[cfg(test)]
#[path = "register/scenarios.rs"]
mod scenarios;

#[cfg(test)]
#[path = "register/binding.rs"]
mod binding;
