//! Πεπερασμένη ἰδία πεῖρα τῶν λόγων περὶ ἐπεισοδίου καὶ τῶν ἐνστάσεων
//! αὐτῶν (RQ34 §8.1, §9, §13). Ἐκτὸς παντὸς δημοσίου κριτοῦ καὶ χωρὶς τῆς
//! τοῦ `attribution` ἐπιγραφῆς, ἣ ἄθικτος μένει· οὐδεὶς ἀριθμός, οὐδὲ βάρος,
//! οὐδὲ ὅρος, οὐδὲ τετάρτη ἐπιγραφή (P-13). Τὰ στάδια χωρίς: τὸ ἔγκυρον,
//! τὸ ἐπεχόμενον, ἡ σύνταξις τῶν ἐνστάσεων, ἡ ἐπιγραφὴ τῶν λόγων, ἡ προβολή.
//! Αἱ σφραγῖδες `u8` ἐν 0..64, καὶ τὸ 255 οὐδὲν ὀνομάζει.

/// Τὰ σχήματα (§10, §11). `Nonadherence` τὸ A, οὐκ ἐμμένειν οἷς
/// ἐβουλεύσαντο (Η.7 1150b19-22)· `Abandonment` τὸ B· `Weakness` τὸ W, ἐπὶ
/// λόγῳ A· `Excuse` καὶ `Objection` οἱ τοῦ ἐνισταμένου. Ὀνόματα ζητήσεως,
/// οὐκ ἐπιγραφαί.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Scheme {
    Nonadherence,
    Abandonment,
    Weakness,
    Excuse,
    Objection,
}

/// Αἱ προτάσεις ἃς τὸ σχῆμα ἀπαιτεῖ (§8.1, §10, §11)· ἑκάστη ὑπὸ εὑρήματος
/// λύεται, οὐδέποτε ὑπὸ δηλώσεως.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Requisite {
    Identity,
    Formation,
    Deliberation,
    ScopeMatch,
    Priority,
    Opportunity,
    Deviation,
    Fitting,
    Applicable,
    Passion,
    Discharge,
    Availability,
    Bearing,
    Unfitness,
    Linkage,
    Challenge,
    Resistance,
    Pardon,
    Grounds,
}

/// `Found` εὕρημα ὑπὸ τεκμηρίων· `Declared` ὅτι δήλωσις ἐγένετο, οὐχ ἡ
/// ἀλήθεια αὐτῆς (R-45)· `Silent` ὅτι οὐδεὶς λόγος ἐδόθη. Μόνον τὸ `Found`
/// πρότασιν λύει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Form {
    Found,
    Declared,
    Silent,
}

/// Ἀντισυλλογισμὸς τοῦ συμπεράσματος, ὑποτομὴ τῆς ἀγωγῆς, ἢ ἀναίρεσις
/// προτάσεως (§13; Pollock). Τὸ εἶδος τὸν τόπον ὁρίζει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Thrust {
    Rebuttal,
    Undercutting,
    Undermining,
}

/// Τίς δεῖξαι ὀφείλει (§9)· ἀνεξάρτητον τοῦ εἴδους, καὶ μόνον ὑπὸ ἀναγραφῆς
/// λύεται. Οὐδεμία ὑπόθεσις· ἡ μὴ ἀναθεώρησις οὐδέποτε ὑποτίθεται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Burden {
    Proponent,
    Challenger,
    Exception,
}

/// Εὕρημα ἐν ἐπεισοδίῳ, ἐπὶ τεκμηρίοις `rests`. Ἡ ἀπουσία ἀναθεωρήσεως
/// εὕρημα `Discharge` ἐστίν, ἐσφραγισμένον καὶ ἀναιρετόν· ἐκ κενοῦ οὐδέποτε.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Finding {
    seal: u8,
    episode: u8,
    requisite: Requisite,
    form: Form,
    rests: [u8; 2],
    rests_used: u8,
}

/// Λόγος· αἱ προτάσεις κατὰ τὴν τοῦ σχήματος τάξιν, τὰ δὲ `support` λόγοι
/// ὑφ' οἷς ὁ λόγος κεῖται. Τὸ `suspended` τὸ ἐπεχόμενον, οὐ τὸ ἄκυρον.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Argument {
    seal: u8,
    episode: u8,
    scheme: Scheme,
    premises: [u8; 8],
    premises_used: u8,
    support: [u8; 4],
    support_used: u8,
    suspended: bool,
}

/// Ἔνστασις ἐκ λόγου `from` ἐπὶ ἀναγραφὴν `to`· τὸ `question` τὸ κρίσιμον
/// ἐρώτημα, σύμβολον ἀναφερόμενον.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Attack {
    seal: u8,
    from: u8,
    to: u8,
    thrust: Thrust,
    question: u8,
    burden: Burden,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Entry {
    Vacant,
    Finding(Finding),
    Argument(Argument),
    Attack(Attack),
}

/// Αὐξανόμενον σύνολον κατὰ σφραγῖδα· ἡ θέσις ἡ σφραγίς.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Docket {
    entries: [Entry; 64],
}

/// Τὸ ζητούμενον: σχῆμα ἐν ἐπεισοδίῳ. Ἡ προβολὴ κατὰ ζήτημα ὑπαρκτική·
/// εἷς λόγος δεκτὸς ἀρκεῖ (§14).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Query {
    scheme: Scheme,
    episode: u8,
}

/// Αἱ τρεῖς ἐπιγραφαὶ τῆς προβολῆς (§13.2)· παρουσιάσεως μόνον.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Shown {
    Supported,
    Contested,
    Undetermined,
}

/// Αἱ ἐνστάσεις κατὰ τὸν προσβαλλόμενον: `graph[a][b]` ὅτι ὁ `b` τὸν `a`.
type Graph = [[bool; 64]; 64];

fn arity(scheme: Scheme) -> u8 {
    match scheme {
        Scheme::Nonadherence => 7,
        Scheme::Abandonment => 8,
        Scheme::Weakness => 4,
        Scheme::Excuse => 3,
        Scheme::Objection => 1,
    }
}

// Μόνον τὸ W ἐπὶ λόγῳ κεῖται, τῷ A τοῦ αὐτοῦ ἐπεισοδίου.
fn subarguments(scheme: Scheme) -> u8 {
    match scheme {
        Scheme::Weakness => 1,
        Scheme::Nonadherence | Scheme::Abandonment | Scheme::Excuse | Scheme::Objection => 0,
    }
}

// Θέσις ἀχρησιμοποίητος οὐδὲν ὀνομάζει.
fn padded(value: u8, used: u8, position: u8) -> bool {
    position < used || value == 255
}

fn finding_formed(f: &Finding) -> bool {
    f.seal < 64
        && f.rests_used <= 2
        && padded(f.rests[0], f.rests_used, 0)
        && padded(f.rests[1], f.rests_used, 1)
}

fn premises_padded(a: &Argument) -> bool {
    padded(a.premises[0], a.premises_used, 0)
        && padded(a.premises[1], a.premises_used, 1)
        && padded(a.premises[2], a.premises_used, 2)
        && padded(a.premises[3], a.premises_used, 3)
        && padded(a.premises[4], a.premises_used, 4)
        && padded(a.premises[5], a.premises_used, 5)
        && padded(a.premises[6], a.premises_used, 6)
        && padded(a.premises[7], a.premises_used, 7)
}

fn support_padded(a: &Argument) -> bool {
    padded(a.support[0], a.support_used, 0)
        && padded(a.support[1], a.support_used, 1)
        && padded(a.support[2], a.support_used, 2)
        && padded(a.support[3], a.support_used, 3)
}

fn argument_formed(a: &Argument) -> bool {
    a.seal < 64
        && a.premises_used == arity(a.scheme)
        && a.support_used == subarguments(a.scheme)
        && premises_padded(a)
        && support_padded(a)
}

// Τοπικὸν μόνον· ἡ τῶν ἀναφορῶν ἐγκυρότης τῆς κλειστότητος.
fn well_formed(entry: Entry) -> bool {
    match entry {
        Entry::Vacant => false,
        Entry::Finding(f) => finding_formed(&f),
        Entry::Argument(a) => argument_formed(&a),
        Entry::Attack(x) => x.seal < 64 && x.from < 64 && x.to < 64,
    }
}

/// Τὸ μόνον σημεῖον ὅθεν ἀναγραφὴ εἰς τὸ ἀπόθεμα εἰσέρχεται· ἀριθμὸς ὑπὲρ τὰς
/// θέσεις ἢ σχῆμα ἄλλαις προτάσεσιν ἀπορρίπτεται, οὐ περικόπτεται.
mod minting {
    use super::{Entry, well_formed};

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Minted(Entry);

    pub fn mint(entry: Entry) -> Option<Minted> {
        if well_formed(entry) {
            Some(Minted(entry))
        } else {
            None
        }
    }

    pub fn entry(minted: Minted) -> Entry {
        minted.0
    }
}

use minting::Minted;

fn seal_of(entry: Entry) -> Option<u8> {
    match entry {
        Entry::Vacant => None,
        Entry::Finding(f) => Some(f.seal),
        Entry::Argument(a) => Some(a.seal),
        Entry::Attack(x) => Some(x.seal),
    }
}

// Ἐξ ἀριστερῶν· τὸ ἤδη κείμενον μένει.
fn merge_entry(left: Entry, right: Entry) -> Entry {
    match left {
        Entry::Vacant => right,
        Entry::Finding(_) | Entry::Argument(_) | Entry::Attack(_) => left,
    }
}

// Ἡ αὐτὴ ἀναγραφὴ δὶς εἰσαχθεῖσα οὐδὲν μεταβάλλει (Θ. D).
fn insert(docket: Docket, minted: Minted) -> Docket {
    let entry = minting::entry(minted);
    match seal_of(entry) {
        None => docket,
        Some(seal) => {
            if seal >= 64 {
                return docket;
            }
            let mut next = docket;
            next.entries[seal as usize] = merge_entry(docket.entries[seal as usize], entry);
            next
        }
    }
}

fn ready(table: &[bool; 64], seal: u8) -> bool {
    seal < 64 && table[seal as usize]
}

fn same_requisite(left: Requisite, right: Requisite) -> bool {
    match left {
        Requisite::Identity => matches!(right, Requisite::Identity),
        Requisite::Formation => matches!(right, Requisite::Formation),
        Requisite::Deliberation => matches!(right, Requisite::Deliberation),
        Requisite::ScopeMatch => matches!(right, Requisite::ScopeMatch),
        Requisite::Priority => matches!(right, Requisite::Priority),
        Requisite::Opportunity => matches!(right, Requisite::Opportunity),
        Requisite::Deviation => matches!(right, Requisite::Deviation),
        Requisite::Fitting => matches!(right, Requisite::Fitting),
        Requisite::Applicable => matches!(right, Requisite::Applicable),
        Requisite::Passion => matches!(right, Requisite::Passion),
        Requisite::Discharge => matches!(right, Requisite::Discharge),
        Requisite::Availability => matches!(right, Requisite::Availability),
        Requisite::Bearing => matches!(right, Requisite::Bearing),
        Requisite::Unfitness => matches!(right, Requisite::Unfitness),
        Requisite::Linkage => matches!(right, Requisite::Linkage),
        Requisite::Challenge => matches!(right, Requisite::Challenge),
        Requisite::Resistance => matches!(right, Requisite::Resistance),
        Requisite::Pardon => matches!(right, Requisite::Pardon),
        Requisite::Grounds => matches!(right, Requisite::Grounds),
    }
}

fn found(form: Form) -> bool {
    matches!(form, Form::Found)
}

// Ἔγκυρον εὕρημα τοῦ αὐτοῦ ἐπεισοδίου καὶ τῆς αὐτῆς προτάσεως· δήλωσις ἢ
// σιωπὴ οὐδέποτε (R-45).
fn discharges(docket: &Docket, table: &[bool; 64], seal: u8, r: Requisite, episode: u8) -> bool {
    if !ready(table, seal) {
        return false;
    }
    let entry = docket.entries[seal as usize];
    match entry {
        Entry::Finding(f) => {
            f.episode == episode && same_requisite(f.requisite, r) && found(f.form)
        }
        Entry::Vacant | Entry::Argument(_) | Entry::Attack(_) => false,
    }
}

fn holds(docket: &Docket, table: &[bool; 64], a: &Argument, position: u8, r: Requisite) -> bool {
    discharges(docket, table, a.premises[position as usize], r, a.episode)
}

// Ἔγκυρος λόγος A τοῦ αὐτοῦ ἐπεισοδίου.
fn upholds(docket: &Docket, table: &[bool; 64], seal: u8, episode: u8) -> bool {
    if !ready(table, seal) {
        return false;
    }
    let entry = docket.entries[seal as usize];
    match entry {
        Entry::Argument(b) => matches!(b.scheme, Scheme::Nonadherence) && b.episode == episode,
        Entry::Vacant | Entry::Finding(_) | Entry::Attack(_) => false,
    }
}

// Ταὐτότης, γένεσις, βούλευσις, πεδίον, τὸ πρότερον, ἐξουσία, παράβασις
// (§10.1)· οὐ συνάγει τὸ ἔτι πρέπον οὐδὲ τὴν ἀκρασίαν.
fn nonadherence_holds(docket: &Docket, table: &[bool; 64], a: &Argument) -> bool {
    holds(docket, table, a, 0, Requisite::Identity)
        && holds(docket, table, a, 1, Requisite::Formation)
        && holds(docket, table, a, 2, Requisite::Deliberation)
        && holds(docket, table, a, 3, Requisite::ScopeMatch)
        && holds(docket, table, a, 4, Requisite::Priority)
        && holds(docket, table, a, 5, Requisite::Opportunity)
        && holds(docket, table, a, 6, Requisite::Deviation)
}

// Οὐ βούλευσιν ἐν τῇ γενέσει ἀπαιτεῖ (§11).
fn abandonment_holds(docket: &Docket, table: &[bool; 64], a: &Argument) -> bool {
    holds(docket, table, a, 0, Requisite::Identity)
        && holds(docket, table, a, 1, Requisite::Formation)
        && holds(docket, table, a, 2, Requisite::Priority)
        && holds(docket, table, a, 3, Requisite::Deviation)
        && holds(docket, table, a, 4, Requisite::Availability)
        && holds(docket, table, a, 5, Requisite::Bearing)
        && holds(docket, table, a, 6, Requisite::Unfitness)
        && holds(docket, table, a, 7, Requisite::Linkage)
}

// Ἄνευ λελυμένου τοῦ περὶ ἀναθεωρήσεως ζητήματος οὐδεὶς λόγος W (Θ. R).
fn weakness_holds(docket: &Docket, table: &[bool; 64], a: &Argument) -> bool {
    holds(docket, table, a, 0, Requisite::Fitting)
        && holds(docket, table, a, 1, Requisite::Applicable)
        && holds(docket, table, a, 2, Requisite::Passion)
        && holds(docket, table, a, 3, Requisite::Discharge)
        && upholds(docket, table, a.support[0], a.episode)
}

// Ἡ συγγνώμη τὴν ἀντίστασιν περιλαμβάνει (Η.7 1150b6-11).
fn excuse_holds(docket: &Docket, table: &[bool; 64], a: &Argument) -> bool {
    holds(docket, table, a, 0, Requisite::Challenge)
        && holds(docket, table, a, 1, Requisite::Resistance)
        && holds(docket, table, a, 2, Requisite::Pardon)
}

fn scheme_holds(docket: &Docket, table: &[bool; 64], a: &Argument) -> bool {
    match a.scheme {
        Scheme::Nonadherence => nonadherence_holds(docket, table, a),
        Scheme::Abandonment => abandonment_holds(docket, table, a),
        Scheme::Weakness => weakness_holds(docket, table, a),
        Scheme::Excuse => excuse_holds(docket, table, a),
        Scheme::Objection => holds(docket, table, a, 0, Requisite::Grounds),
    }
}

fn rests_on(table: &[bool; 64], seal: u8, used: u8, position: u8) -> bool {
    used <= position || ready(table, seal)
}

fn finding_admissible(f: &Finding, index: u8, table: &[bool; 64]) -> bool {
    f.seal == index
        && f.rests_used <= 2
        && rests_on(table, f.rests[0], f.rests_used, 0)
        && rests_on(table, f.rests[1], f.rests_used, 1)
}

fn argument_admissible(docket: &Docket, a: &Argument, index: u8, table: &[bool; 64]) -> bool {
    a.seal == index
        && a.premises_used == arity(a.scheme)
        && a.support_used == subarguments(a.scheme)
        && scheme_holds(docket, table, a)
}

// Ἑκάστη ἀναφορὰ ἤδη ἔγκυρος (Θ. V)· οὔτε ἔνστασις οὔτε ἐποχὴ ἐνθάδε.
fn admissible(docket: &Docket, entry: Entry, index: u8, table: &[bool; 64]) -> bool {
    match entry {
        Entry::Vacant => false,
        Entry::Finding(f) => finding_admissible(&f, index, table),
        Entry::Argument(a) => argument_admissible(docket, &a, index, table),
        Entry::Attack(x) => x.seal == index,
    }
}

fn round_from(docket: &Docket, table: &[bool; 64], index: u8, next: [bool; 64]) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = admissible(docket, docket.entries[index as usize], index, table);
    round_from(docket, table, index + 1, next)
}

fn round(docket: &Docket, table: &[bool; 64]) -> [bool; 64] {
    round_from(docket, table, 0, [false; 64])
}

fn same_table(left: &[bool; 64], right: &[bool; 64], index: u8) -> bool {
    if index >= 64 {
        return true;
    }
    if left[index as usize] != right[index as usize] {
        return false;
    }
    same_table(left, right, index + 1)
}

fn iterate(docket: &Docket, table: [bool; 64], fuel: u8) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = round(docket, &table);
    if same_table(&next, &table, 0) {
        return table;
    }
    iterate(docket, next, fuel - 1)
}

// Ἡ ἐλαχίστη κλειστότης (Kleene)· ἑξήκοντα τέσσαρες γύροι ἀρκοῦσιν.
fn validity(docket: &Docket) -> [bool; 64] {
    iterate(docket, [false; 64], 64)
}

fn carried(table: &[bool; 64], seal: u8, used: u8, position: u8) -> bool {
    used <= position || ready(table, seal)
}

// Ἔγκυρος λόγος, οὐκ ἐπεχόμενος, καὶ πάντες ἐφ' οἷς κεῖται ἐπιλεκτοί.
fn eligible_at(docket: &Docket, valid: &[bool; 64], table: &[bool; 64], index: u8) -> bool {
    if !valid[index as usize] {
        return false;
    }
    let entry = docket.entries[index as usize];
    match entry {
        Entry::Argument(a) => {
            !a.suspended
                && carried(table, a.support[0], a.support_used, 0)
                && carried(table, a.support[1], a.support_used, 1)
                && carried(table, a.support[2], a.support_used, 2)
                && carried(table, a.support[3], a.support_used, 3)
        }
        Entry::Vacant | Entry::Finding(_) | Entry::Attack(_) => false,
    }
}

fn eligible_from(
    docket: &Docket,
    valid: &[bool; 64],
    table: &[bool; 64],
    index: u8,
    next: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = eligible_at(docket, valid, table, index);
    eligible_from(docket, valid, table, index + 1, next)
}

fn eligible_iterate(
    docket: &Docket,
    valid: &[bool; 64],
    table: [bool; 64],
    fuel: u8,
) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = eligible_from(docket, valid, &table, 0, [false; 64]);
    if same_table(&next, &table, 0) {
        return table;
    }
    eligible_iterate(docket, valid, next, fuel - 1)
}

// Ἡ ἐποχὴ ἐκτὸς τῆς κλειστότητος τοῦ ἐγκύρου· ἄλλη κλειστότης ἐπὶ τῶν
// ἐγκύρων (§13.1).
fn eligibility(docket: &Docket, valid: &[bool; 64]) -> [bool; 64] {
    eligible_iterate(docket, valid, [false; 64], 64)
}

fn marked(table: &[bool; 64], seal: u8, used: u8, position: u8) -> bool {
    position < used && ready(table, seal)
}

fn rest_marked(f: &Finding, table: &[bool; 64]) -> bool {
    marked(table, f.rests[0], f.rests_used, 0) || marked(table, f.rests[1], f.rests_used, 1)
}

fn premise_marked(a: &Argument, table: &[bool; 64]) -> bool {
    marked(table, a.premises[0], a.premises_used, 0)
        || marked(table, a.premises[1], a.premises_used, 1)
        || marked(table, a.premises[2], a.premises_used, 2)
        || marked(table, a.premises[3], a.premises_used, 3)
        || marked(table, a.premises[4], a.premises_used, 4)
        || marked(table, a.premises[5], a.premises_used, 5)
        || marked(table, a.premises[6], a.premises_used, 6)
        || marked(table, a.premises[7], a.premises_used, 7)
}

fn support_marked(a: &Argument, table: &[bool; 64]) -> bool {
    marked(table, a.support[0], a.support_used, 0)
        || marked(table, a.support[1], a.support_used, 1)
        || marked(table, a.support[2], a.support_used, 2)
        || marked(table, a.support[3], a.support_used, 3)
}

fn argument_marked(a: &Argument, table: &[bool; 64]) -> bool {
    premise_marked(a, table) || support_marked(a, table)
}

fn depends_at(docket: &Docket, target: u8, table: &[bool; 64], index: u8) -> bool {
    if index == target {
        return true;
    }
    let entry = docket.entries[index as usize];
    match entry {
        Entry::Finding(f) => rest_marked(&f, table),
        Entry::Argument(a) => argument_marked(&a, table),
        Entry::Vacant | Entry::Attack(_) => false,
    }
}

fn depends_from(
    docket: &Docket,
    target: u8,
    table: &[bool; 64],
    index: u8,
    next: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = depends_at(docket, target, table, index);
    depends_from(docket, target, table, index + 1, next)
}

fn depends_iterate(docket: &Docket, target: u8, table: [bool; 64], fuel: u8) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = depends_from(docket, target, &table, 0, [false; 64]);
    if same_table(&next, &table, 0) {
        return table;
    }
    depends_iterate(docket, target, next, fuel - 1)
}

// Ὅσα ἐπὶ τῷ `target` κεῖται, αὐτὸ σὺν αὐτοῖς.
fn dependence(docket: &Docket, target: u8) -> [bool; 64] {
    depends_iterate(docket, target, [false; 64], 64)
}

// Ἡ ἀναίρεσις εὕρημα στοχάζεται, ὁ ἀντισυλλογισμὸς καὶ ἡ ὑποτομὴ λόγον.
fn fits(thrust: Thrust, target: Entry) -> bool {
    match thrust {
        Thrust::Undermining => matches!(target, Entry::Finding(_)),
        Thrust::Rebuttal | Thrust::Undercutting => matches!(target, Entry::Argument(_)),
    }
}

// Ὁ ἐνιστάμενος ἐπιλεκτός, τὸ στοχαζόμενον ἔγκυρον καὶ τοῦ εἴδους.
fn compiles(docket: &Docket, valid: &[bool; 64], eligible: &[bool; 64], x: &Attack) -> bool {
    if !ready(eligible, x.from) {
        return false;
    }
    if !ready(valid, x.to) {
        return false;
    }
    fits(x.thrust, docket.entries[x.to as usize])
}

fn spread_from(
    graph: Graph,
    eligible: &[bool; 64],
    reach: &[bool; 64],
    from: u8,
    index: u8,
) -> Graph {
    if index >= 64 {
        return graph;
    }
    let mut next = graph;
    if eligible[index as usize] && reach[index as usize] {
        let mut row = graph[index as usize];
        row[from as usize] = true;
        next[index as usize] = row;
    }
    spread_from(next, eligible, reach, from, index + 1)
}

fn compile_from(
    docket: &Docket,
    valid: &[bool; 64],
    eligible: &[bool; 64],
    graph: Graph,
    index: u8,
) -> Graph {
    if index >= 64 {
        return graph;
    }
    let entry = docket.entries[index as usize];
    let next = match entry {
        Entry::Attack(x) => {
            if valid[index as usize] && compiles(docket, valid, eligible, &x) {
                spread_from(graph, eligible, &dependence(docket, x.to), x.from, 0)
            } else {
                graph
            }
        }
        Entry::Vacant | Entry::Finding(_) | Entry::Argument(_) => graph,
    };
    compile_from(docket, valid, eligible, next, index + 1)
}

// Ἡ ἔνστασις ἐπὶ προτάσει ἢ ὑπολόγῳ εἰς πάντα τὰ ἐπ' αὐτῇ κείμενα φθάνει
// (§13.2, ὑπόθεσις τοῦ Θ. G).
fn compile(docket: &Docket, valid: &[bool; 64], eligible: &[bool; 64]) -> Graph {
    compile_from(docket, valid, eligible, [[false; 64]; 64], 0)
}

// Τῶν δεκτῶν τις τοῦτον προσβάλλει.
fn beaten(row: &[bool; 64], accepted: &[bool; 64], index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    let hit = row[index as usize] && accepted[index as usize];
    if hit {
        return true;
    }
    beaten(row, accepted, index + 1)
}

// Πᾶς προσβάλλων ἐπιλεκτὸς ἤδη ὑπὸ δεκτοῦ προσβέβληται.
fn defended(row: &[bool; 64], nodes: &[bool; 64], down: &[bool; 64], index: u8) -> bool {
    if index >= 64 {
        return true;
    }
    let threat = row[index as usize] && nodes[index as usize] && !down[index as usize];
    if threat {
        return false;
    }
    defended(row, nodes, down, index + 1)
}

fn beaten_from(graph: &Graph, accepted: &[bool; 64], index: u8, next: [bool; 64]) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = beaten(&graph[index as usize], accepted, 0);
    beaten_from(graph, accepted, index + 1, next)
}

fn accept_from(
    graph: &Graph,
    nodes: &[bool; 64],
    down: &[bool; 64],
    index: u8,
    next: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] =
        nodes[index as usize] && defended(&graph[index as usize], nodes, down, 0);
    accept_from(graph, nodes, down, index + 1, next)
}

// Ἡ χαρακτηριστικὴ συνάρτησις (Dung)· μονότονος ἐν σταθερῷ γραφήματι μόνον.
fn characteristic(graph: &Graph, nodes: &[bool; 64], accepted: &[bool; 64]) -> [bool; 64] {
    let down = beaten_from(graph, accepted, 0, [false; 64]);
    accept_from(graph, nodes, &down, 0, [false; 64])
}

fn labeling_iterate(graph: &Graph, nodes: &[bool; 64], table: [bool; 64], fuel: u8) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = characteristic(graph, nodes, &table);
    if same_table(&next, &table, 0) {
        return table;
    }
    labeling_iterate(graph, nodes, next, fuel - 1)
}

/// Τὸ IN, ἐλάχιστον σταθερὸν σημεῖον ἐκ τοῦ κενοῦ· τὸ OUT ὑπὸ τοῦ IN
/// προσβαλλόμενον, τὸ UNDEC τὸ λοιπόν, ἀμφότερα παράγωγα. Οὐ ταὐτὸν τῷ τοῦ
/// `attribution` `grounded`, ὃ προτάσεις ἠρεισμένας λέγει.
fn labeling(graph: &Graph, nodes: &[bool; 64]) -> [bool; 64] {
    labeling_iterate(graph, nodes, [false; 64], 64)
}

fn rejected_from(
    graph: &Graph,
    nodes: &[bool; 64],
    accepted: &[bool; 64],
    index: u8,
    next: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = nodes[index as usize] && beaten(&graph[index as usize], accepted, 0);
    rejected_from(graph, nodes, accepted, index + 1, next)
}

fn rejected(graph: &Graph, nodes: &[bool; 64], accepted: &[bool; 64]) -> [bool; 64] {
    rejected_from(graph, nodes, accepted, 0, [false; 64])
}

fn same_scheme(left: Scheme, right: Scheme) -> bool {
    match left {
        Scheme::Nonadherence => matches!(right, Scheme::Nonadherence),
        Scheme::Abandonment => matches!(right, Scheme::Abandonment),
        Scheme::Weakness => matches!(right, Scheme::Weakness),
        Scheme::Excuse => matches!(right, Scheme::Excuse),
        Scheme::Objection => matches!(right, Scheme::Objection),
    }
}

// Ἐπιλεκτὸς λόγος τοῦ ζητουμένου σχήματος καὶ ἐπεισοδίου.
fn candidate(docket: &Docket, eligible: &[bool; 64], query: Query, index: u8) -> bool {
    if !eligible[index as usize] {
        return false;
    }
    let entry = docket.entries[index as usize];
    match entry {
        Entry::Argument(a) => same_scheme(a.scheme, query.scheme) && a.episode == query.episode,
        Entry::Vacant | Entry::Finding(_) | Entry::Attack(_) => false,
    }
}

fn any_candidate(docket: &Docket, eligible: &[bool; 64], query: Query, index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if candidate(docket, eligible, query, index) {
        return true;
    }
    any_candidate(docket, eligible, query, index + 1)
}

fn accepted_candidate(
    docket: &Docket,
    eligible: &[bool; 64],
    accepted: &[bool; 64],
    query: Query,
    index: u8,
) -> bool {
    if index >= 64 {
        return false;
    }
    let hit = accepted[index as usize] && candidate(docket, eligible, query, index);
    if hit {
        return true;
    }
    accepted_candidate(docket, eligible, accepted, query, index + 1)
}

fn attacked(row: &[bool; 64], nodes: &[bool; 64], index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    let hit = row[index as usize] && nodes[index as usize];
    if hit {
        return true;
    }
    attacked(row, nodes, index + 1)
}

fn attacked_candidate(
    docket: &Docket,
    eligible: &[bool; 64],
    graph: &Graph,
    query: Query,
    index: u8,
) -> bool {
    if index >= 64 {
        return false;
    }
    let hit =
        candidate(docket, eligible, query, index) && attacked(&graph[index as usize], eligible, 0);
    if hit {
        return true;
    }
    attacked_candidate(docket, eligible, graph, query, index + 1)
}

/// Ἡ προβολή (§13.2): ἀόριστον ὅταν μηδεὶς λόγος ἐπιλεκτός· ἠρεισμένον ὅταν
/// τις ἐν τῷ IN· ἀμφισβητούμενον ὅταν πάντες OUT ἢ UNDEC.
fn presentation(
    docket: &Docket,
    eligible: &[bool; 64],
    accepted: &[bool; 64],
    query: Query,
) -> Shown {
    if !any_candidate(docket, eligible, query, 0) {
        return Shown::Undetermined;
    }
    if accepted_candidate(docket, eligible, accepted, query, 0) {
        Shown::Supported
    } else {
        Shown::Contested
    }
}

/// Ἡ ὡρισμένη σύμβασις, πρὸς σύγκρισιν μόνον: ἀμφισβητούμενον ὅταν τις
/// ἐπιλεκτὸς ἐνιστάμενος παρῇ, κἂν αὐτὸς προσβεβλημένος ᾖ (H1).
fn raw_presentation(docket: &Docket, eligible: &[bool; 64], graph: &Graph, query: Query) -> Shown {
    if !any_candidate(docket, eligible, query, 0) {
        return Shown::Undetermined;
    }
    if attacked_candidate(docket, eligible, graph, query, 0) {
        Shown::Contested
    } else {
        Shown::Supported
    }
}

fn status(docket: &Docket, query: Query) -> Shown {
    let valid = validity(docket);
    let eligible = eligibility(docket, &valid);
    let graph = compile(docket, &valid, &eligible);
    let accepted = labeling(&graph, &eligible);
    presentation(docket, &eligible, &accepted, query)
}

fn raw_status(docket: &Docket, query: Query) -> Shown {
    let valid = validity(docket);
    let eligible = eligibility(docket, &valid);
    let graph = compile(docket, &valid, &eligible);
    raw_presentation(docket, &eligible, &graph, query)
}

// Νέα ἔνστασις ἐπὶ τοῦτον: ἐν τῷ νέῳ στίχῳ, οὐκ ἐν τῷ παλαιῷ.
fn gained(old: &[bool; 64], row: &[bool; 64], index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    let hit = row[index as usize] && !old[index as usize];
    if hit {
        return true;
    }
    gained(old, row, index + 1)
}

// Σπόρος: κόμβος νέος, ἢ στόχος νέας ἐνστάσεως (RQ37 §3.5).
fn seed_at(
    old: &Graph,
    old_nodes: &[bool; 64],
    graph: &Graph,
    nodes: &[bool; 64],
    index: u8,
) -> bool {
    let fresh = nodes[index as usize] && !old_nodes[index as usize];
    if fresh {
        return true;
    }
    gained(&old[index as usize], &graph[index as usize], 0)
}

fn seeds_from(
    old: &Graph,
    old_nodes: &[bool; 64],
    graph: &Graph,
    nodes: &[bool; 64],
    index: u8,
    next: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = seed_at(old, old_nodes, graph, nodes, index);
    seeds_from(old, old_nodes, graph, nodes, index + 1, next)
}

// Ὃν ἐπηρεασμένος προσβάλλει, καὶ αὐτὸς ἐπηρεασμένος.
fn reach_at(graph: &Graph, seeds: &[bool; 64], table: &[bool; 64], index: u8) -> bool {
    if seeds[index as usize] {
        return true;
    }
    attacked(&graph[index as usize], table, 0)
}

fn reach_from(
    graph: &Graph,
    seeds: &[bool; 64],
    table: &[bool; 64],
    index: u8,
    next: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = reach_at(graph, seeds, table, index);
    reach_from(graph, seeds, table, index + 1, next)
}

fn reach_iterate(graph: &Graph, seeds: &[bool; 64], table: [bool; 64], fuel: u8) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = reach_from(graph, seeds, &table, 0, [false; 64]);
    if same_table(&next, &table, 0) {
        return table;
    }
    reach_iterate(graph, seeds, next, fuel - 1)
}

/// Τὸ ἐπηρεασμένον (RQ37 §3.5): οἱ σπόροι τοῦ `graph` πρὸς τὸ `old`, κόμβοι
/// νέοι καὶ στόχοι νέων ἐνστάσεων, σὺν πᾶσιν οἷς ἐν τῷ νέῳ γραφήματι
/// προσβάλλουσιν. Ἔξω τούτου ἡ ἐπιγραφὴ μένει, ἐὰν τὸ `old` ἐν τῷ νέῳ ᾖ.
fn affected(old: &Graph, old_nodes: &[bool; 64], graph: &Graph, nodes: &[bool; 64]) -> [bool; 64] {
    let seeds = seeds_from(old, old_nodes, graph, nodes, 0, [false; 64]);
    reach_iterate(graph, &seeds, [false; 64], 64)
}

fn retained_from(
    old_in: &[bool; 64],
    region: &[bool; 64],
    index: u8,
    next: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = old_in[index as usize] && !region[index as usize];
    retained_from(old_in, region, index + 1, next)
}

/// Ἡ αὐτὴ ἐπανάληψις τῆς `characteristic` ἐπὶ τοῦ νέου γραφήματος, ἀρχομένη
/// οὐκ ἐκ τοῦ κενοῦ ἀλλ' ἐκ τοῦ παλαιοῦ IN ἔξω τοῦ `region`. Ἴση τῇ `labeling`
/// ὅταν τὸ `old_in` ἡ παλαιὰ ἐπιγραφὴ ᾖ καὶ τὸ `region` τὸ `affected`.
fn relabel(
    graph: &Graph,
    nodes: &[bool; 64],
    old_in: &[bool; 64],
    region: &[bool; 64],
) -> [bool; 64] {
    let seed = retained_from(old_in, region, 0, [false; 64]);
    labeling_iterate(graph, nodes, seed, 64)
}

/// Ὃ ἡ ἀπόδειξις περὶ θέσεως λέγει (RQ42 §4): `Unmarked` οὐδέν, οὐ τὸ UNDEC·
/// `Accepted` IN, `Rejected` OUT, `Unresolved` UNDEC. Ἐσωτερικόν, οὐ τετάρτη
/// ἐπιγραφή.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mark {
    Unmarked,
    Accepted,
    Rejected,
    Unresolved,
}

/// Ἀπόδειξις τῶν ἐπιγραφῶν πρὸς δοθὲν γράφημα, οὐκ ἀναγραφή· `order` ἡ τάξις
/// τῆς ἀποδείξεως, οὐκ ἰσχύς· `reason` ὁ αἴτιος προσβάλλων. Τὸ 255 οὐδὲν
/// ὀνομάζει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Proof {
    marks: [Mark; 64],
    order: [u8; 64],
    reason: [u8; 64],
}

fn earlier(proof: &Proof, b: u8, a: u8) -> bool {
    proof.order[b as usize] < proof.order[a as usize]
}

// Ὁ αἴτιος ἐν 0..64, προσβάλλων τὸν `a`, κόμβος, καὶ ἐπιγεγραμμένος `want`.
fn pointed(graph: &Graph, nodes: &[bool; 64], proof: &Proof, a: u8, want: Mark) -> bool {
    let cause = proof.reason[a as usize];
    if cause >= 64 {
        return false;
    }
    if !graph[a as usize][cause as usize] {
        return false;
    }
    if !nodes[cause as usize] {
        return false;
    }
    let held = proof.marks[cause as usize];
    match want {
        Mark::Unmarked => matches!(held, Mark::Unmarked),
        Mark::Accepted => matches!(held, Mark::Accepted),
        Mark::Rejected => matches!(held, Mark::Rejected),
        Mark::Unresolved => matches!(held, Mark::Unresolved),
    }
}

// Πᾶς προσβάλλων κόμβος OUT καὶ πρότερος τοῦ `a`.
fn answered(row: &[bool; 64], nodes: &[bool; 64], proof: &Proof, a: u8, index: u8) -> bool {
    if index >= 64 {
        return true;
    }
    let held = proof.marks[index as usize];
    let down = match held {
        Mark::Rejected => earlier(proof, index, a),
        Mark::Unmarked | Mark::Accepted | Mark::Unresolved => false,
    };
    let threat = row[index as usize] && nodes[index as usize] && !down;
    if threat {
        return false;
    }
    answered(row, nodes, proof, a, index + 1)
}

// Πᾶς προσβάλλων κόμβος OUT ἢ UNDEC.
fn bounded(row: &[bool; 64], nodes: &[bool; 64], proof: &Proof, index: u8) -> bool {
    if index >= 64 {
        return true;
    }
    let held = proof.marks[index as usize];
    let settled = match held {
        Mark::Rejected | Mark::Unresolved => true,
        Mark::Unmarked | Mark::Accepted => false,
    };
    let threat = row[index as usize] && nodes[index as usize] && !settled;
    if threat {
        return false;
    }
    bounded(row, nodes, proof, index + 1)
}

// Τὸ 255 ἐν τῷ `order` ἀκριβῶς ἐπὶ τῶν `Unmarked` καὶ `Unresolved`, ἐν τῷ
// `reason` ἀκριβῶς ἐπὶ τῶν `Unmarked` καὶ `Accepted`.
fn obligation(graph: &Graph, nodes: &[bool; 64], proof: &Proof, a: u8) -> bool {
    let held = proof.marks[a as usize];
    let rank = proof.order[a as usize];
    let cause = proof.reason[a as usize];
    match held {
        Mark::Unmarked => rank == 255 && cause == 255,
        Mark::Accepted => {
            rank != 255
                && cause == 255
                && nodes[a as usize]
                && answered(&graph[a as usize], nodes, proof, a, 0)
        }
        Mark::Rejected => {
            rank != 255
                && cause != 255
                && nodes[a as usize]
                && pointed(graph, nodes, proof, a, Mark::Accepted)
                && earlier(proof, cause, a)
        }
        Mark::Unresolved => {
            rank == 255
                && cause != 255
                && nodes[a as usize]
                && pointed(graph, nodes, proof, a, Mark::Unresolved)
                && bounded(&graph[a as usize], nodes, proof, 0)
        }
    }
}

fn certified_from(graph: &Graph, nodes: &[bool; 64], proof: &Proof, index: u8) -> bool {
    if index >= 64 {
        return true;
    }
    if !obligation(graph, nodes, proof, index) {
        return false;
    }
    certified_from(graph, nodes, proof, index + 1)
}

/// Ὁ ἔλεγχος τῆς ἀποδείξεως (RQ42 §4.2): IN ὅταν πᾶς προσβάλλων OUT καὶ
/// πρότερος· OUT ὅταν εἷς IN πρότερος προσβάλλῃ· UNDEC ὅταν εἷς UNDEC
/// προσβάλλῃ καὶ πᾶς προσβάλλων OUT ἢ UNDEC ᾖ. Πρὸς τὸ γράφημα μόνον, οὐ
/// πρὸς τὸ ἀπόθεμα· οὐδὲν περὶ τῶν `Unmarked` λέγει.
fn certified(graph: &Graph, nodes: &[bool; 64], proof: &Proof) -> bool {
    certified_from(graph, nodes, proof, 0)
}

#[cfg(test)]
#[path = "argument/fixture.rs"]
mod fixture;

#[cfg(test)]
#[path = "argument/laws.rs"]
mod laws;

#[cfg(test)]
#[path = "argument/proof.rs"]
mod proof;
