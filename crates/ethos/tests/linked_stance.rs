//! Πεπερασμένη ἰδία πεῖρα τῶν συνδεδεμένων στάσεων τῆς ἐπικυρώσεως (RQ30
//! §6, §7, §8, §9). Ἑκάστη στάσις τῆς δευτέρας γραμματικῆς τὸν προκάτοχον
//! ὀνομάζει· ἡ ἀναδίπλωσις οὐδὲν προστίθησιν, ἡ κεφαλὴ ἐκ τῶν ὀνομάτων. Οὐδὲν
//! δημόσιον εἶδος· αἱ σφραγῖδες, αἱ μερίδες καὶ αἱ προτάσεις σύμβολα `u8`.
//!
//! Ἡ ταυτότης ἐκ τοῦ σώματος, οὐκ ἐκ τῆς ὑπογραφῆς (RQ36 §5, §6)· ὁ κάτοχος
//! τῆς κλειδὸς ἓν σῶμα πολλάκις ὑπογράφειν δύναται, ὥστε ἡ σφραγὶς μάρτυς
//! ἐλεύθερος καὶ οὐδὲν κλειδοῖ. Ἡ σφραγιδόκλειστος καὶ ἡ μικτὴ ἀνάγνωσις
//! μάρτυρες μόνον τῆς διχασίας (§7.1, §7.2).
//!
//! Τὸ ἀπόθεμα κατὰ σῶμα, ἡ ταυτότης παράγωγος (RQ45 §4.2)· σύγκρουσις τὰ
//! ἀμφότερα σώματα φυλάττει. Ἡ `guarded` ἀνάγνωσις κατὰ τὴν τάξιν τῆς §8.1·
//! σύγκρουσις, διχασμός, ὁ παλαιὸς κανών, μία κεφαλή· τὸ `Blocked` οὐδέποτε
//! θετικόν. Ὁ πρότερος γραφεὺς `first_wins` τὸ εὑρετήριον γράφει· ὑπὸ τῇ `Exact`
//! ἀσυγκρούστως, ὑπὸ δὲ τῇ `Aliased` μάρτυς τῆς τάξεως μόνον.

// `Result::is_ok` has no Aeneas model; `matches!` lowers to a plain match.
#![allow(clippy::redundant_pattern_matching)]

/// Ἡ πρᾶξις τῆς στάσεως.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Operation {
    Endorse,
    Retract,
}

/// Ἡ θέσις ἐν τῇ ἱστορίᾳ (§6.3)· ἡ γραμματικὴ καὶ ὁ προκάτοχος ὁμοῦ, ὥστε ἡ
/// παλαιὰ οὐδὲν ὀνομάζειν δύνασθαι. Ἡ `Legacy` ἡ πρώτη γραμματική, αἱ δ' ἄλλαι
/// ἡ δευτέρα· ἡ `Successor` ταυτότητα ὀνομάζει, οὐδέποτε μάρτυρα (RQ36 §5.5).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Context {
    Legacy,
    First,
    Successor(u8),
}

/// Τὸ ὑπογραφόμενον σῶμα· μερίς, πρότασις, πρᾶξις, θέσις. Ἡ ἀναίρεσις ὃν
/// ἀναιρεῖ τὸν προκάτοχον ὀνομάζει, ὥστε οὐδὲν ἕτερον πεδίον στόχου.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Body {
    party: u8,
    proposal: u8,
    operation: Operation,
    context: Context,
}

/// Ἡ ἀναγραφὴ ὡς ἀφικνεῖται· σῶμα, σφραγίς, ἡ τοῦ ἀποθέματος σημείωσις χρόνου,
/// καὶ ἡ ἐπαλήθευσις τῆς ὑπογραφῆς ὡς ὁ δοκιμαστὴς τίθησιν. Ἡ σφραγὶς μάρτυς
/// ἐλεύθερος, εἰσαγόμενος, οὐδέποτε κοπτόμενος· ἑνὸς σώματος πολλαί.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Record {
    body: Body,
    seal: u8,
    stamp: u8,
    valid: bool,
}

/// Τὸ ἐπαληθευμένον σῶμα (RQ36 §12.1)· οὔτε μάρτυς οὔτε σημείωσις. Ἡ
/// ταυτότης `ident(body)`, οὐδέποτε πεδίον, ὥστε ψευδὴς κλεὶς οὐ φέρεται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Stance {
    body: Body,
}

/// Τὰ τοῦ ἀμνήμονος ὁρίου καὶ τοῦ ἀποθέματος ἐλαττώματα· τὸ `Unencodable` σῶμα
/// ἔξω τοῦ πεδίου τῆς ταυτότητος, τὸ `Full` νέον σῶμα πλήρει ἀποθέματι (RQ45
/// §10.3), ἑκάτερον ἀπορριπτόμενον, οὐδέποτε σιωπῇ παρορώμενον.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Defect {
    Unsigned,
    FirstRetraction,
    Unencodable,
    Full,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Entry {
    Vacant,
    Kept(Stance),
}

/// Ἡ ἀνάγνωσις μιᾶς μερίδος ἐπὶ μιᾶς προτάσεως.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outcome {
    Upheld,
    Withdrawn,
    Unsettled,
    Silent,
}

/// Αἱ ἀναγραφαὶ κατὰ τάξιν ἀφίξεως, μετὰ τῶν σημειώσεων καὶ τῶν μαρτύρων·
/// μόναις ταῖς ἀναγνώσεσι τοῖς μάρτυσι (`lww`, `ref_heads`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Log {
    events: [Record; 16],
    used: u8,
}

/// Τὸ μόνον σημεῖον ὅπου στάσις εἰς τὸ ἀπόθεμα τίθεται (RQ45 §4.2, R11).
/// Σύνολον σωμάτων, οὐ ταυτοτήτων· τὰ κείμενα πρῶτα κατὰ τὴν κανονικὴν τάξιν
/// (`less`), αἱ κεναὶ ὕστεραι, ὥστε ἓν σύνολον ἓν ἀπόθεμα ὁποιᾳοῦν τάξει
/// ἀφίξεως. Δύο σώματα μιᾶς ταυτότητος ἀμφότερα κεῖται· ἡ ταυτότης παράγωγος.
mod mint {
    use super::{Body, Defect, Entry, Stance, less, same_body};

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Store {
        slots: [Entry; 64],
    }

    pub fn empty() -> Store {
        Store {
            slots: [Entry::Vacant; 64],
        }
    }

    fn holds_from(store: &Store, body: Body, index: u8) -> bool {
        if index >= 64 {
            return false;
        }
        let entry = store.slots[index as usize];
        let here = match entry {
            Entry::Vacant => false,
            Entry::Kept(s) => same_body(s.body, body),
        };
        if here {
            return true;
        }
        holds_from(store, body, index + 1)
    }

    // Ἡ πρώτη θέσις κενὴ ἢ μείζονος σώματος.
    fn position_from(store: &Store, body: Body, index: u8) -> u8 {
        if index >= 64 {
            return 64;
        }
        let entry = store.slots[index as usize];
        match entry {
            Entry::Vacant => index,
            Entry::Kept(s) => {
                if less(body, s.body) {
                    index
                } else {
                    position_from(store, body, index + 1)
                }
            }
        }
    }

    // Τὸ φερόμενον εἰς τὴν θέσιν, τὸ ἐκβληθὲν εἰς τὴν ἑπομένην.
    fn place_from(store: Store, index: u8, carry: Entry) -> Store {
        if index >= 64 {
            return store;
        }
        let displaced = store.slots[index as usize];
        let mut next = store;
        next.slots[index as usize] = carry;
        place_from(next, index + 1, displaced)
    }

    /// Ἡ ἀναδίπλωσις καὶ ὁ δεύτερος μάρτυς οὐδὲν προστιθέασιν· ἕτερον σῶμα τῆς
    /// αὐτῆς ταυτότητος κεῖται καὶ αὐτό. Πλήρους ὄντος `Full`, οὐδέποτε σιωπή.
    ///
    /// # Errors
    ///
    /// `Defect::Full` ὅταν νέον σῶμα καὶ πᾶσα θέσις κατειλημμένη.
    pub fn insert(store: Store, s: Stance) -> Result<Store, Defect> {
        if holds_from(&store, s.body, 0) {
            return Ok(store);
        }
        let last = store.slots[63];
        if let Entry::Kept(_) = last {
            return Err(Defect::Full);
        }
        let at = position_from(&store, s.body, 0);
        Ok(place_from(store, at, Entry::Kept(s)))
    }

    pub fn slot(store: &Store, index: u8) -> Entry {
        if index >= 64 {
            return Entry::Vacant;
        }
        store.slots[index as usize]
    }
}

use mint::Store;

/// Τὸ τῶν ταυτοτήτων εὑρετήριον, ἡ θέσις `digest(body)`· ἡ καθαρὰ ἀνάγνωσις
/// (`closure`, `heads`, `effect`) ἐπὶ τούτου. Ἐκ τοῦ ἀποθέματος παράγεται
/// (`view`), ἢ ὑπὸ τοῦ προτέρου γραφέως (`first_wins`) καθ' ἑτέραν ὀνομασίαν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct View {
    slots: [Entry; 64],
}

fn lookup(store: &View, index: u8) -> Entry {
    if index >= 64 {
        return Entry::Vacant;
    }
    store.slots[index as usize]
}

/// Ὁ τοῦ εὑρετηρίου γραφεύς. Ὑπὸ τῇ `Exact` ἐπὶ τοῦ πεδίου ἀσύγκρουστος, ὥστε
/// ἡ `view` αὐτῷ χρῆται· ὑπὸ δὲ συγκρουούσῃ ὀνομασίᾳ ἡ πρώτη ἄφιξις κρατεῖ καὶ ἡ
/// ἀνάγνωσις τῆς τάξεως ἀφίξεως ἐξαρτᾶται, μάρτυς μόνον (RQ45 §4.2).
fn first_wins(view: View, naming: Digest, s: Stance) -> View {
    let key = digest(naming, s.body);
    if key >= 64 {
        return view;
    }
    let held = view.slots[key as usize];
    match held {
        Entry::Vacant => {
            let mut next = view;
            next.slots[key as usize] = Entry::Kept(s);
            next
        }
        Entry::Kept(_) => view,
    }
}

fn view_from(store: &Store, at: u8, out: View) -> View {
    if at >= 64 {
        return out;
    }
    let entry = mint::slot(store, at);
    let next = match entry {
        Entry::Vacant => out,
        Entry::Kept(s) => first_wins(out, Digest::Exact, s),
    };
    view_from(store, at + 1, next)
}

/// Τὸ εὑρετήριον τῆς `ident`· ἐνικῆς οὔσης ἐπὶ τοῦ πεδίου οὐδὲν σῶμα ἀπόλλυται.
fn view(store: &Store) -> View {
    view_from(
        store,
        0,
        View {
            slots: [Entry::Vacant; 64],
        },
    )
}

// `matches!` on a place used afterwards lowers to a rebuilt copy; a by-value
// predicate keeps the extracted body plain.
fn is_first(context: Context) -> bool {
    matches!(context, Context::First)
}

fn is_legacy(context: Context) -> bool {
    matches!(context, Context::Legacy)
}

fn is_retract(operation: Operation) -> bool {
    matches!(operation, Operation::Retract)
}

fn in_domain(body: &Body) -> bool {
    body.party < 2 && body.proposal == 7
}

fn class_of(party: u8, operation: Operation) -> u8 {
    match operation {
        Operation::Endorse => {
            if party == 0 {
                0
            } else {
                2
            }
        }
        Operation::Retract => {
            if party == 0 {
                1
            } else {
                3
            }
        }
    }
}

fn first_ident(party: u8, operation: Operation) -> u8 {
    if is_retract(operation) {
        return 255;
    }
    if party == 0 { 4 } else { 22 }
}

// Ἡ τῆς μερίδος ἀλυσίς, ἀπὸ τῆς πρώτης `start`· ἐπικυρώσεις ἐν [start,
// start+9), ἀναιρέσεις ἐν [start+9, start+18). Ἡ ἀναίρεσις ἐπικύρωσιν ὀνομάζει,
// ἡ ἐπικύρωσις ἀναίρεσιν· ἡ ἐσχάτη ἀναίρεσις ἄνευ διαδόχου.
fn chain_ident(start: u8, operation: Operation, predecessor: u8) -> u8 {
    if predecessor < start {
        return 255;
    }
    let offset = predecessor - start;
    if offset >= 17 {
        return 255;
    }
    match operation {
        Operation::Retract => {
            if offset < 9 {
                predecessor + 9
            } else {
                255
            }
        }
        Operation::Endorse => {
            if offset >= 9 {
                predecessor - 8
            } else {
                255
            }
        }
    }
}

// Ἡ ἀλλοτρία ἑπομένη (ξένη μερίς, ὁμοία πρᾶξις, παλαιὸς προκάτοχος)· μόνον
// προκατόχου ὑπὸ 6, ἐν [40, 64) κατὰ γένος.
fn stray_ident(class: u8, predecessor: u8) -> u8 {
    if predecessor >= 6 {
        return 255;
    }
    let base = if class == 0 {
        40
    } else if class == 1 {
        46
    } else if class == 2 {
        52
    } else {
        58
    };
    base + predecessor
}

fn successor_ident(party: u8, operation: Operation, class: u8, predecessor: u8) -> u8 {
    let start = if party == 0 { 4 } else { 22 };
    let linked = chain_ident(start, operation, predecessor);
    if linked < 64 {
        return linked;
    }
    stray_ident(class, predecessor)
}

/// Ἡ ταυτότης τοῦ σώματος (RQ36 §5.3)· συμβολικὴ καὶ ἐνικὴ κωδικοποίησις ἐπὶ
/// ὡρισμένου πεδίου, ἡ τῆς σύνοψεως θέσις ἐν πεπερασμένῳ προτύπῳ. Πεδίον· μερίδες
/// 0 καὶ 1, ἡ πρότασις 7. Παλαιαὶ ἐν [0, 4), πρῶται 4 καὶ 22, αἱ ἀλύσεις ἐν [4,
/// 22) καὶ [22, 40), αἱ ἀλλότριαι ἐν [40, 64). Τὸ ἔξω 255· τὸ ὅριον ἀπορρίπτει.
/// Οὐδεὶς μάρτυς, οὐδεμία σημείωσις εἰσέρχεται.
fn ident(body: Body) -> u8 {
    if !in_domain(&body) {
        return 255;
    }
    let class = class_of(body.party, body.operation);
    let context = body.context;
    match context {
        Context::Legacy => class,
        Context::First => first_ident(body.party, body.operation),
        Context::Successor(predecessor) => {
            successor_ident(body.party, body.operation, class, predecessor)
        }
    }
}

/// Τὸ ἀμνῆμον ὅριον (§6.2)· ἡ ἀνεπαλήθευτος, ἡ πρώτη ἀναίρεσις καὶ τὸ ἔξω τοῦ
/// πεδίου σῶμα ἀπορρίπτονται, ὁ δὲ μάρτυς καὶ ἡ σημείωσις ἀφαιροῦνται.
fn verify(record: Record) -> Result<Stance, Defect> {
    if !record.valid {
        return Err(Defect::Unsigned);
    }
    if is_first(record.body.context) && is_retract(record.body.operation) {
        return Err(Defect::FirstRetraction);
    }
    if ident(record.body) >= 64 {
        return Err(Defect::Unencodable);
    }
    Ok(Stance { body: record.body })
}

/// Ἡ ἄφιξις· ἐπαλήθευσις, εἶτα ἀποθήκη. Τὸ ἐλάττωμα ἀποδίδοται, τὸ δ'
/// ἀπόθεμα μένει παρὰ τῷ καλοῦντι.
fn deliver(store: Store, record: Record) -> Result<Store, Defect> {
    match verify(record) {
        Ok(s) => mint::insert(store, s),
        Err(defect) => Err(defect),
    }
}

fn same_operation(left: Operation, right: Operation) -> bool {
    match left {
        Operation::Endorse => matches!(right, Operation::Endorse),
        Operation::Retract => matches!(right, Operation::Retract),
    }
}

fn ready(table: &[bool; 64], key: u8) -> bool {
    key < 64 && table[key as usize]
}

// Ὁ προκάτοχος δεκτός, τῆς αὐτῆς μερίδος καὶ προτάσεως, τῆς ἐναντίας πράξεως·
// ἡ ἀναίρεσις οὕτως ὃ ἀναιρεῖ ὀνομάζει (§6.4).
fn links(store: &View, table: &[bool; 64], s: &Stance, predecessor: u8) -> bool {
    if !ready(table, predecessor) {
        return false;
    }
    let entry = lookup(store, predecessor);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(held) => {
            held.body.party == s.body.party
                && held.body.proposal == s.body.proposal
                && !same_operation(held.body.operation, s.body.operation)
        }
    }
}

// Ἡ πρώτη ἐπικύρωσις ῥίζα, ἡ παλαιὰ οὐδέποτε (§7.2). Τὴν πρώτην ἀναίρεσιν καὶ
// ἐνταῦθα ἀπορρίπτει, οὐ πιστεύουσα τῷ ὁρίῳ.
fn admissible(store: &View, entry: Entry, index: u8, table: &[bool; 64]) -> bool {
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => {
            if ident(s.body) != index {
                return false;
            }
            let context = s.body.context;
            match context {
                Context::Legacy => false,
                Context::First => matches!(s.body.operation, Operation::Endorse),
                Context::Successor(predecessor) => links(store, table, &s, predecessor),
            }
        }
    }
}

fn round_from(store: &View, table: &[bool; 64], index: u8, next: [bool; 64]) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = admissible(store, lookup(store, index), index, table);
    round_from(store, table, index + 1, next)
}

fn round(store: &View, table: &[bool; 64]) -> [bool; 64] {
    round_from(store, table, 0, [false; 64])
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

// Ἡ ἐλαχίστη κλειστότης κατὰ γύρους (§7.2)· τὸ ἐκκρεμὲς ἀναμένει τὸν προκάτοχον.
fn iterate(store: &View, table: [bool; 64], fuel: u8) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = round(store, &table);
    if same_table(&next, &table, 0) {
        return table;
    }
    iterate(store, next, fuel - 1)
}

fn closure(store: &View) -> [bool; 64] {
    iterate(store, [false; 64], 64)
}

fn in_scope(s: &Stance, party: u8, proposal: u8) -> bool {
    s.body.party == party && s.body.proposal == proposal
}

fn names_at(store: &View, table: &[bool; 64], target: u8, index: u8) -> bool {
    if !table[index as usize] {
        return false;
    }
    let entry = lookup(store, index);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => {
            let context = s.body.context;
            match context {
                Context::Successor(predecessor) => predecessor == target,
                Context::Legacy | Context::First => false,
            }
        }
    }
}

fn named(store: &View, table: &[bool; 64], target: u8, index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if names_at(store, table, target, index) {
        return true;
    }
    named(store, table, target, index + 1)
}

// Κεφαλὴ ἡ δεκτή, ἣν οὐδεμία δεκτὴ ὀνομάζει (§7.3)· οὔτε σημείωσις οὔτε ἄφιξις.
fn head_at(store: &View, table: &[bool; 64], party: u8, proposal: u8, index: u8) -> bool {
    if !table[index as usize] {
        return false;
    }
    let entry = lookup(store, index);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => in_scope(&s, party, proposal) && !named(store, table, index, 0),
    }
}

fn heads_from(
    store: &View,
    table: &[bool; 64],
    party: u8,
    proposal: u8,
    index: u8,
    out: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return out;
    }
    let mut out = out;
    out[index as usize] = head_at(store, table, party, proposal, index);
    heads_from(store, table, party, proposal, index + 1, out)
}

fn heads(store: &View, party: u8, proposal: u8) -> [bool; 64] {
    let table = closure(store);
    heads_from(store, &table, party, proposal, 0, [false; 64])
}

fn linked_at(store: &View, table: &[bool; 64], party: u8, proposal: u8, index: u8) -> bool {
    if !table[index as usize] {
        return false;
    }
    let entry = lookup(store, index);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => in_scope(&s, party, proposal),
    }
}

fn linked_from(store: &View, table: &[bool; 64], party: u8, proposal: u8, index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if linked_at(store, table, party, proposal, index) {
        return true;
    }
    linked_from(store, table, party, proposal, index + 1)
}

fn withdrawn_at(store: &View, table: &[bool; 64], party: u8, proposal: u8, index: u8) -> bool {
    if !head_at(store, table, party, proposal, index) {
        return false;
    }
    let entry = lookup(store, index);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => matches!(s.body.operation, Operation::Retract),
    }
}

fn withdrawn_from(store: &View, table: &[bool; 64], party: u8, proposal: u8, index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if withdrawn_at(store, table, party, proposal, index) {
        return true;
    }
    withdrawn_from(store, table, party, proposal, index + 1)
}

fn legacy_at(store: &View, party: u8, proposal: u8, operation: Operation, index: u8) -> bool {
    let entry = lookup(store, index);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => {
            is_legacy(s.body.context)
                && in_scope(&s, party, proposal)
                && same_operation(s.body.operation, operation)
        }
    }
}

fn legacy_from(store: &View, party: u8, proposal: u8, operation: Operation, index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if legacy_at(store, party, proposal, operation, index) {
        return true;
    }
    legacy_from(store, party, proposal, operation, index + 1)
}

// Μετὰ μίαν δεκτὴν στάσιν τῆς δευτέρας γραμματικῆς ἡ κεφαλὴ κρατεῖ· ἄλλως ὁ
// παλαιὸς κανών, ἐπὶ ἀμφοτέροις οὐδεμία θετικὴ ψῆφος (§7.4).
fn effect(store: &View, party: u8, proposal: u8) -> Outcome {
    let table = closure(store);
    if linked_from(store, &table, party, proposal, 0) {
        if withdrawn_from(store, &table, party, proposal, 0) {
            return Outcome::Withdrawn;
        }
        return Outcome::Upheld;
    }
    let endorsed = legacy_from(store, party, proposal, Operation::Endorse, 0);
    let retracted = legacy_from(store, party, proposal, Operation::Retract, 0);
    if endorsed {
        if retracted {
            return Outcome::Unsettled;
        }
        return Outcome::Upheld;
    }
    if retracted {
        return Outcome::Withdrawn;
    }
    Outcome::Silent
}

fn priority(operation: Operation) -> u8 {
    match operation {
        Operation::Endorse => 0,
        Operation::Retract => 1,
    }
}

fn later(a: Record, b: Record) -> bool {
    if a.stamp != b.stamp {
        return a.stamp > b.stamp;
    }
    priority(a.body.operation) > priority(b.body.operation)
}

// Ἡ ἐπαληθευμένη ἀναγραφὴ τῆς μερίδος καὶ τῆς προτάσεως.
fn counts(event: Record, party: u8, proposal: u8) -> bool {
    if event.body.party != party || event.body.proposal != proposal {
        return false;
    }
    matches!(verify(event), Ok(_))
}

fn replaces(log: &Log, event: Record, best: u8) -> bool {
    if best >= 16 {
        return true;
    }
    later(event, log.events[best as usize])
}

fn lww_from(log: &Log, party: u8, proposal: u8, index: u8, best: u8) -> u8 {
    if index >= 16 || index >= log.used {
        return best;
    }
    let event = log.events[index as usize];
    let next = if counts(event, party, proposal) && replaces(log, event, best) {
        index
    } else {
        best
    };
    lww_from(log, party, proposal, index + 1, next)
}

// Ὁ νῦν κανὼν ὡς μάρτυς μόνον (`ἀναθεώρησις.rs`)· καθ' ἑκάστην μερίδα ὁ
// μέγιστος (σημείωσις, προτεραιότης), ἐπ' ἴσῳ ἡ ἀναίρεσις.
fn lww(log: &Log, party: u8, proposal: u8) -> Outcome {
    let best = lww_from(log, party, proposal, 0, 255);
    if best >= 16 {
        return Outcome::Silent;
    }
    let winner = log.events[best as usize];
    match winner.body.operation {
        Operation::Endorse => Outcome::Upheld,
        Operation::Retract => Outcome::Withdrawn,
    }
}

/// Αἱ δύο ἀπορριφθεῖσαι ταυτότητες (RQ36 §7.1, §7.2), μάρτυρες μόνον. Ἡ
/// `BySeal` κορυφὴν κατὰ σφραγῖδα τίθησι καὶ τὸν προκάτοχον σφραγῖδα ἀναγιγνώσκει,
/// ὡς τὸ πρότερον ἀπόθεμα· ἡ `Hybrid` κορυφὴν κατὰ σῶμα, τὸν δὲ προκάτοχον μάρτυρα
/// εἰς τὸ σῶμα ὃ ὑπέγραψεν ἀνάγει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Naming {
    BySeal,
    Hybrid,
}

fn verified(event: Record) -> bool {
    matches!(verify(event), Ok(_))
}

fn key_of(naming: Naming, event: Record) -> u8 {
    match naming {
        Naming::BySeal => event.seal,
        Naming::Hybrid => ident(event.body),
    }
}

// Ἡ πρώτη ἐπαληθευμένη ἀναγραφὴ ὑπὸ τῇ κλειδί· ἡ πρώτη ἄφιξις κρατεῖ, ὡς τὸ
// πρότερον `insert`.
fn vertex_from(log: &Log, naming: Naming, key: u8, index: u8) -> u8 {
    if index >= 16 || index >= log.used {
        return 255;
    }
    let event = log.events[index as usize];
    if verified(event) && key_of(naming, event) == key {
        return index;
    }
    vertex_from(log, naming, key, index + 1)
}

fn vertex(log: &Log, naming: Naming, key: u8) -> u8 {
    vertex_from(log, naming, key, 0)
}

// Ὁ προκάτοχος ὡς κλείς· τῇ `BySeal` αὐτός, τῇ `Hybrid` ὁ μάρτυς εἰς τὴν τοῦ
// ὑπογεγραμμένου σώματος ταυτότητα.
fn resolve(log: &Log, naming: Naming, predecessor: u8) -> u8 {
    match naming {
        Naming::BySeal => predecessor,
        Naming::Hybrid => {
            let found = vertex(log, Naming::BySeal, predecessor);
            if found >= 16 {
                return 255;
            }
            ident(log.events[found as usize].body)
        }
    }
}

fn ref_links(
    log: &Log,
    naming: Naming,
    table: &[bool; 64],
    event: Record,
    predecessor: u8,
) -> bool {
    let target = resolve(log, naming, predecessor);
    if !ready(table, target) {
        return false;
    }
    let found = vertex(log, naming, target);
    if found >= 16 {
        return false;
    }
    let held = log.events[found as usize];
    held.body.party == event.body.party
        && held.body.proposal == event.body.proposal
        && !same_operation(held.body.operation, event.body.operation)
}

fn ref_admissible(log: &Log, naming: Naming, table: &[bool; 64], index: u8) -> bool {
    let found = vertex(log, naming, index);
    if found >= 16 {
        return false;
    }
    let event = log.events[found as usize];
    let context = event.body.context;
    match context {
        Context::Legacy => false,
        Context::First => matches!(event.body.operation, Operation::Endorse),
        Context::Successor(predecessor) => ref_links(log, naming, table, event, predecessor),
    }
}

fn ref_round_from(
    log: &Log,
    naming: Naming,
    table: &[bool; 64],
    index: u8,
    next: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = ref_admissible(log, naming, table, index);
    ref_round_from(log, naming, table, index + 1, next)
}

fn ref_round(log: &Log, naming: Naming, table: &[bool; 64]) -> [bool; 64] {
    ref_round_from(log, naming, table, 0, [false; 64])
}

fn ref_iterate(log: &Log, naming: Naming, table: [bool; 64], fuel: u8) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = ref_round(log, naming, &table);
    if same_table(&next, &table, 0) {
        return table;
    }
    ref_iterate(log, naming, next, fuel - 1)
}

// Ἡ αὐτὴ ἐλαχίστη κλειστότης, ἄλλῃ ταυτότητι.
fn ref_closure(log: &Log, naming: Naming) -> [bool; 64] {
    ref_iterate(log, naming, [false; 64], 64)
}

fn ref_names_at(log: &Log, naming: Naming, table: &[bool; 64], target: u8, index: u8) -> bool {
    if !table[index as usize] {
        return false;
    }
    let found = vertex(log, naming, index);
    if found >= 16 {
        return false;
    }
    let event = log.events[found as usize];
    let context = event.body.context;
    match context {
        Context::Successor(predecessor) => resolve(log, naming, predecessor) == target,
        Context::Legacy | Context::First => false,
    }
}

fn ref_named(log: &Log, naming: Naming, table: &[bool; 64], target: u8, index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if ref_names_at(log, naming, table, target, index) {
        return true;
    }
    ref_named(log, naming, table, target, index + 1)
}

fn ref_head_at(
    log: &Log,
    naming: Naming,
    table: &[bool; 64],
    party: u8,
    proposal: u8,
    index: u8,
) -> bool {
    if !table[index as usize] {
        return false;
    }
    let found = vertex(log, naming, index);
    if found >= 16 {
        return false;
    }
    let event = log.events[found as usize];
    event.body.party == party
        && event.body.proposal == proposal
        && !ref_named(log, naming, table, index, 0)
}

fn ref_heads_from(
    log: &Log,
    naming: Naming,
    table: &[bool; 64],
    party: u8,
    proposal: u8,
    index: u8,
    out: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return out;
    }
    let mut out = out;
    out[index as usize] = ref_head_at(log, naming, table, party, proposal, index);
    ref_heads_from(log, naming, table, party, proposal, index + 1, out)
}

// Αἱ κεφαλαὶ τῆς ἀπορριφθείσης ταυτότητος· ὁ τῶν μαρτύρων διχασμὸς ἐνταῦθα
// φαίνεται, ἐν δὲ τῷ `heads` οὔ.
fn ref_heads(log: &Log, naming: Naming, party: u8, proposal: u8) -> [bool; 64] {
    let table = ref_closure(log, naming);
    ref_heads_from(log, naming, &table, party, proposal, 0, [false; 64])
}

fn same_context(left: Context, right: Context) -> bool {
    match left {
        Context::Legacy => matches!(right, Context::Legacy),
        Context::First => matches!(right, Context::First),
        Context::Successor(p) => match right {
            Context::Successor(q) => p == q,
            Context::Legacy | Context::First => false,
        },
    }
}

/// Ἡ τῶν σωμάτων ἰσότης, ἡ τῶν κανονικῶν ψηφίων (RQ45 §4.2).
fn same_body(left: Body, right: Body) -> bool {
    left.party == right.party
        && left.proposal == right.proposal
        && same_operation(left.operation, right.operation)
        && same_context(left.context, right.context)
}

fn context_tag(context: Context) -> u8 {
    match context {
        Context::Legacy => 0,
        Context::First => 1,
        Context::Successor(_) => 2,
    }
}

fn context_less(left: Context, right: Context) -> bool {
    let l = context_tag(left);
    let r = context_tag(right);
    if l != r {
        return l < r;
    }
    match left {
        Context::Successor(p) => match right {
            Context::Successor(q) => p < q,
            Context::Legacy | Context::First => false,
        },
        Context::Legacy | Context::First => false,
    }
}

/// Ἡ κανονικὴ τάξις τῶν σωμάτων· μερίς, πρότασις, πρᾶξις, θέσις, ὡς τὰ ψηφία.
/// Μόνον τὸ ἀπόθεμα τάσσει, οὐδεμία ἀνάγνωσις (RQ45 §7.4).
fn less(left: Body, right: Body) -> bool {
    if left.party != right.party {
        return left.party < right.party;
    }
    if left.proposal != right.proposal {
        return left.proposal < right.proposal;
    }
    let l = priority(left.operation);
    let r = priority(right.operation);
    if l != r {
        return l < r;
    }
    context_less(left.context, right.context)
}

/// Ἡ ταυτότης ἐπὶ τοῦ ἀποθέματος. Ἡ `Exact` ἡ `ident` αὐτή· ἡ `Aliased(a, b)`
/// τὸ `b` ὑπὸ τῇ τοῦ `a` ταυτότητι τίθησι, σύγκρουσιν τῆς σύνοψεως πλάττουσα,
/// μάρτυς μόνον (RQ45 §4.1, §13).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Digest {
    Exact,
    Aliased(Body, Body),
}

fn digest(naming: Digest, body: Body) -> u8 {
    match naming {
        Digest::Exact => ident(body),
        Digest::Aliased(a, b) => {
            if same_body(body, b) {
                ident(a)
            } else {
                ident(body)
            }
        }
    }
}

// Δύο ἄνισα σώματα, μία ταυτότης ἐντὸς τοῦ πεδίου.
fn clash(store: &Store, naming: Digest, left: u8, right: u8) -> bool {
    let x = mint::slot(store, left);
    let y = mint::slot(store, right);
    match x {
        Entry::Vacant => false,
        Entry::Kept(a) => match y {
            Entry::Vacant => false,
            Entry::Kept(b) => {
                let key = digest(naming, a.body);
                !same_body(a.body, b.body) && key < 64 && key == digest(naming, b.body)
            }
        },
    }
}

fn clash_from(store: &Store, naming: Digest, left: u8, right: u8) -> bool {
    if right >= 64 {
        return false;
    }
    if clash(store, naming, left, right) {
        return true;
    }
    clash_from(store, naming, left, right + 1)
}

fn collisions_from(store: &Store, naming: Digest, at: u8, out: [bool; 64]) -> [bool; 64] {
    if at >= 64 {
        return out;
    }
    let mut out = out;
    if clash_from(store, naming, at, 0) {
        let entry = mint::slot(store, at);
        if let Entry::Kept(s) = entry {
            let key = digest(naming, s.body);
            if key < 64 {
                out[key as usize] = true;
            }
        }
    }
    collisions_from(store, naming, at + 1, out)
}

/// Αἱ ἀμφίβολοι ταυτότητες (RQ45 §8.1, τὸ D)· ἃς δύο ἄνισα κείμενα σώματα
/// φέρει, πρὸ πάσης ἐκλογῆς ἀντιπροσώπου ἐπὶ πάντων τῶν σωμάτων.
fn collisions(store: &Store, naming: Digest) -> [bool; 64] {
    collisions_from(store, naming, 0, [false; 64])
}

fn touches(
    store: &Store,
    naming: Digest,
    ambiguous: &[bool; 64],
    party: u8,
    proposal: u8,
    at: u8,
) -> bool {
    let entry = mint::slot(store, at);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => {
            if !in_scope(&s, party, proposal) {
                return false;
            }
            if ready(ambiguous, digest(naming, s.body)) {
                return true;
            }
            let context = s.body.context;
            match context {
                Context::Successor(predecessor) => ready(ambiguous, predecessor),
                Context::Legacy | Context::First => false,
            }
        }
    }
}

fn touches_from(
    store: &Store,
    naming: Digest,
    ambiguous: &[bool; 64],
    party: u8,
    proposal: u8,
    at: u8,
) -> bool {
    if at >= 64 {
        return false;
    }
    if touches(store, naming, ambiguous, party, proposal, at) {
        return true;
    }
    touches_from(store, naming, ambiguous, party, proposal, at + 1)
}

/// Ἡ ἐπηρεασμένη θέσις (RQ45 §4.3, R12)· κείμενον αὐτῆς σῶμα ἀμφίβολον
/// ταυτότητα φέρει ἢ ὀνομάζει. Αἱ ἄλλαι μερίδες ἀπαθεῖς.
fn affected(store: &Store, naming: Digest, party: u8, proposal: u8) -> bool {
    let ambiguous = collisions(store, naming);
    touches_from(store, naming, &ambiguous, party, proposal, 0)
}

// Ὁ προκάτοχος ἐν τῇ θέσει `at`· δεκτός, ταυτότητος `predecessor`, τῆς αὐτῆς
// μερίδος καὶ προτάσεως, τῆς ἐναντίας πράξεως.
fn parent_at(
    store: &Store,
    naming: Digest,
    table: &[bool; 64],
    s: &Stance,
    predecessor: u8,
    at: u8,
) -> bool {
    if !table[at as usize] {
        return false;
    }
    let entry = mint::slot(store, at);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(held) => {
            digest(naming, held.body) == predecessor
                && held.body.party == s.body.party
                && held.body.proposal == s.body.proposal
                && !same_operation(held.body.operation, s.body.operation)
        }
    }
}

fn parent_from(
    store: &Store,
    naming: Digest,
    table: &[bool; 64],
    s: &Stance,
    predecessor: u8,
    at: u8,
) -> bool {
    if at >= 64 {
        return false;
    }
    if parent_at(store, naming, table, s, predecessor, at) {
        return true;
    }
    parent_from(store, naming, table, s, predecessor, at + 1)
}

// Ἡ αὐτὴ ἀρχὴ τῆς δοχῆς, κατὰ σῶμα· ὁ προκάτοχος πᾶν σῶμα τῆς ταυτότητος.
fn admits(store: &Store, naming: Digest, table: &[bool; 64], at: u8) -> bool {
    let entry = mint::slot(store, at);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => {
            let context = s.body.context;
            match context {
                Context::Legacy => false,
                Context::First => matches!(s.body.operation, Operation::Endorse),
                Context::Successor(predecessor) => {
                    predecessor < 64 && parent_from(store, naming, table, &s, predecessor, 0)
                }
            }
        }
    }
}

fn admit_from(
    store: &Store,
    naming: Digest,
    table: &[bool; 64],
    at: u8,
    next: [bool; 64],
) -> [bool; 64] {
    if at >= 64 {
        return next;
    }
    let mut next = next;
    next[at as usize] = admits(store, naming, table, at);
    admit_from(store, naming, table, at + 1, next)
}

fn admit_round(store: &Store, naming: Digest, table: &[bool; 64]) -> [bool; 64] {
    admit_from(store, naming, table, 0, [false; 64])
}

fn admit_iterate(store: &Store, naming: Digest, table: [bool; 64], fuel: u8) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = admit_round(store, naming, &table);
    if same_table(&next, &table, 0) {
        return table;
    }
    admit_iterate(store, naming, next, fuel - 1)
}

/// Ἡ ἐλαχίστη ῥιζωμένη κλειστότης κατὰ θέσιν σώματος (RQ45 §8.1, τὸ A)· ἐπὶ
/// συγκρούσει πάντα τὰ σώματα, ὥστε ὁ διχασμὸς καὶ ὁ ἀκέφαλος κύκλος φαίνονται.
fn admitted(store: &Store, naming: Digest) -> [bool; 64] {
    admit_iterate(store, naming, [false; 64], 64)
}

fn child_at(store: &Store, table: &[bool; 64], target: u8, at: u8) -> bool {
    if !table[at as usize] {
        return false;
    }
    let entry = mint::slot(store, at);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => {
            let context = s.body.context;
            match context {
                Context::Successor(predecessor) => predecessor == target,
                Context::Legacy | Context::First => false,
            }
        }
    }
}

fn child_from(store: &Store, table: &[bool; 64], target: u8, at: u8) -> bool {
    if at >= 64 {
        return false;
    }
    if child_at(store, table, target, at) {
        return true;
    }
    child_from(store, table, target, at + 1)
}

fn top_at(
    store: &Store,
    naming: Digest,
    table: &[bool; 64],
    party: u8,
    proposal: u8,
    at: u8,
) -> bool {
    if !table[at as usize] {
        return false;
    }
    let entry = mint::slot(store, at);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => {
            in_scope(&s, party, proposal) && !child_from(store, table, digest(naming, s.body), 0)
        }
    }
}

fn tops_from(
    store: &Store,
    naming: Digest,
    table: &[bool; 64],
    party: u8,
    proposal: u8,
    at: u8,
    out: [bool; 64],
) -> [bool; 64] {
    if at >= 64 {
        return out;
    }
    let mut out = out;
    out[at as usize] = top_at(store, naming, table, party, proposal, at);
    tops_from(store, naming, table, party, proposal, at + 1, out)
}

/// Αἱ κεφαλαὶ κατὰ θέσιν σώματος· δεκταί, ἃς οὐδεμία δεκτὴ ὀνομάζει.
fn tops(store: &Store, naming: Digest, party: u8, proposal: u8) -> [bool; 64] {
    let table = admitted(store, naming);
    tops_from(store, naming, &table, party, proposal, 0, [false; 64])
}

fn member_at(store: &Store, table: &[bool; 64], party: u8, proposal: u8, at: u8) -> bool {
    if !table[at as usize] {
        return false;
    }
    let entry = mint::slot(store, at);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => in_scope(&s, party, proposal),
    }
}

fn member_from(store: &Store, table: &[bool; 64], party: u8, proposal: u8, at: u8) -> bool {
    if at >= 64 {
        return false;
    }
    if member_at(store, table, party, proposal, at) {
        return true;
    }
    member_from(store, table, party, proposal, at + 1)
}

// Δύο ῥίζαι, ἢ δύο ἑπόμεναι ἑνὸς προκατόχου.
fn same_parent(left: Context, right: Context) -> bool {
    match left {
        Context::Legacy => false,
        Context::First => is_first(right),
        Context::Successor(p) => match right {
            Context::Successor(q) => p == q,
            Context::Legacy | Context::First => false,
        },
    }
}

fn siblings(
    store: &Store,
    table: &[bool; 64],
    party: u8,
    proposal: u8,
    left: u8,
    right: u8,
) -> bool {
    if left == right || !table[left as usize] || !table[right as usize] {
        return false;
    }
    let x = mint::slot(store, left);
    let y = mint::slot(store, right);
    match x {
        Entry::Vacant => false,
        Entry::Kept(a) => match y {
            Entry::Vacant => false,
            Entry::Kept(b) => {
                in_scope(&a, party, proposal)
                    && in_scope(&b, party, proposal)
                    && same_parent(a.body.context, b.body.context)
            }
        },
    }
}

fn sibling_from(
    store: &Store,
    table: &[bool; 64],
    party: u8,
    proposal: u8,
    left: u8,
    right: u8,
) -> bool {
    if right >= 64 {
        return false;
    }
    if siblings(store, table, party, proposal, left, right) {
        return true;
    }
    sibling_from(store, table, party, proposal, left, right + 1)
}

fn fork_from(store: &Store, table: &[bool; 64], party: u8, proposal: u8, left: u8) -> bool {
    if left >= 64 {
        return false;
    }
    if sibling_from(store, table, party, proposal, left, 0) {
        return true;
    }
    fork_from(store, table, party, proposal, left + 1)
}

/// Ὁ διχασμὸς τῆς δεκτῆς κλειστότητος (RQ45 §3.1)· δύο δεκταὶ ῥίζαι μιᾶς
/// θέσεως, ἢ δύο δεκταὶ ἑπόμεναι ἑνὸς προκατόχου.
fn forked(store: &Store, table: &[bool; 64], party: u8, proposal: u8) -> bool {
    fork_from(store, table, party, proposal, 0)
}

fn prior_at(store: &Store, party: u8, proposal: u8, operation: Operation, at: u8) -> bool {
    let entry = mint::slot(store, at);
    match entry {
        Entry::Vacant => false,
        Entry::Kept(s) => {
            is_legacy(s.body.context)
                && in_scope(&s, party, proposal)
                && same_operation(s.body.operation, operation)
        }
    }
}

fn prior_from(store: &Store, party: u8, proposal: u8, operation: Operation, at: u8) -> bool {
    if at >= 64 {
        return false;
    }
    if prior_at(store, party, proposal, operation, at) {
        return true;
    }
    prior_from(store, party, proposal, operation, at + 1)
}

/// Ὁ παλαιὸς κανὼν ἐπὶ τοῦ ἀποθέματος· ἐπὶ ἀμφοτέροις οὐδεμία θετικὴ ψῆφος.
fn legacy_rule(store: &Store, party: u8, proposal: u8) -> Outcome {
    let endorsed = prior_from(store, party, proposal, Operation::Endorse, 0);
    let retracted = prior_from(store, party, proposal, Operation::Retract, 0);
    if endorsed {
        if retracted {
            return Outcome::Unsettled;
        }
        return Outcome::Upheld;
    }
    if retracted {
        return Outcome::Withdrawn;
    }
    Outcome::Silent
}

fn first_from(table: &[bool; 64], at: u8) -> u8 {
    if at >= 64 {
        return 64;
    }
    if table[at as usize] {
        return at;
    }
    first_from(table, at + 1)
}

fn any_from(table: &[bool; 64], at: u8) -> bool {
    if at >= 64 {
        return false;
    }
    if table[at as usize] {
        return true;
    }
    any_from(table, at + 1)
}

fn outcome_of(operation: Operation) -> Outcome {
    match operation {
        Operation::Endorse => Outcome::Upheld,
        Operation::Retract => Outcome::Withdrawn,
    }
}

/// Ἡ αἰτία τοῦ κωλύματος (RQ45 §8.1)· οὐδεμία κατηγορία τοῦ ὑπογράφοντος.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cause {
    DigestCollision,
    GrammarInvariantFailure,
    TopologyInvariantFailure,
}

/// Ἡ φυλαττομένη ἀνάγνωσις (RQ45 §8.1, R20)· `Clean` ἡ ἀνάγνωσις καὶ ἡ θέσις
/// τῆς μόνης κεφαλῆς, ἢ `Blocked`. Τὸ `Blocked` οὐκ ἔστιν `Withdrawn`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Guarded {
    Clean(Outcome, Option<u8>),
    Blocked(Cause),
}

/// Ἡ τάξις τῆς RQ45 §8.1· σύγκρουσις, διχασμός, ὁ παλαιὸς κανών, μία κεφαλή.
/// Μετὰ δεκτὴν συνδεδεμένην στάσιν ὁ παλαιὸς κανὼν οὐδέποτε, οὐδὲ κωλυθείσης.
fn guarded(store: &Store, naming: Digest, party: u8, proposal: u8) -> Guarded {
    if affected(store, naming, party, proposal) {
        return Guarded::Blocked(Cause::DigestCollision);
    }
    let table = admitted(store, naming);
    if forked(store, &table, party, proposal) {
        return Guarded::Blocked(Cause::GrammarInvariantFailure);
    }
    if !member_from(store, &table, party, proposal, 0) {
        return Guarded::Clean(legacy_rule(store, party, proposal), None);
    }
    let heads = tops_from(store, naming, &table, party, proposal, 0, [false; 64]);
    let head = first_from(&heads, 0);
    if head >= 64 || any_from(&heads, head + 1) {
        return Guarded::Blocked(Cause::TopologyInvariantFailure);
    }
    let entry = mint::slot(store, head);
    match entry {
        Entry::Kept(s) => Guarded::Clean(outcome_of(s.body.operation), Some(head)),
        Entry::Vacant => Guarded::Blocked(Cause::TopologyInvariantFailure),
    }
}

/// Μόνη ἡ καθαρὰ ἐπικύρωσις θετική (RQ45 §8.1).
fn positive(outcome: Guarded) -> bool {
    match outcome {
        Guarded::Clean(reading, _) => matches!(reading, Outcome::Upheld),
        Guarded::Blocked(_) => false,
    }
}

#[cfg(test)]
#[path = "linked_stance/scenarios.rs"]
mod scenarios;
