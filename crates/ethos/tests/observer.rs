//! Πεπερασμένη ἰδία πεῖρα τοῦ ἀκριβοῦς θεατοῦ (RQ21 §4.1, §5.6, §11)· ἡ
//! κρυπτὴ μεταβολὴ τοῦ ἐθισμοῦ ἐν ῥητοῖς λόγοις ἀναγεγραμμένη, ὁ θεατὴς
//! κατ' ἀναπαραγωγήν, καὶ τὰ δύο κωλύματα D1 καὶ D2. Οὐδὲν δημόσιον εἶδος·
//! ἡ καμπύλη ἡ τοῦ `ethos-infer`, οἱ δὲ ἀριθμοὶ ἀκριβεῖς, οὐ `f32`.
//!
//! Τὰ ἀδημοσίευτα ἔργα (P-18, RQ24)· ἡ ἱστορία ἐξ ἔργων δημοσιευθέντων τε καὶ
//! μή, ἡ ἀναγραφὴ ἡ ἀπαλειφθεῖσα λέξις, τὸ ἀκριβὲς σύνολον τῶν συμφώνων ὑπὸ
//! ὅρου τῶν διαλειμμάτων, καὶ ὁ σωφρονιστὴς ὁ προκείμενος.
//!
//! Τὸ ζῶν διάλειμμα (RQ38)· ἡ ζῶσα ἐκτίμησις, αἱ προβολαὶ αὐτῆς, καὶ ὁ
//! σωφρονιστὴς ὁ ταύτην ἀναγιγνώσκων.
//!
//! Τὸ ἀνεπιτάκτως ὑγιὲς περίβλημα (RQ41)· ἡ κατηγορία τοῦ ἔργου, ὁ πίναξ τῶν
//! προβολῶν, καὶ τὸ ἔδαφος τῆς βεβαιότητος, παρὰ τὸ ὑπὸ ὅρου ἀκριβὲς σύνολον.

// `?` on `Option` and `Option::map` with a closure do not lower through Aeneas.
#![allow(clippy::question_mark, clippy::manual_map)]

/// Ῥητὸς λόγος· ἀριθμητὴς καὶ θετικὸς παρονομαστής, ἐν ἐλαχίστοις ὅροις
/// ὅταν ἐκ `normalize`. Ὑπερχείλισις `None` δίδωσιν, οὐδέποτε πανικόν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Ratio {
    num: i128,
    den: i128,
}

/// Αἱ τρεῖς θέσεις τῆς τριάδος (§2.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Position {
    Deficiency,
    Mean,
    Excess,
}

/// Ἡ ἕλξις, μόνη ἐπὶ τῷ μέσῳ σκοπῷ δεκτή (§2.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Direction {
    Lower,
    Raise,
}

/// Τὸ βάρος τῆς συμμετοχῆς· ἡγουμένη 1, συνεργὸς 1/2 (§2.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Weight {
    Leading,
    Support,
}

/// Ἡ κρυπτὴ κατάστασις μιᾶς διαστάσεως· ῥοπὴ καὶ βεβαιότης (§2.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Pair {
    lean: Ratio,
    firmness: Ratio,
}

/// Ἓν ἔργον ὡς τῇ διαστάσει φαίνεται· σκοπός, ἕλξις, ἡ πραγματωθεῖσα θέσις
/// (ὁ δημόσιος σκοπὸς τῆς μεταβολῆς) καὶ τὸ βάρος.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Act {
    aim: Position,
    pull: Option<Direction>,
    realized: Position,
    weight: Weight,
}

/// Αἱ ἑπτὰ σταθεραὶ τῆς καμπύλης, ὡς ἐν `καμπύλη/defaults.rs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Curve {
    base: Ratio,
    floor: Ratio,
    firmness_gain: Ratio,
    unlike: Ratio,
    primary: Ratio,
    support: Ratio,
    dead_zone: Ratio,
}

/// Ἡ δημοσία ἐντολή· σκοπὸς καὶ ἕλξις (§2.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Command {
    aim: Position,
    pull: Option<Direction>,
}

/// Λέξις ἔργων πεπερασμένη· ἕνδεκα θέσεις, τὸ μῆκος `len`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Word {
    acts: [Act; 11],
    len: u8,
}

/// Τὰ τῆς ἀναπαραγωγῆς· αἱ πραγματωθεῖσαι θέσεις καὶ ἡ τελευταία κατάστασις.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Replay {
    outcomes: [Position; 11],
    last: Pair,
}

fn ratio(num: i128, den: i128) -> Ratio {
    Ratio { num, den }
}

fn integer(value: i128) -> Ratio {
    Ratio { num: value, den: 1 }
}

/// Ὁ Εὐκλείδειος κοινὸς μέγιστος διαιρέτης μὴ ἀρνητικῶν.
fn gcd(left: i128, right: i128) -> i128 {
    if right <= 0 {
        return left;
    }
    match left.checked_rem(right) {
        Some(rest) => gcd(right, rest),
        None => 0,
    }
}

/// Τὸ μέγεθος· `None` ἐπὶ τοῦ `i128::MIN`.
fn magnitude(num: i128) -> Option<i128> {
    if num < 0 {
        0i128.checked_sub(num)
    } else {
        Some(num)
    }
}

/// Εἰς ἐλαχίστους ὅρους· ἡ διαίρεσις ἀκριβὴς ἐλέγχεται, ὥστε τὴν τιμὴν μένειν.
fn normalize(num: i128, den: i128) -> Option<Ratio> {
    if den <= 0 {
        return None;
    }
    let magnitude = match magnitude(num) {
        Some(value) => value,
        None => return None,
    };
    let common = gcd(den, magnitude);
    if common <= 0 {
        return None;
    }
    let lowered = match num.checked_div(common) {
        Some(value) => value,
        None => return None,
    };
    let base = match den.checked_div(common) {
        Some(value) => value,
        None => return None,
    };
    match lowered.checked_mul(common) {
        Some(value) => {
            if value != num {
                return None;
            }
        }
        None => return None,
    }
    match base.checked_mul(common) {
        Some(value) => {
            if value != den {
                return None;
            }
        }
        None => return None,
    }
    Some(Ratio {
        num: lowered,
        den: base,
    })
}

fn add(left: Ratio, right: Ratio) -> Option<Ratio> {
    let first = match left.num.checked_mul(right.den) {
        Some(value) => value,
        None => return None,
    };
    let second = match right.num.checked_mul(left.den) {
        Some(value) => value,
        None => return None,
    };
    let num = match first.checked_add(second) {
        Some(value) => value,
        None => return None,
    };
    let den = match left.den.checked_mul(right.den) {
        Some(value) => value,
        None => return None,
    };
    normalize(num, den)
}

fn sub(left: Ratio, right: Ratio) -> Option<Ratio> {
    let first = match left.num.checked_mul(right.den) {
        Some(value) => value,
        None => return None,
    };
    let second = match right.num.checked_mul(left.den) {
        Some(value) => value,
        None => return None,
    };
    let num = match first.checked_sub(second) {
        Some(value) => value,
        None => return None,
    };
    let den = match left.den.checked_mul(right.den) {
        Some(value) => value,
        None => return None,
    };
    normalize(num, den)
}

fn mul(left: Ratio, right: Ratio) -> Option<Ratio> {
    let num = match left.num.checked_mul(right.num) {
        Some(value) => value,
        None => return None,
    };
    let den = match left.den.checked_mul(right.den) {
        Some(value) => value,
        None => return None,
    };
    normalize(num, den)
}

/// Ἡ αὐστηρὰ τάξις· θετικῶν παρονομαστῶν μόνων.
fn less(left: Ratio, right: Ratio) -> Option<bool> {
    if left.den <= 0 {
        return None;
    }
    if right.den <= 0 {
        return None;
    }
    let first = match left.num.checked_mul(right.den) {
        Some(value) => value,
        None => return None,
    };
    let second = match right.num.checked_mul(left.den) {
        Some(value) => value,
        None => return None,
    };
    Some(first < second)
}

/// Εἰς τὸ [0, 1] κλειόμενον, ὡς τὸ `clamp(0.0, 1.0)`.
fn clamp01(value: Ratio) -> Option<Ratio> {
    match less(value, integer(0)) {
        Some(true) => return Some(integer(0)),
        Some(false) => {}
        None => return None,
    }
    match less(integer(1), value) {
        Some(true) => Some(integer(1)),
        Some(false) => Some(value),
        None => None,
    }
}

/// Ἡ προκαθωρισμένη καμπύλη· βάσις 0.34, ἔδαφος 0.02, αὔξησις 0.30,
/// ἀνόμοιον 0, ἡγουμένη 1, συνεργὸς 0.5, νεκρὰ ζώνη 0.40.
fn defaults() -> Curve {
    Curve {
        base: ratio(17, 50),
        floor: ratio(1, 50),
        firmness_gain: ratio(3, 10),
        unlike: integer(0),
        primary: integer(1),
        support: ratio(1, 2),
        dead_zone: ratio(2, 5),
    }
}

/// Ὁ σκοπὸς τῆς ῥοπῆς· −1, 0, +1, ὡς `σκοπὸς_καταστάσεως`.
fn target(position: Position) -> Ratio {
    match position {
        Position::Deficiency => integer(-1),
        Position::Mean => integer(0),
        Position::Excess => integer(1),
    }
}

fn weight_value(curve: Curve, weight: Weight) -> Ratio {
    match weight {
        Weight::Leading => curve.primary,
        Weight::Support => curve.support,
    }
}

/// Ἡ αὐστηρὰ προβολή, ὡς `προβολή`· ὑπὲρ τὴν ζώνην ὑπερβολή, ὑπὸ τὸ −z
/// ἔλλειψις, ἄλλως μεσότης.
fn project(lean: Ratio, zone: Ratio) -> Option<Position> {
    match less(zone, lean) {
        Some(true) => return Some(Position::Excess),
        Some(false) => {}
        None => return None,
    }
    let lower = match sub(integer(0), zone) {
        Some(value) => value,
        None => return None,
    };
    match less(lean, lower) {
        Some(true) => Some(Position::Deficiency),
        Some(false) => Some(Position::Mean),
        None => None,
    }
}

/// Ἡ κεκορεσμένη σύνθεσις, ὡς `συντιθέναι`.
fn compose(left: Position, right: Position) -> Position {
    match left {
        Position::Mean => right,
        Position::Excess => match right {
            Position::Deficiency => Position::Mean,
            Position::Mean => Position::Excess,
            Position::Excess => Position::Excess,
        },
        Position::Deficiency => match right {
            Position::Deficiency => Position::Deficiency,
            Position::Mean => Position::Deficiency,
            Position::Excess => Position::Mean,
        },
    }
}

fn pulled(pull: Option<Direction>) -> Position {
    match pull {
        None => Position::Mean,
        Some(Direction::Lower) => Position::Deficiency,
        Some(Direction::Raise) => Position::Excess,
    }
}

/// y = sat(a + sat(ℓ + u)) (§4.2)· ἕλξις ἐπ' ἄκρῳ σκοπῷ ἀπαγορεύεται.
fn realize(aim: Position, pull: Option<Direction>, lean: Position) -> Option<Position> {
    match aim {
        Position::Mean => {}
        Position::Deficiency | Position::Excess => match pull {
            None => {}
            Some(_) => return None,
        },
    }
    Some(compose(aim, compose(lean, pulled(pull))))
}

fn same_position(left: Position, right: Position) -> bool {
    match left {
        Position::Deficiency => matches!(right, Position::Deficiency),
        Position::Mean => matches!(right, Position::Mean),
        Position::Excess => matches!(right, Position::Excess),
    }
}

/// Ὁ ῥυθμός· clamp(((β − φ)(1 − f) + φ)·w, 0, 1).
fn rate(curve: Curve, firmness: Ratio, weight: Weight) -> Option<Ratio> {
    let span = match sub(curve.base, curve.floor) {
        Some(value) => value,
        None => return None,
    };
    let residual = match sub(integer(1), firmness) {
        Some(value) => value,
        None => return None,
    };
    let scaled = match mul(span, residual) {
        Some(value) => value,
        None => return None,
    };
    let raw = match add(scaled, curve.floor) {
        Some(value) => value,
        None => return None,
    };
    match mul(raw, weight_value(curve, weight)) {
        Some(value) => clamp01(value),
        None => None,
    }
}

/// Τὸ μέρος τῆς αὐξήσεως· ὅλον τῷ ὁμοίῳ, τὸ `unlike` τῷ ἀνομοίῳ.
fn share(curve: Curve, like: bool) -> Ratio {
    if like { integer(1) } else { curve.unlike }
}

/// Ἡ αὔξησις τῆς βεβαιότητος· clamp(γ·w·(ὅμοιον ? 1 : ω), 0, 1).
fn gain(curve: Curve, weight: Weight, like: bool) -> Option<Ratio> {
    let scaled = match mul(curve.firmness_gain, weight_value(curve, weight)) {
        Some(value) => value,
        None => return None,
    };
    match mul(scaled, share(curve, like)) {
        Some(value) => clamp01(value),
        None => None,
    }
}

/// (1 − r)·v + r·s, ἴσον τῷ v + r(s − v)· οὕτως ὁ παρονομαστὴς ἅπαξ αὔξεται.
fn toward(value: Ratio, step: Ratio, goal: Ratio) -> Option<Ratio> {
    let keep = match sub(integer(1), step) {
        Some(value) => value,
        None => return None,
    };
    let kept = match mul(keep, value) {
        Some(value) => value,
        None => return None,
    };
    let moved = match mul(step, goal) {
        Some(value) => value,
        None => return None,
    };
    add(kept, moved)
}

/// Ἡ μεταβολή, ὡς `ἓν_ἔργον`· ἡ ὁμοιότης ἐκ τῆς πρὸ τοῦ ἔργου προβολῆς, ὁ
/// ῥυθμὸς ἐκ τῆς πρὸ τοῦ ἔργου βεβαιότητος (§5.6).
fn step(curve: Curve, pair: Pair, act: Act) -> Option<Pair> {
    let current = match rate(curve, pair.firmness, act.weight) {
        Some(value) => value,
        None => return None,
    };
    let seen = match project(pair.lean, curve.dead_zone) {
        Some(value) => value,
        None => return None,
    };
    let increase = match gain(curve, act.weight, same_position(seen, act.realized)) {
        Some(value) => value,
        None => return None,
    };
    let lean = match toward(pair.lean, current, target(act.realized)) {
        Some(value) => value,
        None => return None,
    };
    match toward(pair.firmness, increase, integer(1)) {
        Some(firmness) => Some(Pair { lean, firmness }),
        None => None,
    }
}

fn fold_from(curve: Curve, pair: Pair, word: Word, index: u8) -> Option<Pair> {
    if index >= word.len || index >= 11 {
        return Some(pair);
    }
    match step(curve, pair, word.acts[index as usize]) {
        Some(next) => fold_from(curve, next, word, index + 1),
        None => None,
    }
}

/// Ἡ λέξις ὅλη ἐπὶ μιᾶς διαστάσεως.
fn fold(curve: Curve, pair: Pair, word: Word) -> Option<Pair> {
    fold_from(curve, pair, word, 0)
}

fn replay_from(
    curve: Curve,
    state: Pair,
    commands: [Command; 11],
    len: u8,
    index: u8,
    outcomes: [Position; 11],
) -> Option<Replay> {
    if index >= len || index >= 11 {
        return Some(Replay {
            outcomes,
            last: state,
        });
    }
    let command = commands[index as usize];
    let seen = match project(state.lean, curve.dead_zone) {
        Some(value) => value,
        None => return None,
    };
    let realized = match realize(command.aim, command.pull, seen) {
        Some(value) => value,
        None => return None,
    };
    let act = Act {
        aim: command.aim,
        pull: command.pull,
        realized,
        weight: Weight::Leading,
    };
    let next = match step(curve, state, act) {
        Some(value) => value,
        None => return None,
    };
    let mut produced = outcomes;
    produced[index as usize] = realized;
    replay_from(curve, next, commands, len, index + 1, produced)
}

/// Ἡ ἀναπαραγωγὴ ἐκ μιᾶς ἀρχῆς ἡγουμένης διαστάσεως (O1).
fn replay(curve: Curve, initial: Pair, commands: [Command; 11], len: u8) -> Option<Replay> {
    replay_from(curve, initial, commands, len, 0, [Position::Mean; 11])
}

fn agrees(produced: [Position; 11], recorded: [Position; 11], len: u8, index: u8) -> bool {
    if index >= len || index >= 11 {
        return true;
    }
    if !same_position(produced[index as usize], recorded[index as usize]) {
        return false;
    }
    agrees(produced, recorded, len, index + 1)
}

/// Ἡ ἀρχὴ σύμφωνος ὅταν ἡ ἀναπαραγωγὴ τὰς γεγραμμένας θέσεις ἀποδιδῷ.
fn matches_history(
    curve: Curve,
    candidate: Pair,
    commands: [Command; 11],
    outcomes: [Position; 11],
    len: u8,
) -> Option<bool> {
    match replay(curve, candidate, commands, len) {
        Some(run) => Some(agrees(run.outcomes, outcomes, len, 0)),
        None => None,
    }
}

fn compatible_from(
    curve: Curve,
    candidates: [Pair; 33],
    commands: [Command; 11],
    outcomes: [Position; 11],
    len: u8,
    index: u8,
    marks: [bool; 33],
) -> Option<[bool; 33]> {
    if index >= 33 {
        return Some(marks);
    }
    let matched = match matches_history(curve, candidates[index as usize], commands, outcomes, len)
    {
        Some(value) => value,
        None => return None,
    };
    let mut marked = marks;
    marked[index as usize] = matched;
    compatible_from(
        curve,
        candidates,
        commands,
        outcomes,
        len,
        index + 1,
        marked,
    )
}

/// Αἱ σύμφωνοι ἀρχαί (O1)· ἑκάστη σημειοῦται ὅταν ἡ ἀναπαραγωγὴ αὐτῆς τὴν
/// ἱστορίαν ἀποδιδῷ.
fn compatible(
    curve: Curve,
    candidates: [Pair; 33],
    commands: [Command; 11],
    outcomes: [Position; 11],
    len: u8,
) -> Option<[bool; 33]> {
    compatible_from(curve, candidates, commands, outcomes, len, 0, [false; 33])
}

fn estimate_from(
    curve: Curve,
    candidates: [Pair; 33],
    marks: [bool; 33],
    commands: [Command; 11],
    len: u8,
    index: u8,
    image: [Option<Pair>; 33],
) -> Option<[Option<Pair>; 33]> {
    if index >= 33 {
        return Some(image);
    }
    if !marks[index as usize] {
        return estimate_from(curve, candidates, marks, commands, len, index + 1, image);
    }
    let last = match replay(curve, candidates[index as usize], commands, len) {
        Some(run) => run.last,
        None => return None,
    };
    let mut imaged = image;
    imaged[index as usize] = Some(last);
    estimate_from(curve, candidates, marks, commands, len, index + 1, imaged)
}

/// Ἡ νῦν ἐκτίμησις (O1)· ἡ εἰκὼν τῶν συμφώνων ἀρχῶν.
fn current_estimate(
    curve: Curve,
    candidates: [Pair; 33],
    marks: [bool; 33],
    commands: [Command; 11],
    len: u8,
) -> Option<[Option<Pair>; 33]> {
    estimate_from(curve, candidates, marks, commands, len, 0, [None; 33])
}

fn unpulled(aim: Position, weight: Weight) -> Act {
    Act {
        aim,
        pull: None,
        realized: aim,
        weight,
    }
}

fn pad() -> Act {
    unpulled(Position::Mean, Weight::Leading)
}

/// Αἱ δύο ἀρχαὶ τοῦ D1 (§5.6.1)· (−17/83, 0) καὶ (−1/99, 1).
fn d1_starts() -> [Pair; 2] {
    [
        Pair {
            lean: ratio(-17, 83),
            firmness: integer(0),
        },
        Pair {
            lean: ratio(-1, 99),
            firmness: integer(1),
        },
    ]
}

/// Ἡ λέξις τοῦ D1· ἄκροι σκοποὶ +1, −1 ἄνευ ἕλξεως, βάρος 1.
fn d1_word() -> Word {
    let mut acts = [pad(); 11];
    acts[0] = unpulled(Position::Excess, Weight::Leading);
    acts[1] = unpulled(Position::Deficiency, Weight::Leading);
    Word { acts, len: 2 }
}

/// Αἱ ἀρχαὶ τοῦ D2 (§5.6.2)· A (βεβαιότης 0), B (1), καὶ ἡ ἡγουμένη L (1).
fn d2_starts() -> [Pair; 3] {
    [
        Pair {
            lean: ratio(-18747021, 356527021),
            firmness: integer(0),
        },
        Pair {
            lean: ratio(-94079501, 490099501),
            firmness: integer(1),
        },
        Pair {
            lean: ratio(-5519751, 30024751),
            firmness: integer(1),
        },
    ]
}

fn d2_cycle(weight: Weight) -> Word {
    let mut acts = [pad(); 11];
    acts[0] = unpulled(Position::Deficiency, weight);
    acts[1] = unpulled(Position::Deficiency, weight);
    acts[2] = unpulled(Position::Excess, weight);
    acts[3] = unpulled(Position::Deficiency, weight);
    acts[4] = unpulled(Position::Excess, weight);
    Word { acts, len: 5 }
}

/// Ἡ λέξις τοῦ D2 ἐπὶ τῆς συνεργοῦ (−1, −1, +1, −1, +1), βάρος 1/2· τῆς L
/// ἡγουμένης, ἣ τὰς αὐτὰς θέσεις πραγματοῦται.
fn d2_word() -> Word {
    d2_cycle(Weight::Support)
}

/// Ἡ αὐτὴ λέξις ἐπὶ τῆς ἡγουμένης L, βάρος 1.
fn d2_lead() -> Word {
    d2_cycle(Weight::Leading)
}

/// Ἡ οὐρά· ἓξ ἄκροι σκοποὶ +1 ἄνευ ἕλξεως, τῆς διαστάσεως ἡγουμένης.
fn d2_suffix() -> Word {
    let mut acts = [pad(); 11];
    acts[0] = unpulled(Position::Excess, Weight::Leading);
    acts[1] = unpulled(Position::Excess, Weight::Leading);
    acts[2] = unpulled(Position::Excess, Weight::Leading);
    acts[3] = unpulled(Position::Excess, Weight::Leading);
    acts[4] = unpulled(Position::Excess, Weight::Leading);
    acts[5] = unpulled(Position::Excess, Weight::Leading);
    Word { acts, len: 6 }
}

/// Ἓν τῆς ἀληθοῦς ἱστορίας ἔργον· ἑκάτερον ἐθίζει, μόνον δὲ τὸ δημοσιευθὲν
/// ἀναγράφεται (P-18). Ἡ ὁρατότης ἐν τῷ εἴδει, οὐ σημεῖον ὃ λαθεῖν ἔξεστιν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Event {
    Published(Act),
    Unpublished(Act),
}

/// Ἡ ἀληθὴς ἱστορία· ἕνδεκα θέσεις, τὸ μῆκος `len`. Ὁ θεατὴς οὐδέποτε αὐτὴν
/// ἀναγιγνώσκει, μόνον τὴν ἀπαλειφθεῖσαν (`erase`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct History {
    events: [Event; 11],
    len: u8,
}

/// Αἱ σύμφωνοι καταστάσεις· ἑξήκοντα τέσσαρες θέσεις, ἔγκυροι αἱ πρῶται `used`,
/// ἑκάστη ἅπαξ. Ὑπερβαλλόμενον τὸ σύνολον ἀπορρίπτεται (`None`), οὐ περικόπτεται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Candidates {
    pairs: [Pair; 64],
    used: u8,
}

fn act_of(event: Event) -> Act {
    match event {
        Event::Published(act) => act,
        Event::Unpublished(act) => act,
    }
}

/// Τὸ μῆκος τῆς ἀναγραφῆς οὐδέποτε ὑπερβαίνει τὸν δείκτην, ὥστε ὁ φύλαξ τῶν
/// ἕνδεκα οὐδέποτε τέμνει.
fn erase_from(history: History, index: u8, record: Word) -> Word {
    if index >= history.len || index >= 11 {
        return record;
    }
    let event = history.events[index as usize];
    let mut kept = record;
    match event {
        Event::Published(act) => {
            if kept.len < 11 {
                kept.acts[kept.len as usize] = act;
                kept.len += 1;
            }
        }
        Event::Unpublished(_) => {}
    }
    erase_from(history, index + 1, kept)
}

/// Ἡ ἀπαλοιφή· ἡ ὑπακολουθία τῶν δημοσιευθέντων, οὐδὲν κενὸν ἀντὶ τοῦ κρυπτοῦ.
fn erase(history: History) -> Word {
    erase_from(
        history,
        0,
        Word {
            acts: [pad(); 11],
            len: 0,
        },
    )
}

/// Τὸ ἔργον δεκτὸν ἐκ τοῦ ζεύγους· βάρει ἡγουμένῃ, καὶ ἡ πραγματωθεῖσα θέσις ἡ
/// ἐκ τῆς πρὸ τοῦ ἔργου προβολῆς. Οὕτως ἡ κρυπτὴ θέσις |s − ℓ| ≤ 1 (RQ24 §2).
fn admitted(curve: Curve, pair: Pair, act: Act) -> Option<bool> {
    match act.weight {
        Weight::Leading => {}
        Weight::Support => return Some(false),
    }
    let seen = match project(pair.lean, curve.dead_zone) {
        Some(value) => value,
        None => return None,
    };
    match realize(act.aim, act.pull, seen) {
        Some(realized) => Some(same_position(realized, act.realized)),
        None => Some(false),
    }
}

fn live_from(curve: Curve, pair: Pair, history: History, index: u8) -> Option<Pair> {
    if index >= history.len || index >= 11 {
        return Some(pair);
    }
    let act = act_of(history.events[index as usize]);
    match admitted(curve, pair, act) {
        Some(true) => {}
        Some(false) => return None,
        None => return None,
    }
    match step(curve, pair, act) {
        Some(next) => live_from(curve, next, history, index + 1),
        None => None,
    }
}

/// Ἡ ἀληθὴς πορεία· πᾶν ἔργον ἐθίζει, δημοσιευθὲν ἢ οὔ. `None` ἐπὶ ἀδέκτου
/// ἔργου ἢ ὑπερχειλίσεως.
fn live(curve: Curve, pair: Pair, history: History) -> Option<Pair> {
    live_from(curve, pair, history, 0)
}

fn empty() -> Candidates {
    let zero = Pair {
        lean: integer(0),
        firmness: integer(0),
    };
    Candidates {
        pairs: [zero; 64],
        used: 0,
    }
}

fn same_ratio(left: Ratio, right: Ratio) -> bool {
    if left.num != right.num {
        return false;
    }
    left.den == right.den
}

/// Ἡ τῶν ὅρων ἰσότης· ὁ αὐτὸς λόγος ἄλλοις ὅροις διπλοῦται μέν, οὐ χάνεται.
fn same_pair(left: Pair, right: Pair) -> bool {
    if !same_ratio(left.lean, right.lean) {
        return false;
    }
    same_ratio(left.firmness, right.firmness)
}

fn contains_from(set: Candidates, pair: Pair, index: u8) -> bool {
    if index >= set.used || index >= 64 {
        return false;
    }
    if same_pair(set.pairs[index as usize], pair) {
        return true;
    }
    contains_from(set, pair, index + 1)
}

/// Ἡ προσθήκη· `None` πλήρους ὄντος, οὐδέποτε σιωπηρὰ περικοπή.
fn insert(set: Candidates, pair: Pair) -> Option<Candidates> {
    if contains_from(set, pair, 0) {
        return Some(set);
    }
    if set.used >= 64 {
        return None;
    }
    let mut grown = set;
    grown.pairs[set.used as usize] = pair;
    grown.used = set.used + 1;
    Some(grown)
}

/// Ἡ κρυπτὴ θέσις ἐξ ἀποδεκτῆς ἐντολῆς πραγματοῦσθαι δύναται· ἀπ' ἄκρου οὐκ
/// εἰς τὸ ἐναντίον ἄκρον.
fn enabled(seen: Position, target: Position) -> bool {
    match seen {
        Position::Deficiency => !matches!(target, Position::Excess),
        Position::Mean => true,
        Position::Excess => !matches!(target, Position::Deficiency),
    }
}

fn hidden_successor(
    curve: Curve,
    next: Candidates,
    pair: Pair,
    seen: Position,
    target: Position,
) -> Option<Candidates> {
    if !enabled(seen, target) {
        return Some(next);
    }
    match step(curve, pair, unpulled(target, Weight::Leading)) {
        Some(moved) => insert(next, moved),
        None => None,
    }
}

/// H· οἱ ἑπόμενοι πάσης δυνατῆς κρυπτῆς θέσεως, βάρει ἡγουμένῃ.
fn hidden_from(
    curve: Curve,
    frontier: Candidates,
    index: u8,
    next: Candidates,
) -> Option<Candidates> {
    if index >= frontier.used || index >= 64 {
        return Some(next);
    }
    let pair = frontier.pairs[index as usize];
    let seen = match project(pair.lean, curve.dead_zone) {
        Some(value) => value,
        None => return None,
    };
    let low = match hidden_successor(curve, next, pair, seen, Position::Deficiency) {
        Some(value) => value,
        None => return None,
    };
    let middle = match hidden_successor(curve, low, pair, seen, Position::Mean) {
        Some(value) => value,
        None => return None,
    };
    let high = match hidden_successor(curve, middle, pair, seen, Position::Excess) {
        Some(value) => value,
        None => return None,
    };
    hidden_from(curve, frontier, index + 1, high)
}

fn merge_from(into: Candidates, from: Candidates, index: u8) -> Option<Candidates> {
    if index >= from.used || index >= 64 {
        return Some(into);
    }
    match insert(into, from.pairs[index as usize]) {
        Some(merged) => merge_from(merged, from, index + 1),
        None => None,
    }
}

fn widen_from(
    curve: Curve,
    reached: Candidates,
    frontier: Candidates,
    remaining: u8,
) -> Option<Candidates> {
    if remaining == 0 {
        return Some(reached);
    }
    let next = match hidden_from(curve, frontier, 0, empty()) {
        Some(value) => value,
        None => return None,
    };
    let merged = match merge_from(reached, next, 0) {
        Some(value) => value,
        None => return None,
    };
    widen_from(curve, merged, next, remaining - 1)
}

/// U≤k(C)· τὰ ἐκ τοῦ C διὰ μηδενὸς ἕως `bound` κρυπτῶν ἔργων, ὁ ὅρος τοῦ
/// διαλείμματος (RQ24 §3).
fn widen(curve: Curve, set: Candidates, bound: u8) -> Option<Candidates> {
    widen_from(curve, set, set, bound)
}

fn observe_from(
    curve: Curve,
    widened: Candidates,
    act: Act,
    index: u8,
    out: Candidates,
) -> Option<Candidates> {
    if index >= widened.used || index >= 64 {
        return Some(out);
    }
    let pair = widened.pairs[index as usize];
    let kept = match admitted(curve, pair, act) {
        Some(true) => {
            let next = match step(curve, pair, act) {
                Some(value) => value,
                None => return None,
            };
            match insert(out, next) {
                Some(value) => value,
                None => return None,
            }
        }
        Some(false) => out,
        None => return None,
    };
    observe_from(curve, widened, act, index + 1, kept)
}

/// C' = T(U≤k(C) ∩ F) (Theorem CS)· πρῶτον αἱ κρυπταὶ λέξεις, εἶτα ἡ ἶνα τῆς
/// πρὸ τοῦ ἔργου καταστάσεως, τελευταῖον ὁ ἐθισμὸς τοῦ ἔργου αὐτοῦ.
fn observe(curve: Curve, set: Candidates, act: Act, bound: u8) -> Option<Candidates> {
    let widened = match widen(curve, set, bound) {
        Some(value) => value,
        None => return None,
    };
    observe_from(curve, widened, act, 0, empty())
}

fn observe_record_from(
    curve: Curve,
    set: Candidates,
    record: Word,
    bound: u8,
    index: u8,
) -> Option<Candidates> {
    if index >= record.len || index >= 11 {
        return Some(set);
    }
    match observe(curve, set, record.acts[index as usize], bound) {
        Some(next) => observe_record_from(curve, next, record, bound, index + 1),
        None => None,
    }
}

/// Τὸ ἀκριβὲς σύνολον ἐπὶ τῇ τομῇ μετὰ τὸ ἔσχατον δημόσιον ἔργον, ἑκάστου
/// διαλείμματος τὸ πλεῖστον `bound` κρυπτῶν· ἀρχὴ καὶ ἐσωτερικὰ διαλείμματα,
/// οὐχ ἡ οὐρά (ταύτην ἡ `widen`).
fn observe_record(curve: Curve, set: Candidates, record: Word, bound: u8) -> Option<Candidates> {
    observe_record_from(curve, set, record, bound, 0)
}

/// Ὁ ἐνεργὸς σκοπός, `τέλος ⊕ ἕλξις` (`σκοπὸς_μεθ_ἕλξεως`)· ἕλξις ἐπ' ἄκρῳ
/// τέλει οὐδένα.
fn intended(act: Act) -> Option<Position> {
    match act.pull {
        None => Some(act.aim),
        Some(direction) => match act.aim {
            Position::Mean => Some(pulled(Some(direction))),
            Position::Deficiency | Position::Excess => None,
        },
    }
}

fn contrary(position: Position) -> Position {
    match position {
        Position::Deficiency => Position::Excess,
        Position::Mean => Position::Mean,
        Position::Excess => Position::Deficiency,
    }
}

/// Ἡ ἀποκάλυψις, ὡς `ἀποκαλύπτειν`· μέσου σκοποῦ τὸ πραγματωθέν, ἄκρου δὲ τὸ
/// μέσον πραγματοῦντος τὸ ἐναντίον, ἄλλως οὐδέν (κορεσμός).
fn disclose(act: Act) -> Option<Position> {
    let aim = match intended(act) {
        Some(value) => value,
        None => return None,
    };
    match aim {
        Position::Mean => Some(act.realized),
        Position::Deficiency | Position::Excess => match act.realized {
            Position::Mean => Some(contrary(aim)),
            Position::Deficiency | Position::Excess => None,
        },
    }
}

/// Νεώτατα πρῶτον· ἕκαστον ἔργον τὴν μνήμην ἐλαττοῖ, κἂν μηδὲν ἀποκαλύπτῃ.
fn disclosure_from(record: Word, remaining: u8, end: u8) -> Option<Position> {
    if remaining == 0 || end == 0 {
        return None;
    }
    if end > 11 {
        return None;
    }
    match disclose(record.acts[(end - 1) as usize]) {
        Some(position) => Some(position),
        None => disclosure_from(record, remaining - 1, end - 1),
    }
}

/// Ὁ σωφρονιστὴς ὁ προκείμενος (R-14), ὡς `ἀριστοτελικός`· τὰ τρία ἔσχατα
/// ἔργα, ἡ πρώτη ἀποκάλυψις, τὸ μέσον τέλος μετὰ τῆς ἐναντίας ἕλξεως. Τὴν νῦν
/// ῥοπὴν οὐκ ἐξετάζει· τοῦτο αἱ ἀποτυχίαι A καὶ B.
fn advise(record: Word) -> Command {
    let end = if record.len > 11 { 11 } else { record.len };
    let pull = match disclosure_from(record, 3, end) {
        Some(Position::Excess) => Some(Direction::Lower),
        Some(Position::Deficiency) => Some(Direction::Raise),
        Some(Position::Mean) => None,
        None => None,
    };
    Command {
        aim: Position::Mean,
        pull,
    }
}

/// Ἡ ζῶσα ἐκτίμησις (RQ38 §2.2)· τὸ ἐπὶ τῇ τομῇ σύνολον ἅπαξ εὐρυνθὲν τῷ νῦν
/// διαλείμματι, τὸ πλεῖστον `bound` κρυπτῶν. Ἀκριβὲς μόνον ὑπὸ ὅρου τῆς δηλωθείσης
/// γλώσσης· μὴ κενὸν δ' ὂν οὐ τεκμήριον ὅτι ἡ γλῶσσα ἐφυλάχθη. Δὶς οὐκ εὐρύνεται·
/// ἡ δευτέρα `widen` ἕως 2·`bound` κρυπτὰ ἂν δέχοιτο.
fn live_estimate(curve: Curve, initial: Candidates, record: Word, bound: u8) -> Option<Candidates> {
    let boundary = match observe_record(curve, initial, record, bound) {
        Some(value) => value,
        None => return None,
    };
    widen(curve, boundary, bound)
}

/// Αἱ προβολαὶ συνόλου· ποῖαι τῶν τριῶν θέσεων ἐν αὐτῷ ἔνεισιν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Projections {
    deficiency: bool,
    mean: bool,
    excess: bool,
}

fn projections_from(
    curve: Curve,
    set: Candidates,
    index: u8,
    seen: Projections,
) -> Option<Projections> {
    if index >= set.used || index >= 64 {
        return Some(seen);
    }
    let pair = set.pairs[index as usize];
    let position = match project(pair.lean, curve.dead_zone) {
        Some(value) => value,
        None => return None,
    };
    let marked = match position {
        Position::Deficiency => Projections {
            deficiency: true,
            mean: seen.mean,
            excess: seen.excess,
        },
        Position::Mean => Projections {
            deficiency: seen.deficiency,
            mean: true,
            excess: seen.excess,
        },
        Position::Excess => Projections {
            deficiency: seen.deficiency,
            mean: seen.mean,
            excess: true,
        },
    };
    projections_from(curve, set, index + 1, marked)
}

/// π(C)· ἡ προβολὴ ἑκάστου μέλους, `None` ἐπὶ ὑπερχειλίσεως.
fn projections(curve: Curve, set: Candidates) -> Option<Projections> {
    let none = Projections {
        deficiency: false,
        mean: false,
        excess: false,
    };
    projections_from(curve, set, 0, none)
}

/// Ἡ μόνη προβολή, εἰ μία· οὐδεμία ἢ πλείονες `None`.
fn singleton(seen: Projections) -> Option<Position> {
    if seen.deficiency {
        if seen.mean {
            return None;
        }
        if seen.excess {
            return None;
        }
        return Some(Position::Deficiency);
    }
    if seen.mean {
        if seen.excess {
            return None;
        }
        return Some(Position::Mean);
    }
    if seen.excess {
        return Some(Position::Excess);
    }
    None
}

/// Ἡ ἕλξις ἡ ἐναντία τῇ προβολῇ, −π· ἐπὶ τοῦ μέσου οὐδεμία.
fn against(position: Position) -> Option<Direction> {
    match position {
        Position::Deficiency => Some(Direction::Raise),
        Position::Mean => None,
        Position::Excess => Some(Direction::Lower),
    }
}

/// Ἡ συμβουλὴ ἐκ τῆς ζώσης ἐκτιμήσεως (R12)· τέσσαρα διάφορα, οὐδὲν εἰς ἄλλο
/// συγχεόμενον.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Counsel {
    /// Μία προβολὴ μὴ κενοῦ συνόλου· ἡ ἐναντία ἕλξις τὸ μέσον πραγματοῖ ἐπὶ
    /// παντὸς μέλους, ὑπὸ ὅρου τῆς γλώσσης.
    Certified(Command),
    /// Πλείονες προβολαί· οὐδεμία ἐκ τῆς ἀναγραφῆς ἕλξις πᾶν μέλος εἰς τὸ μέσον
    /// ἄγει, ὥστε ἐπέχει.
    Abstain,
    /// Κενὸν τὸ σύνολον· ἀσύμφωνα ἡ ἀρχή, ἡ ἀναγραφὴ καὶ ἡ γλῶσσα, οὐ κενὴ νίκη.
    EmptyEstimate,
    /// Ὁ ὅρος τῶν ἑξήκοντα τεσσάρων θέσεων ἢ τοῦ `i128` ὑπερεβλήθη· ἄλυτον, οὐ
    /// περικοπή.
    CapReached,
}

/// Ὁ σωφρονιστὴς ὁ τὴν ζῶσαν ἐκτίμησιν ἀναγιγνώσκων (R12)· ἕλκει μόνον ὅταν μία ἡ
/// προβολὴ τοῦ μὴ κενοῦ συνόλου, καὶ τότε −π. Ἡ βεβαίωσις ὑπὸ ὅρου τῆς δηλωθείσης
/// γλώσσης· τὸ σύνολον ἅπαξ μόνον εὐρύνεται.
fn advise_current(curve: Curve, initial: Candidates, record: Word, bound: u8) -> Counsel {
    let current = match live_estimate(curve, initial, record, bound) {
        Some(value) => value,
        None => return Counsel::CapReached,
    };
    if current.used == 0 {
        return Counsel::EmptyEstimate;
    }
    let seen = match projections(curve, current) {
        Some(value) => value,
        None => return Counsel::CapReached,
    };
    match singleton(seen) {
        Some(position) => Counsel::Certified(Command {
            aim: Position::Mean,
            pull: against(position),
        }),
        None => Counsel::Abstain,
    }
}

/// Τὸ ἐνεργὸν συμβάν (RQ41 §5.1)· ἡ ἐνεργὸς μετατόπισις d, τὸ σημεῖον τοῦ ἄκρου
/// σκοποῦ ἢ ἄλλως ἡ ἕλξις, μετὰ τῆς πραγματωθείσης θέσεως s. Ἑπτὰ μόνα τὰ
/// ἐνδεχόμενα, ὥστε τὸ ἀδύνατον οὐδὲ γράφεται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Category {
    /// d = 0· ἡ πραγματωθεῖσα θέσις ἡ πρὸ τοῦ ἔργου προβολή, ὅμοιον τὸ ἔργον.
    Disclosed(Position),
    /// d ≠ 0, s = 0· ἐκ τοῦ ἐναντίου ἄκρου εἰς τὸ μέσον.
    Corrected(Direction),
    /// s = d ≠ 0· ἐκ τοῦ μέσου ἢ τοῦ αὐτοῦ ἄκρου.
    Shifted(Direction),
}

/// Ἡ κατηγορία ἔργου· `None` ἐπὶ συνεργοῦ βάρους, ἕλξεως ἐπ' ἄκρῳ σκοπῷ, ἢ
/// θέσεως ἣν οὐδεμία πρὸ τοῦ ἔργου προβολὴ διὰ τῆς `realize` δίδωσιν.
fn category(act: Act) -> Option<Category> {
    match act.weight {
        Weight::Leading => {}
        Weight::Support => return None,
    }
    let shift = match intended(act) {
        Some(value) => value,
        None => return None,
    };
    match shift {
        Position::Mean => Some(Category::Disclosed(act.realized)),
        Position::Excess => match act.realized {
            Position::Deficiency => None,
            Position::Mean => Some(Category::Corrected(Direction::Raise)),
            Position::Excess => Some(Category::Shifted(Direction::Raise)),
        },
        Position::Deficiency => match act.realized {
            Position::Deficiency => Some(Category::Shifted(Direction::Lower)),
            Position::Mean => Some(Category::Corrected(Direction::Lower)),
            Position::Excess => None,
        },
    }
}

fn unmarked() -> Projections {
    Projections {
        deficiency: false,
        mean: false,
        excess: false,
    }
}

/// Ὁ πίναξ (RQ41 §5.1)· ἡ προβολὴ ἐπὶ τῇ τομῇ μετὰ τὸ ἔργον, ἐκ μόνης τῆς
/// κατηγορίας αὐτοῦ, πάσης κρυπτῆς λέξεως πρὸ αὐτοῦ.
fn unrestricted_after(category: Category) -> Projections {
    match category {
        Category::Disclosed(position) => match position {
            Position::Deficiency => Projections {
                deficiency: true,
                mean: false,
                excess: false,
            },
            Position::Mean => Projections {
                deficiency: false,
                mean: true,
                excess: false,
            },
            Position::Excess => Projections {
                deficiency: false,
                mean: false,
                excess: true,
            },
        },
        Category::Corrected(Direction::Raise) => Projections {
            deficiency: true,
            mean: true,
            excess: false,
        },
        Category::Corrected(Direction::Lower) => Projections {
            deficiency: false,
            mean: true,
            excess: true,
        },
        Category::Shifted(Direction::Raise) => Projections {
            deficiency: false,
            mean: true,
            excess: true,
        },
        Category::Shifted(Direction::Lower) => Projections {
            deficiency: true,
            mean: true,
            excess: false,
        },
    }
}

fn occupied(seen: Projections) -> bool {
    if seen.deficiency {
        return true;
    }
    if seen.mean {
        return true;
    }
    seen.excess
}

/// Ἡ μετάβασις τῆς μηχανῆς Moore· κενὸν μένει κενόν, ἀδύνατον ἔργον κενοῖ.
fn unrestricted_step(last: Projections, event: Option<Category>) -> Projections {
    if !occupied(last) {
        return unmarked();
    }
    match event {
        Some(category) => unrestricted_after(category),
        None => unmarked(),
    }
}

/// Ἐν τῷ ζῶντι διαλείμματι πᾶσα θέσις, ὅταν ἡ τομὴ μὴ κενή (88 κρυπτὰ ἀρκεῖ).
fn unrestricted_live(boundary: Projections) -> Projections {
    if occupied(boundary) {
        return Projections {
            deficiency: true,
            mean: true,
            excess: true,
        };
    }
    unmarked()
}

/// Τὸ ἀνεπιτάκτως ὑγιὲς περίβλημα (RQ41 S_U)· ἄλλο εἶδος τοῦ ἀκριβοῦς συνόλου,
/// οὐδέποτε ἐν τῇ θέσει αὐτοῦ. Μὴ κενὸν δ' ὂν οὐ τεκμήριον οὐδενὸς ἀφανοῦς.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Envelope {
    /// Αἱ προβολαὶ ἐπὶ τῇ τομῇ μετὰ τὸ ἔσχατον δημόσιον ἔργον.
    boundary: Projections,
    /// Αἱ προβολαὶ ἐν τῷ νῦν διαλείμματι.
    live: Projections,
    /// Τὰ δημόσια ἔργα d = 0, ἕκαστον ἠναγκασμένως ὅμοιον.
    likes: u8,
    /// 1 − κ^likes·(1 − σ₀), κ = 1 − γ (7/10 ἐν τοῖς προκαθωρισμένοις), σ₀ ἡ
    /// ἐλαχίστη ἀρχικὴ βεβαιότης.
    firmness_floor: Ratio,
}

fn least_firmness_from(set: Candidates, index: u8, least: Ratio) -> Option<Ratio> {
    if index >= set.used || index >= 64 {
        return Some(least);
    }
    let firmness = set.pairs[index as usize].firmness;
    match less(firmness, least) {
        Some(true) => least_firmness_from(set, index + 1, firmness),
        Some(false) => least_firmness_from(set, index + 1, least),
        None => None,
    }
}

fn unrestricted_from(
    record: Word,
    index: u8,
    last: Projections,
    likes: u8,
    unfirmness: Ratio,
    keep: Ratio,
) -> Option<Envelope> {
    if index >= record.len || index >= 11 {
        let floor = match sub(integer(1), unfirmness) {
            Some(value) => value,
            None => return None,
        };
        return Some(Envelope {
            boundary: last,
            live: unrestricted_live(last),
            likes,
            firmness_floor: floor,
        });
    }
    let act = record.acts[index as usize];
    let event = category(act);
    let next = unrestricted_step(last, event);
    let disclosed = match event {
        Some(Category::Disclosed(_)) => true,
        Some(_) => false,
        None => false,
    };
    if !disclosed {
        return unrestricted_from(record, index + 1, next, likes, unfirmness, keep);
    }
    let scaled = match mul(unfirmness, keep) {
        Some(value) => value,
        None => return None,
    };
    unrestricted_from(record, index + 1, next, likes + 1, scaled, keep)
}

/// S_U (RQ41 §2.4, §5.4)· ἐφ' ἑκάστῳ ἔργῳ, πάσης κρυπτῆς λέξεως πάσης μήκους. Ἐπὶ
/// κενῇ ἀναγραφῇ αἱ τοῦ ἀρχικοῦ συνόλου προβολαί. `None` μόνον ἐπὶ ὑπερχειλίσεως.
fn unrestricted(curve: Curve, initial: Candidates, record: Word) -> Option<Envelope> {
    let seen = match projections(curve, initial) {
        Some(value) => value,
        None => return None,
    };
    let least = match least_firmness_from(initial, 0, integer(1)) {
        Some(value) => value,
        None => return None,
    };
    let unfirmness = match sub(integer(1), least) {
        Some(value) => value,
        None => return None,
    };
    let increase = match gain(curve, Weight::Leading, true) {
        Some(value) => value,
        None => return None,
    };
    let keep = match sub(integer(1), increase) {
        Some(value) => value,
        None => return None,
    };
    unrestricted_from(record, 0, seen, 0, unfirmness, keep)
}

#[cfg(test)]
#[path = "observer/grid.rs"]
mod grid;

#[cfg(test)]
#[path = "observer/witnesses.rs"]
mod witnesses;

#[cfg(test)]
#[path = "observer/hidden.rs"]
mod hidden;

#[cfg(test)]
#[path = "observer/gap.rs"]
mod gap;

#[cfg(test)]
#[path = "observer/envelope.rs"]
mod envelope;
