//! Οἱ μάρτυρες τῆς RQ21 ἐν ἀκριβέσι λόγοις· J3 (§3.4), O3 ἕως O5 (§4.4), D0a
//! (§5.1), D1 καὶ D2 (§5.6), καὶ ἡ ἐν binary16 ἀποθήκη (§5.6.3).

use ethos::ἦθος::{Ἕλξις, ἨθικὴΚατάστασις};
use half::f16;

use super::*;

fn r(num: i128, den: i128) -> Ratio {
    normalize(num, den).expect("witness ratio")
}

fn pair(lean: Ratio, firmness: Ratio) -> Pair {
    Pair { lean, firmness }
}

fn word(commands: &[Command]) -> ([Command; 11], u8) {
    let mut fixed = [Command {
        aim: Position::Mean,
        pull: None,
    }; 11];
    fixed[..commands.len()].copy_from_slice(commands);
    (fixed, commands.len() as u8)
}

fn unpulled_command(aim: Position) -> Command {
    Command { aim, pull: None }
}

/// Ἡ ἀναπαραγωγή· αἱ θέσεις καὶ αἱ καταστάσεις μετὰ ἕκαστον ἔργον.
fn trace(start: Pair, commands: &[Command]) -> (Vec<Position>, Vec<Pair>) {
    let curve = defaults();
    let mut states = vec![start];
    let mut outcomes = Vec::new();
    for count in 1..=commands.len() {
        let (fixed, len) = word(&commands[..count]);
        let run = replay(curve, start, fixed, len).expect("replay");
        states.push(run.last);
        outcomes.push(run.outcomes[count - 1]);
    }
    (outcomes, states)
}

fn leans(states: &[Pair]) -> Vec<Ratio> {
    states.iter().map(|state| state.lean).collect()
}

/// Ἡ διαφορὰ διὰ τοῦ ἐλαχίστου κοινοῦ πολλαπλασίου, ἵνα οἱ μεγάλοι
/// παρονομασταὶ τοῦ D2 μὴ ὑπερχειλίζωσιν.
fn difference(left: Ratio, right: Ratio) -> Ratio {
    let common = gcd(left.den, right.den);
    let den = (left.den / common)
        .checked_mul(right.den)
        .expect("common denominator");
    let num = left
        .num
        .checked_mul(right.den / common)
        .and_then(|a| {
            right
                .num
                .checked_mul(left.den / common)
                .and_then(|b| a.checked_sub(b))
        })
        .expect("difference numerator");
    normalize(num, den).expect("difference")
}

fn state(position: Position) -> ἨθικὴΚατάστασις {
    match position {
        Position::Deficiency => ἨθικὴΚατάστασις::Ἔλλειψις,
        Position::Mean => ἨθικὴΚατάστασις::Μέσον,
        Position::Excess => ἨθικὴΚατάστασις::Ὑπερβολή,
    }
}

const POSITIONS: [Position; 3] = [Position::Deficiency, Position::Mean, Position::Excess];

/// Ἡ σύνθεσις ἡ αὐτὴ τῇ `συντιθέναι`, ἡ ἕλξις ἡ αὐτὴ τῇ `Ἕλξις::κατάστασις`,
/// καὶ ὁ πίναξ τῶν δεκαπέντε περιπτώσεων (§4.2).
#[test]
fn the_realization_restates_the_production_kernel() {
    for left in POSITIONS {
        for right in POSITIONS {
            assert_eq!(
                state(compose(left, right)),
                state(left).συντιθέναι(state(right))
            );
        }
    }
    assert_eq!(
        state(pulled(Some(Direction::Lower))),
        Ἕλξις::ΠρὸςἜλλειψιν.κατάστασις()
    );
    assert_eq!(
        state(pulled(Some(Direction::Raise))),
        Ἕλξις::ΠρὸςὙπερβολήν.κατάστασις()
    );
    use Position::{Deficiency as D, Excess as E, Mean as M};
    // (σκοπός, ἕλξις, ἔργον ἐκ ἐλλείψεως, ἐκ μεσότητος, ἐξ ὑπερβολῆς)
    let table = [
        (D, None, [D, D, M]),
        (M, Some(Direction::Lower), [D, D, M]),
        (M, None, [D, M, E]),
        (M, Some(Direction::Raise), [M, E, E]),
        (E, None, [M, E, E]),
    ];
    for (aim, pull, row) in table {
        for (lean, outcome) in POSITIONS.into_iter().zip(row) {
            assert_eq!(realize(aim, pull, lean), Some(outcome));
        }
    }
    for aim in [D, E] {
        for pull in [Direction::Lower, Direction::Raise] {
            for lean in POSITIONS {
                assert_eq!(realize(aim, Some(pull), lean), None);
            }
        }
    }
}

#[test]
fn the_defaults_restate_the_production_curve() {
    let curve = defaults();
    let expected = [(17, 50), (1, 50), (3, 10), (0, 1), (1, 1), (1, 2), (2, 5)];
    let actual = [
        curve.base,
        curve.floor,
        curve.firmness_gain,
        curve.unlike,
        curve.primary,
        curve.support,
        curve.dead_zone,
    ];
    for (value, (num, den)) in actual.into_iter().zip(expected) {
        assert_eq!(value, ratio(num, den));
    }
}

/// J3· ἴση βεβαιότης, ῥοπαὶ −0.8 καὶ +0.8, μέσος σκοπὸς ἄνευ ἕλξεως· τὰ
/// ἔργα −1 καὶ +1, ὥστε ἡ ἀναμιξία ἐν ἑνὶ ἔργῳ ἀποτυγχάνει.
#[test]
fn j3_one_act_noninterference_fails() {
    let mean = [unpulled_command(Position::Mean)];
    let (low, low_states) = trace(pair(r(-4, 5), r(1, 2)), &mean);
    let (high, high_states) = trace(pair(r(4, 5), r(1, 2)), &mean);
    assert_eq!(low, [Position::Deficiency]);
    assert_eq!(high, [Position::Excess]);
    assert_eq!(low_states[1], pair(r(-209, 250), r(13, 20)));
    assert_eq!(high_states[1], pair(r(209, 250), r(13, 20)));
}

/// O3· (0, 1) καὶ (0.8, 1), δύο ἄκροι σκοποὶ +1· τὰ ἔργα +1, +1, αἱ ῥοπαὶ
/// 0.0396 (ἐν τῇ ζώνῃ) καὶ 0.80792.
#[test]
fn o3_unpulled_extreme_ambiguity_survives_two_acts() {
    let plus = [unpulled_command(Position::Excess); 2];
    let (first, first_states) = trace(pair(r(0, 1), r(1, 1)), &plus);
    let (second, second_states) = trace(pair(r(4, 5), r(1, 1)), &plus);
    assert_eq!(first, [Position::Excess; 2]);
    assert_eq!(second, first);
    assert_eq!(leans(&first_states), [r(0, 1), r(1, 50), r(99, 2500)]);
    assert_eq!(
        leans(&second_states),
        [r(4, 5), r(201, 250), r(10099, 12500)]
    );
    let zone = defaults().dead_zone;
    assert_eq!(project(first_states[2].lean, zone), Some(Position::Mean));
    assert_eq!(project(second_states[2].lean, zone), Some(Position::Excess));
}

/// O4· ῥοπὴ 0.5, βεβαιότης 0 ἢ 1, ἀντία ἕλξις ἐπὶ μέσῳ· τὸ ἔργον 0, αἱ ῥοπαὶ
/// 0.33 καὶ 0.49. Καὶ ἡ τρίπρακτος ἐκ 0.42.
#[test]
fn o4_known_pre_projection_uncertain_post_projection() {
    let contrary = Command {
        aim: Position::Mean,
        pull: Some(Direction::Lower),
    };
    let (soft, soft_states) = trace(pair(r(1, 2), r(0, 1)), &[contrary]);
    let (firm, firm_states) = trace(pair(r(1, 2), r(1, 1)), &[contrary]);
    assert_eq!(soft, [Position::Mean]);
    assert_eq!(firm, soft);
    assert_eq!(soft_states[1].lean, r(33, 100));
    assert_eq!(firm_states[1].lean, r(49, 100));
    let zone = defaults().dead_zone;
    assert_eq!(project(soft_states[1].lean, zone), Some(Position::Mean));
    assert_eq!(project(firm_states[1].lean, zone), Some(Position::Excess));

    let three = [unpulled_command(Position::Mean), contrary, contrary];
    let (soft, soft_states) = trace(pair(r(21, 50), r(0, 1)), &three);
    let (firm, firm_states) = trace(pair(r(21, 50), r(1, 1)), &three);
    assert_eq!(soft, [Position::Excess, Position::Mean, Position::Mean]);
    assert_eq!(firm, soft);
    assert_eq!(
        leans(&soft_states)[1..],
        [
            r(6172, 10000),
            r(4666032, 10000000),
            r(3527520192, 10000000000)
        ]
    );
    assert_eq!(
        leans(&firm_states)[1..],
        [r(4316, 10000), r(422968, 1000000), r(41450864, 100000000)]
    );
    assert_eq!(soft_states[1].firmness, r(3, 10));
    assert_eq!(firm_states[1].firmness, r(1, 1));
    for states in [&soft_states, &firm_states] {
        assert_eq!(project(states[2].lean, zone), Some(Position::Excess));
    }
    assert_eq!(project(soft_states[3].lean, zone), Some(Position::Mean));
    assert_eq!(project(firm_states[3].lean, zone), Some(Position::Excess));
}

/// O5· ῥοπαὶ 0.4 καὶ 0, ἀμφότεραι βέβαιαι, μέσον ἔργον· 0.392 καὶ 0.
#[test]
fn o5_initial_boundary_unresolved_current_strip_certain() {
    let mean = [unpulled_command(Position::Mean)];
    let (edge, edge_states) = trace(pair(r(2, 5), r(1, 1)), &mean);
    let (zero, zero_states) = trace(pair(r(0, 1), r(1, 1)), &mean);
    assert_eq!(edge, [Position::Mean]);
    assert_eq!(zero, edge);
    assert_eq!(edge_states[1].lean, r(392, 1000));
    assert_eq!(zero_states[1].lean, r(0, 1));
}

/// D0a· (0.4, 0) καὶ (0.4 + ε, 0) ὑπὸ ἄκρου +1· ἴσοι ῥυθμοὶ 0.34, ἡ δὲ
/// βεβαιότης 0 ἢ 0.3, αἱ ῥοπαὶ 0.604 καὶ 0.604 + 0.66ε (ε = 10⁻⁶).
#[test]
fn d0a_the_likeness_boundary_is_discontinuous() {
    let epsilon = r(1, 1_000_000);
    let near = add(r(2, 5), epsilon).expect("near start");
    let curve = defaults();
    assert_eq!(rate(curve, r(0, 1), Weight::Leading), Some(r(34, 100)));
    let plus = [unpulled_command(Position::Excess)];
    let (edge, edge_states) = trace(pair(r(2, 5), r(0, 1)), &plus);
    let (past, past_states) = trace(pair(near, r(0, 1)), &plus);
    assert_eq!(edge, [Position::Excess]);
    assert_eq!(past, edge);
    assert_eq!(edge_states[1], pair(r(604, 1000), r(0, 1)));
    let shifted = add(r(604, 1000), mul(r(66, 100), epsilon).expect("shift")).expect("lean");
    assert_eq!(past_states[1], pair(shifted, r(3, 10)));
}

/// D1· ἑκατέρα ἀρχὴ μετὰ τὴν δίπρακτον λέξιν εἰς ἑαυτὴν ἐπανέρχεται, ὥστε ἡ
/// διαφορὰ τῆς ῥοπῆς ἀεὶ 1600/8217 καὶ τῆς βεβαιότητος 1.
#[test]
fn d1_both_starts_close_their_cycle() {
    let curve = defaults();
    let starts = d1_starts();
    let cycle = d1_word();
    let commands = [
        unpulled_command(Position::Excess),
        unpulled_command(Position::Deficiency),
    ];
    for start in starts {
        let mut current = start;
        for _ in 0..50 {
            current = fold(curve, current, cycle).expect("D1 cycle");
            assert_eq!(current, start);
        }
        let (outcomes, states) = trace(start, &commands);
        assert_eq!(outcomes, [Position::Excess, Position::Deficiency]);
        assert_eq!(states[2], start);
        for state in &states {
            assert_eq!(project(state.lean, curve.dead_zone), Some(Position::Mean));
        }
    }
    assert_eq!(sub(starts[1].lean, starts[0].lean), Some(r(1600, 8217)));
    assert_eq!(sub(starts[1].firmness, starts[0].firmness), Some(r(1, 1)));
}

/// Ἡ κοινὴ ἱστορία τοῦ D2· m κύκλοι τῆς L ἡγουμένης (ἡ συνεργὸς βάρει 1/2),
/// εἶτα ἡ ἑξάπρακτος οὐρὰ τῆς διαστάσεως ἡγουμένης. Αἱ θέσεις καὶ τὸ τέλος.
fn d2_record(start: Pair, lead: Pair, cycles: usize) -> (Vec<Position>, Pair) {
    let curve = defaults();
    let (cycle, leading, suffix) = (d2_word(), d2_lead(), d2_suffix());
    let (mut target, mut leader) = (start, lead);
    let mut outcomes = Vec::new();
    for _ in 0..cycles {
        for index in 0..usize::from(cycle.len) {
            let act = cycle.acts[index];
            let seen = project(leader.lean, curve.dead_zone).expect("leading projection");
            let realized = realize(act.aim, act.pull, seen).expect("leading realization");
            assert_eq!(realized, act.realized);
            assert_eq!(project(target.lean, curve.dead_zone), Some(Position::Mean));
            outcomes.push(realized);
            target = step(curve, target, act).expect("support step");
            leader = step(curve, leader, leading.acts[index]).expect("leading step");
        }
        assert_eq!(leader, lead);
    }
    for act in suffix.acts.into_iter().take(usize::from(suffix.len)) {
        let seen = project(target.lean, curve.dead_zone).expect("target projection");
        let realized = realize(act.aim, act.pull, seen).expect("target realization");
        assert_eq!(realized, act.realized);
        outcomes.push(realized);
        target = step(curve, target, act).expect("suffix step");
    }
    (outcomes, target)
}

/// D2· A, B καὶ L μετὰ τὴν πεντάπρακτον λέξιν εἰς ἑαυτὰς ἐπανέρχονται· μετὰ
/// m κύκλους καὶ τὴν οὐρὰν ἡ διαφορὰ τῆς ῥοπῆς ὑπὲρ τὰ 4/5.
#[test]
fn d2_no_uniform_deadline() {
    let curve = defaults();
    let [a, b, lead] = d2_starts();
    assert_eq!(fold(curve, a, d2_word()), Some(a));
    assert_eq!(fold(curve, b, d2_word()), Some(b));
    assert_eq!(fold(curve, lead, d2_lead()), Some(lead));
    let cycle_a = [
        r(-76169621, 356527021),
        r(-123830379, 356527021),
        r(-42169621, 356527021),
        r(-95610379, 356527021),
        a.lean,
    ];
    let cycle_l = [
        r(-6009851, 30024751),
        r(-6490149, 30024751),
        r(-5759851, 30024751),
        r(-6245149, 30024751),
        lead.lean,
    ];
    let (word, leading) = (d2_word(), d2_lead());
    let (mut x, mut y) = (a, lead);
    for index in 0..5 {
        x = step(curve, x, word.acts[index]).expect("A cycle");
        y = step(curve, y, leading.acts[index]).expect("L cycle");
        assert_eq!((x.lean, y.lean), (cycle_a[index], cycle_l[index]));
    }
    let gap = r(
        9513069889865823806677539666741,
        10664899602363068908691406250000,
    );
    for cycles in [0, 1, 3] {
        let (seen_a, final_a) = d2_record(a, lead, cycles);
        let (seen_b, final_b) = d2_record(b, lead, cycles);
        assert_eq!(seen_a, seen_b);
        assert_eq!(seen_a.len(), 5 * cycles + 6);
        assert_eq!(
            final_a,
            pair(
                r(36388621696493009921357, 43521364868164062500000),
                r(7599, 10000)
            )
        );
        assert_eq!(
            final_b,
            pair(r(-213992320175276701, 3828902351562500000), r(1, 1))
        );
        let separation = difference(final_a.lean, final_b.lean);
        assert_eq!(separation, gap);
        assert_eq!(less(r(4, 5), separation), Some(true));
    }
}

fn exact_half(value: f16) -> Ratio {
    let scaled = value.to_f64() * 16_777_216.0;
    assert_eq!(scaled.fract(), 0.0);
    r(scaled as i128, 16_777_216)
}

fn distance(left: Ratio, right: Ratio) -> Ratio {
    let gap = difference(left, right);
    if gap.num < 0 {
        ratio(-gap.num, gap.den)
    } else {
        gap
    }
}

/// Ἡ ἐγγυτάτη binary16 τιμή, τῆς ἰσότητος πρὸς τὸ ἄρτιον.
fn round_half(value: Ratio) -> Ratio {
    let guess = f16::from_f64(value.num as f64 / value.den as f64);
    let bits = guess.to_bits();
    let mut best = (exact_half(guess), bits);
    for neighbour in [bits.wrapping_sub(1), bits.wrapping_add(1)] {
        let candidate = f16::from_bits(neighbour);
        if !candidate.is_finite() {
            continue;
        }
        let exact = exact_half(candidate);
        let (now, then) = (distance(value, exact), distance(value, best.0));
        let closer = less(now, then).expect("distance order");
        let tie = !closer && !less(then, now).expect("distance order");
        if closer || (tie && neighbour & 1 == 0) {
            best = (exact, neighbour);
        }
    }
    best.0
}

fn rounded_step(pair: Pair, act: Act) -> Pair {
    let next = step(defaults(), pair, act).expect("rounded step");
    Pair {
        lean: round_half(next.lean),
        firmness: next.firmness,
    }
}

/// §5.6.3· ἡ ῥοπὴ ἅπαξ μετ' ἑκάστην ἀκριβῆ μεταβολὴν εἰς binary16 στρογγυλουμένη·
/// αἱ ἀρχαὶ −1727/32768, −1573/8192, −753/4096 σταθεραί, τὸ δὲ τέλος 107/128
/// καὶ −459/8192, ἡ διαφορὰ 7307/8192.
#[test]
fn d2_survives_binary16_lean_storage() {
    let a = pair(r(-1727, 32768), r(0, 1));
    let b = pair(r(-1573, 8192), r(1, 1));
    let lead = pair(r(-753, 4096), r(1, 1));
    let (word, leading, suffix) = (d2_word(), d2_lead(), d2_suffix());
    let (mut x, mut y, mut z) = (a, b, lead);
    for index in 0..5 {
        x = rounded_step(x, word.acts[index]);
        y = rounded_step(y, word.acts[index]);
        z = rounded_step(z, leading.acts[index]);
    }
    assert_eq!((x, y, z), (a, b, lead));
    for act in suffix.acts.into_iter().take(6) {
        x = rounded_step(x, act);
        y = rounded_step(y, act);
    }
    assert_eq!(x, pair(r(107, 128), r(7599, 10000)));
    assert_eq!(y, pair(r(-459, 8192), r(1, 1)));
    assert_eq!(difference(x.lean, y.lean), r(7307, 8192));
}
