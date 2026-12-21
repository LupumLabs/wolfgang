//! Πεπερασμένη ἰδία πεῖρα· μία ἐπιβολὴ ἐκκρεμής, ἀγγελία μετὰ τὴν ἐφαρμογήν
//! (RQ19 §3, SW(1, 1)). Αἱ μεταβολαὶ ὑποθέσεις τῆς πείρας εἰσίν, οὐ νόμοι τῆς
//! ἕξεως. Ὁ κατάλογος καὶ ἡ σύνθεσις ἐκ τοῦ `ethos`· οἱ νόμοι, ἡ πραγμάτωσις
//! καὶ ἡ ἀγγελία αὐτοὶ οἱ τῆς `delayed_evidence` πείρας, ἐνθάδε ἀναγεγραμμένοι.

use ethos::ἦθος::{
    Τριάς, Ἕλξις, ἨθικὴΚατάστασις, ἨθικὸνΦάσμα
};
use ἨθικὴΚατάστασις::{Μέσον, Ἔλλειψις, Ὑπερβολή};

/// Οἱ τρεῖς νόμοι τῆς βάσεως· ὁ νόμος ἅπαξ αἱρεῖται καὶ μένει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Law {
    Frozen,
    Assimilation,
    Disturbed,
}

/// Τὸ στάδιον τῆς ἀγγελίας, ὡς ἐν τῇ βάσει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sampling {
    Now,
    OneBack,
}

/// Ἡ (παλαιά, νῦν) κατάστασις τοῦ πράγματος, ὡς ἐν τῇ βάσει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct State {
    old: ἨθικὴΚατάστασις,
    current: ἨθικὴΚατάστασις,
}

/// Τὸ φορτίον τῆς ἀγγελίας· στάδιον καὶ ῥοπή. Τὸ ἔργον ἤδη φανερόν (§3.9).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Sample {
    stage: Sampling,
    lean: ἨθικὴΚατάστασις,
}

/// Τὰ φανερὰ μικρὰ γεγονότα (§6.4)· πέμψις τῆς ἐπιβολῆς, σιωπηλὴ ἀναμονή,
/// τὸ φανερὸν ἔργον τῆς ἐφαρμογῆς, ἡ ἀγγελία ληφθεῖσα. Ἀπώλεια οὐκ ἔστιν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Microevent {
    Send(Option<Ἕλξις>),
    Wait,
    Apply(ἨθικὸνΦάσμα),
    Receive(Sample),
}

/// Τὸ φανερὸν περιεστός· ἠρεμία, ἐπιβολὴ πορευομένη (ἡ ἐπιβολὴ καὶ αἱ
/// ἀναμοναί), ἢ ἐφηρμοσμένη μὲν ἀγγελία δὲ πορευομένη (αἱ ἀναμοναί).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Phase {
    Idle,
    Command(Option<Ἕλξις>, u8),
    Report(u8),
}

/// Τὸ κρυπτόν· ἡ κατάστασις καὶ τὸ στάδιον τῆς ἐκκρεμοῦς ἀγγελίας, ἤδη
/// ᾑρημένον καίπερ ἀφανές (§3.9). Ἡ δὲ ῥοπὴ ἐκ τῆς καταστάσεως.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Hidden {
    plant: State,
    pending: Option<Sampling>,
}

/// Ἡ συγκεκριμένη κατάστασις τοῦ διαύλου· τὸ φανερὸν καὶ τὸ κρυπτόν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Channel {
    phase: Phase,
    hidden: Hidden,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct LeanSet {
    deficiency: bool,
    mean: bool,
    excess: bool,
}

/// Σύνολον καταστάσεων· ἐννέα θέσεις, ἡ παλαιὰ ῥοπὴ πρώτη.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Plant {
    old_deficiency: LeanSet,
    old_mean: LeanSet,
    old_excess: LeanSet,
}

/// Τὸ σύνολον τῶν κρυπτῶν· ἄνευ ἐκκρεμοῦς σταδίου, ἢ μετὰ τοῦ νῦν, ἢ μετὰ
/// τοῦ προτέρου. Εἴκοσι ἑπτὰ θέσεις· ἡ ἠρεμία καὶ ἡ ἐπιβολὴ τὰς ἐννέα πρώτας
/// χρῶνται, ἡ ἀγγελία τὰς ὀκτωκαίδεκα λοιπάς (§4.4, S = 9 + 27(D + 1) + 2r(M + 1)).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Belief {
    quiescent: Plant,
    now: Plant,
    one_back: Plant,
}

/// Ὁ νόμος καὶ ἡ τριὰς δίδονται· τὸ περιεστὸς φανερὸν παρὰ τὸ σύνολον, ὡς ἡ
/// τριὰς ἐν τῇ βάσει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Session {
    model: Law,
    row: Τριάς,
    phase: Phase,
    belief: Belief,
}

/// Ἡ ἀγγελία τῆς βάσεως, ἀναγεγραμμένη· ἔργον, στάδιον, ῥοπή.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Report {
    output: ἨθικὸνΦάσμα,
    stage: Sampling,
    lean: ἨθικὴΚατάστασις,
}

/// Ἡ μνήμη τῆς ἀπαλοιφῆς· ἡ πεμφθεῖσα ἐπιβολὴ καὶ τὸ ἔργον, εἴπερ ἐφηρμόσθη.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Ledger {
    pull: Option<Ἕλξις>,
    output: Option<ἨθικὸνΦάσμα>,
}

/// Ἡ τῆς ῥυθμίσεως αἵρεσις· παρασκευὴ ἄνευ ἕλξεως, ἐφαρμογὴ βέβαιος, ἢ
/// ἀναμονὴ ἐκκρεμοῦς οὔσης τῆς ἐπιβολῆς.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Choice {
    Prepare,
    Apply(Option<Ἕλξις>),
    Await,
}

/// Αἱ ἐπιτρεπόμεναι σιωπηλαὶ ἀναμοναὶ τῆς ἐπιβολῆς (D = 1).
fn command_deadline() -> u8 {
    1
}

/// Αἱ ἐπιτρεπόμεναι σιωπηλαὶ ἀναμοναὶ τῆς ἀγγελίας (M = 1).
fn report_deadline() -> u8 {
    1
}

fn member(set: LeanSet, lean: ἨθικὴΚατάστασις) -> bool {
    match lean {
        Ἔλλειψις => set.deficiency,
        Μέσον => set.mean,
        Ὑπερβολή => set.excess,
    }
}

fn plant_contains(plant: Plant, state: State) -> bool {
    let row = match state.old {
        Ἔλλειψις => plant.old_deficiency,
        Μέσον => plant.old_mean,
        Ὑπερβολή => plant.old_excess,
    };
    member(row, state.current)
}

fn current_possible(plant: Plant, current: ἨθικὴΚατάστασις) -> bool {
    member(plant.old_deficiency, current)
        || member(plant.old_mean, current)
        || member(plant.old_excess, current)
}

fn plant_nonempty(plant: Plant) -> bool {
    current_possible(plant, Ἔλλειψις)
        || current_possible(plant, Μέσον)
        || current_possible(plant, Ὑπερβολή)
}

fn stratum(belief: Belief, pending: Option<Sampling>) -> Plant {
    match pending {
        None => belief.quiescent,
        Some(Sampling::Now) => belief.now,
        Some(Sampling::OneBack) => belief.one_back,
    }
}

fn contains(belief: Belief, hidden: Hidden) -> bool {
    plant_contains(stratum(belief, hidden.pending), hidden.plant)
}

fn nonempty(belief: Belief) -> bool {
    plant_nonempty(belief.quiescent)
        || plant_nonempty(belief.now)
        || plant_nonempty(belief.one_back)
}

fn constant_row(value: bool) -> LeanSet {
    LeanSet {
        deficiency: value,
        mean: value,
        excess: value,
    }
}

fn empty_plant() -> Plant {
    Plant {
        old_deficiency: constant_row(false),
        old_mean: constant_row(false),
        old_excess: constant_row(false),
    }
}

/// Ἐν ἠρεμίᾳ ἡ ἀρχή· ἡ παλαιὰ ῥοπὴ ἡ ληφθεῖσα, ἡ νῦν πᾶσα (§2.1).
fn initial(model: Law, row: Τριάς, sample: ἨθικὴΚατάστασις) -> Session {
    let quiescent = Plant {
        old_deficiency: constant_row(sample == Ἔλλειψις),
        old_mean: constant_row(sample == Μέσον),
        old_excess: constant_row(sample == Ὑπερβολή),
    };
    let belief = Belief {
        quiescent,
        now: empty_plant(),
        one_back: empty_plant(),
    };
    Session {
        model,
        row,
        phase: Phase::Idle,
        belief,
    }
}

/// Τὸ αὐτὸ σῶμα τῷ τῆς βάσεως `realize`.
fn realize(
    row: Τριάς,
    current: ἨθικὴΚατάστασις,
    applied_pull: Option<Ἕλξις>,
) -> ἨθικὸνΦάσμα {
    let adjusted = match applied_pull {
        None => current,
        Some(pull) => current.συντιθέναι(pull.κατάστασις()),
    };
    row.κατὰ_κατάστασιν(Μέσον).πραγματοῦσθαι_κατὰ_ἦθος(adjusted)
}

/// Τὸ αὐτὸ σῶμα τῷ τῆς βάσεως `model_admits`.
fn model_admits(
    model: Law,
    current: ἨθικὴΚατάστασις,
    output: ἨθικὴΚατάστασις,
    next: ἨθικὴΚατάστασις,
) -> bool {
    match model {
        Law::Frozen => next == current,
        Law::Assimilation => next == output,
        Law::Disturbed => {
            next == output.συντιθέναι(Ἔλλειψις)
                || next == output.συντιθέναι(Μέσον)
                || next == output.συντιθέναι(Ὑπερβολή)
        }
    }
}

// Ἄνευ τοῦ `is_none`· ἡ μέθοδος εἰς τὴν μετάφρασιν οὐκ εἰσάγεται.
#[allow(clippy::redundant_pattern_matching)]
fn same_pull(left: Option<Ἕλξις>, right: Option<Ἕλξις>) -> bool {
    match left {
        None => match right {
            None => true,
            Some(_) => false,
        },
        Some(Ἕλξις::ΠρὸςἜλλειψιν) => match right {
            Some(Ἕλξις::ΠρὸςἜλλειψιν) => true,
            None | Some(Ἕλξις::ΠρὸςὙπερβολήν) => false,
        },
        Some(Ἕλξις::ΠρὸςὙπερβολήν) => match right {
            Some(Ἕλξις::ΠρὸςὙπερβολήν) => true,
            None | Some(Ἕλξις::ΠρὸςἜλλειψιν) => false,
        },
    }
}

fn same_stage(left: Sampling, right: Sampling) -> bool {
    match left {
        Sampling::Now => match right {
            Sampling::Now => true,
            Sampling::OneBack => false,
        },
        Sampling::OneBack => match right {
            Sampling::OneBack => true,
            Sampling::Now => false,
        },
    }
}

// Ἄνευ τοῦ `is_none`· ἡ μέθοδος εἰς τὴν μετάφρασιν οὐκ εἰσάγεται.
#[allow(clippy::redundant_pattern_matching)]
fn same_pending(left: Option<Sampling>, right: Option<Sampling>) -> bool {
    match left {
        None => match right {
            None => true,
            Some(_) => false,
        },
        Some(stage) => match right {
            None => false,
            Some(other) => same_stage(stage, other),
        },
    }
}

fn same_phase(left: Phase, right: Phase) -> bool {
    match left {
        Phase::Idle => match right {
            Phase::Idle => true,
            Phase::Command(_, _) | Phase::Report(_) => false,
        },
        Phase::Command(pull, waited) => match right {
            Phase::Command(other, elapsed) => same_pull(pull, other) && waited == elapsed,
            Phase::Idle | Phase::Report(_) => false,
        },
        Phase::Report(waited) => match right {
            Phase::Report(elapsed) => waited == elapsed,
            Phase::Idle | Phase::Command(_, _) => false,
        },
    }
}

fn same_state(left: State, right: State) -> bool {
    left.old == right.old && left.current == right.current
}

fn same_hidden(left: Hidden, right: Hidden) -> bool {
    same_state(left.plant, right.plant) && same_pending(left.pending, right.pending)
}

fn sampled(stage: Sampling, plant: State) -> ἨθικὴΚατάστασις {
    match stage {
        Sampling::Now => plant.current,
        Sampling::OneBack => plant.old,
    }
}

/// Τὸ φανερὸν περιεστὸς μετὰ τὸ γεγονός. Γεγονὸς ἀδύνατον τὸ περιεστὸς οὐ
/// κινεῖ· τὸ δὲ σύνολον κενοῦται.
fn advance(phase: Phase, event: Microevent) -> Phase {
    match phase {
        Phase::Idle => match event {
            Microevent::Send(pull) => Phase::Command(pull, 0),
            Microevent::Wait | Microevent::Apply(_) | Microevent::Receive(_) => phase,
        },
        Phase::Command(pull, waited) => match event {
            Microevent::Wait => {
                if waited < command_deadline() {
                    Phase::Command(pull, waited + 1)
                } else {
                    phase
                }
            }
            Microevent::Apply(_) => Phase::Report(0),
            Microevent::Send(_) | Microevent::Receive(_) => phase,
        },
        Phase::Report(waited) => match event {
            Microevent::Wait => {
                if waited < report_deadline() {
                    Phase::Report(waited + 1)
                } else {
                    phase
                }
            }
            Microevent::Receive(_) => Phase::Idle,
            Microevent::Send(_) | Microevent::Apply(_) => phase,
        },
    }
}

/// Ἡ ἐφαρμογή· ἡ τῆς βάσεως μετάβασις ἄνευ ἀγγελίας. Τὸ ἔργον τὸ φανερόν.
fn applies(
    model: Law,
    row: Τριάς,
    source: State,
    target: State,
    applied_pull: Option<Ἕλξις>,
    output: ἨθικὸνΦάσμα,
) -> bool {
    let realized = realize(row, source.current, applied_pull);
    target.old == source.current
        && output == realized
        && model_admits(model, source.current, realized.κατάστασις(), target.current)
}

/// Ἡ τοῦ διαύλου μετάβασις (§3.9)· ἐν μὲν ἠρεμίᾳ πέμψις, ἐν δὲ ἐπιβολῇ
/// ἀναμονὴ ἐντὸς τοῦ ὅρου ἢ ἐφαρμογὴ καὶ αἵρεσις τοῦ σταδίου, ἐν δὲ ἀγγελίᾳ
/// ἀναμονὴ ἢ λῆψις. Ἀναμένοντος τοῦ διαύλου τὸ πρᾶγμα οὐ μεταβάλλει.
fn step(model: Law, row: Τριάς, source: Channel, event: Microevent, target: Channel) -> bool {
    match source.phase {
        Phase::Idle => match event {
            Microevent::Send(pull) => {
                same_phase(target.phase, Phase::Command(pull, 0))
                    && same_pending(source.hidden.pending, None)
                    && same_hidden(source.hidden, target.hidden)
            }
            Microevent::Wait | Microevent::Apply(_) | Microevent::Receive(_) => false,
        },
        Phase::Command(pull, waited) => match event {
            Microevent::Wait => {
                waited < command_deadline()
                    && same_phase(target.phase, Phase::Command(pull, waited + 1))
                    && same_pending(source.hidden.pending, None)
                    && same_hidden(source.hidden, target.hidden)
            }
            Microevent::Apply(output) => {
                same_phase(target.phase, Phase::Report(0))
                    && same_pending(source.hidden.pending, None)
                    && !same_pending(target.hidden.pending, None)
                    && applies(
                        model,
                        row,
                        source.hidden.plant,
                        target.hidden.plant,
                        pull,
                        output,
                    )
            }
            Microevent::Send(_) | Microevent::Receive(_) => false,
        },
        Phase::Report(waited) => match event {
            Microevent::Wait => {
                waited < report_deadline()
                    && same_phase(target.phase, Phase::Report(waited + 1))
                    && !same_pending(source.hidden.pending, None)
                    && same_hidden(source.hidden, target.hidden)
            }
            Microevent::Receive(sample) => {
                let pending = source.hidden.pending;
                match pending {
                    None => false,
                    Some(stage) => {
                        same_phase(target.phase, Phase::Idle)
                            && same_stage(sample.stage, stage)
                            && sample.lean == sampled(stage, source.hidden.plant)
                            && same_state(source.hidden.plant, target.hidden.plant)
                            && same_pending(target.hidden.pending, None)
                    }
                }
            }
            Microevent::Send(_) | Microevent::Apply(_) => false,
        },
    }
}

fn carried(
    model: Law,
    row: Τριάς,
    belief: Belief,
    event: Microevent,
    source: Channel,
    target: Channel,
) -> bool {
    contains(belief, source.hidden) && step(model, row, source, event, target)
}

/// Εἰ ἐφικτὸν τὸ κρυπτὸν ἔκ τινος τοῦ συνόλου. Πέμψις καὶ ἀναμονὴ τὸ κρυπτὸν
/// τηροῦσιν· ἡ ἐφαρμογὴ τὴν παλαιὰν οὐ σκοπεῖ· ἡ λῆψις ἐξ ἑκατέρου σταδίου.
fn successor(
    model: Law,
    row: Τριάς,
    phase: Phase,
    belief: Belief,
    event: Microevent,
    target: Hidden,
) -> bool {
    let goal = Channel {
        phase: advance(phase, event),
        hidden: target,
    };
    match event {
        Microevent::Send(_) | Microevent::Wait => carried(
            model,
            row,
            belief,
            event,
            Channel {
                phase,
                hidden: target,
            },
            goal,
        ),
        Microevent::Apply(_) => {
            let source = Hidden {
                plant: State {
                    old: Μέσον,
                    current: target.plant.old,
                },
                pending: None,
            };
            current_possible(belief.quiescent, target.plant.old)
                && step(
                    model,
                    row,
                    Channel {
                        phase,
                        hidden: source,
                    },
                    event,
                    goal,
                )
        }
        Microevent::Receive(_) => {
            let now = Hidden {
                plant: target.plant,
                pending: Some(Sampling::Now),
            };
            let one_back = Hidden {
                plant: target.plant,
                pending: Some(Sampling::OneBack),
            };
            let present = carried(
                model,
                row,
                belief,
                event,
                Channel { phase, hidden: now },
                goal,
            );
            present
                || carried(
                    model,
                    row,
                    belief,
                    event,
                    Channel {
                        phase,
                        hidden: one_back,
                    },
                    goal,
                )
        }
    }
}

fn update_row(
    model: Law,
    row: Τριάς,
    phase: Phase,
    belief: Belief,
    event: Microevent,
    pending: Option<Sampling>,
    old: ἨθικὴΚατάστασις,
) -> LeanSet {
    let deficiency = Hidden {
        plant: State {
            old,
            current: Ἔλλειψις,
        },
        pending,
    };
    let mean = Hidden {
        plant: State {
            old,
            current: Μέσον,
        },
        pending,
    };
    let excess = Hidden {
        plant: State {
            old,
            current: Ὑπερβολή,
        },
        pending,
    };
    LeanSet {
        deficiency: successor(model, row, phase, belief, event, deficiency),
        mean: successor(model, row, phase, belief, event, mean),
        excess: successor(model, row, phase, belief, event, excess),
    }
}

fn update_plant(
    model: Law,
    row: Τριάς,
    phase: Phase,
    belief: Belief,
    event: Microevent,
    pending: Option<Sampling>,
) -> Plant {
    Plant {
        old_deficiency: update_row(model, row, phase, belief, event, pending, Ἔλλειψις),
        old_mean: update_row(model, row, phase, belief, event, pending, Μέσον),
        old_excess: update_row(model, row, phase, belief, event, pending, Ὑπερβολή),
    }
}

/// Τὸ ἀκριβὲς σύνολον μετὰ τὸ γεγονός (§4.1)· ἡ εἰκὼν τῆς μεταβάσεως.
fn update(model: Law, row: Τριάς, phase: Phase, belief: Belief, event: Microevent) -> Belief {
    Belief {
        quiescent: update_plant(model, row, phase, belief, event, None),
        now: update_plant(model, row, phase, belief, event, Some(Sampling::Now)),
        one_back: update_plant(model, row, phase, belief, event, Some(Sampling::OneBack)),
    }
}

fn consume(session: Session, event: Microevent) -> Session {
    let belief = update(
        session.model,
        session.row,
        session.phase,
        session.belief,
        event,
    );
    let phase = advance(session.phase, event);
    Session {
        model: session.model,
        row: session.row,
        phase,
        belief,
    }
}

/// Ἡ ἀπαλοιφή (§6.4)· πέμψις, ἀναμονὴ καὶ λῆψις ἀφανίζονται, ἡ δ' ἐφαρμογὴ
/// μετὰ τοῦ ἔργου μένει καὶ τῇ ληφθείσῃ ἀγγελίᾳ συνάπτεται εἰς ἓν τῆς βάσεως
/// γεγονός. Τὸ ἀτελὲς οὐδὲν ἀποδίδωσιν.
fn erase(ledger: Ledger, event: Microevent) -> (Ledger, Option<(Option<Ἕλξις>, Report)>) {
    match event {
        Microevent::Send(pull) => (Ledger { pull, output: None }, None),
        Microevent::Wait => (ledger, None),
        Microevent::Apply(output) => (
            Ledger {
                pull: ledger.pull,
                output: Some(output),
            },
            None,
        ),
        Microevent::Receive(sample) => {
            let applied = ledger.output;
            match applied {
                None => (ledger, None),
                Some(output) => {
                    let report = Report {
                        output,
                        stage: sample.stage,
                        lean: sample.lean,
                    };
                    (
                        Ledger {
                            pull: None,
                            output: None,
                        },
                        Some((ledger.pull, report)),
                    )
                }
            }
        }
    }
}

// Ἡ ἐπιβολὴ τὸ μέσον ποιεῖ, εἰ ἐφικτὴ ἡ νῦν ῥοπή.
fn fits(
    row: Τριάς, plant: Plant, current: ἨθικὴΚατάστασις, pull: Option<Ἕλξις>
) -> bool {
    if !current_possible(plant, current) {
        return true;
    }
    realize(row, current, pull) == row.κατὰ_κατάστασιν(Μέσον)
}

// Ἡ ἐπιβολὴ τὸ μέσον ποιεῖ ἐν πάσῃ ἐφικτῇ καταστάσει.
fn uniform(row: Τριάς, plant: Plant, pull: Option<Ἕλξις>) -> bool {
    fits(row, plant, Ἔλλειψις, pull)
        && fits(row, plant, Μέσον, pull)
        && fits(row, plant, Ὑπερβολή, pull)
}

// Ἐκκρεμοῦς οὔσης ἐπιβολῆς οὐδεμία νέα ἐφεῖται (§3.9).
fn permitted(phase: Phase) -> bool {
    match phase {
        Phase::Idle => true,
        Phase::Command(_, _) | Phase::Report(_) => false,
    }
}

// Ὡς ἡ τῆς βάσεως ῥύθμισις, ἀλλ' ἐν ἠρεμίᾳ μόνον· ἀλλαχοῦ ἀναμονή. Τῆς δὲ
// ἱστορίας ἀδυνάτου οὔσης, οὐδεμία αἵρεσις δίδοται.
fn regulate(session: Session) -> Option<Choice> {
    if !nonempty(session.belief) {
        return None;
    }
    if !permitted(session.phase) {
        return Some(Choice::Await);
    }
    let plant = session.belief.quiescent;
    if uniform(session.row, plant, None) {
        return Some(Choice::Apply(None));
    }
    let toward_excess = Some(Ἕλξις::ΠρὸςὙπερβολήν);
    if uniform(session.row, plant, toward_excess) {
        return Some(Choice::Apply(toward_excess));
    }
    let toward_deficiency = Some(Ἕλξις::ΠρὸςἜλλειψιν);
    if uniform(session.row, plant, toward_deficiency) {
        return Some(Choice::Apply(toward_deficiency));
    }
    Some(Choice::Prepare)
}

/// Ἡ πεμπομένη ἐπιβολή, εἴπερ τις.
fn issue(choice: Choice) -> Option<Microevent> {
    match choice {
        Choice::Prepare => Some(Microevent::Send(None)),
        Choice::Apply(pull) => Some(Microevent::Send(pull)),
        Choice::Await => None,
    }
}

// Ἡ τάξις· πέμψις (μηδεμία, πρὸς ἔλλειψιν, πρὸς ὑπερβολήν), ἀναμονή, ἔργον
// (ἔλλειψις, μέσον, ὑπερβολή), εἶτα αἱ ἓξ ἀγγελίαι. Τρισκαίδεκα θέσεις.
fn microevent_index(event: Microevent) -> usize {
    match event {
        Microevent::Send(pull) => match pull {
            None => 0,
            Some(Ἕλξις::ΠρὸςἜλλειψιν) => 1,
            Some(Ἕλξις::ΠρὸςὙπερβολήν) => 2,
        },
        Microevent::Wait => 3,
        Microevent::Apply(output) => match output.κατάστασις() {
            Ἔλλειψις => 4,
            Μέσον => 5,
            Ὑπερβολή => 6,
        },
        Microevent::Receive(sample) => match sample.stage {
            Sampling::Now => match sample.lean {
                Ἔλλειψις => 7,
                Μέσον => 8,
                Ὑπερβολή => 9,
            },
            Sampling::OneBack => match sample.lean {
                Ἔλλειψις => 10,
                Μέσον => 11,
                Ὑπερβολή => 12,
            },
        },
    }
}

fn received(stage: Sampling, lean: ἨθικὴΚατάστασις) -> Option<Microevent> {
    Some(Microevent::Receive(Sample { stage, lean }))
}

fn microevent_at(row: Τριάς, index: usize) -> Option<Microevent> {
    match index {
        0 => Some(Microevent::Send(None)),
        1 => Some(Microevent::Send(Some(Ἕλξις::ΠρὸςἜλλειψιν))),
        2 => Some(Microevent::Send(Some(Ἕλξις::ΠρὸςὙπερβολήν))),
        3 => Some(Microevent::Wait),
        4 => Some(Microevent::Apply(row.κατὰ_κατάστασιν(Ἔλλειψις))),
        5 => Some(Microevent::Apply(row.κατὰ_κατάστασιν(Μέσον))),
        6 => Some(Microevent::Apply(row.κατὰ_κατάστασιν(Ὑπερβολή))),
        7 => received(Sampling::Now, Ἔλλειψις),
        8 => received(Sampling::Now, Μέσον),
        9 => received(Sampling::Now, Ὑπερβολή),
        10 => received(Sampling::OneBack, Ἔλλειψις),
        11 => received(Sampling::OneBack, Μέσον),
        12 => received(Sampling::OneBack, Ὑπερβολή),
        _ => None,
    }
}

#[cfg(test)]
#[path = "channel/oracle.rs"]
mod oracle;
