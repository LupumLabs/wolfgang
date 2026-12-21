//! Πεπερασμένη ἰδία πεῖρα· αἱ μεταβολαὶ ὑποθέσεις τῆς πείρας εἰσίν,
//! οὐ νόμοι τῆς ἕξεως. Ὁ κατάλογος καὶ ἡ σύνθεσις ἐκ τοῦ `ethos`.

use ethos::ἦθος::{Τριάς, Ἕλξις, ἨθικὴΚατάστασις, ἨθικὸνΦάσμα};
use ἨθικὴΚατάστασις::{Μέσον, Ἔλλειψις, Ὑπερβολή};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Model {
    Frozen,
    Assimilation,
    Disturbed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stage {
    Now,
    OneBack,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct State {
    old: ἨθικὴΚατάστασις,
    current: ἨθικὴΚατάστασις,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct LeanSet {
    deficiency: bool,
    mean: bool,
    excess: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Belief {
    old_deficiency: LeanSet,
    old_mean: LeanSet,
    old_excess: LeanSet,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Report {
    output: ἨθικὸνΦάσμα,
    stage: Stage,
    lean: ἨθικὴΚατάστασις,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Session {
    model: Model,
    row: Τριάς,
    belief: Belief,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Assessment {
    Established,
    AdmittedRefutation(State),
    InconsistentHistory,
}

fn member(set: LeanSet, lean: ἨθικὴΚατάστασις) -> bool {
    match lean {
        Ἔλλειψις => set.deficiency,
        Μέσον => set.mean,
        Ὑπερβολή => set.excess,
    }
}

fn contains(belief: Belief, state: State) -> bool {
    let row = match state.old {
        Ἔλλειψις => belief.old_deficiency,
        Μέσον => belief.old_mean,
        Ὑπερβολή => belief.old_excess,
    };
    member(row, state.current)
}

fn current_possible(belief: Belief, current: ἨθικὴΚατάστασις) -> bool {
    member(belief.old_deficiency, current)
        || member(belief.old_mean, current)
        || member(belief.old_excess, current)
}

fn nonempty(belief: Belief) -> bool {
    current_possible(belief, Ἔλλειψις)
        || current_possible(belief, Μέσον)
        || current_possible(belief, Ὑπερβολή)
}

fn constant_row(value: bool) -> LeanSet {
    LeanSet { deficiency: value, mean: value, excess: value }
}

fn initial(model: Model, row: Τριάς, sample: ἨθικὴΚατάστασις) -> Session {
    let belief = Belief {
        old_deficiency: constant_row(sample == Ἔλλειψις),
        old_mean: constant_row(sample == Μέσον),
        old_excess: constant_row(sample == Ὑπερβολή),
    };
    Session { model, row, belief }
}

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

fn model_admits(
    model: Model,
    current: ἨθικὴΚατάστασις,
    output: ἨθικὴΚατάστασις,
    next: ἨθικὴΚατάστασις,
) -> bool {
    match model {
        Model::Frozen => next == current,
        Model::Assimilation => next == output,
        Model::Disturbed => {
            next == output.συντιθέναι(Ἔλλειψις)
                || next == output.συντιθέναι(Μέσον)
                || next == output.συντιθέναι(Ὑπερβολή)
        }
    }
}

fn transition(
    model: Model,
    row: Τριάς,
    source: State,
    target: State,
    applied_pull: Option<Ἕλξις>,
    report: Report,
) -> bool {
    let output = realize(row, source.current, applied_pull);
    let sampled = match report.stage {
        Stage::Now => target.current,
        Stage::OneBack => target.old,
    };
    target.old == source.current
        && report.output == output
        && model_admits(model, source.current, output.κατάστασις(), target.current)
        && report.lean == sampled
}

fn successor(
    model: Model,
    row: Τριάς,
    belief: Belief,
    target: State,
    applied_pull: Option<Ἕλξις>,
    report: Report,
) -> bool {
    current_possible(belief, target.old)
        // Τὴν τοῦ προτέρου παλαιὰν ῥοπὴν ἡ μετάβασις οὐ σκοπεῖ.
        && transition(
            model,
            row,
            State { old: Μέσον, current: target.old },
            target,
            applied_pull,
            report,
        )
}

fn update_row(
    model: Model,
    row: Τριάς,
    belief: Belief,
    old: ἨθικὴΚατάστασις,
    applied_pull: Option<Ἕλξις>,
    report: Report,
) -> LeanSet {
    LeanSet {
        deficiency: successor(
            model,
            row,
            belief,
            State {
                old,
                current: Ἔλλειψις,
            },
            applied_pull,
            report,
        ),
        mean: successor(
            model,
            row,
            belief,
            State {
                old,
                current: Μέσον,
            },
            applied_pull,
            report,
        ),
        excess: successor(
            model,
            row,
            belief,
            State {
                old,
                current: Ὑπερβολή,
            },
            applied_pull,
            report,
        ),
    }
}

fn update(
    model: Model,
    row: Τριάς,
    belief: Belief,
    applied_pull: Option<Ἕλξις>,
    report: Report,
) -> Belief {
    Belief {
        old_deficiency: update_row(model, row, belief, Ἔλλειψις, applied_pull, report),
        old_mean: update_row(model, row, belief, Μέσον, applied_pull, report),
        old_excess: update_row(model, row, belief, Ὑπερβολή, applied_pull, report),
    }
}

fn consume(session: Session, applied_pull: Option<Ἕλξις>, report: Report) -> Session {
    let belief = update(session.model, session.row, session.belief, applied_pull, report);
    Session { model: session.model, row: session.row, belief }
}

fn witness(belief: Belief, current: ἨθικὴΚατάστασις) -> Option<State> {
    if member(belief.old_deficiency, current) {
        Some(State {
            old: Ἔλλειψις,
            current,
        })
    } else if member(belief.old_mean, current) {
        Some(State {
            old: Μέσον,
            current,
        })
    } else if member(belief.old_excess, current) {
        Some(State {
            old: Ὑπερβολή,
            current,
        })
    } else {
        None
    }
}

fn query(session: Session, applied_pull: Option<Ἕλξις>) -> Assessment {
    let belief = session.belief;
    if !nonempty(belief) {
        return Assessment::InconsistentHistory;
    }
    let target = session.row.κατὰ_κατάστασιν(Μέσον);
    if realize(session.row, Ἔλλειψις, applied_pull) != target
        && let Some(state) = witness(belief, Ἔλλειψις)
    {
        return Assessment::AdmittedRefutation(state);
    }
    if realize(session.row, Μέσον, applied_pull) != target
        && let Some(state) = witness(belief, Μέσον)
    {
        return Assessment::AdmittedRefutation(state);
    }
    if realize(session.row, Ὑπερβολή, applied_pull) != target
        && let Some(state) = witness(belief, Ὑπερβολή)
    {
        return Assessment::AdmittedRefutation(state);
    }
    Assessment::Established
}

#[cfg(test)]
#[path = "delayed_evidence/oracle.rs"]
mod oracle;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completed_report_filters_the_exact_operational_row() {
        for model in [Model::Frozen, Model::Assimilation, Model::Disturbed] {
            let session = initial(model, Τριάς::Ἀνδρεία, Ὑπερβολή);
            let session = consume(
                session,
                None,
                Report {
                    output: ἨθικὸνΦάσμα::Ἀνδρεία,
                    stage: Stage::OneBack,
                    lean: Μέσον,
                },
            );
            let belief = session.belief;
            assert!(contains(
                belief,
                State {
                    old: Μέσον,
                    current: Μέσον
                }
            ));
            assert_eq!(
                query(session, None),
                if model == Model::Disturbed {
                    Assessment::AdmittedRefutation(State {
                        old: Μέσον,
                        current: Ἔλλειψις,
                    })
                } else {
                    Assessment::Established
                }
            );
            let now = consume(
                session,
                None,
                Report {
                    output: ἨθικὸνΦάσμα::Ἀνδρεία,
                    stage: Stage::Now,
                    lean: Μέσον,
                },
            );
            assert_eq!(query(now, None), Assessment::Established);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Sample {
    stage: Stage,
    lean: ἨθικὴΚατάστασις,
}

fn union_row(left: LeanSet, right: LeanSet) -> LeanSet {
    LeanSet {
        deficiency: left.deficiency || right.deficiency,
        mean: left.mean || right.mean,
        excess: left.excess || right.excess,
    }
}

fn union_belief(left: Belief, right: Belief) -> Belief {
    Belief {
        old_deficiency: union_row(left.old_deficiency, right.old_deficiency),
        old_mean: union_row(left.old_mean, right.old_mean),
        old_excess: union_row(left.old_excess, right.old_excess),
    }
}

fn forget_output(report: Report) -> Sample {
    Sample { stage: report.stage, lean: report.lean }
}

fn update_sample(
    model: Model,
    row: Τριάς,
    belief: Belief,
    applied_pull: Option<Ἕλξις>,
    sample: Sample,
) -> Belief {
    let deficiency = update(
        model,
        row,
        belief,
        applied_pull,
        Report {
            output: row.κατὰ_κατάστασιν(Ἔλλειψις),
            stage: sample.stage,
            lean: sample.lean,
        },
    );
    let mean = update(
        model,
        row,
        belief,
        applied_pull,
        Report {
            output: row.κατὰ_κατάστασιν(Μέσον),
            stage: sample.stage,
            lean: sample.lean,
        },
    );
    let excess = update(
        model,
        row,
        belief,
        applied_pull,
        Report {
            output: row.κατὰ_κατάστασιν(Ὑπερβολή),
            stage: sample.stage,
            lean: sample.lean,
        },
    );
    union_belief(union_belief(deficiency, mean), excess)
}

fn consume_sample(session: Session, applied_pull: Option<Ἕλξις>, sample: Sample) -> Session {
    let belief = update_sample(session.model, session.row, session.belief, applied_pull, sample);
    Session { model: session.model, row: session.row, belief }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Regulation {
    Prepare,
    Apply(Option<Ἕλξις>),
}

// Ἡ μὲν παρασκευὴ ἄνευ ἕλξεως, ἡ δὲ ἐφαρμογὴ κατὰ τὴν ἐξέτασιν.
// Τῆς δὲ ἱστορίας ἀδυνάτου οὔσης, οὐδεμία προαίρεσις δίδοται.
fn regulate(session: Session) -> Option<Regulation> {
    match query(session, None) {
        Assessment::Established => return Some(Regulation::Apply(None)),
        Assessment::InconsistentHistory => return None,
        Assessment::AdmittedRefutation(_) => {},
    }
    let toward_excess = Some(Ἕλξις::ΠρὸςὙπερβολήν);
    if let Assessment::Established = query(session, toward_excess) {
        return Some(Regulation::Apply(toward_excess));
    }
    let toward_deficiency = Some(Ἕλξις::ΠρὸςἜλλειψιν);
    if let Assessment::Established = query(session, toward_deficiency) {
        return Some(Regulation::Apply(toward_deficiency));
    }
    Some(Regulation::Prepare)
}

fn regulation_pull(choice: Regulation) -> Option<Ἕλξις> {
    match choice {
        Regulation::Prepare => None,
        Regulation::Apply(pull) => pull,
    }
}

/// Γένος τῶν τριῶν νόμων ἀγνοουμένου τοῦ ἀληθοῦς. Καθ' ἕκαστον νόμον ἓν
/// μέρος, τὸ ἀκριβὲς σύνολον τῶν (παλαιᾶς, νῦν) καταστάσεων τῶν ὑπ' ἐκείνου
/// μόνου ἐφικτῶν. Τὰ μέρη χωρὶς ἀνανεοῦνται καὶ οὐδέποτε συνάπτονται· ὁ νόμος
/// ἐν πάσῃ πορείᾳ μένει ὁ αὐτός (RQ14 §4.1, P1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Family {
    frozen: Belief,
    assimilation: Belief,
    disturbed: Belief,
}

/// Ζήτησις ἐπὶ ἀγνώστῳ νόμῳ· ἡ τριὰς δίδοται, ὁ νόμος οὔ.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Inquiry {
    row: Τριάς,
    family: Family,
}

/// Ἡ τελικὴ γλῶσσα τοῦ νόμου (RQ14 §18). Τὸ `Unresolved` οὐκ ἀποτυχίας
/// ὄνομα· ἡ διαίρεσις εἰς νικῶντα καὶ παγιδευμένον τῆς ἐχομένης πείρας.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Identification {
    Named(Model),
    Unresolved,
    InconsistentHistory,
}

fn component(family: Family, model: Model) -> Belief {
    match model {
        Model::Frozen => family.frozen,
        Model::Assimilation => family.assimilation,
        Model::Disturbed => family.disturbed,
    }
}

fn family_initial(row: Τριάς, sample: ἨθικὴΚατάστασις) -> Inquiry {
    let family = Family {
        frozen: initial(Model::Frozen, row, sample).belief,
        assimilation: initial(Model::Assimilation, row, sample).belief,
        disturbed: initial(Model::Disturbed, row, sample).belief,
    };
    Inquiry { row, family }
}

fn family_update(
    row: Τριάς,
    family: Family,
    applied_pull: Option<Ἕλξις>,
    report: Report,
) -> Family {
    Family {
        frozen: update(Model::Frozen, row, family.frozen, applied_pull, report),
        assimilation: update(
            Model::Assimilation,
            row,
            family.assimilation,
            applied_pull,
            report,
        ),
        disturbed: update(
            Model::Disturbed,
            row,
            family.disturbed,
            applied_pull,
            report,
        ),
    }
}

fn family_consume(inquiry: Inquiry, applied_pull: Option<Ἕλξις>, report: Report) -> Inquiry {
    let family = family_update(inquiry.row, inquiry.family, applied_pull, report);
    Inquiry {
        row: inquiry.row,
        family,
    }
}

fn family_update_sample(
    row: Τριάς,
    family: Family,
    applied_pull: Option<Ἕλξις>,
    sample: Sample,
) -> Family {
    Family {
        frozen: update_sample(Model::Frozen, row, family.frozen, applied_pull, sample),
        assimilation: update_sample(
            Model::Assimilation,
            row,
            family.assimilation,
            applied_pull,
            sample,
        ),
        disturbed: update_sample(
            Model::Disturbed,
            row,
            family.disturbed,
            applied_pull,
            sample,
        ),
    }
}

fn family_consume_sample(
    inquiry: Inquiry, applied_pull: Option<Ἕλξις>, sample: Sample
) -> Inquiry {
    let family = family_update_sample(inquiry.row, inquiry.family, applied_pull, sample);
    Inquiry {
        row: inquiry.row,
        family,
    }
}

fn family_nonempty(family: Family) -> bool {
    nonempty(family.frozen) || nonempty(family.assimilation) || nonempty(family.disturbed)
}

fn family_current_possible(family: Family, current: ἨθικὴΚατάστασις) -> bool {
    current_possible(family.frozen, current)
        || current_possible(family.assimilation, current)
        || current_possible(family.disturbed, current)
}

// Ὀνομάζεται ὁ νόμος οὗ μόνου τὸ μέρος οὐ κενόν.
fn identify(family: Family) -> Identification {
    let frozen = nonempty(family.frozen);
    let assimilation = nonempty(family.assimilation);
    let disturbed = nonempty(family.disturbed);
    if frozen {
        if assimilation || disturbed {
            Identification::Unresolved
        } else {
            Identification::Named(Model::Frozen)
        }
    } else if assimilation {
        if disturbed {
            Identification::Unresolved
        } else {
            Identification::Named(Model::Assimilation)
        }
    } else if disturbed {
        Identification::Named(Model::Disturbed)
    } else {
        Identification::InconsistentHistory
    }
}

// Ἡ νῦν ῥοπὴ μία ἐν πᾶσι τοῖς μέρεσιν, ἄλλως οὐδεμία (RQ14 §10.2).
fn family_current(family: Family) -> Option<ἨθικὴΚατάστασις> {
    let deficiency = family_current_possible(family, Ἔλλειψις);
    let mean = family_current_possible(family, Μέσον);
    let excess = family_current_possible(family, Ὑπερβολή);
    if deficiency {
        if mean || excess {
            None
        } else {
            Some(Ἔλλειψις)
        }
    } else if mean {
        if excess { None } else { Some(Μέσον) }
    } else if excess {
        Some(Ὑπερβολή)
    } else {
        None
    }
}

/// Ὃ ἀποφαίνεται τὸ φύλλον περὶ πάσης καταστάσεως τοῦ ἑαυτοῦ γένους· ἢ τὸν
/// νόμον ἢ τὴν νῦν ῥοπήν (RQ14 §18). Ἕτερα ταῦτα· οὐ συγχεῖται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Claim {
    Regime(Model),
    Current(ἨθικὴΚατάστασις),
}

/// Ἡ ἀγγελία ἢ πλήρης, ἔργον καὶ στάδιον καὶ ῥοπή (18), ἢ ἀφῃρημένου τοῦ
/// ἔργου, στάδιον καὶ ῥοπή (6).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Interface {
    Rich,
    Coarse,
}

/// Τὸ ζητούμενον, ἔξωθεν δοθέν· ἢ τὸν νόμον ἢ τὴν νῦν ῥοπὴν ἢ εὑρεῖν ἢ
/// βεβαιῶσαι (RQ18 §2.3). Οὐδὲν τοῦ πιστοποιητικοῦ μέρος τοῦτο αἱρεῖ.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Goal {
    IdentifyRegime,
    AssertRegime(Model),
    IdentifyLean,
    AssertLean(ἨθικὴΚατάστασις),
}

/// Τὰ περιεστῶτα τοῦ ἐλέγχου· ἡ τριάς, ἡ ἀγγελία, τὸ ζητούμενον. Ὁ καλῶν
/// δίδωσιν, οὐ τὸ πιστοποιητικόν (RQ18 §5, πρώτη ὑποχρέωσις).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Context {
    row: Τριάς,
    interface: Interface,
    goal: Goal,
}

/// Δένδρον μὲν ἑνὸς γονέως ἕκαστον τέκνον· γράφος δὲ πολλῶν, εἰ τὸ αὐτὸ
/// γένος πάντες φέρουσιν (RQ18 §8.C).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sharing {
    Tree,
    Dag,
}

/// Ἢ παῦλα ἀποφαινομένη ἢ πρᾶξις ἐπιβάλλουσα.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Stop,
    Act,
}

/// Κόμβος· τὸ εἶδος, ἡ ἐπιβολὴ τῆς πράξεως, τὸ ἀπόφασμα τῆς παύλης, τὰ τέκνα
/// κατὰ τὴν τάξιν τῆς ἀγγελίας (255 οὐδέν). Τὰ ἀργὰ κανονικά· ἡ παῦλα οὐδεμίαν
/// ἐπιβολήν, ἡ πρᾶξις τὸ `Regime(Frozen)`. Γένος οὐκ ἐπιγράφεται· ὁ ἔλεγχος
/// αὐτὸ λογίζεται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Node {
    kind: Kind,
    input: Option<Ἕλξις>,
    claim: Claim,
    children: [u8; 18],
}

/// Πιστοποιητικὸν ἄπιστον· πίναξ ἑξήκοντα τεττάρων κόμβων, οὗ οἱ πρῶτοι
/// `used` ἐνεργοί. Ἡ ῥίζα ὁ πρῶτος· ῥίζης πεδίον οὐκ ἔστιν (RQ18 §4.1, T0).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Certificate {
    nodes: [Node; 64],
    used: u8,
}

/// Τὸ τοῦ ἐλέγχου πρόχειρον· τὸ λογισθὲν γένος καὶ εἰ ἤδη ἐφικτὸς ὁ κόμβος.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Scratch {
    exact: [Family; 64],
    seen: [bool; 64],
}

/// Ἡ τοῦ ἐλέγχου κρίσις. Δεκτὸν πιστοποιητικὸν αἰτιώδης πεῖρά ἐστιν· τὸ δ'
/// ἀπορριφθὲν οὐδὲν δείκνυσιν, οὔτε ἀδύνατον οὔτε παγίδα (RQ18 §11). Οὐ
/// καύσιμον, οὐ πόνου μέτρον· πᾶς κύκλος ὑπὸ τοῦ 64 × 18 ὁρίζεται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Verdict {
    /// Δεκτόν· τὸ λογισθὲν ὕψος τῆς ῥίζης, οὐ τὸ ὑπεσχημένον.
    Accepted(u8),
    /// Οἱ ἐνεργοὶ κόμβοι οὐκ ἐν τῷ 1..=64.
    NodeCount,
    /// Τὸ ἀρχικὸν γένος κενόν· ἀσυμφωνία, οὐ νίκη.
    EmptyStart,
    /// Παῦλα ἐπιβολὴν φέρουσα· τὸ εἶδος τῷ φορτίῳ ἀντιλέγει.
    NodeTag(u8),
    /// Πρᾶξις ἀκανόνιστον ἀπόφασμα φέρουσα ἢ ἐπιβολὴν οὐκ ἐφειμένην.
    Payload(u8),
    /// Τέκνον ἔξω τῶν ἐνεργῶν· (κόμβος, θέσις).
    IndexBound(u8, u8),
    /// Κόμβος οὐδενὸς τέκνον, ἄβατος ἀπὸ τῆς ῥίζης.
    Unreached(u8),
    /// Κενὸν γένος ἐφικτοῦ κόμβου· ὑπὸ τῶν προτέρων ἐλέγχων ἀδύνατον.
    EmptyBelief(u8),
    /// Ἡ ἐπιγραφὴ ἄλλη τοῦ λογισθέντος γένους (T+).
    AnnotationMismatch(u8),
    /// Παῦλα τέκνον ἔχουσα.
    LeafChild(u8),
    /// Ἀπόφασμα ὃ τὸ ζητούμενον οὐκ ἐπιτρέπει.
    ClaimNotAllowed(u8),
    /// Τὸ ἀπόφασμα οὐκ ἀληθὲς τοῦ λογισθέντος γένους.
    TerminalClaim(u8),
    /// Τέκνον ἀγγελίας ἀδυνάτου· (κόμβος, θέσις).
    ImpossibleReport(u8, u8),
    /// Ἀγγελία δυνατὴ ἄνευ τέκνου· (κόμβος, θέσις).
    MissingReport(u8, u8),
    /// Τέκνον οὐ μεῖζον τοῦ γονέως· (κόμβος, θέσις).
    BackwardChild(u8, u8),
    /// Δένδρου κόμβος δευτέρου γονέως τυχών.
    MultipleParents(u8),
    /// Ὁδοὶ συμβάλλουσαι ἄλλα γένη φέρουσαι.
    MergeMismatch(u8),
    /// Πρᾶξις οὐδεμίαν δυνατὴν ἀγγελίαν ἔχουσα· ἐν τῷδε τῷ γένει ἀδύνατον.
    NonTotalRound(u8),
    /// Ὕψος οὐκ ἔλαττον τῶν ἐνεργῶν· ὑπὸ τῆς πρόσω τάξεως ἀδύνατον.
    HeightOverflow(u8),
}

/// Τὸ βῆμα τῶν θέσεων· ἢ κρίσις, ἢ τὸ πρόχειρον καὶ εἰ δυνατή τις ἀγγελία.
#[allow(clippy::large_enum_variant)] // Κιβωτὸς ἐν τῇ μεταφράσει οὐκ ἔστιν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Step {
    Reject(Verdict),
    Continue(Scratch, bool),
}

/// Σειρὰ τῆς παγίδος· τὸ γένος, καὶ καθ' ἑκάστην ἐπιβολὴν (μηδεμία, πρὸς
/// ἔλλειψιν, πρὸς ὑπερβολήν) ἡ μάρτυς ἀγγελία καὶ ἡ σειρὰ εἰς ἣν φέρει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct TrapRow {
    family: Family,
    cells: [(u8, u8); 3],
}

/// Παγὶς ἄπιστος· ἑξήκοντα τέτταρες σειραί, οὗ αἱ πρῶται `used` ἐνεργοί, ἡ
/// πρώτη τὸ ἀρχικὸν γένος. Κύκλοι οὐ κωλύονται (RQ18 §7).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Trap {
    rows: [TrapRow; 64],
    used: u8,
}

/// Ἡ τῆς παγίδος κρίσις. Δεκτὴ παγὶς δείκνυσιν ὅτι οὐδεμία πολιτεία τὸ
/// ζητούμενον ἐγγυᾶται· ἡ δ' ἀπορριφθεῖσα οὐδέν (RQ18 §7, N1, N2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TrapVerdict {
    /// Δεκτή.
    Accepted,
    /// Αἱ ἐνεργοὶ σειραὶ οὐκ ἐν τῷ 1..=64.
    RowCount,
    /// Ἡ πρώτη σειρὰ οὐ τὸ ἀρχικὸν γένος.
    StartMismatch,
    /// Σειρὰ κενή.
    EmptyRow(u8),
    /// Σειρὰ ἐν ᾗ τὸ ζητούμενον ἤδη τυγχάνεται.
    TerminalRow(u8),
    /// Μάρτυς ἔξω τῆς ἀγγελίας ἢ τῶν σειρῶν· (σειρά, ἐπιβολή).
    CellIndex(u8, u8),
    /// Ἡ μάρτυς ἀγγελία ἀδύνατος· (σειρά, ἐπιβολή).
    EmptySuccessor(u8, u8),
    /// Τὸ ἑπόμενον γένος ἄλλο τῆς σειρᾶς εἰς ἣν φέρει· (σειρά, ἐπιβολή).
    DestinationMismatch(u8, u8),
}

/// Ἡ τῆς πείρας στάσις πρὸς τὸ ζητούμενον (RQ18 §11). Ἐκ μὲν τοῦ γένους
/// καὶ τῶν δεκτῶν τεκμηρίων· ἀπόρριψις δ' οὐδὲν μεταβάλλει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Standing {
    /// Ὁ νόμος ἤδη ὠνόμασται.
    Named(Model),
    /// Ἡ νῦν ῥοπὴ ἤδη ὡρισμένη.
    Settled(ἨθικὴΚατάστασις),
    /// Ἄδηλον μέν, δεκτὸν δὲ πιστοποιητικὸν ἔχον· τὸ ὑπόλοιπον ὕψος.
    WinningUnresolved(u8),
    /// Δεκτὴ παγὶς τοῦτο τὸ γένος περιέχει.
    Trapped,
    /// Τὸ ἀκριβὲς γένος κενόν.
    Inconsistent,
    /// Οὐδέτερον τεκμήριον· τὸ ἐρώτημα ἄπορον μένει.
    BudgetStopped,
    /// Πιστοποιητικὸν καὶ παγὶς ἐπὶ τοῦ αὐτοῦ γένους· σφάλμα τοῦ καλοῦντος,
    /// ἐπεὶ δύο δεκτὰ ἅμα ἀδύνατα.
    Conflict,
}

fn alphabet_report(
    row: Τριάς,
    output: ἨθικὴΚατάστασις,
    stage: Stage,
    lean: ἨθικὴΚατάστασις,
) -> Report {
    Report {
        output: row.κατὰ_κατάστασιν(output),
        stage,
        lean,
    }
}

// Ἡ τάξις· ἔργον (ἔλλειψις, μέσον, ὑπερβολή), εἶτα στάδιον (νῦν, πρότερον),
// εἶτα ῥοπή. Τὸ ἔργον ἐκ τῆς ἑαυτοῦ καταστάσεως ἀναγινώσκεται.
fn report_index(report: Report) -> usize {
    match report.output.κατάστασις() {
        Ἔλλειψις => match report.stage {
            Stage::Now => match report.lean {
                Ἔλλειψις => 0,
                Μέσον => 1,
                Ὑπερβολή => 2,
            },
            Stage::OneBack => match report.lean {
                Ἔλλειψις => 3,
                Μέσον => 4,
                Ὑπερβολή => 5,
            },
        },
        Μέσον => match report.stage {
            Stage::Now => match report.lean {
                Ἔλλειψις => 6,
                Μέσον => 7,
                Ὑπερβολή => 8,
            },
            Stage::OneBack => match report.lean {
                Ἔλλειψις => 9,
                Μέσον => 10,
                Ὑπερβολή => 11,
            },
        },
        Ὑπερβολή => match report.stage {
            Stage::Now => match report.lean {
                Ἔλλειψις => 12,
                Μέσον => 13,
                Ὑπερβολή => 14,
            },
            Stage::OneBack => match report.lean {
                Ἔλλειψις => 15,
                Μέσον => 16,
                Ὑπερβολή => 17,
            },
        },
    }
}

fn report_at(row: Τριάς, index: usize) -> Option<Report> {
    match index {
        0 => Some(alphabet_report(row, Ἔλλειψις, Stage::Now, Ἔλλειψις)),
        1 => Some(alphabet_report(row, Ἔλλειψις, Stage::Now, Μέσον)),
        2 => Some(alphabet_report(row, Ἔλλειψις, Stage::Now, Ὑπερβολή)),
        3 => Some(alphabet_report(row, Ἔλλειψις, Stage::OneBack, Ἔλλειψις)),
        4 => Some(alphabet_report(row, Ἔλλειψις, Stage::OneBack, Μέσον)),
        5 => Some(alphabet_report(row, Ἔλλειψις, Stage::OneBack, Ὑπερβολή)),
        6 => Some(alphabet_report(row, Μέσον, Stage::Now, Ἔλλειψις)),
        7 => Some(alphabet_report(row, Μέσον, Stage::Now, Μέσον)),
        8 => Some(alphabet_report(row, Μέσον, Stage::Now, Ὑπερβολή)),
        9 => Some(alphabet_report(row, Μέσον, Stage::OneBack, Ἔλλειψις)),
        10 => Some(alphabet_report(row, Μέσον, Stage::OneBack, Μέσον)),
        11 => Some(alphabet_report(row, Μέσον, Stage::OneBack, Ὑπερβολή)),
        12 => Some(alphabet_report(row, Ὑπερβολή, Stage::Now, Ἔλλειψις)),
        13 => Some(alphabet_report(row, Ὑπερβολή, Stage::Now, Μέσον)),
        14 => Some(alphabet_report(row, Ὑπερβολή, Stage::Now, Ὑπερβολή)),
        15 => Some(alphabet_report(row, Ὑπερβολή, Stage::OneBack, Ἔλλειψις)),
        16 => Some(alphabet_report(row, Ὑπερβολή, Stage::OneBack, Μέσον)),
        17 => Some(alphabet_report(row, Ὑπερβολή, Stage::OneBack, Ὑπερβολή)),
        _ => None,
    }
}

fn sample_index(sample: Sample) -> usize {
    match sample.stage {
        Stage::Now => match sample.lean {
            Ἔλλειψις => 0,
            Μέσον => 1,
            Ὑπερβολή => 2,
        },
        Stage::OneBack => match sample.lean {
            Ἔλλειψις => 3,
            Μέσον => 4,
            Ὑπερβολή => 5,
        },
    }
}

fn sample_at(index: usize) -> Option<Sample> {
    match index {
        0 => Some(Sample {
            stage: Stage::Now,
            lean: Ἔλλειψις,
        }),
        1 => Some(Sample {
            stage: Stage::Now,
            lean: Μέσον,
        }),
        2 => Some(Sample {
            stage: Stage::Now,
            lean: Ὑπερβολή,
        }),
        3 => Some(Sample {
            stage: Stage::OneBack,
            lean: Ἔλλειψις,
        }),
        4 => Some(Sample {
            stage: Stage::OneBack,
            lean: Μέσον,
        }),
        5 => Some(Sample {
            stage: Stage::OneBack,
            lean: Ὑπερβολή,
        }),
        _ => None,
    }
}

fn same_model(left: Model, right: Model) -> bool {
    match left {
        Model::Frozen => match right {
            Model::Frozen => true,
            Model::Assimilation | Model::Disturbed => false,
        },
        Model::Assimilation => match right {
            Model::Assimilation => true,
            Model::Frozen | Model::Disturbed => false,
        },
        Model::Disturbed => match right {
            Model::Disturbed => true,
            Model::Frozen | Model::Assimilation => false,
        },
    }
}

// Τὸ ἀπόφασμα ἀληθὲς πάσης καταστάσεως τοῦ γένους· ὁ νόμος μόνος οἰκῶν, ἢ
// ἡ νῦν ῥοπὴ μία ἐν πᾶσι τοῖς μέρεσιν.
fn claim_holds(claim: Claim, family: Family) -> bool {
    match claim {
        Claim::Regime(model) => match identify(family) {
            Identification::Named(named) => same_model(named, model),
            Identification::Unresolved | Identification::InconsistentHistory => false,
        },
        Claim::Current(lean) => match family_current(family) {
            Some(current) => current == lean,
            None => false,
        },
    }
}

fn same_set(left: LeanSet, right: LeanSet) -> bool {
    left.deficiency == right.deficiency && left.mean == right.mean && left.excess == right.excess
}

fn same_belief(left: Belief, right: Belief) -> bool {
    same_set(left.old_deficiency, right.old_deficiency)
        && same_set(left.old_mean, right.old_mean)
        && same_set(left.old_excess, right.old_excess)
}

fn same_family(left: Family, right: Family) -> bool {
    same_belief(left.frozen, right.frozen)
        && same_belief(left.assimilation, right.assimilation)
        && same_belief(left.disturbed, right.disturbed)
}

// Τὸ ἑπόμενον γένος τῆς θέσεως, εἴπερ οὐ κενόν· ἔξω τοῦ ἀλφαβήτου οὐδέν.
// Ἄνευ τοῦ `?`· ὁ γὰρ `Try` τρόπος εἰς τὴν μετάφρασιν οὐκ εἰσάγεται.
#[allow(clippy::question_mark)]
fn successor_at(
    row: Τριάς,
    interface: Interface,
    family: Family,
    applied_pull: Option<Ἕλξις>,
    position: u8,
) -> Option<Family> {
    let next = match interface {
        Interface::Rich => match report_at(row, position as usize) {
            Some(report) => family_update(row, family, applied_pull, report),
            None => return None,
        },
        Interface::Coarse => match sample_at(position as usize) {
            Some(sample) => family_update_sample(row, family, applied_pull, sample),
            None => return None,
        },
    };
    if family_nonempty(next) {
        Some(next)
    } else {
        None
    }
}

// Ὃ τὸ ζητούμενον ἐπιτρέπει ἀποφαίνεσθαι· τὸ εὑρεῖν πᾶν ἀπόφασμα τοῦ ἑαυτοῦ
// εἴδους, τὸ βεβαιῶσαι μόνον τὸ ὡρισμένον.
fn claim_allowed(goal: Goal, claim: Claim) -> bool {
    match goal {
        Goal::IdentifyRegime => match claim {
            Claim::Regime(_) => true,
            Claim::Current(_) => false,
        },
        Goal::AssertRegime(model) => match claim {
            Claim::Regime(named) => same_model(named, model),
            Claim::Current(_) => false,
        },
        Goal::IdentifyLean => match claim {
            Claim::Regime(_) => false,
            Claim::Current(_) => true,
        },
        Goal::AssertLean(lean) => match claim {
            Claim::Regime(_) => false,
            Claim::Current(current) => current == lean,
        },
    }
}

// Τὸ τέλος· ἀπόφασμα ἐπιτρεπόμενον καὶ ἀληθὲς τοῦ γένους (RQ18 §6.1, Term).
fn terminal(goal: Goal, claim: Claim, family: Family) -> bool {
    claim_allowed(goal, claim) && claim_holds(claim, family)
}

// Τὸ ἀπόφασμα ὃ τὸ ζητούμενον τοῦ γένους δέχεται, εἴπερ τι· μόνον γὰρ τὸ
// ὀνομαζόμενον ἢ τὸ κοινὸν ἀληθὲς δύναται εἶναι. Ὁ πλήρης τοῦ τέλους ἔλεγχος.
// Ἄνευ τοῦ `?`, ὡς ἐν τῷ `successor_at`.
#[allow(clippy::question_mark)]
fn reached(goal: Goal, family: Family) -> Option<Claim> {
    let claim = match goal {
        Goal::IdentifyRegime | Goal::AssertRegime(_) => match identify(family) {
            Identification::Named(model) => Claim::Regime(model),
            Identification::Unresolved | Identification::InconsistentHistory => return None,
        },
        Goal::IdentifyLean | Goal::AssertLean(_) => match family_current(family) {
            Some(lean) => Claim::Current(lean),
            None => return None,
        },
    };
    if terminal(goal, claim, family) {
        Some(claim)
    } else {
        None
    }
}

// Πᾶσα ἐπιβολὴ ἐνταῦθα ἐφεῖται· ὁ ἔλεγχος μένει τῷ μέλλοντι νόμῳ τῆς ἐξουσίας.
fn permitted(_ctx: Context, _family: Family, _input: Option<Ἕλξις>) -> bool {
    true
}

// Αἱ θέσεις τῆς ἀγγελίας· ὀκτωκαίδεκα ἢ ἕξ.
fn width(interface: Interface) -> u8 {
    match interface {
        Interface::Rich => 18,
        Interface::Coarse => 6,
    }
}

fn canonical_claim(claim: Claim) -> bool {
    match claim {
        Claim::Regime(model) => match model {
            Model::Frozen => true,
            Model::Assimilation | Model::Disturbed => false,
        },
        Claim::Current(_) => false,
    }
}

// Ἡ πρώτη θέσις ἧς τὸ τέκνον οὔτε 255 οὔτε ἐνεργόν.
fn slots_bounded(children: [u8; 18], used: u8, slot: u8) -> Option<u8> {
    if slot >= 18 {
        return None;
    }
    let child = children[slot as usize];
    if child != 255 && child >= used {
        return Some(slot);
    }
    slots_bounded(children, used, slot + 1)
}

// Ἡ μορφὴ πάντων τῶν ἐνεργῶν πρὸ πάσης ἀναγνώσεως· εἶδος, φορτίον, δείκτης.
fn validate(cert: &Certificate, index: u8) -> Option<Verdict> {
    if index >= cert.used {
        return None;
    }
    let node = cert.nodes[index as usize];
    match node.kind {
        Kind::Stop => {
            if let Some(_pull) = node.input {
                return Some(Verdict::NodeTag(index));
            }
        }
        Kind::Act => {
            if !canonical_claim(node.claim) {
                return Some(Verdict::Payload(index));
            }
        }
    }
    match slots_bounded(node.children, cert.used, 0) {
        Some(slot) => Some(Verdict::IndexBound(index, slot)),
        None => validate(cert, index + 1),
    }
}

fn all_absent(children: [u8; 18], slot: u8) -> bool {
    if slot >= 18 {
        return true;
    }
    if children[slot as usize] != 255 {
        return false;
    }
    all_absent(children, slot + 1)
}

// Καθ' ἑκάστην θέσιν τὸ ἀκριβὲς ἑπόμενον· κενῷ μὲν οὐδὲν τέκνον, οὐ κενῷ δὲ
// τέκνον μεῖζον τοῦ γονέως. Τὸ πρῶτον ἐφικτὸν δέχεται τὸ γένος· τὸ δεύτερον ἐν
// μὲν δένδρῳ ἀπορρίπτεται, ἐν δὲ γράφῳ τῷ αὐτῷ γένει συμφωνεῖν δεῖ.
fn branch(
    ctx: Context,
    sharing: Sharing,
    index: u8,
    family: Family,
    node: Node,
    slot: u8,
    scratch: Scratch,
) -> Step {
    if slot >= 18 {
        return Step::Continue(scratch, false);
    }
    let child = node.children[slot as usize];
    let (scratch, here) = match successor_at(ctx.row, ctx.interface, family, node.input, slot) {
        None => {
            if child != 255 {
                return Step::Reject(Verdict::ImpossibleReport(index, slot));
            }
            (scratch, false)
        }
        Some(next) => {
            if child == 255 {
                return Step::Reject(Verdict::MissingReport(index, slot));
            }
            if child <= index {
                return Step::Reject(Verdict::BackwardChild(index, slot));
            }
            if scratch.seen[child as usize] {
                match sharing {
                    Sharing::Tree => return Step::Reject(Verdict::MultipleParents(child)),
                    Sharing::Dag => {
                        if !same_family(scratch.exact[child as usize], next) {
                            return Step::Reject(Verdict::MergeMismatch(child));
                        }
                    }
                }
                (scratch, true)
            } else {
                let mut written = scratch;
                written.exact[child as usize] = next;
                written.seen[child as usize] = true;
                (written, true)
            }
        }
    };
    match branch(ctx, sharing, index, family, node, slot + 1, scratch) {
        Step::Reject(verdict) => Step::Reject(verdict),
        Step::Continue(scratch, rest) => Step::Continue(scratch, here || rest),
    }
}

// Ἡ πρόσω διαδρομή· ἕκαστος κόμβος κατὰ τάξιν, ἤδη ἐφικτὸς καὶ οὐ κενός.
fn forward(
    cert: &Certificate,
    annotations: Option<&[Family; 64]>,
    ctx: Context,
    sharing: Sharing,
    index: u8,
    scratch: Scratch,
) -> Option<Verdict> {
    if index >= cert.used {
        return None;
    }
    if !scratch.seen[index as usize] {
        return Some(Verdict::Unreached(index));
    }
    let family = scratch.exact[index as usize];
    if !family_nonempty(family) {
        return Some(Verdict::EmptyBelief(index));
    }
    if let Some(table) = annotations
        && !same_family(table[index as usize], family)
    {
        return Some(Verdict::AnnotationMismatch(index));
    }
    let node = cert.nodes[index as usize];
    match node.kind {
        Kind::Stop => {
            if !all_absent(node.children, 0) {
                return Some(Verdict::LeafChild(index));
            }
            if !claim_allowed(ctx.goal, node.claim) {
                return Some(Verdict::ClaimNotAllowed(index));
            }
            if !terminal(ctx.goal, node.claim, family) {
                return Some(Verdict::TerminalClaim(index));
            }
            forward(cert, annotations, ctx, sharing, index + 1, scratch)
        }
        Kind::Act => {
            if !permitted(ctx, family, node.input) {
                return Some(Verdict::Payload(index));
            }
            match branch(ctx, sharing, index, family, node, 0, scratch) {
                Step::Reject(verdict) => Some(verdict),
                Step::Continue(scratch, possible) => {
                    if possible {
                        forward(cert, annotations, ctx, sharing, index + 1, scratch)
                    } else {
                        Some(Verdict::NonTotalRound(index))
                    }
                }
            }
        }
    }
}

// Τὸ μέγιστον ὕψος τῶν τέκνων.
fn highest(children: [u8; 18], height: [u8; 64], slot: u8, best: u8) -> u8 {
    if slot >= 18 {
        return best;
    }
    let child = children[slot as usize];
    let best = if child != 255 && height[child as usize] > best {
        height[child as usize]
    } else {
        best
    };
    highest(children, height, slot + 1, best)
}

// Ἡ ὀπίσω διαδρομή· παῦλα μὲν μηδέν, πρᾶξις δὲ ἓν πλέον τοῦ μεγίστου τέκνου.
fn backward(cert: &Certificate, remaining: u8, height: [u8; 64]) -> Verdict {
    if remaining == 0 {
        return Verdict::Accepted(height[0]);
    }
    let index = remaining - 1;
    let node = cert.nodes[index as usize];
    let mut height = height;
    match node.kind {
        Kind::Stop => height[index as usize] = 0,
        Kind::Act => {
            let best = highest(node.children, height, 0, 0);
            if best >= cert.used - 1 {
                return Verdict::HeightOverflow(index);
            }
            height[index as usize] = best + 1;
        }
    }
    backward(cert, index, height)
}

// Αἱ δεκαπέντε ὑποχρεώσεις κατὰ τάξιν (RQ18 §5)· ὁ T+ ἐπιγραφὰς προσελέγχει.
fn check(
    cert: &Certificate,
    annotations: Option<&[Family; 64]>,
    ctx: Context,
    sharing: Sharing,
    start: Family,
) -> Verdict {
    if cert.used == 0 || cert.used > 64 {
        return Verdict::NodeCount;
    }
    if let Some(verdict) = validate(cert, 0) {
        return verdict;
    }
    if !family_nonempty(start) {
        return Verdict::EmptyStart;
    }
    let mut seen = [false; 64];
    seen[0] = true;
    let scratch = Scratch {
        exact: [start; 64],
        seen,
    };
    match forward(cert, annotations, ctx, sharing, 0, scratch) {
        Some(verdict) => verdict,
        None => backward(cert, cert.used, [0; 64]),
    }
}

// Ἡ θετικὴ εἴσοδος· τὸ ζητούμενον καὶ ἡ ἀρχὴ ἔξωθεν.
fn check_positive(cert: &Certificate, ctx: Context, sharing: Sharing, start: Family) -> Verdict {
    check(cert, None, ctx, sharing, start)
}

// Ὁ T+· ἑκάστη ἐπιγραφὴ τῷ λογισθέντι γένει ἴση ἔστω.
fn check_annotated(
    cert: &Certificate,
    annotations: &[Family; 64],
    ctx: Context,
    sharing: Sharing,
    start: Family,
) -> Verdict {
    check(cert, Some(annotations), ctx, sharing, start)
}

// Μία μάρτυς ἀγγελία· ἐντὸς ὁρίων, δυνατή, εἰς σειρὰν τὸ αὐτὸ γένος φέρουσαν.
fn trap_cell(
    trap: &Trap,
    ctx: Context,
    index: u8,
    family: Family,
    input: Option<Ἕλξις>,
    cell: (u8, u8),
    position: u8,
) -> Option<TrapVerdict> {
    if !permitted(ctx, family, input) {
        return None;
    }
    let (report, destination) = cell;
    if report >= width(ctx.interface) || destination >= trap.used {
        return Some(TrapVerdict::CellIndex(index, position));
    }
    match successor_at(ctx.row, ctx.interface, family, input, report) {
        None => Some(TrapVerdict::EmptySuccessor(index, position)),
        Some(next) => {
            if same_family(next, trap.rows[destination as usize].family) {
                None
            } else {
                Some(TrapVerdict::DestinationMismatch(index, position))
            }
        }
    }
}

// Ἑκάστη σειρὰ οὐ κενή, ἀτελής, καὶ καθ' ἑκάστην ἐπιβολὴν μάρτυρα ἔχουσα.
fn trap_rows(trap: &Trap, ctx: Context, index: u8) -> TrapVerdict {
    if index >= trap.used {
        return TrapVerdict::Accepted;
    }
    let row = trap.rows[index as usize];
    if !family_nonempty(row.family) {
        return TrapVerdict::EmptyRow(index);
    }
    if let Some(_claim) = reached(ctx.goal, row.family) {
        return TrapVerdict::TerminalRow(index);
    }
    if let Some(verdict) = trap_cell(trap, ctx, index, row.family, None, row.cells[0], 0) {
        return verdict;
    }
    let deficiency = Some(Ἕλξις::ΠρὸςἜλλειψιν);
    if let Some(verdict) = trap_cell(trap, ctx, index, row.family, deficiency, row.cells[1], 1) {
        return verdict;
    }
    let excess = Some(Ἕλξις::ΠρὸςὙπερβολήν);
    if let Some(verdict) = trap_cell(trap, ctx, index, row.family, excess, row.cells[2], 2) {
        return verdict;
    }
    trap_rows(trap, ctx, index + 1)
}

// Ἡ ἀποφατικὴ εἴσοδος, χωρὶς τῆς θετικῆς· οὐ γὰρ ἡ αὐτὴ ἡ τάξις τῶν ποσοδεικτῶν.
fn check_trap(trap: &Trap, ctx: Context, start: Family) -> TrapVerdict {
    if trap.used == 0 || trap.used > 64 {
        return TrapVerdict::RowCount;
    }
    if !same_family(trap.rows[0].family, start) {
        return TrapVerdict::StartMismatch;
    }
    trap_rows(trap, ctx, 0)
}

// Ἡ στάσις· κενὸν μὲν ἀσύμφωνον, τέλος δὲ ὠνομασμένον, εἶτα τὰ δεκτὰ τεκμήρια.
fn standing(ctx: Context, family: Family, positive: Option<u8>, trapped: bool) -> Standing {
    if !family_nonempty(family) {
        return Standing::Inconsistent;
    }
    match reached(ctx.goal, family) {
        Some(Claim::Regime(model)) => return Standing::Named(model),
        Some(Claim::Current(lean)) => return Standing::Settled(lean),
        None => {}
    }
    match positive {
        Some(height) => {
            if trapped {
                Standing::Conflict
            } else {
                Standing::WinningUnresolved(height)
            }
        }
        None => {
            if trapped {
                Standing::Trapped
            } else {
                Standing::BudgetStopped
            }
        }
    }
}
