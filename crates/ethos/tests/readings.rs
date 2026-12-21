//! Ἴδιαι πεῖραι περὶ τὴν τῶν Ἠθικῶν ἀνάγνωσιν.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Scope {
    deed: u8,
    subject: u8,
    other: u8,
    occasion: u8,
    described: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    DeclarationMade,
    DefeasibleSupport,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Polarity {
    Affirmative,
    Contrary,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Proposition {
    LikeClaim,
    CredibleAppearance,
    CorrectInCase,
    EquitableAssessor,
    SharedInquiry,
    CoPresence,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FactReport {
    scope: Scope,
    proposition: Proposition,
    role: Role,
    polarity: Polarity,
    witness: u8,
    stated: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Evidence {
    support: bool,
    contrary: bool,
}

fn same_scope(left: Scope, right: Scope) -> bool {
    left.deed == right.deed
        && left.subject == right.subject
        && left.other == right.other
        && left.occasion == right.occasion
        && left.described == right.described
}

fn same_proposition(left: Proposition, right: Proposition) -> bool {
    match left {
        Proposition::LikeClaim => matches!(right, Proposition::LikeClaim),
        Proposition::CredibleAppearance => matches!(right, Proposition::CredibleAppearance),
        Proposition::CorrectInCase => matches!(right, Proposition::CorrectInCase),
        Proposition::EquitableAssessor => matches!(right, Proposition::EquitableAssessor),
        Proposition::SharedInquiry => matches!(right, Proposition::SharedInquiry),
        Proposition::CoPresence => matches!(right, Proposition::CoPresence),
    }
}

fn fact_evidence(scope: Scope, proposition: Proposition, report: FactReport) -> Evidence {
    let relevant = same_scope(scope, report.scope)
        && same_proposition(proposition, report.proposition)
        && matches!(report.role, Role::DefeasibleSupport);
    match report.polarity {
        Polarity::Affirmative => Evidence {
            support: relevant,
            contrary: false,
        },
        Polarity::Contrary => Evidence {
            support: false,
            contrary: relevant,
        },
    }
}

fn merge_evidence(left: Evidence, right: Evidence) -> Evidence {
    Evidence {
        support: left.support || right.support,
        contrary: left.contrary || right.contrary,
    }
}

fn conjunct(left: Evidence, right: Evidence) -> Evidence {
    Evidence {
        support: left.support && right.support,
        contrary: left.contrary || right.contrary,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Avowal {
    DoingFine,
    ShamefulOmission,
    PublicReproach,
    ThreatenedPenalty,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CourageReading {
    SeparateGrounds,
    SingleNobleEnd,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Gloss {
    DoingFine,
    ShamefulOmission,
    NobleEnd,
    PublicReproach,
    ThreatenedPenalty,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AvowalReport {
    scope: Scope,
    avowal: Avowal,
    wording: u8,
    witness: u8,
    stated: u8,
    role: Role,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CourageAssessment {
    source: AvowalReport,
    gloss: Gloss,
}

/// «ὅτι καλὸν ἢ ὅτι αἰσχρὸν τὸ μή» (Γ.9 1117b7-9).
/// «καλοῦ δὴ ἕνεκα» (Γ.7 1115b22-24).
fn gloss(reading: CourageReading, avowal: Avowal) -> Gloss {
    match avowal {
        Avowal::DoingFine => match reading {
            CourageReading::SeparateGrounds => Gloss::DoingFine,
            CourageReading::SingleNobleEnd => Gloss::NobleEnd,
        },
        Avowal::ShamefulOmission => match reading {
            CourageReading::SeparateGrounds => Gloss::ShamefulOmission,
            CourageReading::SingleNobleEnd => Gloss::NobleEnd,
        },
        Avowal::PublicReproach => Gloss::PublicReproach,
        Avowal::ThreatenedPenalty => Gloss::ThreatenedPenalty,
    }
}

fn assess_courage(
    scope: Scope,
    reading: CourageReading,
    report: AvowalReport,
) -> Option<CourageAssessment> {
    if same_scope(scope, report.scope) && matches!(report.role, Role::DeclarationMade) {
        Some(CourageAssessment {
            source: report,
            gloss: gloss(reading, report.avowal),
        })
    } else {
        None
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RequitalReading {
    ApparentJustification,
    ExcuseOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RefusalAssessment {
    ApparentJustification(Evidence),
    Excuse(Evidence),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RequitalAssessment {
    like_claim: Evidence,
    refusal: RefusalAssessment,
}

/// «οὐκ ἴσον τὸ ἀξίωμα» (Ι.2 1165a10-13).
/// «οὐκ ἂν δόξαιεν ἄτοπα ποιεῖν» (Ι.2 1165a10-13).
fn assess_requital(
    reading: RequitalReading,
    like_claim: Evidence,
    appearance: Evidence,
) -> RequitalAssessment {
    let refusal = match reading {
        RequitalReading::ApparentJustification => {
            RefusalAssessment::ApparentJustification(appearance)
        }
        RequitalReading::ExcuseOnly => RefusalAssessment::Excuse(appearance),
    };
    RequitalAssessment {
        like_claim,
        refusal,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EquityReading {
    JudgedObject,
    JudgingPerson,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct EquityAssessment {
    correctness: Evidence,
    standing: Evidence,
    gnome: Evidence,
}

/// «ἡ τοῦ ἐπιεικοῦς ἐστὶ κρίσις ὀρθή» (Ζ.11 1143a19-24).
fn assess_equity(
    reading: EquityReading,
    correctness: Evidence,
    standing: Evidence,
) -> EquityAssessment {
    let gnome = match reading {
        EquityReading::JudgedObject => correctness,
        EquityReading::JudgingPerson => conjunct(correctness, standing),
    };
    EquityAssessment {
        correctness,
        standing,
        gnome,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SharedLifeReading {
    SharingExplains,
    RequiresPresence,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SharedLifeAssessment {
    inquiry: Evidence,
    presence: Evidence,
    shared_life: Evidence,
}

/// «ἐν τῷ συζῆν καὶ κοινωνεῖν λόγων καὶ διανοίας» (Ι.9 1170b10-14).
fn assess_shared_life(
    reading: SharedLifeReading,
    inquiry: Evidence,
    presence: Evidence,
) -> SharedLifeAssessment {
    let shared_life = match reading {
        SharedLifeReading::SharingExplains => inquiry,
        SharedLifeReading::RequiresPresence => conjunct(inquiry, presence),
    };
    SharedLifeAssessment {
        inquiry,
        presence,
        shared_life,
    }
}

#[cfg(test)]
#[path = "readings/controls.rs"]
mod controls;

/// Ἓν πεπερασμένον πλῆθος ὑπόκειται πᾶσι τοῖς συνόλοις.
/// «παχυλῶς καὶ τύπῳ τἀληθὲς ἐνδείκνυσθαι» (Α.3 1094b19-22).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MarginalCounts {
    population: u32,
    a: u32,
    b: u32,
    c: u32,
    ab: u32,
    bc: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct OverlapInterval {
    lower: u32,
    upper: u32,
}

#[allow(
    clippy::implicit_saturating_sub,
    reason = "ῥητὴ σύγκρισις πρὸ τῆς ἀφαιρέσεως"
)]
fn cohort_overlap(population: u32, a: u32, c: u32) -> Option<OverlapInterval> {
    if a > population || c > population {
        return None;
    }
    let outside_c = population - c;
    let lower = if a > outside_c { a - outside_c } else { 0 };
    let upper = if a < c { a } else { c };
    Some(OverlapInterval { lower, upper })
}

#[allow(clippy::manual_map, reason = "ῥητὰ σκέλη ἐν τῇ ἐξαγωγῇ")]
fn attainable_overlap(counts: MarginalCounts) -> Option<OverlapInterval> {
    if counts.b > counts.population || counts.ab > counts.a || counts.bc > counts.c {
        return None;
    }
    let outside_population = counts.population - counts.b;
    let outside_a = counts.a - counts.ab;
    let outside_c = counts.c - counts.bc;

    match cohort_overlap(counts.b, counts.ab, counts.bc) {
        Some(inside) => match cohort_overlap(outside_population, outside_a, outside_c) {
            Some(outside) => Some(OverlapInterval {
                lower: inside.lower + outside.lower,
                upper: inside.upper + outside.upper,
            }),
            None => None,
        },
        None => None,
    }
}

#[cfg(test)]
#[path = "readings/cohorts.rs"]
mod cohorts;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Display {
    First,
    Second,
    Third,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Occasion {
    First,
    Second,
    Third,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FitJudgment {
    accepts: bool,
    rejects: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct OccasionJudgments {
    first: FitJudgment,
    second: FitJudgment,
    third: FitJudgment,
}

/// Αἱ κρίσεις κατὰ καιρὸν δεδομέναι.
/// «οὗ μὲν δεῖ πολλὰ ἀναλῶσαι, ὀλίγα δαπανῶν, οὗ δʼ ὀλίγα, πολλά» (Δ.2 1123a20-27).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DisplayJudgments {
    first: OccasionJudgments,
    second: OccasionJudgments,
    third: OccasionJudgments,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DisplayRanks {
    first: u8,
    second: u8,
    third: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct OccasionThresholds {
    first: u8,
    second: u8,
    third: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DisplayCycle {
    Loop {
        display: Display,
        occasion: Occasion,
    },
    Pair {
        first: Display,
        second: Display,
        forward: Occasion,
        back: Occasion,
    },
    Triple {
        first: Display,
        second: Display,
        third: Display,
        first_occasion: Occasion,
        second_occasion: Occasion,
        third_occasion: Occasion,
    },
}

fn display_row(judgments: DisplayJudgments, occasion: Occasion) -> OccasionJudgments {
    match occasion {
        Occasion::First => judgments.first,
        Occasion::Second => judgments.second,
        Occasion::Third => judgments.third,
    }
}

fn display_cell(row: OccasionJudgments, display: Display) -> FitJudgment {
    match display {
        Display::First => row.first,
        Display::Second => row.second,
        Display::Third => row.third,
    }
}

fn display_edge(
    judgments: DisplayJudgments,
    from: Display,
    to: Display,
    occasion: Occasion,
) -> bool {
    let row = display_row(judgments, occasion);
    display_cell(row, from).rejects && display_cell(row, to).accepts
}

fn display_cell_fits(judgment: FitJudgment, rank: u8, threshold: u8) -> bool {
    if rank < threshold {
        !judgment.accepts
    } else {
        !judgment.rejects
    }
}

fn display_row_fits(row: OccasionJudgments, ranks: DisplayRanks, threshold: u8) -> bool {
    display_cell_fits(row.first, ranks.first, threshold)
        && display_cell_fits(row.second, ranks.second, threshold)
        && display_cell_fits(row.third, ranks.third, threshold)
}

/// Ἡ αὐτὴ τάξις, ἕτερον δὲ ὅριον καθʼ ἕκαστον καιρόν.
fn display_ranking_fits(
    judgments: DisplayJudgments,
    ranks: DisplayRanks,
    thresholds: OccasionThresholds,
) -> bool {
    display_row_fits(judgments.first, ranks, thresholds.first)
        && display_row_fits(judgments.second, ranks, thresholds.second)
        && display_row_fits(judgments.third, ranks, thresholds.third)
}

fn display_cycle_valid(judgments: DisplayJudgments, cycle: DisplayCycle) -> bool {
    match cycle {
        DisplayCycle::Loop { display, occasion } => {
            display_edge(judgments, display, display, occasion)
        }
        DisplayCycle::Pair {
            first,
            second,
            forward,
            back,
        } => {
            display_edge(judgments, first, second, forward)
                && display_edge(judgments, second, first, back)
        }
        DisplayCycle::Triple {
            first,
            second,
            third,
            first_occasion,
            second_occasion,
            third_occasion,
        } => {
            display_edge(judgments, first, second, first_occasion)
                && display_edge(judgments, second, third, second_occasion)
                && display_edge(judgments, third, first, third_occasion)
        }
    }
}

#[cfg(test)]
#[path = "readings/displays.rs"]
mod displays;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HonourBenchmark {
    Most,
    Fitting,
}

/// Τὰ δύο μέτρα καὶ τὸ ποσὸν δεδομένα.
/// «τὸ μᾶλλον ἢ οἱ πολλοί» (Δ.4 1125b14-17).
/// «τὸ μᾶλλον ἢ δεῖ» (Δ.4 1125b14-17).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct HonourBenchmarks {
    most: u32,
    fitting: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct HonourComparison {
    amount: u32,
    benchmark: HonourBenchmark,
}

fn honour_exceeds(benchmarks: HonourBenchmarks, comparison: HonourComparison) -> bool {
    let cutoff = match comparison.benchmark {
        HonourBenchmark::Most => benchmarks.most,
        HonourBenchmark::Fitting => benchmarks.fitting,
    };
    comparison.amount > cutoff
}

fn honour_benchmarks_agree(benchmarks: HonourBenchmarks, amount: u32) -> bool {
    honour_exceeds(
        benchmarks,
        HonourComparison {
            amount,
            benchmark: HonourBenchmark::Most,
        },
    ) == honour_exceeds(
        benchmarks,
        HonourComparison {
            amount,
            benchmark: HonourBenchmark::Fitting,
        },
    )
}

fn honour_erasure_conflicts(
    benchmarks: HonourBenchmarks,
    left: HonourComparison,
    right: HonourComparison,
) -> bool {
    left.amount == right.amount
        && honour_exceeds(benchmarks, left) != honour_exceeds(benchmarks, right)
}

#[cfg(test)]
#[path = "readings/benchmarks.rs"]
mod benchmarks;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct QuotaShare {
    weight: u16,
    awards: u16,
}

/// Τὰ βάρη δεδομένα, τὰ δὲ μερίδια ἀδιαίρετα.
/// «ἔστιν ἄρα τὸ δίκαιον ἀνάλογόν τι» (Ε.3 1131a24-31).
/// «ἡ γὰρ ἀναλογία ἰσότης ἐστὶ λόγων» (Ε.3 1131a24-31).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct QuotaAllocation {
    first: QuotaShare,
    second: QuotaShare,
    third: QuotaShare,
    fourth: QuotaShare,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct QuotaTotals {
    weight: u32,
    awards: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum QuotaRecipient {
    First,
    Second,
    Third,
    Fourth,
}

fn quota_share(allocation: QuotaAllocation, recipient: QuotaRecipient) -> QuotaShare {
    match recipient {
        QuotaRecipient::First => allocation.first,
        QuotaRecipient::Second => allocation.second,
        QuotaRecipient::Third => allocation.third,
        QuotaRecipient::Fourth => allocation.fourth,
    }
}

#[allow(clippy::cast_lossless, reason = "ῥητὴ μεταβολὴ μεγέθους ἐν τῇ ἐξαγωγῇ")]
fn quota_totals(allocation: QuotaAllocation, next_award: bool) -> QuotaTotals {
    let increment = if next_award { 1 } else { 0 };
    QuotaTotals {
        weight: allocation.first.weight as u32
            + allocation.second.weight as u32
            + allocation.third.weight as u32
            + allocation.fourth.weight as u32,
        awards: allocation.first.awards as u32
            + allocation.second.awards as u32
            + allocation.third.awards as u32
            + allocation.fourth.awards as u32
            + increment,
    }
}

fn quota_same_recipient(left: QuotaRecipient, right: QuotaRecipient) -> bool {
    match left {
        QuotaRecipient::First => matches!(right, QuotaRecipient::First),
        QuotaRecipient::Second => matches!(right, QuotaRecipient::Second),
        QuotaRecipient::Third => matches!(right, QuotaRecipient::Third),
        QuotaRecipient::Fourth => matches!(right, QuotaRecipient::Fourth),
    }
}

#[allow(clippy::cast_lossless, reason = "ῥητὴ μεταβολὴ μεγέθους ἐν τῇ ἐξαγωγῇ")]
fn quota_share_fits(share: QuotaShare, totals: QuotaTotals, receives_award: bool) -> bool {
    let increment = if receives_award { 1 } else { 0 };
    let awards = share.awards as u64 + increment;
    let numerator = totals.awards as u64 * share.weight as u64;
    let weight = totals.weight as u64;
    share.weight > 0 && numerator < (awards + 1) * weight && awards * weight < numerator + weight
}

#[allow(clippy::cast_lossless, reason = "ῥητὴ μεταβολὴ μεγέθους ἐν τῇ ἐξαγωγῇ")]
fn quota_short(share: QuotaShare, totals: QuotaTotals) -> bool {
    let numerator = totals.awards as u64 * share.weight as u64;
    numerator >= (share.awards as u64 + 1) * totals.weight as u64
}

fn quota_valid(allocation: QuotaAllocation) -> bool {
    let totals = quota_totals(allocation, false);
    quota_share_fits(allocation.first, totals, false)
        && quota_share_fits(allocation.second, totals, false)
        && quota_share_fits(allocation.third, totals, false)
        && quota_share_fits(allocation.fourth, totals, false)
}

fn quota_increment_valid(allocation: QuotaAllocation, recipient: QuotaRecipient) -> bool {
    if !quota_valid(allocation) {
        return false;
    }
    let totals = quota_totals(allocation, true);
    quota_share_fits(
        allocation.first,
        totals,
        quota_same_recipient(recipient, QuotaRecipient::First),
    ) && quota_share_fits(
        allocation.second,
        totals,
        quota_same_recipient(recipient, QuotaRecipient::Second),
    ) && quota_share_fits(
        allocation.third,
        totals,
        quota_same_recipient(recipient, QuotaRecipient::Third),
    ) && quota_share_fits(
        allocation.fourth,
        totals,
        quota_same_recipient(recipient, QuotaRecipient::Fourth),
    )
}

fn quota_obstruction_valid(
    allocation: QuotaAllocation,
    left: QuotaRecipient,
    right: QuotaRecipient,
) -> bool {
    if !quota_valid(allocation) || quota_same_recipient(left, right) {
        return false;
    }
    let totals = quota_totals(allocation, true);
    quota_short(quota_share(allocation, left), totals)
        && quota_short(quota_share(allocation, right), totals)
}

#[cfg(test)]
#[path = "readings/quotas.rs"]
mod quotas;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ResourceStep {
    take: u16,
    give: u16,
}

/// Δύο πράξεις ἐφεξῆς περὶ τὸ αὐτὸ χρῆμα.
/// «κἂν μὲν ἀδυνάτῳ ἐντύχωσιν, ἀφίστανται» (Γ.3 1112b23-26).
/// «οἷον εἰ χρημάτων δεῖ, ταῦτα δὲ μὴ οἷόν τε πορισθῆναι» (Γ.3 1112b23-26).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ResourcePlan {
    first: ResourceStep,
    second: ResourceStep,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ResourceSummary {
    minimum: u32,
    final_at_minimum: u32,
}

#[allow(clippy::cast_lossless, reason = "ῥητὴ μεταβολὴ μεγέθους ἐν τῇ ἐξαγωγῇ")]
fn resource_replay(plan: ResourcePlan, starting: u32) -> Option<u64> {
    let starting = starting as u64;
    let first_take = plan.first.take as u64;
    if starting < first_take {
        return None;
    }
    let after_first = starting - first_take + plan.first.give as u64;
    let second_take = plan.second.take as u64;
    if after_first < second_take {
        return None;
    }
    Some(after_first - second_take + plan.second.give as u64)
}

#[allow(clippy::cast_lossless, reason = "ῥητὴ μεταβολὴ μεγέθους ἐν τῇ ἐξαγωγῇ")]
#[allow(
    clippy::implicit_saturating_sub,
    reason = "ῥητὴ σύγκρισις πρὸ τῆς ἀφαιρέσεως"
)]
fn resource_summary(plan: ResourcePlan) -> ResourceSummary {
    let first_give = plan.first.give as u32;
    let second_take = plan.second.take as u32;
    let needed = if second_take > first_give {
        second_take - first_give
    } else {
        0
    };
    let remaining = if first_give > second_take {
        first_give - second_take
    } else {
        0
    };
    ResourceSummary {
        minimum: plan.first.take as u32 + needed,
        final_at_minimum: plan.second.give as u32 + remaining,
    }
}

#[allow(clippy::cast_lossless, reason = "ῥητὴ μεταβολὴ μεγέθους ἐν τῇ ἐξαγωγῇ")]
fn resource_summary_replay(summary: ResourceSummary, starting: u32) -> Option<u64> {
    if starting < summary.minimum {
        return None;
    }
    Some((starting - summary.minimum) as u64 + summary.final_at_minimum as u64)
}

fn resource_replay_equivalent(left: ResourcePlan, right: ResourcePlan) -> bool {
    let left = resource_summary(left);
    let right = resource_summary(right);
    left.minimum == right.minimum && left.final_at_minimum == right.final_at_minimum
}

#[cfg(test)]
#[path = "readings/resources.rs"]
mod resources;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Attainability {
    Excluded,
    PossibleOnly,
    Confirmed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SceneAlternative {
    attainability: Attainability,
    technically_correct: bool,
    at_least_as_effective: bool,
}

/// Τῆς μιμήσεως τυγχανούσης τοῦ τέλους, αἱ ἄλλαι μιμήσεις πρόκεινται.
/// «εἰ τυγχάνει τοῦ τέλους τοῦ αὑτῆς» (Ποιητ. 25 1460b22-29).
/// «ἢ μᾶλλον ἢ μὴ ἧττον ἐνεδέχετο ὑπάρχειν καὶ κατὰ τὴν περὶ τούτων τέχνην» (Ποιητ. 25 1460b22-29).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SceneAlternatives {
    first: SceneAlternative,
    second: SceneAlternative,
    third: SceneAlternative,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SceneDefense {
    Survives,
    Open,
    Fails,
}

fn scene_alternative_defense(alternative: SceneAlternative) -> SceneDefense {
    if alternative.technically_correct && alternative.at_least_as_effective {
        match alternative.attainability {
            Attainability::Excluded => SceneDefense::Survives,
            Attainability::PossibleOnly => SceneDefense::Open,
            Attainability::Confirmed => SceneDefense::Fails,
        }
    } else {
        SceneDefense::Survives
    }
}

fn merge_scene_defenses(left: SceneDefense, right: SceneDefense) -> SceneDefense {
    match left {
        SceneDefense::Fails => SceneDefense::Fails,
        SceneDefense::Open => match right {
            SceneDefense::Fails => SceneDefense::Fails,
            SceneDefense::Survives | SceneDefense::Open => SceneDefense::Open,
        },
        SceneDefense::Survives => right,
    }
}

fn scene_defense(alternatives: SceneAlternatives) -> SceneDefense {
    let first_two = merge_scene_defenses(
        scene_alternative_defense(alternatives.first),
        scene_alternative_defense(alternatives.second),
    );
    merge_scene_defenses(first_two, scene_alternative_defense(alternatives.third))
}

#[cfg(test)]
#[path = "readings/scenes.rs"]
mod scenes;

/// Τριῶν σκηνῶν ἑκάστης παρούσης ἢ ἀπούσης, ἡ τῶν παρουσῶν τάξις μένει.
/// Ἑκάστῃ τῶν ὀκτὼ συνθέσεων δίδοται εἷς ἀριθμός.
/// «μετατιθεμένου τινὸς μέρους ἢ ἀφαιρουμένου διαφέρεσθαι καὶ κινεῖσθαι τὸ ὅλον» (Ποιητ. 8 1451a30-35).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SceneDeletionTable {
    empty: i16,
    first: i16,
    second: i16,
    third: i16,
    first_second: i16,
    first_third: i16,
    second_third: i16,
    all: i16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SceneContributions {
    baseline: i32,
    first: i32,
    second: i32,
    third: i32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DeletionSquare {
    FirstSecondWithoutThird,
    FirstSecondWithThird,
    FirstThirdWithoutSecond,
    FirstThirdWithSecond,
    SecondThirdWithoutFirst,
    SecondThirdWithFirst,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SceneDeletionFit {
    Fits(SceneContributions),
    NonAdditive(DeletionSquare),
}

#[allow(clippy::cast_lossless, reason = "ῥητὴ μεταβολὴ μεγέθους ἐν τῇ ἐξαγωγῇ")]
fn deletion_square_balanced(neither: i16, first: i16, second: i16, both: i16) -> bool {
    neither as i32 + both as i32 == first as i32 + second as i32
}

#[allow(clippy::cast_lossless, reason = "ῥητὴ μεταβολὴ μεγέθους ἐν τῇ ἐξαγωγῇ")]
fn fit_scene_contributions(table: SceneDeletionTable) -> SceneDeletionFit {
    if !deletion_square_balanced(table.empty, table.first, table.second, table.first_second) {
        return SceneDeletionFit::NonAdditive(DeletionSquare::FirstSecondWithoutThird);
    }
    if !deletion_square_balanced(
        table.third,
        table.first_third,
        table.second_third,
        table.all,
    ) {
        return SceneDeletionFit::NonAdditive(DeletionSquare::FirstSecondWithThird);
    }
    if !deletion_square_balanced(table.empty, table.first, table.third, table.first_third) {
        return SceneDeletionFit::NonAdditive(DeletionSquare::FirstThirdWithoutSecond);
    }
    if !deletion_square_balanced(
        table.second,
        table.first_second,
        table.second_third,
        table.all,
    ) {
        return SceneDeletionFit::NonAdditive(DeletionSquare::FirstThirdWithSecond);
    }
    if !deletion_square_balanced(table.empty, table.second, table.third, table.second_third) {
        return SceneDeletionFit::NonAdditive(DeletionSquare::SecondThirdWithoutFirst);
    }
    if !deletion_square_balanced(
        table.first,
        table.first_second,
        table.first_third,
        table.all,
    ) {
        return SceneDeletionFit::NonAdditive(DeletionSquare::SecondThirdWithFirst);
    }

    let baseline = table.empty as i32;
    SceneDeletionFit::Fits(SceneContributions {
        baseline,
        first: table.first as i32 - baseline,
        second: table.second as i32 - baseline,
        third: table.third as i32 - baseline,
    })
}

#[cfg(test)]
#[path = "readings/deletions.rs"]
mod deletions;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AnalogyObject {
    First,
    Second,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AnalogyPair {
    first: bool,
    second: bool,
}

/// Δύο πράγματα καὶ δύο ὀνόματα· δύναται δὲ ἄμφω τοῦ αὐτοῦ εἶναι.
/// «φιάλη πρὸς Διόνυσον καὶ ἀσπὶς πρὸς Ἄρη» (Ποιητ. 21 1457b19-22).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AnalogyDescription {
    first_name: AnalogyObject,
    second_name: AnalogyObject,
    unary: AnalogyPair,
    binary_first: AnalogyPair,
    binary_second: AnalogyPair,
}

/// Ἡ σκέψις περὶ τὰ δοθέντα καταφατικά ἐστιν.
/// «ἀποφῆσαι τῶν οἰκείων τι» (Ποιητ. 21 1457b30-33).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AnalogyScope {
    unary: bool,
    binary: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AnalogyMap {
    first: AnalogyObject,
    second: AnalogyObject,
}

fn analogy_object_eq(left: AnalogyObject, right: AnalogyObject) -> bool {
    match left {
        AnalogyObject::First => matches!(right, AnalogyObject::First),
        AnalogyObject::Second => matches!(right, AnalogyObject::Second),
    }
}

fn analogy_row_contains(row: AnalogyPair, object: AnalogyObject) -> bool {
    match object {
        AnalogyObject::First => row.first,
        AnalogyObject::Second => row.second,
    }
}

fn analogy_related(
    description: AnalogyDescription,
    left: AnalogyObject,
    right: AnalogyObject,
) -> bool {
    match left {
        AnalogyObject::First => analogy_row_contains(description.binary_first, right),
        AnalogyObject::Second => analogy_row_contains(description.binary_second, right),
    }
}

fn analogy_image(map: AnalogyMap, object: AnalogyObject) -> AnalogyObject {
    match object {
        AnalogyObject::First => map.first,
        AnalogyObject::Second => map.second,
    }
}

fn analogy_map_preserves(
    scope: AnalogyScope,
    source: AnalogyDescription,
    target: AnalogyDescription,
    mapping: AnalogyMap,
) -> bool {
    let first_name =
        analogy_object_eq(analogy_image(mapping, source.first_name), target.first_name);
    let second_name = analogy_object_eq(
        analogy_image(mapping, source.second_name),
        target.second_name,
    );

    // Αἱ δοκιμασίαι συνάπτονται ἄνευ διακλαδώσεως ἐν τῇ ἐξαγωγῇ.
    let unary_preserved = (!source.unary.first | analogy_row_contains(target.unary, mapping.first))
        & (!source.unary.second | analogy_row_contains(target.unary, mapping.second));
    let binary_preserved = (!source.binary_first.first
        | analogy_related(target, mapping.first, mapping.first))
        & (!source.binary_first.second | analogy_related(target, mapping.first, mapping.second))
        & (!source.binary_second.first | analogy_related(target, mapping.second, mapping.first))
        & (!source.binary_second.second | analogy_related(target, mapping.second, mapping.second));

    first_name & second_name & (!scope.unary | unary_preserved) & (!scope.binary | binary_preserved)
}

fn find_analogy_map(
    scope: AnalogyScope,
    source: AnalogyDescription,
    target: AnalogyDescription,
) -> Option<AnalogyMap> {
    let mapping = AnalogyMap {
        first: AnalogyObject::First,
        second: AnalogyObject::First,
    };
    if analogy_map_preserves(scope, source, target, mapping) {
        return Some(mapping);
    }
    let mapping = AnalogyMap {
        first: AnalogyObject::First,
        second: AnalogyObject::Second,
    };
    if analogy_map_preserves(scope, source, target, mapping) {
        return Some(mapping);
    }
    let mapping = AnalogyMap {
        first: AnalogyObject::Second,
        second: AnalogyObject::First,
    };
    if analogy_map_preserves(scope, source, target, mapping) {
        return Some(mapping);
    }
    let mapping = AnalogyMap {
        first: AnalogyObject::Second,
        second: AnalogyObject::Second,
    };
    if analogy_map_preserves(scope, source, target, mapping) {
        Some(mapping)
    } else {
        None
    }
}

#[cfg(test)]
#[path = "readings/analogies.rs"]
mod analogies;

/// Ἐν ὀκτὼ θέσεσιν ἡ σκέψις περὶ τῶν δεδομένων.
/// «Πάλιν εἴ τις διελὼν αἰτεῖται τὸ προβληθέν» (Τοπ. Θ.13).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ConcessionWorlds {
    admissible: u8,
    thesis: u8,
    first_refused: u8,
    second_refused: u8,
    third_refused: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ConcessionBundle {
    first: bool,
    second: bool,
    third: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RestatementMismatch {
    thesis_refused: u8,
    non_thesis_accepted: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ConcessionWitnesses {
    first: u8,
    second: u8,
    third: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConcessionSlot {
    First,
    Second,
    Third,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConcessionRestatement {
    NotRestating(RestatementMismatch),
    Redundant(ConcessionSlot),
    Minimal(ConcessionWitnesses),
}

fn selected_refusals(included: bool, refused: u8) -> u8 {
    if included { refused } else { 0 }
}

fn sole_refusals(non_thesis: u8, own: u8, other: u8, last: u8) -> u8 {
    non_thesis & own & !(other | last)
}

fn analyze_concessions(
    worlds: ConcessionWorlds,
    bundle: ConcessionBundle,
) -> ConcessionRestatement {
    let first = selected_refusals(bundle.first, worlds.first_refused);
    let second = selected_refusals(bundle.second, worlds.second_refused);
    let third = selected_refusals(bundle.third, worlds.third_refused);
    let any_refusal = first | second | third;
    let thesis_true = worlds.admissible & worlds.thesis;
    let non_thesis = worlds.admissible & !worlds.thesis;
    let thesis_refused = thesis_true & any_refusal;
    let non_thesis_accepted = non_thesis & !any_refusal;
    if (thesis_refused | non_thesis_accepted) != 0 {
        return ConcessionRestatement::NotRestating(RestatementMismatch {
            thesis_refused,
            non_thesis_accepted,
        });
    }

    let first_witnesses = sole_refusals(non_thesis, first, second, third);
    let second_witnesses = sole_refusals(non_thesis, second, first, third);
    let third_witnesses = sole_refusals(non_thesis, third, first, second);
    if bundle.first & (first_witnesses == 0) {
        return ConcessionRestatement::Redundant(ConcessionSlot::First);
    }
    if bundle.second & (second_witnesses == 0) {
        return ConcessionRestatement::Redundant(ConcessionSlot::Second);
    }
    if bundle.third & (third_witnesses == 0) {
        return ConcessionRestatement::Redundant(ConcessionSlot::Third);
    }
    ConcessionRestatement::Minimal(ConcessionWitnesses {
        first: first_witnesses,
        second: second_witnesses,
        third: third_witnesses,
    })
}

#[cfg(test)]
#[path = "readings/concessions.rs"]
mod concessions;

/// Ἐπὶ τοῦ αὐτοῦ πράγματος καὶ τῶν αὐτῶν πίστεων αἱ μεταβολαὶ δίδονται.
/// «τῶν ἔξω τοῦ πράγματος» (Ῥητ. Α.1 1354a15-25).
/// «διʼ ὅσα μεταβάλλοντες διαφέρουσι πρὸς τὰς κρίσεις» (Ῥητ. Β.1 1378a19-22).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct VerdictChanges {
    first_to_second: bool,
    first_to_third: bool,
    second_to_first: bool,
    second_to_third: bool,
    third_to_first: bool,
    third_to_second: bool,
}

/// Τὸ πλῆθος ἑκάστης κρίσεως ταὐτὸν πρὸ καὶ μετὰ τὴν μεταβολήν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct VerdictTotals {
    first: u8,
    second: u8,
    third: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VerdictCycle {
    FirstSecond,
    FirstThird,
    SecondThird,
    FirstSecondThird,
    FirstThirdSecond,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VerdictOrder {
    FirstSecondThird,
    FirstThirdSecond,
    SecondFirstThird,
    SecondThirdFirst,
    ThirdFirstSecond,
    ThirdSecondFirst,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VerdictChangeAssessment {
    Stable(VerdictOrder),
    Cancellation(VerdictCycle),
}

fn restrict_verdict_changes(changes: VerdictChanges, totals: VerdictTotals) -> VerdictChanges {
    let first = totals.first > 0;
    let second = totals.second > 0;
    let third = totals.third > 0;
    VerdictChanges {
        first_to_second: changes.first_to_second & first & second,
        first_to_third: changes.first_to_third & first & third,
        second_to_first: changes.second_to_first & second & first,
        second_to_third: changes.second_to_third & second & third,
        third_to_first: changes.third_to_first & third & first,
        third_to_second: changes.third_to_second & third & second,
    }
}

fn find_verdict_cycle(changes: VerdictChanges) -> Option<VerdictCycle> {
    if changes.first_to_second & changes.second_to_first {
        return Some(VerdictCycle::FirstSecond);
    }
    if changes.first_to_third & changes.third_to_first {
        return Some(VerdictCycle::FirstThird);
    }
    if changes.second_to_third & changes.third_to_second {
        return Some(VerdictCycle::SecondThird);
    }
    if changes.first_to_second & changes.second_to_third & changes.third_to_first {
        return Some(VerdictCycle::FirstSecondThird);
    }
    if changes.first_to_third & changes.third_to_second & changes.second_to_first {
        return Some(VerdictCycle::FirstThirdSecond);
    }
    None
}

fn assess_verdict_changes(
    changes: VerdictChanges,
    totals: VerdictTotals,
) -> VerdictChangeAssessment {
    let active = restrict_verdict_changes(changes, totals);
    if let Some(cycle) = find_verdict_cycle(active) {
        return VerdictChangeAssessment::Cancellation(cycle);
    }

    // Κύκλου μὴ ὄντος, ἀνάγκη μίαν γε κρίσιν ἄρχειν.
    let order = if !(active.second_to_first | active.third_to_first) {
        if active.third_to_second {
            VerdictOrder::FirstThirdSecond
        } else {
            VerdictOrder::FirstSecondThird
        }
    } else if !(active.first_to_second | active.third_to_second) {
        if active.third_to_first {
            VerdictOrder::SecondThirdFirst
        } else {
            VerdictOrder::SecondFirstThird
        }
    } else if active.second_to_first {
        VerdictOrder::ThirdSecondFirst
    } else {
        VerdictOrder::ThirdFirstSecond
    };
    VerdictChangeAssessment::Stable(order)
}

#[cfg(test)]
#[path = "readings/verdicts.rs"]
mod verdicts;

/// Τίνα τῶν μαρτυρίων ἑκάστη πηγὴ κινεῖν δύναται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ReportSources {
    first: u8,
    second: u8,
    third: u8,
    fourth: u8,
}

/// Τὰ δεκτὰ μαρτύρια καὶ αἱ δύο ὑποθέσεις.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ReportCase {
    active: u8,
    first: u8,
    second: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReportFault {
    NoFault,
    First,
    Second,
    Third,
    Fourth,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ReportAssessment {
    first: Option<ReportFault>,
    second: Option<ReportFault>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct JointObservation {
    first: ReportFault,
    second: ReportFault,
    observed: u8,
}

fn report_differences(active: u8, first: u8, second: u8) -> u8 {
    active & ((first & !second) | (second & !first))
}

fn report_fault_mask(sources: ReportSources, fault: ReportFault) -> u8 {
    match fault {
        ReportFault::NoFault => 0,
        ReportFault::First => sources.first,
        ReportFault::Second => sources.second,
        ReportFault::Third => sources.third,
        ReportFault::Fourth => sources.fourth,
    }
}

fn find_report_fault(sources: ReportSources, differences: u8) -> Option<ReportFault> {
    if differences == 0 {
        return Some(ReportFault::NoFault);
    }
    if differences & !report_fault_mask(sources, ReportFault::First) == 0 {
        return Some(ReportFault::First);
    }
    if differences & !report_fault_mask(sources, ReportFault::Second) == 0 {
        return Some(ReportFault::Second);
    }
    if differences & !report_fault_mask(sources, ReportFault::Third) == 0 {
        return Some(ReportFault::Third);
    }
    if differences & !report_fault_mask(sources, ReportFault::Fourth) == 0 {
        return Some(ReportFault::Fourth);
    }
    None
}

/// Καθʼ ἑκατέραν ὑπόθεσιν ἢ μία ἢ οὐδεμία πηγὴ ἄπιστος.
/// «χωρὶς μὲν τὰς τοῦ διώκοντος, χωρὶς δὲ τὰς τοῦ φεύγοντος» (Ἀθ. Πολ. 53.2).
/// «ταῖς εἰς τοὺς ἐχίνους ἐμβεβλημέναις» (Ἀθ. Πολ. 53.3).
/// «οἱ μὲν μετέχοντες τοῦ κινδύνου οἱ δʼ ἐκτός» (Ῥητ. Α.15 1375b25-28).
fn assess_reports(sources: ReportSources, case: ReportCase, observed: u8) -> ReportAssessment {
    ReportAssessment {
        first: find_report_fault(
            sources,
            report_differences(case.active, case.first, observed),
        ),
        second: find_report_fault(
            sources,
            report_differences(case.active, case.second, observed),
        ),
    }
}

#[allow(clippy::manual_map, reason = "ῥητὰ σκέλη ἐν τῇ ἐξαγωγῇ")]
fn joint_observation_with(
    sources: ReportSources,
    case: ReportCase,
    differences: u8,
    first: ReportFault,
) -> Option<JointObservation> {
    let touched = report_fault_mask(sources, first);
    match find_report_fault(sources, differences & !touched) {
        Some(second) => {
            let observed = case.active & ((case.first & !touched) | (case.second & touched));
            Some(JointObservation {
                first,
                second,
                observed,
            })
        }
        None => None,
    }
}

/// Κοινὴ μαρτυρία κατὰ τὰ δεκτὰ μόνα.
fn find_joint_observation(sources: ReportSources, case: ReportCase) -> Option<JointObservation> {
    let differences = report_differences(case.active, case.first, case.second);
    match joint_observation_with(sources, case, differences, ReportFault::NoFault) {
        Some(joint) => Some(joint),
        None => match joint_observation_with(sources, case, differences, ReportFault::First) {
            Some(joint) => Some(joint),
            None => match joint_observation_with(sources, case, differences, ReportFault::Second) {
                Some(joint) => Some(joint),
                None => {
                    match joint_observation_with(sources, case, differences, ReportFault::Third) {
                        Some(joint) => Some(joint),
                        None => {
                            joint_observation_with(sources, case, differences, ReportFault::Fourth)
                        }
                    }
                }
            },
        },
    }
}

#[cfg(test)]
#[path = "readings/source_reports.rs"]
mod source_reports;

/// Δύο καταστάσεις, δύο σημεῖα, ἀρχὴ δὲ ἡ πρώτη κατάστασις.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ListeningGrammar {
    zero_from_first: bool,
    one_from_first: bool,
    zero_from_second: bool,
    one_from_second: bool,
    first_accepts: bool,
    second_accepts: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ListeningAssessment {
    CommonCompletion,
    Unbounded,
    Bounded(u8),
}

fn listening_pair_bit(left_second: bool, right_second: bool) -> u8 {
    if left_second {
        if right_second { 8 } else { 4 }
    } else if right_second {
        2
    } else {
        1
    }
}

fn listening_pair_image(left: ListeningGrammar, right: ListeningGrammar, pairs: u8) -> u8 {
    let first_first = if pairs & 1 != 0 {
        listening_pair_bit(left.zero_from_first, right.zero_from_first)
            | listening_pair_bit(left.one_from_first, right.one_from_first)
    } else {
        0
    };
    let first_second = if pairs & 2 != 0 {
        listening_pair_bit(left.zero_from_first, right.zero_from_second)
            | listening_pair_bit(left.one_from_first, right.one_from_second)
    } else {
        0
    };
    let second_first = if pairs & 4 != 0 {
        listening_pair_bit(left.zero_from_second, right.zero_from_first)
            | listening_pair_bit(left.one_from_second, right.one_from_first)
    } else {
        0
    };
    let second_second = if pairs & 8 != 0 {
        listening_pair_bit(left.zero_from_second, right.zero_from_second)
            | listening_pair_bit(left.one_from_second, right.one_from_second)
    } else {
        0
    };
    first_first | first_second | second_first | second_second
}

fn listening_pair_mask(
    left_first: bool,
    left_second: bool,
    right_first: bool,
    right_second: bool,
) -> u8 {
    let first_first = if left_first & right_first { 1 } else { 0 };
    let first_second = if left_first & right_second { 2 } else { 0 };
    let second_first = if left_second & right_first { 4 } else { 0 };
    let second_second = if left_second & right_second { 8 } else { 0 };
    first_first | first_second | second_first | second_second
}

fn listening_live(grammar: ListeningGrammar, second: bool) -> bool {
    if second {
        grammar.second_accepts
            | (grammar.first_accepts & (!grammar.zero_from_second | !grammar.one_from_second))
    } else {
        grammar.first_accepts
            | (grammar.second_accepts & (grammar.zero_from_first | grammar.one_from_first))
    }
}

/// Τὸ πέρας φανερόν, αἱ δὲ μεταβάσεις δεδομέναι.
/// «ἕως μέμνηται» (Ῥητ. Γ.5 1407a20-25).
/// «ἄδηλον γὰρ τὸ ἀεί» (Ῥητ. Γ.5 1407b14-18).
fn assess_listening_delay(left: ListeningGrammar, right: ListeningGrammar) -> ListeningAssessment {
    let at_start = 1;
    let after_one = listening_pair_image(left, right, at_start);
    let after_two = listening_pair_image(left, right, after_one);
    let after_three = listening_pair_image(left, right, after_two);
    let reachable = at_start | after_one | after_two | after_three;
    let accepting = listening_pair_mask(
        left.first_accepts,
        left.second_accepts,
        right.first_accepts,
        right.second_accepts,
    );
    if reachable & accepting != 0 {
        return ListeningAssessment::CommonCompletion;
    }

    let live = listening_pair_mask(
        listening_live(left, false),
        listening_live(left, true),
        listening_live(right, false),
        listening_live(right, true),
    );
    if at_start & live == 0 {
        return ListeningAssessment::Bounded(0);
    }
    if after_one & live == 0 {
        return ListeningAssessment::Bounded(1);
    }
    if after_two & live == 0 {
        return ListeningAssessment::Bounded(2);
    }
    if after_three & live == 0 {
        return ListeningAssessment::Bounded(3);
    }
    // Ἐν πέντε θέσεσι μία τῶν τεττάρων συζυγιῶν δὶς γίγνεται.
    let after_four = listening_pair_image(left, right, after_three);
    if after_four & live == 0 {
        ListeningAssessment::Bounded(4)
    } else {
        ListeningAssessment::Unbounded
    }
}

#[cfg(test)]
#[path = "readings/listening.rs"]
mod listening;

/// Τρεῖς ἐνδεχόμεναι καταστάσεις, τρία σημεῖα.
/// «τὸν υἱὸν πολέμιον εἶναι ὥσπερ ἡ Μερόπη» (Γ.1 1111a10-12).
/// «πρὶν ποιῆσαι» (Ποιητ. 14 1453b34-36).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DecisionObservations {
    first: u8,
    second: u8,
    third: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DecisionWitness {
    First,
    Second,
    Third,
    FirstSecond,
    FirstThird,
    SecondThird,
    All,
}

fn warning_contains(observations: DecisionObservations, worlds: u8) -> bool {
    let first = observations.first & worlds == worlds;
    let second = observations.second & worlds == worlds;
    let third = observations.third & worlds == worlds;
    first | second | third
}

fn warning_distinguishes(
    original: DecisionObservations,
    replacement: DecisionObservations,
    worlds: u8,
) -> bool {
    warning_contains(replacement, worlds) & !warning_contains(original, worlds)
}

/// Πρῶτον καθ’ ἕν, εἶτα κατὰ δύο, τέλος κατὰ τρία.
fn smallest_warning_witness(
    original: DecisionObservations,
    replacement: DecisionObservations,
) -> Option<DecisionWitness> {
    if warning_distinguishes(original, replacement, 1) {
        Some(DecisionWitness::First)
    } else if warning_distinguishes(original, replacement, 2) {
        Some(DecisionWitness::Second)
    } else if warning_distinguishes(original, replacement, 4) {
        Some(DecisionWitness::Third)
    } else if warning_distinguishes(original, replacement, 3) {
        Some(DecisionWitness::FirstSecond)
    } else if warning_distinguishes(original, replacement, 5) {
        Some(DecisionWitness::FirstThird)
    } else if warning_distinguishes(original, replacement, 6) {
        Some(DecisionWitness::SecondThird)
    } else if warning_distinguishes(original, replacement, 7) {
        Some(DecisionWitness::All)
    } else {
        None
    }
}

#[cfg(test)]
#[path = "readings/warning_menus.rs"]
mod warning_menus;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct VoteErrorWeights {
    sealed: u64,
    sequential: u64,
    total: u64,
}

/// Πέντε ψῆφοι, δεδομένα δὲ τὰ βάρη τῶν σημείων.
/// «πάντες δʼ ἐπειδὰν ὦσι διεψηφισμένοι» (Ἀθ. Πολ. 69.1).
fn five_vote_errors(correct: u8, incorrect: u8) -> Option<VoteErrorWeights> {
    if incorrect == 0 || correct <= incorrect {
        return None;
    }

    let p = correct as u64;
    let q = incorrect as u64;
    // Τὰ βάρη ἐλάττω τοῦ 510⁵· 510⁵ < 2⁶⁴.
    let weight = p + q;
    let weight_squared = weight * weight;
    let weight_cubed = weight_squared * weight;
    let right_pair = p * p;
    let wrong_pair = q * q;
    let mixed_pair = 2 * p * q;
    let q_cubed = wrong_pair * q;
    let q_fourth = q_cubed * q;
    let q_fifth = q_fourth * q;

    let sealed = q_fifth + 5 * p * q_fourth + 10 * right_pair * q_cubed;
    let sequential =
        wrong_pair * weight_cubed + mixed_pair * wrong_pair * weight + mixed_pair * mixed_pair * q;
    let total = weight_cubed * weight_squared;
    Some(VoteErrorWeights {
        sealed,
        sequential,
        total,
    })
}

#[cfg(test)]
#[path = "readings/ballot_release.rs"]
mod ballot_release;

/// «πρὸς δὲ τὴν χρείαν ἐνδέχεται ἱκανῶς» (Ε.5 1133b18-21).
/// Τὰ πέρατα τοῦ λόγου τοῦ ὑστέρου πρὸς τὸ πρότερον δεδομένα.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ExchangeQuote {
    lower_num: u8,
    lower_den: u8,
    upper_num: u8,
    upper_den: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ExchangeRatio {
    numerator: u16,
    denominator: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ExchangeRange {
    lower: ExchangeRatio,
    upper: ExchangeRatio,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExchangePair {
    FirstSecond,
    SecondThird,
    FirstThird,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExchangeAssessment {
    Invalid(ExchangePair),
    DirectBelowPath,
    DirectAbovePath,
    Attainable(ExchangeRange),
}

fn exchange_ratio_le(left: ExchangeRatio, right: ExchangeRatio) -> bool {
    u32::from(left.numerator) * u32::from(right.denominator)
        <= u32::from(right.numerator) * u32::from(left.denominator)
}

fn read_exchange_quote(quote: ExchangeQuote) -> Option<ExchangeRange> {
    if quote.lower_num == 0 || quote.lower_den == 0 || quote.upper_num == 0 || quote.upper_den == 0
    {
        return None;
    }
    let range = ExchangeRange {
        lower: ExchangeRatio {
            numerator: u16::from(quote.lower_num),
            denominator: u16::from(quote.lower_den),
        },
        upper: ExchangeRatio {
            numerator: u16::from(quote.upper_num),
            denominator: u16::from(quote.upper_den),
        },
    };
    if exchange_ratio_le(range.lower, range.upper) {
        Some(range)
    } else {
        None
    }
}

fn intersect_exchange_ranges(path: ExchangeRange, direct: ExchangeRange) -> ExchangeAssessment {
    if !exchange_ratio_le(path.lower, direct.upper) {
        return ExchangeAssessment::DirectBelowPath;
    }
    if !exchange_ratio_le(direct.lower, path.upper) {
        return ExchangeAssessment::DirectAbovePath;
    }
    let lower = if exchange_ratio_le(path.lower, direct.lower) {
        direct.lower
    } else {
        path.lower
    };
    let upper = if exchange_ratio_le(direct.upper, path.upper) {
        direct.upper
    } else {
        path.upper
    };
    ExchangeAssessment::Attainable(ExchangeRange { lower, upper })
}

/// Ὁ διὰ τοῦ μέσου λόγος κοινὸς τῷ εὐθεῖ συνάγεται.
/// «οἰκία α, μναῖ δέκα β, κλίνη γ» (Ε.5 1133b20-25).
fn assess_exchange(
    first_second: ExchangeQuote,
    second_third: ExchangeQuote,
    first_third: Option<ExchangeQuote>,
) -> ExchangeAssessment {
    let Some(first) = read_exchange_quote(first_second) else {
        return ExchangeAssessment::Invalid(ExchangePair::FirstSecond);
    };
    let Some(second) = read_exchange_quote(second_third) else {
        return ExchangeAssessment::Invalid(ExchangePair::SecondThird);
    };
    // Δύο μέγιστοι ὅροι 255, τὸ γινόμενον 65025.
    let path = ExchangeRange {
        lower: ExchangeRatio {
            numerator: first.lower.numerator * second.lower.numerator,
            denominator: first.lower.denominator * second.lower.denominator,
        },
        upper: ExchangeRatio {
            numerator: first.upper.numerator * second.upper.numerator,
            denominator: first.upper.denominator * second.upper.denominator,
        },
    };
    let Some(quote) = first_third else {
        return ExchangeAssessment::Attainable(path);
    };
    let Some(direct) = read_exchange_quote(quote) else {
        return ExchangeAssessment::Invalid(ExchangePair::FirstThird);
    };
    intersect_exchange_ranges(path, direct)
}

#[cfg(test)]
#[path = "readings/exchange.rs"]
mod exchange;

/// Αἱ αὐταὶ περιστάσεις, πλὴν τοῦ λόγου καὶ τῆς πιέσεως.
/// «εὔπειστος, ὅταν τύχῃ» (Η.9 1151b8-11).
/// «τὸ γὰρ ἀληθεύειν αὐτῷ καλὸν ἦν» (Η.9 1151b18-21).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MatchedObservations {
    neither: Option<bool>,
    reason_only: Option<bool>,
    pressure_only: Option<bool>,
    both: Option<bool>,
}

/// Ἡ μεταβολὴ οὐκ ἐλαττοῦται προσγιγνομένου λόγου ἢ πιέσεως.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MatchedCompletions {
    always_hold: bool,
    follows_reason: bool,
    yields_to_pressure: bool,
    requires_both: bool,
    either_suffices: bool,
    always_revise: bool,
}

fn matched_response_agrees(observed: Option<bool>, revise: bool) -> bool {
    match observed {
        Some(actual) => actual == revise,
        None => true,
    }
}

fn fit_matched_responses(cases: MatchedObservations) -> MatchedCompletions {
    let hold_neither = matched_response_agrees(cases.neither, false);
    let hold_reason = matched_response_agrees(cases.reason_only, false);
    let hold_pressure = matched_response_agrees(cases.pressure_only, false);
    let hold_both = matched_response_agrees(cases.both, false);
    let revise_neither = matched_response_agrees(cases.neither, true);
    let revise_reason = matched_response_agrees(cases.reason_only, true);
    let revise_pressure = matched_response_agrees(cases.pressure_only, true);
    let revise_both = matched_response_agrees(cases.both, true);

    MatchedCompletions {
        always_hold: hold_neither & hold_reason & hold_pressure & hold_both,
        follows_reason: hold_neither & revise_reason & hold_pressure & revise_both,
        yields_to_pressure: hold_neither & hold_reason & revise_pressure & revise_both,
        requires_both: hold_neither & hold_reason & hold_pressure & revise_both,
        either_suffices: hold_neither & revise_reason & revise_pressure & revise_both,
        always_revise: revise_neither & revise_reason & revise_pressure & revise_both,
    }
}

#[cfg(test)]
#[path = "readings/matched_responses.rs"]
mod matched_responses;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProbeState {
    A,
    B,
    C,
}

/// Ἡ ἀπόκρισις πρὸ τῆς μεταβολῆς δίδοται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ProbeResult {
    answer: bool,
    next: ProbeState,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct TrainingProbe {
    a: ProbeResult,
    b: ProbeResult,
    c: ProbeResult,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ProbeModel {
    first: TrainingProbe,
    second: TrainingProbe,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PairWins {
    ab: bool,
    ac: bool,
    bc: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ProbeAssessment {
    fresh_identifies: bool,
    single_identifies: bool,
}

fn response_at(probe: TrainingProbe, state: ProbeState) -> ProbeResult {
    match state {
        ProbeState::A => probe.a,
        ProbeState::B => probe.b,
        ProbeState::C => probe.c,
    }
}

fn pair_wins(wins: PairWins, x: ProbeState, y: ProbeState) -> bool {
    use ProbeState::{A, B, C};

    match x {
        A => match y {
            A => false,
            B => wins.ab,
            C => wins.ac,
        },
        B => match y {
            A => wins.ab,
            B => false,
            C => wins.bc,
        },
        C => match y {
            A => wins.ac,
            B => wins.bc,
            C => false,
        },
    }
}

fn probe_resolves_pair(probe: TrainingProbe, prior: PairWins, x: ProbeState, y: ProbeState) -> bool {
    let left = response_at(probe, x);
    let right = response_at(probe, y);
    (left.answer != right.answer) | pair_wins(prior, left.next, right.next)
}

fn advance_pair_wins(model: ProbeModel, prior: PairWins) -> PairWins {
    use ProbeState::{A, B, C};

    PairWins {
        ab: probe_resolves_pair(model.first, prior, A, B)
            | probe_resolves_pair(model.second, prior, A, B),
        ac: probe_resolves_pair(model.first, prior, A, C)
            | probe_resolves_pair(model.second, prior, A, C),
        bc: probe_resolves_pair(model.first, prior, B, C)
            | probe_resolves_pair(model.second, prior, B, C),
    }
}

fn probe_resolves_three(probe: TrainingProbe, wins: PairWins) -> bool {
    use ProbeState::{A, B, C};

    let splits = (probe.a.answer != probe.b.answer) | (probe.a.answer != probe.c.answer);
    splits
        & probe_resolves_pair(probe, wins, A, B)
        & probe_resolves_pair(probe, wins, A, C)
        & probe_resolves_pair(probe, wins, B, C)
}

/// «ἔκ τε γὰρ τοῦ ἀπέχεσθαι τῶν ἡδονῶν γινόμεθα σώφρονες» (Β.2 1104a30-35).
fn assess_probes(model: ProbeModel) -> ProbeAssessment {
    let empty = PairWins {
        ab: false,
        ac: false,
        bc: false,
    };
    let immediate = advance_pair_wins(model, empty);
    let after_two = advance_pair_wins(model, immediate);
    ProbeAssessment {
        fresh_identifies: immediate.ab & immediate.ac & immediate.bc,
        single_identifies: probe_resolves_three(model.first, after_two)
            | probe_resolves_three(model.second, after_two),
    }
}

#[cfg(test)]
#[path = "readings/adaptive_probes.rs"]
mod adaptive_probes;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TransferDirection {
    Blocked,
    ToRight,
    ToLeft,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CorrectiveLine {
    left: u8,
    middle: u8,
    right: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CorrectiveAssessment {
    minimum_transfers: u16,
    left_cut: TransferDirection,
    right_cut: TransferDirection,
}

fn corrective_direction(left: u8, right: u8, prefix: u16, target_prefix: u16) -> TransferDirection {
    if (prefix > target_prefix) & (left > right) {
        TransferDirection::ToRight
    } else if (prefix < target_prefix) & (right > left) {
        TransferDirection::ToLeft
    } else {
        TransferDirection::Blocked
    }
}

#[allow(clippy::manual_abs_diff, reason = "ῥητὴ σύγκρισις πρὸ τῆς ἀφαιρέσεως")]
fn corrective_distance(prefix: u16, target_prefix: u16) -> u16 {
    if prefix < target_prefix {
        target_prefix - prefix
    } else {
        prefix - target_prefix
    }
}

/// «τοῦτʼ ἀφεῖλε καὶ τῷ ἐλάττονι τμήματι προσέθηκεν» (Ε.4 1132a25-29).
#[allow(clippy::question_mark, reason = "ῥητὰ σκέλη ἐν τῇ ἐξαγωγῇ")]
fn assess_correction(line: CorrectiveLine) -> Option<CorrectiveAssessment> {
    let left_prefix = u16::from(line.left);
    let right_prefix = left_prefix + u16::from(line.middle);
    let total = right_prefix + u16::from(line.right);
    let Some(mean) = total.checked_div(3) else {
        return None;
    };
    if 3 * mean != total {
        return None;
    }

    let right_target = 2 * mean;
    Some(CorrectiveAssessment {
        minimum_transfers: corrective_distance(left_prefix, mean)
            + corrective_distance(right_prefix, right_target),
        left_cut: corrective_direction(line.left, line.middle, left_prefix, mean),
        right_cut: corrective_direction(line.middle, line.right, right_prefix, right_target),
    })
}

#[cfg(test)]
#[path = "readings/line_correction.rs"]
mod line_correction;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AppraisalFact {
    Required,
    Forbidden,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CutRange {
    first: u32,
    last: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AppraisalPath {
    PriorToLater,
    LaterToPrior,
    Neither,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AppraisalAnswer {
    Excluded,
    Forced {
        possible: CutRange,
        common: Option<CutRange>,
    },
    Open(CutRange),
}

fn appraisal_fits(fact: AppraisalFact, prior: u32, later: u32) -> bool {
    match fact {
        AppraisalFact::Required => later <= prior,
        AppraisalFact::Forbidden => prior < later,
    }
}

fn appraisal_step(fact: AppraisalFact, level: u32) -> Option<u32> {
    match fact {
        AppraisalFact::Required => Some(level),
        AppraisalFact::Forbidden => level.checked_add(1),
    }
}

/// «ὅσου πρὶν ἔχειν ἐτίμα» (Ι.1 1164b20-21). Ἄδηλον δὲ πότε ἔλαβεν.
fn assess_appraisal(prior: CutRange, later: CutRange, path: AppraisalPath) -> AppraisalAnswer {
    let possible = CutRange {
        first: later.first,
        last: prior.last,
    };
    if possible.last < possible.first {
        return AppraisalAnswer::Excluded;
    }
    if later.last <= prior.first {
        return AppraisalAnswer::Forced {
            possible,
            common: Some(CutRange {
                first: later.last,
                last: prior.first,
            }),
        };
    }
    match path {
        AppraisalPath::PriorToLater => AppraisalAnswer::Excluded,
        AppraisalPath::LaterToPrior => AppraisalAnswer::Forced {
            possible,
            common: None,
        },
        AppraisalPath::Neither => AppraisalAnswer::Open(possible),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CutRequest {
    Every(CutRange),
    Any(CutRange),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CutLimits {
    prior_min: u32,
    later_max: u32,
    require_pair: bool,
}

/// Τὸ μὲν πάντας τοὺς χρόνους δέχεσθαι, τὸ δὲ ἕνα τινά.
fn appraisal_limits(request: CutRequest, reports: u32) -> Option<CutLimits> {
    match request {
        CutRequest::Every(r) => {
            if r.first > r.last || r.last > reports {
                return None;
            }
            Some(CutLimits {
                prior_min: r.last,
                later_max: r.first,
                require_pair: false,
            })
        }
        CutRequest::Any(r) => {
            if r.first > r.last || r.last > reports {
                return None;
            }
            Some(CutLimits {
                prior_min: r.first,
                later_max: r.last,
                require_pair: true,
            })
        }
    }
}

#[cfg(test)]
#[path = "readings/appraisal/mod.rs"]
mod appraisal;

/// Ἑξήκοντα καὶ τέτταρα ζητήματα κατὰ τὴν αὐτὴν τάξιν.
fn propagate_order(target: u64, source: u64) -> u64 {
    target | source
}

fn cut_conflicts(prior: u64, before: u64, after: u64) -> u64 {
    prior | (before & after)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OrderAnswer {
    Inconsistent,
    PrecedesOrEquals,
    PrefixOnly,
    Unforced,
}

/// Εἰ τὸ δεύτερον πρὸ τῆς λήψεως, ἆρα καὶ τὸ πρῶτον (Ι.1 1164b15-21);
fn observe_order(
    conflict: bool,
    precedes: bool,
    first_before: bool,
    second_after: bool,
) -> OrderAnswer {
    if conflict {
        OrderAnswer::Inconsistent
    } else if precedes | (first_before & second_after) {
        OrderAnswer::PrecedesOrEquals
    } else if first_before | second_after {
        OrderAnswer::PrefixOnly
    } else {
        OrderAnswer::Unforced
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct RouteSummary {
    present: bool,
    omitted: bool,
    starts: bool,
    rival: bool,
}

fn include_route(prior: RouteSummary, present: bool, starts: bool, rival: bool) -> RouteSummary {
    RouteSummary {
        present: prior.present | present,
        omitted: prior.omitted | !present,
        starts: prior.starts | starts,
        rival: prior.rival | rival,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StepRole {
    NoRoute,
    Absent,
    OptionalLater,
    OptionalCanStart,
    NecessaryLater,
    NecessaryCanStart,
    NecessaryFirst,
}

/// «τὸ ἔσχατον ἐν τῇ ἀναλύσει πρῶτον εἶναι ἐν τῇ γενέσει» (Γ.3 1112b20-24).
fn assess_step(summary: RouteSummary) -> StepRole {
    if !summary.present {
        if summary.omitted {
            StepRole::Absent
        } else {
            StepRole::NoRoute
        }
    } else if summary.omitted {
        if summary.starts {
            StepRole::OptionalCanStart
        } else {
            StepRole::OptionalLater
        }
    } else if !summary.starts {
        StepRole::NecessaryLater
    } else if summary.rival {
        StepRole::NecessaryCanStart
    } else {
        StepRole::NecessaryFirst
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Starters {
    None,
    Sole(u32),
    Several,
}

/// Πότερον εἷς μόνος τῶν λοιπῶν δύναται πρῶτος εἶναι;
fn include_starter(prior: Starters, step: u32, remaining: bool) -> Starters {
    if !remaining {
        return prior;
    }
    match prior {
        Starters::None => Starters::Sole(step),
        Starters::Sole(other) if step == other => prior,
        Starters::Sole(_) | Starters::Several => Starters::Several,
    }
}

#[cfg(test)]
#[path = "readings/order/mod.rs"]
mod order;

/// Εἰ τρία ἢ ἐλάττω ᾖ τὰ δυνατὰ πρῶτα, πάντα ἐν ταῖς ὀκτὼ τάξεσι φαίνεται.
/// Ὁ μὲν πρῶτος τόπος κοινός, τῶν δ᾽ ἄλλων ἑπτὰ τρεῖς καθ᾽ ἑκάστην στήλην.
fn starter_masks() -> [u32; 8] {
    [
        0xffff_ffff,
        0x44b1_2cb7,
        0x8952_555b,
        0x1264_9a6d,
        0x2388_e38e,
        0x3c0f_03f0,
        0xc00f_fc00,
        0xfff0_0000,
    ]
}

fn first_under(mask: u32, first: u32, step: u32) -> u32 {
    if (step ^ mask) > (first ^ mask) {
        step
    } else {
        first
    }
}

/// Ἄλλο τὸ καθ᾽ ἕκαστον, ἄλλο τὸ κοινὸν ὄνομα (Γ.1 1111a1-7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LabelPair {
    action: u32,
    route: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinkEvidence {
    Excluded,
    Open,
    Established,
}

/// Ἐπανόδου μὴ οὔσης, οὐκ ἔστιν ἀνταλλάξαι τὰ μαρτυρούμενα.
fn assess_link(admitted: bool, returns: bool, isolated: bool) -> LinkEvidence {
    if !admitted || !returns {
        LinkEvidence::Excluded
    } else if isolated {
        LinkEvidence::Established
    } else {
        LinkEvidence::Open
    }
}

/// Μεγίστου μὲν ζητουμένου τὰ αὐτά, ἐλαχίστου δὲ τὰ ἄλλα ἀριθμοῦμεν.
fn count_pair(pair: LabelPair, action: u32, route: u32, positive: bool) -> bool {
    ((pair.action == action) & (pair.route == route)) == positive
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CountAudit {
    maximum: bool,
    fixed: bool,
}

/// Πρὸς μὲν τὸ μέγιστον ἀρκεῖ τὸ μὴ ὑπερέχειν, πρὸς δὲ τὸ ἀεὶ ἴσον
/// ἰσότητος δεῖ καθ᾽ ἑκάστην τῶν δυνατῶν ἀνταλλαγῶν.
#[allow(clippy::cast_lossless, reason = "ῥητὴ μεταβολὴ μεγέθους ἐν τῇ ἐξαγωγῇ")]
fn audit_exchange(
    prior: CountAudit,
    supported: bool,
    source: u32,
    target: u32,
    chosen: bool,
    offered: bool,
) -> CountAudit {
    let before = target as u64 + if chosen { 1 } else { 0 };
    let after = source as u64 + if offered { 1 } else { 0 };
    CountAudit {
        maximum: prior.maximum & (after <= before),
        fixed: prior.fixed & (!supported | (after == before)),
    }
}
