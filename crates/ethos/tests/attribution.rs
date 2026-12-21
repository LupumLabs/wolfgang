//! Πεπερασμένη ἰδία πεῖρα τῶν ἀναφερομένων λόγων καὶ τῶν ὡρισμένων
//! ἐκτιμήσεων (RQ17 §6, §7, §10). Ἐκτὸς παντὸς δημοσίου κριτοῦ· οὐδὲν
//! δημόσιον εἶδος, οὐδεμία κρίσις (P-13 προτεινόμενον, R-45). Αἱ σφραγῖδες
//! καὶ αἱ κλεῖδες σύμβολα `u8` ἐν 0..64.

/// Ἡ βάσις ἣν ἡ πηγὴ λέγεται ἔχειν (RQ17 §6.3)· τὸ `Perceived` ὅτι ἡ πηγὴ
/// αἴσθησιν φάσκει, οὐχ ὅτι τὸ σύστημα εἶδεν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Basis {
    Perceived,
    Received,
    Interpreted,
    Unspecified,
}

/// Στιγμή, διάστημα, ἢ ἀόριστον· δηλούμενον, οὐ μετρούμενον.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Time {
    At(u8),
    Between(u8, u8),
    Unspecified,
}

/// Κλεὶς ἢ ῥητῶς ἄγνωστος πηγή· τὸ ἄγνωστον οὐ πλαστὴ ταὐτότης.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Source {
    Key(u8),
    Unknown,
}

/// Ἓν ὡρισμένον λεχθέν. Τὸ `NoAccountOffered` κοινὸν λεχθέν ἐστιν ὃ πηγὴ
/// δύναται λέγειν, οὐδέποτε τιμὴ τοῦ πλέγματος (RQ17 H5).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Claim {
    AppetiteContrary,
    AppetiteConcordant,
    ReasonGuided,
    ReasonNotGuiding,
    NoAccountOffered,
}

/// Ἀναφερόμενος λόγος: ὅτι ἡ πηγὴ λέγεται ἓν λεχθὲν φάσκειν (RQ17 §6.3).
///
/// Οὐ φέρει διάταγμα τοῦ πειράζοντος, οὐ βεβαιωθὲν κίνητρον, οὐκ ἀλήθειαν
/// οὐδ' εἰλικρίνειαν, οὐ τάξιν, οὐ πίστεως ἀριθμόν, οὐ πάθους ἄθροισμα, οὐκ
/// ἤθους μεταβολήν, οὐ κρίσεως προορισμόν. Ἡ σφραγὶς τοῦ γράψαντος τὴν
/// δήλωσιν βεβαιοῖ, οὐ τὸ τῆς πηγῆς λεχθέν (§6.1)· `endorsed` ἐπικύρωσις
/// τῆς πηγῆς ἐπὶ τῷ αὐτῷ φορτίῳ, οὐκ ἀκρίβεια (R-45).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Account {
    seal: u8,
    context: u8,
    source: Source,
    target: u8,
    claim: Claim,
    described: Time,
    stated: Time,
    basis: Basis,
    endorsed: bool,
}

/// Ἡ περιγραφικὴ ὄψις τοῦ ζητήματος.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Aspect {
    Appetite,
    Guidance,
}

/// Τὸ ζήτημα· κατὰ πεδίον ἴσον ἢ ἕτερον (§6.2). Τὰ τεκμήρια καὶ τὸ
/// συμπέρασμα ἐκτὸς τῆς ταὐτότητος, ὥστε ἀναθεώρησις τὸ αὐτὸ ζητεῖν.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Issue {
    target: u8,
    aspect: Aspect,
    interval: Time,
}

/// Ὅτι δήλωσις ἐγένετο, ἢ ἀναιρετὴ βοήθεια τῷ περιεχομένῳ (§6.4). Ἡ
/// σύνθεσις τυπική (§9): συμπέρασμα περὶ ἀναφορᾶς μόνας ἀναφορᾶς προτάσεις
/// λύει, καὶ τὸ «κ λέγει ὅτι σ εἶπε π» οὐδέποτε εἰς «σ εἶδε π» συμπίπτει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    DeclarationMade,
    DefeasibleSupport,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct EvidenceUse {
    seal: u8,
    role: Role,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PremiseKind {
    Trust,
    Interpretation,
    Bridge,
}

/// Πρότασις ἢ ἠρεισμένη ἢ ὡς ἐλλείπουσα σεσημειωμένη. Ἡ `Interpretation`
/// ἠρεισμένη ὅτι αἱ τῆς ἀναγνώσεως σημαντικαὶ προτάσεις εἴρηνται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Premise {
    kind: PremiseKind,
    grounded: bool,
}

/// Ἡ ἀνάγνωσις τῆς ὀρέξεως (RQ20 §1, §15)· `Strict` ἡ ἀκριβὴς καὶ
/// προεπιλεγμένη, `Developmental` ἡ παραλλαγὴ (a), `Residue` ἡ (b), ἣ
/// λοιπὴν ἐναντίαν ἐπιθυμίαν δέχεται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AppetiteReading {
    Strict,
    Developmental,
    Residue,
}

/// Ἡ ἀνάγνωσις τοῦ κινήτρου ἐν ταῖς διὰ ζημίαν περιπτώσεσιν (RQ20 §15),
/// χωρὶς πάσης πολιτείας ἀποφάνσεως.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MotiveReading {
    Minimal,
    Demanding,
}

/// Ἡ ἀνάγνωσις μέρος τῆς ταὐτότητος (RQ20 §3, §14)· ἡ ἀντίπαλος ἄλλη
/// ἐκτίμησίς ἐστιν, οὐ τεκμήριον οὐδὲ σημεῖον.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Reading {
    appetite: AppetiteReading,
    motive: MotiveReading,
}

/// Θετικὴ ὁδός, ἀντίθεσις, ἢ ὑποτομή, ἑκάστη ὁδοῦ δείκτην στοχαζομένη
/// (§8, Pollock).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Consideration {
    Support(u8),
    Rebut(u8),
    Undercut(u8),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Conclusion {
    Supported(Claim),
    Suspended,
}

/// Ὡρισμένη ἐκτίμησις: πῶς μία κλεὶς ἓν ζήτημα ἐκτιμᾷ (§6.4). Τὸ σχῆμα
/// (`profile`) καὶ ἡ ἐπιγραφὴ (`label`) παράγωγα, οὐδέποτε ἀποκείμενα. Νέα
/// τεκμήρια ὑπὸ τῇ αὐτῇ ἀναγνώσει ἀναθεωροῦσιν· αἱ πρότεραι μένουσιν (RQ20
/// §14).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Assessment {
    seal: u8,
    assessor: u8,
    context: u8,
    policy: u8,
    reading: Reading,
    issue: Issue,
    stated: Time,
    conclusion: Conclusion,
    evidence: [EvidenceUse; 4],
    evidence_used: u8,
    premises: [Premise; 4],
    premises_used: u8,
    considerations: [Consideration; 4],
    considerations_used: u8,
    supersedes: [u8; 2],
    supersedes_used: u8,
}

/// Τὰ τέσσαρα ἀνηγμένα λεχθέντα (RQ22 §1)· τὸ `NoAccountOffered` τῷ τύπῳ
/// ἐκτός, ὥστε οὐδεμία ἕξις ἐκ σιωπῆς.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Lifted {
    ReasonGuided,
    ReasonNotGuiding,
    AppetiteContrary,
    AppetiteConcordant,
}

/// Αἱ τῆς μονιμότητος ὑποχρεώσεις (RQ22 §7, N4).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stability {
    Continuity,
    TemporalComparison,
}

/// Αἱ τῆς τελειότητος, χωρὶς τῆς μονιμότητος (RQ22 §7, N6)· ἡ φρόνησις
/// προαιρετική.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Completeness {
    Knowledge,
    Choice,
    OwnSake,
    FittingReason,
    Affective,
    PracticalWisdom,
}

/// Αἱ ζῶσαι ἀντίπαλοι ἐξηγήσεις (RQ22 §7 N5, §8).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Rival {
    Mask,
    Mimic,
    Fink,
}

/// Ὑποχρέωσις ὀνομαστή (RQ22 §7, N3)· ἡ τῆς καλύψεως σύμβολον ὃ ἡ πολιτεία
/// ὀνομάζει.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Obligation {
    Coverage(u8),
    Stability(Stability),
    Completeness(Completeness),
    Rival(Rival),
}

/// Ὃ ὁ μάρτυς ὀνομάζει (RQ22 §8): ἐκτίμησιν ἐπεισοδίου, λόγον συγκρούσεως,
/// ἀντίθεσιν ἄνευ ζημίας, ἢ λόγον πρό, κατά, μετά.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ground {
    Episode,
    ConflictAccount,
    SanctionAbsent,
    Before,
    During,
    After,
}

/// Μάρτυς ὑποχρεώσεως· ὁ ἀνέρειστος κενὸν ῥητόν, οὐκ ἀρνητικὸν παράδειγμα
/// (RQ22 §7, N3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Witness {
    obligation: Obligation,
    ground: Ground,
    seal: u8,
    grounded: bool,
}

/// Τὸ ζήτημα τῆς ἕξεως (RQ22 §10.1): πράττων, ὄψις, πεδίον καὶ πλαίσιον ὡς
/// σφραγῖδες, διάστημα.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct StandingIssue {
    target: u8,
    aspect: Aspect,
    domain: u8,
    frame: u8,
    interval: Time,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StandingConclusion {
    Lifted(Lifted),
    Suspended,
}

/// Τί ἡ ὄψις φάσκει (RQ25 §1.2, §10)· ὑπογεγραμμένον, ἵνα αἱ τρεῖς τῆς
/// παραλείψεως ἀποφάνσεις μὴ ταὐτὸ σημαίνωσιν. `RawHoldings` πάντα τὰ τότε
/// κείμενα καὶ αὐτάρκη· `SelectedEvidence` τὰ ἐπιλεχθέντα καὶ αὐτάρκη·
/// `RawPlusClosure` τὰ κείμενα, ὧν τὰ ἐκκρεμῆ ὁρατὰ μένει. Οὐδεὶς ὁρίζεται
/// κύριος· ὁ κύριος ἀποφαίνεται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ViewMode {
    RawHoldings,
    SelectedEvidence,
    RawPlusClosure,
}

/// Ἐκτίμησις ἕξεως, τέταρτον εἶδος ἀναγραφῆς (RQ22 §10.1). Ἡ `view` ἡ
/// πεπερασμένη ὄψις τῶν τεκμηρίων ἐν τῇ δηλώσει: αἱ σφραγῖδες ἃς ὁ ἐκδοὺς
/// ἐξελέξατο (RQ25 §1.2), ὁ δὲ `mode` τί φάσκει περὶ αὐτῶν, τὸ δὲ `cutoff` τὸ
/// ὅριον αὐτῆς· ἡ ἐπιγραφὴ παράγωγος. Ὑπὸ τὸ `stamp_profile` ὁ ἐπαληθεύων τὰς
/// σημειώσεις τῶν ὁρωμένων πρὸς τὴν τῆς ἐκτιμήσεως αὐτῆς κρίνει· ἀριθμὸς
/// ὑπογεγραμμένος οὐδείς, ἐπεὶ ὁ ἐκδοὺς τὴν ἰδίαν σημείωσιν πρὸ τῆς προσθήκης
/// οὐκ οἶδεν (RQ25 §3.6, RQ29). Ἡ `continuation` τοῦ προτέρου διαστήματος, οὐ
/// διαδοχή (§10.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct StandingRecord {
    seal: u8,
    assessor: u8,
    policy: u8,
    reading: Reading,
    issue: StandingIssue,
    view: [bool; 64],
    mode: ViewMode,
    stamp_profile: bool,
    cutoff: Time,
    stated: Time,
    conclusion: StandingConclusion,
    witnesses: [Witness; 6],
    witnesses_used: u8,
    evidence: [EvidenceUse; 4],
    evidence_used: u8,
    premises: [Premise; 4],
    premises_used: u8,
    considerations: [Consideration; 4],
    considerations_used: u8,
    supersedes: [u8; 2],
    supersedes_used: u8,
    continuation: Option<u8>,
}

/// Τέσσαρα μόνα· οὐδεὶς κατασκευαστὴς διατάγματος (§12; RQ22 §10).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Slot {
    Empty,
    Account(Account),
    Assessment(Assessment),
    Standing(StandingRecord),
}

/// Αὐξανόμενον σύνολον κατὰ σφραγῖδα (§10.1)· ἡ θέσις ἡ σφραγίς.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Store {
    slots: [Slot; 64],
}

/// Αἱ τοῦ προσθέτοντος σημειώσεις χρόνου, παρὰ τὸ ἀπόθεμα καὶ οὐδέποτε ἐν τῇ
/// θέσει (RQ25 §3.6)· οὐ τάξις αἰτίας, οὐδὲ ἰσότητος λύσις.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Stamps([u8; 64]);

/// Ῥοή: κλεὶς τοῦ ἐκτιμῶντος, ζήτημα, πολιτεία, ἀνάγνωσις (§10.2; RQ20 §3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Stream {
    assessor: u8,
    issue: Issue,
    policy: u8,
    reading: Reading,
}

/// Αἱ τρεῖς παρουσίαι (§7.1)· σύνοψις παράγωγος, οὐ κρίσις.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Profile {
    support: bool,
    rebutter: bool,
    undercutter: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Label {
    Supported,
    Contested,
    Undetermined,
}

/// Ῥοὴ ἕξεως: ἐκτιμῶν, πολιτεία, ἀνάγνωσις, ζήτημα (RQ22 §10, P3, P8)·
/// οὐδέποτε ῥοὴ ἐπεισοδίων.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct StandingStream {
    assessor: u8,
    policy: u8,
    reading: Reading,
    issue: StandingIssue,
}

/// Αἱ ὑπὸ τῆς πολιτείας ἀπαιτούμεναι ὑποχρεώσεις (RQ22 §7.3)· ἡ τελειότης
/// ἀπαιτεῖται μόνον ὅταν τὸ συμπέρασμα αὐτῆς δέηται.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PolicyRequirements {
    coverage: [bool; 4],
    stability: [bool; 2],
    completeness: [bool; 6],
    rivals: [bool; 3],
}

/// Ὅσα ἡ ἄδεια ὁρᾷ (RQ22 §10.1): τὰ ἔγκυρα ἐν τῷ ἀποθέματι τῷ εἰς τὴν ὄψιν
/// περιωρισμένῳ, καὶ αἱ ὑπογραφαί.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Window {
    seen: [bool; 64],
    signed: Seals,
}

/// Τὸ μόνον σημεῖον ὅπου ἡ ἐπαλήθευσις κόπτεται, ὡς τὸ `Ἔνδοξον` ὑπὸ τοῦ
/// `ἐξετάσαι` μόνου. Ἐν δημοσίοις ἀναγραφαῖς τοῦτο ἓν τῶν δύο ὁρίων τοῦ
/// πέμπτου ἀμεταβλήτου ἔσται ἢ τροποποίησις αὐτοῦ.
mod mint {
    use super::{Assessment, StandingRecord, commit, same_table};

    /// Ἀντὶ τῆς ἐπαληθεύσεως ὑπογραφῆς· τὸ `verified` ὁ δοκιμαστὴς τίθησιν, ἡ
    /// δὲ `commitment` ὃ ἡ ὑπογραφὴ τῆς ὄψεως δεσμεύει (RQ25 §4.3).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct KeyWitness {
        pub key: u8,
        pub verified: bool,
        pub commitment: [bool; 64],
    }

    /// Ἐπαληθευμένη ἐκτίμησις· τὸ πεδίον ἴδιον, ὥστε μόνον τὸ `examine`
    /// κατασκευάζει.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Signed(Assessment);

    /// Αἱ ἐπαληθευμέναι σφραγῖδες· μόνον ἐκ `Signed` σημειοῦνται. Ἡ σφραγὶς
    /// ἓν περιεχόμενον δεσμεύει (§10.1, ὑπόθεσις τῆς παραδοχῆς).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Seals([bool; 64]);

    pub fn examine(assessment: Assessment, witness: KeyWitness) -> Option<Signed> {
        if witness.verified && witness.key == assessment.assessor {
            Some(Signed(assessment))
        } else {
            None
        }
    }

    pub fn unsigned() -> Seals {
        Seals([false; 64])
    }

    pub fn mark(seals: Seals, signed: Signed) -> Seals {
        let seal = signed.0.seal;
        if seal >= 64 {
            return seals;
        }
        let mut bits = seals.0;
        bits[seal as usize] = true;
        Seals(bits)
    }

    pub fn signed_at(seals: &Seals, seal: u8) -> bool {
        seal < 64 && seals.0[seal as usize]
    }

    pub fn assessment(signed: Signed) -> Assessment {
        signed.0
    }

    /// Ἐπαληθευμένη ἐκτίμησις ἕξεως (RQ22 §10.1)· ἡ αὐτὴ θύρα, καὶ ἡ ὑπογραφὴ
    /// τὴν ὄψιν δεσμεύει (RQ25 §4.3).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct SignedStanding(StandingRecord);

    pub fn examine_standing(
        standing: StandingRecord,
        witness: KeyWitness,
    ) -> Option<SignedStanding> {
        if witness.verified
            && witness.key == standing.assessor
            && same_table(&witness.commitment, &commit(&standing.view), 0)
        {
            Some(SignedStanding(standing))
        } else {
            None
        }
    }

    pub fn mark_standing(seals: Seals, signed: SignedStanding) -> Seals {
        let seal = signed.0.seal;
        if seal >= 64 {
            return seals;
        }
        let mut bits = seals.0;
        bits[seal as usize] = true;
        Seals(bits)
    }

    pub fn standing(signed: SignedStanding) -> StandingRecord {
        signed.0
    }

    fn mask_from(bits: [bool; 64], view: &[bool; 64], index: u8) -> [bool; 64] {
        if index >= 64 {
            return bits;
        }
        let mut next = bits;
        next[index as usize] = bits[index as usize] && view[index as usize];
        mask_from(next, view, index + 1)
    }

    /// Μόναι αἱ ἐν τῇ ὄψει ὑπογραφαί· ἀφαιρεῖ, οὐδέποτε προστίθησιν.
    pub fn masked(seals: Seals, view: &[bool; 64]) -> Seals {
        Seals(mask_from(seals.0, view, 0))
    }
}

use mint::Seals;

fn present(slot: Slot) -> bool {
    !matches!(slot, Slot::Empty)
}

fn seal_of(slot: Slot) -> Option<u8> {
    match slot {
        Slot::Empty => None,
        Slot::Account(account) => Some(account.seal),
        Slot::Assessment(assessment) => Some(assessment.seal),
        Slot::Standing(standing) => Some(standing.seal),
    }
}

// Ἐξ ἀριστερῶν· ἐπὶ ἀσυμφώνῳ τὸ ἤδη κείμενον μένει.
fn merge_slot(left: Slot, right: Slot) -> Slot {
    match left {
        Slot::Empty => right,
        Slot::Account(_) | Slot::Assessment(_) | Slot::Standing(_) => left,
    }
}

fn same_time(left: Time, right: Time) -> bool {
    match left {
        Time::At(x) => match right {
            Time::At(y) => x == y,
            Time::Between(_, _) | Time::Unspecified => false,
        },
        Time::Between(a, b) => match right {
            Time::Between(c, d) => a == c && b == d,
            Time::At(_) | Time::Unspecified => false,
        },
        Time::Unspecified => matches!(right, Time::Unspecified),
    }
}

fn same_source(left: Source, right: Source) -> bool {
    match left {
        Source::Key(x) => match right {
            Source::Key(y) => x == y,
            Source::Unknown => false,
        },
        Source::Unknown => matches!(right, Source::Unknown),
    }
}

fn same_claim(left: Claim, right: Claim) -> bool {
    match left {
        Claim::AppetiteContrary => matches!(right, Claim::AppetiteContrary),
        Claim::AppetiteConcordant => matches!(right, Claim::AppetiteConcordant),
        Claim::ReasonGuided => matches!(right, Claim::ReasonGuided),
        Claim::ReasonNotGuiding => matches!(right, Claim::ReasonNotGuiding),
        Claim::NoAccountOffered => matches!(right, Claim::NoAccountOffered),
    }
}

fn same_basis(left: Basis, right: Basis) -> bool {
    match left {
        Basis::Perceived => matches!(right, Basis::Perceived),
        Basis::Received => matches!(right, Basis::Received),
        Basis::Interpreted => matches!(right, Basis::Interpreted),
        Basis::Unspecified => matches!(right, Basis::Unspecified),
    }
}

fn same_account(left: Account, right: Account) -> bool {
    left.seal == right.seal
        && left.context == right.context
        && same_source(left.source, right.source)
        && left.target == right.target
        && same_claim(left.claim, right.claim)
        && same_time(left.described, right.described)
        && same_time(left.stated, right.stated)
        && same_basis(left.basis, right.basis)
        && left.endorsed == right.endorsed
}

fn same_aspect(left: Aspect, right: Aspect) -> bool {
    match left {
        Aspect::Appetite => matches!(right, Aspect::Appetite),
        Aspect::Guidance => matches!(right, Aspect::Guidance),
    }
}

fn same_issue(left: Issue, right: Issue) -> bool {
    left.target == right.target
        && same_aspect(left.aspect, right.aspect)
        && same_time(left.interval, right.interval)
}

fn same_use(left: EvidenceUse, right: EvidenceUse) -> bool {
    left.seal == right.seal
        && match left.role {
            Role::DeclarationMade => matches!(right.role, Role::DeclarationMade),
            Role::DefeasibleSupport => matches!(right.role, Role::DefeasibleSupport),
        }
}

fn same_premise(left: Premise, right: Premise) -> bool {
    left.grounded == right.grounded
        && match left.kind {
            PremiseKind::Trust => matches!(right.kind, PremiseKind::Trust),
            PremiseKind::Interpretation => matches!(right.kind, PremiseKind::Interpretation),
            PremiseKind::Bridge => matches!(right.kind, PremiseKind::Bridge),
        }
}

fn same_appetite_reading(left: AppetiteReading, right: AppetiteReading) -> bool {
    match left {
        AppetiteReading::Strict => matches!(right, AppetiteReading::Strict),
        AppetiteReading::Developmental => matches!(right, AppetiteReading::Developmental),
        AppetiteReading::Residue => matches!(right, AppetiteReading::Residue),
    }
}

fn same_motive_reading(left: MotiveReading, right: MotiveReading) -> bool {
    match left {
        MotiveReading::Minimal => matches!(right, MotiveReading::Minimal),
        MotiveReading::Demanding => matches!(right, MotiveReading::Demanding),
    }
}

fn same_reading(left: Reading, right: Reading) -> bool {
    same_appetite_reading(left.appetite, right.appetite)
        && same_motive_reading(left.motive, right.motive)
}

fn same_consideration(left: Consideration, right: Consideration) -> bool {
    match left {
        Consideration::Support(x) => match right {
            Consideration::Support(y) => x == y,
            Consideration::Rebut(_) | Consideration::Undercut(_) => false,
        },
        Consideration::Rebut(x) => match right {
            Consideration::Rebut(y) => x == y,
            Consideration::Support(_) | Consideration::Undercut(_) => false,
        },
        Consideration::Undercut(x) => match right {
            Consideration::Undercut(y) => x == y,
            Consideration::Support(_) | Consideration::Rebut(_) => false,
        },
    }
}

fn same_conclusion(left: Conclusion, right: Conclusion) -> bool {
    match left {
        Conclusion::Supported(x) => match right {
            Conclusion::Supported(y) => same_claim(x, y),
            Conclusion::Suspended => false,
        },
        Conclusion::Suspended => matches!(right, Conclusion::Suspended),
    }
}

fn same_evidence(left: [EvidenceUse; 4], right: [EvidenceUse; 4]) -> bool {
    same_use(left[0], right[0])
        && same_use(left[1], right[1])
        && same_use(left[2], right[2])
        && same_use(left[3], right[3])
}

fn same_premises(left: [Premise; 4], right: [Premise; 4]) -> bool {
    same_premise(left[0], right[0])
        && same_premise(left[1], right[1])
        && same_premise(left[2], right[2])
        && same_premise(left[3], right[3])
}

fn same_considerations(left: [Consideration; 4], right: [Consideration; 4]) -> bool {
    same_consideration(left[0], right[0])
        && same_consideration(left[1], right[1])
        && same_consideration(left[2], right[2])
        && same_consideration(left[3], right[3])
}

fn same_assessment(left: Assessment, right: Assessment) -> bool {
    left.seal == right.seal
        && left.assessor == right.assessor
        && left.context == right.context
        && left.policy == right.policy
        && same_reading(left.reading, right.reading)
        && same_issue(left.issue, right.issue)
        && same_time(left.stated, right.stated)
        && same_conclusion(left.conclusion, right.conclusion)
        && same_evidence(left.evidence, right.evidence)
        && left.evidence_used == right.evidence_used
        && same_premises(left.premises, right.premises)
        && left.premises_used == right.premises_used
        && same_considerations(left.considerations, right.considerations)
        && left.considerations_used == right.considerations_used
        && left.supersedes[0] == right.supersedes[0]
        && left.supersedes[1] == right.supersedes[1]
        && left.supersedes_used == right.supersedes_used
}

fn same_lifted(left: Lifted, right: Lifted) -> bool {
    match left {
        Lifted::ReasonGuided => matches!(right, Lifted::ReasonGuided),
        Lifted::ReasonNotGuiding => matches!(right, Lifted::ReasonNotGuiding),
        Lifted::AppetiteContrary => matches!(right, Lifted::AppetiteContrary),
        Lifted::AppetiteConcordant => matches!(right, Lifted::AppetiteConcordant),
    }
}

fn same_stability(left: Stability, right: Stability) -> bool {
    match left {
        Stability::Continuity => matches!(right, Stability::Continuity),
        Stability::TemporalComparison => matches!(right, Stability::TemporalComparison),
    }
}

fn same_completeness(left: Completeness, right: Completeness) -> bool {
    match left {
        Completeness::Knowledge => matches!(right, Completeness::Knowledge),
        Completeness::Choice => matches!(right, Completeness::Choice),
        Completeness::OwnSake => matches!(right, Completeness::OwnSake),
        Completeness::FittingReason => matches!(right, Completeness::FittingReason),
        Completeness::Affective => matches!(right, Completeness::Affective),
        Completeness::PracticalWisdom => matches!(right, Completeness::PracticalWisdom),
    }
}

fn same_rival(left: Rival, right: Rival) -> bool {
    match left {
        Rival::Mask => matches!(right, Rival::Mask),
        Rival::Mimic => matches!(right, Rival::Mimic),
        Rival::Fink => matches!(right, Rival::Fink),
    }
}

fn same_obligation(left: Obligation, right: Obligation) -> bool {
    match left {
        Obligation::Coverage(x) => match right {
            Obligation::Coverage(y) => x == y,
            Obligation::Stability(_) | Obligation::Completeness(_) | Obligation::Rival(_) => false,
        },
        Obligation::Stability(x) => match right {
            Obligation::Stability(y) => same_stability(x, y),
            Obligation::Coverage(_) | Obligation::Completeness(_) | Obligation::Rival(_) => false,
        },
        Obligation::Completeness(x) => match right {
            Obligation::Completeness(y) => same_completeness(x, y),
            Obligation::Coverage(_) | Obligation::Stability(_) | Obligation::Rival(_) => false,
        },
        Obligation::Rival(x) => match right {
            Obligation::Rival(y) => same_rival(x, y),
            Obligation::Coverage(_) | Obligation::Stability(_) | Obligation::Completeness(_) => {
                false
            }
        },
    }
}

fn same_ground(left: Ground, right: Ground) -> bool {
    match left {
        Ground::Episode => matches!(right, Ground::Episode),
        Ground::ConflictAccount => matches!(right, Ground::ConflictAccount),
        Ground::SanctionAbsent => matches!(right, Ground::SanctionAbsent),
        Ground::Before => matches!(right, Ground::Before),
        Ground::During => matches!(right, Ground::During),
        Ground::After => matches!(right, Ground::After),
    }
}

fn same_witness(left: Witness, right: Witness) -> bool {
    same_obligation(left.obligation, right.obligation)
        && same_ground(left.ground, right.ground)
        && left.seal == right.seal
        && left.grounded == right.grounded
}

fn same_witnesses(left: [Witness; 6], right: [Witness; 6]) -> bool {
    same_witness(left[0], right[0])
        && same_witness(left[1], right[1])
        && same_witness(left[2], right[2])
        && same_witness(left[3], right[3])
        && same_witness(left[4], right[4])
        && same_witness(left[5], right[5])
}

fn same_standing_issue(left: StandingIssue, right: StandingIssue) -> bool {
    left.target == right.target
        && same_aspect(left.aspect, right.aspect)
        && left.domain == right.domain
        && left.frame == right.frame
        && same_time(left.interval, right.interval)
}

fn same_standing_conclusion(left: StandingConclusion, right: StandingConclusion) -> bool {
    match left {
        StandingConclusion::Lifted(x) => match right {
            StandingConclusion::Lifted(y) => same_lifted(x, y),
            StandingConclusion::Suspended => false,
        },
        StandingConclusion::Suspended => matches!(right, StandingConclusion::Suspended),
    }
}

// Κατὰ πεδίον, οὐ διὰ τοῦ `Option::is_none`, ὅπως ἡ ἐξαγωγὴ τὸ σῶμα ἔχῃ.
#[allow(clippy::redundant_pattern_matching)]
fn same_continuation(left: Option<u8>, right: Option<u8>) -> bool {
    match left {
        Some(x) => match right {
            Some(y) => x == y,
            None => false,
        },
        None => match right {
            Some(_) => false,
            None => true,
        },
    }
}

fn same_view_mode(left: ViewMode, right: ViewMode) -> bool {
    match left {
        ViewMode::RawHoldings => matches!(right, ViewMode::RawHoldings),
        ViewMode::SelectedEvidence => matches!(right, ViewMode::SelectedEvidence),
        ViewMode::RawPlusClosure => matches!(right, ViewMode::RawPlusClosure),
    }
}

fn same_standing(left: StandingRecord, right: StandingRecord) -> bool {
    left.seal == right.seal
        && left.assessor == right.assessor
        && left.policy == right.policy
        && same_reading(left.reading, right.reading)
        && same_standing_issue(left.issue, right.issue)
        && same_table(&left.view, &right.view, 0)
        && same_view_mode(left.mode, right.mode)
        && left.stamp_profile == right.stamp_profile
        && same_time(left.cutoff, right.cutoff)
        && same_time(left.stated, right.stated)
        && same_standing_conclusion(left.conclusion, right.conclusion)
        && same_witnesses(left.witnesses, right.witnesses)
        && left.witnesses_used == right.witnesses_used
        && same_evidence(left.evidence, right.evidence)
        && left.evidence_used == right.evidence_used
        && same_premises(left.premises, right.premises)
        && left.premises_used == right.premises_used
        && same_considerations(left.considerations, right.considerations)
        && left.considerations_used == right.considerations_used
        && left.supersedes[0] == right.supersedes[0]
        && left.supersedes[1] == right.supersedes[1]
        && left.supersedes_used == right.supersedes_used
        && same_continuation(left.continuation, right.continuation)
}

fn same_slot(left: Slot, right: Slot) -> bool {
    match left {
        Slot::Empty => matches!(right, Slot::Empty),
        Slot::Account(x) => match right {
            Slot::Account(y) => same_account(x, y),
            Slot::Empty | Slot::Assessment(_) | Slot::Standing(_) => false,
        },
        Slot::Assessment(x) => match right {
            Slot::Assessment(y) => same_assessment(x, y),
            Slot::Empty | Slot::Account(_) | Slot::Standing(_) => false,
        },
        Slot::Standing(x) => match right {
            Slot::Standing(y) => same_standing(x, y),
            Slot::Empty | Slot::Account(_) | Slot::Assessment(_) => false,
        },
    }
}

// Ἡ σφραγὶς ἤδη κειμένη ἄλλο φέρει· ἡ εἰσαγωγὴ οὐδὲν μεταβάλλει (§10.1).
fn conflict(store: &Store, slot: Slot) -> bool {
    match seal_of(slot) {
        None => false,
        Some(seal) => {
            if seal >= 64 {
                return false;
            }
            let kept = store.slots[seal as usize];
            present(kept) && !same_slot(kept, slot)
        }
    }
}

fn insert(store: Store, slot: Slot) -> Store {
    match seal_of(slot) {
        None => store,
        Some(seal) => {
            if seal >= 64 {
                return store;
            }
            let mut inserted = store;
            inserted.slots[seal as usize] = merge_slot(store.slots[seal as usize], slot);
            inserted
        }
    }
}

fn merge_from(left: Store, right: &Store, index: u8) -> Store {
    if index >= 64 {
        return left;
    }
    let mut merged = left;
    merged.slots[index as usize] =
        merge_slot(left.slots[index as usize], right.slots[index as usize]);
    merge_from(merged, right, index + 1)
}

fn merge(a: Store, b: Store) -> Store {
    merge_from(a, &b, 0)
}

fn conflicts_from(left: &Store, right: &Store, index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    let kept = left.slots[index as usize];
    let other = right.slots[index as usize];
    if present(kept) && present(other) && !same_slot(kept, other) {
        return true;
    }
    conflicts_from(left, right, index + 1)
}

fn conflicts(a: Store, b: Store) -> bool {
    conflicts_from(&a, &b, 0)
}

fn ready(table: &[bool; 64], seal: u8) -> bool {
    seal < 64 && table[seal as usize]
}

// Ἡ θέσις `position` ἢ ἀχρησιμοποίητος ἢ ἤδη δεκτή.
fn cites(table: &[bool; 64], seal: u8, used: u8, position: u8) -> bool {
    used <= position || ready(table, seal)
}

// Ὁ ἠρεισμένος μάρτυς ἤδη δεκτὸν ὀνομάζει· τὸ κενὸν οὐδὲν (RQ22 P4).
fn grounds(table: &[bool; 64], w: Witness, used: u8, position: u8) -> bool {
    used <= position || !w.grounded || ready(table, w.seal)
}

// Τὸ πρότερον λήγει πρὶν ἄρχεσθαι τὸ ὕστερον, ἀμφότερα ὀρθά· τὸ ἀόριστον
// οὐδέποτε (RQ22 §10.2).
fn precedes(earlier: Time, later: Time) -> bool {
    match earlier {
        Time::At(x) => match later {
            Time::At(y) => x < y,
            Time::Between(c, d) => c <= d && x < c,
            Time::Unspecified => false,
        },
        Time::Between(a, b) => match later {
            Time::At(y) => a <= b && b < y,
            Time::Between(c, d) => a <= b && c <= d && b < c,
            Time::Unspecified => false,
        },
        Time::Unspecified => false,
    }
}

// Ἡ συνέχεια ἔγκυρον ἕξεως ὀνομάζει τοῦ αὐτοῦ ἐκτιμῶντος, πολιτείας,
// ἀναγνώσεως, πράττοντος, ὄψεως, πεδίου καὶ πλαισίου, τοῦ δὲ προτέρου
// διαστήματος βεβαίως (RQ22 §10.2).
fn continues(store: &Store, table: &[bool; 64], a: &StandingRecord) -> bool {
    match a.continuation {
        None => true,
        Some(seal) => {
            if !ready(table, seal) {
                return false;
            }
            let slot = store.slots[seal as usize];
            match slot {
                Slot::Standing(p) => {
                    p.assessor == a.assessor
                        && p.policy == a.policy
                        && same_reading(p.reading, a.reading)
                        && p.issue.target == a.issue.target
                        && same_aspect(p.issue.aspect, a.issue.aspect)
                        && p.issue.domain == a.issue.domain
                        && p.issue.frame == a.issue.frame
                        && precedes(p.issue.interval, a.issue.interval)
                }
                Slot::Empty | Slot::Account(_) | Slot::Assessment(_) => false,
            }
        }
    }
}

fn standing_counts(a: &StandingRecord, index: u8) -> bool {
    a.seal == index
        && a.witnesses_used <= 6
        && a.evidence_used <= 4
        && a.premises_used <= 4
        && a.considerations_used <= 4
        && a.supersedes_used <= 2
}

fn standing_cites(table: &[bool; 64], a: &StandingRecord) -> bool {
    cites(table, a.evidence[0].seal, a.evidence_used, 0)
        && cites(table, a.evidence[1].seal, a.evidence_used, 1)
        && cites(table, a.evidence[2].seal, a.evidence_used, 2)
        && cites(table, a.evidence[3].seal, a.evidence_used, 3)
        && cites(table, a.supersedes[0], a.supersedes_used, 0)
        && cites(table, a.supersedes[1], a.supersedes_used, 1)
}

fn standing_grounds(table: &[bool; 64], a: &StandingRecord) -> bool {
    grounds(table, a.witnesses[0], a.witnesses_used, 0)
        && grounds(table, a.witnesses[1], a.witnesses_used, 1)
        && grounds(table, a.witnesses[2], a.witnesses_used, 2)
        && grounds(table, a.witnesses[3], a.witnesses_used, 3)
        && grounds(table, a.witnesses[4], a.witnesses_used, 4)
        && grounds(table, a.witnesses[5], a.witnesses_used, 5)
}

// Ὡς ἡ ἐκτίμησις, καὶ οἱ ἠρεισμένοι μάρτυρες καὶ ἡ συνέχεια (RQ22 §10.1).
fn standing_admissible(store: &Store, a: &StandingRecord, index: u8, table: &[bool; 64]) -> bool {
    standing_counts(a, index)
        && standing_cites(table, a)
        && standing_grounds(table, a)
        && continues(store, table, a)
}

// Ἑκάστη ἀναφορὰ ἤδη δεκτή· ἡ σφραγὶς ἡ θέσις (§10.1). Ἀριθμὸς ὑπὲρ τὰς
// θέσεις οὐ περικόπτεται, ἀλλ' ἀπορρίπτεται.
fn admissible(store: &Store, slot: Slot, index: u8, table: &[bool; 64]) -> bool {
    match slot {
        Slot::Empty => false,
        Slot::Account(account) => account.seal == index,
        Slot::Assessment(a) => {
            a.seal == index
                && a.evidence_used <= 4
                && a.supersedes_used <= 2
                && a.premises_used <= 4
                && a.considerations_used <= 4
                && cites(table, a.evidence[0].seal, a.evidence_used, 0)
                && cites(table, a.evidence[1].seal, a.evidence_used, 1)
                && cites(table, a.evidence[2].seal, a.evidence_used, 2)
                && cites(table, a.evidence[3].seal, a.evidence_used, 3)
                && cites(table, a.supersedes[0], a.supersedes_used, 0)
                && cites(table, a.supersedes[1], a.supersedes_used, 1)
        }
        Slot::Standing(a) => standing_admissible(store, &a, index, table),
    }
}

fn round_from(store: &Store, table: &[bool; 64], index: u8, next: [bool; 64]) -> [bool; 64] {
    if index >= 64 {
        return next;
    }
    let mut next = next;
    next[index as usize] = admissible(store, store.slots[index as usize], index, table);
    round_from(store, table, index + 1, next)
}

fn round(store: &Store, table: &[bool; 64]) -> [bool; 64] {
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

// Ἡ ἐλαχίστη κλειστότης κατὰ γύρους (Kleene)· ἑκάστη ἐπανάληψις τὸ
// καύσιμον, καὶ ἑξήκοντα τέσσαρες ἀρκοῦσιν. Οὐδὲν ἀπορρίπτεται· τὸ
// ἐκκρεμὲς ἀναμένει τὸν γονέα.
fn iterate(store: &Store, table: [bool; 64], fuel: u8) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = round(store, &table);
    if same_table(&next, &table, 0) {
        return table;
    }
    iterate(store, next, fuel - 1)
}

fn valid(store: &Store, seal: u8, fuel: u8) -> bool {
    if seal >= 64 {
        return false;
    }
    let table = iterate(store, [false; 64], fuel);
    table[seal as usize]
}

fn closure(store: &Store) -> [bool; 64] {
    iterate(store, [false; 64], 64)
}

// Ἀνάγνωσις ἑτέρα, ῥοὴ ἑτέρα (RQ20 §3)· οὐδὲν παρ' ἀναγνώσεως παύει.
fn in_stream(a: &Assessment, s: Stream) -> bool {
    a.assessor == s.assessor
        && a.policy == s.policy
        && same_issue(a.issue, s.issue)
        && same_reading(a.reading, s.reading)
}

fn names(a: &Assessment, seal: u8) -> bool {
    (a.supersedes_used >= 1 && a.supersedes[0] == seal)
        || (a.supersedes_used >= 2 && a.supersedes[1] == seal)
}

// Ἐγκύρως, ὑπογεγραμμένως, ἐν τῇ αὐτῇ ῥοῇ· ἄλλως οὐδὲν παύει (§10.2).
fn successor_at(
    store: &Store,
    table: &[bool; 64],
    signed: &Seals,
    seal: u8,
    s: Stream,
    index: u8,
) -> bool {
    if !table[index as usize] || !mint::signed_at(signed, index) {
        return false;
    }
    let slot = store.slots[index as usize];
    match slot {
        Slot::Assessment(a) => in_stream(&a, s) && names(&a, seal),
        Slot::Empty | Slot::Account(_) | Slot::Standing(_) => false,
    }
}

fn retires(
    store: &Store,
    table: &[bool; 64],
    signed: &Seals,
    seal: u8,
    s: Stream,
    index: u8,
) -> bool {
    if index >= 64 {
        return false;
    }
    if successor_at(store, table, signed, seal, s, index) {
        return true;
    }
    retires(store, table, signed, seal, s, index + 1)
}

// Ἀμφότερα τὰ ἄκρα ἐν τῇ ῥοῇ (§10.2)· ὁ λόγος καὶ τὸ ἀλλότριον οὐδέποτε
// παύονται.
fn retirable(store: &Store, table: &[bool; 64], signed: &Seals, seal: u8, s: Stream) -> bool {
    if seal >= 64 || !table[seal as usize] || !mint::signed_at(signed, seal) {
        return false;
    }
    let slot = store.slots[seal as usize];
    match slot {
        Slot::Assessment(a) => in_stream(&a, s),
        Slot::Empty | Slot::Account(_) | Slot::Standing(_) => false,
    }
}

fn superseded(store: &Store, signed: &Seals, seal: u8, s: Stream) -> bool {
    let table = closure(store);
    retirable(store, &table, signed, seal, s) && retires(store, &table, signed, seal, s, 0)
}

// Κεφαλὴ ἡ ἔγκυρος, ὑπογεγραμμένη, ἐν τῇ ῥοῇ, ἀδιάδοχος· οὔτε χρόνος οὔτε
// σφραγὶς οὔτε ἄφιξις τὴν ἰσότητα λύει (§10.2). Ἡ ἀνυπόγραφος ἐν τῷ
// ἀναφερομένῳ στρώματι μένει, οὐ θέσις τῆς ῥοῆς.
fn head_at(store: &Store, table: &[bool; 64], signed: &Seals, s: Stream, index: u8) -> bool {
    if !table[index as usize] || !mint::signed_at(signed, index) {
        return false;
    }
    let slot = store.slots[index as usize];
    match slot {
        Slot::Assessment(a) => in_stream(&a, s) && !retires(store, table, signed, index, s, 0),
        Slot::Empty | Slot::Account(_) | Slot::Standing(_) => false,
    }
}

fn heads_from(
    store: &Store,
    table: &[bool; 64],
    signed: &Seals,
    s: Stream,
    index: u8,
    out: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return out;
    }
    let mut out = out;
    out[index as usize] = head_at(store, table, signed, s, index);
    heads_from(store, table, signed, s, index + 1, out)
}

fn heads(store: &Store, signed: &Seals, s: Stream) -> [bool; 64] {
    let table = closure(store);
    heads_from(store, &table, signed, s, 0, [false; 64])
}

fn classify(c: Consideration, p: Profile) -> Profile {
    match c {
        Consideration::Support(_) => Profile {
            support: true,
            rebutter: p.rebutter,
            undercutter: p.undercutter,
        },
        Consideration::Rebut(_) => Profile {
            support: p.support,
            rebutter: true,
            undercutter: p.undercutter,
        },
        Consideration::Undercut(_) => Profile {
            support: p.support,
            rebutter: p.rebutter,
            undercutter: true,
        },
    }
}

// Ἡ προβολὴ τῶν ἤδη τεταγμένων σκέψεων (§7.2)· οὐ ζῶσα δικαίωσις.
fn profile(a: &Assessment) -> Profile {
    let p = Profile {
        support: false,
        rebutter: false,
        undercutter: false,
    };
    let p = if a.considerations_used >= 1 {
        classify(a.considerations[0], p)
    } else {
        p
    };
    let p = if a.considerations_used >= 2 {
        classify(a.considerations[1], p)
    } else {
        p
    };
    let p = if a.considerations_used >= 3 {
        classify(a.considerations[2], p)
    } else {
        p
    };
    if a.considerations_used >= 4 {
        classify(a.considerations[3], p)
    } else {
        p
    }
}

fn profile_join(x: Profile, y: Profile) -> Profile {
    Profile {
        support: x.support || y.support,
        rebutter: x.rebutter || y.rebutter,
        undercutter: x.undercutter || y.undercutter,
    }
}

fn holds(premise: Premise, used: u8, position: u8) -> bool {
    used <= position || premise.grounded
}

fn grounded(a: &Assessment) -> bool {
    holds(a.premises[0], a.premises_used, 0)
        && holds(a.premises[1], a.premises_used, 1)
        && holds(a.premises[2], a.premises_used, 2)
        && holds(a.premises[3], a.premises_used, 3)
}

fn suspended(conclusion: Conclusion) -> bool {
    matches!(conclusion, Conclusion::Suspended)
}

// Ἐπιγραφὴ παρουσιάσεως μόνον (§7.3)· ἡ αἰτία ἐν τῷ φορτίῳ μένει.
fn label(a: &Assessment) -> Label {
    if suspended(a.conclusion) {
        return Label::Undetermined;
    }
    if !grounded(a) {
        return Label::Undetermined;
    }
    let p = profile(a);
    if p.rebutter || p.undercutter {
        Label::Contested
    } else {
        Label::Supported
    }
}

// Ἀνάγνωσις, πολιτεία ἢ ζήτημα ἕτερον, ῥοὴ ἑτέρα (RQ22 P3, P8)· τὸ διάστημα
// ἐν τῷ ζητήματι.
fn in_standing_stream(a: &StandingRecord, s: StandingStream) -> bool {
    a.assessor == s.assessor
        && a.policy == s.policy
        && same_reading(a.reading, s.reading)
        && same_standing_issue(a.issue, s.issue)
}

fn standing_names(a: &StandingRecord, seal: u8) -> bool {
    (a.supersedes_used >= 1 && a.supersedes[0] == seal)
        || (a.supersedes_used >= 2 && a.supersedes[1] == seal)
}

// Μόνη ἕξις ἕξιν παύει· τὸ ἀλλότριον εἶδος οὐδὲν (RQ22 §10.2).
fn standing_successor_at(
    store: &Store,
    table: &[bool; 64],
    signed: &Seals,
    seal: u8,
    s: StandingStream,
    index: u8,
) -> bool {
    if !table[index as usize] || !mint::signed_at(signed, index) {
        return false;
    }
    let slot = store.slots[index as usize];
    match slot {
        Slot::Standing(a) => in_standing_stream(&a, s) && standing_names(&a, seal),
        Slot::Empty | Slot::Account(_) | Slot::Assessment(_) => false,
    }
}

fn standing_retires(
    store: &Store,
    table: &[bool; 64],
    signed: &Seals,
    seal: u8,
    s: StandingStream,
    index: u8,
) -> bool {
    if index >= 64 {
        return false;
    }
    if standing_successor_at(store, table, signed, seal, s, index) {
        return true;
    }
    standing_retires(store, table, signed, seal, s, index + 1)
}

fn standing_retirable(
    store: &Store,
    table: &[bool; 64],
    signed: &Seals,
    seal: u8,
    s: StandingStream,
) -> bool {
    if seal >= 64 || !table[seal as usize] || !mint::signed_at(signed, seal) {
        return false;
    }
    let slot = store.slots[seal as usize];
    match slot {
        Slot::Standing(a) => in_standing_stream(&a, s),
        Slot::Empty | Slot::Account(_) | Slot::Assessment(_) => false,
    }
}

fn standing_superseded(store: &Store, signed: &Seals, seal: u8, s: StandingStream) -> bool {
    let table = closure(store);
    standing_retirable(store, &table, signed, seal, s)
        && standing_retires(store, &table, signed, seal, s, 0)
}

fn standing_head_at(
    store: &Store,
    table: &[bool; 64],
    signed: &Seals,
    s: StandingStream,
    index: u8,
) -> bool {
    if !table[index as usize] || !mint::signed_at(signed, index) {
        return false;
    }
    let slot = store.slots[index as usize];
    match slot {
        Slot::Standing(a) => {
            in_standing_stream(&a, s) && !standing_retires(store, table, signed, index, s, 0)
        }
        Slot::Empty | Slot::Account(_) | Slot::Assessment(_) => false,
    }
}

fn standing_heads_from(
    store: &Store,
    table: &[bool; 64],
    signed: &Seals,
    s: StandingStream,
    index: u8,
    out: [bool; 64],
) -> [bool; 64] {
    if index >= 64 {
        return out;
    }
    let mut out = out;
    out[index as usize] = standing_head_at(store, table, signed, s, index);
    standing_heads_from(store, table, signed, s, index + 1, out)
}

fn standing_heads(store: &Store, signed: &Seals, s: StandingStream) -> [bool; 64] {
    let table = closure(store);
    standing_heads_from(store, &table, signed, s, 0, [false; 64])
}

// Μάρτυς ἐν χρήσει, ἠρεισμένος, τῆς ὑποχρεώσεως καὶ τοῦ εἴδους.
fn witness_at(w: Witness, used: u8, position: u8, o: Obligation, g: Ground) -> bool {
    position < used && w.grounded && same_obligation(w.obligation, o) && same_ground(w.ground, g)
}

fn declared(a: &StandingRecord, o: Obligation, g: Ground) -> bool {
    witness_at(a.witnesses[0], a.witnesses_used, 0, o, g)
        || witness_at(a.witnesses[1], a.witnesses_used, 1, o, g)
        || witness_at(a.witnesses[2], a.witnesses_used, 2, o, g)
        || witness_at(a.witnesses[3], a.witnesses_used, 3, o, g)
        || witness_at(a.witnesses[4], a.witnesses_used, 4, o, g)
        || witness_at(a.witnesses[5], a.witnesses_used, 5, o, g)
}

// Τὸ τοῦ ἐπεισοδίου λεχθὲν ὃ τὸ ἀνηγμένον ἀνάγει.
fn counterpart(l: Lifted) -> Claim {
    match l {
        Lifted::ReasonGuided => Claim::ReasonGuided,
        Lifted::ReasonNotGuiding => Claim::ReasonNotGuiding,
        Lifted::AppetiteContrary => Claim::AppetiteContrary,
        Lifted::AppetiteConcordant => Claim::AppetiteConcordant,
    }
}

fn lifted_aspect(l: Lifted) -> Aspect {
    match l {
        Lifted::ReasonGuided | Lifted::ReasonNotGuiding => Aspect::Guidance,
        Lifted::AppetiteContrary | Lifted::AppetiteConcordant => Aspect::Appetite,
    }
}

// Τὸ ἐπεισόδιον τὸ αὐτὸ συμπεραίνει (RQ22 §7.3): τὸ ἀντίστοιχον λεχθέν, ὁ αὐτὸς
// πράττων, ἡ ὄψις τοῦ λεχθέντος, ἡ αὐτὴ ἀνάγνωσις.
// Τὸ διάστημα ὀρθόν: ἡ ἀρχὴ οὐχ ὑστέρα τοῦ τέλους. Στιγμὴ καὶ ἀόριστον
// ἀεί· τὸ ἀόριστον αἱ σχέσεις ἄλλως ἀρνοῦνται.
fn well_formed(t: Time) -> bool {
    match t {
        Time::Between(a, b) => a <= b,
        Time::At(_) | Time::Unspecified => true,
    }
}

// Ἡ περιοχὴ βεβαία (RQ22 §10.1): στιγμὴ ἐν διαστήματι ἢ ἐν τῇ αὐτῇ στιγμῇ,
// διάστημα ἐν διαστήματι, ἀμφότερα ὀρθά· τὸ ἀόριστον οὐδέποτε.
fn within(t: Time, interval: Time) -> bool {
    if !well_formed(t) || !well_formed(interval) {
        return false;
    }
    match t {
        Time::At(x) => match interval {
            Time::Between(a, b) => a <= x && x <= b,
            Time::At(y) => x == y,
            Time::Unspecified => false,
        },
        Time::Between(c, d) => match interval {
            Time::Between(a, b) => a <= c && d <= b,
            Time::At(_) | Time::Unspecified => false,
        },
        Time::Unspecified => false,
    }
}

// Ὁ χωρισμὸς βέβαιος (RQ22 §7, N4): ἕτεραι στιγμαί, στιγμὴ ἔξω διαστήματος,
// διαστήματα ἀλλήλων ἔξω, ἀμφότερα ὀρθά· τὸ ἀόριστον καὶ ἡ ἐπικάλυψις
// οὐδέποτε.
fn apart_times(t1: Time, t2: Time) -> bool {
    if !well_formed(t1) || !well_formed(t2) {
        return false;
    }
    match t1 {
        Time::At(x) => match t2 {
            Time::At(y) => x != y,
            Time::Between(a, b) => x < a || b < x,
            Time::Unspecified => false,
        },
        Time::Between(a, b) => match t2 {
            Time::At(x) => x < a || b < x,
            Time::Between(c, d) => b < c || d < a,
            Time::Unspecified => false,
        },
        Time::Unspecified => false,
    }
}

// Τὸ διάστημα τοῦ ζητήματος ὡρισμένον (RQ22 §10.1).
fn bounded(a: &StandingRecord) -> bool {
    match a.issue.interval {
        Time::Between(x, y) => well_formed(Time::Between(x, y)),
        Time::At(_) | Time::Unspecified => false,
    }
}

// Ὁ λόγος ὁ ἐν τῇ θέσει, εἰ λόγος, περὶ χρόνου ἐντὸς τοῦ διαστήματος.
fn in_scope_at(store: &Store, u: EvidenceUse, used: u8, position: u8, interval: Time) -> bool {
    if position >= used || u.seal >= 64 {
        return true;
    }
    let slot = store.slots[u.seal as usize];
    match slot {
        Slot::Account(x) => within(x.described, interval),
        Slot::Empty | Slot::Assessment(_) | Slot::Standing(_) => true,
    }
}

// Τὸ ἐπεισόδιον αὐτὸ ἐντὸς τοῦ διαστήματος, καὶ λόγους ὀνομάζει, πάντας ἐντὸς
// καὶ τούτου καὶ τοῦ διαστήματος αὐτοῦ τοῦ ἐπεισοδίου.
fn in_scope(store: &Store, e: &Assessment, interval: Time) -> bool {
    within(e.issue.interval, interval)
        && cites_accounts(store, e)
        && in_scope_at(store, e.evidence[0], e.evidence_used, 0, interval)
        && in_scope_at(store, e.evidence[1], e.evidence_used, 1, interval)
        && in_scope_at(store, e.evidence[2], e.evidence_used, 2, interval)
        && in_scope_at(store, e.evidence[3], e.evidence_used, 3, interval)
        && in_scope_at(store, e.evidence[0], e.evidence_used, 0, e.issue.interval)
        && in_scope_at(store, e.evidence[1], e.evidence_used, 1, e.issue.interval)
        && in_scope_at(store, e.evidence[2], e.evidence_used, 2, e.issue.interval)
        && in_scope_at(store, e.evidence[3], e.evidence_used, 3, e.issue.interval)
}

fn backs(store: &Store, e: &Assessment, a: &StandingRecord) -> bool {
    match a.conclusion {
        StandingConclusion::Lifted(l) => {
            let warranted = matches!(label(e), Label::Supported);
            let inside = in_scope(store, e, a.issue.interval);
            let resting = rests(store, e);
            let stated = premised(e.premises, e.premises_used);
            let said = match e.conclusion {
                Conclusion::Supported(c) => same_claim(c, counterpart(l)),
                Conclusion::Suspended => false,
            };
            warranted
                && said
                && e.issue.target == a.issue.target
                && same_aspect(e.issue.aspect, lifted_aspect(l))
                && same_reading(e.reading, a.reading)
                && inside
                && resting
                && stated
        }
        StandingConclusion::Suspended => false,
    }
}

// Ἡ σύμφωνος ὄρεξις (RQ22 §7, N6): ἐπεισόδιον ἐρειδόμενον τοῦ αὐτοῦ πράττοντος,
// ὀρέξεως, τῆς αὐτῆς ἀναγνώσεως, σύμφωνον λέγον.
fn concordant(store: &Store, e: &Assessment, a: &StandingRecord) -> bool {
    let warranted = matches!(label(e), Label::Supported);
    let inside = in_scope(store, e, a.issue.interval);
    let resting = rests(store, e);
    let stated = premised(e.premises, e.premises_used);
    let said = match e.conclusion {
        Conclusion::Supported(c) => matches!(c, Claim::AppetiteConcordant),
        Conclusion::Suspended => false,
    };
    warranted
        && said
        && e.issue.target == a.issue.target
        && same_aspect(e.issue.aspect, Aspect::Appetite)
        && same_reading(e.reading, a.reading)
        && inside
        && resting
        && stated
}

// Ἡ θέσις λόγον ὀνομάζει περὶ χρόνου ἐν ᾧ τὸ `t` κεῖται.
fn account_time(store: &Store, u: EvidenceUse, used: u8, position: u8, t: Time) -> bool {
    if position >= used || u.seal >= 64 {
        return false;
    }
    let slot = store.slots[u.seal as usize];
    match slot {
        Slot::Account(x) => within(t, x.described),
        Slot::Empty | Slot::Assessment(_) | Slot::Standing(_) => false,
    }
}

fn described_in(store: &Store, e: &Assessment, t: Time) -> bool {
    account_time(store, e.evidence[0], e.evidence_used, 0, t)
        || account_time(store, e.evidence[1], e.evidence_used, 1, t)
        || account_time(store, e.evidence[2], e.evidence_used, 2, t)
        || account_time(store, e.evidence[3], e.evidence_used, 3, t)
}

fn names_account(store: &Store, u: EvidenceUse, used: u8, position: u8) -> bool {
    if position >= used || u.seal >= 64 {
        return false;
    }
    let slot = store.slots[u.seal as usize];
    matches!(slot, Slot::Account(_))
}

// Ἀναιρετὴ βοήθεια ἐκ λόγου, οὐ δήλωσις μόνον, ἐν τῇ θέσει.
fn rests_at(store: &Store, u: EvidenceUse, used: u8, position: u8) -> bool {
    if position >= used || !matches!(u.role, Role::DefeasibleSupport) || u.seal >= 64 {
        return false;
    }
    let slot = store.slots[u.seal as usize];
    matches!(slot, Slot::Account(_))
}

// Τὸ ἐπεισόδιον ἐπὶ λόγῳ ὡς βοηθείᾳ ἐρείδεται (R-45): ἡ δήλωσις μόνη οὐδὲ
// διὰ μέσης ἐκτιμήσεως βοήθειαν παρέχει.
fn rests(store: &Store, e: &Assessment) -> bool {
    rests_at(store, e.evidence[0], e.evidence_used, 0)
        || rests_at(store, e.evidence[1], e.evidence_used, 1)
        || rests_at(store, e.evidence[2], e.evidence_used, 2)
        || rests_at(store, e.evidence[3], e.evidence_used, 3)
}

fn cites_accounts(store: &Store, e: &Assessment) -> bool {
    names_account(store, e.evidence[0], e.evidence_used, 0)
        || names_account(store, e.evidence[1], e.evidence_used, 1)
        || names_account(store, e.evidence[2], e.evidence_used, 2)
        || names_account(store, e.evidence[3], e.evidence_used, 3)
}

// Λόγος τοῦ ἐπεισοδίου περὶ χρόνου οὐ βεβαίως κεχωρισμένου ἀπὸ τοῦ `t`.
fn close_at(store: &Store, u: EvidenceUse, used: u8, position: u8, t: Time) -> bool {
    if position >= used || u.seal >= 64 {
        return false;
    }
    let slot = store.slots[u.seal as usize];
    match slot {
        Slot::Account(y) => !apart_times(y.described, t),
        Slot::Empty | Slot::Assessment(_) | Slot::Standing(_) => false,
    }
}

fn near(store: &Store, f: &Assessment, t: Time) -> bool {
    close_at(store, f.evidence[0], f.evidence_used, 0, t)
        || close_at(store, f.evidence[1], f.evidence_used, 1, t)
        || close_at(store, f.evidence[2], f.evidence_used, 2, t)
        || close_at(store, f.evidence[3], f.evidence_used, 3, t)
}

// Ὁ λόγος ὁ ἐν τῇ θέσει οὐ βεβαίως κεχωρισμένος ἀπὸ λόγου τοῦ `f`.
fn clash_at(store: &Store, u: EvidenceUse, used: u8, position: u8, f: &Assessment) -> bool {
    if position >= used || u.seal >= 64 {
        return false;
    }
    let slot = store.slots[u.seal as usize];
    match slot {
        Slot::Account(x) => near(store, f, x.described),
        Slot::Empty | Slot::Assessment(_) | Slot::Standing(_) => false,
    }
}

// Δύο ἐπεισόδια ἕτερα (RQ22 §7, N4): ἑκάτερον λόγους ὀνομάζει, οὐδεὶς δὲ λόγος
// τοῦ ἑνὸς τὸν αὐτὸν χρόνον λέγει ὃν λόγος τοῦ ἑτέρου, καὶ τὰ διαστήματα αὐτῶν
// τῶν ἐπεισοδίων βεβαίως κεχώρισται· ἡ αὐτὴ σφραγὶς οὖν οὐδέποτε. Ὁ χρόνος τῆς δηλώσεως οὐκ ἐπιλογίζεται.
fn separate(store: &Store, e: &Assessment, f: &Assessment) -> bool {
    cites_accounts(store, e)
        && cites_accounts(store, f)
        && !clash_at(store, e.evidence[0], e.evidence_used, 0, f)
        && !clash_at(store, e.evidence[1], e.evidence_used, 1, f)
        && !clash_at(store, e.evidence[2], e.evidence_used, 2, f)
        && !clash_at(store, e.evidence[3], e.evidence_used, 3, f)
        && apart_times(e.issue.interval, f.issue.interval)
}

// Ὁ λόγος συγκρούσεως τὸν αὐτὸν χρόνον λέγει ὃν λόγος ἐπεισοδίου βοηθοῦντος,
// ἐντὸς καὶ τοῦ διαστήματος αὐτοῦ τοῦ ἐπεισοδίου.
fn anchored_at(
    store: &Store,
    window: &Window,
    a: &StandingRecord,
    u: EvidenceUse,
    position: u8,
    c: Account,
) -> bool {
    if !support_at(store, window, a, u, position) || u.seal >= 64 {
        return false;
    }
    let slot = store.slots[u.seal as usize];
    match slot {
        Slot::Assessment(e) => {
            described_in(store, &e, c.described) && within(c.described, e.issue.interval)
        }
        Slot::Empty | Slot::Account(_) | Slot::Standing(_) => false,
    }
}

fn anchored(store: &Store, window: &Window, a: &StandingRecord, c: Account) -> bool {
    anchored_at(store, window, a, a.evidence[0], 0, c)
        || anchored_at(store, window, a, a.evidence[1], 1, c)
        || anchored_at(store, window, a, a.evidence[2], 2, c)
        || anchored_at(store, window, a, a.evidence[3], 3, c)
}

// Τὸ εἶδος τῆς ἀναγραφῆς ὃ ὁ μάρτυς λέγει (RQ22 §8): ὁ τῆς συγκρούσεως λόγος
// ἐναντίαν ὄρεξιν φάσκει, τὸ ἐπεισόδιον ἐκτίμησις τὸ αὐτὸ συμπεραίνουσα, ἡ
// Τὸ εἶδος τῆς ἀναγραφῆς ὃ ὁ μάρτυς λέγει (RQ22 §8), συντηρητικῶς: ὅσα τὸ
// νῦν λεξιλόγιον λέγει σὺν τῷ ἰδίῳ διακρίνοντι, τὰ δὲ λοιπὰ οὐδέποτε. Τὸ
// ἐπεισόδιον τὸ αὐτὸ συμπεραίνει· ἡ σύμφωνος ὄρεξις τὸ σύμφωνον· αἱ ἄλλαι τῆς
// τελειότητος οὐδεμιᾷ ἀναγραφῇ λέγονται (P-17). Ὁ λόγος συγκρούσεως τοῦ αὐτοῦ
// πράττοντος καὶ χρόνου. Ἡ ἀπουσία ζημίας καὶ τὸ πρό, κατά, μετά οὐ λέγονται.
fn kind_fits(
    store: &Store,
    window: &Window,
    a: &StandingRecord,
    slot: Slot,
    o: Obligation,
    g: Ground,
) -> bool {
    match g {
        Ground::Episode => match slot {
            Slot::Assessment(e) => match o {
                Obligation::Completeness(Completeness::Affective) => concordant(store, &e, a),
                Obligation::Completeness(_) => false,
                Obligation::Coverage(_) | Obligation::Stability(_) | Obligation::Rival(_) => {
                    backs(store, &e, a)
                }
            },
            Slot::Empty | Slot::Account(_) | Slot::Standing(_) => false,
        },
        Ground::ConflictAccount => match slot {
            Slot::Account(c) => {
                c.target == a.issue.target
                    && within(c.described, a.issue.interval)
                    && anchored(store, window, a, c)
                    && matches!(c.claim, Claim::AppetiteContrary)
            }
            Slot::Empty | Slot::Assessment(_) | Slot::Standing(_) => false,
        },
        Ground::SanctionAbsent | Ground::Before | Ground::During | Ground::After => false,
    }
}

// Ὁ μάρτυς ἐν τῇ ὄψει ἔγκυρος, τοῦ εἴδους· τὸ ἐπεισόδιον καὶ ὑπογεγραμμένον.
fn found_at(
    store: &Store,
    window: &Window,
    a: &StandingRecord,
    w: Witness,
    position: u8,
    o: Obligation,
    g: Ground,
) -> bool {
    witness_at(w, a.witnesses_used, position, o, g)
        && w.seal < 64
        && window.seen[w.seal as usize]
        && (!matches!(g, Ground::Episode) || mint::signed_at(&window.signed, w.seal))
        && kind_fits(store, window, a, store.slots[w.seal as usize], o, g)
}

fn found(store: &Store, window: &Window, a: &StandingRecord, o: Obligation, g: Ground) -> bool {
    found_at(store, window, a, a.witnesses[0], 0, o, g)
        || found_at(store, window, a, a.witnesses[1], 1, o, g)
        || found_at(store, window, a, a.witnesses[2], 2, o, g)
        || found_at(store, window, a, a.witnesses[3], 3, o, g)
        || found_at(store, window, a, a.witnesses[4], 4, o, g)
        || found_at(store, window, a, a.witnesses[5], 5, o, g)
}

// Ἑκάστη ἀντίπαλος τὸ ἴδιον διακρῖνον ζητεῖ (RQ22 §8), οὐκ ἄλλο· ἡ ἀπώλεια
// τρία, πρό, κατά, μετά.
fn held(a: &StandingRecord, o: Obligation) -> bool {
    match o {
        Obligation::Rival(Rival::Mask) => declared(a, o, Ground::ConflictAccount),
        Obligation::Rival(Rival::Mimic) => declared(a, o, Ground::SanctionAbsent),
        Obligation::Rival(Rival::Fink) => {
            declared(a, o, Ground::Before)
                && declared(a, o, Ground::During)
                && declared(a, o, Ground::After)
        }
        Obligation::Coverage(_) | Obligation::Stability(_) | Obligation::Completeness(_) => {
            declared(a, o, Ground::Episode)
        }
    }
}

fn held_in(store: &Store, window: &Window, a: &StandingRecord, o: Obligation) -> bool {
    match o {
        Obligation::Rival(Rival::Mask) => found(store, window, a, o, Ground::ConflictAccount),
        Obligation::Rival(Rival::Mimic) => found(store, window, a, o, Ground::SanctionAbsent),
        Obligation::Rival(Rival::Fink) => {
            found(store, window, a, o, Ground::Before)
                && found(store, window, a, o, Ground::During)
                && found(store, window, a, o, Ground::After)
        }
        Obligation::Coverage(_) | Obligation::Stability(_) | Obligation::Completeness(_) => {
            found(store, window, a, o, Ground::Episode)
        }
    }
}

fn demands(flag: bool, met: bool) -> bool {
    !flag || met
}

// Πᾶσα ἀπαιτουμένη ὑποχρέωσις μάρτυρα ἔχει (RQ22 §7.3)· οὐδεὶς ἀριθμός.
fn meets(a: &StandingRecord, p: PolicyRequirements) -> bool {
    demands(p.coverage[0], held(a, Obligation::Coverage(0)))
        && demands(p.coverage[1], held(a, Obligation::Coverage(1)))
        && demands(p.coverage[2], held(a, Obligation::Coverage(2)))
        && demands(p.coverage[3], held(a, Obligation::Coverage(3)))
        && demands(
            p.stability[0],
            held(a, Obligation::Stability(Stability::Continuity)),
        )
        && demands(
            p.stability[1],
            held(a, Obligation::Stability(Stability::TemporalComparison)),
        )
        && demands(
            p.completeness[0],
            held(a, Obligation::Completeness(Completeness::Knowledge)),
        )
        && demands(
            p.completeness[1],
            held(a, Obligation::Completeness(Completeness::Choice)),
        )
        && demands(
            p.completeness[2],
            held(a, Obligation::Completeness(Completeness::OwnSake)),
        )
        && demands(
            p.completeness[3],
            held(a, Obligation::Completeness(Completeness::FittingReason)),
        )
        && demands(
            p.completeness[4],
            held(a, Obligation::Completeness(Completeness::Affective)),
        )
        && demands(
            p.completeness[5],
            held(a, Obligation::Completeness(Completeness::PracticalWisdom)),
        )
        && demands(p.rivals[0], held(a, Obligation::Rival(Rival::Mask)))
        && demands(p.rivals[1], held(a, Obligation::Rival(Rival::Mimic)))
        && demands(p.rivals[2], held(a, Obligation::Rival(Rival::Fink)))
}

fn meets_in(store: &Store, window: &Window, a: &StandingRecord, p: PolicyRequirements) -> bool {
    demands(
        p.coverage[0],
        held_in(store, window, a, Obligation::Coverage(0)),
    ) && demands(
        p.coverage[1],
        held_in(store, window, a, Obligation::Coverage(1)),
    ) && demands(
        p.coverage[2],
        held_in(store, window, a, Obligation::Coverage(2)),
    ) && demands(
        p.coverage[3],
        held_in(store, window, a, Obligation::Coverage(3)),
    ) && demands(
        p.stability[0],
        held_in(
            store,
            window,
            a,
            Obligation::Stability(Stability::Continuity),
        ),
    ) && demands(
        p.stability[1],
        held_in(
            store,
            window,
            a,
            Obligation::Stability(Stability::TemporalComparison),
        ),
    ) && demands(
        p.completeness[0],
        held_in(
            store,
            window,
            a,
            Obligation::Completeness(Completeness::Knowledge),
        ),
    ) && demands(
        p.completeness[1],
        held_in(
            store,
            window,
            a,
            Obligation::Completeness(Completeness::Choice),
        ),
    ) && demands(
        p.completeness[2],
        held_in(
            store,
            window,
            a,
            Obligation::Completeness(Completeness::OwnSake),
        ),
    ) && demands(
        p.completeness[3],
        held_in(
            store,
            window,
            a,
            Obligation::Completeness(Completeness::FittingReason),
        ),
    ) && demands(
        p.completeness[4],
        held_in(
            store,
            window,
            a,
            Obligation::Completeness(Completeness::Affective),
        ),
    ) && demands(
        p.completeness[5],
        held_in(
            store,
            window,
            a,
            Obligation::Completeness(Completeness::PracticalWisdom),
        ),
    ) && demands(
        p.rivals[0],
        held_in(store, window, a, Obligation::Rival(Rival::Mask)),
    ) && demands(
        p.rivals[1],
        held_in(store, window, a, Obligation::Rival(Rival::Mimic)),
    ) && demands(
        p.rivals[2],
        held_in(store, window, a, Obligation::Rival(Rival::Fink)),
    )
}

fn same_kind(left: PremiseKind, right: PremiseKind) -> bool {
    match left {
        PremiseKind::Trust => matches!(right, PremiseKind::Trust),
        PremiseKind::Interpretation => matches!(right, PremiseKind::Interpretation),
        PremiseKind::Bridge => matches!(right, PremiseKind::Bridge),
    }
}

// Πρότασις ἐν χρήσει, ἠρεισμένη, τοῦ εἴδους.
fn premise_at(premise: Premise, used: u8, position: u8, kind: PremiseKind) -> bool {
    position < used && premise.grounded && same_kind(premise.kind, kind)
}

fn states(premises: [Premise; 4], used: u8, kind: PremiseKind) -> bool {
    premise_at(premises[0], used, 0, kind)
        || premise_at(premises[1], used, 1, kind)
        || premise_at(premises[2], used, 2, kind)
        || premise_at(premises[3], used, 3, kind)
}

// Ἑκάστου εἴδους μία τοὐλάχιστον ἠρεισμένη ἐν χρήσει εἴρηται· καὶ τοῦ
// ἐπεισοδίου τοῦ βοηθοῦντος καὶ τῆς ἕξεως (P-17 N8; R-45).
fn premised(premises: [Premise; 4], used: u8) -> bool {
    states(premises, used, PremiseKind::Trust)
        && states(premises, used, PremiseKind::Interpretation)
        && states(premises, used, PremiseKind::Bridge)
}

// Πᾶσα χρωμένη πρότασις ἠρεισμένη, καὶ ἑκάστου εἴδους μία τοὐλάχιστον
// εἴρηται: ἡ πίστις, ἡ ἀνάγνωσις, ἡ γέφυρα (P-17 N8; R-45). Ἡ παραλειφθεῖσα
// οὐ σιωπῇ πληροῦται, οὐδ' εἶδος ἕτερον διπλασιαζόμενον.
fn standing_grounded(a: &StandingRecord) -> bool {
    holds(a.premises[0], a.premises_used, 0)
        && holds(a.premises[1], a.premises_used, 1)
        && holds(a.premises[2], a.premises_used, 2)
        && holds(a.premises[3], a.premises_used, 3)
        && premised(a.premises, a.premises_used)
}

fn standing_profile(a: &StandingRecord) -> Profile {
    let p = Profile {
        support: false,
        rebutter: false,
        undercutter: false,
    };
    let p = if a.considerations_used >= 1 {
        classify(a.considerations[0], p)
    } else {
        p
    };
    let p = if a.considerations_used >= 2 {
        classify(a.considerations[1], p)
    } else {
        p
    };
    let p = if a.considerations_used >= 3 {
        classify(a.considerations[2], p)
    } else {
        p
    };
    if a.considerations_used >= 4 {
        classify(a.considerations[3], p)
    } else {
        p
    }
}

// Ἀνηγμένον, καὶ τῆς ὄψεως τοῦ ζητήματος ἣν τὸ λεχθὲν λέγει (RQ22 §10.1):
// λόγος ἐν ζητήματι λόγου, ὄρεξις ἐν ζητήματι ὀρέξεως.
fn lifted(a: &StandingRecord) -> bool {
    match a.conclusion {
        StandingConclusion::Lifted(l) => same_aspect(a.issue.aspect, lifted_aspect(l)),
        StandingConclusion::Suspended => false,
    }
}

// Ἡ αὐτὴ ἐπιγραφή (§7.3), καὶ ἀόριστος ὅταν ἀπαιτουμένη ὑποχρέωσις μάρτυρος
// ἠρεισμένου στερῆται (RQ22 §7.3). Ἡ τελειότης χωρὶς δείκνυται (`held`).
fn standing_label(a: &StandingRecord, policy: PolicyRequirements) -> Label {
    if !lifted(a) {
        return Label::Undetermined;
    }
    if !standing_grounded(a) {
        return Label::Undetermined;
    }
    if !meets(a, policy) {
        return Label::Undetermined;
    }
    let p = standing_profile(a);
    if p.rebutter || p.undercutter {
        Label::Contested
    } else {
        Label::Supported
    }
}

fn kept(slot: Slot, seen: bool) -> Slot {
    if seen { slot } else { Slot::Empty }
}

fn restrict_from(store: &Store, view: &[bool; 64], out: Store, index: u8) -> Store {
    if index >= 64 {
        return out;
    }
    let mut next = out;
    next.slots[index as usize] = kept(store.slots[index as usize], view[index as usize]);
    restrict_from(store, view, next, index + 1)
}

// Τὸ ἀπόθεμα εἰς τὴν ὄψιν περιωρισμένον· τὰ ὕστερον ἀφικόμενα ἐκτός (RQ22 §10.1).
fn restrict(store: &Store, view: &[bool; 64]) -> Store {
    restrict_from(store, view, *store, 0)
}

// Ἡ συνέχεια, εἰ ἔστιν, ἐν τῇ ὄψει ἔγκυρος.
fn continued(seen: &[bool; 64], continuation: Option<u8>) -> bool {
    match continuation {
        None => true,
        Some(seal) => ready(seen, seal),
    }
}

// Πᾶσα χρωμένη σφραγὶς τεκμηρίου, μάρτυρος ἠρεισμένου, προκατόχου καὶ
// συνεχείας ἐν τῇ ὄψει ἔγκυρος (RQ25 P6).
fn viewed(window: &Window, a: &StandingRecord) -> bool {
    cites(&window.seen, a.evidence[0].seal, a.evidence_used, 0)
        && cites(&window.seen, a.evidence[1].seal, a.evidence_used, 1)
        && cites(&window.seen, a.evidence[2].seal, a.evidence_used, 2)
        && cites(&window.seen, a.evidence[3].seal, a.evidence_used, 3)
        && grounds(&window.seen, a.witnesses[0], a.witnesses_used, 0)
        && grounds(&window.seen, a.witnesses[1], a.witnesses_used, 1)
        && grounds(&window.seen, a.witnesses[2], a.witnesses_used, 2)
        && grounds(&window.seen, a.witnesses[3], a.witnesses_used, 3)
        && grounds(&window.seen, a.witnesses[4], a.witnesses_used, 4)
        && grounds(&window.seen, a.witnesses[5], a.witnesses_used, 5)
        && cites(&window.seen, a.supersedes[0], a.supersedes_used, 0)
        && cites(&window.seen, a.supersedes[1], a.supersedes_used, 1)
        && continued(&window.seen, a.continuation)
}

// Χρῆσις ἀναιρετῆς βοηθείας, οὐ δηλώσεως μόνον, ἐπεισοδίου ἐν τῇ ὄψει
// ἐγκύρου, ὑπογεγραμμένου, τὸ αὐτὸ συμπεραίνοντος.
fn support_at(
    store: &Store,
    window: &Window,
    a: &StandingRecord,
    e: EvidenceUse,
    position: u8,
) -> bool {
    if position >= a.evidence_used || !matches!(e.role, Role::DefeasibleSupport) || e.seal >= 64 {
        return false;
    }
    if !window.seen[e.seal as usize] || !mint::signed_at(&window.signed, e.seal) {
        return false;
    }
    let slot = store.slots[e.seal as usize];
    match slot {
        Slot::Assessment(episode) => backs(store, &episode, a),
        Slot::Empty | Slot::Account(_) | Slot::Standing(_) => false,
    }
}

fn supported(store: &Store, window: &Window, a: &StandingRecord) -> bool {
    support_at(store, window, a, a.evidence[0], 0)
        || support_at(store, window, a, a.evidence[1], 1)
        || support_at(store, window, a, a.evidence[2], 2)
        || support_at(store, window, a, a.evidence[3], 3)
}

// Ὁ μάρτυς μονιμότητος, συνεχείας ἢ χρόνου συγκρίσεως, μετρεῖται.
fn steady(store: &Store, window: &Window, a: &StandingRecord, w: Witness, position: u8) -> bool {
    found_at(
        store,
        window,
        a,
        w,
        position,
        Obligation::Stability(Stability::Continuity),
        Ground::Episode,
    ) || found_at(
        store,
        window,
        a,
        w,
        position,
        Obligation::Stability(Stability::TemporalComparison),
        Ground::Episode,
    )
}

// Δύο ἐπεισόδια ἕτερα, περὶ ἑτέρων χρόνων.
fn apart(store: &Store, w: Witness, v: Witness) -> bool {
    if w.seal == v.seal || w.seal >= 64 || v.seal >= 64 {
        return false;
    }
    let x = store.slots[w.seal as usize];
    let y = store.slots[v.seal as usize];
    match x {
        Slot::Assessment(e) => match y {
            Slot::Assessment(f) => separate(store, &e, &f),
            Slot::Empty | Slot::Account(_) | Slot::Standing(_) => false,
        },
        Slot::Empty | Slot::Account(_) | Slot::Standing(_) => false,
    }
}

fn pair(
    store: &Store,
    window: &Window,
    a: &StandingRecord,
    w: Witness,
    i: u8,
    v: Witness,
    j: u8,
) -> bool {
    steady(store, window, a, w, i) && steady(store, window, a, v, j) && apart(store, w, v)
}

// Ἓν ἐπεισόδιον οὐδέποτε ἀρκεῖ (R-45): ἡ μονιμότης ἐπὶ ἀντιθέσει δύο ἑτέρων
// ἐπεισοδίων ἐν ἑτέροις χρόνοις (RQ22 §7, N4).
fn contrasted(store: &Store, window: &Window, a: &StandingRecord) -> bool {
    let w = a.witnesses;
    pair(store, window, a, w[0], 0, w[1], 1)
        || pair(store, window, a, w[0], 0, w[2], 2)
        || pair(store, window, a, w[0], 0, w[3], 3)
        || pair(store, window, a, w[0], 0, w[4], 4)
        || pair(store, window, a, w[0], 0, w[5], 5)
        || pair(store, window, a, w[1], 1, w[2], 2)
        || pair(store, window, a, w[1], 1, w[3], 3)
        || pair(store, window, a, w[1], 1, w[4], 4)
        || pair(store, window, a, w[1], 1, w[5], 5)
        || pair(store, window, a, w[2], 2, w[3], 3)
        || pair(store, window, a, w[2], 2, w[4], 4)
        || pair(store, window, a, w[2], 2, w[5], 5)
        || pair(store, window, a, w[3], 3, w[4], 4)
        || pair(store, window, a, w[3], 3, w[5], 5)
        || pair(store, window, a, w[4], 4, w[5], 5)
}

// Ὁ κανὼν ἐπὶ τῆς ὄψεως (RQ22 §7.3, RQ25 P3): ἡ ἀναγραφὴ δεκτὴ ἐν τῇ
// κλειστότητι τῆς ὄψεως· πᾶσα χρωμένη σφραγὶς ἐν αὐτῇ ἔγκυρος· ἓν
// τοὐλάχιστον ἐπεισόδιον τὸ αὐτὸ συμπεραῖνον ὡς βοήθεια, οὐ δήλωσις μόνον·
// πᾶσα ἀπαιτουμένη ὑποχρέωσις μάρτυρα ἠρεισμένον ἔχει τοῦ ὀνομαζομένου
// εἴδους· αἱ προτάσεις ἠρεισμέναι, τὸ συμπέρασμα ἀνηγμένον, οὐδεμία ἀντίθεσις
// οὐδ' ὑποτομή.
fn licensed(
    held: &Store,
    window: &Window,
    a: &StandingRecord,
    seal: u8,
    policy: PolicyRequirements,
) -> bool {
    let p = standing_profile(a);
    standing_admissible(held, a, seal, &window.seen)
        && lifted(a)
        && bounded(a)
        && standing_grounded(a)
        && viewed(window, a)
        && supported(held, window, a)
        && contrasted(held, window, a)
        && meets_in(held, window, a, policy)
        && !p.rebutter
        && !p.undercutter
}

// Ὁ κανὼν τῆς ἀδείας (RQ22 §7.3): ὑπογεγραμμένη, καὶ ἐκ μόνου τοῦ εἰς τὴν
// ὄψιν περιωρισμένου ἀποθέματος καὶ τῶν ἐν αὐτῇ ὑπογραφῶν κρινομένη (RQ25
// P3), ὥστε τὰ ἔξω οὐδὲν μεταβάλλει. Ἄδεια ἀναιρετή, οὐκ ἀπόδειξις τῆς ἕξεως.
fn eligible(store: &Store, signed: &Seals, seal: u8, policy: PolicyRequirements) -> bool {
    if seal >= 64 || !mint::signed_at(signed, seal) {
        return false;
    }
    let slot = store.slots[seal as usize];
    match slot {
        Slot::Standing(a) => {
            let held = restrict(store, &a.view);
            let window = Window {
                seen: closure(&held),
                signed: mint::masked(*signed, &a.view),
            };
            licensed(&held, &window, &a, seal, policy)
        }
        Slot::Empty | Slot::Account(_) | Slot::Assessment(_) => false,
    }
}

// Ἡ δέσμευσις τῆς ὄψεως (RQ25 §4.3)· ἐν πεπερασμένῳ σύμπαντι ταὐτότης.
fn commit(view: &[bool; 64]) -> [bool; 64] {
    *view
}

// Διάστημα ὀρθὸν καὶ ὡρισμένον, οὐκ ἀρχόμενον ἐν τῷ πρώτῳ χρόνῳ, ὥστε
// διάστημα πρότερον δυνατόν (RQ22 §10.2): ἄλλως οὐδεὶς προκάτοχος `precedes`
// πληροῖ.
fn followable(t: Time) -> bool {
    match t {
        Time::At(y) => y > 0,
        Time::Between(c, d) => c <= d && c > 0,
        Time::Unspecified => false,
    }
}

// Ἡ ἕξις ἧς ἡ συνέχεια μήπω κεῖται, τὰ δ' ἄλλα δεκτή, ἀναμένει (RQ25 §5.4), εἰ
// μόνον τὸ διάστημα αὐτῆς προκάτοχον δέχεσθαι δύναται.
fn waits(store: &Store, table: &[bool; 64], slot: Slot, index: u8) -> bool {
    match slot {
        Slot::Standing(a) => match a.continuation {
            Some(seal) => {
                seal < 64
                    && !present(store.slots[seal as usize])
                    && followable(a.issue.interval)
                    && standing_counts(&a, index)
                    && standing_cites(table, &a)
                    && standing_grounds(table, &a)
            }
            None => false,
        },
        Slot::Empty | Slot::Account(_) | Slot::Assessment(_) => false,
    }
}

fn widened(ready: bool, slot: Slot, waiting: bool) -> bool {
    ready || !present(slot) || waiting
}

// Αἱ κεναὶ θέσεις ὡς ἕτοιμαι προστίθενται, καὶ αἱ ἕξεις αἱ τὴν συνέχειαν
// ἀναμένουσαι, ὅπως ὁ ἐκκρεμὴς γονέα μόνον ἀναμένων δεκτὸς ᾖ (RQ25 §5.4).
fn widen_from(store: &Store, prev: &[bool; 64], table: [bool; 64], index: u8) -> [bool; 64] {
    if index >= 64 {
        return table;
    }
    let slot = store.slots[index as usize];
    let mut next = table;
    next[index as usize] = widened(table[index as usize], slot, waits(store, prev, slot, index));
    widen_from(store, prev, next, index + 1)
}

fn tolerant_from(store: &Store, table: [bool; 64], fuel: u8) -> [bool; 64] {
    if fuel == 0 {
        return table;
    }
    let next = widen_from(store, &table, round(store, &table), 0);
    tolerant_from(store, next, fuel - 1)
}

// Ἡ κλειστότης ἡ τὸ ἐκκρεμὲς ἀνεχομένη: ἡ κενὴ θέσις ἑτοίμη, οὐδὲν δὲ πλάσσεται·
// ὁ κύκλος ἐκτὸς μένει, ὡς καὶ ἡ ἀναγραφὴ ἡ καθ' αὑτὴν ἄδεκτος.
fn tolerant(store: &Store) -> [bool; 64] {
    tolerant_from(store, widen_from(store, &[false; 64], [false; 64], 0), 64)
}

// Ἡ θέσις ἐν τῇ ὄψει, κενὴ δέ (RQ25 L1).
fn absent_at(held: &Store, view: &[bool; 64], index: u8) -> bool {
    view[index as usize] && !present(held.slots[index as usize])
}

fn absent_from(held: &Store, view: &[bool; 64], index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if absent_at(held, view, index) {
        return true;
    }
    absent_from(held, view, index + 1)
}

// Χρωμένη ἀναφορὰ ἐκτὸς τῆς ὄψεως.
fn out_at(view: &[bool; 64], seal: u8, used: u8, position: u8) -> bool {
    position < used && !ready(view, seal)
}

fn witness_out(view: &[bool; 64], w: Witness, used: u8, position: u8) -> bool {
    position < used && w.grounded && !ready(view, w.seal)
}

fn continuation_out(view: &[bool; 64], continuation: Option<u8>) -> bool {
    match continuation {
        None => false,
        Some(seal) => !ready(view, seal),
    }
}

fn assessment_out(view: &[bool; 64], e: &Assessment) -> bool {
    out_at(view, e.evidence[0].seal, e.evidence_used, 0)
        || out_at(view, e.evidence[1].seal, e.evidence_used, 1)
        || out_at(view, e.evidence[2].seal, e.evidence_used, 2)
        || out_at(view, e.evidence[3].seal, e.evidence_used, 3)
        || out_at(view, e.supersedes[0], e.supersedes_used, 0)
        || out_at(view, e.supersedes[1], e.supersedes_used, 1)
}

fn standing_out(view: &[bool; 64], a: &StandingRecord) -> bool {
    out_at(view, a.evidence[0].seal, a.evidence_used, 0)
        || out_at(view, a.evidence[1].seal, a.evidence_used, 1)
        || out_at(view, a.evidence[2].seal, a.evidence_used, 2)
        || out_at(view, a.evidence[3].seal, a.evidence_used, 3)
        || out_at(view, a.supersedes[0], a.supersedes_used, 0)
        || out_at(view, a.supersedes[1], a.supersedes_used, 1)
        || witness_out(view, a.witnesses[0], a.witnesses_used, 0)
        || witness_out(view, a.witnesses[1], a.witnesses_used, 1)
        || witness_out(view, a.witnesses[2], a.witnesses_used, 2)
        || witness_out(view, a.witnesses[3], a.witnesses_used, 3)
        || witness_out(view, a.witnesses[4], a.witnesses_used, 4)
        || witness_out(view, a.witnesses[5], a.witnesses_used, 5)
        || continuation_out(view, a.continuation)
}

fn reaches_out(slot: Slot, view: &[bool; 64]) -> bool {
    match slot {
        Slot::Assessment(e) => assessment_out(view, &e),
        Slot::Standing(a) => standing_out(view, &a),
        Slot::Empty | Slot::Account(_) => false,
    }
}

// Ἡ ἀναφορὰ ἐκτός (RQ25 §5.1), πλὴν ἐν τῇ ἀκατεργάστῳ μετὰ κλειστότητος, ἐν ᾗ
// ὁ ἐκκρεμὴς ὁρατὸς μένει.
fn dangling_at(held: &Store, view: &[bool; 64], mode: ViewMode, index: u8) -> bool {
    if !view[index as usize] {
        return false;
    }
    match mode {
        ViewMode::RawPlusClosure => false,
        ViewMode::RawHoldings | ViewMode::SelectedEvidence => {
            reaches_out(held.slots[index as usize], view)
        }
    }
}

fn dangling_from(held: &Store, view: &[bool; 64], mode: ViewMode, index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if dangling_at(held, view, mode, index) {
        return true;
    }
    dangling_from(held, view, mode, index + 1)
}

// Ἡ ἔρεισις (RQ25 §5.4), ἐν παντὶ τρόπῳ: ἐν τῇ αὐστηρᾷ ἡ κλειστότης ἡ ὄψις
// αὐτή· ἐν ταῖς ἄλλαις ἡ ἀναγραφὴ ἐκτὸς τῆς ἐπεκτάσεως, ὡς ὁ κύκλος.
fn ungrounded_at(
    held: &Store,
    view: &[bool; 64],
    closed: &[bool; 64],
    tolerant: &[bool; 64],
    mode: ViewMode,
    index: u8,
) -> bool {
    if !view[index as usize] {
        return false;
    }
    match mode {
        ViewMode::RawHoldings => !closed[index as usize],
        ViewMode::SelectedEvidence | ViewMode::RawPlusClosure => {
            present(held.slots[index as usize]) && !tolerant[index as usize]
        }
    }
}

fn ungrounded_from(
    held: &Store,
    view: &[bool; 64],
    closed: &[bool; 64],
    tolerant: &[bool; 64],
    mode: ViewMode,
    index: u8,
) -> bool {
    if index >= 64 {
        return false;
    }
    if ungrounded_at(held, view, closed, tolerant, mode, index) {
        return true;
    }
    ungrounded_from(held, view, closed, tolerant, mode, index + 1)
}

fn own_seal_viewed(a: &StandingRecord) -> bool {
    ready(&a.view, a.seal)
}

fn predecessor_outside(a: &StandingRecord) -> bool {
    out_at(&a.view, a.supersedes[0], a.supersedes_used, 0)
        || out_at(&a.view, a.supersedes[1], a.supersedes_used, 1)
}

// Ὁ προκάτοχος ἄλλης ῥοῆς ἢ ἄλλου εἴδους (RQ22 §10.2).
fn foreign_at(held: &Store, a: &StandingRecord, seal: u8, used: u8, position: u8) -> bool {
    if position >= used || seal >= 64 {
        return false;
    }
    let slot = held.slots[seal as usize];
    match slot {
        Slot::Empty => false,
        Slot::Account(_) | Slot::Assessment(_) => true,
        Slot::Standing(p) => {
            let s = StandingStream {
                assessor: a.assessor,
                policy: a.policy,
                reading: a.reading,
                issue: a.issue,
            };
            !in_standing_stream(&p, s)
        }
    }
}

fn foreign_predecessor(held: &Store, a: &StandingRecord) -> bool {
    foreign_at(held, a, a.supersedes[0], a.supersedes_used, 0)
        || foreign_at(held, a, a.supersedes[1], a.supersedes_used, 1)
}

// Σφραγὶς ἐν τῇ ὄψει παροῦσα, σημειωθεῖσα οὐ πρὸ τῆς ἐκτιμήσεως αὐτῆς, ἧς ἡ
// σημείωσις `own` (RQ25 §3.6, RQ29): τ(r) < τ(a) ἀπαιτεῖται.
fn late_at(held: &Store, stamps: &Stamps, view: &[bool; 64], own: u8, index: u8) -> bool {
    view[index as usize] && present(held.slots[index as usize]) && stamps.0[index as usize] >= own
}

fn late_from(held: &Store, stamps: &Stamps, view: &[bool; 64], own: u8, index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if late_at(held, stamps, view, own, index) {
        return true;
    }
    late_from(held, stamps, view, own, index + 1)
}

fn late(held: &Store, stamps: &Stamps, a: &StandingRecord) -> bool {
    a.stamp_profile && a.seal < 64 && late_from(held, stamps, &a.view, stamps.0[a.seal as usize], 0)
}

// Ὁ πίναξ τῶν ἐλλειμμάτων (RQ25 §6.6)· ἀναφέρει, οὐκ ἀπορρίπτει, καὶ μόνον
// τὸ εἰς τὴν ὄψιν περιωρισμένον ἀπόθεμα ὁρᾷ.
fn legitimacy(store: &Store, stamps: &Stamps, a: &StandingRecord) -> [bool; 8] {
    let held = restrict(store, &a.view);
    let closed = closure(&held);
    let tolerant = tolerant(&held);
    [
        absent_from(&held, &a.view, 0),
        own_seal_viewed(a),
        dangling_from(&held, &a.view, a.mode, 0),
        ungrounded_from(&held, &a.view, &closed, &tolerant, a.mode, 0),
        predecessor_outside(a),
        continuation_out(&a.view, a.continuation),
        foreign_predecessor(&held, a),
        late(&held, stamps, a),
    ]
}

fn clear(defects: &[bool; 8]) -> bool {
    !defects[0]
        && !defects[1]
        && !defects[2]
        && !defects[3]
        && !defects[4]
        && !defects[5]
        && !defects[6]
        && !defects[7]
}

// Ἐκτίμησις ἢ ἕξις ἐν τῇ ὄψει ἀνυπόγραφος (RQ25 L2)· ὁ λόγος ἀναφέρεται, οὐχ
// ὑπογράφεται.
fn unsigned_at(held: &Store, signed: &Seals, view: &[bool; 64], index: u8) -> bool {
    if !view[index as usize] {
        return false;
    }
    let slot = held.slots[index as usize];
    match slot {
        Slot::Assessment(_) | Slot::Standing(_) => !mint::signed_at(signed, index),
        Slot::Empty | Slot::Account(_) => false,
    }
}

fn unsigned_from(held: &Store, signed: &Seals, view: &[bool; 64], index: u8) -> bool {
    if index >= 64 {
        return false;
    }
    if unsigned_at(held, signed, view, index) {
        return true;
    }
    unsigned_from(held, signed, view, index + 1)
}

// Πᾶσα ἐκτίμησις καὶ ἕξις ἐν τῇ ὄψει ὑπογεγραμμένη, ἐκ μόνων τῶν ἐν τῇ ὄψει.
fn authenticated(store: &Store, signed: &Seals, a: &StandingRecord) -> bool {
    !unsigned_from(&restrict(store, &a.view), signed, &a.view, 0)
}

// Ὁ ἐπαληθεύων (RQ25 §6.3): ἡ δέσμευσις ἴση, ὁ πίναξ καθαρός, πᾶν τὸ ὁρώμενον
// ὑπογεγραμμένον, ἡ ἄδεια.
fn verify(
    store: &Store,
    stamps: &Stamps,
    signed: &Seals,
    seal: u8,
    commitment: &[bool; 64],
    policy: PolicyRequirements,
) -> bool {
    if seal >= 64 {
        return false;
    }
    let slot = store.slots[seal as usize];
    match slot {
        Slot::Standing(a) => {
            same_table(&commit(&a.view), commitment, 0)
                && clear(&legitimacy(store, stamps, &a))
                && authenticated(store, signed, &a)
                && eligible(store, signed, seal, policy)
        }
        Slot::Empty | Slot::Account(_) | Slot::Assessment(_) => false,
    }
}

#[cfg(test)]
#[path = "attribution/laws.rs"]
mod laws;

#[cfg(test)]
#[path = "attribution/fixture.rs"]
mod fixture;
