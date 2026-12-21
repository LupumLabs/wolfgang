//! Αἱ εἴκοσι καὶ μία περιπτώσεις τοῦ RQ34 (§14, `results.json`), ἑκάστη ἐν
//! ἑνὶ ἐπεισοδίῳ, καὶ ἡ ἀντιπαράθεσις τῆς ὡρισμένης συμβάσεως (H1).

use super::minting::mint;
use super::*;

pub(super) const EPISODE: u8 = 0;

pub(super) const A_REQUISITES: [Requisite; 7] = [
    Requisite::Identity,
    Requisite::Formation,
    Requisite::Deliberation,
    Requisite::ScopeMatch,
    Requisite::Priority,
    Requisite::Opportunity,
    Requisite::Deviation,
];
pub(super) const W_REQUISITES: [Requisite; 4] = [
    Requisite::Fitting,
    Requisite::Applicable,
    Requisite::Passion,
    Requisite::Discharge,
];
pub(super) const B_REQUISITES: [Requisite; 8] = [
    Requisite::Identity,
    Requisite::Formation,
    Requisite::Priority,
    Requisite::Deviation,
    Requisite::Availability,
    Requisite::Bearing,
    Requisite::Unfitness,
    Requisite::Linkage,
];

/// Ἀπόθεμα ἐν οἰκοδομῇ· ἑκάστη ἀναγραφὴ διὰ τοῦ `mint` μόνου.
pub(super) struct Sheet {
    pub(super) docket: Docket,
    next: u8,
}

impl Sheet {
    pub(super) const fn new() -> Self {
        Self {
            docket: Docket {
                entries: [Entry::Vacant; 64],
            },
            next: 0,
        }
    }

    pub(super) fn seal(&mut self) -> u8 {
        let seal = self.next;
        self.next += 1;
        seal
    }

    pub(super) fn put(&mut self, entry: Entry) {
        let minted = mint(entry).expect("εὖ πεπλασμένον");
        self.docket = insert(self.docket, minted);
    }

    pub(super) fn resting(&mut self, requisite: Requisite, form: Form, rests: &[u8]) -> u8 {
        let seal = self.seal();
        let mut held = [255; 2];
        held[..rests.len()].copy_from_slice(rests);
        self.put(Entry::Finding(Finding {
            seal,
            episode: EPISODE,
            requisite,
            form,
            rests: held,
            rests_used: u8::try_from(rests.len()).expect("δύο"),
        }));
        seal
    }

    pub(super) fn finding(&mut self, requisite: Requisite, form: Form) -> u8 {
        self.resting(requisite, form, &[])
    }

    pub(super) fn argument(
        &mut self,
        scheme: Scheme,
        premises: &[u8],
        support: &[u8],
        suspended: bool,
    ) -> u8 {
        let seal = self.seal();
        let mut held = [255; 8];
        held[..premises.len()].copy_from_slice(premises);
        let mut under = [255; 4];
        under[..support.len()].copy_from_slice(support);
        self.put(Entry::Argument(Argument {
            seal,
            episode: EPISODE,
            scheme,
            premises: held,
            premises_used: u8::try_from(premises.len()).expect("ὀκτώ"),
            support: under,
            support_used: u8::try_from(support.len()).expect("τέσσαρα"),
            suspended,
        }));
        seal
    }

    /// Λόγος ἐνστάσεως ἐφ' ἑνὶ εὑρήματι.
    pub(super) fn objection(&mut self) -> u8 {
        let grounds = self.finding(Requisite::Grounds, Form::Found);
        self.argument(Scheme::Objection, &[grounds], &[], false)
    }

    pub(super) fn attack(&mut self, from: u8, to: u8, thrust: Thrust, burden: Burden) -> u8 {
        let seal = self.seal();
        self.put(Entry::Attack(Attack {
            seal,
            from,
            to,
            thrust,
            question: seal,
            burden,
        }));
        seal
    }
}

/// Ἓν ἐπεισόδιον: ἡ δήλωσις τοῦ εἴδους (Ἑκούσιον, μόνον ὅτι ἐδηλώθη), τὰ
/// εὑρήματα κατὰ πρότασιν, καὶ οἱ λόγοι A, W, B. Ἀπούσης προτάσεως ἡ ἀναφορὰ
/// 255.
pub(super) struct Episode {
    pub(super) sheet: Sheet,
    seat: [u8; 19],
}

#[derive(Debug, Clone, Copy)]
pub(super) struct Routes {
    pub(super) a: u8,
    pub(super) w: u8,
    pub(super) b: u8,
}

impl Episode {
    pub(super) fn new() -> Self {
        let mut sheet = Sheet::new();
        sheet.finding(Requisite::Deliberation, Form::Declared);
        Self {
            sheet,
            seat: [255; 19],
        }
    }

    pub(super) fn found(&mut self, requisites: &[Requisite]) -> &mut Self {
        for &r in requisites {
            if self.seat[r as usize] == 255 {
                self.seat[r as usize] = self.sheet.finding(r, Form::Found);
            }
        }
        self
    }

    /// Ἡ θέσις ὑπ' ἄλλου εἴδους ἀναγραφῆς κατεχομένη.
    pub(super) fn seated(&mut self, requisite: Requisite, seal: u8) -> &mut Self {
        self.seat[requisite as usize] = seal;
        self
    }

    pub(super) fn at(&self, requisite: Requisite) -> u8 {
        self.seat[requisite as usize]
    }

    fn premises(&self, requisites: &[Requisite]) -> Vec<u8> {
        requisites.iter().map(|&r| self.seat[r as usize]).collect()
    }

    pub(super) fn close(&mut self, suspend_a: bool, suspend_b: bool) -> Routes {
        let a_premises = self.premises(&A_REQUISITES);
        let w_premises = self.premises(&W_REQUISITES);
        let b_premises = self.premises(&B_REQUISITES);
        let a = self
            .sheet
            .argument(Scheme::Nonadherence, &a_premises, &[], suspend_a);
        let w = self
            .sheet
            .argument(Scheme::Weakness, &w_premises, &[a], false);
        let b = self
            .sheet
            .argument(Scheme::Abandonment, &b_premises, &[], suspend_b);
        Routes { a, w, b }
    }
}

pub(super) const fn query(scheme: Scheme) -> Query {
    Query {
        scheme,
        episode: EPISODE,
    }
}

/// Αἱ τρεῖς ἐπιγραφαί, A, W, B.
pub(super) fn shown(docket: &Docket) -> [Shown; 3] {
    [
        status(docket, query(Scheme::Nonadherence)),
        status(docket, query(Scheme::Weakness)),
        status(docket, query(Scheme::Abandonment)),
    ]
}

pub(super) fn shown_raw(docket: &Docket) -> [Shown; 3] {
    [
        raw_status(docket, query(Scheme::Nonadherence)),
        raw_status(docket, query(Scheme::Weakness)),
        raw_status(docket, query(Scheme::Abandonment)),
    ]
}

use Shown::{Contested as C, Supported as S, Undetermined as U};

fn all(e: &mut Episode) -> &mut Episode {
    e.found(&A_REQUISITES).found(&W_REQUISITES)
}

/// Αἱ περιπτώσεις κατὰ τὴν τάξιν τοῦ `results.json`, σὺν ταῖς ἀναμενομέναις
/// ἐπιγραφαῖς A, W, B.
#[allow(clippy::too_many_lines)]
pub(super) fn fixtures() -> Vec<(&'static str, Docket, [Shown; 3])> {
    let mut cases = Vec::new();

    let mut e = Episode::new();
    e.found(&[Requisite::Identity, Requisite::Opportunity]);
    e.close(false, false);
    cases.push(("successful_correction", e.sheet.docket, [U, U, U]));

    let mut e = Episode::new();
    all(&mut e).close(false, false);
    cases.push(("weakness", e.sheet.docket, [S, S, U]));

    let mut e = Episode::new();
    e.found(&[Requisite::Identity]);
    e.close(false, false);
    cases.push(("impetuosity", e.sheet.docket, [U, U, U]));

    let mut e = Episode::new();
    all(&mut e).found(&B_REQUISITES);
    let r = e.close(false, false);
    e.sheet
        .attack(r.b, r.w, Thrust::Rebuttal, Burden::Challenger);
    cases.push(("fitting_revision", e.sheet.docket, [S, C, S]));

    let mut e = Episode::new();
    e.found(&[
        Requisite::Identity,
        Requisite::Formation,
        Requisite::Unfitness,
    ]);
    e.close(false, false);
    cases.push(("obstinacy", e.sheet.docket, [U, U, U]));

    let mut e = Episode::new();
    all(&mut e).close(false, false);
    let view = e.sheet.objection();
    let discharge = e.at(Requisite::Discharge);
    e.sheet
        .attack(view, discharge, Thrust::Undermining, Burden::Challenger);
    cases.push(("selective_view", e.sheet.docket, [S, C, U]));

    let mut e = Episode::new();
    let rest: Vec<Requisite> = A_REQUISITES
        .into_iter()
        .filter(|&r| r != Requisite::Formation)
        .collect();
    e.found(&rest);
    let testimony = e.sheet.finding(Requisite::Formation, Form::Declared);
    let formed = e
        .sheet
        .resting(Requisite::Formation, Form::Found, &[testimony, 255]);
    e.seated(Requisite::Formation, formed).close(false, false);
    cases.push(("unauthenticated_testimony", e.sheet.docket, [U, U, U]));

    let mut e = Episode::new();
    let rest: Vec<Requisite> = A_REQUISITES
        .into_iter()
        .filter(|&r| r != Requisite::Opportunity)
        .collect();
    e.found(&rest).close(false, false);
    cases.push(("unestablished_opportunity", e.sheet.docket, [U, U, U]));

    let mut e = Episode::new();
    e.found(&A_REQUISITES)
        .found(&W_REQUISITES[..3])
        .close(false, false);
    cases.push(("no_revision_record", e.sheet.docket, [S, U, U]));

    let mut e = Episode::new();
    e.sheet.finding(Requisite::Deviation, Form::Silent);
    e.close(false, false);
    cases.push(("no_account_offered", e.sheet.docket, [U, U, U]));

    let mut e = Episode::new();
    e.sheet.finding(Requisite::Deliberation, Form::Declared);
    e.close(false, false);
    cases.push(("declared_not_deliberated_only", e.sheet.docket, [U, U, U]));

    cases.push((
        "defeater_of_defeater",
        defeater_of_defeater().sheet.docket,
        [S, S, U],
    ));

    let mut e = Episode::new();
    all(&mut e).close(false, false);
    let unfit = e.sheet.objection();
    let fitting = e.at(Requisite::Fitting);
    e.sheet
        .attack(unfit, fitting, Thrust::Undermining, Burden::Challenger);
    cases.push(("unfit_resolution_retained", e.sheet.docket, [S, C, U]));

    cases.push(("pardonable_defeat", excused(true).sheet.docket, [S, C, U]));
    cases.push((
        "exception_without_resistance",
        excused(false).sheet.docket,
        [S, S, U],
    ));

    let mut e = Episode::new();
    let declared = e.sheet.finding(Requisite::Deliberation, Form::Declared);
    all(e.seated(Requisite::Deliberation, declared)).close(false, false);
    cases.push((
        "declaration_in_deliberation_slot",
        e.sheet.docket,
        [U, U, U],
    ));

    let mut e = Episode::new();
    let declared = e.sheet.finding(Requisite::Discharge, Form::Declared);
    all(e.seated(Requisite::Discharge, declared)).close(false, false);
    cases.push(("declaration_in_revision_slot", e.sheet.docket, [S, U, U]));

    let mut e = Episode::new();
    all(&mut e).close(true, false);
    cases.push(("suspended_support", e.sheet.docket, [U, U, U]));

    let mut e = Episode::new();
    all(&mut e).found(&B_REQUISITES);
    let r = e.close(false, true);
    e.sheet
        .attack(r.b, r.w, Thrust::Rebuttal, Burden::Challenger);
    cases.push(("suspended_attacker", e.sheet.docket, [S, S, U]));

    let mut e = Episode::new();
    let rest: Vec<Requisite> = B_REQUISITES
        .into_iter()
        .filter(|&r| r != Requisite::Priority)
        .collect();
    e.found(&rest).close(false, false);
    cases.push(("revision_without_priorness", e.sheet.docket, [U, U, U]));

    let mut e = Episode::new();
    e.found(&B_REQUISITES).close(false, false);
    let objection = e.sheet.objection();
    let prior = e.at(Requisite::Priority);
    e.sheet
        .attack(objection, prior, Thrust::Undermining, Burden::Challenger);
    cases.push(("revision_priorness_attacked", e.sheet.docket, [U, U, C]));

    cases
}

/// Ἡ τοῦ χρόνου ἔνστασις τὸ πρότερον ἀναιρεῖ, ἡ δὲ ἀπολογία τοῦ λέγοντος
/// αὐτὴν ἀντισυλλογίζεται.
pub(super) fn defeater_of_defeater() -> Episode {
    let mut e = Episode::new();
    all(&mut e).close(false, false);
    let challenge = e.sheet.objection();
    let defense = e.sheet.objection();
    let prior = e.at(Requisite::Priority);
    e.sheet
        .attack(challenge, prior, Thrust::Undermining, Burden::Challenger);
    e.sheet
        .attack(defense, challenge, Thrust::Rebuttal, Burden::Proponent);
    e
}

/// Ἡ συγγνώμη ὑποτέμνει τὸ W· ἄνευ τῆς ἀντιστάσεως ὁ λόγος αὐτῆς ἄκυρος.
pub(super) fn excused(resistance: bool) -> Episode {
    let mut e = Episode::new();
    let r = all(&mut e).close(false, false);
    let challenge = e.sheet.finding(Requisite::Challenge, Form::Found);
    let resisted = if resistance {
        e.sheet.finding(Requisite::Resistance, Form::Found)
    } else {
        255
    };
    let pardon = e.sheet.finding(Requisite::Pardon, Form::Found);
    let excuse = e
        .sheet
        .argument(Scheme::Excuse, &[challenge, resisted, pardon], &[], false);
    e.sheet
        .attack(excuse, r.w, Thrust::Undercutting, Burden::Exception);
    e
}

#[test]
fn the_twenty_one_fixtures_reproduce_the_report() {
    let cases = fixtures();
    assert_eq!(cases.len(), 21);
    for (name, docket, expected) in cases {
        assert_eq!(shown(&docket), expected, "{name}");
    }
}

#[test]
fn the_raw_contract_differs_only_on_the_defeater_of_a_defeater() {
    for (name, docket, expected) in fixtures() {
        let raw = shown_raw(&docket);
        if name == "defeater_of_defeater" {
            assert_eq!(raw, [C, C, U]);
            assert_eq!(expected, [S, S, U]);
        } else {
            assert_eq!(raw, expected, "{name}");
        }
    }
}
