import Correction.Funs

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.Correction

abbrev State := ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις»
abbrev Spectrum := ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα»
abbrev Virtue := ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική»
abbrev triad := ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική».«τριάς»
abbrev row := ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«ἀρετή»
abbrev realize := ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«πραγματοῦσθαι_κατὰ_ἦθος»
abbrev disclose := ethos.«ἦθος».«παιδεία».«ἀποκάλυψις».«ἀποκαλύπτειν»
abbrev JusticeLean := ethos.«ἦθος».«ἕξις».«ῥοπὴ_δικαιοσύνης».«ῬοπὴΔικαιοσύνης»
abbrev projectJustice := ethos.«ἦθος».«ἕξις».«ῥοπὴ_δικαιοσύνης».«ῬοπὴΔικαιοσύνης».«κατάστασις»

deriving instance DecidableEq for
  Aeneas.Std.Error, Aeneas.Std.Result,
  ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις»,
  ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα»,
  ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς»

/-- The faculty domain; the low-level forward API still accepts every raw state. -/
def Admissible (virtue : Virtue) (lean : State) : Prop :=
  triad virtue ≠ ok none ∨ lean ≠ .«Ἔλλειψις»

/-- The actual justice conversion has exactly the inverse theorem's domain. -/
theorem justice_projection_iff_admissible (lean : State) :
    (∃ projection : JusticeLean, projectJustice projection = ok lean) ↔
      Admissible .«Δικαιοσύνη» lean := by
  cases lean with
  | «Μέσον» =>
    constructor
    · intro _; exact Or.inr (by decide)
    · intro _; exact ⟨.«Οὐδεμία», rfl⟩
  | «Ὑπερβολή» =>
    constructor
    · intro _; exact Or.inr (by decide)
    · intro _; exact ⟨.«ΠρὸςἈδικίαν», rfl⟩
  | «Ἔλλειψις» =>
    constructor
    · rintro ⟨projection, h⟩
      cases projection <;> cases h
    · intro h
      have excluded : ¬ Admissible .«Δικαιοσύνη» .«Ἔλλειψις» := by
        unfold Admissible
        decide
      exact (excluded h).elim

private theorem forall_state (p : State → Prop) :
    (∀ s, p s) ↔ (p .«Μέσον» ∧ p .«Ὑπερβολή» ∧ p .«Ἔλλειψις») := by
  constructor
  · intro h
    exact ⟨h _, h _, h _⟩
  · rintro ⟨hm, hh, he⟩ s
    cases s <;> assumption

set_option maxHeartbeats 12000000 in
/-- The inverse returns precisely a singleton admissible forward fiber. -/
theorem disclosure_iff_unique (aim actual : Spectrum) (virtue : Virtue)
    (sameRow : row aim = ok virtue) (lean : State) :
    disclose aim actual virtue = ok (some lean) ↔
      Admissible virtue lean ∧ realize aim lean = ok actual ∧
        ∀ other, Admissible virtue other → realize aim other = ok actual → other = lean := by
  cases aim <;>
    simp only [row, ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«ἀρετή»,
      Result.ok.injEq] at sameRow <;>
    subst virtue <;> cases actual <;> cases lean <;>
    simp only [forall_state] <;> unfold Admissible <;> decide

/-- The row premise suffices for a normal inverse result, including abstention. -/
theorem disclosure_total (aim actual : Spectrum) (virtue : Virtue)
    (sameRow : row aim = ok virtue) :
    ∃ result, disclose aim actual virtue = ok result := by
  cases aim <;>
    simp only [row, ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«ἀρετή»,
      Result.ok.injEq] at sameRow <;>
    subst virtue <;> cases actual <;> exact ⟨_, rfl⟩

/-- Abstention includes both impossible and ambiguous forward fibers. -/
theorem no_disclosure_iff (aim actual : Spectrum) (virtue : Virtue)
    (sameRow : row aim = ok virtue) :
    disclose aim actual virtue = ok none ↔
      ¬ ∃! lean, Admissible virtue lean ∧ realize aim lean = ok actual := by
  constructor
  · intro hnone ⟨lean, hfits, hunique⟩
    have hsome := (disclosure_iff_unique aim actual virtue sameRow lean).mpr
      ⟨hfits.1, hfits.2, fun other ha hr => hunique other ⟨ha, hr⟩⟩
    rw [hnone] at hsome
    cases hsome
  · intro h
    obtain ⟨result, hresult⟩ := disclosure_total aim actual virtue sameRow
    cases result with
    | none => exact hresult
    | some lean =>
      obtain ⟨ha, hr, hu⟩ :=
        (disclosure_iff_unique aim actual virtue sameRow lean).mp hresult
      exact (h ⟨lean, ⟨ha, hr⟩, fun other hfits => hu other hfits.1 hfits.2⟩).elim

/-- The raw state API has a collision excluded by the projection contract. -/
theorem justice_raw_collision :
    realize .«Δικαιοσύνη» .«Ὑπερβολή» = ok .«Ἀδικία» ∧
    realize .«Δικαιοσύνη» .«Ἔλλειψις» = ok .«Ἀδικία» ∧
    ((.«Ὑπερβολή» : State) ≠ .«Ἔλλειψις») ∧
    ¬ Admissible .«Δικαιοσύνη» .«Ἔλλειψις» := by
  unfold Admissible
  decide

/-- info: 'Ethos.Verification.Correction.justice_projection_iff_admissible' does not depend on any axioms -/
#guard_msgs in
#print axioms justice_projection_iff_admissible

/-- info: 'Ethos.Verification.Correction.disclosure_iff_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disclosure_iff_unique

/-- info: 'Ethos.Verification.Correction.disclosure_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disclosure_total

/-- info: 'Ethos.Verification.Correction.no_disclosure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_disclosure_iff

/-- info: 'Ethos.Verification.Correction.justice_raw_collision' does not depend on any axioms -/
#guard_msgs in
#print axioms justice_raw_collision


end Ethos.Verification.Correction
