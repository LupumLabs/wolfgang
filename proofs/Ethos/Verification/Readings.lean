import Readings.Funs

open Aeneas Aeneas.Std Result

/-!
# Assessments across four Greek cases

The private Rust fixture supplies the assessment functions. The list fold
below composes its extracted report projection and evidence union. A report
can support or oppose a proposition at one exact scope. Each assessment
preserves its input facets. Only the courage assessment carries its full
avowal report through the projection to an interpretive gloss.
-/

namespace Ethos.Verification.Readings

open readings

deriving instance DecidableEq for readings.Scope, readings.Proposition, readings.Role,
  readings.Polarity, readings.Evidence

/-! ## Admissible reports -/

theorem same_scope_exact (s t : Scope) : same_scope s t = ok (decide (s = t)) := by
  cases s with
  | mk d a b o t₁ =>
    cases t with
    | mk e u v p t₂ =>
      by_cases hd : d = e <;> by_cases ha : a = u <;> by_cases hb : b = v <;>
        by_cases ho : o = p <;> by_cases ht : t₁ = t₂ <;>
        simp [same_scope, Scope.mk.injEq, hd, ha, hb, ho, ht]

theorem same_proposition_exact (p q : Proposition) :
    same_proposition p q = ok (decide (p = q)) := by cases p <;> cases q <;> rfl

/-- The report's assertion time and witness stay on the source record.
The described time, both parties, deed and occasion are bound by scope equality. -/
def Matches (s : Scope) (p : Proposition) (pol : Polarity) (r : FactReport) : Prop :=
  s = r.scope ∧ p = r.proposition ∧ r.role = .DefeasibleSupport ∧ r.polarity = pol

instance (s : Scope) (p : Proposition) (pol : Polarity) (r : FactReport) :
    Decidable (Matches s p pol r) := by unfold Matches; infer_instance

theorem fact_evidence_exact (s : Scope) (p : Proposition) (r : FactReport) :
    fact_evidence s p r =
      ok ⟨decide (Matches s p .Affirmative r), decide (Matches s p .Contrary r)⟩ := by
  rcases r with ⟨t, q, role, pol, w, atTime⟩
  by_cases hs : s = t <;> by_cases hp : p = q <;> cases role <;> cases pol <;>
    simp [fact_evidence, same_scope_exact, same_proposition_exact, Matches, hs, hp, bind_tc_ok]

theorem merge_evidence_exact (l r : Evidence) :
    merge_evidence l r = ok ⟨l.support || r.support, l.contrary || r.contrary⟩ := by
  rcases l with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem merge_evidence_laws (a b c : Evidence) :
    merge_evidence a b = merge_evidence b a ∧ merge_evidence a a = ok a ∧
      (do let ab ← merge_evidence a b; merge_evidence ab c) =
      (do let bc ← merge_evidence b c; merge_evidence a bc) := by
  constructor
  · simp [merge_evidence_exact, Bool.or_comm]
  constructor
  · cases a; simp [merge_evidence_exact]
  · simp only [merge_evidence_exact, bind_tc_ok, Bool.or_assoc]

/-- This Lean fold calls the two extracted Rust operations on each report. -/
def collect (s : Scope) (p : Proposition) : List FactReport → Result Evidence
  | [] => ok ⟨false, false⟩
  | r :: rs => do
    let head ← fact_evidence s p r
    let tail ← collect s p rs
    merge_evidence head tail

theorem collect_exact (s : Scope) (p : Proposition) (rs : List FactReport) :
    collect s p rs = ok ⟨rs.any (fun r => decide (Matches s p .Affirmative r)),
      rs.any (fun r => decide (Matches s p .Contrary r))⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [collect, fact_evidence_exact, ih, merge_evidence_exact, bind_tc_ok, List.any_cons]

/-- In particular, each polarity requires its own scoped witness.
Reordering, duplicating or redelivering reports preserves both results. -/
theorem collect_witnesses (s : Scope) (p : Proposition) (rs : List FactReport) (e : Evidence) :
    collect s p rs = ok e ↔
      (e.support = true ↔ ∃ r ∈ rs, Matches s p .Affirmative r) ∧
      (e.contrary = true ↔ ∃ r ∈ rs, Matches s p .Contrary r) := by
  rw [collect_exact, Result.ok.injEq]
  cases e with
  | mk a b =>
    simp only [Evidence.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp [List.any_eq_true]
    · rintro ⟨ha, hb⟩
      constructor
      · apply Bool.eq_iff_iff.mpr
        simpa only [List.any_eq_true, decide_eq_true_eq] using ha.symm
      · apply Bool.eq_iff_iff.mpr
        simpa only [List.any_eq_true, decide_eq_true_eq] using hb.symm

theorem collect_same_members (s : Scope) (p : Proposition) (xs ys : List FactReport)
    (h : ∀ r, r ∈ xs ↔ r ∈ ys) : collect s p xs = collect s p ys := by
  rw [collect_exact, collect_exact]
  congr 2 <;> apply Bool.eq_iff_iff.mpr <;> simp only [List.any_eq_true, h]

/-- An empty facet first acquires unopposed support precisely when the added
report supplies an admissible affirmative witness for that very facet. -/
theorem first_support_iff (s : Scope) (p : Proposition) (rs : List FactReport) (r : FactReport)
    (h : collect s p rs = ok ⟨false, false⟩) :
    collect s p (r :: rs) = ok ⟨true, false⟩ ↔ Matches s p .Affirmative r := by
  rw [collect, fact_evidence_exact, h, bind_tc_ok, bind_tc_ok, merge_evidence_exact]
  by_cases hyes : Matches s p .Affirmative r
  · have hno : ¬ Matches s p .Contrary r := by
      intro hc
      exact Polarity.noConfusion (hyes.2.2.2.symm.trans hc.2.2.2)
    simp [hyes, hno]
  · simp [hyes]

/-- The factual projection forgets the witness and assertion time. Anyone
needing either must retain the source reports beside the two evidence bits. -/
theorem fact_projection_forgets_provenance (s : Scope) (p : Proposition) (r : FactReport)
    (w t : U8) :
    fact_evidence s p { r with witness := w, stated := t } = fact_evidence s p r := by
  cases r
  rfl

/-! ## III.7 (1115b22–24, 1116a10–12) and III.9 (1117b7–9). The avowal and the gloss -/

theorem courage_admission (s : Scope) (v : CourageReading) (r : AvowalReport) :
    assess_courage s v r =
      (if s = r.scope ∧ r.role = .DeclarationMade then do
        let g ← gloss v r.avowal
        ok (some (CourageAssessment.mk r g))
      else ok none) := by
  rcases r with ⟨t, a, w, who, when_, role⟩
  by_cases h : s = t <;> cases role <;>
    simp [assess_courage, same_scope_exact, h, bind_tc_ok]

theorem courage_readback (s : Scope) (v : CourageReading) (r : AvowalReport)
    (out : CourageAssessment) :
    assess_courage s v r = ok (some out) ↔ s = r.scope ∧ r.role = .DeclarationMade ∧
      out.source = r ∧ gloss v r.avowal = ok out.gloss := by
  rw [courage_admission]
  by_cases hs : s = r.scope <;> by_cases hr : r.role = .DeclarationMade <;>
    simp [hs, hr]
  cases out with
  | mk source g =>
    cases v <;> cases ha : r.avowal <;>
      simp [gloss, bind_tc_ok, CourageAssessment.mk.injEq, eq_comm]

theorem courage_gloss_agrees_iff (a : Avowal) :
    gloss .SeparateGrounds a = gloss .SingleNobleEnd a ↔
      a = .PublicReproach ∨ a = .ThreatenedPenalty := by cases a <;> simp [gloss]

theorem courage_gloss_loses_avowal :
    ¬ ∃ restore : Gloss → Avowal, ∀ a g, gloss .SingleNobleEnd a = ok g → restore g = a := by
  rintro ⟨f, h⟩
  have h₁ := h .DoingFine .NobleEnd rfl
  have h₂ := h .ShamefulOmission .NobleEnd rfl
  rw [h₁] at h₂
  cases h₂

/-! ## IX.2 (1165a10–13). The reverse request and the assessment of refusal -/

theorem requital_readback (claim appearance : Evidence) :
    assess_requital .ApparentJustification claim appearance =
      ok ⟨claim, .ApparentJustification appearance⟩ ∧
    assess_requital .ExcuseOnly claim appearance = ok ⟨claim, .Excuse appearance⟩ := ⟨rfl, rfl⟩

/-- The role of the appearance differs in the two outputs even when its
support is missing or contested. Neither tag changes the actual like-claim. -/
theorem requital_roles_distinct (claim appearance : Evidence) :
    assess_requital .ApparentJustification claim appearance ≠
      assess_requital .ExcuseOnly claim appearance := by
  rw [(requital_readback ..).1, (requital_readback ..).2]
  simp

/-- Even a newly admitted credible-appearance report leaves the evidence
about the actual claim untouched, for every earlier collection of reports. -/
theorem requital_appearance_preserves_claim (s : Scope) (rs : List FactReport) (r : FactReport)
    (h : r.proposition = .CredibleAppearance) :
    collect s .LikeClaim (r :: rs) = collect s .LikeClaim rs := by
  simp [collect_exact, List.any_cons, Matches, h]

/-! ## VI.11 (1143a19–24) and IX.9 (1170b10–14). Correctness and common inquiry -/

/-- Conjunction in this fixture needs both supports. Either contrary witness
contributes, including when the other facet has neither polarity. -/
def joint (l r : Evidence) : Evidence := ⟨l.support && r.support, l.contrary || r.contrary⟩

theorem conjunct_exact (l r : Evidence) : conjunct l r = ok (joint l r) := by
  rcases l with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem equity_readback (c x : Evidence) :
    assess_equity .JudgedObject c x = ok ⟨c, x, c⟩ ∧
    assess_equity .JudgingPerson c x = ok ⟨c, x, joint c x⟩ := by
  exact ⟨rfl, by simp [assess_equity, conjunct_exact, bind_tc_ok]⟩

theorem shared_life_readback (q x : Evidence) :
    assess_shared_life .SharingExplains q x = ok ⟨q, x, q⟩ ∧
    assess_shared_life .RequiresPresence q x = ok ⟨q, x, joint q x⟩ := by
  exact ⟨rfl, by simp [assess_shared_life, conjunct_exact, bind_tc_ok]⟩

private theorem joint_agrees_iff (c x : Evidence) :
    c = joint c x ↔
      (c.support = true → x.support = true) ∧ (x.contrary = true → c.contrary = true) := by
  rcases c with ⟨a, b⟩
  rcases x with ⟨y, z⟩
  cases a <;> cases b <;> cases y <;> cases z <;> decide

theorem equity_agrees_iff (c x : Evidence) :
    assess_equity .JudgedObject c x = assess_equity .JudgingPerson c x ↔
      (c.support = true → x.support = true) ∧ (x.contrary = true → c.contrary = true) := by
  rw [(equity_readback ..).1, (equity_readback ..).2]
  simpa only [Result.ok.injEq, EquityAssessment.mk.injEq, true_and] using joint_agrees_iff c x

theorem shared_life_agrees_iff (q x : Evidence) :
    assess_shared_life .SharingExplains q x = assess_shared_life .RequiresPresence q x ↔
      (q.support = true → x.support = true) ∧ (x.contrary = true → q.contrary = true) := by
  rw [(shared_life_readback ..).1, (shared_life_readback ..).2]
  simpa only [Result.ok.injEq, SharedLifeAssessment.mk.injEq, true_and] using joint_agrees_iff q x

/-- The same conclusion with exactly one supported polarity. -/
def GroundedAgreement (l r : Evidence) : Prop := l = r ∧ l.support ≠ l.contrary

private theorem grounded_joint_iff (c x : Evidence) :
    GroundedAgreement c (joint c x) ↔
      (c = ⟨true, false⟩ ∧ x = ⟨true, false⟩) ∨ c = ⟨false, true⟩ := by
  rcases c with ⟨a, b⟩
  rcases x with ⟨y, z⟩
  cases a <;> cases b <;> cases y <;> cases z <;> simp [GroundedAgreement, joint]

theorem equity_grounded_iff (c x : Evidence) (o a : EquityAssessment)
    (ho : assess_equity .JudgedObject c x = ok o) (ha : assess_equity .JudgingPerson c x = ok a) :
    GroundedAgreement o.gnome a.gnome ↔
      (c = ⟨true, false⟩ ∧ x = ⟨true, false⟩) ∨ c = ⟨false, true⟩ := by
  rw [(equity_readback ..).1] at ho
  rw [(equity_readback ..).2] at ha
  cases ho; cases ha
  exact grounded_joint_iff c x

theorem shared_life_grounded_iff (q x : Evidence) (a b : SharedLifeAssessment)
    (ha : assess_shared_life .SharingExplains q x = ok a)
    (hb : assess_shared_life .RequiresPresence q x = ok b) :
    GroundedAgreement a.shared_life b.shared_life ↔
      (q = ⟨true, false⟩ ∧ x = ⟨true, false⟩) ∨ q = ⟨false, true⟩ := by
  rw [(shared_life_readback ..).1] at ha
  rw [(shared_life_readback ..).2] at hb
  cases ha; cases hb
  exact grounded_joint_iff q x

/-- With an unopposed base, the stricter reading reproduces all four states
of standing or presence. This includes missing, contrary and contested facets. -/
theorem supported_base_controls (x : Evidence) :
    assess_equity .JudgingPerson ⟨true, false⟩ x = ok ⟨⟨true, false⟩, x, x⟩ ∧
    assess_shared_life .RequiresPresence ⟨true, false⟩ x = ok ⟨⟨true, false⟩, x, x⟩ := by
  rw [(equity_readback ..).2, (shared_life_readback ..).2]
  cases x
  simp [joint]

/-- An identified affirmative witness and no matching contrary witness. -/
def Unopposed (s : Scope) (p : Proposition) (rs : List FactReport) : Prop :=
  (∃ r ∈ rs, Matches s p .Affirmative r) ∧ ¬ ∃ r ∈ rs, Matches s p .Contrary r

private theorem collect_unopposed_iff (s : Scope) (p : Proposition) (rs : List FactReport) :
    collect s p rs = ok ⟨true, false⟩ ↔ Unopposed s p rs := by
  simpa [Unopposed] using collect_witnesses s p rs ⟨true, false⟩

def equityFromReports (s : Scope) (v : EquityReading) (rs : List FactReport) :
    Result EquityAssessment := do
  let c ← collect s .CorrectInCase rs
  let x ← collect s .EquitableAssessor rs
  assess_equity v c x

/-- Given an unopposed finding of correctness, the readings agree exactly
when the same report collection supplies an unopposed witness about this assessor. -/
theorem equity_standing_witness_iff (s : Scope) (rs : List FactReport)
    (h : Unopposed s .CorrectInCase rs) :
    equityFromReports s .JudgedObject rs = equityFromReports s .JudgingPerson rs ↔
      Unopposed s .EquitableAssessor rs := by
  have hc := (collect_unopposed_iff ..).2 h
  simp only [equityFromReports, hc, bind_tc_ok]
  simp only [collect_exact, bind_tc_ok, equity_agrees_iff]
  simp [Unopposed, List.any_eq_true]

def sharedLifeFromReports (s : Scope) (v : SharedLifeReading) (rs : List FactReport) :
    Result SharedLifeAssessment := do
  let q ← collect s .SharedInquiry rs
  let x ← collect s .CoPresence rs
  assess_shared_life v q x

/-- On an evidenced joint inquiry, agreement requires an unopposed witness
to presence for these participants and this occasion. -/
theorem shared_life_presence_witness_iff (s : Scope) (rs : List FactReport)
    (h : Unopposed s .SharedInquiry rs) :
    sharedLifeFromReports s .SharingExplains rs = sharedLifeFromReports s .RequiresPresence rs ↔
      Unopposed s .CoPresence rs := by
  have hc := (collect_unopposed_iff ..).2 h
  simp only [sharedLifeFromReports, hc, bind_tc_ok]
  simp only [collect_exact, bind_tc_ok, shared_life_agrees_iff]
  simp [Unopposed, List.any_eq_true]

private def exampleReport (s : Scope) (p : Proposition) (pol : Polarity) (w t : U8) : FactReport :=
  ⟨s, p, .DefeasibleSupport, pol, w, t⟩

/-- One witnessed correct judgment. An additional affirmative standing
report makes the assessor reading agree with the object reading. -/
theorem novice_control (s : Scope) (w t : U8) :
    let rs := [exampleReport s .CorrectInCase .Affirmative w t]
    let standing := exampleReport s .EquitableAssessor .Affirmative w t
    let yes : Evidence := ⟨true, false⟩
    let missing : Evidence := ⟨false, false⟩
    equityFromReports s .JudgedObject rs = ok ⟨yes, missing, yes⟩ ∧
    equityFromReports s .JudgingPerson rs = ok ⟨yes, missing, missing⟩ ∧
    equityFromReports s .JudgingPerson (standing :: rs) = ok ⟨yes, yes, yes⟩ := by
  simp [equityFromReports, collect_exact, exampleReport, Matches, assess_equity, conjunct_exact,
    joint, bind_tc_ok]

/-- A remote inquiry with affirmative evidence of inquiry and contrary
evidence of presence separates the readings. Co-location alone cannot
supply evidence of shared inquiry under either reading. -/
theorem shared_inquiry_control (s : Scope) (w t : U8) :
    let remote := [exampleReport s .SharedInquiry .Affirmative w t,
      exampleReport s .CoPresence .Contrary w t]
    let silent := [exampleReport s .CoPresence .Affirmative w t]
    let yes : Evidence := ⟨true, false⟩
    let no : Evidence := ⟨false, true⟩
    let missing : Evidence := ⟨false, false⟩
    sharedLifeFromReports s .SharingExplains remote = ok ⟨yes, no, yes⟩ ∧
    sharedLifeFromReports s .RequiresPresence remote = ok ⟨yes, no, no⟩ ∧
    sharedLifeFromReports s .SharingExplains silent = ok ⟨missing, yes, missing⟩ ∧
    sharedLifeFromReports s .RequiresPresence silent = ok ⟨missing, yes, missing⟩ := by
  simp [sharedLifeFromReports, collect_exact, exampleReport, Matches, assess_shared_life,
    conjunct_exact, joint, bind_tc_ok]

/-- info: 'Ethos.Verification.Readings.same_scope_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms same_scope_exact

/-- info: 'Ethos.Verification.Readings.same_proposition_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms same_proposition_exact

/-- info: 'Ethos.Verification.Readings.fact_evidence_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fact_evidence_exact

/-- info: 'Ethos.Verification.Readings.merge_evidence_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms merge_evidence_exact

/-- info: 'Ethos.Verification.Readings.merge_evidence_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms merge_evidence_laws

/-- info: 'Ethos.Verification.Readings.collect_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms collect_exact

/-- info: 'Ethos.Verification.Readings.collect_witnesses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms collect_witnesses

/-- info: 'Ethos.Verification.Readings.collect_same_members' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms collect_same_members

/-- info: 'Ethos.Verification.Readings.first_support_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms first_support_iff

/-- info: 'Ethos.Verification.Readings.fact_projection_forgets_provenance' does not depend on any axioms -/
#guard_msgs in
#print axioms fact_projection_forgets_provenance

/-- info: 'Ethos.Verification.Readings.courage_admission' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms courage_admission

/-- info: 'Ethos.Verification.Readings.courage_readback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms courage_readback

/-- info: 'Ethos.Verification.Readings.courage_gloss_agrees_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms courage_gloss_agrees_iff

/-- info: 'Ethos.Verification.Readings.courage_gloss_loses_avowal' does not depend on any axioms -/
#guard_msgs in
#print axioms courage_gloss_loses_avowal

/-- info: 'Ethos.Verification.Readings.requital_readback' does not depend on any axioms -/
#guard_msgs in
#print axioms requital_readback

/-- info: 'Ethos.Verification.Readings.requital_roles_distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms requital_roles_distinct

/-- info: 'Ethos.Verification.Readings.requital_appearance_preserves_claim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms requital_appearance_preserves_claim

/-- info: 'Ethos.Verification.Readings.conjunct_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms conjunct_exact

/-- info: 'Ethos.Verification.Readings.equity_readback' depends on axioms: [propext] -/
#guard_msgs in
#print axioms equity_readback

/-- info: 'Ethos.Verification.Readings.shared_life_readback' depends on axioms: [propext] -/
#guard_msgs in
#print axioms shared_life_readback

/-- info: 'Ethos.Verification.Readings.equity_agrees_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms equity_agrees_iff

/-- info: 'Ethos.Verification.Readings.shared_life_agrees_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms shared_life_agrees_iff

/-- info: 'Ethos.Verification.Readings.equity_grounded_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms equity_grounded_iff

/-- info: 'Ethos.Verification.Readings.shared_life_grounded_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms shared_life_grounded_iff

/-- info: 'Ethos.Verification.Readings.supported_base_controls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms supported_base_controls

/-- info: 'Ethos.Verification.Readings.equity_standing_witness_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms equity_standing_witness_iff

/-- info: 'Ethos.Verification.Readings.shared_life_presence_witness_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shared_life_presence_witness_iff

/-- info: 'Ethos.Verification.Readings.novice_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms novice_control

/-- info: 'Ethos.Verification.Readings.shared_inquiry_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shared_inquiry_control

end Ethos.Verification.Readings
