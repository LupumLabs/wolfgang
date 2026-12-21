import Readings.Funs
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.DeriveFintype

/-!
The continent person can be persuaded on occasion (Η.9 1151b8-11).
Neoptolemus revises his earlier decision for the sake of telling the truth
(Η.9 1151b18-21). The experimenter supplies a warranted reason to revise
and an independent pressure to revise against the same background. A response
is one stable function of these two switches, with `true` recording revision.
Monotonicity in the product order is an additional hypothesis.
-/

namespace Ethos.Verification.MatchedResponses

open readings

abbrev Row := Bool × Bool
abbrev Response := Row → Bool

def observed (o : MatchedObservations) : Row → Option Bool
  | (false, false) => o.neither
  | (true, false) => o.reason_only
  | (false, true) => o.pressure_only
  | (true, true) => o.both

def Agrees (entry : Option Bool) (prediction : Bool) : Prop :=
  ∀ actual, entry = some actual → prediction = actual

def Fits (o : MatchedObservations) (f : Response) : Prop :=
  ∀ x, Agrees (observed o x) (f x)

private instance (entry : Option Bool) (prediction : Bool) : Decidable (Agrees entry prediction) := by
  unfold Agrees
  infer_instance

private instance (o : MatchedObservations) (f : Response) : Decidable (Fits o f) := by
  unfold Fits
  infer_instance

inductive Rule
  | alwaysHold | followsReason | yieldsToPressure | requiresBoth | eitherSuffices | alwaysRevise
  deriving DecidableEq, Fintype

def Rule.response : Rule → Response
  | .alwaysHold => fun _ => false
  | .followsReason => Prod.fst
  | .yieldsToPressure => Prod.snd
  | .requiresBoth => fun (r, p) => r && p
  | .eitherSuffices => fun (r, p) => r || p
  | .alwaysRevise => fun _ => true

/-- Each monotone response has exactly one name among the six rules. -/
theorem monotone_rules_exact (f : Response) :
    Monotone f ↔ ∃! rule : Rule, rule.response = f := by
  unfold ExistsUnique
  revert f
  decide

theorem rule_monotone (rule : Rule) : Monotone rule.response := by
  cases rule <;> decide

def IsProjection (f : Response) : Prop :=
  f = Rule.followsReason.response ∨ f = Rule.yieldsToPressure.response

/-- The two predictions differ on a row included in the design, whatever output was recorded. -/
def Separates (o : MatchedObservations) (f g : Response) : Prop :=
  ∃ row, observed o row ≠ none ∧ f row ≠ g row

theorem projections_separated_iff (o : MatchedObservations) :
    Separates o Rule.followsReason.response Rule.yieldsToPressure.response ↔
      o.reason_only ≠ none ∨ o.pressure_only ≠ none := by
  simp [Separates, Prod.exists, Bool.exists_bool, observed, Rule.response, or_comm]

private theorem fits_iff_not_separated {o : MatchedObservations} {f g : Response} (fit : Fits o f) :
    Fits o g ↔ ¬ Separates o f g := by
  constructor
  · rintro other ⟨row, present, diff⟩
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists.mp present
    exact diff ((fit row b hb.symm).trans (other row b hb.symm).symm)
  · intro same row b obs
    by_contra different
    apply same
    exact ⟨row, by simp [obs], fun eq => different (eq ▸ fit row b obs)⟩

/-- With actual outputs supplied, either projection can survive only if it fits every observed row. -/
theorem exactly_one_projection_iff (o : MatchedObservations) :
    Xor (Fits o Rule.followsReason.response) (Fits o Rule.yieldsToPressure.response) ↔
      (o.reason_only ≠ none ∨ o.pressure_only ≠ none) ∧
      (Fits o Rule.followsReason.response ∨ Fits o Rule.yieldsToPressure.response) := by
  rw [← projections_separated_iff]
  have symmSep : Separates o Rule.yieldsToPressure.response Rule.followsReason.response ↔
      Separates o Rule.followsReason.response Rule.yieldsToPressure.response := by
    simp only [Separates, ne_comm]
  have byReason := @fits_iff_not_separated o Rule.followsReason.response Rule.yieldsToPressure.response
  have byPressure := @fits_iff_not_separated o Rule.yieldsToPressure.response Rule.followsReason.response
  rw [symmSep] at byPressure
  rw [xor_iff_not_iff]
  tauto

/-- The target itself must be admitted and fit. Every admitted fitting response must equal it. -/
def Identifies (admitted : Response → Prop) (o : MatchedObservations) (target : Response) : Prop :=
  admitted target ∧ Fits o target ∧ ∀ f, admitted f → Fits o f → f = target

/-- Change the response at exactly one row. -/
def flipAt (f : Response) (row : Row) : Response :=
  fun x => if x = row then !(f x) else f x

theorem flip_at_missing {o : MatchedObservations} {f : Response} (fit : Fits o f)
    (row : Row) (absent : observed o row = none) :
    Fits o (flipAt f row) ∧ flipAt f row ≠ f := by
  constructor
  · intro x b hx
    have different : x ≠ row := by
      rintro rfl
      simp [absent] at hx
    simpa [flipAt, different] using fit x b hx
  · intro same
    simpa [flipAt] using congrFun same row

/-- Without monotonicity, every deterministic response requires observations at all four rows. -/
theorem unrestricted_identified_iff (o : MatchedObservations) (target : Response) :
    Identifies (fun _ => True) o target ↔ Fits o target ∧ ∀ row, observed o row ≠ none := by
  constructor
  · rintro ⟨_, fit, unique⟩
    refine ⟨fit, fun row absent => ?_⟩
    obtain ⟨other, different⟩ := flip_at_missing fit row absent
    exact different (unique _ trivial other)
  · rintro ⟨fit, allRows⟩
    refine ⟨trivial, fit, fun f _ hf => ?_⟩
    funext row
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists.mp (allRows row)
    exact (hf row b hb.symm).trans (fit row b hb.symm).symm

private theorem flip_conflict_monotone {target : Response} (proj : IsProjection target) (row : Row) :
    row.1 ≠ row.2 → Monotone (flipAt target row) := by
  rcases proj with rfl | rfl <;> revert row <;> decide

private theorem conflict_values_determine {target : Response} (proj : IsProjection target)
    (f : Response) : Monotone f → f (true, false) = target (true, false) →
      f (false, true) = target (false, true) → f = target := by
  rcases proj with rfl | rfl <;> revert f <;> decide

/-- Among all monotone responses, fitting a projection identifies it exactly when each
conflict row was observed with that projection's output. -/
theorem monotone_projection_identified_iff (o : MatchedObservations) (target : Response)
    (proj : IsProjection target) :
    Identifies Monotone o target ↔ Fits o target ∧
      o.reason_only = some (target (true, false)) ∧
      o.pressure_only = some (target (false, true)) := by
  constructor
  · rintro ⟨_, fit, unique⟩
    have forced (row : Row) (conflict : row.1 ≠ row.2) :
        observed o row = some (target row) := by
      cases entry : observed o row with
      | none =>
        obtain ⟨other, different⟩ := flip_at_missing fit row entry
        exact (different (unique _ (flip_conflict_monotone proj row conflict) other)).elim
      | some b => rw [fit row b entry]
    exact ⟨fit, forced (true, false) (by decide), forced (false, true) (by decide)⟩
  · rintro ⟨fit, reason, pressure⟩
    have mono : Monotone target := by rcases proj with rfl | rfl <;> decide
    exact ⟨mono, fit, fun f mf hf =>
      conflict_values_determine proj f mf (hf _ _ reason) (hf _ _ pressure)⟩

/-- A reversal has two observed endpoints. In the product order both switches may only increase. -/
def HasReversal (o : MatchedObservations) : Prop :=
  ∃ lower upper : Row, lower ≤ upper ∧
    observed o lower = some true ∧ observed o upper = some false

/-- The upward closure of observed revisions completes every record free of an explicit reversal. -/
theorem monotone_completion_iff (o : MatchedObservations) :
    (∃ f : Response, Monotone f ∧ Fits o f) ↔ ¬ HasReversal o := by
  constructor
  · rintro ⟨f, mono, fit⟩ ⟨lower, upper, order, revise, hold⟩
    have rising := Bool.le_iff_imp.mp (mono order) (fit lower true revise)
    exact Bool.noConfusion (rising.symm.trans (fit upper false hold))
  · intro consistent
    let f : Response := fun row =>
      decide (∃ lower : Row, lower ≤ row ∧ observed o lower = some true)
    refine ⟨f, ?_, ?_⟩
    · intro a b order
      apply Bool.le_iff_imp.mpr
      intro revised
      obtain ⟨lower, earlier, obs⟩ := of_decide_eq_true revised
      exact decide_eq_true ⟨lower, earlier.trans order, obs⟩
    · intro row b obs
      cases b with
      | false =>
        apply decide_eq_false_iff_not.mpr
        rintro ⟨lower, order, revise⟩
        exact consistent ⟨lower, row, order, revise, obs⟩
      | true => exact decide_eq_true ⟨row, le_rfl, obs⟩

/-- The aligned outputs predicted by the projections fit both. A single contrary
aligned output refutes both. -/
theorem aligned_examples :
    (∀ f, IsProjection f → Fits ⟨some false, none, none, some true⟩ f) ∧
    (∀ f, IsProjection f → ¬ Fits ⟨some true, none, none, none⟩ f) := by
  constructor <;> rintro f (rfl | rfl) <;> decide

/-- One reason-only revision selects the reason projection from the pair. The monotone
rule that revises for either switch still fits. -/
theorem one_conflict_has_rival :
    let o : MatchedObservations := ⟨none, some true, none, none⟩
    Fits o Rule.followsReason.response ∧ ¬ Fits o Rule.yieldsToPressure.response ∧
      Fits o Rule.eitherSuffices.response ∧ Rule.eitherSuffices.response ≠ Rule.followsReason.response := by
  decide

/-- Keeping both conflicts and one aligned row leaves room to flip the fourth row
if monotonicity is dropped. -/
theorem three_rows_have_unrestricted_rival :
    let o : MatchedObservations := ⟨none, some true, some false, some true⟩
    let f := Rule.followsReason.response
    Identifies Monotone o f ∧ Fits o (flipAt f (false, false)) ∧
      ¬ Monotone (flipAt f (false, false)) := by
  dsimp only
  rw [monotone_projection_identified_iff _ _ (Or.inl rfl)]
  decide

open Aeneas Aeneas.Std Result

/-- Missing rows accept either prediction. A present row compares the two bits. -/
theorem row_agreement_exact (entry : Option Bool) (prediction : Bool) :
    matched_response_agrees entry prediction = ok (decide (Agrees entry prediction)) := by
  cases entry with
  | none => rfl
  | some b => cases b <;> cases prediction <;> rfl

private theorem fits_four_rows (o : MatchedObservations) (f : Response) :
    decide (Fits o f) =
      (decide (Agrees o.neither (f (false, false))) &&
       decide (Agrees o.reason_only (f (true, false))) &&
       decide (Agrees o.pressure_only (f (false, true))) &&
       decide (Agrees o.both (f (true, true)))) := by
  apply Bool.eq_iff_iff.mpr
  simp [Fits, Prod.forall, Bool.forall_bool, observed, and_assoc, and_left_comm]

/-- The extracted Rust result carries the fit of each of the six rules for every partial table. -/
theorem fit_matched_responses_exact (o : MatchedObservations) :
    fit_matched_responses o = ok
      ⟨decide (Fits o Rule.alwaysHold.response), decide (Fits o Rule.followsReason.response),
       decide (Fits o Rule.yieldsToPressure.response), decide (Fits o Rule.requiresBoth.response),
       decide (Fits o Rule.eitherSuffices.response), decide (Fits o Rule.alwaysRevise.response)⟩ := by
  repeat rw [fits_four_rows]
  simp only [fit_matched_responses, row_agreement_exact, bind_tc_ok]
  rfl

def flag (result : MatchedCompletions) : Rule → Bool
  | .alwaysHold => result.always_hold
  | .followsReason => result.follows_reason
  | .yieldsToPressure => result.yields_to_pressure
  | .requiresBoth => result.requires_both
  | .eitherSuffices => result.either_suffices
  | .alwaysRevise => result.always_revise

private theorem flag_iff {o : MatchedObservations} {result : MatchedCompletions}
    (run : fit_matched_responses o = ok result) (rule : Rule) :
    flag result rule = true ↔ Fits o rule.response := by
  rw [fit_matched_responses_exact] at run
  cases run
  cases rule <;> simp [flag]

/-- Exactly the compatible monotone completions occur among the true flags of the returned record. -/
theorem returned_completions_exact {o : MatchedObservations} {result : MatchedCompletions}
    (run : fit_matched_responses o = ok result) (f : Response) :
    (∃ rule : Rule, flag result rule = true ∧ rule.response = f) ↔ Monotone f ∧ Fits o f := by
  constructor
  · rintro ⟨rule, marked, rfl⟩
    exact ⟨rule_monotone rule, (flag_iff run rule).mp marked⟩
  · rintro ⟨mono, fit⟩
    obtain ⟨rule, rfl, _⟩ := (monotone_rules_exact f).mp mono
    exact ⟨rule, (flag_iff run rule).mpr fit, rfl⟩

/-- All six flags are false exactly when an observed revision lies below an observed hold. -/
theorem all_false_iff_reversal (o : MatchedObservations) :
    fit_matched_responses o = ok ⟨false, false, false, false, false, false⟩ ↔ HasReversal o := by
  constructor
  · intro run
    by_contra consistent
    obtain ⟨f, mono, fit⟩ := (monotone_completion_iff o).mpr consistent
    obtain ⟨rule, marked, _⟩ := (returned_completions_exact run f).mpr ⟨mono, fit⟩
    cases rule <;> contradiction
  · intro reversal
    have excluded (rule : Rule) : ¬ Fits o rule.response := fun fit =>
      (monotone_completion_iff o).mp ⟨_, rule_monotone rule, fit⟩ reversal
    simp [fit_matched_responses_exact, excluded]

/-- info: 'Ethos.Verification.MatchedResponses.monotone_rules_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms monotone_rules_exact

/-- info: 'Ethos.Verification.MatchedResponses.rule_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rule_monotone

/-- info: 'Ethos.Verification.MatchedResponses.projections_separated_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms projections_separated_iff

/-- info: 'Ethos.Verification.MatchedResponses.exactly_one_projection_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exactly_one_projection_iff

/-- info: 'Ethos.Verification.MatchedResponses.flip_at_missing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms flip_at_missing

/-- info: 'Ethos.Verification.MatchedResponses.unrestricted_identified_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_identified_iff

/-- info: 'Ethos.Verification.MatchedResponses.monotone_projection_identified_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms monotone_projection_identified_iff

/-- info: 'Ethos.Verification.MatchedResponses.monotone_completion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms monotone_completion_iff

/-- info: 'Ethos.Verification.MatchedResponses.aligned_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aligned_examples

/-- info: 'Ethos.Verification.MatchedResponses.one_conflict_has_rival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_conflict_has_rival

/-- info: 'Ethos.Verification.MatchedResponses.three_rows_have_unrestricted_rival' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms three_rows_have_unrestricted_rival

/-- info: 'Ethos.Verification.MatchedResponses.row_agreement_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms row_agreement_exact

/-- info: 'Ethos.Verification.MatchedResponses.fit_matched_responses_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fit_matched_responses_exact

/-- info: 'Ethos.Verification.MatchedResponses.returned_completions_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms returned_completions_exact

/-- info: 'Ethos.Verification.MatchedResponses.all_false_iff_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_false_iff_reversal

end Ethos.Verification.MatchedResponses
