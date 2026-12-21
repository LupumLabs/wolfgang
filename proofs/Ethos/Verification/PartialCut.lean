import Ethos.Verification.AppraisalCut
import Mathlib.Data.Nat.Find

/-!
Partial evidence marks some pairs required, others forbidden. An unmarked
pair imposes no constraint. A required pair directs a weak inequality from
its column to its row. A forbidden pair directs a strict inequality from
row to column. Count strict steps on walks, even when a vertex recurs.
-/

set_option autoImplicit false

namespace AppraisalCut

variable {U V : Type*}

/-- Only explicitly forbidden pairs require a strict step. -/
inductive Trace (yes no : U → Set V) : U ⊕ V → Nat → Prop where
  | start (x) : Trace yes no x 0
  | required {u v k} : v ∈ yes u → Trace yes no (.inr v) k → Trace yes no (.inl u) k
  | forbidden {u v k} : v ∈ no u → Trace yes no (.inl u) k → Trace yes no (.inr v) (k + 1)

/-- For a query about a particular pair we also retain the starting vertex. -/
inductive Walk (yes no : U → Set V) (x : U ⊕ V) : U ⊕ V → Nat → Prop where
  | start : Walk yes no x x 0
  | required {u v k} : v ∈ yes u → Walk yes no x (.inr v) k → Walk yes no x (.inl u) k
  | forbidden {u v k} : v ∈ no u → Walk yes no x (.inl u) k → Walk yes no x (.inr v) (k + 1)

structure Fits (yes no : U → Set V) (n : Nat) (level : U ⊕ V → Nat) : Prop where
  bound (x) : level x ≤ n
  required {u v} : v ∈ yes u → level (.inr v) ≤ level (.inl u)
  forbidden {u v} : v ∈ no u → level (.inl u) < level (.inr v)

/-- The maximum incoming and outgoing weights, independent of the chosen budget. -/
structure Heights (yes no : U → Set V) (L D : U ⊕ V → Nat) : Prop where
  incoming (x) : IsGreatest {k | Trace yes no x k} (L x)
  outgoing (x) : IsGreatest {k | ∃ y, Walk yes no x y k} (D x)

def Completion (yes no R : U → Set V) (n : Nat) : Prop :=
  Realizable R n ∧ (∀ u, yes u ⊆ R u) ∧ (∀ u v, v ∈ no u → v ∉ R u)

variable {yes no : U → Set V} {n k : Nat} {level L D : U ⊕ V → Nat} {x y : U ⊕ V}

theorem Fits.trace (fit : Fits yes no n level) (p : Trace yes no x k) : k ≤ level x := by
  induction p with
  | start => exact Nat.zero_le _
  | required h _ ih => exact ih.trans (fit.required h)
  | forbidden h _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (fit.forbidden h))

theorem Fits.walk (fit : Fits yes no n level) (p : Walk yes no x y k) :
    level x + k ≤ level y := by
  induction p with
  | start => exact le_rfl
  | required h _ ih => exact ih.trans (fit.required h)
  | forbidden h _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (fit.forbidden h))

private theorem forget_start (p : Walk yes no x y k) : Trace yes no y k := by
  induction p with
  | start => exact .start _
  | required h _ ih => exact .required h ih
  | forbidden h _ ih => exact .forbidden h ih

/-- No finiteness assumption on either type is needed. -/
theorem exists_heights (bound : ∀ x k, Trace yes no x k → k ≤ n) :
    ∃ L D, Heights yes no L D := by
  classical
  have greatest (P : Nat → Prop) (zero : P 0) (le : ∀ k, P k → k ≤ n) :
      IsGreatest {k | P k} (Nat.findGreatest P n) :=
    ⟨Nat.findGreatest_spec (Nat.zero_le _) zero, fun {k} h => Nat.le_findGreatest (le k h) h⟩
  let out (x : U ⊕ V) (k : Nat) := ∃ y, Walk yes no x y k
  exact ⟨fun x => Nat.findGreatest (Trace yes no x) n, fun x => Nat.findGreatest (out x) n,
    fun x => greatest _ (.start x) (bound x),
    fun x => greatest (out x) ⟨x, .start⟩ fun k ⟨y, p⟩ => bound y k (forget_start p)⟩

/-- Maximizing traces give the pointwise least feasible levels. -/
theorem Heights.fits (h : Heights yes no L D) (budget : ∀ x, L x ≤ n) :
    Fits yes no n L where
  bound := budget
  required {_ _} edge := (h.incoming _).2 (Trace.required edge (h.incoming _).1)
  forbidden {_ _} edge := (h.incoming _).2 (Trace.forbidden edge (h.incoming _).1)

theorem Heights.bound (h : Heights yes no L D) (budget : ∀ x, L x ≤ n) (x : U ⊕ V) :
    L x + D x ≤ n := by
  obtain ⟨y, p⟩ := (h.outgoing x).1
  exact ((h.fits budget).walk p).trans (budget y)

theorem completion_levels_iff (yes no R : U → Set V) (n : Nat) :
    Completion yes no R n ↔ ∃ level, Fits yes no n level ∧
      ∀ u v, v ∈ R u ↔ level (.inr v) ≤ level (.inl u) := by
  constructor
  · rintro ⟨real, allow, deny⟩
    obtain ⟨a, b, ha, hb, pair⟩ := (cut_iff_thresholds R n).mp real
    refine ⟨Sum.elim a b, ?_, pair⟩
    exact ⟨Sum.rec ha hb, fun {_ _} hit => (pair _ _).mp (allow _ hit),
      fun {u v} miss => Nat.lt_of_not_ge fun le => deny u v miss ((pair _ _).mpr le)⟩
  · rintro ⟨level, fit, pair⟩
    exact ⟨(cut_iff_thresholds R n).mpr ⟨fun u => level (.inl u), fun v => level (.inr v),
      fun _ => fit.bound _, fun _ => fit.bound _, pair⟩,
      fun _ _ hit => (pair _ _).mpr (fit.required hit),
      fun _ _ miss hit => (fit.forbidden miss).not_ge ((pair _ _).mp hit)⟩

theorem completion_iff_fits (yes no : U → Set V) (n : Nat) :
    (∃ R, Completion yes no R n) ↔ ∃ level, Fits yes no n level := by
  constructor
  · rintro ⟨R, model⟩
    obtain ⟨level, fit, _⟩ := (completion_levels_iff _ _ _ _).mp model
    exact ⟨level, fit⟩
  · rintro ⟨level, fit⟩
    exact ⟨fun u => {v | level (.inr v) ≤ level (.inl u)},
      (completion_levels_iff _ _ _ _).mpr ⟨level, fit, fun _ _ => Iff.rfl⟩⟩

/-- A budget works exactly when every finite trace stays within it. -/
theorem completion_iff (yes no : U → Set V) (n : Nat) :
    (∃ R : U → Set V, Realizable R n ∧ (∀ u, yes u ⊆ R u) ∧
      (∀ u v, v ∈ no u → v ∉ R u)) ↔
    ∀ x k, Trace yes no x k → k ≤ n := by
  change (∃ R, Completion yes no R n) ↔ _
  rw [completion_iff_fits]
  constructor
  · rintro ⟨_, fit⟩ x _ p
    exact (fit.trace p).trans (fit.bound x)
  · intro bound
    obtain ⟨L, D, h⟩ := exists_heights bound
    exact ⟨L, h.fits fun x => bound x _ (h.incoming x).1⟩

/-- A feasible assignment and one trace certify the minimum together. -/
theorem minimum_budget (fit : Fits yes no n level) (tight : Trace yes no x n) :
    IsLeast {m | ∃ R, Completion yes no R m} n := by
  refine ⟨(completion_iff_fits _ _ _).mpr ⟨level, fit⟩, ?_⟩
  exact fun {_} model => (completion_iff _ _ _).mp model x n tight

/-- A closed walk with a strict step rules out every finite budget. -/
theorem cycle_obstruction (p : Walk yes no x x (k + 1)) (n : Nat) :
    ¬ ∃ R, Completion yes no R n := by
  rw [completion_iff_fits]
  rintro ⟨_, fit⟩
  have := fit.walk p
  omega

/-- info: 'AppraisalCut.Fits.trace' does not depend on any axioms -/
#guard_msgs in
#print axioms Fits.trace

/-- info: 'AppraisalCut.Fits.walk' does not depend on any axioms -/
#guard_msgs in
#print axioms Fits.walk

/-- info: 'AppraisalCut.exists_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_heights

/-- info: 'AppraisalCut.Heights.fits' does not depend on any axioms -/
#guard_msgs in
#print axioms Heights.fits

/-- info: 'AppraisalCut.Heights.bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Heights.bound

/-- info: 'AppraisalCut.completion_levels_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_levels_iff

/-- info: 'AppraisalCut.completion_iff_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_iff_fits

/-- info: 'AppraisalCut.completion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_iff

/-- info: 'AppraisalCut.minimum_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimum_budget

/-- info: 'AppraisalCut.cycle_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cycle_obstruction

end AppraisalCut
