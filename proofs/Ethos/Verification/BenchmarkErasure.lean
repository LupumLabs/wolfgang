import Readings.Funs
import Mathlib.Order.Basic

/-!
# Erasing the comparison standard for an amount of honour

IV.4 distinguishes seeking more honour than most people do from seeking
more than is fitting (Δ.4 1125b14-17). Two fixed cutoffs and a strict
comparison of amounts are assumptions of this experiment. The source and
manner of the honour, and any context identifying the intended benchmark,
are outside the amount-only observation.
-/

namespace Ethos.Verification.BenchmarkErasure

variable {α : Type*} [LinearOrder α]

/-- The lower cutoff is excluded and the upper cutoff is included. -/
def InBand (m f x : α) : Prop := min m f < x ∧ x ≤ max m f

private instance (m f x : α) : Decidable (InBand m f x) := by unfold InBand; infer_instance

theorem disagreement_iff (m f x : α) : (¬ (m < x ↔ f < x)) ↔ InBand m f x := by
  simp only [InBand, min_lt_iff, ← not_lt, max_lt_iff]
  tauto

theorem agreement_iff (m f x : α) : (m < x ↔ f < x) ↔ ¬ InBand m f x := by
  constructor
  · intro agree band
    exact ((disagreement_iff ..).2 band) agree
  · intro outside
    by_contra different
    exact outside ((disagreement_iff ..).1 different)

/-- A profile records separately which amounts were observed under each
benchmark. The proposed reader has only the amount as its input. -/
def Preserves (m f : α) (seenMost seenFitting read : α → Prop) : Prop :=
  (∀ x, seenMost x → (read x ↔ m < x)) ∧
  (∀ x, seenFitting x → (read x ↔ f < x))

theorem profile_factor_iff (m f : α) (seenMost seenFitting : α → Prop) :
    (∃ read, Preserves m f seenMost seenFitting read) ↔
    ∀ x, InBand m f x → ¬ (seenMost x ∧ seenFitting x) := by
  constructor
  · rintro ⟨read, hmost, hfit⟩ x band ⟨hm, hf⟩
    exact ((disagreement_iff ..).2 band) ((hmost x hm).symm.trans (hfit x hf))
  · intro noConflict
    have agree {x} (hm : seenMost x) (hf : seenFitting x) : m < x ↔ f < x :=
      (agreement_iff ..).2 (fun band => noConflict x band ⟨hm, hf⟩)
    refine ⟨fun x => (seenMost x ∧ m < x) ∨ (seenFitting x ∧ f < x), ?_, ?_⟩
    · intro x hm
      constructor
      · rintro (⟨_, hx⟩ | ⟨hf, hx⟩)
        · exact hx
        · exact (agree hm hf).2 hx
      · intro hx; exact Or.inl ⟨hm, hx⟩
    · intro x hf
      constructor
      · rintro (⟨hm, hx⟩ | ⟨_, hx⟩)
        · exact (agree hm hf).1 hx
        · exact hx
      · intro hx; exact Or.inr ⟨hf, hx⟩

theorem full_domain_factor_iff (m f : α) (observed : α → Prop) :
    (∃ read, Preserves m f observed observed read) ↔ ∀ x, observed x → ¬ InBand m f x := by
  rw [profile_factor_iff]
  constructor
  · intro h x hx band; exact h x band ⟨hx, hx⟩
  · rintro h x band ⟨hx, _⟩; exact h x hx band

/-- Most at two answers yes, fitting at three answers no. A lookup on the
two recorded amounts can reproduce both, even though no single cutoff can. -/
theorem lookup_without_common_cutoff :
    (∃ read, Preserves (1 : Nat) 3 (· = 2) (· = 3) read) ∧
    ¬ ∃ c : Nat, Preserves 1 3 (· = 2) (· = 3) (fun x => c < x) := by
  constructor
  · refine ⟨(· = 2), ?_, ?_⟩
    · rintro x rfl; decide
    · rintro x rfl; decide
  · rintro ⟨c, hm, hf⟩
    have low : c < 2 := (hm 2 rfl).2 (by decide)
    have impossible : 3 < 3 := (hf 3 rfl).1 (by omega)
    exact (Nat.lt_irrefl _) impossible

/-! ## The extracted U32 comparisons -/

open Aeneas Aeneas.Std Result readings

def cutoff (b : HonourBenchmarks) : HonourBenchmark → Nat
  | .Most => b.most.val
  | .Fitting => b.fitting.val

def Answer (b : HonourBenchmarks) (r : HonourComparison) : Prop :=
  cutoff b r.benchmark < r.amount.val

private instance (b : HonourBenchmarks) (r : HonourComparison) : Decidable (Answer b r) := by
  unfold Answer; infer_instance

def Conflict (b : HonourBenchmarks) (l r : HonourComparison) : Prop :=
  l.amount = r.amount ∧ ¬ (Answer b l ↔ Answer b r)

private instance (b : HonourBenchmarks) (l r : HonourComparison) : Decidable (Conflict b l r) := by
  unfold Conflict; infer_instance

theorem honour_exceeds_exact (b : HonourBenchmarks) (r : HonourComparison) :
    honour_exceeds b r = ok (decide (Answer b r)) := by
  rcases r with ⟨x, tag⟩
  cases tag <;> simp [honour_exceeds, Answer, cutoff, bind_tc_ok, GT.gt, UScalar.lt_equiv]

private theorem decisions_iff (p q : Prop) [Decidable p] [Decidable q] :
    (decide p = decide q) ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem honour_benchmarks_agree_exact (b : HonourBenchmarks) (x : U32) :
    honour_benchmarks_agree b x = ok (decide (¬ InBand b.most.val b.fitting.val x.val)) := by
  simp only [honour_benchmarks_agree, honour_exceeds_exact, bind_tc_ok, Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, decisions_iff]
  exact agreement_iff ..

theorem honour_erasure_conflicts_exact (b : HonourBenchmarks) (l r : HonourComparison) :
    honour_erasure_conflicts b l r = ok (decide (Conflict b l r)) := by
  by_cases h : l.amount = r.amount
  · by_cases hl : Answer b l <;> by_cases hr : Answer b r <;>
      simp [honour_erasure_conflicts, honour_exceeds_exact, bind_tc_ok, Conflict, h, hl, hr]
  · simp [honour_erasure_conflicts, Conflict, h]

theorem conflict_iff_tags_in_band (b : HonourBenchmarks) (l r : HonourComparison) :
    Conflict b l r ↔ l.amount = r.amount ∧ l.benchmark ≠ r.benchmark ∧
      InBand b.most.val b.fitting.val l.amount.val := by
  rcases l with ⟨x, lt⟩
  rcases r with ⟨y, rt⟩
  by_cases h : x = y
  · subst y
    cases lt <;> cases rt <;> simp [Conflict, Answer, cutoff, ← disagreement_iff, iff_comm]
  · simp [Conflict, h]

theorem amount_checks_iff (b : HonourBenchmarks) (amounts : List U32) :
    (∀ x ∈ amounts, honour_benchmarks_agree b x = ok true) ↔
      ∀ x ∈ amounts, ¬ InBand b.most.val b.fitting.val x.val := by
  simp only [honour_benchmarks_agree_exact, Result.ok.injEq, decide_eq_true_eq]

/-- If both benchmarks are available for every listed amount, the actual
agreement checks exactly characterize a Boolean reader of the amount alone. -/
theorem full_readback_iff_amount_checks (b : HonourBenchmarks) (amounts : List U32) :
    (∃ read : U32 → Bool, ∀ x ∈ amounts, ∀ tag : HonourBenchmark,
      honour_exceeds b ⟨x, tag⟩ = ok (read x)) ↔
    ∀ x ∈ amounts, honour_benchmarks_agree b x = ok true := by
  rw [amount_checks_iff]
  constructor
  · rintro ⟨read, good⟩ x hx
    apply (agreement_iff ..).1
    change Answer b ⟨x, .Most⟩ ↔ Answer b ⟨x, .Fitting⟩
    apply (decisions_iff ..).1
    have eq := (good x hx .Most).trans (good x hx .Fitting).symm
    simpa only [honour_exceeds_exact, Result.ok.injEq] using eq
  · intro outside
    refine ⟨fun x => decide (b.most.val < x.val), ?_⟩
    intro x hx tag
    rw [honour_exceeds_exact, Result.ok.injEq]
    cases tag with
    | Most => rfl
    | Fitting => exact (decisions_iff ..).2 ((agreement_iff ..).2 (outside x hx)).symm

/-! ## Finite profiles from the actual extraction -/

/-- A concrete Boolean reader. Unreported amounts return false. -/
def readObserved (b : HonourBenchmarks) (rs : List HonourComparison) (x : U32) : Bool :=
  rs.any (fun r => decide (r.amount = x) && decide (Answer b r))

private theorem readObserved_iff (b : HonourBenchmarks) (rs : List HonourComparison) (x : U32) :
    readObserved b rs x = true ↔ ∃ r ∈ rs, r.amount = x ∧ Answer b r := by
  simp only [readObserved, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

def PreservesList (b : HonourBenchmarks) (rs : List HonourComparison) (read : U32 → Bool) : Prop :=
  ∀ r ∈ rs, honour_exceeds b r = ok (read r.amount)

private theorem conflict_false_iff (b : HonourBenchmarks) (l r : HonourComparison) :
    honour_erasure_conflicts b l r = ok false ↔ ¬ Conflict b l r := by
  simp [honour_erasure_conflicts_exact]

theorem readObserved_preserves (b : HonourBenchmarks) (rs : List HonourComparison)
    (pairs : ∀ l ∈ rs, ∀ r ∈ rs, honour_erasure_conflicts b l r = ok false) :
    PreservesList b rs (readObserved b rs) := by
  intro r hr
  rw [honour_exceeds_exact, Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, readObserved_iff]
  constructor
  · intro yes; exact ⟨r, hr, rfl, yes⟩
  · rintro ⟨l, hl, eq, yes⟩
    have no := (conflict_false_iff ..).1 (pairs l hl r hr)
    by_contra negative
    exact no ⟨eq, fun agree => negative (agree.1 yes)⟩

theorem observed_readback_iff_no_conflict (b : HonourBenchmarks) (rs : List HonourComparison) :
    (∃ read, PreservesList b rs read) ↔
      ∀ l ∈ rs, ∀ r ∈ rs, honour_erasure_conflicts b l r = ok false := by
  constructor
  · rintro ⟨read, good⟩ l hl r hr
    apply (conflict_false_iff ..).2
    rintro ⟨eq, different⟩
    apply different
    apply (decisions_iff ..).1
    have lh := good l hl
    have rh := good r hr
    rw [honour_exceeds_exact, Result.ok.injEq] at lh rh
    exact lh.trans ((congrArg read eq).trans rh.symm)
  · exact fun pairs => ⟨readObserved b rs, readObserved_preserves b rs pairs⟩

theorem observed_readback_iff_tags_in_band (b : HonourBenchmarks) (rs : List HonourComparison) :
    (∃ read, PreservesList b rs read) ↔ ∀ x : U32, InBand b.most.val b.fitting.val x.val →
      ¬ (HonourComparison.mk x .Most ∈ rs ∧ HonourComparison.mk x .Fitting ∈ rs) := by
  rw [observed_readback_iff_no_conflict]
  constructor
  · rintro pairs x band ⟨hm, hf⟩
    have no := (conflict_false_iff ..).1 (pairs _ hm _ hf)
    exact no ((conflict_iff_tags_in_band ..).2 ⟨rfl, (by intro eq; cases eq), band⟩)
  · intro safe l hl r hr
    apply (conflict_false_iff ..).2
    intro bad
    obtain ⟨eq, ne, band⟩ := (conflict_iff_tags_in_band ..).1 bad
    rcases l with ⟨x, lt⟩
    rcases r with ⟨y, rt⟩
    change x = y at eq
    subst y
    cases lt <;> cases rt
    · exact ne rfl
    · exact safe x band ⟨hl, hr⟩
    · exact safe x band ⟨hr, hl⟩
    · exact ne rfl

/-- info: 'Ethos.Verification.BenchmarkErasure.disagreement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disagreement_iff

/-- info: 'Ethos.Verification.BenchmarkErasure.agreement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms agreement_iff

/-- info: 'Ethos.Verification.BenchmarkErasure.profile_factor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms profile_factor_iff

/-- info: 'Ethos.Verification.BenchmarkErasure.full_domain_factor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms full_domain_factor_iff

/-- info: 'Ethos.Verification.BenchmarkErasure.lookup_without_common_cutoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lookup_without_common_cutoff

/-- info: 'Ethos.Verification.BenchmarkErasure.honour_exceeds_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms honour_exceeds_exact

/-- info: 'Ethos.Verification.BenchmarkErasure.honour_benchmarks_agree_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms honour_benchmarks_agree_exact

/-- info: 'Ethos.Verification.BenchmarkErasure.honour_erasure_conflicts_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms honour_erasure_conflicts_exact

/-- info: 'Ethos.Verification.BenchmarkErasure.conflict_iff_tags_in_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conflict_iff_tags_in_band

/-- info: 'Ethos.Verification.BenchmarkErasure.amount_checks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms amount_checks_iff

/-- info: 'Ethos.Verification.BenchmarkErasure.full_readback_iff_amount_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms full_readback_iff_amount_checks

/-- info: 'Ethos.Verification.BenchmarkErasure.readObserved_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms readObserved_preserves

/-- info: 'Ethos.Verification.BenchmarkErasure.observed_readback_iff_no_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms observed_readback_iff_no_conflict

/-- info: 'Ethos.Verification.BenchmarkErasure.observed_readback_iff_tags_in_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms observed_readback_iff_tags_in_band

end Ethos.Verification.BenchmarkErasure
