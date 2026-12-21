import Readings.Funs
import Ethos.Verification.AppraisalBounds

/-!
The Rust search supplies bounds and a direction of reachability. Here the
extracted classifier is read against the histories themselves. Graph
construction, traversal and storage stay outside the extraction.
-/

namespace Ethos.Verification.AppraisalReadings

open Aeneas Aeneas.Std Result readings AppraisalCut

set_option autoImplicit false

variable {U V : Type*} {yes no : U → Set V} {n : Nat}

/-- Checking a proposed level assignment leaves unmarked pairs unconstrained. -/
def Checked (yes no : U → Set V) (n : Nat) (level : U ⊕ V → U32) : Prop :=
  (∀ x, (level x).val ≤ n) ∧
  (∀ u v, v ∈ yes u → appraisal_fits .Required (level (.inl u)) (level (.inr v)) = ok true) ∧
  (∀ u v, v ∈ no u → appraisal_fits .Forbidden (level (.inl u)) (level (.inr v)) = ok true)

theorem checked_iff (level : U ⊕ V → U32) :
    Checked yes no n level ↔ Fits yes no n (fun x => (level x).val) := by
  simp only [Checked, appraisal_fits, UScalar.le_equiv, UScalar.lt_equiv]
  constructor
  · rintro ⟨bound, pos, neg⟩
    exact ⟨bound, fun {u v} h => by simpa using pos u v h,
      fun {u v} h => by simpa using neg u v h⟩
  · intro fit
    exact ⟨fit.bound, fun u v h => by simpa using fit.required h,
      fun u v h => by simpa using fit.forbidden h⟩

theorem certified_minimum {level : U ⊕ V → U32} {x : U ⊕ V}
    (checked : Checked yes no n level) (tight : Trace yes no x n) :
    IsLeast {m | ∃ R, Completion yes no R m} n :=
  minimum_budget ((checked_iff level).mp checked) tight

/-- A strict step beyond the machine bound is infeasible, even at the largest budget. -/
theorem step_exact (f : AppraisalFact) (x : U32) :
    let next := match f with
      | .Required => x.val
      | .Forbidden => x.val + 1
    ∃ r, appraisal_step f x = ok r ∧
      match r with
      | none => U32.max < next
      | some y => y.val = next := by
  cases f with
  | Required => exact ⟨some x, rfl, rfl⟩
  | Forbidden =>
    refine ⟨U32.checked_add x 1#u32, rfl, ?_⟩
    have spec := U32.checked_add_bv_spec x 1#u32
    cases h : U32.checked_add x 1#u32 <;> rw [h] at spec
    · exact spec
    · exact spec.2.1

variable {L D : U ⊕ V → Nat}

/-- Both extrema are for the same vertex, possibly in different histories. -/
def Endpoints (L D : U ⊕ V → Nat) (n : Nat) (x : U ⊕ V) (r : CutRange) : Prop :=
  r.first.val = L x ∧ r.last.val = n - D x

def Direction (yes no : U → Set V) (u : U) (v : V) (p : AppraisalPath) : Prop :=
  ((∃ k, Walk yes no (.inl u) (.inr v) k) ↔ p = .PriorToLater) ∧
  ((∃ k, Walk yes no (.inr v) (.inl u) k) ↔ p = .LaterToPrior)

def containsDate (dates : Option CutRange) (t : Nat) : Prop :=
  match dates with
  | none => False
  | some r => r.first.val ≤ t ∧ t ≤ r.last.val

/-- Possibility and necessity apply independently to the pair and to a given date. -/
def Exact (yes no : U → Set V) (n : Nat) (u : U) (v : V) (answer : AppraisalAnswer) : Prop :=
  let possible := match answer with
    | .Excluded => none
    | .Open dates | .Forced dates _ => some dates
  let common := match answer with
    | .Forced _ dates => dates
    | _ => none
  ((∃ R, Completion yes no R n ∧ v ∈ R u) ↔ possible.isSome = true) ∧
  ((∃ R, Completion yes no R n ∧ v ∉ R u) ↔
    match answer with
    | .Forced _ _ => False
    | _ => True) ∧
  (∀ t, (∃ (b : Fin n → Set U) (a : Fin n → Set V),
    Explains yes no b a ∧ AtCut b a u v t) ↔ containsDate possible t) ∧
  (∀ t, (∀ (b : Fin n → Set U) (a : Fin n → Set V),
    Explains yes no b a → AtCut b a u v t) ↔ containsDate common t)

theorem assess_exact (h : Heights yes no L D) (budget : ∀ x, L x ≤ n) (u : U) (v : V)
    (prior later : CutRange) (path : AppraisalPath)
    (row : Endpoints L D n (.inl u) prior) (col : Endpoints L D n (.inr v) later)
    (reach : Direction yes no u v path) :
    ∃ answer, assess_appraisal prior later path = ok answer ∧ Exact yes no n u v answer := by
  obtain ⟨R, model⟩ := (completion_iff_fits yes no n).mpr ⟨_, h.fits budget⟩
  have total : (∃ R, Completion yes no R n ∧ v ∈ R u) ∨ (∃ R, Completion yes no R n ∧ v ∉ R u) :=
    (Classical.em (v ∈ R u)).imp (fun hit => ⟨R, model, hit⟩) (fun miss => ⟨R, model, miss⟩)
  simp only [assess_appraisal, UScalar.lt_equiv, UScalar.le_equiv, Exact,
    accepts_iff h budget, rejects_iff h budget, date_iff h budget, forced_date_iff h budget,
    reach.1, reach.2, ← row.1, ← row.2, ← col.1, ← col.2] at total ⊢
  split
  · refine ⟨_, rfl, ?_⟩
    simp only [containsDate, Option.isSome_none, Bool.false_eq_true, iff_false, iff_true]
    grind
  split
  · refine ⟨_, rfl, ?_⟩
    simp only [containsDate, Option.isSome_some, iff_true, iff_false]
    grind
  cases path <;> refine ⟨_, rfl, ?_⟩ <;> simp [containsDate] <;> grind

def Ordered (q : CutRequest) (reports : U32) : Prop :=
  match q with
  | .Every r | .Any r => r.first.val ≤ r.last.val ∧ r.last.val ≤ reports.val

def Demands (q : CutRequest) (atDate : Nat → Prop) : Prop :=
  match q with
  | .Every r => ∀ t, r.first.val ≤ t → t ≤ r.last.val → atDate t
  | .Any r => ∃ t, r.first.val ≤ t ∧ t ≤ r.last.val ∧ atDate t

theorem limits_valid (q : CutRequest) (reports : U32) :
    (∃ l, appraisal_limits q reports = ok (some l)) ↔ Ordered q reports := by
  cases q <;> simp only [Ordered, appraisal_limits, GT.gt, UScalar.lt_equiv] <;>
    split_ifs <;> simp_all

/-- A single date needs an intersection, including the pair inequality itself. -/
theorem limits_exact {q : CutRequest} {reports : U32} {l : CutLimits}
    (run : appraisal_limits q reports = ok (some l))
    {atDate : Nat → Prop} {a b : Nat} (cuts : ∀ t, atDate t ↔ b ≤ t ∧ t ≤ a) :
    Demands q atDate ↔ l.prior_min.val ≤ a ∧ b ≤ l.later_max.val ∧
      (l.require_pair = true → b ≤ a) := by
  have valid := (limits_valid q reports).mp ⟨l, run⟩
  cases q with
  | Every r =>
    simp only [Ordered] at valid
    simp only [appraisal_limits, GT.gt, UScalar.lt_equiv, if_neg valid.1.not_gt,
      if_neg valid.2.not_gt] at run
    cases run
    simp only [Demands, cuts]
    constructor
    · intro all
      exact ⟨(all _ valid.1 le_rfl).2, (all _ le_rfl valid.1).1, by simp⟩
    · exact fun h _ lo hi => ⟨h.2.1.trans lo, hi.trans h.1⟩
  | Any r =>
    simp only [Ordered] at valid
    simp only [appraisal_limits, GT.gt, UScalar.lt_equiv, if_neg valid.1.not_gt,
      if_neg valid.2.not_gt] at run
    cases run
    simp only [Demands, cuts, true_implies]
    constructor
    · rintro ⟨_, lo, hi, left, right⟩
      exact ⟨lo.trans right, left.trans hi, left.trans right⟩
    · rintro ⟨lo, hi, ok⟩
      exact ⟨max r.first.val b, le_max_left _ _, max_le valid.1 hi, le_max_right _ _, max_le lo ok⟩

private theorem step_required {x y : U32} (step : appraisal_step .Required x = ok (some y)) :
    x.val = y.val := by
  exact congrArg UScalar.val (show x = y by simpa [appraisal_step] using step)

private theorem step_forbidden {x y : U32} (step : appraisal_step .Forbidden x = ok (some y)) :
    y.val = x.val + 1 := by
  obtain ⟨r, run, spec⟩ := step_exact .Forbidden x
  rw [step] at run
  cases run
  exact spec

variable {requests : U → V → CutLimits → Prop} {level : U ⊕ V → U32}

/-- Every positive level is justified locally by a request or a tight incoming edge. -/
structure Certified (yes no : U → Set V) (n : Nat) (requests : U → V → CutLimits → Prop)
    (level : U ⊕ V → U32) : Prop where
  checked : Checked yes no n level
  dates {u v r} : requests u v r →
    (level (.inr v)).val ≤ r.later_max.val ∧ r.prior_min.val ≤ (level (.inl u)).val
  row (u) : (level (.inl u)).val = 0 ∨
    (∃ v r, requests u v r ∧ r.prior_min.val = (level (.inl u)).val) ∨
    ∃ v, v ∈ yes u ∧ appraisal_step .Required (level (.inr v)) = ok (some (level (.inl u)))
  col (v) : (level (.inr v)).val = 0 ∨
    ∃ u, v ∈ no u ∧ appraisal_step .Forbidden (level (.inl u)) = ok (some (level (.inr v)))

/-- Two steps back along tight edges strictly decrease the row level. -/
theorem certified_least (cert : Certified yes no n requests level)
    {m : Nat} {other : U ⊕ V → Nat} (fit : Fits yes no m other)
    (meets : ∀ u v r, requests u v r → r.prior_min.val ≤ other (.inl u)) (x : U ⊕ V) :
    (level x).val ≤ other x := by
  have rows (k : Nat) (u : U) (value : (level (.inl u)).val = k) : k ≤ other (.inl u) := by
    induction k generalizing u with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rcases cert.row u with zero | ⟨v, r, request, last⟩ | ⟨v, hit, step⟩
      · omega
      · exact (last.trans value).symm.trans_le (meets u v r request)
      · have same := (step_required step).trans value
        rcases cert.col v with zero | ⟨w, miss, next⟩
        · omega
        · have before := step_forbidden next
          exact (Nat.succ_le_of_lt ((ih w (by omega)).trans_lt (fit.forbidden miss))).trans
            (fit.required hit)
  cases x with
  | inl u => exact rows _ u rfl
  | inr v =>
    rcases cert.col v with zero | ⟨w, miss, step⟩
    · exact zero.trans_le (Nat.zero_le _)
    · rw [step_forbidden step]
      exact Nat.succ_le_of_lt ((rows _ w rfl).trans_lt (fit.forbidden miss))

/-- Requests for some date add a weak edge. Requests for every date only add bounds. -/
def augment (yes : U → Set V) (limits : U → V → CutLimits → Prop) (u : U) : Set V :=
  yes u ∪ {v | ∃ l, limits u v l ∧ l.require_pair = true}

def compiled (qs : U → V → CutRequest → Prop) (reports : U32) (u : U) (v : V)
    (l : CutLimits) : Prop :=
  ∃ q, qs u v q ∧ appraisal_limits q reports = ok (some l)

def JointHistory (yes no : U → Set V) (qs : U → V → CutRequest → Prop) (m : Nat) : Prop :=
  ∃ (b : Fin m → Set U) (a : Fin m → Set V), Explains yes no b a ∧
    ∀ u v q, qs u v q → Demands q (AtCut b a u v)

/-- Vary the history length while keeping requests validated at the original budget. -/
theorem certified_history {qs : U → V → CutRequest → Prop} {reports : U32}
    (valid : ∀ u v q, qs u v q → Ordered q reports)
    (cert : Certified (augment yes (compiled qs reports)) no reports.val (compiled qs reports) level)
    (m : Nat) :
    JointHistory yes no qs m ↔ ∀ x, (level x).val ≤ m := by
  constructor
  · rintro ⟨_, _, model, required⟩ x
    obtain ⟨other, fit, cuts⟩ := levels_of_reports model
    have bounds (u v l) (issued : compiled qs reports u v l) :
        l.prior_min.val ≤ other (.inl u) ∧ other (.inr v) ≤ l.later_max.val ∧
        (l.require_pair = true → other (.inr v) ≤ other (.inl u)) := by
      obtain ⟨q, req, run⟩ := issued
      exact (limits_exact run (cuts u v)).mp (required u v q req)
    have extended : Fits (augment yes (compiled qs reports)) no m other := by
      refine ⟨fit.bound, ?_, fit.forbidden⟩
      rintro u v (hit | ⟨l, issued, edge⟩)
      · exact fit.required hit
      · exact (bounds u v l issued).2.2 edge
    exact (certified_least cert extended (fun u v l r => (bounds u v l r).1) x).trans (fit.bound x)
  · intro bound
    have fit := (checked_iff _).mp cert.checked
    have base : Fits yes no m (fun x => (level x).val) :=
      ⟨bound, fun {_ _} hit => fit.required (.inl hit), fit.forbidden⟩
    obtain ⟨b, a, model, cuts⟩ := reports_of_levels base
    refine ⟨b, a, model, ?_⟩
    intro u v q request
    obtain ⟨l, run⟩ := (limits_valid q reports).mpr (valid u v q request)
    have issued : compiled qs reports u v l := ⟨q, request, run⟩
    exact (limits_exact run (cuts u v)).mpr ⟨(cert.dates issued).2, (cert.dates issued).1,
      fun edge => fit.required (.inr ⟨l, issued, edge⟩)⟩

/-- Revalidating a window at a new budget also checks its unused dates. -/
theorem certified_budget {qs : U → V → CutRequest → Prop} {reports : U32}
    (valid : ∀ u v q, qs u v q → Ordered q reports)
    (cert : Certified (augment yes (compiled qs reports)) no reports.val (compiled qs reports) level)
    (budget : U32) :
    ((∀ u v q, qs u v q → ∃ l, appraisal_limits q budget = ok (some l)) ∧
      JointHistory yes no qs budget.val) ↔
    (∀ x, (level x).val ≤ budget.val) ∧
      ∀ u v r, qs u v (.Every r) ∨ qs u v (.Any r) → r.last.val ≤ budget.val := by
  rw [certified_history valid cert]
  constructor
  · rintro ⟨accepted, bound⟩
    refine ⟨bound, ?_⟩
    rintro u v r (all | one)
    · exact ((limits_valid _ _).mp (accepted u v (.Every r) all)).2
    · exact ((limits_valid _ _).mp (accepted u v (.Any r) one)).2
  · rintro ⟨bound, last⟩
    refine ⟨?_, bound⟩
    intro u v q request
    apply (limits_valid q budget).mpr
    cases q with
    | Every r => exact ⟨(valid u v _ request).1, last u v r (.inl request)⟩
    | Any r => exact ⟨(valid u v _ request).1, last u v r (.inr request)⟩

/-- info: 'Ethos.Verification.AppraisalReadings.checked_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checked_iff

/-- info: 'Ethos.Verification.AppraisalReadings.certified_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_minimum

/-- info: 'Ethos.Verification.AppraisalReadings.step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_exact

/-- info: 'Ethos.Verification.AppraisalReadings.assess_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assess_exact

/-- info: 'Ethos.Verification.AppraisalReadings.limits_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms limits_valid

/-- info: 'Ethos.Verification.AppraisalReadings.limits_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms limits_exact

/-- info: 'Ethos.Verification.AppraisalReadings.certified_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_least

/-- info: 'Ethos.Verification.AppraisalReadings.certified_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_history

/-- info: 'Ethos.Verification.AppraisalReadings.certified_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_budget

end Ethos.Verification.AppraisalReadings
