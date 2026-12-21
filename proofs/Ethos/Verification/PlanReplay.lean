import Readings.Funs

/-!
# Initial stock and signed change of a sequence of means

III.3 places the last item in analysis first in execution and gives the
case of money that cannot be obtained (Γ.3 1112b23-26). This model supplies
an uninterrupted sequence of deterministic takes and returns. A step takes
all required resources before returning any. Initial stock and the returns
in the sequence supply the entire inventory. Only blockage or the successful
final stock is observed. The choice of means and their resource requirements are inputs.
-/

namespace Ethos.Verification.PlanReplay

variable {R : Type*}

abbrev Stock (R : Type*) := R → Nat

structure Transfer (R : Type*) where
  take : Stock R
  give : Stock R

structure Summary (R : Type*) where
  minimum : Stock R
  finalAtMinimum : Stock R

/-- Direct chronological replay. A blocked transfer has no successful output. -/
def Replay : List (Transfer R) → Stock R → Stock R → Prop
  | [], s, t => t = s
  | x :: xs, s, t => (∀ i, x.take i ≤ s i) ∧ Replay xs (fun i => s i - x.take i + x.give i) t

def compose (p q : Summary R) : Summary R :=
  ⟨fun i => p.minimum i + (q.minimum i - p.finalAtMinimum i),
   fun i => q.finalAtMinimum i + (p.finalAtMinimum i - q.minimum i)⟩

def summarize : List (Transfer R) → Summary R
  | [] => ⟨fun _ => 0, fun _ => 0⟩
  | x :: xs => compose ⟨x.take, x.give⟩ (summarize xs)

def netChange : List (Transfer R) → R → Int
  | [], _ => 0
  | x :: xs, i => (x.give i : Int) - x.take i + netChange xs i

def Feasible (q : Summary R) (s : Stock R) : Prop := ∀ i, q.minimum i ≤ s i

def finish (q : Summary R) (s : Stock R) : Stock R :=
  fun i => s i - q.minimum i + q.finalAtMinimum i

def Realizes (q : Summary R) (s t : Stock R) : Prop := Feasible q s ∧ t = finish q s

private theorem feasible_compose (p q : Summary R) (s : Stock R) :
    Feasible (compose p q) s ↔ Feasible p s ∧ Feasible q (finish p s) := by
  constructor
  · intro h
    constructor <;> intro i <;> have hi := h i <;>
      simp only [compose, finish] at hi ⊢ <;> omega
  · rintro ⟨hp, hq⟩ i
    have hi := hp i
    have hj := hq i
    simp only [compose, finish] at hj ⊢
    omega

private theorem finish_compose (p q : Summary R) (s : Stock R) (h : Feasible (compose p q) s) :
    finish (compose p q) s = finish q (finish p s) := by
  funext i
  have hi := h i
  simp only [compose, finish] at hi ⊢
  omega

theorem realizes_compose_iff (p q : Summary R) (s t : Stock R) :
    Realizes (compose p q) s t ↔ ∃ u, Realizes p s u ∧ Realizes q u t := by
  constructor
  · rintro ⟨hc, he⟩
    obtain ⟨hp, hq⟩ := (feasible_compose p q s).1 hc
    exact ⟨_, ⟨hp, rfl⟩, hq, he.trans (finish_compose p q s hc)⟩
  · rintro ⟨_, ⟨hp, rfl⟩, hq, he⟩
    have hc := (feasible_compose p q s).2 ⟨hp, hq⟩
    exact ⟨hc, he.trans (finish_compose p q s hc).symm⟩

theorem replay_iff_summary (p : List (Transfer R)) (s t : Stock R) :
    Replay p s t ↔ Realizes (summarize p) s t := by
  induction p generalizing s with
  | nil =>
    have empty : finish (⟨fun _ => 0, fun _ => 0⟩ : Summary R) s = s := by
      funext i; simp [finish]
    simp [Replay, summarize, Realizes, Feasible, empty]
  | cons x xs ih =>
    rw [summarize, realizes_compose_iff]
    simp only [Replay, ih]
    constructor
    · rintro ⟨h, good⟩
      exact ⟨_, ⟨h, rfl⟩, good⟩
    · rintro ⟨_, ⟨h, rfl⟩, good⟩
      exact ⟨h, good⟩

theorem feasible_iff (p : List (Transfer R)) (s : Stock R) :
    (∃ t, Replay p s t) ↔ ∀ i, (summarize p).minimum i ≤ s i := by
  simp only [replay_iff_summary, Realizes, exists_and_left, exists_eq, and_true, Feasible]

private theorem finish_at_minimum (q : Summary R) : finish q q.minimum = q.finalAtMinimum := by
  funext i; simp [finish]

private theorem at_minimum (q : Summary R) : Realizes q q.minimum q.finalAtMinimum :=
  ⟨fun _ => le_rfl, (finish_at_minimum q).symm⟩

theorem replay_at_minimum (p : List (Transfer R)) :
    Replay p (summarize p).minimum (summarize p).finalAtMinimum :=
  (replay_iff_summary ..).2 (at_minimum _)

private theorem summary_eq {p q : Summary R} (hm : p.minimum = q.minimum)
    (he : p.finalAtMinimum = q.finalAtMinimum) : p = q := by
  cases p; cases q; cases hm; cases he; rfl

private theorem same_summary_iff (p q : Summary R) :
    (∀ s t, Realizes p s t ↔ Realizes q s t) ↔ p = q := by
  constructor
  · intro h
    have qp := (h _ _).1 (at_minimum p)
    have pq := (h _ _).2 (at_minimum q)
    have hm := funext fun i => Nat.le_antisymm (pq.1 i) (qp.1 i)
    apply summary_eq hm
    have he := qp.2
    rw [hm] at he
    exact he.trans (finish_at_minimum q)
  · rintro rfl s t; rfl

theorem replay_equivalent_iff_summary (p q : List (Transfer R)) :
    (∀ s t, Replay p s t ↔ Replay q s t) ↔ summarize p = summarize q := by
  simpa only [replay_iff_summary] using same_summary_iff (summarize p) (summarize q)

private theorem replay_append (p q : List (Transfer R)) (s t : Stock R) :
    Replay (p ++ q) s t ↔ ∃ u, Replay p s u ∧ Replay q u t := by
  induction p generalizing s with
  | nil => simp [Replay]
  | cons x xs ih =>
    simp only [List.cons_append, Replay, ih]
    constructor
    · rintro ⟨h, u, hu, ht⟩; exact ⟨u, ⟨h, hu⟩, ht⟩
    · rintro ⟨u, ⟨h, hu⟩, ht⟩; exact ⟨h, u, hu, ht⟩

theorem summarize_append (p q : List (Transfer R)) :
    summarize (p ++ q) = compose (summarize p) (summarize q) := by
  apply (same_summary_iff ..).1
  intro s t
  rw [← replay_iff_summary, replay_append, realizes_compose_iff]
  simp only [replay_iff_summary]

private theorem compose_change (p q : Summary R) (i : R) :
    ((compose p q).finalAtMinimum i : Int) - (compose p q).minimum i =
      ((p.finalAtMinimum i : Int) - p.minimum i) + ((q.finalAtMinimum i : Int) - q.minimum i) := by
  simp only [compose]
  omega

theorem netChange_eq (p : List (Transfer R)) (i : R) :
    netChange p i = ((summarize p).finalAtMinimum i : Int) - (summarize p).minimum i := by
  induction p with
  | nil => simp [netChange, summarize]
  | cons x xs ih => rw [netChange, summarize, compose_change, ih]

theorem final_eq_initial_add_change (p : List (Transfer R)) (s t : Stock R) (run : Replay p s t)
    (i : R) : (t i : Int) = s i + netChange p i := by
  obtain ⟨h, rfl⟩ := (replay_iff_summary ..).1 run
  have hi := h i
  rw [netChange_eq]
  unfold finish
  omega

/-- The paired initial and final stock observation is complete for the
pointwise least feasible stock and the signed sum of all transfers. -/
theorem replay_equivalent_iff_minimum_net (p q : List (Transfer R)) :
    (∀ s t, Replay p s t ↔ Replay q s t) ↔
    (∀ i, (summarize p).minimum i = (summarize q).minimum i) ∧
      (∀ i, netChange p i = netChange q i) := by
  rw [replay_equivalent_iff_summary]
  constructor
  · intro h
    exact ⟨fun i => congrArg (fun a => Summary.minimum a i) h,
      fun i => by rw [netChange_eq, netChange_eq, h]⟩
  · rintro ⟨hm, hn⟩
    apply summary_eq (funext hm)
    funext i
    have hi := hm i
    have he := hn i
    rw [netChange_eq, netChange_eq] at he
    omega

/-! ## The extracted two-step, single-resource fixture -/

open Aeneas Aeneas.Std Result readings

def stock (n : Nat) : Stock Unit := fun _ => n

def transferOf (x : ResourceStep) : Transfer Unit := ⟨stock x.take.val, stock x.give.val⟩

def planOf (p : ResourcePlan) : List (Transfer Unit) := [transferOf p.first, transferOf p.second]

def summaryOf (q : ResourceSummary) : Summary Unit := ⟨stock q.minimum.val, stock q.final_at_minimum.val⟩

private def directNat (p : ResourcePlan) (s : Nat) : Option Nat :=
  if s < p.first.take.val then none else
  let afterFirst := s - p.first.take.val + p.first.give.val
  if afterFirst < p.second.take.val then none else some (afterFirst - p.second.take.val + p.second.give.val)

private def summaryNat (q : ResourceSummary) (s : Nat) : Option Nat :=
  if s < q.minimum.val then none else some (s - q.minimum.val + q.final_at_minimum.val)

private theorem resource_u16_bound (a : U16) : a.val ≤ 65535 := by
  have h := a.hBounds
  change a.val < 65536 at h
  omega

private theorem resource_u32_bound (a : U32) : a.val ≤ 4294967295 := by
  have h := a.hBounds
  change a.val < 4294967296 at h
  omega

private theorem resource_add32 (a b : U32) (h : a.val + b.val ≤ 4294967295) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val :=
  WP.spec_imp_exists (U32.add_spec (by simpa [U32.max, U32.numBits] using h))

private theorem resource_add64 (a b : U64) (h : a.val + b.val ≤ 18446744073709551615) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val :=
  WP.spec_imp_exists (U64.add_spec (by simpa [U64.max, U64.numBits] using h))

private theorem resource_sub {ty : UScalarTy} (a b : UScalar ty) (h : b.val ≤ a.val) :
    ∃ c, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, run, value, _⟩ := WP.spec_imp_exists (UScalar.sub_spec h)
  exact ⟨c, run, value⟩

private theorem resource_truncated_sub (a b : U32) :
    ∃ c, (if a > b then a - b else ok 0#u32) = ok c ∧ c.val = a.val - b.val := by
  by_cases h : b.val < a.val
  · obtain ⟨c, run, value⟩ := resource_sub a b (Nat.le_of_lt h)
    exact ⟨c, by simpa only [GT.gt, UScalar.lt_equiv, if_pos h] using run, value⟩
  · refine ⟨0#u32, by simp only [GT.gt, UScalar.lt_equiv, if_neg h], ?_⟩
    change 0 = a.val - b.val
    omega

theorem resource_summary_exact (p : ResourcePlan) :
    ∃ s, resource_summary p = ok s ∧
      s.minimum.val = p.first.take.val + (p.second.take.val - p.first.give.val) ∧
      s.final_at_minimum.val = p.second.give.val + (p.first.give.val - p.second.take.val) := by
  obtain ⟨needed, runNeeded, valNeeded⟩ :=
    resource_truncated_sub (UScalar.cast .U32 p.second.take) (UScalar.cast .U32 p.first.give)
  obtain ⟨remaining, runRemaining, valRemaining⟩ :=
    resource_truncated_sub (UScalar.cast .U32 p.first.give) (UScalar.cast .U32 p.second.take)
  simp only [U16.cast_U32_val_eq] at valNeeded valRemaining
  have takeFirst := resource_u16_bound p.first.take
  have giveFirst := resource_u16_bound p.first.give
  have takeSecond := resource_u16_bound p.second.take
  have giveSecond := resource_u16_bound p.second.give
  obtain ⟨minimum, runMinimum, valMinimum⟩ :=
    resource_add32 (UScalar.cast .U32 p.first.take) needed (by
      rw [U16.cast_U32_val_eq, valNeeded]
      omega)
  obtain ⟨ending, runEnding, valEnding⟩ :=
    resource_add32 (UScalar.cast .U32 p.second.give) remaining (by
      rw [U16.cast_U32_val_eq, valRemaining]
      omega)
  refine ⟨⟨minimum, ending⟩, ?_, ?_, ?_⟩
  · simp only [resource_summary, lift, bind_tc_ok, runNeeded, runRemaining, runMinimum, runEnding]
  · exact valMinimum.trans (by rw [U16.cast_U32_val_eq, valNeeded])
  · exact valEnding.trans (by rw [U16.cast_U32_val_eq, valRemaining])

theorem resource_replay_exact (p : ResourcePlan) (x : U32) :
    ∃ out, resource_replay p x = ok out ∧
      out.map (fun n : U64 => n.val) =
        if x.val < p.first.take.val then none
        else
          let after := x.val - p.first.take.val + p.first.give.val
          if after < p.second.take.val then none
          else some (after - p.second.take.val + p.second.give.val) := by
  by_cases firstShort : x.val < p.first.take.val
  · refine ⟨none, ?_, ?_⟩
    · simp only [resource_replay, lift, bind_tc_ok, UScalar.lt_equiv, U16.cast_U64_val_eq,
        U32.cast_U64_val_eq, if_pos firstShort]
    · simp only [if_pos firstShort, Option.map_none]
  · have startBound := resource_u32_bound x
    have firstGiveBound := resource_u16_bound p.first.give
    have secondGiveBound := resource_u16_bound p.second.give
    obtain ⟨taken, runTaken, valTaken⟩ :=
      resource_sub (UScalar.cast .U64 x) (UScalar.cast .U64 p.first.take) (by
        simpa only [U32.cast_U64_val_eq, U16.cast_U64_val_eq] using (Nat.le_of_not_gt firstShort))
    simp only [U32.cast_U64_val_eq, U16.cast_U64_val_eq] at valTaken
    obtain ⟨after, runAfter, valAfter⟩ :=
      resource_add64 taken (UScalar.cast .U64 p.first.give) (by
        rw [U16.cast_U64_val_eq, valTaken]
        omega)
    simp only [U16.cast_U64_val_eq, valTaken] at valAfter
    by_cases secondShort : after.val < p.second.take.val
    · refine ⟨none, ?_, ?_⟩
      · simp only [resource_replay, lift, bind_tc_ok, UScalar.lt_equiv, U16.cast_U64_val_eq,
          U32.cast_U64_val_eq, if_neg firstShort, runTaken, runAfter, if_pos secondShort]
      · simp only [if_neg firstShort, ← valAfter, if_pos secondShort, Option.map_none]
    · obtain ⟨takenAgain, runTakenAgain, valTakenAgain⟩ :=
        resource_sub after (UScalar.cast .U64 p.second.take) (by
          simpa only [U16.cast_U64_val_eq] using (Nat.le_of_not_gt secondShort))
      simp only [U16.cast_U64_val_eq] at valTakenAgain
      obtain ⟨final, runFinal, valFinal⟩ :=
        resource_add64 takenAgain (UScalar.cast .U64 p.second.give) (by
          rw [U16.cast_U64_val_eq, valTakenAgain, valAfter]
          omega)
      refine ⟨some final, ?_, ?_⟩
      · simp only [resource_replay, lift, bind_tc_ok, UScalar.lt_equiv, U16.cast_U64_val_eq,
          U32.cast_U64_val_eq, if_neg firstShort, runTaken, runAfter, if_neg secondShort,
          runTakenAgain, runFinal]
      · simp only [if_neg firstShort, ← valAfter, if_neg secondShort, Option.map_some,
          valFinal, valTakenAgain, U16.cast_U64_val_eq]

theorem resource_summary_replay_exact (s : ResourceSummary) (x : U32) :
    ∃ out, resource_summary_replay s x = ok out ∧
      out.map (fun n : U64 => n.val) =
        if x.val < s.minimum.val then none else some (x.val - s.minimum.val + s.final_at_minimum.val) := by
  by_cases short : x.val < s.minimum.val
  · refine ⟨none, ?_, ?_⟩
    · simp only [resource_summary_replay, UScalar.lt_equiv, if_pos short]
    · simp only [if_pos short, Option.map_none]
  · have hx := resource_u32_bound x
    have hr := resource_u32_bound s.final_at_minimum
    obtain ⟨leftover, runLeftover, valLeftover⟩ := resource_sub x s.minimum (Nat.le_of_not_gt short)
    obtain ⟨ending, runEnding, valEnding⟩ :=
      resource_add64 (UScalar.cast .U64 leftover) (UScalar.cast .U64 s.final_at_minimum) (by
        simp only [U32.cast_U64_val_eq, valLeftover]
        omega)
    refine ⟨some ending, ?_, ?_⟩
    · simp only [resource_summary_replay, UScalar.lt_equiv, if_neg short, runLeftover,
        lift, bind_tc_ok, runEnding]
    · simp only [if_neg short, Option.map_some, valEnding, U32.cast_U64_val_eq, valLeftover]

/-- Both coordinates of a produced two-step summary fit inside the input
stock range, including when both transfers use maximal U16 amounts. -/
theorem resource_summary_bounds {p : ResourcePlan} {q : ResourceSummary} (run : resource_summary p = ok q) :
    q.minimum.val ≤ 131070 ∧ q.final_at_minimum.val ≤ 131070 := by
  obtain ⟨r, hr, hm, he⟩ := resource_summary_exact p
  have eq : r = q := Result.ok.inj (hr.symm.trans run)
  subst r
  have t₁ := resource_u16_bound p.first.take
  have t₂ := resource_u16_bound p.second.take
  have g₁ := resource_u16_bound p.first.give
  have g₂ := resource_u16_bound p.second.give
  constructor <;> omega

theorem resource_summary_refines (p : ResourcePlan) :
    ∃ q, resource_summary p = ok q ∧ summaryOf q = summarize (planOf p) := by
  obtain ⟨q, run, hm, he⟩ := resource_summary_exact p
  refine ⟨q, run, ?_⟩
  cases q with | mk m e =>
    simp only at hm he
    unfold summaryOf
    congr 1 <;> funext i <;> simp [transferOf, summarize, compose, stock, hm, he]

private theorem directNat_some (p : ResourcePlan) (s n : Nat) :
    directNat p s = some n ↔ Replay (planOf p) (stock s) (stock n) := by
  by_cases h₁ : s < p.first.take.val
  · simp [directNat, planOf, transferOf, Replay, stock, funext_iff, h₁, Nat.not_le_of_lt h₁]
  · have e₁ := Nat.le_of_not_gt h₁
    by_cases h₂ : s - p.first.take.val + p.first.give.val < p.second.take.val
    · simp [directNat, planOf, transferOf, Replay, stock, funext_iff, h₁, e₁, h₂, Nat.not_le_of_lt h₂]
    · have e₂ := Nat.le_of_not_gt h₂
      simp [directNat, planOf, transferOf, Replay, stock, funext_iff, h₁, e₁, h₂, e₂, eq_comm]

private theorem summaryNat_some (q : ResourceSummary) (s n : Nat) :
    summaryNat q s = some n ↔ Realizes (summaryOf q) (stock s) (stock n) := by
  by_cases h : s < q.minimum.val
  · simp [summaryNat, Realizes, Feasible, summaryOf, stock, h, Nat.not_le_of_lt h]
  · simp [summaryNat, Realizes, Feasible, finish, summaryOf, stock, funext_iff, h, Nat.le_of_not_gt h,
      eq_comm]

theorem resource_replay_refines (p : ResourcePlan) (s : U32) :
    ∃ out, resource_replay p s = ok out ∧ ∀ n, out.map (fun x : U64 => x.val) = some n ↔
      Replay (planOf p) (stock s.val) (stock n) := by
  obtain ⟨out, run, value⟩ := resource_replay_exact p s
  exact ⟨out, run, fun n => value ▸ directNat_some p s.val n⟩

theorem resource_summary_replay_refines (q : ResourceSummary) (s : U32) :
    ∃ out, resource_summary_replay q s = ok out ∧ ∀ n, out.map (fun x : U64 => x.val) = some n ↔
      Realizes (summaryOf q) (stock s.val) (stock n) := by
  obtain ⟨out, run, value⟩ := resource_summary_replay_exact q s
  exact ⟨out, run, fun n => value ▸ summaryNat_some q s.val n⟩

private theorem output_eq_of_values {x y : Option U64}
    (h : ∀ n, x.map (fun a : U64 => a.val) = some n ↔ y.map (fun a : U64 => a.val) = some n) :
    x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => have impossible := (h b.val).2 rfl; cases impossible
  | some a =>
    have ha := (h a.val).1 rfl
    cases y with
    | none => cases ha
    | some b => exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj ha).symm)

theorem direct_eq_summary_replay {p : ResourcePlan} {q : ResourceSummary} (run : resource_summary p = ok q)
    (s : U32) : resource_replay p s = resource_summary_replay q s := by
  obtain ⟨q', run', eqModel⟩ := resource_summary_refines p
  have eq : q' = q := Result.ok.inj (run'.symm.trans run)
  subst q'
  obtain ⟨x, hx, vx⟩ := resource_replay_refines p s
  obtain ⟨y, hy, vy⟩ := resource_summary_replay_refines q s
  rw [hx, hy]
  apply congrArg ok
  exact output_eq_of_values (fun n => by rw [vx n, vy n, replay_iff_summary, eqModel])

/-- Raw minima themselves are representable starting stocks. Matching
successful readbacks there recovers both fields, even at the U32 boundary. -/
private theorem two_minima_determine (u v : ResourceSummary)
    (hu : summaryNat u u.minimum.val = summaryNat v u.minimum.val)
    (hv : summaryNat u v.minimum.val = summaryNat v v.minimum.val) : u = v := by
  have h₁ : ¬ u.minimum.val < v.minimum.val := by
    intro h; simp [summaryNat, h] at hu
  have h₂ : ¬ v.minimum.val < u.minimum.val := by
    intro h; simp [summaryNat, h] at hv
  have hm : u.minimum.val = v.minimum.val := by omega
  have he : u.final_at_minimum.val = v.final_at_minimum.val := by simpa [summaryNat, hm] using hu
  have em := UScalar.eq_of_val_eq hm
  have ee := UScalar.eq_of_val_eq he
  cases u; cases v; cases em; cases ee; rfl

private theorem raw_minimum_tests (u v : ResourceSummary)
    (hu : resource_summary_replay u u.minimum = resource_summary_replay v u.minimum)
    (hv : resource_summary_replay u v.minimum = resource_summary_replay v v.minimum) : u = v := by
  have observe (s : U32) (h : resource_summary_replay u s = resource_summary_replay v s) :
      summaryNat u s.val = summaryNat v s.val := by
    obtain ⟨x, hx, vx⟩ := resource_summary_replay_exact u s
    obtain ⟨y, hy, vy⟩ := resource_summary_replay_exact v s
    rw [hx, hy] at h
    cases Result.ok.inj h
    exact vx.symm.trans vy
  exact two_minima_determine u v (observe _ hu) (observe _ hv)

private theorem emitted_comparison {p q : ResourcePlan} {u v : ResourceSummary}
    (hu : resource_summary p = ok u) (hv : resource_summary q = ok v) :
    resource_replay_equivalent p q = ok (decide (u.minimum = v.minimum ∧ u.final_at_minimum = v.final_at_minimum)) := by
  by_cases e : u.minimum = v.minimum <;>
    simp [resource_replay_equivalent, hu, hv, bind_tc_ok, e]

private theorem summary_fields_iff (u v : ResourceSummary) :
    (u.minimum = v.minimum ∧ u.final_at_minimum = v.final_at_minimum) ↔ u = v := by
  cases u; cases v; simp

theorem resource_equivalent_iff_model (p q : ResourcePlan) :
    resource_replay_equivalent p q = ok true ↔ ∀ s t, Replay (planOf p) s t ↔ Replay (planOf q) s t := by
  obtain ⟨u, hu, eu⟩ := resource_summary_refines p
  obtain ⟨v, hv, ev⟩ := resource_summary_refines q
  rw [replay_equivalent_iff_summary, ← eu, ← ev, emitted_comparison hu hv, Result.ok.injEq,
    decide_eq_true_eq, summary_fields_iff]
  constructor
  · rintro rfl; rfl
  · intro h
    apply (summary_fields_iff u v).1
    exact ⟨UScalar.eq_of_val_eq (congrArg (fun a => Summary.minimum a ()) h),
      UScalar.eq_of_val_eq (congrArg (fun a => Summary.finalAtMinimum a ()) h)⟩

theorem resource_replay_equivalent_exact (p q : ResourcePlan) :
    ∃ u v, resource_summary p = ok u ∧ resource_summary q = ok v ∧
      resource_replay_equivalent p q =
        ok (decide (u.minimum = v.minimum ∧ u.final_at_minimum = v.final_at_minimum)) := by
  obtain ⟨u, hu, _⟩ := resource_summary_exact p
  obtain ⟨v, hv, _⟩ := resource_summary_exact q
  exact ⟨u, v, hu, hv, emitted_comparison hu hv⟩

theorem resource_equivalent_iff_two_minima {p q : ResourcePlan} {u v : ResourceSummary}
    (hu : resource_summary p = ok u) (hv : resource_summary q = ok v) :
    resource_replay_equivalent p q = ok true ↔
      resource_replay p u.minimum = resource_replay q u.minimum ∧
      resource_replay p v.minimum = resource_replay q v.minimum := by
  rw [emitted_comparison hu hv, Result.ok.injEq, decide_eq_true_eq, summary_fields_iff]
  simp only [direct_eq_summary_replay hu, direct_eq_summary_replay hv]
  exact ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => raw_minimum_tests u v h₁ h₂⟩

/-- Equality of direct results for every representable input stock, including
blocked results, is exactly what the extracted comparison decides. -/
theorem resource_equivalent_iff_all_starts (p q : ResourcePlan) :
    resource_replay_equivalent p q = ok true ↔ ∀ s : U32, resource_replay p s = resource_replay q s := by
  obtain ⟨u, hu, _⟩ := resource_summary_exact p
  obtain ⟨v, hv, _⟩ := resource_summary_exact q
  constructor
  · intro h s
    rw [emitted_comparison hu hv, Result.ok.injEq, decide_eq_true_eq, summary_fields_iff] at h
    subst v
    rw [direct_eq_summary_replay hu, direct_eq_summary_replay hv]
  · intro h
    exact (resource_equivalent_iff_two_minima hu hv).2 ⟨h _, h _⟩

/-- info: 'Ethos.Verification.PlanReplay.realizes_compose_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms realizes_compose_iff

/-- info: 'Ethos.Verification.PlanReplay.replay_iff_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replay_iff_summary

/-- info: 'Ethos.Verification.PlanReplay.feasible_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms feasible_iff

/-- info: 'Ethos.Verification.PlanReplay.replay_at_minimum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replay_at_minimum

/-- info: 'Ethos.Verification.PlanReplay.replay_equivalent_iff_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replay_equivalent_iff_summary

/-- info: 'Ethos.Verification.PlanReplay.summarize_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms summarize_append

/-- info: 'Ethos.Verification.PlanReplay.netChange_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms netChange_eq

/-- info: 'Ethos.Verification.PlanReplay.final_eq_initial_add_change' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms final_eq_initial_add_change

/-- info: 'Ethos.Verification.PlanReplay.replay_equivalent_iff_minimum_net' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replay_equivalent_iff_minimum_net

/-- info: 'Ethos.Verification.PlanReplay.resource_summary_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resource_summary_exact

/-- info: 'Ethos.Verification.PlanReplay.resource_replay_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resource_replay_exact

/-- info: 'Ethos.Verification.PlanReplay.resource_summary_replay_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resource_summary_replay_exact

/-- info: 'Ethos.Verification.PlanReplay.resource_summary_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resource_summary_bounds

/-- info: 'Ethos.Verification.PlanReplay.resource_summary_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resource_summary_refines

/-- info: 'Ethos.Verification.PlanReplay.resource_replay_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resource_replay_refines

/-- info: 'Ethos.Verification.PlanReplay.resource_summary_replay_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms resource_summary_replay_refines

/-- info: 'Ethos.Verification.PlanReplay.direct_eq_summary_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms direct_eq_summary_replay

/-- info: 'Ethos.Verification.PlanReplay.resource_equivalent_iff_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resource_equivalent_iff_model

/-- info: 'Ethos.Verification.PlanReplay.resource_replay_equivalent_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms resource_replay_equivalent_exact

/-- info: 'Ethos.Verification.PlanReplay.resource_equivalent_iff_two_minima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms resource_equivalent_iff_two_minima

/-- info: 'Ethos.Verification.PlanReplay.resource_equivalent_iff_all_starts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms resource_equivalent_iff_all_starts

end Ethos.Verification.PlanReplay
