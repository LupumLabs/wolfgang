import Ethos.Verification.Certificate

open Aeneas Aeneas.Std Result

/-!
# The family-level rank selector (RQ32 §3.2)

One definition of a family's least attractor layer (`rank`), of the input
chosen into the layer below (`selectInput`) and of the claim chosen at a goal
(`selectClaim`), shared by the positive completeness proof
(`CertificateComplete`) and the history-level `ChannelNegative.rankPolicy`.
All three are classical choices over `Certificate.W`; nothing here is
executable or extracted.

* `rank_spec`, `rank_zero`: the rank is a layer of the family, the least one,
  and zero exactly on the goal set;
* `select_claim_spec`: the chosen claim is allowed and true;
* `select_input_sound`: off the goal set the chosen input has a possible
  report and every possible successor lies one layer lower;
* `select_input_decreases`, `select_input_tight`: every successor has
  strictly smaller rank, and some successor has rank exactly one less;
* `rank_selector_exists`: the selector of RQ32 §11, as an existence
  statement.
-/

namespace Ethos.Verification.RankPolicy

open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence
open Ethos.Verification.RegimeFamily
open Ethos.Verification.Certificate

/-- An input some report of which is possible and every possible successor
    of which lies in layer `m`. -/
def Safe (ctx : Context) (family : Family) (m : Nat) (u : Option Pull) : Prop :=
  (∃ q < 18, succ ctx.row ctx.interface family u q ≠ none) ∧
    ∀ q < 18, ∀ next, succ ctx.row ctx.interface family u q = some next → W ctx m next

open Classical in
/-- The least attractor layer holding the family; 0 off every layer. -/
noncomputable def rank (ctx : Context) (family : Family) : Nat :=
  if ranked : ∃ m, W ctx m family then Nat.find ranked else 0

open Classical in
/-- On a ranked family, a chosen input into the layer below its rank; else
    no pull. -/
noncomputable def selectInput (ctx : Context) (family : Family) : Option Pull :=
  if _ : ∃ m, W ctx m family then
    if safe : ∃ u, Safe ctx family (rank ctx family - 1) u then Classical.choose safe else none
  else none

open Classical in
/-- On the goal set, a chosen allowed true claim; else the canonical one. -/
noncomputable def selectClaim (ctx : Context) (family : Family) : Claim :=
  if goal : GoalSet ctx family then Classical.choose goal.2 else .Regime .Frozen

theorem W_nonempty {ctx : Context} : ∀ {k : Nat} {family : Family}, W ctx k family →
    nonemptyB family = true
  | 0, _, h => h.1
  | _ + 1, _, .inl h => W_nonempty h
  | _ + 1, _, .inr h => h.1

theorem rank_spec {ctx : Context} {k : Nat} {family : Family} (h : W ctx k family) :
    W ctx (rank ctx family) family ∧ rank ctx family ≤ k := by
  classical
  have ranked : ∃ m, W ctx m family := ⟨k, h⟩
  have value : rank ctx family = Nat.find ranked := by simp only [rank, dif_pos ranked]
  rw [value]
  exact ⟨Nat.find_spec ranked, Nat.find_min' ranked h⟩

theorem rank_zero {ctx : Context} {k : Nat} {family : Family} (h : W ctx k family) :
    rank ctx family = 0 ↔ GoalSet ctx family := by
  constructor
  · intro zero; have := (rank_spec h).1; rw [zero] at this; exact this
  · intro goal; have := (rank_spec (k := 0) goal).2; omega

theorem select_claim_spec {ctx : Context} {family : Family} (goal : GoalSet ctx family) :
    allowedB ctx.goal (selectClaim ctx family) = true ∧
      holdsB (selectClaim ctx family) family = true := by
  classical
  simp only [selectClaim, dif_pos goal]
  exact Classical.choose_spec goal.2

/-- **The selector is sound** (RQ32 §3.2): off the goal set a ranked family
    has positive rank, and its chosen input is safe into the layer below. -/
theorem select_input_sound {ctx : Context} {k : Nat} {family : Family} (h : W ctx k family)
    (open' : ¬ GoalSet ctx family) :
    0 < rank ctx family ∧ Safe ctx family (rank ctx family - 1) (selectInput ctx family) := by
  classical
  have ranked : ∃ m, W ctx m family := ⟨k, h⟩
  have value : rank ctx family = Nat.find ranked := by simp only [rank, dif_pos ranked]
  have positive : 0 < rank ctx family := by
    have := (rank_zero h).not.mpr open'; omega
  obtain ⟨m, hm⟩ : ∃ m, rank ctx family = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
  have layer := (rank_spec h).1
  rw [hm] at layer
  have safe : ∃ u, Safe ctx family (rank ctx family - 1) u := by
    rcases layer with lower | ⟨_, u, possible, all⟩
    · have := Nat.find_min ranked (m := m) (by rw [← value]; omega); exact absurd lower this
    · exact ⟨u, possible, by rw [hm]; simpa using all⟩
  refine ⟨positive, ?_⟩
  simp only [selectInput, dif_pos ranked, dif_pos safe]
  exact Classical.choose_spec safe

theorem select_input_decreases {ctx : Context} {k : Nat} {family : Family} (h : W ctx k family)
    (open' : ¬ GoalSet ctx family) {q : Nat} (hq : q < 18) {next : Family}
    (e : succ ctx.row ctx.interface family (selectInput ctx family) q = some next) :
    W ctx (rank ctx family - 1) next ∧ rank ctx next < rank ctx family := by
  obtain ⟨positive, _, all⟩ := select_input_sound h open'
  have lower := all q hq next e
  exact ⟨lower, by have := (rank_spec lower).2; omega⟩

/-- Some successor of the chosen input has rank exactly one less: the
    height of the induced certificate is the rank. -/
theorem select_input_tight {ctx : Context} {k : Nat} {family : Family} (h : W ctx k family)
    (open' : ¬ GoalSet ctx family) :
    ∃ q < 18, ∃ next, succ ctx.row ctx.interface family (selectInput ctx family) q = some next ∧
      rank ctx next + 1 = rank ctx family := by
  classical
  obtain ⟨positive, ⟨q0, hq0, possible⟩, all⟩ := select_input_sound h open'
  by_contra none'
  simp only [not_exists, not_and] at none'
  obtain ⟨m, hm⟩ : ∃ m, rank ctx family = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
  have below : ∀ q < 18, ∀ next, succ ctx.row ctx.interface family (selectInput ctx family) q =
      some next → rank ctx next + 1 < rank ctx family := by
    intro q hq next e
    have := (rank_spec (all q hq next e)).2
    have := none' q hq next e
    omega
  obtain ⟨next0, e0⟩ := Option.ne_none_iff_exists'.mp possible
  have small := below q0 hq0 next0 e0
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have inside : W ctx (m' + 1) family :=
    Or.inr ⟨W_nonempty h, selectInput ctx family, ⟨q0, hq0, possible⟩, fun q hq next e =>
      W_mono ctx (by have := below q hq next e; omega) (rank_spec (all q hq next e)).1⟩
  have := (rank_spec inside).2
  omega

/-- **A rank selector exists** (RQ32 §11, `rank_selector_exists`): at every
    ranked family off the goal set, the selected input has a possible report
    and every possible successor has strictly smaller rank. -/
theorem rank_selector_exists (ctx : Context) :
    ∃ select : Family → Option Pull, ∀ k family, W ctx k family → ¬ GoalSet ctx family →
      (∃ q < 18, succ ctx.row ctx.interface family (select family) q ≠ none) ∧
      ∀ q < 18, ∀ next, succ ctx.row ctx.interface family (select family) q = some next →
        rank ctx next < rank ctx family :=
  ⟨selectInput ctx, fun _ _ h open' =>
    ⟨(select_input_sound h open').2.1, fun _ hq _ e => (select_input_decreases h open' hq e).2⟩⟩

/-- info: 'Ethos.Verification.RankPolicy.W_nonempty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms W_nonempty

/-- info: 'Ethos.Verification.RankPolicy.rank_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_spec

/-- info: 'Ethos.Verification.RankPolicy.rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_zero

/-- info: 'Ethos.Verification.RankPolicy.select_claim_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_claim_spec

/-- info: 'Ethos.Verification.RankPolicy.select_input_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_input_sound

/-- info: 'Ethos.Verification.RankPolicy.select_input_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_input_decreases

/-- info: 'Ethos.Verification.RankPolicy.select_input_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_input_tight

/-- info: 'Ethos.Verification.RankPolicy.rank_selector_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_selector_exists

end Ethos.Verification.RankPolicy
