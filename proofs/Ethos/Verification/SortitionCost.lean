import Ethos.Verification.SortitionProbability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
The consumption time is the length of the first chronological prefix that the
decoder declares won. A stream pending at every budget has infinite cost.

The distribution assumes fair finite cylinders conditional on a precommitted draw
and ordered roster. Observing eventual cost requires replay on the original stream
for as long as each attempt needs bits. Publication must be independent of both the
winner and bit cost and account for pending attempts. Fixed-budget reports require
fair word weights conditional on the draw, ordered roster, and chosen budget.
-/
namespace Ethos.Verification.SortitionCost

open Ethos.Verification.SortitionCounts Ethos.Verification.SortitionReplay
open Ethos.Verification.SortitionProbability
open MeasureTheory Set
open scoped ENNReal

private def wins (m b : Nat) (s : BitStream) : Prop := ∃ i, stateAt m b s = .won i

/-- First winning prefix length in bits, or infinity when replay never wins. -/
noncomputable def cost (m : Nat) (s : BitStream) : ℝ≥0∞ := by
  classical
  exact if h : ∃ b, wins m b s then (Nat.find h : ℝ≥0∞) else ∞

private theorem take_transcript (s : BitStream) {k b : Nat} (hk : k ≤ b) :
    (transcript s b).take k = transcript s k := by
  simp [transcript, ← List.map_take, List.take_range, Nat.min_eq_left hk]

/-- On any winning finite input the pathwise cost is exactly the decoder's consumed prefix,
    even when the supplied transcript continues beyond the win. -/
theorem cost_eq_consumed {m b i : Nat} {s : BitStream} (h : stateAt m b s = .won i) :
    cost m s = (consumedFrom m (initial m) (transcript s b) : ℝ≥0∞) := by
  classical
  let k := consumedFrom m (initial m) (transcript s b)
  have kb : k ≤ b := (consumed_le_length ..).trans_eq (transcript_length s b)
  have anyWin : ∃ a, wins m a s := ⟨b, i, h⟩
  rw [cost, dif_pos anyWin]
  apply congrArg (fun n : Nat => (n : ℝ≥0∞))
  apply (Nat.find_eq_iff anyWin).mpr
  constructor
  · refine ⟨i, ?_⟩
    have atK := (winner_on_prefix_iff h k).mpr (le_refl _)
    rwa [take_transcript s kb] at atK
  · intro a ak
    rintro ⟨j, hj⟩
    obtain ⟨w,c,hp⟩ := shorter_pending m (initial m) (transcript s b) ak
    rw [take_transcript s (ak.le.trans kb)] at hp
    change replayFrom m (initial m) (transcript s a) = .won j at hj
    rw [hj] at hp
    contradiction

/-- At the end of a budget, exactly the pending states still need another bit. -/
theorem lt_cost_iff_pending (m b : Nat) (s : BitStream) :
    (b : ℝ≥0∞) < cost m s ↔ s ∈ pendingAt m b := by
  classical
  have hp : s ∈ pendingAt m b ↔ ¬wins m b s := by
    cases h : stateAt m b s <;> simp [pendingAt,wins,h,isPending]
  rw [hp]
  by_cases h : ∃ k, wins m k s
  · rw [cost, dif_pos h, Nat.cast_lt]
    constructor
    · intro hb; exact Nat.find_min h hb
    · intro hb
      by_contra! hle
      obtain ⟨i,hi⟩ := Nat.find_spec h
      exact hb ⟨i, wonBy_monotone m i hle hi⟩
  · rw [cost, dif_neg h]
    exact iff_of_true (ENNReal.natCast_lt_top b) (fun hb => h ⟨b,hb⟩)

theorem cost_eq_top_iff (m : Nat) (s : BitStream) :
    cost m s = ∞ ↔ s ∈ pendingForever m := by
  classical
  by_cases h : ∃ b, wins m b s
  · obtain ⟨b,i,hw⟩ := h
    rw [cost_eq_consumed hw]
    constructor
    · exact fun ht => (ENNReal.natCast_ne_top _ ht).elim
    · intro hp
      have := (mem_iInter.mp hp b : s ∈ pendingAt m b)
      simp [pendingAt,hw,isPending] at this
  · rw [cost,dif_neg h]
    refine iff_of_true rfl (mem_iInter.mpr (fun b => (lt_cost_iff_pending m b s).1 ?_))
    rw [cost,dif_neg h]
    exact ENNReal.natCast_lt_top _

theorem cost_singleton (s : BitStream) : cost 1 s = 0 := by
  simpa [transcript, consumedFrom] using (cost_eq_consumed (m := 1) (b := 0) (i := 0) (s := s) rfl)

theorem measure_cost_gt {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) (b : Nat) :
    μ {s | (b : ℝ≥0∞) < cost m s} = ((2^b % m : Nat) : ℝ≥0∞) / 2^b := by
  rw [show {s | (b : ℝ≥0∞) < cost m s} = pendingAt m b from
    Set.ext (lt_cost_iff_pending m b)]
  exact (pendingAt_mass fair hm b).2

theorem measure_cost_top {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) : μ {s | cost m s = ∞} = 0 := by
  rw [show {s | cost m s = ∞} = pendingForever m from Set.ext (cost_eq_top_iff m)]
  exact measure_pendingForever fair hm

theorem measure_cost_zero {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) :
    μ {s | cost m s = 0} = if m = 1 then 1 else 0 := by
  letI := fair.isProbabilityMeasure
  by_cases h : m = 1
  · subst m; simp [cost_singleton]
  · have no : {s | cost m s = 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      have p : s ∈ pendingAt m 0 := by simp [pendingAt,stateAt,transcript,initial,replayFrom,h,isPending]
      have pos := (lt_cost_iff_pending m 0 s).2 p
      change cost m s = 0 at hs
      simp [hs] at pos
    simp [no,h]

private theorem first_succ_event (m b : Nat) :
    {s | cost m s = ((b+1 : Nat) : ℝ≥0∞)} = pendingAt m b \ pendingAt m (b+1) := by
  classical
  ext s
  change cost m s = ((b+1 : Nat) : ℝ≥0∞) ↔ s ∈ pendingAt m b ∧ s ∉ pendingAt m (b+1)
  rw [← lt_cost_iff_pending, ← lt_cost_iff_pending]
  by_cases h : ∃ k, wins m k s
  · rw [cost,dif_pos h]
    simp only [Nat.cast_inj, Nat.cast_lt]
    omega
  · rw [cost, dif_neg h]
    exact iff_of_false (ENNReal.natCast_ne_top _).symm (fun hp => hp.2 (ENNReal.natCast_lt_top _))

private theorem rescale (r b : Nat) :
    (r : ℝ≥0∞) * ((2 : ℝ≥0∞)^b)⁻¹ =
      ((2*r : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞)^(b+1))⁻¹ := by
  rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.inv_pow (n := b), ENNReal.inv_pow (n := b+1),
    pow_succ (2 : ℝ≥0∞)⁻¹]
  calc
    _ = ((r : ℝ≥0∞) * 2⁻¹^b) * (2 * (2 : ℝ≥0∞)⁻¹) := by
      rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
    _ = ((r : ℝ≥0∞) * 2) * (2⁻¹^b * 2⁻¹) := mul_mul_mul_comm ..
    _ = _ := by rw [mul_comm (r : ℝ≥0∞) 2]

/-- Mass first reaching a winner on bit B+1, expressed on the common word budget B+1. -/
theorem measure_cost_succ {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) (b : Nat) :
    μ {s | cost m s = ((b+1 : Nat) : ℝ≥0∞)} =
      ((2 * (2^b % m) - (2^(b+1) % m) : Nat) : ℝ≥0∞) / 2^(b+1) := by
  letI := fair.isProbabilityMeasure
  have sub : pendingAt m (b+1) ⊆ pendingAt m b := by
    intro s hs
    apply (lt_cost_iff_pending m b s).1
    exact lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self b)) ((lt_cost_iff_pending m (b+1) s).2 hs)
  rw [first_succ_event, measure_sdiff sub (pendingAt_mass fair hm (b+1)).1.nullMeasurableSet
    (measure_ne_top μ _), (pendingAt_mass fair hm b).2, (pendingAt_mass fair hm (b+1)).2,
    rescale (2^b%m) b, ENNReal.natCast_sub, div_eq_mul_inv, ENNReal.sub_mul (fun _ _ => by simp)]

/-- At budget `b + 1`, the first winning event has `m` words when the doubled
    residue reaches `m`, and zero words otherwise. -/
theorem measure_cost_succ_branch {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) (b : Nat) :
    μ {s | cost m s = ((b+1 : Nat) : ℝ≥0∞)} =
      if m ≤ 2*(2^b % m) then (m : ℝ≥0∞) / 2^(b+1) else 0 := by
  have hr := Nat.mod_lt (2^b) hm
  have next : (2^(b+1)) % m = (2 * (2^b % m)) % m := by
    rw [pow_succ', Nat.mul_mod 2 (2^b) m, Nat.mul_mod 2 (2^b % m) m, Nat.mod_mod]
  rw [measure_cost_succ fair hm b, next]
  split
  next h =>
    have small : 2 * (2^b % m) - m < m := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt small]
    rw [show 2 * (2^b % m) - (2 * (2^b % m) - m) = m by omega]
  next h =>
    rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h), Nat.sub_self]
    simp

private theorem measurable_pending (m b : Nat) : MeasurableSet (pendingAt m b) := by
  let wordsAt := {xs : List Bool // xs.length = b ∧ isPending (replayFrom m (initial m) xs) = true}
  have eq : pendingAt m b = ⋃ x : wordsAt, cylinder x.val := by
    ext s
    constructor
    · intro hs
      exact mem_iUnion.mpr ⟨⟨transcript s b, transcript_length s b, hs⟩, by simp [cylinder]⟩
    · intro hs
      obtain ⟨x,hx⟩ := mem_iUnion.mp hs
      change transcript s x.val.length = x.val at hx
      rw [x.property.1] at hx
      change isPending (replayFrom m (initial m) (transcript s b)) = true
      rw [hx]
      exact x.property.2
  rw [eq]
  exact MeasurableSet.iUnion (fun x => measurableSet_cylinder x.val)

/-- One bit is consumed after each still-pending prefix, including the empty prefix
    of a nonsingleton draw. This equality also holds on streams of infinite cost. -/
theorem cost_eq_tsum_pending (m : Nat) (s : BitStream) :
    cost m s = ∑' b : Nat, (pendingAt m b).indicator (1 : BitStream → ℝ≥0∞) s := by
  classical
  by_cases h : ∃ b, wins m b s
  · let n := Nat.find h
    have hc : cost m s = (n : ℝ≥0∞) := by simp [cost,h,n]
    have hp (b : Nat) : s ∈ pendingAt m b ↔ b < n := by rw [← lt_cost_iff_pending, hc, Nat.cast_lt]
    rw [hc, tsum_eq_sum (s := Finset.range n) (fun b hb =>
      indicator_of_notMem (fun hs => hb (Finset.mem_range.mpr ((hp b).1 hs))) _)]
    have filter : (Finset.range n).filter (fun x => x < n) = Finset.range n := by ext x; simp
    simp [Set.indicator_apply,hp,filter]
  · have hc : cost m s = ∞ := by simp [cost,h]
    have hp (b : Nat) : s ∈ pendingAt m b := (lt_cost_iff_pending m b s).1 (hc ▸ ENNReal.natCast_lt_top b)
    simp only [hc, indicator_of_mem (hp _), Pi.one_apply, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

theorem measurable_cost (m : Nat) : Measurable (cost m) := by
  rw [show cost m = fun s => ∑' b : Nat, (pendingAt m b).indicator (1 : BitStream → ℝ≥0∞) s from
    funext (cost_eq_tsum_pending m)]
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup (fun F => F.measurable_fun_sum (fun b _ => measurable_one.indicator (measurable_pending m b)))

/-- Nonnegative Lebesgue expectation of the actual consumed bit count. -/
theorem lintegral_cost {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) :
    ∫⁻ s, cost m s ∂μ = ∑' b : Nat, ((2^b % m : Nat) : ℝ≥0∞) / 2^b := by
  simp only [cost_eq_tsum_pending]
  rw [lintegral_tsum (fun b => (measurable_one.indicator (measurable_pending m b)).aemeasurable)]
  exact tsum_congr (fun b => (lintegral_indicator_one (measurable_pending m b)).trans (pendingAt_mass fair hm b).2)

/-- The geometric envelope of the exact tail series gives a finite expected cost. -/
theorem lintegral_cost_le {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) :
    ∫⁻ s, cost m s ∂μ ≤ ((m-1 : Nat) : ℝ≥0∞) * 2 := by
  rw [lintegral_cost fair hm]
  calc
    _ ≤ ∑' b : Nat, ((m-1 : Nat) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹^b := by
      apply ENNReal.tsum_le_tsum
      intro b
      rw [div_eq_mul_inv, ENNReal.inv_pow]
      exact mul_le_mul_left (Nat.cast_le.mpr (Nat.le_pred_of_lt (Nat.mod_lt _ hm))) _
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]

theorem lintegral_cost_lt_top {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) : ∫⁻ s, cost m s ∂μ < ∞ :=
  (lintegral_cost_le fair hm).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofNat_lt_top)

/-- info: 'Ethos.Verification.SortitionCost.cost_eq_consumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cost_eq_consumed
/-- info: 'Ethos.Verification.SortitionCost.lt_cost_iff_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lt_cost_iff_pending
/-- info: 'Ethos.Verification.SortitionCost.cost_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cost_eq_top_iff
/-- info: 'Ethos.Verification.SortitionCost.cost_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cost_singleton
/-- info: 'Ethos.Verification.SortitionCost.measure_cost_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_cost_gt
/-- info: 'Ethos.Verification.SortitionCost.measure_cost_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_cost_top
/-- info: 'Ethos.Verification.SortitionCost.measure_cost_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_cost_zero
/-- info: 'Ethos.Verification.SortitionCost.measure_cost_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_cost_succ
/-- info: 'Ethos.Verification.SortitionCost.measure_cost_succ_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measure_cost_succ_branch
/-- info: 'Ethos.Verification.SortitionCost.cost_eq_tsum_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cost_eq_tsum_pending
/-- info: 'Ethos.Verification.SortitionCost.measurable_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms measurable_cost
/-- info: 'Ethos.Verification.SortitionCost.lintegral_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lintegral_cost
/-- info: 'Ethos.Verification.SortitionCost.lintegral_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lintegral_cost_le
/-- info: 'Ethos.Verification.SortitionCost.lintegral_cost_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lintegral_cost_lt_top

end Ethos.Verification.SortitionCost
