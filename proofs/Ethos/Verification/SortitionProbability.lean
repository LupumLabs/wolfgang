import Ethos.Verification.SortitionCounts
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Probability of replay on one infinite chronological bit stream for a fixed draw.
The law must hold conditional on the precommitted draw and ordered eligible roster.
Its entropy premise gives the mass of each finite word, including its unread suffix
when an earlier prefix has won. The empty cylinder supplies normalization.

A pending attempt must continue on successive portions of the same stream for as
long as it needs bits. Interpreting these probabilities for reported attempts also
requires outcome-independent accounting that includes pending attempts. Stream
generation, operational progress, and publication are external assumptions.
-/
namespace Ethos.Verification.SortitionProbability

open Ethos.Verification.SortitionCounts Ethos.Verification.SortitionReplay
open MeasureTheory Filter Set
open scoped ENNReal Topology

abbrev BitStream := Nat → Bool

/-- A budget starts at coordinate zero and reads in chronological order. -/
def transcript (s : BitStream) (b : Nat) : List Bool := (List.range b).map s

@[simp] theorem transcript_length (s : BitStream) (b : Nat) : (transcript s b).length = b := by
  simp [transcript]

private theorem transcript_succ (s : BitStream) (b : Nat) :
    transcript s (b+1) = transcript s b ++ [s b] := by
  simp [transcript, List.range_succ]

def cylinder (xs : List Bool) : Set BitStream := {s | transcript s xs.length = xs}

/-- Exact word weights under the conditional stream law for one committed draw. -/
def FairCylinders (μ : Measure BitStream) : Prop :=
  ∀ xs, μ (cylinder xs) = ((2 : ℝ≥0∞)^xs.length)⁻¹

theorem measurableSet_cylinder (xs : List Bool) : MeasurableSet (cylinder xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [cylinder, transcript]
  | append_singleton xs bit ih =>
    have split : cylinder (xs ++ [bit]) = cylinder xs ∩ {s | s xs.length = bit} := by
      ext s
      change transcript s (xs ++ [bit]).length = xs ++ [bit] ↔
        transcript s xs.length = xs ∧ s xs.length = bit
      rw [List.length_append, List.length_singleton, transcript_succ]
      constructor
      · intro h
        obtain ⟨hp, hb⟩ := List.append_inj h (transcript_length s xs.length)
        exact ⟨hp, by simpa using hb⟩
      · rintro ⟨hp, hb⟩
        rw [hp, hb]
    rw [split]
    exact ih.inter ((measurableSet_singleton bit).preimage
      (measurable_pi_apply (X := fun _ : Nat => Bool) xs.length))

theorem FairCylinders.isProbabilityMeasure {μ : Measure BitStream} (h : FairCylinders μ) :
    IsProbabilityMeasure μ := by
  constructor
  simpa [cylinder, transcript] using h []

/-- The actual decoder applied to a whole fixed-budget transcript. -/
def stateAt (m b : Nat) (s : BitStream) : State := replayFrom m (initial m) (transcript s b)

def wonBy (m i b : Nat) : Set BitStream := {s | stateAt m b s = .won i}

def pendingAt (m b : Nat) : Set BitStream := {s | isPending (stateAt m b s) = true}

def eventualWinner (m i : Nat) : Set BitStream := ⋃ b, wonBy m i b

def pendingForever (m : Nat) : Set BitStream := ⋂ b, pendingAt m b

/-- A duplicate-free list of words of the same length indexes disjoint cylinders. -/
private theorem wordSet_mass {μ : Measure BitStream} (fair : FairCylinders μ) (b : Nat)
    (l : List (List Bool)) (nodup : l.Nodup) (lengths : ∀ x ∈ l, x.length = b) :
    MeasurableSet {s | transcript s b ∈ l} ∧
    μ {s | transcript s b ∈ l} = (l.length : ℝ≥0∞) * ((2 : ℝ≥0∞)^b)⁻¹ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp nodup
    have hx := lengths x (by simp)
    obtain ⟨ml, mass⟩ := ih unique (fun y hy => lengths y (by simp [hy]))
    have split : {s | transcript s b ∈ x::l} = cylinder x ∪ {s | transcript s b ∈ l} := by
      ext s
      simp [cylinder,hx]
    have disj : Disjoint (cylinder x) {s | transcript s b ∈ l} := by
      apply Set.disjoint_left.mpr
      intro s hs ht
      change transcript s x.length = x at hs
      change transcript s b ∈ l at ht
      exact fresh (hs ▸ (hx ▸ ht))
    rw [split]
    refine ⟨(measurableSet_cylinder x).union ml, ?_⟩
    rw [measure_union disj ml, fair x, hx, mass]
    simp [add_mul,add_comm]

/-- Any Boolean observation of a prefix gets exactly its number of words times one word's mass. -/
private theorem observation_mass {μ : Measure BitStream} (fair : FairCylinders μ)
    (b : Nat) (p : List Bool → Bool) :
    MeasurableSet {s | p (transcript s b) = true} ∧
    μ {s | p (transcript s b) = true} =
      ((words b).countP p : ℝ≥0∞) * ((2 : ℝ≥0∞)^b)⁻¹ := by
  let l := (words b).filter p
  have set_eq : {s | p (transcript s b) = true} = {s | transcript s b ∈ l} := by
    ext s
    have hword := (mem_words b (transcript s b)).mpr (transcript_length s b)
    simp [l,hword]
  rw [set_eq, List.countP_eq_length_filter]
  exact wordSet_mass fair b l ((words_nodup b).filter p)
    (fun x hx => (mem_words b x).mp (List.mem_filter.mp hx).1)

theorem wonBy_mass {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) (i b : Nat) :
    MeasurableSet (wonBy m i b) ∧ μ (wonBy m i b) =
      ((if i < m then 2^b/m else 0 : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞)^b)⁻¹ := by
  have h := observation_mass fair b (fun xs => replayFrom m (initial m) xs == .won i)
  have count := winner_count hm b i
  rw [List.count_eq_countP, outcomes, List.countP_map] at count
  rw [← count]
  simpa only [wonBy, stateAt, beq_iff_eq, Function.comp_def] using h

theorem pendingAt_mass {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) (b : Nat) :
    MeasurableSet (pendingAt m b) ∧ μ (pendingAt m b) =
      ((2^b % m : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞)^b)⁻¹ := by
  have h := observation_mass fair b (fun xs => isPending (replayFrom m (initial m) xs))
  have count := pending_count hm b
  rw [outcomes, List.countP_map] at count
  change (words b).countP (fun xs => isPending (replayFrom m (initial m) xs)) = _ at count
  rw [← count]
  exact h

/-- Once a prefix wins, every longer prefix on that stream names the same index. -/
theorem wonBy_monotone (m i : Nat) : Monotone (wonBy m i) := by
  apply monotone_nat_of_le_succ
  intro b s h
  change replayFrom m (initial m) (transcript s (b+1)) = .won i
  rw [transcript_succ]
  exact (winner_suffix h [s b]).1

private theorem pending_tendsto_zero {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) : Tendsto (fun b => μ (pendingAt m b)) atTop (𝓝 0) := by
  have geom := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)
  have upper : Tendsto (fun b : Nat => (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ b) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul geom
      (a := (m : ℝ≥0∞)) (Or.inr (by simp))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
  · exact fun _ => bot_le
  · intro b
    change μ (pendingAt m b) ≤ (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ b
    rw [(pendingAt_mass fair hm b).2, ENNReal.inv_pow]
    exact mul_le_mul_left (Nat.cast_le.mpr (Nat.mod_lt _ hm).le) _

/-- The residual count is bounded by the roster size while each word's mass vanishes. -/
theorem measure_pendingForever {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) : μ (pendingForever m) = 0 := by
  apply le_antisymm _ bot_le
  exact ge_of_tendsto' (pending_tendsto_zero fair hm)
    (fun b => measure_mono (iInter_subset (pendingAt m) b))

theorem measurableSet_pendingForever {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) : MeasurableSet (pendingForever m) :=
  MeasurableSet.iInter (fun b => (pendingAt_mass fair hm b).1)

/-- Almost every stream reaches a finite winning prefix at an eligible index. -/
theorem ae_terminates {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) : ∀ᵐ s ∂μ, ∃ (b : Nat) (i : Fin m), stateAt m b s = .won i.val := by
  rw [ae_iff]
  apply measure_mono_null _ (measure_pendingForever fair hm)
  intro s never
  apply mem_iInter.mpr
  intro b
  change isPending (stateAt m b s) = true
  cases hstate : stateAt m b s with
  | pending => rfl
  | won i =>
    have valid : Valid m (stateAt m b s) := replay_valid (initial_valid hm) _
    rw [hstate] at valid
    exact False.elim (never ⟨b,⟨i,valid⟩,hstate⟩)

private theorem finite_balance {μ : Measure BitStream} (fair : FairCylinders μ)
    {m i : Nat} (hm : 0 < m) (hi : i < m) (b : Nat) :
    (m : ℝ≥0∞) * μ (wonBy m i b) + μ (pendingAt m b) = 1 := by
  rw [(wonBy_mass fair hm i b).2, if_pos hi, (pendingAt_mass fair hm b).2,
    ← mul_assoc, ← Nat.cast_mul, ← add_mul, ← Nat.cast_add, Nat.div_add_mod,
    Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

theorem measurableSet_eventualWinner {μ : Measure BitStream} (fair : FairCylinders μ)
    {m : Nat} (hm : 0 < m) (i : Nat) : MeasurableSet (eventualWinner m i) :=
  MeasurableSet.iUnion (fun b => (wonBy_mass fair hm i b).1)

/-- A particular eligible index wins eventually with probability exactly one over
    the roster size. The union is over budgets on one stream. -/
theorem measure_eventualWinner {μ : Measure BitStream} (fair : FairCylinders μ)
    {m i : Nat} (hm : 0 < m) (hi : i < m) : μ (eventualWinner m i) = (m : ℝ≥0∞)⁻¹ := by
  have win : Tendsto (fun b => μ (wonBy m i b)) atTop (𝓝 (μ (eventualWinner m i))) :=
    tendsto_measure_iUnion_atTop (wonBy_monotone m i)
  have balance : Tendsto (fun b => (m : ℝ≥0∞) * μ (wonBy m i b) + μ (pendingAt m b))
      atTop (𝓝 ((m : ℝ≥0∞) * μ (eventualWinner m i) + 0)) :=
    (ENNReal.Tendsto.const_mul win (Or.inr (by simp))).add (pending_tendsto_zero fair hm)
  have one : Tendsto (fun b => (m : ℝ≥0∞) * μ (wonBy m i b) + μ (pendingAt m b))
      atTop (𝓝 1) := by
    simp only [finite_balance fair hm hi]
    exact tendsto_const_nhds
  apply ENNReal.eq_inv_of_mul_eq_one_left
  simpa only [add_zero, mul_comm] using tendsto_nhds_unique balance one

/-- No stream reaches an out-of-range index, including on a null set. -/
theorem eventualWinner_out_of_range {m i : Nat} (hm : 0 < m) (hi : m ≤ i) :
    eventualWinner m i = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨b, hwon⟩ := mem_iUnion.mp hs
  change stateAt m b s = .won i at hwon
  have valid : Valid m (stateAt m b s) := replay_valid (initial_valid hm) _
  rw [hwon] at valid
  exact (Nat.not_lt.mpr hi) valid

/-- The eventual law for a specified registered identity through the actual checkpoint reader. -/
theorem measure_registered_winner {δ : Type u} {α : Type v} {μ : Measure BitStream}
    (fair : FairCylinders μ) (d : Draw δ α) (i : Fin d.roster.length) :
    μ {s | ∃ b, ((Checkpoint.start d).resume (transcript s b)).winner? = some d.roster[i]} =
      (d.roster.length : ℝ≥0∞)⁻¹ := by
  have eq : {s | ∃ b, ((Checkpoint.start d).resume (transcript s b)).winner? = some d.roster[i]} =
      eventualWinner d.roster.length i.val := by
    ext s
    simp only [mem_setOf_eq, eventualWinner, mem_iUnion, wonBy, stateAt, registered_winner_iff]
  rw [eq]
  exact measure_eventualWinner fair d.nonempty i.isLt

/-- info: 'Ethos.Verification.SortitionProbability.measurableSet_cylinder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measurableSet_cylinder
/-- info: 'Ethos.Verification.SortitionProbability.FairCylinders.isProbabilityMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FairCylinders.isProbabilityMeasure
/-- info: 'Ethos.Verification.SortitionProbability.wonBy_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wonBy_mass
/-- info: 'Ethos.Verification.SortitionProbability.pendingAt_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pendingAt_mass
/-- info: 'Ethos.Verification.SortitionProbability.wonBy_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wonBy_monotone
/-- info: 'Ethos.Verification.SortitionProbability.measure_pendingForever' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measure_pendingForever
/-- info: 'Ethos.Verification.SortitionProbability.measurableSet_pendingForever' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measurableSet_pendingForever
/-- info: 'Ethos.Verification.SortitionProbability.ae_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ae_terminates
/-- info: 'Ethos.Verification.SortitionProbability.measurableSet_eventualWinner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measurableSet_eventualWinner
/-- info: 'Ethos.Verification.SortitionProbability.measure_eventualWinner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measure_eventualWinner
/-- info: 'Ethos.Verification.SortitionProbability.eventualWinner_out_of_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eventualWinner_out_of_range
/-- info: 'Ethos.Verification.SortitionProbability.measure_registered_winner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms measure_registered_winner

end Ethos.Verification.SortitionProbability
