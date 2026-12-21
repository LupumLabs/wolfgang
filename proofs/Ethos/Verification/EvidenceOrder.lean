import Ethos.Verification.Tally

open Aeneas Aeneas.Std Result WP

namespace Ethos.Verification.Ratification

noncomputable section
open Classical

theorem key_set_extensional (catalogue : Catalogue) (rule : Rule) (proposal : Proposal)
    (left right : Slice Evidence)
    (leftIssued : IssuedAt catalogue proposal left.val)
    (rightIssued : IssuedAt catalogue proposal right.val)
    (same : selectedKeys catalogue proposal left.val = selectedKeys catalogue proposal right.val) :
    ratify sliceInput rule catalogue proposal left = ratify sliceInput rule catalogue proposal right := by
  obtain ⟨leftResult, leftRun, leftTally⟩ := spec_imp_exists (slice_tally catalogue rule proposal left leftIssued)
  obtain ⟨rightResult, rightRun, rightTally⟩ := spec_imp_exists (slice_tally catalogue rule proposal right rightIssued)
  have equal := tally_unique catalogue rule (selectedKeys catalogue proposal left.val)
    proposal leftResult rightResult leftTally (by rw [same]; exact rightTally)
  rw [leftRun, rightRun, equal]

theorem permutation_invariant (catalogue : Catalogue) (rule : Rule) (proposal : Proposal)
    (left right : Slice Evidence) (issued : IssuedAt catalogue proposal left.val)
    (permuted : left.val.Perm right.val) :
    ratify sliceInput rule catalogue proposal left = ratify sliceInput rule catalogue proposal right := by
  apply key_set_extensional catalogue rule proposal left right issued
  · intro evidence member chosen
    exact issued evidence (permuted.mem_iff.mpr member) chosen
  · unfold selectedKeys partyKeys selected
    exact List.toFinset_eq_of_perm _ _ ((permuted.filter _).map _)

theorem replay_invariant (catalogue : Catalogue) (rule : Rule) (proposal : Proposal)
    (original replayed : Slice Evidence) (issued : IssuedAt catalogue proposal original.val)
    (replay : replayed.val = original.val ++ original.val) :
    ratify sliceInput rule catalogue proposal replayed = ratify sliceInput rule catalogue proposal original := by
  symm
  apply key_set_extensional catalogue rule proposal original replayed issued
  · intro evidence member chosen
    simp only [replay, List.mem_append, or_self] at member
    exact issued evidence member chosen
  · simp [selectedKeys, partyKeys, selected, replay, List.filter_append, List.map_append, List.toFinset_append]

theorem tally_monotone (catalogue : Catalogue) (rule : Rule) (proposal : Proposal)
    (before after : Finset Key) (growth : before ⊆ after) (left right : Verdict)
    (leftTally : Tallies catalogue rule before proposal left)
    (rightTally : Tallies catalogue rule after proposal right) :
    left.«σοφοί».val ≤ right.«σοφοί».val ∧
      left.«πολλοί».val ≤ right.«πολλοί».val ∧
      left.«βάρος».val ≤ right.«βάρος».val ∧
      (left.«κυρία» = true → right.«κυρία» = true) := by
  have wiseGrowth : before.sum (wiseUnit catalogue) ≤ after.sum (wiseUnit catalogue) :=
    Finset.sum_le_sum_of_subset_of_nonneg growth (by intros; omega)
  have manyGrowth : before.sum (manyUnit catalogue) ≤ after.sum (manyUnit catalogue) :=
    Finset.sum_le_sum_of_subset_of_nonneg growth (by intros; omega)
  have weightGrowth : before.sum (weightUnit catalogue rule) ≤ after.sum (weightUnit catalogue rule) :=
    Finset.sum_le_sum_of_subset_of_nonneg growth (by intros; omega)
  have cappedGrowth : min U32.max (before.sum (weightUnit catalogue rule)) ≤
      min U32.max (after.sum (weightUnit catalogue rule)) := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [leftTally.wise, rightTally.wise] using wiseGrowth
  · simpa only [leftTally.many, rightTally.many] using manyGrowth
  · simpa only [leftTally.weight, rightTally.weight] using cappedGrowth
  · intro accepted
    obtain ⟨weight, wise⟩ := leftTally.accepted.mp accepted
    exact rightTally.accepted.mpr ⟨weight.trans cappedGrowth, wise.trans wiseGrowth⟩

theorem slice_monotone (catalogue : Catalogue) (rule : Rule) (proposal : Proposal)
    (left right : Slice Evidence)
    (leftIssued : IssuedAt catalogue proposal left.val)
    (rightIssued : IssuedAt catalogue proposal right.val)
    (growth : selectedKeys catalogue proposal left.val ⊆ selectedKeys catalogue proposal right.val) :
    (do let before ← ratify sliceInput rule catalogue proposal left
        let after ← ratify sliceInput rule catalogue proposal right
        ok (before, after)) ⦃ before after =>
          before.«σοφοί».val ≤ after.«σοφοί».val ∧
            before.«πολλοί».val ≤ after.«πολλοί».val ∧
            before.«βάρος».val ≤ after.«βάρος».val ∧
            (before.«κυρία» = true → after.«κυρία» = true) ⦄ := by
  obtain ⟨before, leftRun, leftTally⟩ := spec_imp_exists (slice_tally catalogue rule proposal left leftIssued)
  obtain ⟨after, rightRun, rightTally⟩ := spec_imp_exists (slice_tally catalogue rule proposal right rightIssued)
  rw [leftRun, bind_tc_ok, rightRun, bind_tc_ok]
  simpa only [spec_ok, uncurry'_pair] using tally_monotone catalogue rule proposal _ _ growth before after leftTally rightTally

end

/-- info: 'Ethos.Verification.Ratification.key_set_extensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms key_set_extensional

/-- info: 'Ethos.Verification.Ratification.permutation_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permutation_invariant

/-- info: 'Ethos.Verification.Ratification.replay_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_invariant

/-- info: 'Ethos.Verification.Ratification.tally_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_monotone

/-- info: 'Ethos.Verification.Ratification.slice_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_monotone

end Ethos.Verification.Ratification
