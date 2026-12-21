import Ethos.Verification.AssemblyScope

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Gate Ethos.Verification.Ratification

namespace Ethos.Verification.Release

noncomputable section
open Classical

-- R-7, R-26· τὰ τοῦ προκειμένου κανόνος μέτρα, οὐ κρίσις ἀρετῆς.
def ThresholdsMet (state : Progress) (catalogue : Catalogue) (rule : Rule) (proposal : Proposal) : Prop :=
  rule.«κατώφλιον».val ≤ min U32.max
    ((selectedKeys catalogue proposal (ballotsAt state (catalogue, proposal))).sum (weightUnit catalogue rule)) ∧
  rule.«ἐλάχιστοι_σοφοί».val ≤
    (selectedKeys catalogue proposal (ballotsAt state (catalogue, proposal))).sum (wiseUnit catalogue)

theorem admitted_proposal (state : Progress) (catalogue : Catalogue) (rule : Rule)
    (proposal : Proposal) (station : U32) (valid : GateInvariant state)
    (ready : sourceDeliverable state station (.«Πρότασις» catalogue proposal rule) = ok true) :
    (catalogue, proposal) ∉ state.«ἐπιτετελεσμέναι».val ∧ ThresholdsMet state catalogue rule proposal := by
  have fresh : (catalogue, proposal) ∉ state.«ἐπιτετελεσμέναι».val := by
    intro completed
    have excluded := completed_not_deliverable state (catalogue, proposal) rule station completed
    rw [ready] at excluded
    cases excluded
  have thresholds := proposal_deliverable state (catalogue, proposal) rule station fresh
    (queried_issued state (catalogue, proposal) valid)
  rw [ready] at thresholds
  exact ⟨fresh, thresholds.mp rfl⟩

theorem thresholds_grow (before after : Progress) (catalogue : Catalogue) (rule : Rule)
    (proposal : Proposal) (beforeValid : GateInvariant before) (afterValid : GateInvariant after)
    (growth : InformationLE before after) (met : ThresholdsMet before catalogue rule proposal) :
    ThresholdsMet after catalogue rule proposal := by
  have keys := selected_keys_growth catalogue proposal _ _
    (queried_growth before after beforeValid.contexts afterValid.contexts growth (catalogue, proposal))
  have wiseGrowth : (selectedKeys catalogue proposal (ballotsAt before (catalogue, proposal))).sum (wiseUnit catalogue) ≤
      (selectedKeys catalogue proposal (ballotsAt after (catalogue, proposal))).sum (wiseUnit catalogue) :=
    Finset.sum_le_sum_of_subset_of_nonneg keys (by intros; omega)
  have weightGrowth : (selectedKeys catalogue proposal (ballotsAt before (catalogue, proposal))).sum (weightUnit catalogue rule) ≤
      (selectedKeys catalogue proposal (ballotsAt after (catalogue, proposal))).sum (weightUnit catalogue rule) :=
    Finset.sum_le_sum_of_subset_of_nonneg keys (by intros; omega)
  exact ⟨met.1.trans (min_le_min_left _ weightGrowth), met.2.trans wiseGrowth⟩

theorem trace_outcomes (before after : State) (witnesses : List Witness) (catalogue : Catalogue) (rule : Rule)
    (trace : Trace before witnesses after) (valid : GateInvariant before.progress) (issued : PendingIssued before)
    (room : Room before.progress (witnesses.length + 1)) (scope : PendingScope catalogue rule before) :
    ((witnesses.filterMap proposalOf).map Prod.fst).Nodup ∧
      ∀ proposal ∈ witnesses.filterMap proposalOf,
        (catalogue, proposal.1) ∉ before.progress.«ἐπιτετελεσμέναι».val ∧
        (catalogue, proposal.1) ∈ after.progress.«ἐπιτετελεσμέναι».val ∧
        ThresholdsMet after.progress catalogue rule proposal.1 := by
  induction trace with
  | empty state => exact ⟨by simp, by simp⟩
  | @step before middle after witness rest released tail ih =>
    have roomStep : Room before.progress (rest.length + 1 + 1) := by simpa using room
    have step := release_admitted before (rest.length + 1) valid issued roomStep
    rw [released] at step
    obtain ⟨middleValid, middleIssued, middleRoom, effect⟩ := step
    obtain ⟨middleScope, witnessScope⟩ := release_scope before middle witness catalogue rule scope effect
    obtain ⟨tailUnique, tailOutcomes⟩ := ih middleValid middleIssued middleRoom middleScope
    have tailEffect := trace_preserves middle after rest tail 1 middleValid middleIssued middleRoom
    have firstGrowth := effect_grows before.progress middle.progress witness.event.deps effect.information
    have later : ∀ proposal ∈ rest.filterMap proposalOf,
        (catalogue, proposal.1) ∉ before.progress.«ἐπιτετελεσμέναι».val ∧
        (catalogue, proposal.1) ∈ after.progress.«ἐπιτετελεσμέναι».val ∧
        ThresholdsMet after.progress catalogue rule proposal.1 := by
      intro proposal member
      obtain ⟨fresh, completed, met⟩ := tailOutcomes proposal member
      exact ⟨fun old => fresh (firstGrowth.1 _ old), completed, met⟩
    cases kind : witness.event.deps with
    | «Ἔνδοξον» evidence =>
      simpa only [List.filterMap_cons, proposalOf, kind, List.map_cons] using And.intro tailUnique later
    | «Πρότασις» selected proposal chosenRule =>
      have same : selected = catalogue ∧ chosenRule = rule := by
        simpa only [ProposalScope, kind] using witnessScope
      obtain ⟨catalogueEq, ruleEq⟩ := same
      subst selected chosenRule
      have ready : sourceDeliverable before.progress (stationOf witness.event.stamp)
          (.«Πρότασις» catalogue proposal rule) = ok true := by
        simpa only [Admitted, kind] using effect.admitted
      obtain ⟨fresh, met⟩ := admitted_proposal _ _ _ _ _ valid ready
      have completed : (catalogue, proposal) ∈ middle.progress.«ἐπιτετελεσμέναι».val := by
        have stale := advanced_stale before.progress middle.progress witness.event.deps middleValid effect.information
        simpa only [kind, Stale] using stale
      have absent : proposal ∉ (rest.filterMap proposalOf).map Prod.fst := by
        intro member
        obtain ⟨timed, member, same⟩ := List.mem_map.mp member
        have fresh := (tailOutcomes timed member).1
        exact fresh (same ▸ completed)
      have unique : (proposal :: (rest.filterMap proposalOf).map Prod.fst).Nodup :=
        List.nodup_cons.mpr ⟨absent, tailUnique⟩
      have finalThresholds := thresholds_grow before.progress after.progress catalogue rule proposal
        valid tailEffect.valid (information_trans _ _ _ firstGrowth tailEffect.growth) met
      simp only [List.filterMap_cons, proposalOf, kind, List.map_cons]
      refine ⟨unique, ?_⟩
      intro timed member
      rcases List.mem_cons.mp member with rfl | laterMember
      · exact ⟨fresh, tailEffect.growth.1 _ completed, finalThresholds⟩
      · exact later timed laterMember

private theorem tallied_seals (assembly : Assembly) (proposals : List TimedProposal) (rows : List TalliedProposal)
    (tallied : List.Forall₂ (TalliedAt assembly) proposals rows) : rows.map Prod.fst = proposals.map Prod.fst := by
  induction tallied with
  | nil => rfl
  | cons paired rest ih => simp only [List.map_cons, paired.1, ih]

private theorem paired_row (assembly : Assembly) (proposals : List TimedProposal) (rows : List TalliedProposal)
    (tallied : List.Forall₂ (TalliedAt assembly) proposals rows) (row : TalliedProposal) (member : row ∈ rows) :
    ∃ proposal ∈ proposals, TalliedAt assembly proposal row := by
  induction tallied with
  | nil => simp at member
  | @cons proposal first proposals rows paired rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨proposal, by simp, paired⟩
    · obtain ⟨proposal, present, paired⟩ := ih later
      exact ⟨proposal, List.mem_cons_of_mem _ present, paired⟩

theorem bulk_outcomes (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1))
    (scope : PendingScope assembly.«κατάλογος» assembly.«κανών» assembly.«ὑποδοχή») :
    sourceBulk assembly ⦃ rows next =>
      (rows.val.map Prod.fst).Nodup ∧ ∀ row ∈ rows.val,
        (assembly.«κατάλογος», row.1) ∉ assembly.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val ∧
        (next.«κατάλογος», row.1) ∈ next.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val ∧
        row.2.2.«κυρία» = true ⦄ := by
  apply spec_mono (bulk_final assembly valid issued room)
  rintro ⟨rows, next⟩ ⟨catalogue, rule, witnesses, trace, _, effect, tallied, _⟩
  obtain ⟨unique, outcomes⟩ := trace_outcomes _ _ witnesses _ _ trace valid issued
    (room_mono _ _ _ (by have := effect.length; omega) room) scope
  refine ⟨?_, ?_⟩
  · rw [tallied_seals next _ _ tallied]
    exact unique
  · intro row member
    obtain ⟨proposal, member, sealEq, _, tally⟩ := paired_row next _ _ tallied row member
    obtain ⟨fresh, completed, met⟩ := outcomes proposal member
    refine ⟨by simpa only [sealEq] using fresh, by simpa only [catalogue, sealEq] using completed, ?_⟩
    apply tally.accepted.mpr
    simpa only [ThresholdsMet, catalogue, rule] using met

theorem bulk_thresholds (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1))
    (scope : PendingScope assembly.«κατάλογος» assembly.«κανών» assembly.«ὑποδοχή») :
    sourceBulk assembly ⦃ rows next =>
      (rows.val.map Prod.fst).Nodup ∧ ∀ proposal ∈ rows.val.map Prod.fst,
        (assembly.«κατάλογος», proposal) ∉ assembly.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val ∧
        (next.«κατάλογος», proposal) ∈ next.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val ∧
        ThresholdsMet next.«ὑποδοχή».progress next.«κατάλογος» next.«κανών» proposal ⦄ := by
  apply spec_mono (bulk_final assembly valid issued room)
  rintro ⟨rows, next⟩ ⟨catalogue, rule, witnesses, trace, _, effect, tallied, _⟩
  obtain ⟨unique, outcomes⟩ := trace_outcomes _ _ witnesses _ _ trace valid issued
    (room_mono _ _ _ (by have := effect.length; omega) room) scope
  refine ⟨?_, ?_⟩
  · rw [tallied_seals next _ _ tallied]
    exact unique
  · intro proposal member
    rw [tallied_seals next _ _ tallied] at member
    obtain ⟨timed, timedMember, rfl⟩ := List.mem_map.mp member
    simpa only [catalogue, rule] using outcomes timed timedMember

theorem bulk_returned_replay (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1))
    (scope : PendingScope assembly.«κατάλογος» assembly.«κανών» assembly.«ὑποδοχή») :
    sourceBulk assembly ⦃ rows next => ∀ row ∈ rows.val, ∀ stamp,
      sourceProposalIntake next stamp row.1 = ok next ⦄ := by
  apply spec_mono (bulk_outcomes assembly valid issued room scope)
  rintro ⟨rows, next⟩ ⟨_, outcomes⟩ row member stamp
  exact proposal_replay_noop next stamp row.1 (outcomes row member).2.1

end

/-- info: 'Ethos.Verification.Release.admitted_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitted_proposal

/-- info: 'Ethos.Verification.Release.thresholds_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms thresholds_grow

/-- info: 'Ethos.Verification.Release.trace_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trace_outcomes

/-- info: 'Ethos.Verification.Release.bulk_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bulk_outcomes

/-- info: 'Ethos.Verification.Release.bulk_returned_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bulk_returned_replay

/-- info: 'Ethos.Verification.Release.bulk_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bulk_thresholds

end Ethos.Verification.Release
