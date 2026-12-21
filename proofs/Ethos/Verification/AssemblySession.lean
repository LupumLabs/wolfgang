import Ethos.Verification.AssemblyIntake
import Ethos.Verification.AssemblyStream

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Gate Ethos.Verification.Ratification

namespace Ethos.Verification.Release

structure AssemblyInvariant (assembly : Assembly) : Prop where
  valid : GateInvariant assembly.«ὑποδοχή».progress
  issued : PendingIssued assembly.«ὑποδοχή»
  scope : PendingScope assembly.«κατάλογος» assembly.«κανών» assembly.«ὑποδοχή»

noncomputable section
open Classical

-- Πεπέρανται αἱ κλήσεις· οὐδεμία ὑπόθεσις περὶ τῆς τῶν ἀφίξεων τάξεως.
inductive SessionStep : Assembly → List Proposal → Assembly → Prop
  | proposal {before after : Assembly} (stamp : U128) (proposal : Proposal)
      (capacity : (before.«κατάλογος», proposal) ∉ before.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val →
        before.«ὑποδοχή».pending.val.length < Usize.max)
      (run : sourceProposalIntake before stamp proposal = ok after) : SessionStep before [] after
  | classified {before after : Assembly} (stamp : U128) (receipt : Examination.Receipt)
      (checked : ExaminationResult) (result : core.result.Result Unit Examination.Error)
      (capacity : before.«ὑποδοχή».pending.val.length < Usize.max)
      (classified : Examination.sourceIssue before.«κατάλογος» receipt = ok checked)
      (inserted : sourceCheckedIntake before stamp checked = ok (result, after)) : SessionStep before [] after
  | rejected {before after : Assembly} (stamp : U128) (error : Examination.Error)
      (run : sourceCheckedIntake before stamp (.Err error) = ok (.Err error, after)) : SessionStep before [] after
  | stream {before after : Assembly} (result : Option Proposal)
      (room : Room before.«ὑποδοχή».progress (before.«ὑποδοχή».pending.val.length + 1))
      (run : sourcePublic before = ok (result, after)) : SessionStep before result.toList after
  | bulk {before after : Assembly} (rows : alloc.vec.Vec TalliedProposal)
      (room : Room before.«ὑποδοχή».progress (before.«ὑποδοχή».pending.val.length + 1))
      (run : sourceBulk before = ok (rows, after)) : SessionStep before (rows.val.map Prod.fst) after

inductive Session : Assembly → List Proposal → Assembly → Prop
  | empty (assembly : Assembly) : Session assembly [] assembly
  | step {before middle after : Assembly} {first rest : List Proposal}
      (head : SessionStep before first middle) (tail : Session middle rest after) :
      Session before (first ++ rest) after

structure SessionEffect (before after : Assembly) (outputs : List Proposal) : Prop where
  catalogue : after.«κατάλογος» = before.«κατάλογος»
  rule : after.«κανών» = before.«κανών»
  invariant : AssemblyInvariant after
  growth : InformationLE before.«ὑποδοχή».progress after.«ὑποδοχή».progress
  unique : outputs.Nodup
  outcomes : ∀ proposal ∈ outputs,
    (before.«κατάλογος», proposal) ∉ before.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val ∧
    (after.«κατάλογος», proposal) ∈ after.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val ∧
    ThresholdsMet after.«ὑποδοχή».progress after.«κατάλογος» after.«κανών» proposal

theorem assembly_initial_invariant (catalogue : Catalogue) (rule : Rule) :
    sourceAssemblyNew catalogue rule ⦃ assembly => AssemblyInvariant assembly ⦄ := by
  apply spec_mono (assembly_new catalogue rule)
  rintro assembly ⟨sameCatalogue, sameRule, _, valid, issued, scope⟩
  exact ⟨valid, issued, by simpa only [sameCatalogue, sameRule] using scope⟩

private theorem intake_session_effect (before after : Assembly) (valid : AssemblyInvariant before)
    (effect : IntakeEffect before after) : SessionEffect before after [] := by
  exact ⟨effect.catalogue, effect.rule,
    ⟨effect.progress ▸ valid.valid, effect.issued, effect.scope⟩,
    effect.progress ▸ information_refl _, by simp, by simp⟩

theorem session_step_preserves (before after : Assembly) (outputs : List Proposal)
    (step : SessionStep before outputs after) (valid : AssemblyInvariant before) :
    SessionEffect before after outputs := by
  cases step with
  | proposal stamp proposal capacity run =>
    have post := proposal_intake_preserves before stamp proposal valid.issued valid.scope capacity
    rw [run] at post
    obtain ⟨catalogue, rule, progress, issued, scope, _⟩ := post
    exact intake_session_effect before after valid ⟨catalogue, rule, progress, issued, scope⟩
  | classified stamp receipt checked result capacity classified inserted =>
    have post := classified_intake_preserves before stamp receipt valid.issued valid.scope capacity
    rw [classified, bind_tc_ok, inserted] at post
    exact intake_session_effect before after valid post
  | rejected stamp error run =>
    rw [checked_rejection_noop, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact ⟨rfl, rfl, valid, information_refl _, by simp, by simp⟩
  | stream result room run =>
    have post := stream_outcomes before valid.valid valid.issued room valid.scope
    rw [run] at post
    obtain ⟨catalogue, rule, nextValid, issued, scope, growth, unique, outcomes⟩ := post
    exact ⟨catalogue, rule, ⟨nextValid, issued, scope⟩, growth, unique, outcomes⟩
  | bulk rows room run =>
    have post := bulk_final before valid.valid valid.issued room
    rw [run] at post
    obtain ⟨catalogue, rule, witnesses, trace, _, effect, tallied, _⟩ := post
    have scope := bulk_scope before valid.valid valid.issued room valid.scope
    rw [run] at scope
    have outcomes := bulk_thresholds before valid.valid valid.issued room valid.scope
    rw [run] at outcomes
    exact ⟨catalogue, rule, ⟨effect.valid, effect.issued, scope⟩, effect.growth, outcomes.1, outcomes.2⟩

theorem session_effect_trans (before middle after : Assembly) (first rest : List Proposal)
    (left : SessionEffect before middle first) (right : SessionEffect middle after rest) :
    SessionEffect before after (first ++ rest) := by
  refine ⟨right.catalogue.trans left.catalogue, right.rule.trans left.rule, right.invariant,
    information_trans _ _ _ left.growth right.growth, ?_, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨left.unique, right.unique, ?_⟩
    intro proposal firstMember other restMember same
    subst other
    exact (right.outcomes proposal restMember).1 (left.outcomes proposal firstMember).2.1
  · intro proposal member
    rcases List.mem_append.mp member with earlier | later
    · obtain ⟨fresh, completed, met⟩ := left.outcomes proposal earlier
      refine ⟨fresh, ?_, ?_⟩
      · rw [right.catalogue]
        exact right.growth.1 _ completed
      · rw [right.catalogue, right.rule]
        exact thresholds_grow _ _ _ _ _ left.invariant.valid right.invariant.valid right.growth met
    · obtain ⟨fresh, completed, met⟩ := right.outcomes proposal later
      refine ⟨?_, completed, met⟩
      intro old
      apply fresh
      rw [left.catalogue]
      exact left.growth.1 _ old

theorem session_preserves (before after : Assembly) (outputs : List Proposal)
    (session : Session before outputs after) (valid : AssemblyInvariant before) :
    SessionEffect before after outputs := by
  induction session with
  | empty assembly => exact ⟨rfl, rfl, valid, information_refl _, by simp, by simp⟩
  | step head tail ih =>
    have first := session_step_preserves _ _ _ head valid
    exact session_effect_trans _ _ _ _ _ first (ih first.invariant)

theorem session_returned_replay (before after : Assembly) (outputs : List Proposal)
    (session : Session before outputs after) (valid : AssemblyInvariant before) :
    ∀ proposal ∈ outputs, ∀ stamp, sourceProposalIntake after stamp proposal = ok after := by
  intro proposal member stamp
  exact proposal_replay_noop after stamp proposal
    ((session_preserves before after outputs session valid).outcomes proposal member).2.1

theorem constructed_sessions (catalogue : Catalogue) (rule : Rule) :
    sourceAssemblyNew catalogue rule ⦃ initial => ∀ outputs after,
      Session initial outputs after → SessionEffect initial after outputs ⦄ := by
  apply spec_mono (assembly_initial_invariant catalogue rule)
  intro initial valid outputs after session
  exact session_preserves initial after outputs session valid

theorem session_final_tally (before after : Assembly) (outputs : List Proposal)
    (session : Session before outputs after) (valid : AssemblyInvariant before) :
    ∀ proposal ∈ outputs, sourceAssemblyTally after proposal ⦃ verdict => verdict.«κυρία» = true ⦄ := by
  intro proposal member
  have effect := session_preserves before after outputs session valid
  apply spec_mono (assembly_tally after proposal effect.invariant.valid)
  intro verdict tally
  apply tally.accepted.mpr
  exact (effect.outcomes proposal member).2.2

end

/-- info: 'Ethos.Verification.Release.assembly_initial_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assembly_initial_invariant

/-- info: 'Ethos.Verification.Release.session_step_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms session_step_preserves

/-- info: 'Ethos.Verification.Release.session_effect_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms session_effect_trans

/-- info: 'Ethos.Verification.Release.session_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms session_preserves

/-- info: 'Ethos.Verification.Release.session_returned_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms session_returned_replay

/-- info: 'Ethos.Verification.Release.constructed_sessions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructed_sessions

/-- info: 'Ethos.Verification.Release.session_final_tally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms session_final_tally

end Ethos.Verification.Release
