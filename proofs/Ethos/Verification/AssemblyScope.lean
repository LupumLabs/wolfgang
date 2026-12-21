import Ethos.Verification.AssemblyDrain

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Gate Ethos.Verification.Ratification

namespace Ethos.Verification.Release

abbrev sourceAssemblyNew := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«γένεσις».«Ἐκκλησία».«νέα»
abbrev sourceProposalIntake := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«εἰσφορά».«Ἐκκλησία».«εἰσφέρειν_πρότασιν»

-- R-26· ὁ τῆς ἐκκλησίας κατάλογος καὶ κανὼν μένουσιν.
def ProposalScope (catalogue : Catalogue) (rule : Rule) : Input → Prop
  | .«Ἔνδοξον» _ => True
  | .«Πρότασις» actual _ selected => actual = catalogue ∧ selected = rule

def PendingScope (catalogue : Catalogue) (rule : Rule) (state : State) : Prop :=
  ∀ event ∈ state.pending.val, ProposalScope catalogue rule event.deps

def proposalEvent (assembly : Assembly) (stamp : U128) (proposal : Proposal) : Event :=
  { stamp, deps := .«Πρότασις» assembly.«κατάλογος» proposal assembly.«κανών», payload := () }

theorem assembly_new (catalogue : Catalogue) (rule : Rule) :
    sourceAssemblyNew catalogue rule ⦃ assembly =>
      assembly.«κατάλογος» = catalogue ∧ assembly.«κανών» = rule ∧
      assembly.«ὑποδοχή».pending.val = [] ∧ GateInvariant assembly.«ὑποδοχή».progress ∧
      PendingIssued assembly.«ὑποδοχή» ∧ PendingScope catalogue rule assembly.«ὑποδοχή» ⦄ := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact empty_gate_invariant
  · intro event member
    exact False.elim (List.not_mem_nil member)
  · intro event member
    exact False.elim (List.not_mem_nil member)

noncomputable section
open Classical

theorem proposal_intake_exact (assembly : Assembly) (stamp : U128) (proposal : Proposal) :
    sourceProposalIntake assembly stamp proposal =
      (if (assembly.«κατάλογος», proposal) ∈ assembly.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val
      then ok assembly
      else do
        let pending ← alloc.vec.Vec.push assembly.«ὑποδοχή».pending (proposalEvent assembly stamp proposal)
        ok { assembly with «ὑποδοχή» := { assembly.«ὑποδοχή» with pending } }) := by
  unfold sourceProposalIntake ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«εἰσφορά».«Ἐκκλησία».«εἰσφέρειν_πρότασιν»
  simp only [ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«Κατάλογος».Insts.CoreCloneClone.clone,
    alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok]
  unfold ethos.minerva.metis.ideal.Ideal.insert
  change (do
    let next ← (do
      let stale ← sourceStale assembly.«ὑποδοχή».progress (stationOf stamp)
        (.«Πρότασις» assembly.«κατάλογος» proposal assembly.«κανών»)
      if stale then ok assembly.«ὑποδοχή» else do
        let pending ← alloc.vec.Vec.push assembly.«ὑποδοχή».pending (proposalEvent assembly stamp proposal)
        ok { assembly.«ὑποδοχή» with pending })
    ok { assembly with «ὑποδοχή» := next }) = _
  simp only [stale_exact, Stale, bind_tc_ok, decide_eq_true_eq]
  split
  · rfl
  · cases pushed : alloc.vec.Vec.push assembly.«ὑποδοχή».pending (proposalEvent assembly stamp proposal) <;> rfl

theorem proposal_replay_noop (assembly : Assembly) (stamp : U128) (proposal : Proposal)
    (completed : (assembly.«κατάλογος», proposal) ∈ assembly.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val) :
    sourceProposalIntake assembly stamp proposal = ok assembly := by
  simp only [proposal_intake_exact, completed, if_pos]

theorem proposal_intake_preserves (assembly : Assembly) (stamp : U128) (proposal : Proposal)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (scope : PendingScope assembly.«κατάλογος» assembly.«κανών» assembly.«ὑποδοχή»)
    (capacity : (assembly.«κατάλογος», proposal) ∉ assembly.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val →
      assembly.«ὑποδοχή».pending.val.length < Usize.max) :
    sourceProposalIntake assembly stamp proposal ⦃ next =>
      next.«κατάλογος» = assembly.«κατάλογος» ∧ next.«κανών» = assembly.«κανών» ∧
      next.«ὑποδοχή».progress = assembly.«ὑποδοχή».progress ∧ PendingIssued next.«ὑποδοχή» ∧
      PendingScope next.«κατάλογος» next.«κανών» next.«ὑποδοχή» ∧
      next.«ὑποδοχή».pending.val =
        if (assembly.«κατάλογος», proposal) ∈ assembly.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val
        then assembly.«ὑποδοχή».pending.val
        else assembly.«ὑποδοχή».pending.val ++ [proposalEvent assembly stamp proposal] ⦄ := by
  rw [proposal_intake_exact]
  split
  · exact ⟨rfl, rfl, rfl, issued, scope, rfl⟩
  · rename_i fresh
    apply spec_bind (alloc.vec.Vec.push_spec _ _ (capacity fresh))
    intro pending contents
    refine ⟨rfl, rfl, rfl, ?_, ?_, contents⟩
    · intro event member
      simp only [contents, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact issued event old
      · trivial
    · intro event member
      simp only [contents, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact scope event old
      · exact ⟨rfl, rfl⟩

theorem release_scope (before after : State) (witness : Witness) (catalogue : Catalogue) (rule : Rule)
    (scope : PendingScope catalogue rule before) (effect : ReleaseEffect before after witness) :
    PendingScope catalogue rule after ∧ ProposalScope catalogue rule witness.event.deps := by
  obtain ⟨index, minimum, occurrence, removed⟩ := effect.occurrence
  have bound := minimum.bound
  refine ⟨?_, occurrence ▸ scope _ (List.getElem_mem bound)⟩
  unfold alloc.vec.Vec.swap_remove at removed
  have inBounds : index.val < before.pending.length := by simpa using bound
  simp only [inBounds, dif_pos, ok.injEq, Prod.mk.injEq] at removed
  intro event member
  rw [← removed.2] at member
  have retained := List.mem_of_mem_dropLast member
  rcases List.mem_or_eq_of_mem_set retained with original | rfl
  · exact scope event original
  · exact scope _ (List.getLast_mem _)

theorem trace_scope (before after : State) (witnesses : List Witness) (catalogue : Catalogue) (rule : Rule)
    (trace : Trace before witnesses after) (valid : GateInvariant before.progress) (issued : PendingIssued before)
    (room : Room before.progress (witnesses.length + 1)) (scope : PendingScope catalogue rule before) :
    PendingScope catalogue rule after ∧ ∀ witness ∈ witnesses, ProposalScope catalogue rule witness.event.deps := by
  induction trace with
  | empty state => exact ⟨scope, by simp⟩
  | @step before middle after witness rest released tail ih =>
    have roomStep : Room before.progress (rest.length + 1 + 1) := by simpa using room
    have step := release_admitted before (rest.length + 1) valid issued roomStep
    rw [released] at step
    obtain ⟨middleValid, middleIssued, middleRoom, effect⟩ := step
    obtain ⟨middleScope, witnessScope⟩ := release_scope before middle witness catalogue rule scope effect
    obtain ⟨afterScope, restScope⟩ := ih middleValid middleIssued middleRoom middleScope
    refine ⟨afterScope, ?_⟩
    intro query member
    rcases List.mem_cons.mp member with rfl | later
    · exact witnessScope
    · exact restScope query later

theorem bulk_scope (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1))
    (scope : PendingScope assembly.«κατάλογος» assembly.«κανών» assembly.«ὑποδοχή») :
    sourceBulk assembly ⦃ _ next => PendingScope next.«κατάλογος» next.«κανών» next.«ὑποδοχή» ⦄ := by
  apply spec_mono (bulk_final assembly valid issued room)
  rintro ⟨rows, next⟩ ⟨catalogue, rule, witnesses, trace, _, effect, _⟩
  change PendingScope next.«κατάλογος» next.«κανών» next.«ὑποδοχή»
  rw [catalogue, rule]
  exact (trace_scope _ _ witnesses _ _ trace valid issued
    (room_mono _ _ _ (by have := effect.length; omega) room) scope).1

end

/-- info: 'Ethos.Verification.Release.assembly_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assembly_new

/-- info: 'Ethos.Verification.Release.proposal_intake_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposal_intake_exact

/-- info: 'Ethos.Verification.Release.proposal_replay_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposal_replay_noop

/-- info: 'Ethos.Verification.Release.proposal_intake_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposal_intake_preserves

/-- info: 'Ethos.Verification.Release.release_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms release_scope

/-- info: 'Ethos.Verification.Release.trace_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trace_scope

/-- info: 'Ethos.Verification.Release.bulk_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bulk_scope

end Ethos.Verification.Release
