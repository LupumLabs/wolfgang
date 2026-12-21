import Ethos.Verification.GateReleaseTrace

open Aeneas Aeneas.Std Result WP ControlFlow
open Ethos.Verification.Gate
open Ethos.Verification.Ratification

namespace Ethos.Verification.Release

abbrev Assembly := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«Ἐκκλησία»
abbrev sourceNext := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἑπομένη_πρότασις»
abbrev sourceNextBody := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἑπομένη_πρότασις_loop».body
abbrev sourceTimed := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«ἐπιτελεῖν_μετὰ_χρόνου»
abbrev sourcePublic := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«ἐπιτελεῖν»

def proposalOf (witness : Witness) : Option (Proposal × U128) :=
  match witness.event.deps with
  | .«Ἔνδοξον» _ => none
  | .«Πρότασις» _ proposal _ => some (proposal, witness.event.stamp)

inductive NextTrace : State → Option (Proposal × U128) → State → Prop
  | quiet {state : State} (run : sourceRelease state = ok (none, state)) : NextTrace state none state
  | proposal {before after : State} {witness : Witness} {result : Proposal × U128}
      (run : sourceRelease before = ok (some witness, after)) (projected : proposalOf witness = some result) :
      NextTrace before (some result) after
  | vote {before middle after : State} {witness : Witness} {result : Option (Proposal × U128)}
      (run : sourceRelease before = ok (some witness, middle)) (projected : proposalOf witness = none)
      (tail : NextTrace middle result after) : NextTrace before result after

theorem scheduler_call (state : State) :
    ethos.minerva.metis.ideal.Ideal.pop_ready_event
      ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως».Insts.«MinervaMetisGateGateΕἰσφερόμενονΠρόοδοςΚυρώσεως» state =
      sourceRelease state := rfl

theorem next_body_projects (state : State) :
    sourceNextBody state = (do
      let (witness, next) ← sourceRelease state
      match witness with
      | none => ok (done (none, next))
      | some witness =>
        match proposalOf witness with
        | none => ok (cont next)
        | some proposal => ok (done (some proposal, next))) := by
  unfold sourceNextBody
    ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἑπομένη_πρότασις_loop».body
  rw [scheduler_call]
  cases run : sourceRelease state with
  | fail error => rfl
  | div => rfl
  | ok pair =>
    obtain ⟨witness, next⟩ := pair
    cases witness with
    | none => rfl
    | some witness =>
      cases kind : witness.event.deps <;>
        simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          ethos.minerva.metis.ideal.released.Released.deps,
          ethos.minerva.metis.ideal.released.Released.stamp, proposalOf, kind]

private theorem next_unroll (state : State) :
    sourceNext state = match sourceNextBody state with
      | ok (.done result) => ok result
      | ok (.cont next) => sourceNext next
      | fail error => fail error
      | div => div := by
  unfold sourceNext ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἑπομένη_πρότασις»
    ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἑπομένη_πρότασις_loop»
  rw [loop]
  unfold sourceNextBody
  cases outcome : ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἑπομένη_πρότασις_loop».body state with
  | fail error => rfl
  | div => rfl
  | ok control => cases control <;> rfl

theorem next_from_trace (before after : State) (result : Option (Proposal × U128))
    (trace : NextTrace before result after) : sourceNext before = ok (result, after) := by
  induction trace with
  | quiet run => rw [next_unroll, next_body_projects, run]; rfl
  | proposal run projected =>
    rw [next_unroll, next_body_projects, run, bind_tc_ok]
    simp [projected]
  | vote run projected tail ih =>
    rw [next_unroll, next_body_projects, run, bind_tc_ok]
    simpa [projected] using ih

private theorem trace_prefix (before after : State) (witnesses : List Witness)
    (trace : Trace before witnesses after) (stopped : sourceRelease after = ok (none, after)) :
    ∃ result next consumed rest, NextTrace before result next ∧ Trace before consumed next ∧
      witnesses = consumed ++ rest := by
  induction trace with
  | empty state => exact ⟨none, state, [], [], NextTrace.quiet stopped, Trace.empty state, rfl⟩
  | @step before middle after witness rest run tail ih =>
    cases projected : proposalOf witness with
    | none =>
      obtain ⟨result, next, consumed, later, first, initialTrace, contents⟩ := ih stopped
      exact ⟨result, next, witness :: consumed, later,
        NextTrace.vote run projected first, Trace.step run initialTrace, by simp only [List.cons_append, contents]⟩
    | some proposal =>
      exact ⟨some proposal, middle, [witness], rest,
        NextTrace.proposal run projected, Trace.step run (Trace.empty middle), rfl⟩

theorem next_proposal (state : State) (valid : GateInvariant state.progress) (issued : PendingIssued state)
    (room : Room state.progress (state.pending.val.length + 1)) :
    sourceNext state ⦃ result next =>
      NextTrace state result next ∧ ∃ witnesses, Trace state witnesses next ∧ TraceEffect state next witnesses 1 ⦄ := by
  obtain ⟨witnesses, after, trace, stopped, bound, _, _⟩ := drain_exists state valid issued room
  obtain ⟨result, next, consumed, rest, first, initialTrace, contents⟩ := trace_prefix state after witnesses trace stopped
  have count : consumed.length ≤ state.pending.val.length := by
    rw [contents, List.length_append] at bound
    omega
  rw [next_from_trace state next result first]
  exact ⟨first, consumed, initialTrace, trace_preserves state next consumed initialTrace 1 valid issued
    (room_mono _ _ _ (by omega) room)⟩

theorem timed_proposal (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1)) :
    sourceTimed assembly ⦃ result next =>
      next.«κατάλογος» = assembly.«κατάλογος» ∧ next.«κανών» = assembly.«κανών» ∧
      NextTrace assembly.«ὑποδοχή» result next.«ὑποδοχή» ∧
      ∃ witnesses, Trace assembly.«ὑποδοχή» witnesses next.«ὑποδοχή» ∧
        TraceEffect assembly.«ὑποδοχή» next.«ὑποδοχή» witnesses 1 ⦄ := by
  unfold sourceTimed ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«ἐπιτελεῖν_μετὰ_χρόνου»
  apply spec_bind (next_proposal assembly.«ὑποδοχή» valid issued room)
  intro result post
  exact ⟨rfl, rfl, post⟩

private theorem next_trace_quiet (before after : State) (result : Option (Proposal × U128))
    (trace : NextTrace before result after) (empty : result = none) :
    sourceRelease after = ok (none, after) := by
  induction trace with
  | quiet run => exact run
  | proposal run projected => cases empty
  | vote run projected tail ih => exact ih empty

theorem next_none_quiescent (before after : State)
    (valid : GateInvariant before.progress) (issued : PendingIssued before)
    (room : Room before.progress (before.pending.val.length + 1))
    (run : sourceNext before = ok (none, after)) :
    ∀ event ∈ after.pending.val, ¬ Admitted after.progress event := by
  have post := next_proposal before valid issued room
  rw [run] at post
  obtain ⟨trace, witnesses, recorded, effect⟩ := post
  have stopped := next_trace_quiet before after none trace rfl
  have stopSpec := release_admitted after 0 effect.valid effect.issued effect.room
  rw [stopped] at stopSpec
  exact stopSpec.2.2.2.2

theorem public_projects (assembly : Assembly) :
    sourcePublic assembly = (do
      let (result, next) ← sourceTimed assembly
      ok (result.map Prod.fst, next)) := by
  unfold sourcePublic ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«ἐπιτελεῖν» sourceTimed
  cases run : ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«ἐπιτελεῖν_μετὰ_χρόνου» assembly with
  | fail error => rfl
  | div => rfl
  | ok pair =>
    obtain ⟨result, next⟩ := pair
    cases result with
    | none => rfl
    | some pair => cases pair; rfl

theorem public_proposal (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1)) :
    sourcePublic assembly ⦃ result next =>
      next.«κατάλογος» = assembly.«κατάλογος» ∧ next.«κανών» = assembly.«κανών» ∧
      ∃ timed, result = timed.map Prod.fst ∧ NextTrace assembly.«ὑποδοχή» timed next.«ὑποδοχή» ∧
      ∃ witnesses, Trace assembly.«ὑποδοχή» witnesses next.«ὑποδοχή» ∧
        TraceEffect assembly.«ὑποδοχή» next.«ὑποδοχή» witnesses 1 ⦄ := by
  rw [public_projects]
  apply spec_bind (timed_proposal assembly valid issued room)
  rintro ⟨result, next⟩ ⟨catalogue, rule, trace⟩
  exact ⟨catalogue, rule, result, rfl, trace⟩

/-- info: 'Ethos.Verification.Release.scheduler_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scheduler_call

/-- info: 'Ethos.Verification.Release.next_body_projects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_body_projects

/-- info: 'Ethos.Verification.Release.next_from_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_from_trace

/-- info: 'Ethos.Verification.Release.next_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_proposal

/-- info: 'Ethos.Verification.Release.timed_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms timed_proposal

/-- info: 'Ethos.Verification.Release.next_none_quiescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_none_quiescent

/-- info: 'Ethos.Verification.Release.public_projects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_projects

/-- info: 'Ethos.Verification.Release.public_proposal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_proposal

end Ethos.Verification.Release
