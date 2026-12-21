import Ethos.Verification.AssemblyOutcome

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Gate Ethos.Verification.Ratification

namespace Ethos.Verification.Release

private theorem next_trace_projection (before after : State) (result : Option TimedProposal)
    (trace : NextTrace before result after) :
    ∃ witnesses, Trace before witnesses after ∧ witnesses.filterMap proposalOf = result.toList := by
  induction trace with
  | quiet run => exact ⟨[], Trace.empty _, rfl⟩
  | proposal run projected =>
    exact ⟨[_], Trace.step run (Trace.empty _), by simp only [List.filterMap_cons, projected, List.filterMap_nil]; rfl⟩
  | vote run projected tail ih =>
    obtain ⟨witnesses, trace, projection⟩ := ih
    exact ⟨_ :: witnesses, Trace.step run trace, by simp only [List.filterMap_cons, projected]; exact projection⟩

private theorem trace_queue_bound (before after : State) (witnesses : List Witness)
    (trace : Trace before witnesses after) (valid : GateInvariant before.progress)
    (issued : PendingIssued before) (room : Room before.progress (before.pending.val.length + 1)) :
    witnesses.length ≤ before.pending.val.length := by
  induction trace with
  | empty state => simp
  | @step before middle after witness rest run tail ih =>
    have post := release_admitted before before.pending.val.length valid issued room
    rw [run] at post
    obtain ⟨nextValid, nextIssued, nextRoom, effect⟩ := post
    have capacity : Room middle.progress (middle.pending.val.length + 1) := by
      rw [effect.shortened]
      exact nextRoom
    have bound := ih nextValid nextIssued capacity
    have shortened : middle.pending.val.length + 1 = before.pending.val.length := effect.shortened
    simp only [List.length_cons]
    omega

theorem public_release_trace (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1)) :
    sourcePublic assembly ⦃ result next =>
      next.«κατάλογος» = assembly.«κατάλογος» ∧ next.«κανών» = assembly.«κανών» ∧
      ∃ witnesses, Trace assembly.«ὑποδοχή» witnesses next.«ὑποδοχή» ∧
        (witnesses.filterMap proposalOf).map Prod.fst = result.toList ∧
        TraceEffect assembly.«ὑποδοχή» next.«ὑποδοχή» witnesses 1 ⦄ := by
  apply spec_mono (public_proposal assembly valid issued room)
  rintro ⟨result, next⟩ ⟨catalogue, rule, timed, projected, nextTrace, _⟩
  obtain ⟨witnesses, trace, projection⟩ := next_trace_projection _ _ _ nextTrace
  have bound := trace_queue_bound _ _ _ trace valid issued room
  refine ⟨catalogue, rule, witnesses, trace, ?_,
    trace_preserves _ _ _ trace 1 valid issued (room_mono _ _ _ (by omega) room)⟩
  rw [projection, projected]
  cases timed <;> rfl

noncomputable section
open Classical

theorem stream_outcomes (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1))
    (scope : PendingScope assembly.«κατάλογος» assembly.«κανών» assembly.«ὑποδοχή») :
    sourcePublic assembly ⦃ result next =>
      next.«κατάλογος» = assembly.«κατάλογος» ∧ next.«κανών» = assembly.«κανών» ∧
      GateInvariant next.«ὑποδοχή».progress ∧ PendingIssued next.«ὑποδοχή» ∧
      PendingScope next.«κατάλογος» next.«κανών» next.«ὑποδοχή» ∧
      InformationLE assembly.«ὑποδοχή».progress next.«ὑποδοχή».progress ∧
      result.toList.Nodup ∧ ∀ proposal ∈ result.toList,
        (assembly.«κατάλογος», proposal) ∉ assembly.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val ∧
        (next.«κατάλογος», proposal) ∈ next.«ὑποδοχή».progress.«ἐπιτετελεσμέναι».val ∧
        ThresholdsMet next.«ὑποδοχή».progress next.«κατάλογος» next.«κανών» proposal ⦄ := by
  apply spec_mono (public_release_trace assembly valid issued room)
  rintro ⟨result, next⟩ ⟨catalogue, rule, witnesses, trace, projection, effect⟩
  have capacity := room_mono _ (witnesses.length + 1) _ (by have := effect.length; omega) room
  have nextScope := (trace_scope _ _ _ _ _ trace valid issued capacity scope).1
  obtain ⟨unique, outcomes⟩ := trace_outcomes _ _ witnesses _ _ trace valid issued capacity scope
  refine ⟨catalogue, rule, effect.valid, effect.issued,
    by simpa only [catalogue, rule] using nextScope, effect.growth, ?_, ?_⟩
  · rwa [projection] at unique
  · intro proposal member
    rw [← projection] at member
    obtain ⟨timed, timedMember, rfl⟩ := List.mem_map.mp member
    simpa only [catalogue, rule] using outcomes timed timedMember

end

/-- info: 'Ethos.Verification.Release.public_release_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_release_trace

/-- info: 'Ethos.Verification.Release.stream_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stream_outcomes

end Ethos.Verification.Release
