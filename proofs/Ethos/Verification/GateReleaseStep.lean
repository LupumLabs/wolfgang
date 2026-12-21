import Ethos.Verification.GateRelease

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Gate

namespace Ethos.Verification.Release

def PendingIssued (state : State) : Prop :=
  ∀ event ∈ state.pending.val, InputIssued event.deps

structure ReleaseEffect (before after : State) (witness : Witness) : Prop where
  occurrence : ∃ index : Usize, ∃ minimum : FirstMinimum before index,
    witness.event = before.pending.val[index.val]'minimum.bound ∧
    alloc.vec.Vec.swap_remove Global before.pending index = ok (witness.event, after.pending)
  shortened : after.pending.val.length + 1 = before.pending.val.length
  admitted : Admitted before.progress witness.event
  advanced : sourceAdvance before.progress (stationOf witness.event.stamp) witness.event.deps = ok after.progress
  information : AdvanceEffect before.progress after.progress witness.event.deps
  stale : sourceStale after.progress (stationOf witness.event.stamp) witness.event.deps = ok true
  retired : ¬ Admitted after.progress witness.event

def ReleasePost (before : State) (remaining : Nat) (result : Option Witness × State) : Prop :=
  GateInvariant result.2.progress ∧ PendingIssued result.2 ∧ Room result.2.progress remaining ∧
    match result.1 with
    | none => result.2 = before ∧ ∀ event ∈ before.pending.val, ¬ Admitted before.progress event
    | some witness => ReleaseEffect before result.2 witness

private theorem remove_issued (state : State) (issued : PendingIssued state)
    (index : Usize) (bound : index.val < state.pending.val.length) :
    ∃ pending : alloc.vec.Vec Event,
      alloc.vec.Vec.swap_remove Global state.pending index = ok (state.pending.val[index.val], pending) ∧
      pending.val.length + 1 = state.pending.val.length ∧
      ∀ event ∈ pending.val, InputIssued event.deps := by
  unfold alloc.vec.Vec.swap_remove
  have inBounds : index.val < state.pending.length := by simpa using bound
  simp only [inBounds, dif_pos]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [List.length_dropLast, List.length_set]
    omega
  · intro event member
    have retained := List.mem_of_mem_dropLast member
    rcases List.mem_or_eq_of_mem_set retained with original | rfl
    · exact issued event original
    · exact issued _ (List.getLast_mem _)

private theorem release_index_step (state : State) (remaining : Nat)
    (valid : GateInvariant state.progress) (issued : PendingIssued state)
    (room : Room state.progress (remaining + 1))
    (index : Usize) (minimum : FirstMinimum state index) :
    minerva.metis.ideal.Ideal.release_index gate state index ⦃ witness next =>
      GateInvariant next.progress ∧ PendingIssued next ∧ Room next.progress remaining ∧
      ReleaseEffect state next witness ⦄ := by
  have bound := minimum.bound
  have ready := minimum.admitted
  obtain ⟨pending, removed, shortened, retained⟩ := remove_issued state issued index bound
  have inputIssued := issued state.pending.val[index.val] (List.getElem_mem bound)
  obtain ⟨progress, advanced, validNext, roomNext, effect⟩ := spec_imp_exists
    (advance_step state.progress state.pending.val[index.val].deps
      (stationOf state.pending.val[index.val].stamp) remaining valid inputIssued room)
  have stale := advanced_stale state.progress progress state.pending.val[index.val].deps validNext effect
  have staleRun : sourceStale progress (stationOf state.pending.val[index.val].stamp)
      state.pending.val[index.val].deps = ok true := by
    simp only [stale_exact, stale, decide_true]
  have retired : ¬ Admitted progress state.pending.val[index.val] := by
    intro readyNext
    have excluded := stale_not_deliverable progress state.pending.val[index.val].deps
      (stationOf state.pending.val[index.val].stamp) stale
    unfold Admitted at readyNext
    rw [readyNext] at excluded
    cases excluded
  unfold minerva.metis.ideal.Ideal.release_index
  rw [removed, bind_tc_ok]
  change (do
    let station ← minerva.kairos.stamp.Kairos.station_id state.pending.val[index.val].stamp
    let progress ← sourceAdvance state.progress station state.pending.val[index.val].deps
    let witness ← minerva.metis.ideal.released.Released.new gate state.pending.val[index.val]
    ok (witness, ({ progress, pending } : State))) ⦃ witness next =>
      GateInvariant next.progress ∧ PendingIssued next ∧ Room next.progress remaining ∧
      ReleaseEffect state next witness ⦄
  rw [show minerva.kairos.stamp.Kairos.station_id state.pending.val[index.val].stamp =
    ok (stationOf state.pending.val[index.val].stamp) from rfl]
  rw [bind_tc_ok, advanced, bind_tc_ok]
  unfold minerva.metis.ideal.released.Released.new
  rw [bind_tc_ok]
  exact ⟨validNext, retained, roomNext,
    ⟨⟨index, minimum, rfl, removed⟩, shortened, ready, advanced, effect, staleRun, retired⟩⟩

theorem release_admitted (state : State) (remaining : Nat)
    (valid : GateInvariant state.progress) (issued : PendingIssued state)
    (room : Room state.progress (remaining + 1)) :
    sourceRelease state ⦃ result => ReleasePost state remaining result ⦄ := by
  unfold sourceRelease minerva.metis.ideal.Ideal.pop_ready_event
  apply spec_bind (selection_priority state valid)
  intro chosen ⟨minimum, quiet⟩
  cases chosen with
  | none =>
    unfold core.option.Option.Insts.CoreOpsTry_traitTry.branch
    rw [bind_tc_ok]
    unfold core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
    simp only [bind_tc_ok]
    exact ⟨valid, issued, room_mono state.progress remaining (remaining + 1) (by omega) room, rfl, quiet rfl⟩
  | some index =>
    unfold core.option.Option.Insts.CoreOpsTry_traitTry.branch
    rw [bind_tc_ok]
    apply spec_bind (release_index_step state remaining valid issued room index (minimum index (by simp)))
    intro result post
    exact post

/-- info: 'Ethos.Verification.Release.release_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms release_admitted

end Ethos.Verification.Release
