import Ethos.Verification.GateReleaseStep

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Gate

namespace Ethos.Verification.Release

-- Successive source calls, with no intervening insertions or external advances.
inductive Trace : State → List Witness → State → Prop
  | empty (state : State) : Trace state [] state
  | step {before middle after : State} {witness : Witness} {rest : List Witness}
      (released : sourceRelease before = ok (some witness, middle))
      (tail : Trace middle rest after) : Trace before (witness :: rest) after

structure TraceEffect (before after : State) (witnesses : List Witness) (remaining : Nat) : Prop where
  valid : GateInvariant after.progress
  issued : PendingIssued after
  room : Room after.progress remaining
  length : witnesses.length + after.pending.val.length = before.pending.val.length
  growth : InformationLE before.progress after.progress
  stale : ∀ witness ∈ witnesses, Stale after.progress witness.event.deps

theorem trace_preserves (before after : State) (witnesses : List Witness)
    (trace : Trace before witnesses after) (remaining : Nat)
    (valid : GateInvariant before.progress) (issued : PendingIssued before)
    (room : Room before.progress (witnesses.length + remaining)) :
    TraceEffect before after witnesses remaining := by
  induction trace generalizing remaining with
  | empty state =>
    exact ⟨valid, issued, by simpa only [List.length_nil, Nat.zero_add] using room,
      by simp, information_refl _, by simp⟩
  | @step before middle after witness rest released tail ih =>
    have roomStep : Room before.progress (rest.length + remaining + 1) := by
      simpa only [List.length_cons, Nat.add_right_comm] using room
    have step := release_admitted before (rest.length + remaining) valid issued roomStep
    rw [released] at step
    obtain ⟨middleValid, middleIssued, middleRoom, effect⟩ := step
    dsimp only at middleValid middleIssued middleRoom effect
    have restEffect := ih remaining middleValid middleIssued middleRoom
    refine ⟨restEffect.valid, restEffect.issued, restEffect.room, ?_,
      information_trans _ _ _ (effect_grows _ _ _ effect.information) restEffect.growth, ?_⟩
    · have := effect.shortened
      have := restEffect.length
      simp only [List.length_cons]
      omega
    · intro query member
      rcases List.mem_cons.mp member with rfl | later
      · have stale := advanced_stale before.progress middle.progress query.event.deps
          middleValid effect.information
        exact stale_upward _ _ _ middleValid.contexts restEffect.valid.contexts restEffect.growth stale
      · exact restEffect.stale query later

private theorem finite_trace (size : Nat) :
    ∀ state : State, state.pending.val.length = size →
      GateInvariant state.progress → PendingIssued state → Room state.progress (size + 1) →
      ∃ witnesses after, Trace state witnesses after ∧
        witnesses.length + after.pending.val.length = size ∧
        sourceRelease after = ok (none, after) := by
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro state length valid issued room
    obtain ⟨⟨chosen, next⟩, run, nextValid, nextIssued, nextRoom, post⟩ :=
      spec_imp_exists (release_admitted state size valid issued room)
    dsimp only at nextValid nextIssued nextRoom post
    cases chosen with
    | none =>
      obtain ⟨same, _⟩ := post
      subst next
      exact ⟨[], state, Trace.empty state, by simpa using length, run⟩
    | some witness =>
      have smaller : next.pending.val.length < size := by
        have := post.shortened
        omega
      have capacity : Room next.progress (next.pending.val.length + 1) := by
        have sizes : next.pending.val.length + 1 = size := post.shortened.trans length
        rwa [sizes]
      obtain ⟨witnesses, after, tail, count, stopped⟩ :=
        ih next.pending.val.length smaller next rfl nextValid nextIssued capacity
      refine ⟨witness :: witnesses, after, Trace.step run tail, ?_, stopped⟩
      have := post.shortened
      simp only [List.length_cons]
      omega

theorem drain_exists (state : State) (valid : GateInvariant state.progress) (issued : PendingIssued state)
    (room : Room state.progress (state.pending.val.length + 1)) :
    ∃ witnesses after, Trace state witnesses after ∧
      sourceRelease after = ok (none, after) ∧
      witnesses.length ≤ state.pending.val.length ∧
      TraceEffect state after witnesses 1 ∧
      ∀ event ∈ after.pending.val, ¬ Admitted after.progress event := by
  obtain ⟨witnesses, after, trace, count, stopped⟩ :=
    finite_trace state.pending.val.length state rfl valid issued room
  have bound : witnesses.length ≤ state.pending.val.length := by omega
  have effect := trace_preserves state after witnesses trace 1 valid issued
    (room_mono _ _ _ (by omega) room)
  have stopSpec := release_admitted after 0 effect.valid effect.issued effect.room
  rw [stopped] at stopSpec
  exact ⟨witnesses, after, trace, stopped, bound, effect, stopSpec.2.2.2.2⟩

/-- info: 'Ethos.Verification.Release.trace_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trace_preserves

/-- info: 'Ethos.Verification.Release.drain_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drain_exists

end Ethos.Verification.Release
