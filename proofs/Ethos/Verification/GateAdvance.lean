import Ethos.Verification.GateGrowth
import Ethos.Verification.GateCapacity
import Ethos.Verification.GateComparison

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

def AddsVote : Input → Context → Evidence → Prop
  | .«Ἔνδοξον» evidence, context, query => context = evidenceContext evidence ∧ query = evidence
  | .«Πρότασις» _ _ _, _, _ => False

def AddsCompletion : Input → Context → Prop
  | .«Ἔνδοξον» _, _ => False
  | .«Πρότασις» catalogue proposal _, context => context = (catalogue, proposal)

structure AdvanceEffect (before after : Progress) (input : Input) : Prop where
  completed : ∀ context, context ∈ after.«ἐπιτετελεσμέναι».val ↔
    AddsCompletion input context ∨ context ∈ before.«ἐπιτετελεσμέναι».val
  ballots : ∀ context evidence, Recorded after context evidence ↔
    AddsVote input context evidence ∨ Recorded before context evidence

noncomputable section
open Classical

theorem advance_effect (state : Progress) (input : Input) (station : U32)
    (valid : GateInvariant state) (issued : InputIssued input) (capacity : AdvanceCapacity state input) :
    sourceAdvance state station input ⦃ next => GateInvariant next ∧ AdvanceEffect state next input ⦄ := by
  cases input with
  | «Ἔνδοξον» evidence =>
    apply spec_mono (vote_effect state evidence valid issued capacity)
    intro next ⟨validNext, updated⟩
    refine ⟨validNext, ?_, updated.2⟩
    intro context
    simp only [updated.1, AddsCompletion, false_or]
  | «Πρότασις» catalogue proposal rule =>
    apply spec_mono (advance_completion state catalogue proposal rule station capacity)
    intro next updated
    refine ⟨completion_preserves_invariant state next (catalogue, proposal) valid updated, ?_, ?_⟩
    · intro context
      exact completion_membership state next (catalogue, proposal) context updated
    · intro context evidence
      simp only [AddsVote, false_or, Recorded, updated.1]

theorem advance_step (state : Progress) (input : Input) (station : U32) (remaining : Nat)
    (valid : GateInvariant state) (issued : InputIssued input) (room : Room state (remaining + 1)) :
    sourceAdvance state station input ⦃ next =>
      GateInvariant next ∧ Room next remaining ∧ AdvanceEffect state next input ⦄ := by
  obtain ⟨next, run, validNext, effect⟩ := spec_imp_exists
    (advance_effect state input station valid issued (room_capacity state input remaining room))
  have nextRoom := advance_room state input station remaining room
  rw [run] at nextRoom ⊢
  exact ⟨validNext, nextRoom, effect⟩

theorem effect_grows (before after : Progress) (input : Input) (effect : AdvanceEffect before after input) :
    InformationLE before after :=
  ⟨fun context member => (effect.completed context).mpr (Or.inr member),
    fun context evidence member => (effect.ballots context evidence).mpr (Or.inr member)⟩

theorem advance_monotone (state : Progress) (input : Input) (station : U32)
    (valid : GateInvariant state) (issued : InputIssued input) (capacity : AdvanceCapacity state input) :
    sourceAdvance state station input ⦃ next => sourceContains state next = ok true ⦄ := by
  apply spec_mono (advance_effect state input station valid issued capacity)
  intro next ⟨validNext, effect⟩
  rw [contains_information state next validNext.contexts]
  simp only [effect_grows state next input effect, decide_true]

theorem advanced_stale (before after : Progress) (input : Input)
    (valid : GateInvariant after) (effect : AdvanceEffect before after input) : Stale after input := by
  cases input with
  | «Ἔνδοξον» evidence =>
    refine ⟨evidence, ?_, rfl⟩
    apply (queried_iff_recorded after (evidenceContext evidence) evidence valid.contexts).mpr
    exact (effect.ballots (evidenceContext evidence) evidence).mpr (Or.inl ⟨rfl, rfl⟩)
  | «Πρότασις» catalogue proposal rule =>
    exact (effect.completed (catalogue, proposal)).mpr (Or.inl rfl)

theorem advance_replay (state : Progress) (input : Input) (firstStation replayStation : U32)
    (valid : GateInvariant state) (issued : InputIssued input) (capacity : AdvanceCapacity state input) :
    (do let next ← sourceAdvance state firstStation input
        sourceAdvance next replayStation input) = sourceAdvance state firstStation input := by
  obtain ⟨next, run, validNext, effect⟩ :=
    spec_imp_exists (advance_effect state input firstStation valid issued capacity)
  rw [run, bind_tc_ok, stale_advance_noop next replayStation input (advanced_stale state next input validNext effect)]

private theorem effects_commute (state left right leftRight rightLeft : Progress) (first second : Input)
    (firstEffect : AdvanceEffect state left first)
    (secondEffect : AdvanceEffect state right second)
    (forward : AdvanceEffect left leftRight second)
    (backward : AdvanceEffect right rightLeft first) : SameInformation leftRight rightLeft := by
  have completed (context : Context) :
      context ∈ leftRight.«ἐπιτετελεσμέναι».val ↔ context ∈ rightLeft.«ἐπιτετελεσμέναι».val := by
    rw [forward.completed, firstEffect.completed, backward.completed, secondEffect.completed]
    tauto
  have ballots (context : Context) (evidence : Evidence) :
      Recorded leftRight context evidence ↔ Recorded rightLeft context evidence := by
    rw [forward.ballots, firstEffect.ballots, backward.ballots, secondEffect.ballots]
    tauto
  exact ⟨⟨fun context member => (completed context).mp member,
    fun context evidence member => (ballots context evidence).mp member⟩,
    ⟨fun context member => (completed context).mpr member,
    fun context evidence member => (ballots context evidence).mpr member⟩⟩

theorem advance_commutes (state : Progress) (first second : Input) (firstStation secondStation : U32)
    (valid : GateInvariant state) (firstIssued : InputIssued first) (secondIssued : InputIssued second)
    (room : Room state 2) :
    (do let left ← sourceAdvance state firstStation first
        let leftRight ← sourceAdvance left secondStation second
        let right ← sourceAdvance state secondStation second
        let rightLeft ← sourceAdvance right firstStation first
        sourceEqual leftRight rightLeft) = ok true := by
  obtain ⟨left, leftRun, leftValid, leftRoom, firstEffect⟩ :=
    spec_imp_exists (advance_step state first firstStation 1 valid firstIssued room)
  obtain ⟨leftRight, forwardRun, forwardValid, _, forwardEffect⟩ :=
    spec_imp_exists (advance_step left second secondStation 0 leftValid secondIssued leftRoom)
  obtain ⟨right, rightRun, rightValid, rightRoom, secondEffect⟩ :=
    spec_imp_exists (advance_step state second secondStation 1 valid secondIssued room)
  obtain ⟨rightLeft, backwardRun, backwardValid, _, backwardEffect⟩ :=
    spec_imp_exists (advance_step right first firstStation 0 rightValid firstIssued rightRoom)
  have same := effects_commute state left right leftRight rightLeft first second
    firstEffect secondEffect forwardEffect backwardEffect
  rw [leftRun, bind_tc_ok, forwardRun, bind_tc_ok, rightRun, bind_tc_ok, backwardRun, bind_tc_ok,
    equal_information leftRight rightLeft forwardValid.contexts backwardValid.contexts]
  simp only [same, decide_true]

end

/-- info: 'Ethos.Verification.Gate.advance_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_effect

/-- info: 'Ethos.Verification.Gate.advance_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_step

/-- info: 'Ethos.Verification.Gate.effect_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms effect_grows

/-- info: 'Ethos.Verification.Gate.advance_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_monotone

/-- info: 'Ethos.Verification.Gate.advanced_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advanced_stale

/-- info: 'Ethos.Verification.Gate.advance_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_replay

/-- info: 'Ethos.Verification.Gate.advance_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_commutes

end Ethos.Verification.Gate
