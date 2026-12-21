import Ethos.Verification.GateInvariant

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

structure Room (state : Progress) (remaining : Nat) : Prop where
  contexts : state.«ψῆφοι».val.length + remaining ≤ Usize.max
  ballots : ∀ bucket ∈ state.«ψῆφοι».val, bucket.2.2.val.length + remaining ≤ Usize.max
  completed : state.«ἐπιτετελεσμέναι».val.length + remaining ≤ Usize.max

theorem room_mono (state : Progress) (smaller larger : Nat) (bound : smaller ≤ larger)
    (room : Room state larger) : Room state smaller := by
  refine ⟨by have := room.contexts; omega, ?_, by have := room.completed; omega⟩
  intro bucket member
  have := room.ballots bucket member
  omega

theorem room_capacity (state : Progress) (input : Input) (remaining : Nat)
    (room : Room state (remaining + 1)) : AdvanceCapacity state input := by
  cases input with
  | «Πρότασις» catalogue proposal rule =>
    change state.«ἐπιτετελεσμέναι».val.length < Usize.max
    have := room.completed
    omega
  | «Ἔνδοξον» evidence =>
    change VoteCapacity state evidence
    unfold VoteCapacity
    cases chosen : bucketAt state (evidenceContext evidence) with
    | none => have := room.contexts; omega
    | some bucket =>
      have := room.ballots bucket (bucket_lookup_member state (evidenceContext evidence) bucket chosen).1
      omega

private theorem vote_buckets_room (before after : List Bucket) (evidence : Evidence) (remaining : Nat)
    (contexts : before.length + (remaining + 1) ≤ Usize.max)
    (ballots : ∀ bucket ∈ before, bucket.2.2.val.length + (remaining + 1) ≤ Usize.max)
    (updated : VoteBuckets before evidence after) :
    after.length + remaining ≤ Usize.max ∧
      ∀ bucket ∈ after, bucket.2.2.val.length + remaining ≤ Usize.max := by
  cases updated with
  | new entries absent contents =>
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    intro bucket member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · have := ballots bucket member
      omega
    · simp only [contents, List.length_singleton]
      omega
  | existing index bound entries inContext contents =>
    refine ⟨by simp only [List.length_set]; omega, ?_⟩
    intro bucket member
    rcases List.mem_or_eq_of_mem_set member with member | rfl
    · have := ballots bucket member
      omega
    · have := ballots before[index] (List.getElem_mem bound)
      simp only [contents, List.length_append, List.length_singleton]
      omega

theorem fresh_vote_room (before after : Progress) (evidence : Evidence) (remaining : Nat)
    (room : Room before (remaining + 1)) (updated : FreshVote before after evidence) : Room after remaining := by
  obtain ⟨contexts, ballots⟩ := vote_buckets_room _ _ evidence remaining room.contexts room.ballots updated.2
  refine ⟨contexts, ballots, ?_⟩
  rw [updated.1]
  have := room.completed
  omega

theorem completion_room (before after : Progress) (context : Context) (remaining : Nat)
    (room : Room before (remaining + 1)) (updated : Completion before after context) : Room after remaining := by
  have smaller := room_mono before remaining (remaining + 1) (by omega) room
  refine ⟨by simpa only [updated.1] using smaller.contexts,
    by simpa only [updated.1] using smaller.ballots, ?_⟩
  rw [updated.2]
  split
  · exact smaller.completed
  · simp only [List.length_append, List.length_singleton]
    have := room.completed
    omega

theorem advance_room (state : Progress) (input : Input) (station : U32) (remaining : Nat)
    (room : Room state (remaining + 1)) : sourceAdvance state station input ⦃ next => Room next remaining ⦄ := by
  have capacity := room_capacity state input remaining room
  cases input with
  | «Πρότασις» catalogue proposal rule =>
    apply spec_mono (advance_completion state catalogue proposal rule station capacity)
    intro next updated
    exact completion_room state next (catalogue, proposal) remaining room updated
  | «Ἔνδοξον» evidence =>
    by_cases seen : HasVote state (evidenceContext evidence) evidence.«μερίς»
    · change sourceVote state evidence ⦃ next => Room next remaining ⦄
      rw [duplicate_vote_noop state evidence seen]
      exact room_mono state remaining (remaining + 1) (by omega) room
    · apply spec_mono (fresh_vote_exact state evidence seen capacity)
      intro next updated
      exact fresh_vote_room state next evidence remaining room updated

/-- info: 'Ethos.Verification.Gate.room_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms room_mono

/-- info: 'Ethos.Verification.Gate.room_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms room_capacity

/-- info: 'Ethos.Verification.Gate.fresh_vote_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fresh_vote_room

/-- info: 'Ethos.Verification.Gate.completion_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_room

/-- info: 'Ethos.Verification.Gate.advance_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_room

end Ethos.Verification.Gate
