import Ethos.Verification.GateVote

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

noncomputable section
open Classical

private theorem nodup_snoc {T : Type} (entries : List T) (entry : T)
    (unique : entries.Nodup) (absent : entry ∉ entries) : (entries ++ [entry]).Nodup := by
  simpa only [List.concat_eq_append] using List.Nodup.concat absent unique

private theorem singleton_bucket (evidence : Evidence) (entries : alloc.vec.Vec Evidence)
    (contents : entries.val = [evidence]) (issued : Issued evidence) :
    BucketInvariant (evidence.«κατάλογος», evidence.«πρότασις», entries) := by
  refine ⟨by simp [contents], ?_, ?_⟩
  · intro other member
    have same : other = evidence := by simpa only [contents, List.mem_singleton] using member
    exact congrArg evidenceContext same
  · intro other member
    have same : other = evidence := by simpa only [contents, List.mem_singleton] using member
    simpa only [same] using issued

private theorem extended_bucket (bucket : Bucket) (evidence : Evidence) (entries : alloc.vec.Vec Evidence)
    (valid : BucketInvariant bucket) (inContext : bucketContext bucket = evidenceContext evidence)
    (issued : Issued evidence) (fresh : evidence.«μερίς» ∉ bucket.2.2.val.map (fun entry => entry.«μερίς»))
    (contents : entries.val = bucket.2.2.val ++ [evidence]) :
    BucketInvariant (bucket.1, bucket.2.1, entries) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [contents, List.map_append, List.map_singleton]
    exact nodup_snoc _ _ valid.distinct fresh
  · intro other member
    simp only [contents, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact valid.inContext other member
    · exact inContext.symm
  · intro other member
    simp only [contents, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact valid.issued other member
    · exact issued

theorem vote_buckets_invariant (before after : List Bucket) (evidence : Evidence)
    (unique : (before.map bucketContext).Nodup)
    (valid : ∀ bucket ∈ before, BucketInvariant bucket)
    (issued : Issued evidence)
    (fresh : ∀ bucket ∈ before, bucketContext bucket = evidenceContext evidence →
      evidence.«μερίς» ∉ bucket.2.2.val.map (fun entry => entry.«μερίς»))
    (updated : VoteBuckets before evidence after) :
    (after.map bucketContext).Nodup ∧ ∀ bucket ∈ after, BucketInvariant bucket := by
  cases updated with
  | new entries absent contents =>
    constructor
    · simp only [List.map_append, List.map_singleton]
      exact nodup_snoc _ _ unique absent
    · intro bucket member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact valid bucket member
      · exact singleton_bucket evidence entries contents issued
  | existing index bound entries inContext contents =>
    constructor
    · rw [List.map_set]
      have same := List.set_getElem_self («as» := before.map bucketContext) (i := index) (by simpa using bound)
      have unchanged : (before.map bucketContext).set index
          (bucketContext (before[index].1, before[index].2.1, entries)) = before.map bucketContext := by
        simpa only [List.getElem_map, bucketContext] using same
      rw [unchanged]
      exact unique
    · intro bucket member
      rcases List.mem_or_eq_of_mem_set member with member | rfl
      · exact valid bucket member
      · exact extended_bucket before[index] evidence entries (valid _ (List.getElem_mem bound))
          inContext issued (fresh _ (List.getElem_mem bound) inContext) contents

theorem fresh_vote_preserves (before after : Progress) (evidence : Evidence)
    (valid : GateInvariant before) (issued : Issued evidence)
    (fresh : ¬ HasVote before (evidenceContext evidence) evidence.«μερίς»)
    (updated : FreshVote before after evidence) : GateInvariant after := by
  have noParty : ∀ bucket ∈ before.«ψῆφοι».val, bucketContext bucket = evidenceContext evidence →
      evidence.«μερίς» ∉ bucket.2.2.val.map (fun entry => entry.«μερίς») := by
    intro bucket member inContext present
    obtain ⟨other, present, same⟩ := List.mem_map.mp present
    apply fresh
    refine ⟨other, ?_, same⟩
    simpa only [ballots_of_bucket before (evidenceContext evidence) bucket valid.contexts member inContext] using present
  obtain ⟨contexts, buckets⟩ := vote_buckets_invariant before.«ψῆφοι».val after.«ψῆφοι».val evidence
    valid.contexts valid.buckets issued noParty updated.2
  exact ⟨contexts, buckets, by simpa only [updated.1] using valid.completed⟩

theorem vote_preserves (state : Progress) (evidence : Evidence)
    (valid : GateInvariant state) (issued : Issued evidence) (capacity : VoteCapacity state evidence) :
    sourceVote state evidence ⦃ next => GateInvariant next ⦄ := by
  by_cases seen : HasVote state (evidenceContext evidence) evidence.«μερίς»
  · rw [duplicate_vote_noop state evidence seen]
    exact valid
  · apply spec_mono (fresh_vote_exact state evidence seen capacity)
    intro next updated
    exact fresh_vote_preserves state next evidence valid issued seen updated

def InputIssued : Input → Prop
  | .«Ἔνδοξον» evidence => Issued evidence
  | .«Πρότασις» _ _ _ => True

def AdvanceCapacity (state : Progress) : Input → Prop
  | .«Ἔνδοξον» evidence => VoteCapacity state evidence
  | .«Πρότασις» _ _ _ => state.«ἐπιτετελεσμέναι».val.length < Usize.max

theorem advance_preserves (state : Progress) (input : Input) (station : U32)
    (valid : GateInvariant state) (issued : InputIssued input) (capacity : AdvanceCapacity state input) :
    sourceAdvance state station input ⦃ next => GateInvariant next ⦄ := by
  cases input with
  | «Ἔνδοξον» evidence => exact vote_preserves state evidence valid issued capacity
  | «Πρότασις» catalogue proposal rule =>
    apply spec_mono (advance_completion state catalogue proposal rule station capacity)
    intro next updated
    exact completion_preserves_invariant state next (catalogue, proposal) valid updated

end

/-- info: 'Ethos.Verification.Gate.vote_buckets_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_buckets_invariant

/-- info: 'Ethos.Verification.Gate.fresh_vote_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fresh_vote_preserves

/-- info: 'Ethos.Verification.Gate.vote_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_preserves

/-- info: 'Ethos.Verification.Gate.advance_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_preserves

end Ethos.Verification.Gate
