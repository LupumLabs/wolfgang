import Ethos.Verification.GateInvariant

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

def RecordedIn (buckets : List Bucket) (context : Context) (evidence : Evidence) : Prop :=
  ∃ bucket ∈ buckets, bucketContext bucket = context ∧ evidence ∈ bucket.2.2.val

def VoteEffect (before after : Progress) (evidence : Evidence) : Prop :=
  after.«ἐπιτετελεσμέναι» = before.«ἐπιτετελεσμέναι» ∧
    ∀ context query, Recorded after context query ↔
      (context = evidenceContext evidence ∧ query = evidence) ∨ Recorded before context query

noncomputable section
open Classical

private theorem records_cons (bucket : Bucket) (rest : List Bucket) (context : Context) (evidence : Evidence) :
    RecordedIn (bucket :: rest) context evidence ↔
      (bucketContext bucket = context ∧ evidence ∈ bucket.2.2.val) ∨ RecordedIn rest context evidence := by
  simp [RecordedIn]

private theorem replaced_records (before : List Bucket) (index : Nat) (bound : index < before.length)
    (evidence : Evidence) (entries : alloc.vec.Vec Evidence)
    (inContext : bucketContext before[index] = evidenceContext evidence)
    (contents : entries.val = before[index].2.2.val ++ [evidence]) (context : Context) (query : Evidence) :
    RecordedIn (before.set index (before[index].1, before[index].2.1, entries)) context query ↔
      (context = evidenceContext evidence ∧ query = evidence) ∨ RecordedIn before context query := by
  induction before generalizing index with
  | nil => simp at bound
  | cons bucket rest ih =>
    cases index with
    | zero =>
      simp only [List.getElem_cons_zero] at inContext contents ⊢
      simp only [List.set_cons_zero, records_cons, contents, List.mem_append, List.mem_singleton]
      change ((bucketContext bucket = context ∧ (query ∈ bucket.2.2.val ∨ query = evidence)) ∨
        RecordedIn rest context query) ↔ _
      rw [inContext]
      tauto
    | succ index =>
      simp only [List.getElem_cons_succ] at inContext contents ⊢
      have bound : index < rest.length := by simpa using bound
      simp only [List.set_cons_succ, records_cons]
      rw [ih index bound inContext contents]
      tauto

private theorem vote_buckets_records (before after : List Bucket) (evidence : Evidence)
    (updated : VoteBuckets before evidence after) (context : Context) (query : Evidence) :
    RecordedIn after context query ↔
      (context = evidenceContext evidence ∧ query = evidence) ∨ RecordedIn before context query := by
  cases updated with
  | new entries absent contents =>
    simp only [RecordedIn, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, contents,
      List.mem_singleton, bucketContext, evidenceContext]
    simp only [eq_comm, or_comm]
  | existing index bound entries inContext contents =>
    exact replaced_records _ index bound evidence entries inContext contents context query

theorem fresh_vote_effect (before after : Progress) (evidence : Evidence)
    (updated : FreshVote before after evidence) : VoteEffect before after evidence := by
  refine ⟨updated.1, ?_⟩
  intro context query
  exact vote_buckets_records _ _ evidence updated.2 context query

theorem issued_context_key_unique (left right : Evidence)
    (leftIssued : Issued left) (rightIssued : Issued right)
    (context : evidenceContext left = evidenceContext right) (key : left.«μερίς» = right.«μερίς») :
    left = right := by
  have fields : left.«κατάλογος» = right.«κατάλογος» ∧ left.«πρότασις» = right.«πρότασις» :=
    Prod.mk.inj context
  have tier := selected_tier_unique right.«κατάλογος» right.«πρότασις» left right
    leftIssued rightIssued fields ⟨rfl, rfl⟩ key
  cases left
  cases right
  simp_all only

theorem present_party_records (state : Progress) (evidence : Evidence)
    (valid : GateInvariant state) (issued : Issued evidence)
    (seen : HasVote state (evidenceContext evidence) evidence.«μερίς») :
    Recorded state (evidenceContext evidence) evidence := by
  obtain ⟨other, member, key⟩ := seen
  obtain ⟨bucket, present, inContext, member⟩ :=
    (queried_iff_recorded state (evidenceContext evidence) other valid.contexts).mp member
  have bucketValid := valid.buckets bucket present
  have same := issued_context_key_unique other evidence (bucketValid.issued other member) issued
    ((bucketValid.inContext other member).trans inContext) key
  subst other
  exact ⟨bucket, present, inContext, member⟩

theorem vote_effect (state : Progress) (evidence : Evidence)
    (valid : GateInvariant state) (issued : Issued evidence) (capacity : VoteCapacity state evidence) :
    sourceVote state evidence ⦃ next => GateInvariant next ∧ VoteEffect state next evidence ⦄ := by
  by_cases seen : HasVote state (evidenceContext evidence) evidence.«μερίς»
  · rw [duplicate_vote_noop state evidence seen]
    refine ⟨valid, rfl, ?_⟩
    intro context query
    have present := present_party_records state evidence valid issued seen
    constructor
    · exact Or.inr
    · rintro (⟨rfl, rfl⟩ | member)
      · exact present
      · exact member
  · apply spec_mono (fresh_vote_exact state evidence seen capacity)
    intro next updated
    exact ⟨fresh_vote_preserves state next evidence valid issued seen updated,
      fresh_vote_effect state next evidence updated⟩

end

/-- info: 'Ethos.Verification.Gate.fresh_vote_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fresh_vote_effect

/-- info: 'Ethos.Verification.Gate.issued_context_key_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issued_context_key_unique

/-- info: 'Ethos.Verification.Gate.present_party_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms present_party_records

/-- info: 'Ethos.Verification.Gate.vote_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_effect

end Ethos.Verification.Gate
