import Ethos.Verification.GateObservations

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

structure BucketInvariant (bucket : Bucket) : Prop where
  distinct : (bucket.2.2.val.map (fun evidence => evidence.«μερίς»)).Nodup
  inContext : ∀ evidence ∈ bucket.2.2.val, evidenceContext evidence = bucketContext bucket
  issued : ∀ evidence ∈ bucket.2.2.val, Issued evidence

structure GateInvariant (state : Progress) : Prop where
  contexts : (state.«ψῆφοι».val.map bucketContext).Nodup
  buckets : ∀ bucket ∈ state.«ψῆφοι».val, BucketInvariant bucket
  completed : state.«ἐπιτετελεσμέναι».val.Nodup

def Recorded (state : Progress) (context : Context) (evidence : Evidence) : Prop :=
  ∃ bucket ∈ state.«ψῆφοι».val, bucketContext bucket = context ∧ evidence ∈ bucket.2.2.val

noncomputable section
open Classical

theorem unique_bucket_lookup (buckets : List Bucket) (unique : (buckets.map bucketContext).Nodup)
    (bucket : Bucket) (member : bucket ∈ buckets) :
    buckets.find? (matchesContext (bucketContext bucket)) = some bucket := by
  induction buckets with
  | nil => simp at member
  | cons first rest ih =>
    obtain ⟨absent, unique⟩ : bucketContext first ∉ rest.map bucketContext ∧
        (rest.map bucketContext).Nodup := by simpa using unique
    rcases List.mem_cons.mp member with same | member
    · subst bucket
      simp [matchesContext]
    · have different : bucketContext first ≠ bucketContext bucket := by
        intro equal
        exact absent (List.mem_map.mpr ⟨bucket, member, equal.symm⟩)
      simp only [List.find?_cons, matchesContext, different]
      exact ih unique member

theorem bucket_lookup_member (state : Progress) (context : Context) (bucket : Bucket)
    (found : bucketAt state context = some bucket) :
    bucket ∈ state.«ψῆφοι».val ∧ bucketContext bucket = context := by
  obtain ⟨matched, preceding, suffix, split, _⟩ := List.find?_eq_some_iff_append.mp found
  refine ⟨?_, by simpa only [matchesContext, decide_eq_true_eq] using matched⟩
  simp [split]

theorem bucket_lookup_absent (state : Progress) (context : Context)
    (absent : bucketAt state context = none) : context ∉ state.«ψῆφοι».val.map bucketContext := by
  intro member
  obtain ⟨bucket, member, equal⟩ := List.mem_map.mp member
  have noMatch := List.find?_eq_none.mp absent bucket member
  exact noMatch (by simp [matchesContext, equal])

theorem ballots_of_bucket (state : Progress) (context : Context) (bucket : Bucket)
    (unique : (state.«ψῆφοι».val.map bucketContext).Nodup)
    (member : bucket ∈ state.«ψῆφοι».val) (inContext : bucketContext bucket = context) :
    ballotsAt state context = bucket.2.2.val := by
  have found := unique_bucket_lookup state.«ψῆφοι».val unique bucket member
  rw [inContext] at found
  simp [ballotsAt, bucketAt, found]

theorem queried_iff_recorded (state : Progress) (context : Context) (evidence : Evidence)
    (unique : (state.«ψῆφοι».val.map bucketContext).Nodup) :
    evidence ∈ ballotsAt state context ↔ Recorded state context evidence := by
  constructor
  · intro member
    cases found : bucketAt state context with
    | none => simp [ballotsAt, found] at member
    | some bucket =>
      obtain ⟨present, inContext⟩ := bucket_lookup_member state context bucket found
      exact ⟨bucket, present, inContext, by simpa [ballotsAt, found] using member⟩
  · rintro ⟨bucket, member, inContext, present⟩
    simpa only [ballots_of_bucket state context bucket unique member inContext] using present

theorem empty_gate_invariant : sourceEmpty ⦃ state => GateInvariant state ⦄ := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.nodup_nil
  · intro bucket member
    exact False.elim (List.not_mem_nil member)
  · exact List.nodup_nil

theorem completion_preserves_invariant (before after : Progress) (context : Context)
    (valid : GateInvariant before) (updated : Completion before after context) : GateInvariant after := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [updated.1] using valid.contexts
  · simpa only [updated.1] using valid.buckets
  · rw [updated.2]
    split
    · exact valid.completed
    · rename_i absent
      simp only [List.nodup_append, valid.completed, List.nodup_singleton, true_and]
      intro a member b singleton equal
      simp only [List.mem_singleton] at singleton
      exact absent (by simpa only [equal, singleton] using member)

theorem queried_issued (state : Progress) (context : Context) (valid : GateInvariant state) :
    IssuedAt context.1 context.2 (ballotsAt state context) := by
  intro evidence member _
  obtain ⟨bucket, present, _, member⟩ := (queried_iff_recorded state context evidence valid.contexts).mp member
  exact (valid.buckets bucket present).issued evidence member

end

/-- info: 'Ethos.Verification.Gate.unique_bucket_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unique_bucket_lookup

/-- info: 'Ethos.Verification.Gate.bucket_lookup_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bucket_lookup_member

/-- info: 'Ethos.Verification.Gate.bucket_lookup_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bucket_lookup_absent

/-- info: 'Ethos.Verification.Gate.ballots_of_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ballots_of_bucket

/-- info: 'Ethos.Verification.Gate.queried_iff_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms queried_iff_recorded

/-- info: 'Ethos.Verification.Gate.empty_gate_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_gate_invariant

/-- info: 'Ethos.Verification.Gate.completion_preserves_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_preserves_invariant

/-- info: 'Ethos.Verification.Gate.queried_issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms queried_issued

end Ethos.Verification.Gate
