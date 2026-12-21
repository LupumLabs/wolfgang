import Ethos.Verification.GateState

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

inductive VoteBuckets (before : List Bucket) (evidence : Evidence) : List Bucket → Prop where
  | new (entries : alloc.vec.Vec Evidence)
      (absent : evidenceContext evidence ∉ before.map bucketContext)
      (contents : entries.val = [evidence]) :
      VoteBuckets before evidence (before ++ [(evidence.«κατάλογος», evidence.«πρότασις», entries)])
  | existing (index : Nat) (bound : index < before.length) (entries : alloc.vec.Vec Evidence)
      (inContext : bucketContext before[index] = evidenceContext evidence)
      (contents : entries.val = before[index].2.2.val ++ [evidence]) :
      VoteBuckets before evidence (before.set index (before[index].1, before[index].2.1, entries))

def FreshVote (before after : Progress) (evidence : Evidence) : Prop :=
  after.«ἐπιτετελεσμέναι» = before.«ἐπιτετελεσμέναι» ∧
    VoteBuckets before.«ψῆφοι».val evidence after.«ψῆφοι».val

def VoteCapacity (state : Progress) (evidence : Evidence) : Prop :=
  match bucketAt state (evidenceContext evidence) with
  | none => state.«ψῆφοι».val.length < Usize.max
  | some bucket => bucket.2.2.val.length < Usize.max

noncomputable section
open Classical

theorem vector_index_mut {T : Type} (entries : alloc.vec.Vec T) (index : Usize)
    (bound : index.val < entries.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) entries index =
      ok (entries.val[index.val], alloc.vec.Vec.set entries index) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨value, back⟩, run, same, write⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec entries index bound)
  simpa only [same, write] using run

theorem fresh_vote_exact (state : Progress) (evidence : Evidence)
    (fresh : ¬ HasVote state (evidenceContext evidence) evidence.«μερίς»)
    (capacity : VoteCapacity state evidence) :
    sourceVote state evidence ⦃ next => FreshVote state next evidence ⦄ := by
  have query := vote_query state (evidenceContext evidence) evidence.«μερίς»
  unfold sourceVoted evidenceContext at query
  unfold evidenceContext at fresh
  unfold sourceVote ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ψηφίζειν»
  simp only [ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«κατάλογος»,
    ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«πρότασις»,
    ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«μερίς», bind_tc_ok,
    query, fresh, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨position, lookup, found⟩ := spec_imp_exists (position_exact state (evidenceContext evidence))
  unfold sourcePosition evidenceContext at lookup
  rw [lookup, bind_tc_ok]
  cases position with
  | none =>
    have absent : bucketAt state (evidenceContext evidence) = none := by
      simpa only [Position, List.drop_zero, bucketAt] using found
    have spare : state.«ψῆφοι».val.length < Usize.max := by simpa only [VoteCapacity, absent] using capacity
    simp only [catalogue_clone, evidence_clone, bind_tc_ok]
    step as ⟨literal, literalValue⟩
    step as ⟨buckets, appended⟩
    refine ⟨rfl, ?_⟩
    rw [appended]
    apply VoteBuckets.new
    · exact bucket_lookup_absent state (evidenceContext evidence) absent
    · simp only [literalValue]
      rfl
  | some index =>
    obtain ⟨bound, _, found, _⟩ := found
    have chosen : bucketAt state (evidenceContext evidence) = some state.«ψῆφοι».val[index.val] := by
      simpa only [List.drop_zero, bucketAt] using found
    have inContext := (bucket_lookup_member state (evidenceContext evidence) _ chosen).2
    have spare : state.«ψῆφοι».val[index.val].2.2.val.length < Usize.max := by
      simpa only [VoteCapacity, chosen] using capacity
    simp only [vector_index_mut _ _ bound, bind_tc_ok]
    rcases old : state.«ψῆφοι».val[index.val] with ⟨catalogue, proposal, entries⟩
    simp only [evidence_clone, bind_tc_ok]
    step as ⟨ballots, appended⟩
    refine ⟨rfl, ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    have replacement := VoteBuckets.existing (before := state.«ψῆφοι».val) (evidence := evidence)
      index.val bound ballots inContext (by simpa only [old] using appended)
    simpa only [old] using replacement

end

/-- info: 'Ethos.Verification.Gate.vector_index_mut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vector_index_mut

/-- info: 'Ethos.Verification.Gate.fresh_vote_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fresh_vote_exact

end Ethos.Verification.Gate
