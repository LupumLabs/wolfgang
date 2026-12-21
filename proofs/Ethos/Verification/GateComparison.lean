import Ethos.Verification.GateState

open Aeneas Aeneas.Std Result ControlFlow WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

abbrev includedBody := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«περιέχει_ἔνδοξα_loop».body
abbrev sourceIncluded := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«περιέχει_ἔνδοξα»
abbrev votesIncludedBody := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ψῆφοι_ἐν_loop».body
abbrev sourceVotesIncluded := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ψῆφοι_ἐν»
abbrev completedIncludedBody := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ἐπιτελέσεις_ἐν_loop».body
abbrev sourceCompletedIncluded := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ἐπιτελέσεις_ἐν»
abbrev sourceContains := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«περιέχεται_ἐν»
abbrev sourceEqual := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ΠρόοδοςΚυρώσεως».Insts.«CoreCmpPartialEqΠρόοδοςΚυρώσεως».eq
abbrev sourceCompare := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ΠρόοδοςΚυρώσεως».Insts.«CoreCmpPartialOrdΠρόοδοςΚυρώσεως».partial_cmp

def InformationLE (left right : Progress) : Prop :=
  (∀ context ∈ left.«ἐπιτετελεσμέναι».val, context ∈ right.«ἐπιτετελεσμέναι».val) ∧
    ∀ context evidence, Recorded left context evidence → Recorded right context evidence

def SameInformation (left right : Progress) : Prop := InformationLE left right ∧ InformationLE right left

noncomputable section
open Classical

theorem slice_all {T : Type}
    (body : core.slice.iter.Iter T → Result (ControlFlow (core.slice.iter.Iter T) Bool))
    (predicate : T → Bool)
    (step : ∀ (entries : Slice T) index, body ⟨entries, index⟩ =
      if h : index < entries.val.length then
        ok (if predicate entries.val[index] then cont ⟨entries, index + 1⟩ else done false)
      else ok (done true))
    (entries : Slice T) (index : Nat) :
    loop body ⟨entries, index⟩ = ok ((entries.val.drop index).all predicate) := by
  rw [loop, step]
  by_cases remains : index < entries.val.length
  · simp only [remains, ↓reduceDIte]
    cases hit : predicate entries.val[index] with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.drop_eq_getElem_cons remains]
      simp only [List.all_cons, hit, Bool.false_and]
    | true =>
      simp only [↓reduceIte]
      rw [slice_all body predicate step entries (index + 1), List.drop_eq_getElem_cons remains]
      simp only [List.all_cons, hit, Bool.true_and]
  · simp only [remains, ↓reduceDIte]
    rw [List.drop_eq_nil_of_le (by omega : entries.val.length ≤ index)]
    rfl
termination_by entries.val.length - index

private theorem evidence_contains (entries : Slice Evidence) (evidence : Evidence) :
    core.slice.Slice.contains
      ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».Insts.«CoreCmpPartialEqἜνδοξον»
      entries evidence = ok (decide (evidence ∈ entries.val)) := by
  change List.anyM (fun entry => evidenceEq evidence entry) entries.val = _
  induction entries.val with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.anyM_cons]
    rw [evidence_equality]
    simp only [bind_tc_ok]
    rw [ih]
    by_cases same : evidence = entry
    · simp [same]
      rfl
    · simp [same]

private theorem slice_next (entries : Slice Evidence) (index : Nat) (bound : index < entries.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨entries, index⟩ =
      ok (some entries.val[index], ⟨entries, index + 1⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, bound]
  rfl

theorem ballots_included (state : Progress) (context : Context) (entries : Slice Evidence) :
    sourceIncluded state context.1 context.2 entries =
      ok (decide (∀ evidence ∈ entries.val, evidence ∈ ballotsAt state context)) := by
  have body (own : Slice Evidence) : ∀ (entries : Slice Evidence) index,
      includedBody own ⟨entries, index⟩ =
        if h : index < entries.val.length then
          ok (if entries.val[index] ∈ own.val then cont ⟨entries, index + 1⟩ else done false)
        else ok (done true) := by
    intro entries index
    unfold includedBody ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«περιέχει_ἔνδοξα_loop».body
    by_cases remains : index < entries.val.length
    · rw [slice_next entries index remains, bind_tc_ok]
      simp only [evidence_contains, bind_tc_ok, remains, ↓reduceDIte, decide_eq_true_eq]
      split <;> simp_all
    · simp [core.slice.iter.IteratorSliceIter.next, remains]
  obtain ⟨own, lookup, contents⟩ := spec_imp_exists (ballots_query state context)
  unfold sourceIncluded ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«περιέχει_ἔνδοξα»
  unfold sourceBallots at lookup
  rw [lookup, bind_tc_ok]
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  unfold ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«περιέχει_ἔνδοξα_loop»
  have run := slice_all (includedBody own) (fun evidence => decide (evidence ∈ own.val))
    (fun entries index => by simpa only [decide_eq_true_eq] using body own entries index) entries 0
  rw [run]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true, contents])

theorem completed_included (left right : Progress) :
    sourceCompletedIncluded left right =
      ok (decide (∀ context ∈ left.«ἐπιτετελεσμέναι».val, context ∈ right.«ἐπιτετελεσμέναι».val)) := by
  have body : ∀ (entries : Slice Context) index, completedIncludedBody right ⟨entries, index⟩ =
      if h : index < entries.val.length then
        ok (if entries.val[index] ∈ right.«ἐπιτετελεσμέναι».val then cont ⟨entries, index + 1⟩ else done false)
      else ok (done true) := by
    intro entries index
    unfold completedIncludedBody ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ἐπιτελέσεις_ἐν_loop».body
    by_cases remains : index < entries.val.length
    · have read : core.slice.iter.IteratorSliceIter.next ⟨entries, index⟩ =
          ok (some entries.val[index], ⟨entries, index + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next, remains]
        rfl
      rw [read, bind_tc_ok]
      simp only [remains, ↓reduceDIte]
      rcases entries.val[index] with ⟨catalogue, proposal⟩
      simp only [completion_query, bind_tc_ok, decide_eq_true_eq]
      split <;> simp_all
    · simp [core.slice.iter.IteratorSliceIter.next, remains]
  unfold sourceCompletedIncluded ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ἐπιτελέσεις_ἐν»
  simp only [ethos.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    core.slice.Slice.iter, bind_tc_ok]
  unfold ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ἐπιτελέσεις_ἐν_loop»
  have run := slice_all (completedIncludedBody right) (fun context => decide (context ∈ right.«ἐπιτετελεσμέναι».val))
    (fun entries index => by simpa using body entries index)
    (alloc.vec.Vec.deref left.«ἐπιτετελεσμέναι») 0
  rw [run]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true, alloc.vec.Vec.deref])

theorem votes_included (left right : Progress) :
    sourceVotesIncluded left right = ok (decide (∀ bucket ∈ left.«ψῆφοι».val,
      ∀ evidence ∈ bucket.2.2.val, evidence ∈ ballotsAt right (bucketContext bucket))) := by
  let predicate : Bucket → Bool := fun bucket =>
    decide (∀ evidence ∈ bucket.2.2.val, evidence ∈ ballotsAt right (bucketContext bucket))
  have body : ∀ (entries : Slice Bucket) index, votesIncludedBody right ⟨entries, index⟩ =
      if h : index < entries.val.length then
        ok (if predicate entries.val[index] then cont ⟨entries, index + 1⟩ else done false)
      else ok (done true) := by
    intro entries index
    unfold votesIncludedBody ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ψῆφοι_ἐν_loop».body
    by_cases remains : index < entries.val.length
    · have read : core.slice.iter.IteratorSliceIter.next ⟨entries, index⟩ =
          ok (some entries.val[index], ⟨entries, index + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next, remains]
        rfl
      rw [read, bind_tc_ok]
      simp only [remains, ↓reduceDIte]
      rcases entries.val[index] with ⟨catalogue, proposal, ballots⟩
      change (do let included ← sourceIncluded right catalogue proposal (alloc.vec.Vec.deref ballots)
                 if included then ok (cont (⟨entries, index + 1⟩ : core.slice.iter.Iter Bucket))
                 else ok (done false)) = _
      have included := ballots_included right (catalogue, proposal) (alloc.vec.Vec.deref ballots)
      rw [included, bind_tc_ok]
      simp only [predicate, alloc.vec.Vec.deref, decide_eq_true_eq, bucketContext]
      split <;> simp_all
    · simp [core.slice.iter.IteratorSliceIter.next, remains]
  unfold sourceVotesIncluded ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ψῆφοι_ἐν»
  simp only [ethos.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    core.slice.Slice.iter, bind_tc_ok]
  unfold ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«ψῆφοι_ἐν_loop»
  have run := slice_all (votesIncludedBody right) predicate body
    (alloc.vec.Vec.deref left.«ψῆφοι») 0
  rw [run]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true, alloc.vec.Vec.deref, predicate])

theorem contains_information (left right : Progress)
    (unique : (right.«ψῆφοι».val.map bucketContext).Nodup) :
    sourceContains left right = ok (decide (InformationLE left right)) := by
  have votes : (∀ bucket ∈ left.«ψῆφοι».val,
      ∀ evidence ∈ bucket.2.2.val, evidence ∈ ballotsAt right (bucketContext bucket)) ↔
      ∀ context evidence, Recorded left context evidence → Recorded right context evidence := by
    constructor
    · intro included context evidence ⟨bucket, member, inContext, present⟩
      apply (queried_iff_recorded right context evidence unique).mp
      rw [← inContext]
      exact included bucket member evidence present
    · intro included bucket member evidence present
      apply (queried_iff_recorded right (bucketContext bucket) evidence unique).mpr
      exact included _ _ ⟨bucket, member, rfl, present⟩
  unfold sourceContains ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«τάξις».«ΠρόοδοςΚυρώσεως».«περιέχεται_ἐν»
  simp only [completed_included, votes_included, bind_tc_ok, decide_eq_true_eq]
  by_cases complete : ∀ context ∈ left.«ἐπιτετελεσμέναι».val, context ∈ right.«ἐπιτετελεσμέναι».val <;>
    simp_all [InformationLE]
  obtain ⟨catalogue, proposal, present, absent⟩ := complete
  have missing : ¬ ∀ catalogue proposal, (catalogue, proposal) ∈ left.«ἐπιτετελεσμέναι».val →
      (catalogue, proposal) ∈ right.«ἐπιτετελεσμέναι».val := fun h => absent (h catalogue proposal present)
  simp only [missing, ↓reduceIte, decide_false, Bool.false_and]

theorem equal_information (left right : Progress)
    (leftUnique : (left.«ψῆφοι».val.map bucketContext).Nodup)
    (rightUnique : (right.«ψῆφοι».val.map bucketContext).Nodup) :
    sourceEqual left right = ok (decide (SameInformation left right)) := by
  unfold sourceEqual ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ΠρόοδοςΚυρώσεως».Insts.«CoreCmpPartialEqΠρόοδοςΚυρώσεως».eq
  simp only [contains_information left right rightUnique, contains_information right left leftUnique,
    bind_tc_ok, decide_eq_true_eq]
  by_cases forward : InformationLE left right <;> simp [forward, SameInformation]

theorem compare_information (left right : Progress)
    (leftUnique : (left.«ψῆφοι».val.map bucketContext).Nodup)
    (rightUnique : (right.«ψῆφοι».val.map bucketContext).Nodup) :
    sourceCompare left right = ok
      (if InformationLE left right then
        if InformationLE right left then some Ordering.eq else some Ordering.lt
      else if InformationLE right left then some Ordering.gt else none) := by
  unfold sourceCompare ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ΠρόοδοςΚυρώσεως».Insts.«CoreCmpPartialOrdΠρόοδοςΚυρώσεως».partial_cmp
  simp only [contains_information left right rightUnique, contains_information right left leftUnique,
    bind_tc_ok, decide_eq_true_eq]
  by_cases forward : InformationLE left right <;>
    by_cases backward : InformationLE right left <;> simp [forward, backward]

theorem information_refl (state : Progress) : InformationLE state state :=
  ⟨fun _ member => member, fun _ _ member => member⟩

theorem information_trans (first middle last : Progress)
    (left : InformationLE first middle) (right : InformationLE middle last) : InformationLE first last :=
  ⟨fun context member => right.1 context (left.1 context member),
    fun context evidence member => right.2 context evidence (left.2 context evidence member)⟩

end

/-- info: 'Ethos.Verification.Gate.slice_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_all

/-- info: 'Ethos.Verification.Gate.ballots_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ballots_included

/-- info: 'Ethos.Verification.Gate.completed_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completed_included

/-- info: 'Ethos.Verification.Gate.votes_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms votes_included

/-- info: 'Ethos.Verification.Gate.contains_information' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contains_information

/-- info: 'Ethos.Verification.Gate.equal_information' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms equal_information

/-- info: 'Ethos.Verification.Gate.compare_information' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compare_information

/-- info: 'Ethos.Verification.Gate.information_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms information_refl

/-- info: 'Ethos.Verification.Gate.information_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms information_trans

end Ethos.Verification.Gate
