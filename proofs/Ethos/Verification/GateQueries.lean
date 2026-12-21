import Ethos.Verification.EvidenceOrder

open Aeneas Aeneas.Std Result ControlFlow WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

abbrev Progress := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ΠρόοδοςΚυρώσεως»
abbrev Input := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«εἰσφερόμενον».«Εἰσφερόμενον»
abbrev Context := Catalogue × Proposal
abbrev Bucket := Catalogue × Proposal × alloc.vec.Vec Evidence
abbrev sourceAdvance := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως».Insts.«MinervaMetisGateGateΕἰσφερόμενονΠρόοδοςΚυρώσεως».advance
abbrev sourceEmpty := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ΠρόοδοςΚυρώσεως».Insts.CoreDefaultDefault.default
abbrev sourceComplete := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ἐπιτέλεσις».«ΠρόοδοςΚυρώσεως».«ἐπιτελεῖν»
abbrev sourceCompleted := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ἐπιτέλεσις».«ΠρόοδοςΚυρώσεως».«ἐπιτετελεσμένη»
abbrev completionBody := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ἐπιτέλεσις».«ΠρόοδοςΚυρώσεως».«ἐπιτετελεσμένη_loop».body
abbrev catalogueClone := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«Κατάλογος».Insts.CoreCloneClone.clone
abbrev evidenceClone := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».Insts.CoreCloneClone.clone
abbrev evidenceEq := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».Insts.«CoreCmpPartialEqἜνδοξον».eq
abbrev tierEq := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Τάξις».Insts.«CoreCmpPartialEqΤάξις».eq
abbrev keyEq := ethos.«ἦθος».«σφραγίς».«κλεῖδες».«δημοσία».«ΔημοσίαΚλείς».Insts.«CoreCmpPartialEqΔημοσίαΚλείς».eq

noncomputable section
open Classical

private theorem decides_value (result : Result Bool) (proposition : Prop)
    (specification : result ⦃ b => b ↔ proposition ⦄) : result = ok (decide proposition) := by
  obtain ⟨b, run, answer⟩ := spec_imp_exists specification
  rw [run]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa using answer)

theorem catalogue_value (left right : Catalogue) : catalogueEq left right = ok (decide (left = right)) :=
  decides_value _ _ (catalogue_equality left right)

theorem proposal_value (left right : Proposal) : proposalEq left right = ok (decide (left = right)) :=
  decides_value _ _ (proposal_equality left right)

theorem catalogue_clone (catalogue : Catalogue) : catalogueClone catalogue = ok catalogue := rfl

theorem evidence_clone (evidence : Evidence) : evidenceClone evidence = ok evidence := rfl

theorem evidence_equality (left right : Evidence) : evidenceEq left right = ok (decide (left = right)) := by
  have tiers (a b : Tier) : tierEq a b = ok (decide (a = b)) := by
    cases a <;> cases b <;>
      simp [tierEq, ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Τάξις».Insts.«CoreCmpPartialEqΤάξις».eq,
        ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Τάξις».read_discriminant]
  have keys (a b : Key) : keyEq a b = ok (decide (a = b)) := by
    change ok (a == b) = _
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp)
  unfold evidenceEq ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».Insts.«CoreCmpPartialEqἜνδοξον».eq
  simp only [catalogue_value, proposal_value, keys, tiers, bind_tc_ok, decide_eq_true_eq]
  cases left
  cases right
  simp [ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».mk.injEq]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem slice_any {T : Type}
    (body : core.slice.iter.Iter T → Result (ControlFlow (core.slice.iter.Iter T) Bool))
    (predicate : T → Bool)
    (step : ∀ (entries : Slice T) index, body ⟨entries, index⟩ =
      if h : index < entries.val.length then
        ok (if predicate entries.val[index] then done true else cont ⟨entries, index + 1⟩)
      else ok (done false))
    (entries : Slice T) (index : Nat) :
    loop body ⟨entries, index⟩ = ok ((entries.val.drop index).any predicate) := by
  rw [loop, step]
  by_cases remains : index < entries.val.length
  · simp only [remains, ↓reduceDIte]
    cases hit : predicate entries.val[index] with
    | true =>
      simp only [↓reduceIte]
      rw [List.drop_eq_getElem_cons remains]
      simp only [List.any_cons, hit, Bool.true_or]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [slice_any body predicate step entries (index + 1), List.drop_eq_getElem_cons remains]
      simp only [List.any_cons, hit, Bool.false_or]
  · simp only [remains, ↓reduceDIte]
    rw [List.drop_eq_nil_of_le (by omega : entries.val.length ≤ index)]
    rfl
termination_by entries.val.length - index

theorem completion_query (state : Progress) (catalogue : Catalogue) (proposal : Proposal) :
    sourceCompleted state catalogue proposal = ok (decide ((catalogue, proposal) ∈ state.«ἐπιτετελεσμέναι».val)) := by
  unfold sourceCompleted ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ἐπιτέλεσις».«ΠρόοδοςΚυρώσεως».«ἐπιτετελεσμένη»
  simp only [ethos.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    core.slice.Slice.iter, bind_tc_ok]
  unfold ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ἐπιτέλεσις».«ΠρόοδοςΚυρώσεως».«ἐπιτετελεσμένη_loop»
  have body : ∀ (entries : Slice Context) index, completionBody catalogue proposal ⟨entries, index⟩ =
      if h : index < entries.val.length then
        ok (if entries.val[index] = (catalogue, proposal) then done true else cont ⟨entries, index + 1⟩)
      else ok (done false) := by
    intro entries index
    unfold completionBody ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ἐπιτέλεσις».«ΠρόοδοςΚυρώσεως».«ἐπιτετελεσμένη_loop».body
    by_cases remains : index < entries.val.length
    · have read : core.slice.iter.IteratorSliceIter.next ⟨entries, index⟩ =
          ok (some entries.val[index], ⟨entries, index + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next, remains]
        rfl
      rw [read, bind_tc_ok]
      rcases pair : entries.val[index] with ⟨c, p⟩
      simp only [catalogue_value, proposal_value, bind_tc_ok, decide_eq_true_eq, remains, ↓reduceDIte,
        pair, Prod.mk.injEq]
      by_cases first : c = catalogue <;> by_cases second : p = proposal <;> simp [first, second]
    · simp [core.slice.iter.IteratorSliceIter.next, remains]
  have run := slice_any (completionBody catalogue proposal)
    (fun context => decide (context = (catalogue, proposal)))
    (fun entries index => by simpa only [decide_eq_true_eq] using body entries index)
    (alloc.vec.Vec.deref state.«ἐπιτετελεσμέναι») 0
  rw [run]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [List.any_eq_true, alloc.vec.Vec.deref])

end

/-- info: 'Ethos.Verification.Gate.catalogue_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms catalogue_value

/-- info: 'Ethos.Verification.Gate.proposal_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposal_value

/-- info: 'Ethos.Verification.Gate.catalogue_clone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms catalogue_clone

/-- info: 'Ethos.Verification.Gate.evidence_clone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evidence_clone

/-- info: 'Ethos.Verification.Gate.evidence_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evidence_equality

/-- info: 'Ethos.Verification.Gate.slice_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_any

/-- info: 'Ethos.Verification.Gate.completion_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_query

end Ethos.Verification.Gate
