import Ethos.Verification.Selection

open Aeneas Aeneas.Std Result ControlFlow WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Examination

abbrev Receipt := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἐξέτασις».«μαρτυρία».«ἘπαληθευμένηΜαρτυρία»
abbrev Error := ethos.«ἦθος».«λάθη».«ἐξέτασις».«ἘξετάσεωςΛάθος»
abbrev sourceLookup := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«Κατάλογος».«γνωρίζειν»
abbrev lookupLoop := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«Κατάλογος».«γνωρίζειν_loop»
abbrev sourceClassify := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἐξέτασις».«Κατάλογος».«τάξαι_μερίδα»
abbrev sourceIssue := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἐξέτασις».«μαρτυρία».«Κατάλογος».«διακρίνειν»

private theorem lookup_loop_exact (entries : Slice (Key × Tier)) (index : Nat) (key : Key) :
    lookupLoop ⟨entries, index⟩ key = ok ((entries.val.drop index).lookup key) := by
  unfold lookupLoop ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«Κατάλογος».«γνωρίζειν_loop»
  rw [loop]
  unfold ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«Κατάλογος».«γνωρίζειν_loop».body
  by_cases remains : index < entries.val.length
  · have next : core.slice.iter.IteratorSliceIter.next (⟨entries, index⟩ : core.slice.iter.Iter (Key × Tier)) =
        ok (some entries.val[index], ⟨entries, index + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, remains]
      rfl
    rw [next]
    have equality (a b : Key) :
        ethos.«ἦθος».«σφραγίς».«κλεῖδες».«δημοσία».«ΔημοσίαΚλείς».Insts.«CoreCmpPartialEqΔημοσίαΚλείς».eq a b = ok (a == b) := rfl
    simp only [bind_tc_ok, equality]
    rw [List.drop_eq_getElem_cons remains]
    rcases entry : entries.val[index] with ⟨headKey, tier⟩
    by_cases same : headKey = key
    · simp [same]
    · simp [same]
      change lookupLoop ⟨entries, index + 1⟩ key = _
      simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm same), ↓reduceIte] using
        lookup_loop_exact entries (index + 1) key
  · simp [core.slice.iter.IteratorSliceIter.next, remains,
      List.drop_eq_nil_of_le (by omega : entries.val.length ≤ index)]
termination_by entries.val.length - index

theorem lookup_exact (catalogue : Catalogue) (key : Key) :
    sourceLookup catalogue key = ok (catalogue.«τετιμημένοι».val.lookup key) := by
  change lookupLoop ⟨catalogue.«τετιμημένοι», 0⟩ key = _
  simpa using lookup_loop_exact catalogue.«τετιμημένοι» 0 key

theorem classify_exact (catalogue : Catalogue) (key : Key) :
    sourceClassify catalogue key = ok (match catalogue.«τετιμημένοι».val.lookup key with
      | none => core.result.Result.Err (.«ἌγνωστοςΜερίς» : Error)
      | some tier => core.result.Result.Ok tier) := by
  unfold sourceClassify ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἐξέτασις».«Κατάλογος».«τάξαι_μερίδα»
  simp only [lookup_exact]
  cases catalogue.«τετιμημένοι».val.lookup key <;> rfl

-- Ἡ ἀπόδειξις τῆς τάξεως, οὐ τῆς σφραγῖδος· R-26.
theorem issue_exact (catalogue : Catalogue) (receipt : Receipt) :
    sourceIssue catalogue receipt = ok (match catalogue.«τετιμημένοι».val.lookup receipt.«μερίς» with
      | none => core.result.Result.Err (.«ἌγνωστοςΜερίς» : Error)
      | some tier => core.result.Result.Ok
          { «κατάλογος» := catalogue, «πρότασις» := receipt.«πρότασις»,
            «μερίς» := receipt.«μερίς», «τάξις» := tier }) := by
  unfold sourceIssue ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἐξέτασις».«μαρτυρία».«Κατάλογος».«διακρίνειν»
  simp only [classify_exact]
  cases catalogue.«τετιμημένοι».val.lookup receipt.«μερίς» <;> rfl

theorem issue_classified (catalogue : Catalogue) (receipt : Receipt) :
    sourceIssue catalogue receipt ⦃ result => match result with
      | .Err error => error = .«ἌγνωστοςΜερίς» ∧ catalogue.«τετιμημένοι».val.lookup receipt.«μερίς» = none
      | .Ok evidence => Issued evidence ∧ Selected catalogue receipt.«πρότασις» evidence ∧
          evidence.«μερίς» = receipt.«μερίς» ⦄ := by
  rw [issue_exact]
  cases found : catalogue.«τετιμημένοι».val.lookup receipt.«μερίς» with
  | none => exact ⟨rfl, rfl⟩
  | some tier => exact ⟨found, ⟨rfl, rfl⟩, rfl⟩

/-- info: 'Ethos.Verification.Examination.lookup_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lookup_exact

/-- info: 'Ethos.Verification.Examination.classify_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classify_exact

/-- info: 'Ethos.Verification.Examination.issue_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issue_exact

/-- info: 'Ethos.Verification.Examination.issue_classified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms issue_classified

end Ethos.Verification.Examination
