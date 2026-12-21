import Ethos.Verification.Selection

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Ethos.Verification.Ratification

inductive Traverses {I : Type} (iterator : Iterator I) : I → List Evidence → Prop where
  | nil {cursor next} (run : iterator.next cursor = ok (none, next)) :
      Traverses iterator cursor []
  | cons {cursor next evidence rest}
      (run : iterator.next cursor = ok (some evidence, next))
      (tail : Traverses iterator next rest) : Traverses iterator cursor (evidence :: rest)

def countList (rule : Rule) (state : Count) : List Evidence → Result Count
  | [] => ok state
  | evidence :: rest => do
      let next ← step state rule evidence
      countList rule next rest

def Covers (initial : Count) (entries : List Evidence) (final : Count) : Prop :=
  ∀ key, key ∈ final.«μερίδες».val ↔
    key ∈ initial.«μερίδες».val ∨ key ∈ entries.map (fun entry => entry.«μερίς»)

theorem countList_preserves (rule : Rule) (state : Count) (entries : List Evidence)
    (valid : Invariant state)
    (capacity : state.«μερίδες».val.length + entries.length ≤ Usize.max) :
    countList rule state entries ⦃ final =>
      Invariant final ∧ final.«μερίδες».val.length ≤ state.«μερίδες».val.length + entries.length ∧
        Covers state entries final ⦄ := by
  induction entries generalizing state with
  | nil => simpa [countList, spec_ok, Covers] using valid
  | cons entry rest ih =>
    simp only [List.length_cons] at capacity
    have spare : state.«μερίδες».val.length < Usize.max := by omega
    unfold countList
    by_cases seen : entry.«μερίς» ∈ state.«μερίδες».val
    · rw [duplicate_noop state rule entry seen, bind_tc_ok]
      apply spec_mono (ih state valid (by omega))
      intro final result
      refine ⟨result.1, by have := result.2.1; simp only [List.length_cons]; omega, ?_⟩
      intro key
      have covered := result.2.2 key
      simp only [List.map_cons, List.mem_cons]
      have known : key = entry.«μερίς» → key ∈ state.«μερίδες».val := by intro equal; simpa [equal] using seen
      tauto
    · obtain ⟨next, run, added⟩ := spec_imp_exists (fresh_step state rule entry seen spare valid.2)
      rw [run, bind_tc_ok]
      have length : next.«μερίδες».val.length = state.«μερίδες».val.length + 1 := by simp [added.1]
      apply spec_mono (ih next (fresh_invariant state next rule entry valid seen added) (by
        rw [length]; omega))
      intro final result
      refine ⟨result.1, by have := result.2.1; simp only [List.length_cons]; omega, ?_⟩
      intro key
      have covered := result.2.2 key
      simp only [added.1, List.mem_append, List.mem_singleton] at covered
      simp only [List.map_cons, List.mem_cons]
      tauto

noncomputable section
open Classical

def selected (catalogue : Catalogue) (proposal : Proposal) (evidence : List Evidence) : List Evidence :=
  evidence.filter (fun entry => decide (Selected catalogue proposal entry))

private theorem loop_unroll {I : Type} (iterator : Iterator I) (rule : Rule)
    (catalogue : Catalogue) (proposal : Proposal) (cursor : I) (state : Count) :
    sourceLoop iterator cursor rule catalogue proposal state =
      (match sourceBody iterator rule catalogue proposal cursor state with
       | ok (.done final) => ok final
       | ok (.cont (next, updated)) => sourceLoop iterator next rule catalogue proposal updated
       | fail error => fail error
       | div => div) := by
  unfold sourceLoop ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«κρίσις».«ΚανὼνΚυρώσεως».«μετρεῖν_loop»
  rw [loop]
  simp only
  unfold sourceBody
  cases h : ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«κρίσις».«ΚανὼνΚυρώσεως».«μετρεῖν_loop».body iterator rule catalogue proposal cursor state with
  | fail error => rfl
  | div => rfl
  | ok control =>
    cases control with
    | done final => rfl
    | cont pair => cases pair; rfl

theorem loop_selects {I : Type} (iterator : Iterator I) (rule : Rule)
    (catalogue : Catalogue) (proposal : Proposal) (cursor : I) (evidence : List Evidence)
    (trace : Traverses iterator cursor evidence) (state : Count) :
    sourceLoop iterator cursor rule catalogue proposal state =
      countList rule state (selected catalogue proposal evidence) := by
  induction trace generalizing state with
  | nil run =>
    rw [loop_unroll, body_selects, run]
    rfl
  | @cons cursor next evidence rest run tail ih =>
    rw [loop_unroll, body_selects, run]
    simp only [bind_tc_ok]
    by_cases chosen : Selected catalogue proposal evidence
    · simp only [chosen, ↓reduceIte]
      cases added : step state rule evidence with
      | fail error => simp [selected, chosen, countList, added]
      | div => simp [selected, chosen, countList, added]
      | ok updated =>
        simp only [bind_tc_ok]
        change sourceLoop iterator next rule catalogue proposal updated = _
        rw [ih]
        simp [selected, chosen, countList, added, bind_tc_ok]
    · simp only [chosen, ↓reduceIte]
      change sourceLoop iterator next rule catalogue proposal state = _
      rw [ih]
      simp [selected, chosen]

theorem public_fold_selects {Input I : Type}
    (input : core.iter.traits.collect.IntoIterator Input Evidence I)
    (rule : Rule) (catalogue : Catalogue) (proposal : Proposal) (entries : Input)
    (cursor : I) (evidence : List Evidence)
    (converted : input.into_iter entries = ok cursor)
    (trace : Traverses input.iteratorInst cursor evidence) :
    ratify input rule catalogue proposal entries =
      (do let initial ← empty
          let final ← countList rule initial (selected catalogue proposal evidence)
          verdict final rule proposal) := by
  unfold ratify ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«κρίσις».«ΚανὼνΚυρώσεως».«κυρῶσαι»
  rw [converted, bind_tc_ok]
  unfold ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«κρίσις».«ΚανὼνΚυρώσεως».«μετρεῖν»
  simp only [loop_selects input.iteratorInst rule catalogue proposal cursor evidence trace]

theorem slice_traverses (entries : Slice Evidence) (index : Nat) :
    Traverses (core.iter.traits.iterator.IteratorSliceIter Evidence)
      ⟨entries, index⟩ (entries.val.drop index) := by
  by_cases remains : index < entries.val.length
  · rw [List.drop_eq_getElem_cons remains]
    refine Traverses.cons (next := ⟨entries, index + 1⟩) ?_ (slice_traverses entries (index + 1))
    simp [core.slice.iter.IteratorSliceIter.next, remains]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega)]
    apply Traverses.nil (next := ⟨entries, index⟩)
    simp [core.slice.iter.IteratorSliceIter.next, remains]
termination_by entries.val.length - index

abbrev sliceInput := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Evidence

theorem slice_fold_selects (rule : Rule) (catalogue : Catalogue) (proposal : Proposal)
    (entries : Slice Evidence) :
    ratify sliceInput rule catalogue proposal entries =
      (do let initial ← empty
          let final ← countList rule initial (selected catalogue proposal entries.val)
          verdict final rule proposal) := by
  apply public_fold_selects sliceInput rule catalogue proposal entries ⟨entries, 0⟩ entries.val rfl
  simpa using slice_traverses entries 0

theorem selection_extensional (rule : Rule) (catalogue : Catalogue) (proposal : Proposal)
    (left right : Slice Evidence)
    (same : selected catalogue proposal left.val = selected catalogue proposal right.val) :
    ratify sliceInput rule catalogue proposal left = ratify sliceInput rule catalogue proposal right := by
  rw [slice_fold_selects, slice_fold_selects, same]

theorem foreign_evidence_ignored (rule : Rule) (catalogue : Catalogue) (proposal : Proposal)
    (left right : Slice Evidence) (before after : List Evidence) (foreign : Evidence)
    (leftEntries : left.val = before ++ foreign :: after)
    (rightEntries : right.val = before ++ after) (outside : ¬ Selected catalogue proposal foreign) :
    ratify sliceInput rule catalogue proposal left = ratify sliceInput rule catalogue proposal right := by
  apply selection_extensional
  simp [selected, leftEntries, rightEntries, outside]

theorem slice_fold_valid (rule : Rule) (catalogue : Catalogue) (proposal : Proposal)
    (entries : Slice Evidence) :
    ratify sliceInput rule catalogue proposal entries ⦃ result =>
      ∃ final, Invariant final ∧ Projects final rule proposal result ∧
        (∀ key, key ∈ final.«μερίδες».val ↔
          key ∈ (selected catalogue proposal entries.val).map (fun entry => entry.«μερίς»)) ⦄ := by
  rw [slice_fold_selects]
  obtain ⟨initial, initialized, valid, _⟩ := spec_imp_exists empty_invariant
  have emptyKeys : initial.«μερίδες».val = [] := by
    unfold empty ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως».«κενή» at initialized
    cases initialized
    rfl
  rw [initialized, bind_tc_ok]
  have capacity : initial.«μερίδες».val.length + (selected catalogue proposal entries.val).length ≤ Usize.max := by
    rw [emptyKeys]
    have filtered := List.length_filter_le (fun entry => decide (Selected catalogue proposal entry)) entries.val
    have bounded : entries.val.length ≤ Usize.max := by scalar_tac
    simp only [List.length_nil, Nat.zero_add, selected]
    omega
  obtain ⟨final, counted, finalValid, _, covered⟩ := spec_imp_exists (countList_preserves rule initial _ valid capacity)
  rw [counted, bind_tc_ok]
  apply spec_mono (verdict_exact final rule proposal)
  intro result projection
  refine ⟨final, finalValid, projection, ?_⟩
  intro key
  simpa [emptyKeys] using covered key

end

/-- info: 'Ethos.Verification.Ratification.countList_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countList_preserves

/-- info: 'Ethos.Verification.Ratification.selection_extensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selection_extensional

/-- info: 'Ethos.Verification.Ratification.slice_fold_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_fold_valid

/-- info: 'Ethos.Verification.Ratification.slice_traverses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_traverses

/-- info: 'Ethos.Verification.Ratification.slice_fold_selects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_fold_selects

/-- info: 'Ethos.Verification.Ratification.foreign_evidence_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms foreign_evidence_ignored

/-- info: 'Ethos.Verification.Ratification.loop_selects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loop_selects

/-- info: 'Ethos.Verification.Ratification.public_fold_selects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_fold_selects

end Ethos.Verification.Ratification
