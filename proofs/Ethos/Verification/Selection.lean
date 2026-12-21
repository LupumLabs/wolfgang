import Ethos.Verification.Ratification

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Ethos.Verification.Ratification

abbrev Catalogue := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«Κατάλογος»
abbrev catalogueEq := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«Κατάλογος».Insts.«CoreCmpPartialEqΚατάλογος».eq
abbrev proposalEq := ethos.«ἦθος».«σφραγίς».«σημεῖον».«Σφραγίς».Insts.«CoreCmpPartialEqΣφραγίς».eq
abbrev sourceBody {I : Type} := @ ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«κρίσις».«ΚανὼνΚυρώσεως».«μετρεῖν_loop».body I
abbrev sourceLoop {I : Type} := @ ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«κρίσις».«ΚανὼνΚυρώσεως».«μετρεῖν_loop» I
abbrev ratify {Input I : Type} := @ ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«κρίσις».«ΚανὼνΚυρώσεως».«κυρῶσαι» Input I
abbrev Iterator (I : Type) := core.iter.traits.iterator.Iterator I Evidence

private theorem pair_equality (left right : Key × Tier) :
    (ethos.Pair.Insts.CoreCmpPartialEqPair
      ethos.«ἦθος».«σφραγίς».«κλεῖδες».«δημοσία».«ΔημοσίαΚλείς».Insts.«CoreCmpPartialEqΔημοσίαΚλείς»
      ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Τάξις».Insts.«CoreCmpPartialEqΤάξις»).eq
      left right ⦃ b => b ↔ left = right ⦄ := by
  obtain ⟨lk, lt⟩ := left
  obtain ⟨rk, rt⟩ := right
  change (do let same ← ok (lk == rk)
             if same then
               ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Τάξις».Insts.«CoreCmpPartialEqΤάξις».eq lt rt
             else ok false) ⦃ b => b ↔ (lk, lt) = (rk, rt) ⦄
  by_cases keys : lk = rk
  · cases hlt : lt <;> cases hrt : rt <;>
      simp [keys, bind_tc_ok, spec_ok,
        ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Τάξις».Insts.«CoreCmpPartialEqΤάξις».eq,
        ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Τάξις».read_discriminant]
  · simp [keys, bind_tc_ok, spec_ok]

theorem catalogue_equality (left right : Catalogue) :
    catalogueEq left right ⦃ b => b ↔ left = right ⦄ := by
  unfold catalogueEq ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«Κατάλογος».Insts.«CoreCmpPartialEqΚατάλογος».eq
  unfold alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq ethos.Slice.Insts.CoreCmpPartialEqSlice
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ ?_)
  · intro b hb
    cases left
    cases right
    simpa using hb
  · intro x y
    apply WP.spec_bind (pair_equality x y)
    intro b hb
    cases b <;> simp_all [spec_ok]

theorem proposal_equality (left right : Proposal) :
    proposalEq left right ⦃ b => b ↔ left = right ⦄ := by
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8
    left.to_slice right.to_slice ⦃ b => b ↔ left = right ⦄
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ ?_)
  · intro b hb
    apply hb.trans
    constructor
    · intro h
      apply Subtype.ext
      exact congrArg (fun x : Slice U8 => x.val) h
    · exact congrArg Array.to_slice
  · intro x y
    simp [spec_ok]

def Selected (catalogue : Catalogue) (proposal : Proposal) (evidence : Evidence) : Prop :=
  evidence.«κατάλογος» = catalogue ∧ evidence.«πρότασις» = proposal

def Issued (evidence : Evidence) : Prop :=
  evidence.«κατάλογος».«τετιμημένοι».val.lookup evidence.«μερίς» = some evidence.«τάξις»

theorem selected_tier_unique (catalogue : Catalogue) (proposal : Proposal)
    (left right : Evidence) (leftIssued : Issued left) (rightIssued : Issued right)
    (leftSelected : Selected catalogue proposal left) (rightSelected : Selected catalogue proposal right)
    (sameKey : left.«μερίς» = right.«μερίς») : left.«τάξις» = right.«τάξις» := by
  unfold Issued at leftIssued rightIssued
  rw [leftSelected.1, sameKey] at leftIssued
  rw [rightSelected.1] at rightIssued
  exact Option.some.inj (leftIssued.symm.trans rightIssued)

noncomputable section
open Classical

private theorem catalogue_eq_value (left right : Catalogue) :
    catalogueEq left right = ok (decide (left = right)) := by
  obtain ⟨b, run, answer⟩ := spec_imp_exists (catalogue_equality left right)
  rw [run]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa using answer)

private theorem proposal_eq_value (left right : Proposal) :
    proposalEq left right = ok (decide (left = right)) := by
  obtain ⟨b, run, answer⟩ := spec_imp_exists (proposal_equality left right)
  rw [run]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa using answer)

theorem body_selects {I : Type} (iterator : Iterator I) (rule : Rule)
    (catalogue : Catalogue) (proposal : Proposal) (cursor : I) (state : Count) :
    sourceBody iterator rule catalogue proposal cursor state =
      (do let entry ← iterator.next cursor
          match entry.1 with
          | none => ok (.done state)
          | some evidence =>
            if Selected catalogue proposal evidence then
              do let updated ← step state rule evidence
                 ok (.cont (entry.2, updated))
            else ok (.cont (entry.2, state))) := by
  unfold sourceBody ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«κρίσις».«ΚανὼνΚυρώσεως».«μετρεῖν_loop».body
  cases nextCall : iterator.next cursor with
  | fail error => rfl
  | div => rfl
  | ok pair =>
    obtain ⟨entry, next⟩ := pair
    cases entry with
    | none => rfl
    | some evidence =>
      simp only [bind_tc_ok,
        ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«κατάλογος»,
        ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«πρότασις»]
      simp only [catalogue_eq_value, proposal_eq_value, bind_tc_ok, decide_eq_true_eq]
      by_cases same : evidence.«κατάλογος» = catalogue <;>
        simp [same, Selected, step]

end

/-- info: 'Ethos.Verification.Ratification.selected_tier_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selected_tier_unique

/-- info: 'Ethos.Verification.Ratification.catalogue_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms catalogue_equality

/-- info: 'Ethos.Verification.Ratification.proposal_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposal_equality

/-- info: 'Ethos.Verification.Ratification.body_selects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms body_selects

end Ethos.Verification.Ratification
