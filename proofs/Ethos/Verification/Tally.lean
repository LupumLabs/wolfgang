import Ethos.Verification.Fold

open Aeneas Aeneas.Std Result WP

namespace Ethos.Verification.Ratification

noncomputable section
open Classical

def partyKeys (entries : List Evidence) : Finset Key :=
  (entries.map (fun entry => entry.«μερίς»)).toFinset

def tierAt (catalogue : Catalogue) (key : Key) : Option Tier :=
  catalogue.«τετιμημένοι».val.lookup key

def wiseUnit (catalogue : Catalogue) (key : Key) : Nat :=
  match tierAt catalogue key with
  | some .«Σοφός» => 1
  | _ => 0

def manyUnit (catalogue : Catalogue) (key : Key) : Nat :=
  match tierAt catalogue key with
  | some .«ΕἷςΤῶνΠολλῶν» => 1
  | _ => 0

def weightUnit (catalogue : Catalogue) (rule : Rule) (key : Key) : Nat :=
  wiseUnit catalogue key * rule.«βάρος_σοφοῦ».val +
    manyUnit catalogue key * rule.«βάρος_πολλῶν».val

structure Represents (catalogue : Catalogue) (rule : Rule) (keys : Finset Key) (state : Count) : Prop where
  valid : Invariant state
  members : state.«μερίδες».val.toFinset = keys
  wise : state.«σοφοί».val = keys.sum (wiseUnit catalogue)
  many : state.«πολλοί».val = keys.sum (manyUnit catalogue)
  weight : state.«βάρος».val = min U32.max (keys.sum (weightUnit catalogue rule))

theorem empty_represents (catalogue : Catalogue) (rule : Rule) :
    empty ⦃ state => Represents catalogue rule ∅ state ⦄ := by
  unfold empty ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως».«κενή»
  simp only [spec_ok]
  constructor <;> simp [Invariant]

private theorem capped_add (cap value increment : Nat) :
    min cap (increment + min cap value) = min cap (increment + value) := by omega

theorem step_represents (catalogue : Catalogue) (rule : Rule) (keys : Finset Key)
    (state : Count) (evidence : Evidence) (represented : Represents catalogue rule keys state)
    (classified : tierAt catalogue evidence.«μερίς» = some evidence.«τάξις»)
    (capacity : state.«μερίδες».val.length < Usize.max) :
    step state rule evidence ⦃ next => Represents catalogue rule (insert evidence.«μερίς» keys) next ⦄ := by
  by_cases seen : evidence.«μερίς» ∈ state.«μερίδες».val
  · have member : evidence.«μερίς» ∈ keys := by rw [← represented.members]; simpa using seen
    rw [duplicate_noop state rule evidence seen, Finset.insert_eq_of_mem member]
    simpa only [spec_ok] using represented
  · have absent : evidence.«μερίς» ∉ keys := by rw [← represented.members]; simpa using seen
    apply spec_mono (fresh_step state rule evidence seen capacity represented.valid.2)
    intro next added
    have nextMembers : next.«μερίδες».val.toFinset = insert evidence.«μερίς» keys := by
      simp [added.1, represented.members]
    refine ⟨fresh_invariant state next rule evidence represented.valid seen added, nextMembers, ?_, ?_, ?_⟩
    all_goals
      cases tier : evidence.«τάξις»
      all_goals
        have assigned := classified
        rw [tier] at assigned
        have counts := added.2
        simp only [tier] at counts
        obtain ⟨increased, unchanged, weight⟩ := counts
        simp [Finset.sum_insert absent, wiseUnit, manyUnit, weightUnit, assigned,
          increased, unchanged, weight, represented.wise, represented.many, represented.weight,
          capped_add, Nat.add_comm]

theorem countList_represents (catalogue : Catalogue) (rule : Rule) (keys : Finset Key)
    (state : Count) (entries : List Evidence) (represented : Represents catalogue rule keys state)
    (classified : ∀ evidence ∈ entries, tierAt catalogue evidence.«μερίς» = some evidence.«τάξις»)
    (capacity : state.«μερίδες».val.length + entries.length ≤ Usize.max) :
    countList rule state entries ⦃ final => Represents catalogue rule (keys ∪ partyKeys entries) final ⦄ := by
  induction entries generalizing keys state with
  | nil => simpa [countList, spec_ok, partyKeys] using represented
  | cons evidence rest ih =>
    simp only [List.length_cons] at capacity
    obtain ⟨next, run, nextRep⟩ := spec_imp_exists
      (step_represents catalogue rule keys state evidence represented (classified evidence (by simp)) (by omega))
    have size : next.«μερίδες».val.length ≤ state.«μερίδες».val.length + 1 := by
      by_cases seen : evidence.«μερίς» ∈ state.«μερίδες».val
      · have same := (duplicate_noop state rule evidence seen).symm.trans run
        cases same
        omega
      · obtain ⟨other, otherRun, added⟩ := spec_imp_exists
          (fresh_step state rule evidence seen (by omega) represented.valid.2)
        have same := run.symm.trans otherRun
        cases same
        simp [added.1]
    simp only [countList, run, bind_tc_ok]
    apply spec_mono (ih (insert evidence.«μερίς» keys) next nextRep
      (fun entry member => classified entry (by simp [member])) (by omega))
    intro final finalRep
    simpa [partyKeys, Finset.insert_union, Finset.union_insert] using finalRep

def selectedKeys (catalogue : Catalogue) (proposal : Proposal) (entries : List Evidence) : Finset Key :=
  partyKeys (selected catalogue proposal entries)

def IssuedAt (catalogue : Catalogue) (proposal : Proposal) (entries : List Evidence) : Prop :=
  ∀ evidence ∈ entries, Selected catalogue proposal evidence → Issued evidence

structure Tallies (catalogue : Catalogue) (rule : Rule) (keys : Finset Key)
    (proposal : Proposal) (result : Verdict) : Prop where
  proposal : result.«πρότασις» = proposal
  wise : result.«σοφοί».val = keys.sum (wiseUnit catalogue)
  many : result.«πολλοί».val = keys.sum (manyUnit catalogue)
  weight : result.«βάρος».val = min U32.max (keys.sum (weightUnit catalogue rule))
  accepted : result.«κυρία» = true ↔
    rule.«κατώφλιον».val ≤ min U32.max (keys.sum (weightUnit catalogue rule)) ∧
      rule.«ἐλάχιστοι_σοφοί».val ≤ keys.sum (wiseUnit catalogue)

theorem verdict_tally (catalogue : Catalogue) (rule : Rule) (keys : Finset Key)
    (proposal : Proposal) (state : Count) (represented : Represents catalogue rule keys state) :
    verdict state rule proposal ⦃ result => Tallies catalogue rule keys proposal result ⦄ := by
  apply spec_mono (verdict_exact state rule proposal)
  intro result projection
  refine ⟨projection.1, ?_, ?_, ?_, ?_⟩
  · rw [projection.2.2.1]; exact represented.wise
  · rw [projection.2.2.2.1]; exact represented.many
  · rw [projection.2.1]; exact represented.weight
  · simpa [represented.weight, represented.wise] using projection.2.2.2.2

theorem public_tally {Input I : Type}
    (input : core.iter.traits.collect.IntoIterator Input Evidence I)
    (catalogue : Catalogue) (rule : Rule) (proposal : Proposal) (entries : Input)
    (cursor : I) (evidence : List Evidence)
    (converted : input.into_iter entries = ok cursor)
    (trace : Traverses input.iteratorInst cursor evidence)
    (issued : IssuedAt catalogue proposal evidence) (bounded : evidence.length ≤ Usize.max) :
    ratify input rule catalogue proposal entries
      ⦃ result => Tallies catalogue rule (selectedKeys catalogue proposal evidence) proposal result ⦄ := by
  rw [public_fold_selects input rule catalogue proposal entries cursor evidence converted trace]
  obtain ⟨initial, initialized, represented⟩ := spec_imp_exists (empty_represents catalogue rule)
  have emptyKeys : initial.«μερίδες».val = [] := by simpa using represented.members
  rw [initialized, bind_tc_ok]
  have capacity : initial.«μερίδες».val.length + (selected catalogue proposal evidence).length ≤ Usize.max := by
    rw [emptyKeys]
    have filtered := List.length_filter_le (fun entry => decide (Selected catalogue proposal entry)) evidence
    simp only [List.length_nil, Nat.zero_add, selected]
    omega
  have classified : ∀ entry ∈ selected catalogue proposal evidence,
      tierAt catalogue entry.«μερίς» = some entry.«τάξις» := by
    intro entry member
    simp only [selected, List.mem_filter, decide_eq_true_eq] at member
    have minted := issued entry member.1 member.2
    unfold Issued at minted
    unfold tierAt
    rw [member.2.1] at minted
    exact minted
  obtain ⟨final, counted, finalRep⟩ := spec_imp_exists
    (countList_represents catalogue rule ∅ initial _ represented classified capacity)
  rw [counted, bind_tc_ok]
  apply verdict_tally
  simpa only [Finset.empty_union, selectedKeys] using finalRep

theorem slice_tally (catalogue : Catalogue) (rule : Rule) (proposal : Proposal)
    (entries : Slice Evidence) (issued : IssuedAt catalogue proposal entries.val) :
    ratify sliceInput rule catalogue proposal entries
      ⦃ result => Tallies catalogue rule (selectedKeys catalogue proposal entries.val) proposal result ⦄ := by
  apply public_tally sliceInput catalogue rule proposal entries ⟨entries, 0⟩ entries.val rfl
  · simpa using slice_traverses entries 0
  · exact issued
  · scalar_tac

theorem tally_unique (catalogue : Catalogue) (rule : Rule) (keys : Finset Key)
    (proposal : Proposal) (left right : Verdict)
    (leftTally : Tallies catalogue rule keys proposal left)
    (rightTally : Tallies catalogue rule keys proposal right) : left = right := by
  have sameProposal := leftTally.proposal.trans rightTally.proposal.symm
  have sameWise := UScalar.eq_of_val_eq (leftTally.wise.trans rightTally.wise.symm)
  have sameMany := UScalar.eq_of_val_eq (leftTally.many.trans rightTally.many.symm)
  have sameWeight := UScalar.eq_of_val_eq (leftTally.weight.trans rightTally.weight.symm)
  have sameAccepted : left.«κυρία» = right.«κυρία» :=
    Bool.eq_iff_iff.mpr (leftTally.accepted.trans rightTally.accepted.symm)
  cases left
  cases right
  simp_all

end

/-- info: 'Ethos.Verification.Ratification.empty_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_represents

/-- info: 'Ethos.Verification.Ratification.step_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_represents

/-- info: 'Ethos.Verification.Ratification.countList_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countList_represents

/-- info: 'Ethos.Verification.Ratification.verdict_tally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verdict_tally

/-- info: 'Ethos.Verification.Ratification.public_tally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_tally

/-- info: 'Ethos.Verification.Ratification.slice_tally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_tally

/-- info: 'Ethos.Verification.Ratification.tally_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_unique

end Ethos.Verification.Ratification
