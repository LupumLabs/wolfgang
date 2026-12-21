import Readings.Funs

/-!
# A divided request for the thesis

Aristotle describes someone who asks for the original thesis in parts, using
what medicine concerns as his example (Τοπ. Θ.13). The admissible worlds, thesis,
answers and selected concessions are supplied separately. The truth tables
leave the independent warrant for a concession outside the semantic test.
-/

namespace Ethos.Verification.DividedRequest

variable {World Question : Type}

def Restates (allowed goal : World → Prop) (yes : Question → World → Prop)
    (asked : Question → Prop) : Prop :=
  ∀ w, allowed w → ((∀ q, asked q → yes q w) ↔ goal w)

def Without (asked : Question → Prop) (removed : Question) (q : Question) : Prop :=
  asked q ∧ q ≠ removed

/-- An admissible thesis-false world refuses this question and affirms every
other selected question. -/
def SoleRefusal (allowed goal : World → Prop) (yes : Question → World → Prop)
    (asked : Question → Prop) (q : Question) (w : World) : Prop :=
  allowed w ∧ ¬goal w ∧ ¬yes q w ∧ ∀ p, asked p → p ≠ q → yes p w

def InclusionMinimal (allowed goal : World → Prop) (yes : Question → World → Prop)
    (asked : Question → Prop) : Prop :=
  Restates allowed goal yes asked ∧
    ∀ sub : Question → Prop, (∀ q, sub q → asked q) → Restates allowed goal yes sub →
      ∀ q, asked q → sub q

/-- The empty conjunction is true in every admissible world. -/
theorem empty_bundle_minimal_iff (allowed goal : World → Prop) (yes : Question → World → Prop) :
    InclusionMinimal allowed goal yes (fun _ => False) ↔ ∀ w, allowed w → goal w := by
  constructor
  · intro h w hw
    exact (h.1 w hw).mp (fun _ impossible => impossible.elim)
  · intro h
    refine ⟨fun w hw => ⟨fun _ => h w hw, fun _ _ impossible => impossible.elim⟩, ?_⟩
    exact fun _ _ _ _ impossible => impossible.elim

/-- When the admissible domain is empty, only an empty bundle is inclusion-minimal. -/
theorem empty_domain_minimal_iff (goal : World → Prop) (yes : Question → World → Prop)
    (asked : Question → Prop) :
    InclusionMinimal (fun _ => False) goal yes asked ↔ ∀ q, ¬asked q := by
  constructor
  · rintro ⟨_, minimal⟩ q hq
    have empty : Restates (fun _ => False) goal yes (fun _ => False) :=
      fun _ impossible => impossible.elim
    exact minimal (fun _ => False) (fun _ impossible => impossible.elim) empty q hq
  · intro none
    exact ⟨fun _ impossible => impossible.elim, fun _ _ _ q hq => (none q hq).elim⟩

/-- The two mismatch directions retain worlds with opposite truth values. -/
theorem restates_iff_no_mismatch (allowed goal : World → Prop) (yes : Question → World → Prop)
    (asked : Question → Prop) :
    Restates allowed goal yes asked ↔
      (¬∃ w, allowed w ∧ goal w ∧ ∃ q, asked q ∧ ¬yes q w) ∧
      (¬∃ w, allowed w ∧ ¬goal w ∧ ∀ q, asked q → yes q w) := by
  constructor
  · intro h
    constructor
    · rintro ⟨w, hw, hg, q, hq, n⟩
      exact n ((h w hw).mpr hg q hq)
    · rintro ⟨w, hw, ng, allYes⟩
      exact ng ((h w hw).mp allYes)
  · rintro ⟨noRefusal, noAcceptance⟩ w hw
    constructor
    · intro allYes
      exact Classical.byContradiction fun ng => noAcceptance ⟨w, hw, ng, allYes⟩
    · intro hg q hq
      exact Classical.byContradiction fun n => noRefusal ⟨w, hw, hg, q, hq, n⟩

/-- The negative answers to the requested questions cover exactly the allowed non-goal worlds. -/
theorem restates_iff_cover (allowed goal : World → Prop) (yes : Question → World → Prop)
    (asked : Question → Prop) :
    Restates allowed goal yes asked ↔
      (∀ w, allowed w → goal w → ∀ q, asked q → yes q w) ∧
      (∀ w, allowed w → ¬goal w → ∃ q, asked q ∧ ¬yes q w) := by
  constructor
  · intro h
    refine ⟨fun w hw hg => (h w hw).mpr hg, ?_⟩
    intro w hw ng
    apply Classical.byContradiction
    intro no
    apply ng
    apply (h w hw).mp
    intro q hq
    exact Classical.byContradiction fun n => no ⟨q, hq, n⟩
  · rintro ⟨pos, neg⟩ w hw
    refine ⟨?_, pos w hw⟩
    intro answers
    apply Classical.byContradiction
    intro ng
    obtain ⟨q, hq, n⟩ := neg w hw ng
    exact n (answers q hq)

/-- For a restating bundle, deleting a question loses equivalence exactly when that
question has its own allowed non-goal world where every other question gets yes. -/
theorem essential_iff_private_world (allowed goal : World → Prop)
    (yes : Question → World → Prop) (asked : Question → Prop)
    (full : Restates allowed goal yes asked) (q : Question) :
    ¬Restates allowed goal yes (Without asked q) ↔
      ∃ w, SoleRefusal allowed goal yes asked q w := by
  constructor
  · intro essential
    apply Classical.byContradiction
    intro no
    apply essential
    intro w hw
    constructor
    · intro others
      apply Classical.byContradiction
      intro ng
      have fails : ¬yes q w := by
        intro agreed
        apply ng
        apply (full w hw).mp
        intro p hp
        by_cases eq : p = q
        · exact eq ▸ agreed
        · exact others p ⟨hp, eq⟩
      exact no ⟨w, hw, ng, fails, fun p hp ne => others p ⟨hp, ne⟩⟩
    · intro hg p hp
      exact (full w hw).mpr hg p hp.1
  · rintro ⟨w, hw, ng, _, others⟩ echo
    apply ng
    exact (echo w hw).mp (fun p hp => others p hp.1 hp.2)

/-- Inclusion-minimal restatement certificates can supply one private world per question.
Their sufficiency still requires checking the complete declared set of allowed worlds. -/
theorem minimal_iff_private_worlds (allowed goal : World → Prop) (yes : Question → World → Prop)
    (asked : Question → Prop) (full : Restates allowed goal yes asked) :
    (∀ sub : Question → Prop, (∀ q, sub q → asked q) → Restates allowed goal yes sub →
      ∀ q, asked q → sub q) ↔
      ∀ q, asked q → ∃ w, SoleRefusal allowed goal yes asked q w := by
  constructor
  · intro minimal q hq
    apply (essential_iff_private_world _ _ _ _ full q).mp
    intro smaller
    have impossible := minimal (Without asked q) (fun _ hp => hp.1) smaller q hq
    exact impossible.2 rfl
  · intro privateWorlds sub included echo q hq
    apply Classical.byContradiction
    intro absent
    obtain ⟨w, hw, ng, _, others⟩ := privateWorlds q hq
    apply ng
    apply (echo w hw).mp
    intro p hp
    apply others p (included p hp)
    intro eq
    exact absent (eq ▸ hp)

/-- In the medicine illustration the two independently varied aspects are the two questions. -/
def answer (q : Bool) (w : Bool × Bool) : Prop :=
  if q then w.2 = true else w.1 = true

def thesis (w : Bool × Bool) : Prop := w.1 = true ∧ w.2 = true

theorem medicine_bundle :
    Restates (fun _ => True) thesis answer (fun _ => True) ∧
      ∀ q, ¬Restates (fun _ => True) thesis answer (Without (fun _ => True) q) := by
  have h : Restates (fun _ => True) thesis answer (fun _ => True) := by
    intro w _
    constructor
    · intro a
      exact ⟨a false trivial, a true trivial⟩
    · intro g q _
      cases q
      · exact g.1
      · exact g.2
  refine ⟨h, fun q => (essential_iff_private_world _ _ _ _ h q).mpr ?_⟩
  cases q
  · refine ⟨(false, true), trivial, by simp [thesis], by simp [answer], ?_⟩
    intro p _ ne
    cases p <;> simp_all [answer]
  · refine ⟨(true, false), trivial, by simp [thesis], by simp [answer], ?_⟩
    intro p _ ne
    cases p <;> simp_all [answer]

/-- A stronger premise can validly imply a goal without dividing up that goal. -/
theorem implication_only :
    (∀ w : Bool × Bool, w.1 = true → w.1 = true ∨ w.2 = true) ∧
      ¬Restates (fun _ => True) (fun w : Bool × Bool => w.1 = true ∨ w.2 = true)
        (fun (_ : Unit) w => w.1 = true) (fun _ => True) := by
  refine ⟨fun _ h => Or.inl h, ?_⟩
  intro h
  have no : false = true := (h (false, true) trivial).mpr (Or.inr rfl) () trivial
  contradiction

/-! ## The extracted three-concession checker

Bit position `w` names one supplied world in the eight-slot table. The
codec below interprets every possible input byte, including the zero mask.
-/

open Aeneas Aeneas.Std Result readings

def Holds (mask : U8) (i : Fin 8) : Prop := mask.bv.getLsbD i.val = true

private theorem holds_zero (i : Fin 8) : ¬Holds 0#u8 i := by simp [Holds]

private theorem holds_and (x y : U8) (i : Fin 8) :
    Holds (x &&& y) i ↔ Holds x i ∧ Holds y i := by simp [Holds]

private theorem holds_or (x y : U8) (i : Fin 8) :
    Holds (x ||| y) i ↔ Holds x i ∨ Holds y i := by simp [Holds]

private theorem holds_not (x : U8) (i : Fin 8) : Holds (~~~x) i ↔ ¬Holds x i := by
  simp [Holds]

private theorem zero_iff_no_world (x : U8) : x = 0#u8 ↔ ¬∃ i, Holds x i := by
  constructor
  · rintro rfl ⟨i, hi⟩
    exact holds_zero i hi
  · intro h
    apply (U8.eq_equiv_bv_eq ..).mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have n : ¬Holds x ⟨i, hi⟩ := fun yes => h ⟨_, yes⟩
    simpa [Holds] using n

private def selectMask (included : Bool) (refused : U8) : U8 :=
  if included then refused else 0#u8

private def soleMask (nonThesis own other last : U8) : U8 :=
  nonThesis &&& own &&& ~~~(other ||| last)

private theorem holds_select (b : Bool) (m : U8) (i : Fin 8) :
    Holds (selectMask b m) i ↔ b = true ∧ Holds m i := by
  cases b <;> simp [selectMask, holds_zero]

attribute [local simp] holds_and holds_or holds_not holds_select

def selected (b : ConcessionBundle) : ConcessionSlot → Prop
  | .First => b.first = true
  | .Second => b.second = true
  | .Third => b.third = true

def refusalMask (t : ConcessionWorlds) : ConcessionSlot → U8
  | .First => t.first_refused
  | .Second => t.second_refused
  | .Third => t.third_refused

def affirms (t : ConcessionWorlds) (q : ConcessionSlot) (i : Fin 8) : Prop :=
  ¬Holds (refusalMask t q) i

abbrev RestatesTable (t : ConcessionWorlds) (b : ConcessionBundle) : Prop :=
  Restates (Holds t.admissible) (Holds t.thesis) (affirms t) (selected b)

abbrev MinimalTable (t : ConcessionWorlds) (b : ConcessionBundle) : Prop :=
  InclusionMinimal (Holds t.admissible) (Holds t.thesis) (affirms t) (selected b)

def Removable (t : ConcessionWorlds) (b : ConcessionBundle) (q : ConcessionSlot) : Prop :=
  selected b q ∧ Restates (Holds t.admissible) (Holds t.thesis) (affirms t)
    (Without (selected b) q)

def mismatchMasks (t : ConcessionWorlds) (b : ConcessionBundle) : RestatementMismatch :=
  let refused := selectMask b.first t.first_refused ||| selectMask b.second t.second_refused |||
    selectMask b.third t.third_refused
  ⟨t.admissible &&& t.thesis &&& refused, t.admissible &&& ~~~t.thesis &&& ~~~refused⟩

def witnessMasks (t : ConcessionWorlds) (b : ConcessionBundle) : ConcessionWitnesses :=
  let n := t.admissible &&& ~~~t.thesis
  let f := selectMask b.first t.first_refused
  let s := selectMask b.second t.second_refused
  let h := selectMask b.third t.third_refused
  ⟨soleMask n f s h, soleMask n s f h, soleMask n h f s⟩

def witnessAt (p : ConcessionWitnesses) : ConcessionSlot → U8
  | .First => p.first
  | .Second => p.second
  | .Third => p.third

private theorem allSlots (P : ConcessionSlot → Prop) :
    (∀ q, P q) ↔ P .First ∧ P .Second ∧ P .Third := by
  constructor
  · intro h
    exact ⟨h _, h _, h _⟩
  · rintro ⟨f,s,t⟩ q
    cases q <;> assumption

private theorem someSlot (P : ConcessionSlot → Prop) :
    (∃ q, P q) ↔ P .First ∨ P .Second ∨ P .Third := by
  constructor
  · rintro ⟨q,h⟩
    cases q
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (f|s|t)
    · exact ⟨_, f⟩
    · exact ⟨_, s⟩
    · exact ⟨_, t⟩

/-- Each set bit reports the direction and the actual admissible world of a mismatch. -/
theorem mismatch_worlds_exact (t : ConcessionWorlds) (b : ConcessionBundle) (i : Fin 8) :
    (Holds (mismatchMasks t b).thesis_refused i ↔
      Holds t.admissible i ∧ Holds t.thesis i ∧ ∃ q, selected b q ∧ ¬affirms t q i) ∧
    (Holds (mismatchMasks t b).non_thesis_accepted i ↔
      Holds t.admissible i ∧ ¬Holds t.thesis i ∧ ∀ q, selected b q → affirms t q i) := by
  classical
  simp only [mismatchMasks, holds_and, holds_or, holds_not, holds_select, someSlot, allSlots,
    selected, affirms, refusalMask, not_not]
  tauto

/-- For each selected concession every set bit is a sole refusal. Unselected masks are empty. -/
theorem witness_worlds_exact (t : ConcessionWorlds) (b : ConcessionBundle)
    (q : ConcessionSlot) (i : Fin 8) :
    Holds (witnessAt (witnessMasks t b) q) i ↔
      selected b q ∧ SoleRefusal (Holds t.admissible) (Holds t.thesis) (affirms t)
        (selected b) q i := by
  classical
  cases q <;> simp [witnessAt, witnessMasks, soleMask, SoleRefusal, selected,
    affirms, refusalMask, allSlots] <;> tauto

private theorem masks_empty_iff (t : ConcessionWorlds) (b : ConcessionBundle) :
    ((mismatchMasks t b).thesis_refused = 0#u8 ∧
      (mismatchMasks t b).non_thesis_accepted = 0#u8) ↔ RestatesTable t b := by
  unfold RestatesTable
  rw [restates_iff_no_mismatch, zero_iff_no_world, zero_iff_no_world]
  simp only [(mismatch_worlds_exact t b _).1, (mismatch_worlds_exact t b _).2]

private theorem removable_iff_zero (t : ConcessionWorlds) (b : ConcessionBundle)
    (full : RestatesTable t b) (q : ConcessionSlot) :
    Removable t b q ↔ selected b q ∧ witnessAt (witnessMasks t b) q = 0#u8 := by
  classical
  have h := essential_iff_private_world _ _ _ _ full q
  simp only [Removable, zero_iff_no_world, witness_worlds_exact]
  constructor
  · rintro ⟨s, without⟩
    exact ⟨s, fun ⟨i, _, p⟩ => (h.mpr ⟨i, p⟩) without⟩
  · rintro ⟨s, n⟩
    refine ⟨s, Classical.byContradiction (fun fails => ?_)⟩
    obtain ⟨i, p⟩ := h.mp fails
    exact n ⟨i, s, p⟩

private theorem minimal_iff_no_removable (t : ConcessionWorlds) (b : ConcessionBundle)
    (full : RestatesTable t b) :
    MinimalTable t b ↔ ∀ q, ¬Removable t b q := by
  classical
  unfold MinimalTable InclusionMinimal
  rw [minimal_iff_private_worlds _ _ _ _ full]
  constructor
  · rintro ⟨_, h⟩ q ⟨sq, without⟩
    exact (essential_iff_private_world _ _ _ _ full q).mpr (h q sq) without
  · intro h
    refine ⟨full, fun q sq => (essential_iff_private_world _ _ _ _ full q).mp ?_⟩
    exact fun without => h q ⟨sq, without⟩

private theorem union_zero_iff (x y : U8) :
    (x ||| y) = 0#u8 ↔ x = 0#u8 ∧ y = 0#u8 := by
  simp only [zero_iff_no_world, holds_or, exists_or, not_or]

private def dispatch (b : ConcessionBundle) (m : RestatementMismatch) (w : ConcessionWitnesses) :
    ConcessionRestatement :=
  if (m.thesis_refused ||| m.non_thesis_accepted) != 0#u8 then .NotRestating m
  else if b.first && (w.first = 0#u8) then .Redundant .First
  else if b.second && (w.second = 0#u8) then .Redundant .Second
  else if b.third && (w.third = 0#u8) then .Redundant .Third
  else .Minimal w

/-- The semantic classification checks equivalence before considering any deletion. -/
noncomputable def assessment (t : ConcessionWorlds) (b : ConcessionBundle) :
    ConcessionRestatement := by
  classical
  exact if ¬RestatesTable t b then .NotRestating (mismatchMasks t b)
    else if Removable t b .First then .Redundant .First
    else if Removable t b .Second then .Redundant .Second
    else if Removable t b .Third then .Redundant .Third
    else .Minimal (witnessMasks t b)

private theorem dispatch_semantics (t : ConcessionWorlds) (b : ConcessionBundle) :
    dispatch b (mismatchMasks t b) (witnessMasks t b) = assessment t b := by
  classical
  have bound := (union_zero_iff (mismatchMasks t b).thesis_refused
    (mismatchMasks t b).non_thesis_accepted).trans (masks_empty_iff t b)
  by_cases fit : RestatesTable t b
  · have f : (b.first = true ∧ (witnessMasks t b).first = 0#u8) ↔ Removable t b .First :=
      (removable_iff_zero t b fit .First).symm
    have s : (b.second = true ∧ (witnessMasks t b).second = 0#u8) ↔ Removable t b .Second :=
      (removable_iff_zero t b fit .Second).symm
    have h : (b.third = true ∧ (witnessMasks t b).third = 0#u8) ↔ Removable t b .Third :=
      (removable_iff_zero t b fit .Third).symm
    simp [dispatch, assessment, bound, fit, f, s, h]
  · simp [dispatch, assessment, bound, fit]

theorem selected_refusals_exact (included : Bool) (refused : U8) :
    selected_refusals included refused = ok (if included then refused else 0#u8) := by
  cases included <;> rfl

theorem sole_refusals_exact (nonThesis own other last : U8) :
    sole_refusals nonThesis own other last = ok (nonThesis &&& own &&& ~~~(other ||| last)) := rfl

private theorem selected_eval (included : Bool) (refused : U8) :
    selected_refusals included refused = ok (selectMask included refused) :=
  selected_refusals_exact ..

private theorem sole_eval (n a b c : U8) : sole_refusals n a b c = ok (soleMask n a b c) :=
  sole_refusals_exact ..

/-- The compiled checker is total on every bit pattern in the five world masks. -/
theorem analyze_concessions_exact (t : ConcessionWorlds) (b : ConcessionBundle) :
    analyze_concessions t b = ok (assessment t b) := by
  rw [← dispatch_semantics]
  simp only [analyze_concessions, selected_eval, sole_eval, lift, bind_tc_ok, dispatch,
    mismatchMasks, witnessMasks, Bool.and_eq_true, decide_eq_true_eq, apply_ite Result.ok]

theorem returned_mismatch_iff (t : ConcessionWorlds) (b : ConcessionBundle)
    (m : RestatementMismatch) :
    analyze_concessions t b = ok (.NotRestating m) ↔
      ¬RestatesTable t b ∧ mismatchMasks t b = m := by
  classical
  rw [analyze_concessions_exact, Result.ok.injEq]
  unfold assessment
  split_ifs <;> simp_all

/-- Priority is the declared order of the three selected slots. -/
def FirstRemovable (t : ConcessionWorlds) (b : ConcessionBundle) : ConcessionSlot → Prop
  | .First => Removable t b .First
  | .Second => ¬Removable t b .First ∧ Removable t b .Second
  | .Third => ¬Removable t b .First ∧ ¬Removable t b .Second ∧ Removable t b .Third

theorem returned_redundant_iff (t : ConcessionWorlds) (b : ConcessionBundle)
    (q : ConcessionSlot) :
    analyze_concessions t b = ok (.Redundant q) ↔
      RestatesTable t b ∧ FirstRemovable t b q := by
  classical
  rw [analyze_concessions_exact, Result.ok.injEq]
  cases q <;> unfold assessment FirstRemovable <;> split_ifs <;> simp_all

theorem returned_minimal_iff (t : ConcessionWorlds) (b : ConcessionBundle)
    (p : ConcessionWitnesses) :
    analyze_concessions t b = ok (.Minimal p) ↔
      MinimalTable t b ∧ witnessMasks t b = p := by
  classical
  rw [analyze_concessions_exact, Result.ok.injEq]
  by_cases full : RestatesTable t b
  · rw [minimal_iff_no_removable t b full, allSlots]
    unfold assessment
    split_ifs <;> simp_all
  · have n : ¬MinimalTable t b := fun h => full h.1
    simp [assessment, full, n]

/-- info: 'Ethos.Verification.DividedRequest.empty_bundle_minimal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms empty_bundle_minimal_iff

/-- info: 'Ethos.Verification.DividedRequest.empty_domain_minimal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms empty_domain_minimal_iff

/-- info: 'Ethos.Verification.DividedRequest.restates_iff_no_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restates_iff_no_mismatch

/-- info: 'Ethos.Verification.DividedRequest.restates_iff_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restates_iff_cover

/-- info: 'Ethos.Verification.DividedRequest.essential_iff_private_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms essential_iff_private_world

/-- info: 'Ethos.Verification.DividedRequest.minimal_iff_private_worlds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms minimal_iff_private_worlds

/-- info: 'Ethos.Verification.DividedRequest.medicine_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms medicine_bundle

/-- info: 'Ethos.Verification.DividedRequest.implication_only' does not depend on any axioms -/
#guard_msgs in
#print axioms implication_only

/-- info: 'Ethos.Verification.DividedRequest.mismatch_worlds_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mismatch_worlds_exact

/-- info: 'Ethos.Verification.DividedRequest.witness_worlds_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_worlds_exact

/-- info: 'Ethos.Verification.DividedRequest.selected_refusals_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selected_refusals_exact

/-- info: 'Ethos.Verification.DividedRequest.sole_refusals_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sole_refusals_exact

/-- info: 'Ethos.Verification.DividedRequest.analyze_concessions_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms analyze_concessions_exact

/-- info: 'Ethos.Verification.DividedRequest.returned_mismatch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_mismatch_iff

/-- info: 'Ethos.Verification.DividedRequest.returned_redundant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_redundant_iff

/-- info: 'Ethos.Verification.DividedRequest.returned_minimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_minimal_iff

end Ethos.Verification.DividedRequest
