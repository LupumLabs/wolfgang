import Ethos.Verification.Correction

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Ethos.Verification.CorrectionWindow

open Ethos.Verification.Correction

abbrev Entry (T : Type) := T × Option Spectrum × Spectrum
abbrev Iterator (I T : Type) := core.iter.traits.iterator.Iterator I (Entry T)
abbrev select {T I : Type} := @ethos.«ἦθος».«παιδεία».«σωφρονιστής».«ἐπιλογή».«ἀναζητεῖν» T I
abbrev sourceLoop {T I : Type} := @ethos.«ἦθος».«παιδεία».«σωφρονιστής».«ἐπιλογή».«ἀναζητεῖν_loop» T I
abbrev sourceBody {T I : Type} := @ethos.«ἦθος».«παιδεία».«σωφρονιστής».«ἐπιλογή».«ἀναζητεῖν_loop».body T I
abbrev virtueEq := ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική».Insts.«CoreCmpPartialEqἨθική»

deriving instance DecidableEq for ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική»

/-- A successful finite input trace; ordering and authentication are upstream. -/
inductive Traverses {I T : Type} (iterator : Iterator I T) : I → List (Entry T) → Prop where
  | nil {cursor next} (run : iterator.next cursor = ok (none, next)) :
      Traverses iterator cursor []
  | cons {cursor next entry rest}
      (run : iterator.next cursor = ok (some entry, next))
      (tail : Traverses iterator next rest) : Traverses iterator cursor (entry :: rest)

def eligible {T : Type} (virtue : Virtue) (entry : Entry T) : Bool :=
  match entry.2.1 with
  | none => false
  | some aim => decide (row aim = ok virtue)

def revelation {T : Type} (virtue : Virtue) (entry : Entry T) : Option (T × State) :=
  match entry.2.1 with
  | none => none
  | some aim =>
    match disclose aim entry.2.2 virtue with
    | ok (some lean) => some (entry.1, lean)
    | _ => none

/-- Eligibility precedes the bound; nondisclosing eligible entries occupy it. -/
def window {T : Type} (virtue : Virtue) (memory : Nat) (entries : List (Entry T)) :=
  (entries.filter (eligible virtue)).take memory

def first {T : Type} (virtue : Virtue) (memory : Nat) (entries : List (Entry T)) :=
  (window virtue memory entries).findSome? (revelation virtue)

private theorem row_total (aim : Spectrum) : ∃ virtue, row aim = ok virtue := by
  cases aim <;> exact ⟨_, rfl⟩

private theorem virtue_ne (left right : Virtue) :
    core.cmp.PartialEq.ne.trait_default virtueEq left right = ok (decide (left ≠ right)) := by
  cases left <;> cases right <;> rfl

private theorem loop_unroll {I T : Type} (iterator : Iterator I T)
    (cursor : I) (memory : Usize) (virtue : Virtue) :
    sourceLoop iterator cursor memory virtue =
      (match sourceBody iterator virtue cursor memory with
       | ok (.done final) => ok final
       | ok (.cont (next, remaining)) => sourceLoop iterator next remaining virtue
       | fail error => fail error
       | div => div) := by
  unfold sourceLoop ethos.«ἦθος».«παιδεία».«σωφρονιστής».«ἐπιλογή».«ἀναζητεῖν_loop»
  rw [loop]
  simp only
  unfold sourceBody
  cases h : ethos.«ἦθος».«παιδεία».«σωφρονιστής».«ἐπιλογή».«ἀναζητεῖν_loop».body iterator virtue cursor memory with
  | fail error => rfl
  | div => rfl
  | ok control =>
    cases control with
    | done final => rfl
    | cont pair => cases pair; rfl

/-- Zero memory returns before requesting an entry, even from an arbitrary iterator. -/
theorem zero_memory {I T : Type} (iterator : Iterator I T) (cursor : I) (virtue : Virtue) :
    select iterator cursor 0#usize virtue = ok none := by
  change sourceLoop iterator cursor 0#usize virtue = _
  rw [loop_unroll]
  simp [sourceBody, ethos.«ἦθος».«παιδεία».«σωφρονιστής».«ἐπιλογή».«ἀναζητεῖν_loop».body]

/-- The production loop equals filter, take, then first disclosure with its witness. -/
theorem selection_exact {I T : Type} (iterator : Iterator I T)
    (cursor : I) (entries : List (Entry T)) (trace : Traverses iterator cursor entries)
    (memory : Usize) (virtue : Virtue) :
    select iterator cursor memory virtue = ok (first virtue memory.val entries) := by
  change sourceLoop iterator cursor memory virtue = _
  induction trace generalizing memory with
  | nil run =>
    rw [loop_unroll]
    simp [sourceBody, ethos.«ἦθος».«παιδεία».«σωφρονιστής».«ἐπιλογή».«ἀναζητεῖν_loop».body,
      run, ethos.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      ethos.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
      first, window, bind_tc_ok]
  | @cons cursor next entry rest run tail ih =>
    by_cases zero : memory = 0#usize
    · subst memory
      simpa [first, window] using zero_memory iterator cursor virtue
    · have positive : memory.val ≠ 0 := by simpa using zero
      rw [loop_unroll]
      simp only [sourceBody, ethos.«ἦθος».«παιδεία».«σωφρονιστής».«ἐπιλογή».«ἀναζητεῖν_loop».body,
        bne_iff_ne, run, bind_tc_ok,
        ethos.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
      obtain ⟨witness, aim, actual⟩ := entry
      cases aim with
      | none =>
        simpa [first, window, eligible, positive, bind_tc_ok] using ih memory
      | some aim =>
        obtain ⟨aimRow, rowRun⟩ := row_total aim
        simp only [bind_tc_ok, virtue_ne]
        by_cases foreign : aimRow ≠ virtue
        · simpa [first, window, eligible, rowRun, foreign, positive, bind_tc_ok] using ih memory
        · have same : aimRow = virtue := by simpa using foreign
          subst aimRow
          obtain ⟨remaining, subRun, subVal⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := memory) (y := 1#usize) (by scalar_tac))
          have subNat : remaining.val = memory.val - 1 := by simpa using subVal.1
          have successor : memory.val = remaining.val + 1 := by omega
          obtain ⟨result, resultRun⟩ := disclosure_total aim actual virtue rowRun
          cases result with
          | none =>
            simpa [subRun, resultRun, first, window, eligible, rowRun, revelation,
              successor, bind_tc_ok] using ih remaining
          | some lean =>
            simp [subRun, resultRun, first, window, eligible, rowRun, revelation,
              successor, bind_tc_ok]

/-- Every preceding eligible entry in the window is nondisclosing. -/
theorem selection_first {I T : Type} (iterator : Iterator I T)
    (cursor : I) (entries : List (Entry T)) (trace : Traverses iterator cursor entries)
    (memory : Usize) (virtue : Virtue) (result : T × State) :
    select iterator cursor memory virtue = ok (some result) ↔
      ∃ before entry after, window virtue memory.val entries = before ++ entry :: after ∧
        revelation virtue entry = some result ∧
        ∀ previous ∈ before, revelation virtue previous = none := by
  rw [selection_exact iterator cursor entries trace]
  simp only [Result.ok.injEq, first, List.findSome?_eq_some_iff]

/-- Absence concerns exactly the eligible prefix, not all history or a mean tendency. -/
theorem selection_none {I T : Type} (iterator : Iterator I T)
    (cursor : I) (entries : List (Entry T)) (trace : Traverses iterator cursor entries)
    (memory : Usize) (virtue : Virtue) :
    select iterator cursor memory virtue = ok none ↔
      ∀ entry ∈ window virtue memory.val entries, revelation virtue entry = none := by
  rw [selection_exact iterator cursor entries trace]
  simp only [Result.ok.injEq, first, List.findSome?_eq_none_iff]

/-- A returned witness belongs to the window and supports a singleton admissible fiber. -/
theorem selection_discloses_unique {I T : Type} (iterator : Iterator I T)
    (cursor : I) (entries : List (Entry T)) (trace : Traverses iterator cursor entries)
    (memory : Usize) (virtue : Virtue) (witness : T) (lean : State)
    (returned : select iterator cursor memory virtue = ok (some (witness, lean))) :
    ∃ aim actual, (witness, some aim, actual) ∈ window virtue memory.val entries ∧
      row aim = ok virtue ∧ Admissible virtue lean ∧ realize aim lean = ok actual ∧
      ∀ other, Admissible virtue other → realize aim other = ok actual → other = lean := by
  rw [selection_exact iterator cursor entries trace] at returned
  have found : (window virtue memory.val entries).findSome? (revelation virtue) =
      some (witness, lean) := Result.ok.inj returned
  obtain ⟨entry, member, revealed⟩ := List.exists_of_findSome?_eq_some found
  have chosen := (List.mem_filter.mp (List.mem_of_mem_take member)).2
  obtain ⟨original, aim, actual⟩ := entry
  cases aim with
  | none => simp [revelation] at revealed
  | some aim =>
    have sameRow : row aim = ok virtue := by simpa [eligible] using chosen
    obtain ⟨result, resultRun⟩ := disclosure_total aim actual virtue sameRow
    cases result with
    | none => simp [revelation, resultRun] at revealed
    | some inferred =>
      have same : original = witness ∧ inferred = lean := by
        simpa [revelation, resultRun] using revealed
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨aim, actual, member, sameRow,
        (disclosure_iff_unique aim actual virtue sameRow inferred).mp resultRun⟩

/-- Enlarging memory for one fixed ordered input preserves an existing first result. -/
theorem memory_extension {I T : Type} (iterator : Iterator I T)
    (cursor : I) (entries : List (Entry T)) (trace : Traverses iterator cursor entries)
    (smaller larger : Usize) (bound : smaller.val ≤ larger.val)
    (virtue : Virtue) (result : T × State)
    (returned : select iterator cursor smaller virtue = ok (some result)) :
    select iterator cursor larger virtue = ok (some result) := by
  rw [selection_exact iterator cursor entries trace] at returned ⊢
  have initial := List.take_prefix smaller.val ((entries.filter (eligible virtue)).take larger.val)
  simp only [List.take_take, Nat.min_eq_left bound] at initial
  exact congrArg Result.ok (initial.findSome?_eq_some (Result.ok.inj returned))

/-- info: 'Ethos.Verification.CorrectionWindow.zero_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_memory

/-- info: 'Ethos.Verification.CorrectionWindow.selection_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selection_exact

/-- info: 'Ethos.Verification.CorrectionWindow.selection_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selection_first

/-- info: 'Ethos.Verification.CorrectionWindow.selection_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selection_none

/-- info: 'Ethos.Verification.CorrectionWindow.selection_discloses_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms selection_discloses_unique

/-- info: 'Ethos.Verification.CorrectionWindow.memory_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memory_extension

end Ethos.Verification.CorrectionWindow
