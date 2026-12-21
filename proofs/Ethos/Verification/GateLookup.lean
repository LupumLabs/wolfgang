import Ethos.Verification.GateQueries

open Aeneas Aeneas.Std Result ControlFlow WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

abbrev positionBody := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«θέσις_loop».body
abbrev positionLoop := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«θέσις_loop»
abbrev sourcePosition := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«θέσις»
abbrev sourceBallots := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ἔνδοξα»

noncomputable section
open Classical

def bucketContext (bucket : Bucket) : Context := (bucket.1, bucket.2.1)
def matchesContext (context : Context) (bucket : Bucket) : Bool := decide (bucketContext bucket = context)
def bucketAt (state : Progress) (context : Context) : Option Bucket := state.«ψῆφοι».val.find? (matchesContext context)
def ballotsAt (state : Progress) (context : Context) : List Evidence :=
  ((bucketAt state context).map (fun bucket => bucket.2.2.val)).getD []

theorem vector_index {T : Type} (entries : alloc.vec.Vec T) (index : Usize)
    (bound : index.val < entries.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) entries index = ok entries.val[index.val] := by
  simp [alloc.vec.Vec.index, Slice.index_usize, bound]

private theorem position_body (state : Progress) (context : Context) (index : Usize) :
    positionBody state context.1 context.2 index =
      if h : index.val < state.«ψῆφοι».val.length then
        if matchesContext context state.«ψῆφοι».val[index.val] then ok (done (some index))
        else do let next ← index + 1#usize; ok (cont next)
      else ok (done none) := by
  unfold positionBody ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«θέσις_loop».body
  by_cases remains : index.val < state.«ψῆφοι».val.length
  · have indexBound : index < alloc.vec.Vec.len state.«ψῆφοι» := by scalar_tac
    simp only [indexBound, ↓reduceIte, vector_index _ _ remains, bind_tc_ok]
    simp only [remains, ↓reduceDIte, matchesContext, bucketContext]
    rcases context with ⟨c, p⟩
    rcases state.«ψῆφοι».val[index.val] with ⟨bc, bp, ballots⟩
    simp only [catalogue_value, proposal_value, bind_tc_ok, decide_eq_true_eq, Prod.mk.injEq]
    by_cases first : bc = c <;> by_cases second : bp = p <;> simp [first, second]
  · have indexBound : ¬index < alloc.vec.Vec.len state.«ψῆφοι» := by scalar_tac
    simp [indexBound, remains]

def Position (state : Progress) (context : Context) (start : Nat) (result : Option Usize) : Prop :=
  match result with
  | none => (state.«ψῆφοι».val.drop start).find? (matchesContext context) = none
  | some index => ∃ bound : index.val < state.«ψῆφοι».val.length,
      start ≤ index.val ∧
        (state.«ψῆφοι».val.drop start).find? (matchesContext context) = some state.«ψῆφοι».val[index.val] ∧
        ∀ earlier (bound : earlier < state.«ψῆφοι».val.length), start ≤ earlier → earlier < index.val →
          matchesContext context state.«ψῆφοι».val[earlier] = false

theorem position_loop_exact (state : Progress) (context : Context) (index : Usize) :
    positionLoop state context.1 context.2 index ⦃ result => Position state context index.val result ⦄ := by
  unfold positionLoop ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«θέσις_loop»
  rw [loop]
  simp only [position_body state context index]
  by_cases remains : index.val < state.«ψῆφοι».val.length
  · simp only [remains, ↓reduceDIte]
    cases hit : matchesContext context state.«ψῆφοι».val[index.val] with
    | true =>
      simp only [↓reduceIte]
      simp only [spec_ok, Position]
      refine ⟨remains, le_refl _, ?_, ?_⟩
      · rw [List.drop_eq_getElem_cons remains]
        simp only [List.find?_cons, hit]
      · intro earlier _ lower upper
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have incrementBound : index.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨next, addition, value⟩ := spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) incrementBound)
      simp only [addition, bind_tc_ok]
      change positionLoop state context.1 context.2 next ⦃ result => Position state context index.val result ⦄
      apply spec_mono (position_loop_exact state context next)
      intro result found
      have value : next.val = index.val + 1 := by simpa using value
      cases result with
      | none =>
        change (state.«ψῆφοι».val.drop index.val).find? (matchesContext context) = none
        rw [List.drop_eq_getElem_cons remains]
        simpa only [Position, List.find?_cons, hit, Bool.false_eq_true, ↓reduceIte, value] using found
      | some final =>
        obtain ⟨bound, after, chosen, first⟩ := found
        refine ⟨bound, by omega, ?_, ?_⟩
        · rw [List.drop_eq_getElem_cons remains]
          simpa only [List.find?_cons, hit, Bool.false_eq_true, ↓reduceIte, value] using chosen
        · intro earlier earlierBound lower upper
          by_cases equal : earlier = index.val
          · subst earlier
            exact hit
          · exact first earlier earlierBound (by omega) upper
  · simp only [remains, ↓reduceDIte]
    simp [spec_ok, Position, List.drop_eq_nil_of_le (by omega : state.«ψῆφοι».val.length ≤ index.val)]
termination_by state.«ψῆφοι».val.length - index.val
decreasing_by scalar_tac

theorem position_exact (state : Progress) (context : Context) :
    sourcePosition state context.1 context.2 ⦃ result => Position state context 0 result ⦄ :=
  position_loop_exact state context 0#usize

theorem ballots_query (state : Progress) (context : Context) :
    sourceBallots state context.1 context.2 ⦃ entries => entries.val = ballotsAt state context ⦄ := by
  unfold sourceBallots ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ἔνδοξα»
  obtain ⟨result, run, found⟩ := spec_imp_exists (position_exact state context)
  unfold sourcePosition at run
  rw [run, bind_tc_ok]
  cases result with
  | none =>
    simp only [Position, List.drop_zero] at found
    simp [spec_ok, ballotsAt, bucketAt, found,
      ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΚΕΝΑ», Array.to_slice, Std.Array.empty]
  | some index =>
    obtain ⟨bound, _, found, _⟩ := found
    simp only [vector_index _ _ bound]
    simp only [bind_tc_ok]
    rcases pair : state.«ψῆφοι».val[index.val] with ⟨c, p, ballots⟩
    simp [spec_ok, ballotsAt, bucketAt, alloc.vec.Vec.deref, List.drop_zero] at found ⊢
    rw [found]
    simp only [pair, Option.map_some, Option.getD_some]

end

/-- info: 'Ethos.Verification.Gate.vector_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vector_index

/-- info: 'Ethos.Verification.Gate.position_loop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms position_loop_exact

/-- info: 'Ethos.Verification.Gate.position_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms position_exact

/-- info: 'Ethos.Verification.Gate.ballots_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ballots_query

end Ethos.Verification.Gate
