import Correction.Funs

/-!
A request is witnessed in one passage. No completion from another passage
with the same catalogue label is permitted.
-/

namespace Ethos.Verification.Passages

open Aeneas Aeneas.Std Result ControlFlow
open ethos.«ἦθος».«φάσμα».«διαγραφή»

abbrev Respect := «Διαφορά»
abbrev matchesPassage := «λεγόμενον».«λέγονται_ἅμα»
private abbrev scan := «λεγόμενον».«λέγονται_ἅμα_loop»
private abbrev body := «λεγόμενον».«λέγονται_ἅμα_loop».body
private abbrev equality := «Διαφορά».Insts.«CoreCmpPartialEqΔιαφορά»

deriving instance DecidableEq for «ΠρὸςΤὸΔέον», «Διαφορά»

private theorem direction_eq (x y : «ΠρὸςΤὸΔέον») :
    «ΠρὸςΤὸΔέον».Insts.«CoreCmpPartialEqΠρὸςΤὸΔέον».eq x y =
      ok (decide (x = y)) := by
  cases x <;> cases y <;> simp [
    «ΠρὸςΤὸΔέον».Insts.«CoreCmpPartialEqΠρὸςΤὸΔέον».eq, «ΠρὸςΤὸΔέον».read_discriminant]

set_option maxHeartbeats 8000000 in
private theorem equality_exact (x y : Respect) :
    equality.eq x y = ok (decide (x = y)) := by
  change «Διαφορά».Insts.«CoreCmpPartialEqΔιαφορά».eq x y = _
  unfold «Διαφορά».Insts.«CoreCmpPartialEqΔιαφορά».eq
  cases x <;> cases y <;> simp [«Διαφορά».read_discriminant, direction_eq]

private theorem any_exact (x : Respect) (xs : List Respect) :
    xs.anyM (equality.eq x) = ok (decide (x ∈ xs)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.anyM_cons, equality_exact, bind_tc_ok]
    by_cases h : x = y <;> simp [h, ih]
    rfl

private theorem contains_exact (stated : Slice Respect) (x : Respect) :
    core.slice.Slice.contains equality stated x = ok (decide (x ∈ stated.val)) :=
  any_exact x stated.val

private theorem scan_suffix (stated requested : Slice Respect) (i : Nat) :
    scan ⟨requested, i⟩ stated =
      ok ((requested.val.drop i).all (fun x => decide (x ∈ stated.val))) := by
  unfold scan «λεγόμενον».«λέγονται_ἅμα_loop»
  rw [loop]
  by_cases h : i < requested.val.length
  · rw [List.drop_eq_getElem_cons h, List.all_cons]
    have step : body stated ⟨requested, i⟩ =
        ok (if requested.val[i] ∈ stated.val then cont ⟨requested, i + 1⟩ else done false) := by
      simp [body, «λεγόμενον».«λέγονται_ἅμα_loop».body, core.slice.iter.IteratorSliceIter.next,
        h, bind_tc_ok, contains_exact]
      rw [apply_ite ok]
      rfl
    unfold body at step
    rw [step]
    by_cases member : requested.val[i] ∈ stated.val
    · simpa [member, scan, «λεγόμενον».«λέγονται_ἅμα_loop»] using
        scan_suffix stated requested (i + 1)
    · simp [member]
  · have stop : body stated ⟨requested, i⟩ = ok (done true) := by
      simp [body, «λεγόμενον».«λέγονται_ἅμα_loop».body, core.slice.iter.IteratorSliceIter.next,
        h, bind_tc_ok]
    unfold body at stop
    rw [stop, List.drop_eq_nil_of_le (Nat.le_of_not_gt h)]
    rfl
termination_by requested.val.length - i
decreasing_by omega

theorem query_exact (stated requested : Slice Respect) :
    matchesPassage stated requested =
      ok (requested.val.all (fun x => decide (x ∈ stated.val))) := by
  simpa [matchesPassage, «λεγόμενον».«λέγονται_ἅμα»,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok] using
      scan_suffix stated requested 0

theorem query_iff (stated requested : Slice Respect) :
    matchesPassage stated requested = ok true ↔ requested.val ⊆ stated.val := by
  simp only [query_exact, Result.ok.injEq, List.all_eq_true, decide_eq_true_eq, List.subset_def]

theorem missing_iff (stated requested : Slice Respect) :
    matchesPassage stated requested = ok false ↔
      ∃ x ∈ requested.val, x ∉ stated.val := by
  simp [query_exact]

/-- Reordering or repeating a condition on either side has no effect. -/
theorem same_support (a b q r : Slice Respect)
    (stated : ∀ x, x ∈ a.val ↔ x ∈ b.val) (requested : ∀ x, x ∈ q.val ↔ x ∈ r.val) :
    matchesPassage a q = matchesPassage b r := by
  rw [query_exact, query_exact]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq, stated, requested]

/-- An existential search over the extracted predicate needs one common witness. -/
theorem common_witness (passages : List (Slice Respect)) (q : Slice Respect) :
    passages.anyM (fun p => matchesPassage p q) = ok true ↔
      ∃ p ∈ passages, q.val ⊆ p.val := by
  induction passages with
  | nil =>
    change ok false = ok true ↔ _
    simp
  | cons p ps ih =>
    rw [List.anyM_cons, query_exact, bind_tc_ok]
    by_cases covered : q.val ⊆ p.val
    · have found := (query_iff p q).mpr covered
      rw [query_exact, Result.ok.injEq] at found
      simp [found, covered]
      rfl
    · have absent := mt (query_iff p q).mp covered
      rw [query_exact, Result.ok.injEq] at absent
      rw [if_neg absent, ih]
      simp [covered]

/-- A pooled index would answer yes for the two durations in IV.5 1126a13-20. -/
theorem split_durations :
    ∃ a b q : Slice Respect, q.val = [.«ΤαχέωςΠαύεσθαι», .«ΠολὺνΧρόνονὈργίζεσθαι»] ∧
      q.val ⊆ a.val ++ b.val ∧
      [a, b].anyM (fun p => matchesPassage p q) = ok false := by
  let a : Slice Respect := ⟨[.«Ὀργή» .«Ὑπερβολή», .«ΤαχέωςΠαύεσθαι»], by scalar_tac⟩
  let b : Slice Respect := ⟨[.«ΠολὺνΧρόνονὈργίζεσθαι»], by scalar_tac⟩
  let q : Slice Respect := ⟨[.«ΤαχέωςΠαύεσθαι», .«ΠολὺνΧρόνονὈργίζεσθαι»], by scalar_tac⟩
  refine ⟨a, b, q, rfl, by decide, ?_⟩
  simp only [List.anyM_cons, query_exact, bind_tc_ok]
  rfl

/-- info: 'Ethos.Verification.Passages.query_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms query_exact

/-- info: 'Ethos.Verification.Passages.query_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms query_iff

/-- info: 'Ethos.Verification.Passages.missing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms missing_iff

/-- info: 'Ethos.Verification.Passages.same_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_support

/-- info: 'Ethos.Verification.Passages.common_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms common_witness

/-- info: 'Ethos.Verification.Passages.split_durations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_durations

end Ethos.Verification.Passages
