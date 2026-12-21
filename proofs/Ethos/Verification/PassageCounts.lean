import Ethos.Verification.Passages

/-!
II.7 1107b12-14 states both faults of illiberality together. IV.1 1121b19-21
also separates them. Counting matching readings retains multiplicity.
The bounds concern the stated distinctions in the chosen rows alone.
-/

set_option autoImplicit false

namespace Ethos.Verification.PassageCounts

variable {α : Type*} [DecidableEq α]

/-- A row contributes once if it states every requested distinction. -/
def count (rows : List (List α)) (q : List α) : Nat :=
  rows.countP fun row => q.all fun x => decide (x ∈ row)

def AgreeThrough (k : Nat) (a b : List (List α)) : Prop :=
  ∀ q : List α, q.length ≤ k → count a q = count b q

theorem count_empty (rows : List (List α)) : count rows [] = rows.length := by
  simp [count]

theorem count_dedup (rows : List (List α)) (q : List α) :
    count rows q.dedup = count rows q := by
  apply List.countP_congr
  intro row _
  simp only [List.all_eq_true, List.mem_dedup]

private theorem AgreeThrough.sizes {k : Nat} {a b : List (List α)} (h : AgreeThrough k a b) :
    a.length = b.length := by
  simpa only [count_empty] using h [] (Nat.zero_le _)

private def containing (x : α) (rows : List (List α)) :=
  rows.filter fun row => decide (x ∈ row)

private def omitting (x : α) (rows : List (List α)) :=
  rows.filter fun row => !decide (x ∈ row)

private theorem count_with (rows : List (List α)) (x : α) (q : List α) :
    count (containing x rows) q = count rows (x :: q) := by
  simp only [count, containing, List.countP_filter, List.all_cons, Bool.and_comm]

private theorem split_count (rows : List (List α)) (x : α) (q : List α) :
    count (containing x rows) q + count (omitting x rows) q = count rows q := by
  simp only [count, containing, omitting, List.countP_filter]
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases h : x ∈ row <;> simp [List.countP_cons, h] at * <;> omega

/-- Remove heads until adding one distinction changes agreement into disagreement. -/
private theorem first_split {a b : List (List α)} (sizes : a.length = b.length)
    (q : List α) (diff : count a q ≠ count b q) :
    ∃ x r, count a r = count b r ∧ count a (x :: r) ≠ count b (x :: r) := by
  induction q with
  | nil => simp [count_empty, sizes] at diff
  | cons x q ih =>
    by_cases same : count a q = count b q
    · exact ⟨x, q, same, diff⟩
    · exact ih same

/-- A longer query can separate the corpora only if each has at least 2^k rows. -/
theorem lower_bound {k : Nat} {a b : List (List α)} (agree : AgreeThrough k a b)
    (q : List α) (diff : count a q ≠ count b q) :
    2 ^ k ≤ a.length ∧ 2 ^ k ≤ b.length := by
  induction k generalizing a b q with
  | zero =>
    have sizes := agree.sizes
    have ha : count a q ≤ a.length := List.countP_le_length
    have hb : count b q ≤ b.length := List.countP_le_length
    omega
  | succ k ih =>
    obtain ⟨x, r, same, split⟩ := first_split agree.sizes q diff
    have yes : AgreeThrough k (containing x a) (containing x b) := by
      intro s hs
      rw [count_with, count_with]
      exact agree _ (Nat.succ_le_succ hs)
    have no : AgreeThrough k (omitting x a) (omitting x b) := by
      intro s hs
      have present := yes s hs
      have total := agree s (Nat.le_succ_of_le hs)
      have left := split_count a x s
      have right := split_count b x s
      omega
    have pos : count (containing x a) r ≠ count (containing x b) r := by
      rwa [count_with, count_with]
    have neg : count (omitting x a) r ≠ count (omitting x b) r := by
      have left := split_count a x r
      have right := split_count b x r
      omega
    have withBound := ih yes r pos
    have withoutBound := ih no r neg
    have lengths := split_count a x []
    simp only [count_empty] at lengths
    rw [Nat.pow_succ, ← agree.sizes]
    omega

/-- Rows with exactly the requested support, allowing repetitions on either side. -/
def supportCount (rows : List (List α)) (s : List α) : Nat :=
  rows.countP fun row =>
    (s.all fun x => decide (x ∈ row)) && row.all fun x => decide (x ∈ s)

private def excluding (xs : List α) (rows : List (List α)) :=
  rows.filter fun row => xs.all fun x => !decide (x ∈ row)

private theorem exclude_equal {a b : List (List α)} (same : ∀ q, count a q = count b q)
    (xs q : List α) : count (excluding xs a) q = count (excluding xs b) q := by
  induction xs generalizing q with
  | nil => simpa [excluding] using same q
  | cons x xs ih =>
    have step (rows : List (List α)) :
        excluding (x :: xs) rows = omitting x (excluding xs rows) := by
      simp only [excluding, omitting, List.filter_filter, List.all_cons]
    rw [step, step]
    have left := split_count (excluding xs a) x q
    have right := split_count (excluding xs b) x q
    rw [count_with, ih, ih] at left
    rw [count_with] at right
    omega

private theorem exact_by_exclusion (rows : List (List α)) (xs s : List α)
    (cover : rows.flatten ⊆ xs) :
    count (excluding (xs.filter fun x => !decide (x ∈ s)) rows) s = supportCount rows s := by
  rw [count, excluding, List.countP_filter]
  apply List.countP_congr
  intro row hr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro avoids x hx
    by_contra outside
    exact avoids x ⟨cover (List.mem_flatten_of_mem hr hx), outside⟩ hx
  · rintro within x ⟨_, outside⟩ hx
    exact outside (within x hx)

/-- Exclude every outside distinction found in either corpus, one at a time. -/
theorem support_recovery {a b : List (List α)} (same : ∀ q, count a q = count b q)
    (s : List α) : supportCount a s = supportCount b s := by
  let xs := a.flatten ++ b.flatten
  rw [← exact_by_exclusion a xs s (fun _ h => List.mem_append_left _ h),
      ← exact_by_exclusion b xs s (fun _ h => List.mem_append_right _ h)]
  exact exclude_equal same _ _

/-- Every row becomes its membership test. -/
def supports (rows : List (List α)) : List (α → Bool) :=
  rows.map fun row x => decide (x ∈ row)

private theorem support_frequency [DecidableEq (α → Bool)] (rows : List (List α)) (s : List α) :
    (supports rows).count (fun x => decide (x ∈ s)) = supportCount rows s := by
  rw [supports, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro row _
  simp only [Function.comp_apply, beq_iff_eq, funext_iff, decide_eq_decide,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  grind

/-- All conjunctive counts determine precisely the multiset of row supports. -/
theorem counts_iff_perm (a b : List (List α)) :
    (∀ q, count a q = count b q) ↔ (supports a).Perm (supports b) := by
  constructor
  · classical
    intro same
    apply List.perm_iff_count.mpr
    intro p
    by_cases seen : p ∈ supports (a ++ b)
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp seen
      rw [support_frequency, support_frequency, support_recovery same]
    · rw [show supports (a ++ b) = supports a ++ supports b from List.map_append,
          List.mem_append, not_or] at seen
      rw [List.count_eq_zero.mpr seen.1, List.count_eq_zero.mpr seen.2]
  · intro h q
    simpa only [supports, List.countP_map, Function.comp_def, count] using
      h.countP_eq (fun p => q.all p)

theorem recover_below {k : Nat} {a b : List (List α)} (agree : AgreeThrough k a b)
    (small : a.length < 2 ^ k) : (supports a).Perm (supports b) := by
  apply (counts_iff_perm a b).mp
  intro q
  by_contra diff
  exact Nat.not_le_of_gt small (lower_bound agree q diff).1

/-- The first list omits an even number of positions, the second an odd number. -/
def parity : List α → List (List α) × List (List α)
  | [] => ([[]], [])
  | x :: xs =>
    let (even, odd) := parity xs
    (even.map (x :: ·) ++ odd, odd.map (x :: ·) ++ even)

omit [DecidableEq α] in
private theorem parity_rows (xs : List α) :
    ∀ row ∈ (parity xs).1 ++ (parity xs).2, row.Sublist xs := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih =>
    intro row h
    simp only [parity, List.mem_append, List.mem_map] at h
    rcases h with ((⟨r, hr, rfl⟩ | hr) | (⟨r, hr, rfl⟩ | hr))
    · exact .cons_cons x (ih r (List.mem_append_left _ hr))
    · exact .cons x (ih row (List.mem_append_right _ hr))
    · exact .cons_cons x (ih r (List.mem_append_right _ hr))
    · exact .cons x (ih row (List.mem_append_left _ hr))

private theorem count_append (a b : List (List α)) (q : List α) :
    count (a ++ b) q = count a q + count b q :=
  List.countP_append

private theorem count_prepend (rows : List (List α)) (x : α) (q : List α) :
    count (rows.map (x :: ·)) q = count rows (q.filter (· != x)) := by
  unfold count
  rw [List.countP_map]
  apply List.countP_congr
  intro row _
  simp only [Function.comp_apply, List.all_eq_true, decide_eq_true_eq, List.mem_cons,
    List.mem_filter, bne_iff_ne]
  grind

private theorem count_omitted {x : α} {q : List α} (asked : x ∈ q)
    (rows : List (List α)) (absent : ∀ r ∈ rows, x ∉ r) :
    count rows q = 0 := by
  apply List.countP_eq_zero.mpr
  intro r hr h
  exact absent r hr (of_decide_eq_true (List.all_eq_true.mp h x asked))

private theorem parity_selected {x : α} {xs q : List α}
    (fresh : x ∉ xs) (asked : x ∈ q) :
    count (parity (x :: xs)).1 q = count (parity xs).1 (q.filter (· != x)) ∧
    count (parity (x :: xs)).2 q = count (parity xs).2 (q.filter (· != x)) := by
  have even := count_omitted asked (parity xs).1 fun r hr hx =>
    fresh ((parity_rows xs r (List.mem_append_left _ hr)).subset hx)
  have odd := count_omitted asked (parity xs).2 fun r hr hx =>
    fresh ((parity_rows xs r (List.mem_append_right _ hr)).subset hx)
  simp only [parity, count_append, count_prepend, even, odd, Nat.add_zero, and_self]

private theorem parity_short (xs : List α) (nd : xs.Nodup)
    (q : List α) (short : q.length < xs.length) :
    count (parity xs).1 q = count (parity xs).2 q := by
  induction xs generalizing q with
  | nil => simp at short
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases asked : x ∈ q
    · obtain ⟨even, odd⟩ := parity_selected fresh asked
      have shrinks : (q.filter (· != x)).length < q.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x, asked, by simp⟩
      rw [even, odd]
      exact ih tail _ (by simp only [List.length_cons] at short; omega)
    · simp only [parity, count_append, count_prepend, List.filter_bne_eq_self_of_not_mem asked,
        Nat.add_comm]

private theorem parity_full (xs : List α) (nd : xs.Nodup) :
    count (parity xs).1 xs = 1 ∧ count (parity xs).2 xs = 0 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨even, odd⟩ := parity_selected fresh (List.mem_cons_self (a := x) (l := xs))
    simpa only [even, odd, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
      if_false, List.filter_bne_eq_self_of_not_mem fresh] using ih tail

omit [DecidableEq α] in
private theorem parity_total (xs : List α) :
    (parity xs).1.length + (parity xs).2.length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [parity, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
    omega

/-- Any k + 1 distinct values suffice, including a single value when k = 0. -/
theorem parity_tight {k : Nat} (xs : List α) (size : xs.length = k + 1) (nd : xs.Nodup) :
    (parity xs).1.length = 2 ^ k ∧ (parity xs).2.length = 2 ^ k ∧
    AgreeThrough k (parity xs).1 (parity xs).2 ∧
    count (parity xs).1 xs = 1 ∧ count (parity xs).2 xs = 0 := by
  have agree : AgreeThrough k (parity xs).1 (parity xs).2 :=
    fun q hq => parity_short xs nd q (by omega)
  have eq := agree.sizes
  have total := parity_total xs
  rw [size, Nat.pow_succ] at total
  exact ⟨by omega, by omega, agree, parity_full xs nd⟩

open Aeneas Aeneas.Std Result
open Ethos.Verification.Passages

/-- Lean counts the successes of the extracted predicate. -/
def countM (rows : List (Slice Respect)) (q : Slice Respect) : Result Nat :=
  rows.foldlM (fun n p => do
    let matched ← matchesPassage p q
    ok (n + if matched then 1 else 0)) 0

theorem extracted_count (rows : List (Slice Respect)) (q : Slice Respect) :
    countM rows q = ok (count (rows.map (·.val)) q.val) := by
  unfold countM
  suffices ∀ start : Nat, rows.foldlM (fun n p => do
      let matched ← matchesPassage p q
      ok (n + if matched then 1 else 0)) start =
      ok (start + count (rows.map (·.val)) q.val) by
    simpa only [Nat.zero_add] using this 0
  intro start
  induction rows generalizing start with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldlM_cons, query_exact, bind_tc_ok, bind_tc_ok, ih]
    simp only [List.map_cons, count, List.countP_cons, Nat.add_assoc, Nat.add_comm]

theorem extracted_lower_bound {k : Nat} {a b : List (Slice Respect)}
    (agree : ∀ q : Slice Respect, q.val.length ≤ k → countM a q = countM b q)
    (q : Slice Respect) (diff : countM a q ≠ countM b q) :
    2 ^ k ≤ a.length ∧ 2 ^ k ≤ b.length := by
  have longer := Nat.lt_of_not_ge (fun h => diff (agree q h))
  have short : AgreeThrough k (a.map (·.val)) (b.map (·.val)) := by
    intro r hr
    let s : Slice Respect := ⟨r, Nat.le_trans hr (Nat.le_trans longer.le q.property)⟩
    simpa only [extracted_count, Result.ok.injEq] using agree s hr
  simp only [extracted_count, ne_eq, Result.ok.injEq] at diff
  simpa only [List.length_map] using lower_bound short q.val diff

private theorem oversize (rows : List (Slice Respect)) {q : List Respect} (nd : q.Nodup)
    (tooLong : ¬ q.length ≤ Usize.max) : count (rows.map (·.val)) q = 0 := by
  apply List.countP_eq_zero.mpr
  intro row hr hit
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
  have sub : q ⊆ p.val := fun x hx => of_decide_eq_true (List.all_eq_true.mp hit x hx)
  exact tooLong ((List.subperm_of_subset nd sub).length_le.trans p.property)

/-- After deduplication any query too long for a slice has no witnesses. -/
theorem extracted_counts_iff_perm (a b : List (Slice Respect)) :
    (∀ q, countM a q = countM b q) ↔
    (supports (a.map (·.val))).Perm (supports (b.map (·.val))) := by
  rw [← counts_iff_perm]
  constructor
  · intro same q
    rw [← count_dedup, ← count_dedup (b.map (·.val))]
    by_cases fits : q.dedup.length ≤ Usize.max
    · simpa only [extracted_count, Result.ok.injEq] using same ⟨q.dedup, fits⟩
    · rw [oversize a (List.nodup_dedup q) fits, oversize b (List.nodup_dedup q) fits]
  · intro same q
    rw [extracted_count, extracted_count, same]

theorem extracted_recover_below {k : Nat} {a b : List (Slice Respect)}
    (agree : ∀ q : Slice Respect, q.val.length ≤ k → countM a q = countM b q)
    (small : a.length < 2 ^ k) :
    (supports (a.map (·.val))).Perm (supports (b.map (·.val))) := by
  apply (extracted_counts_iff_perm a b).mp
  intro q
  by_contra diff
  exact Nat.not_le_of_gt small (extracted_lower_bound agree q diff).1

private theorem as_slices (rows : List (List Respect))
    (bounded : ∀ row ∈ rows, row.length ≤ Usize.max) :
    ∃ ps : List (Slice Respect), ps.map (·.val) = rows := by
  refine ⟨rows.attach.map fun p => ⟨p.val, bounded p.val p.property⟩, ?_⟩
  rw [List.map_map]
  exact List.attach_map_subtype_val rows

/-- The coordinates must fit in a slice. The outer lists and the tally are Lean values. -/
theorem extracted_tight {k : Nat} (xs : Slice Respect) (size : xs.val.length = k + 1)
    (nd : xs.val.Nodup) :
    ∃ a b : List (Slice Respect), a.length = 2 ^ k ∧ b.length = 2 ^ k ∧
      (∀ q : Slice Respect, q.val.length ≤ k → countM a q = countM b q) ∧
      countM a xs = ok 1 ∧ countM b xs = ok 0 := by
  obtain ⟨na, nb, agree, one, zero⟩ := parity_tight xs.val size nd
  obtain ⟨a, ha⟩ := as_slices (parity xs.val).1 fun r hr =>
    Nat.le_trans (parity_rows xs.val r (List.mem_append_left _ hr)).length_le xs.property
  obtain ⟨b, hb⟩ := as_slices (parity xs.val).2 fun r hr =>
    Nat.le_trans (parity_rows xs.val r (List.mem_append_right _ hr)).length_le xs.property
  rw [← ha, List.length_map] at na
  rw [← hb, List.length_map] at nb
  refine ⟨a, b, na, nb, ?_, ?_, ?_⟩
  · intro q hq
    rw [extracted_count, extracted_count, ha, hb, agree q.val hq]
  · rw [extracted_count, ha, one]
  · rw [extracted_count, hb, zero]

/-- info: 'Ethos.Verification.PassageCounts.count_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms count_empty

/-- info: 'Ethos.Verification.PassageCounts.count_dedup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_dedup

/-- info: 'Ethos.Verification.PassageCounts.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_bound

/-- info: 'Ethos.Verification.PassageCounts.support_recovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms support_recovery

/-- info: 'Ethos.Verification.PassageCounts.counts_iff_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counts_iff_perm

/-- info: 'Ethos.Verification.PassageCounts.recover_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recover_below

/-- info: 'Ethos.Verification.PassageCounts.parity_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parity_tight

/-- info: 'Ethos.Verification.PassageCounts.extracted_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extracted_count

/-- info: 'Ethos.Verification.PassageCounts.extracted_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extracted_lower_bound

/-- info: 'Ethos.Verification.PassageCounts.extracted_counts_iff_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extracted_counts_iff_perm

/-- info: 'Ethos.Verification.PassageCounts.extracted_recover_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extracted_recover_below

/-- info: 'Ethos.Verification.PassageCounts.extracted_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extracted_tight

end Ethos.Verification.PassageCounts
