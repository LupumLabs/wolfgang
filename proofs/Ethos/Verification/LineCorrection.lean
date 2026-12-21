import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
In the divided-line example the judge takes the excess above the half from
one part and adds it to the other (Ε.4 1132a25-29). The experiment supplies
a line of integral holdings, a common target and neighbor-to-neighbor transfers.
-/

set_option autoImplicit false

namespace Ethos.Verification.LineCorrection

/-- Net excess of the accounts in the first j positions. -/
def surplus (m : Nat) (xs : List Nat) (j : Nat) : Int :=
  ((xs.take j).sum : Int) - ((xs.take j).length : Int) * m

/-- The empty prefix contributes zero. The full prefix is outside the range. -/
def distance (m : Nat) (xs : List Nat) : Nat :=
  ∑ j ∈ Finset.range xs.length, (surplus m xs j).natAbs

/-- Sum of squared deviations of the individual holdings from the supplied target. -/
def energy (m : Nat) (xs : List Nat) : Int := (xs.map (fun x => ((x : Int) - m) ^ 2)).sum

/-- Exactly one unit passes between adjacent accounts. Each source explicitly has a unit. -/
inductive Step : List Nat → List Nat → Prop
  | right (pre : List Nat) (a b : Nat) (post : List Nat) :
      Step (pre ++ (a + 1) :: b :: post) (pre ++ a :: (b + 1) :: post)
  | left (pre : List Nat) (a b : Nat) (post : List Nat) :
      Step (pre ++ a :: (b + 1) :: post) (pre ++ (a + 1) :: b :: post)

def WeakStep (m : Nat) (s t : List Nat) : Prop := Step s t ∧ energy m t ≤ energy m s

def Progress (m : Nat) (s t : List Nat) : Prop := WeakStep m s t ∧ distance m t + 1 = distance m s

inductive Walk (edge : List Nat → List Nat → Prop) : Nat → List Nat → List Nat → Prop
  | nil (s) : Walk edge 0 s s
  | cons {n s t u} : edge s t → Walk edge n t u → Walk edge (n + 1) s u

theorem step_preserves_sum {s t : List Nat} (h : Step s t) : s.sum = t.sum := by
  cases h <;> simp [List.sum_append] <;> omega

theorem step_preserves_length {s t : List Nat} (h : Step s t) : s.length = t.length := by
  cases h <;> simp

theorem walk_preserves_sum {n : Nat} {s t : List Nat} (h : Walk Step n s t) : s.sum = t.sum := by
  induction h with
  | nil _ => rfl
  | cons edge _ ih => exact (step_preserves_sum edge).trans ih

theorem walk_preserves_length {n : Nat} {s t : List Nat} (h : Walk Step n s t) :
    s.length = t.length := by
  induction h with
  | nil _ => rfl
  | cons edge _ ih => exact (step_preserves_length edge).trans ih

theorem distance_three (m a b c : Nat) : distance m [a, b, c] =
    ((a : Int) - m).natAbs + ((a : Int) + b - 2 * m).natAbs := by
  simp [distance, Finset.sum_range_succ, surplus]

private theorem surplus_zero (m : Nat) (xs : List Nat) : surplus m xs 0 = 0 := by simp [surplus]

private theorem surplus_full {m : Nat} {xs : List Nat} (consistent : xs.sum = xs.length * m) :
    surplus m xs xs.length = 0 := by simp [surplus, consistent]

private theorem surplus_succ (m : Nat) (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    surplus m xs (i + 1) = surplus m xs i + (xs[i] : Int) - m := by
  unfold surplus
  rw [List.take_succ_eq_append_getElem hi]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add,
    List.length_append, List.length_cons, List.length_nil, Nat.cast_one]
  ring

/-- Only one cut changes when one unit moves right. -/
private theorem take_right (pre : List Nat) (a b : Nat) (post : List Nat) (j : Nat) :
    ((pre ++ a :: (b + 1) :: post).take j).sum + (if j = pre.length + 1 then 1 else 0) =
      ((pre ++ (a + 1) :: b :: post).take j).sum := by
  induction pre generalizing j with
  | nil =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => simp
      | succ j => simp [List.take_succ_cons]; omega
  | cons h pre ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have earlier := ih j
      simp only [List.cons_append, List.take_succ_cons, List.sum_cons, List.length_cons]
      split_ifs at * <;> omega

private theorem surplus_right (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) (j : Nat) :
    surplus m (pre ++ a :: (b + 1) :: post) j +
      (if j = pre.length + 1 then 1 else 0) = surplus m (pre ++ (a + 1) :: b :: post) j := by
  have moved := take_right pre a b post j
  unfold surplus
  simp only [List.length_take, List.length_append, List.length_cons] at *
  split_ifs at * <;> omega

private theorem distance_balance (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) :
    distance m (pre ++ a :: (b + 1) :: post) + (surplus m (pre ++ (a + 1) :: b :: post) (pre.length + 1)).natAbs =
      distance m (pre ++ (a + 1) :: b :: post) + (surplus m (pre ++ a :: (b + 1) :: post) (pre.length + 1)).natAbs := by
  let rhs := pre ++ a :: (b + 1) :: post
  let lhs := pre ++ (a + 1) :: b :: post
  let j := pre.length + 1
  let cuts := Finset.range lhs.length
  have inside : j ∈ cuts := by simp [cuts, lhs, j]
  have same : ∑ k ∈ cuts.erase j, (surplus m rhs k).natAbs =
      ∑ k ∈ cuts.erase j, (surplus m lhs k).natAbs := by
    apply Finset.sum_congr rfl
    intro k hk
    have ne := (Finset.mem_erase.mp hk).1
    have eq := surplus_right m pre a b post k
    change k ≠ pre.length + 1 at ne
    simp only [if_neg ne, add_zero] at eq
    exact congrArg Int.natAbs eq
  have lengths : rhs.length = lhs.length := (step_preserves_length (Step.right pre a b post)).symm
  change distance m rhs + (surplus m lhs j).natAbs = distance m lhs + (surplus m rhs j).natAbs
  simp only [distance, lengths]
  change (∑ k ∈ cuts, (surplus m rhs k).natAbs) + _ = (∑ k ∈ cuts, (surplus m lhs k).natAbs) + _
  have sr := Finset.sum_erase_add (s := cuts) (fun k => (surplus m rhs k).natAbs) inside
  have sl := Finset.sum_erase_add (s := cuts) (fun k => (surplus m lhs k).natAbs) inside
  omega

private theorem abs_neighbours {x y : Int} (eq : x + 1 = y) :
    (x.natAbs + 1 = y.natAbs ↔ 0 < y) ∧
    (y.natAbs + 1 = x.natAbs ↔ x < 0) ∧
    x.natAbs ≤ y.natAbs + 1 ∧ y.natAbs ≤ x.natAbs + 1 := by
  have bySign (k : Int) : k.natAbs = if k < 0 then (-k).toNat else k.toNat := by
    cases k <;> simp
  simp only [bySign]
  split_ifs <;> omega

private theorem distance_neighbours (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) :
    let lhs := pre ++ (a + 1) :: b :: post
    let rhs := pre ++ a :: (b + 1) :: post
    let j := pre.length + 1
    (distance m rhs + 1 = distance m lhs ↔ 0 < surplus m lhs j) ∧
    (distance m lhs + 1 = distance m rhs ↔ surplus m rhs j < 0) ∧
    distance m rhs ≤ distance m lhs + 1 ∧ distance m lhs ≤ distance m rhs + 1 := by
  dsimp only
  have shift := surplus_right m pre a b post (pre.length + 1)
  simp only at shift
  have facts := abs_neighbours shift
  have balance := distance_balance m pre a b post
  omega

/-- Change in the sum of squared deviations for a rightward move. -/
private theorem energy_difference (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) :
    energy m (pre ++ (a + 1) :: b :: post) - energy m (pre ++ a :: (b + 1) :: post) =
      2 * ((a : Int) - b) := by
  simp [energy, List.sum_append]
  ring

/-- A rightward transfer shortens the route by one at weakly decreasing energy
precisely when the left prefix is in surplus and the donor has the larger holding. -/
theorem right_progress_iff (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) :
    Progress m (pre ++ (a + 1) :: b :: post) (pre ++ a :: (b + 1) :: post) ↔
      0 < surplus m (pre ++ (a + 1) :: b :: post) (pre.length + 1) ∧ b < a + 1 := by
  have dist := (distance_neighbours m pre a b post).1
  have energyEq := energy_difference m pre a b post
  constructor
  · rintro ⟨⟨_, weak⟩, down⟩
    exact ⟨dist.mp down, by omega⟩
  · rintro ⟨sign, larger⟩
    exact ⟨⟨Step.right pre a b post, by omega⟩, dist.mpr sign⟩

theorem left_progress_iff (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) :
    Progress m (pre ++ a :: (b + 1) :: post) (pre ++ (a + 1) :: b :: post) ↔
      surplus m (pre ++ a :: (b + 1) :: post) (pre.length + 1) < 0 ∧ a < b + 1 := by
  have dist := (distance_neighbours m pre a b post).2.1
  have energyEq := energy_difference m pre a b post
  constructor
  · rintro ⟨⟨_, weak⟩, down⟩
    exact ⟨dist.mp down, by omega⟩
  · rintro ⟨sign, larger⟩
    exact ⟨⟨Step.left pre a b post, by omega⟩, dist.mpr sign⟩

theorem lower_bound (m : Nat) {n : Nat} {s t : List Nat} (path : Walk Step n s t) :
    distance m s ≤ n + distance m t := by
  induction path with
  | nil _ => simp
  | @cons n s t u edge _ ih =>
    have once : distance m s ≤ distance m t + 1 := by
      cases edge with
      | right pre a b post => exact (distance_neighbours m pre a b post).2.2.2
      | left pre a b post => exact (distance_neighbours m pre a b post).2.2.1
    omega

theorem distance_uniform (m n : Nat) : distance m (List.replicate n m) = 0 := by
  simp [distance, surplus]

private theorem uniform_of_zero (m : Nat) (xs : List Nat)
    (consistent : xs.sum = xs.length * m) (zero : distance m xs = 0) :
    xs = List.replicate xs.length m := by
  have cut (j : Nat) (hj : j ≤ xs.length) : surplus m xs j = 0 := by
    rcases lt_or_eq_of_le hj with lt | rfl
    · have bound : (surplus m xs j).natAbs ≤ distance m xs :=
        Finset.single_le_sum (fun k _ => Nat.zero_le (surplus m xs k).natAbs) (Finset.mem_range.mpr lt)
      have absZero : (surplus m xs j).natAbs = 0 := by omega
      exact Int.natAbs_eq_zero.mp absZero
    · exact surplus_full consistent
  apply List.ext_getElem (by simp)
  intro i hi ht
  rw [List.getElem_replicate ht]
  have diff := surplus_succ m xs i hi
  rw [cut i (by omega), cut (i + 1) (by omega)] at diff
  omega

/-- At the first occurrence of a positive maximum the left neighbor is strictly
smaller and the right neighbor is at most the maximum. The exterior values are zero. -/
private theorem positive_cut (f : Nat → Int) (n : Nat) (left : f 0 = 0)
    (right : f (n + 1) = 0) (existsPositive : ∃ k, k ≤ n ∧ 0 < f k) :
    ∃ j, 0 < j ∧ j ≤ n ∧ 0 < f j ∧ f (j - 1) + f (j + 1) < 2 * f j := by
  obtain ⟨a, ha, biggest⟩ := Finset.exists_max_image (Finset.range (n + 2)) f ⟨0, by simp⟩
  have ha' := Finset.mem_range.mp ha
  obtain ⟨k, hk, positive⟩ := existsPositive
  have maxPos := lt_of_lt_of_le positive (biggest k (Finset.mem_range.mpr (by omega)))
  have attained : ∃ j, f j = f a := ⟨a, rfl⟩
  let j := Nat.find attained
  have eq : f j = f a := Nat.find_spec attained
  have ja : j ≤ a := Nat.find_min' attained (m := a) rfl
  have j0 : 0 < j := by
    by_contra! h
    have h' : j = 0 := by omega
    rw [h', left] at eq
    omega
  have jn : j ≤ n := by
    by_contra! h
    have h' : j = n + 1 := by omega
    rw [h', right] at eq
    omega
  have smaller : f (j - 1) ≠ f a := Nat.find_min attained (m := j - 1) (by change j - 1 < j; omega)
  have prev := biggest (j - 1) (Finset.mem_range.mpr (by omega))
  have next := biggest (j + 1) (Finset.mem_range.mpr (by omega))
  exact ⟨j, j0, jn, by omega, by omega⟩

/-- At every nonzero balanced prefix profile there is a move lowering the cut
cost by one whose donor is strictly larger than its recipient. -/
private theorem productive_cut (f : Nat → Int) (n : Nat) (left : f 0 = 0) (right : f (n + 1) = 0)
    (nz : ∃ k, k ≤ n ∧ f k ≠ 0) :
    ∃ j, 0 < j ∧ j ≤ n ∧
      ((0 < f j ∧ f (j - 1) + f (j + 1) < 2 * f j) ∨
       (f j < 0 ∧ 2 * f j < f (j - 1) + f (j + 1))) := by
  obtain ⟨k, hk, ne⟩ := nz
  by_cases positive : 0 < f k
  · obtain ⟨j, hj, hjn, sign, drop⟩ := positive_cut f n left right ⟨k, hk, positive⟩
    exact ⟨j, hj, hjn, Or.inl ⟨sign, drop⟩⟩
  · have nz' : 0 < -f k := by omega
    obtain ⟨j, hj, hjn, sign, drop⟩ :=
      positive_cut (fun x => -f x) n (by simp [left]) (by simp [right]) ⟨k, hk, nz'⟩
    exact ⟨j, hj, hjn, Or.inr ⟨by omega, by omega⟩⟩

private theorem edge_at {xs : List Nat} {j : Nat} (positive : 0 < j) (inside : j < xs.length) :
    ∃ pre a b post, xs = pre ++ a :: b :: post ∧ pre.length + 1 = j := by
  let pre := xs.take (j - 1)
  have enough : 2 ≤ (xs.drop (j - 1)).length := by simp; omega
  have reconstruct := List.take_append_drop (j - 1) xs
  cases e : xs.drop (j - 1) with
  | nil => simp [e] at enough
  | cons a rest =>
    cases rest with
    | nil => simp [e] at enough
    | cons b post =>
      refine ⟨pre, a, b, post, ?_, ?_⟩
      · rw [e] at reconstruct
        exact reconstruct.symm
      · simp [pre]; omega

private theorem adjacent_gap (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) :
    let xs := pre ++ a :: b :: post
    2 * surplus m xs (pre.length + 1) - surplus m xs pre.length - surplus m xs (pre.length + 2) =
      (a : Int) - b := by
  simp [surplus, List.take_length_add_append, List.sum_append]
  ring

/-- Any nonzero balanced profile has an adjacent legal move paying down one cut
unit, with squared deviation weakly decreasing. -/
theorem progress_exists (m : Nat) (xs : List Nat) (consistent : xs.sum = xs.length * m)
    (nz : distance m xs ≠ 0) : ∃ ys, Progress m xs ys := by
  have interior : ∃ k, k < xs.length ∧ surplus m xs k ≠ 0 := by
    by_contra! all
    apply nz
    exact Finset.sum_eq_zero (fun k hk => by simp [all k (Finset.mem_range.mp hk)])
  obtain ⟨k, hk, nonzero⟩ := interior
  have endAt : xs.length - 1 + 1 = xs.length := by omega
  obtain ⟨j, positive, inside, direction⟩ := productive_cut (surplus m xs) (xs.length - 1)
    (surplus_zero m xs) (by rw [endAt]; exact surplus_full consistent) ⟨k, by omega, nonzero⟩
  obtain ⟨pre, a, b, post, rfl, rfl⟩ := edge_at positive (by omega : j < xs.length)
  have gap := adjacent_gap m pre a b post
  simp only [Nat.add_sub_cancel, show pre.length + 1 + 1 = pre.length + 2 by omega] at direction
  rcases direction with ⟨sign, drop⟩ | ⟨sign, drop⟩
  · have rich : b < a := by omega
    cases a with
    | zero => omega
    | succ a =>
      exact ⟨_, (right_progress_iff m pre a b post).mpr ⟨sign, rich⟩⟩
  · have rich : a < b := by omega
    cases b with
    | zero => omega
    | succ b =>
      exact ⟨_, (left_progress_iff m pre a b post).mpr ⟨sign, rich⟩⟩

theorem attains_without_energy_increase (m : Nat) (xs : List Nat)
    (consistent : xs.sum = xs.length * m) :
    Walk (WeakStep m) (distance m xs) xs (List.replicate xs.length m) := by
  suffices all : ∀ (n : Nat) (s : List Nat), s.sum = s.length * m → distance m s = n →
      Walk (WeakStep m) n s (List.replicate s.length m) from all _ _ consistent rfl
  intro n
  induction n with
  | zero =>
    intro s matched zero
    rw [← uniform_of_zero m s matched zero]
    exact .nil _
  | succ n ih =>
    intro s matched current
    obtain ⟨t, weak, lower⟩ := progress_exists m s matched (by omega)
    have sameLength := step_preserves_length weak.1
    have next : t.sum = t.length * m := by
      rw [← step_preserves_sum weak.1, ← sameLength, matched]
    rw [sameLength]
    exact .cons weak (ih t next (by omega))

/-- An energy-nonincreasing walk attains the cut distance. Every legal walk
to the same target, including those that raise energy, takes at least this many moves. -/
theorem exact_minimum (m : Nat) (xs : List Nat) (consistent : xs.sum = xs.length * m) :
    Walk (WeakStep m) (distance m xs) xs (List.replicate xs.length m) ∧
      ∀ n, Walk Step n xs (List.replicate xs.length m) → distance m xs ≤ n := by
  refine ⟨attains_without_energy_increase m xs consistent, fun n path => ?_⟩
  simpa only [distance_uniform, Nat.add_zero] using lower_bound m path

theorem weak_walk_legal {m n : Nat} {s t : List Nat} (h : Walk (WeakStep m) n s t) :
    Walk Step n s t := by
  induction h with
  | nil _ => exact .nil _
  | cons edge _ ih => exact .cons edge.1 ih

/-- When the total matches the target, a productive move starts a shortest
energy-nonincreasing correction all the way to equal holdings. -/
theorem progress_iff_shortest_continuation (m : Nat) {s t : List Nat}
    (consistent : s.sum = s.length * m) :
    Progress m s t ↔ WeakStep m s t ∧
      ∃ n, n + 1 = distance m s ∧ Walk (WeakStep m) n t (List.replicate s.length m) := by
  constructor
  · rintro ⟨weak, down⟩
    have lengthEq := step_preserves_length weak.1
    have next : t.sum = t.length * m := by
      rw [← step_preserves_sum weak.1, ← lengthEq, consistent]
    refine ⟨weak, distance m t, down, ?_⟩
    rw [lengthEq]
    exact (exact_minimum m t next).1
  · rintro ⟨weak, n, budget, suffix⟩
    have remaining : distance m t ≤ n := by
      simpa only [distance_uniform, Nat.add_zero] using lower_bound m (weak_walk_legal suffix)
    have first := lower_bound m (show Walk Step 1 s t from .cons weak.1 (.nil t))
    exact ⟨weak, by omega⟩

theorem equalizable_iff (m : Nat) (xs : List Nat) :
    (∃ n, Walk Step n xs (List.replicate xs.length m)) ↔ xs.sum = xs.length * m := by
  constructor
  · rintro ⟨n, path⟩
    simpa only [List.sum_replicate_nat] using walk_preserves_sum path
  · intro consistent
    exact ⟨_, weak_walk_legal ((exact_minimum m xs consistent).1)⟩

private theorem strict_gap {m : Nat} {xs ys : List Nat} (h : Step xs ys)
    (strict : energy m ys < energy m xs) :
    ∃ pre a b post, xs = pre ++ a :: b :: post ∧ (a + 1 < b ∨ b + 1 < a) := by
  cases h with
  | right pre a b post =>
    have delta := energy_difference m pre a b post
    exact ⟨pre, a + 1, b, post, rfl, Or.inr (by omega)⟩
  | left pre a b post =>
    have delta := energy_difference m pre a b post
    exact ⟨pre, a, b + 1, post, rfl, Or.inl (by omega)⟩

/-- A shortest two-step correction exists. Every possible first step that
preserves or reduces squared deviation is initially neutral. -/
theorem strict_stalls :
    Walk (WeakStep 1) 2 [2, 1, 0] [1, 1, 1] ∧
      ¬ ∃ t, Step [2, 1, 0] t ∧ energy 1 t < energy 1 [2, 1, 0] := by
  refine ⟨(exact_minimum 1 [2, 1, 0] (by decide)).1, ?_⟩
  rintro ⟨t, move, decrease⟩
  obtain ⟨pre, a, b, post, eq, gap⟩ := strict_gap move decrease
  rcases pre with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at eq
    omega
  · simp at eq
    omega
  · have lengthEq := congrArg List.length eq
    simp at lengthEq
    omega


/-- info: 'Ethos.Verification.LineCorrection.step_preserves_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_preserves_sum

/-- info: 'Ethos.Verification.LineCorrection.step_preserves_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_preserves_length

/-- info: 'Ethos.Verification.LineCorrection.walk_preserves_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms walk_preserves_sum

/-- info: 'Ethos.Verification.LineCorrection.walk_preserves_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms walk_preserves_length

/-- info: 'Ethos.Verification.LineCorrection.distance_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms distance_three

/-- info: 'Ethos.Verification.LineCorrection.right_progress_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms right_progress_iff

/-- info: 'Ethos.Verification.LineCorrection.left_progress_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms left_progress_iff

/-- info: 'Ethos.Verification.LineCorrection.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_bound

/-- info: 'Ethos.Verification.LineCorrection.distance_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms distance_uniform

/-- info: 'Ethos.Verification.LineCorrection.progress_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms progress_exists

/-- info: 'Ethos.Verification.LineCorrection.attains_without_energy_increase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms attains_without_energy_increase

/-- info: 'Ethos.Verification.LineCorrection.exact_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_minimum

/-- info: 'Ethos.Verification.LineCorrection.weak_walk_legal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms weak_walk_legal

/-- info: 'Ethos.Verification.LineCorrection.progress_iff_shortest_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms progress_iff_shortest_continuation

/-- info: 'Ethos.Verification.LineCorrection.equalizable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms equalizable_iff

/-- info: 'Ethos.Verification.LineCorrection.strict_stalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strict_stalls

end Ethos.Verification.LineCorrection
