import Readings.Funs
import Ethos.Verification.StarterCapacity
import Mathlib.Tactic.FinCases

/-!
On one supplied route an observer sees eight first actions. Which
starters could have been omitted from that display? No bound on the
number of starters is assumed in the inverse question.
-/

namespace Ethos.Verification.StarterReadings

open Aeneas Aeneas.Std Result readings DeliberationOrder StarterTriples

set_option autoImplicit false

abbrev Masks := Aeneas.Std.Array U32 8#usize

def atIndex (t : Masks) (i : Fin 8) : U32 :=
  t.val[i.val]'(by rw [t.property]; exact i.isLt)

set_option maxHeartbeats 1200000 in
/-- Check every consistent pair of bit requests against the extracted array. -/
theorem table_exact : ∃ t, starter_masks = ok t ∧ CoversBits 32 (fun i => (atIndex t i).val) := by
  refine ⟨_, rfl, ?_⟩
  unfold CoversBits
  decide +kernel

def score (mask x : U32) : Nat := x.val ^^^ mask.val

private theorem pick (mask first step : U32) :
    first_under mask first step = ok (if score mask first < score mask step then step else first) := by
  simp [first_under, lift, gt_iff_lt, score, apply_ite Result.ok]

def scan (mask x : U32) (xs : List U32) : Result U32 :=
  xs.foldlM (first_under mask) x

private theorem maximum_score (mask x : U32) (xs : List U32) :
    ∃ y, scan mask x xs = ok y ∧ y ∈ x :: xs ∧ ∀ z ∈ x :: xs, score mask z ≤ score mask y := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨x, rfl, by simp⟩
  | append_singleton xs z ih =>
    obtain ⟨y, run, hy, top⟩ := ih
    unfold scan at *
    rw [List.foldlM_append, run, bind_tc_ok, List.foldlM_cons, pick, bind_tc_ok, List.foldlM_nil]
    refine ⟨_, rfl, ?_⟩
    rw [← List.cons_append]
    split
    · rename_i gt
      refine ⟨by simp, fun a ha => ?_⟩
      rcases List.mem_append.mp ha with h | h
      · exact (top a h).trans gt.le
      · exact le_of_eq (congrArg (score mask) (List.mem_singleton.mp h))
    · rename_i le
      refine ⟨List.mem_append_left _ hy, fun a ha => ?_⟩
      rcases List.mem_append.mp ha with h | h
      · exact top a h
      · rw [List.mem_singleton.mp h]
        exact Nat.le_of_not_gt le

/-- The fold is insensitive to repetitions and presentation order. -/
theorem scan_iff (mask x : U32) (xs : List U32) (y : U32) :
    scan mask x xs = ok y ↔ y ∈ x :: xs ∧ ∀ z ∈ x :: xs, score mask z ≤ score mask y := by
  obtain ⟨w, run, hw, win⟩ := maximum_score mask x xs
  constructor
  · intro eq
    obtain rfl := Result.ok.inj (eq.symm.trans run)
    exact ⟨hw, win⟩
  · rintro ⟨hy, top⟩
    have eq : w = y := UScalar.eq_of_val_eq (Nat.xor_left_inj.mp (le_antisymm (top w hw) (win y hy)))
    exact eq ▸ run

abbrev Display := Fin 8 → U32

/-- A display establishes its winners. Any additional starter must
lose against the recorded winner under each of the same priorities. -/
def Fits (t : Masks) (d : Display) (s : Finset U32) : Prop :=
  (∀ i, d i ∈ s) ∧ ∀ x ∈ s, ∀ i, first_under (atIndex t i) (d i) x = ok (d i)

private theorem retained (mask y x : U32) :
    first_under mask y x = ok y ↔ score mask x ≤ score mask y := by
  rw [pick]
  split
  · rename_i lt
    have ne : x ≠ y := fun h => lt.ne (congrArg (score mask) h.symm)
    simp [ne, lt.not_ge]
  · rename_i le
    simp [Nat.le_of_not_gt le]

theorem fits_iff (t : Masks) (d : Display) (x : U32) (xs : List U32) :
    Fits t d (x :: xs).toFinset ↔ ∀ i, scan (atIndex t i) x xs = ok (d i) := by
  simp only [Fits, List.mem_toFinset, retained, scan_iff]
  exact ⟨fun ⟨wins, top⟩ i => ⟨wins i, fun y hy => top y hy i⟩,
    fun h => ⟨fun i => (h i).1, fun y hy i => (h i).2 y hy⟩⟩

variable {t : Masks} {d : Display} {s : Finset U32}

/-- The displayed actions alone reproduce the entire observation. -/
theorem established_iff (obs : Fits t d s) (x : U32) :
    (∀ r, Fits t d r → x ∈ r) ↔ ∃ i, d i = x := by
  constructor
  · intro necessary
    let shown := Finset.univ.image d
    have small : Fits t d shown := by
      refine ⟨fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, fun y hy => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact obs.2 _ (obs.1 i)
    simpa [shown] using necessary shown small
  · rintro ⟨i, rfl⟩ _ fits
    exact fits.1 i

/-- If a candidate displaces no recorded winner, adding it
to the true set of starters gives an indistinguishable alternative. -/
theorem possible_iff (obs : Fits t d s) (x : U32) :
    (∃ r, Fits t d r ∧ x ∈ r) ↔ ∀ i, first_under (atIndex t i) (d i) x = ok (d i) := by
  constructor
  · rintro ⟨r, fits, hx⟩
    exact fits.2 _ hx
  · intro le
    refine ⟨insert x s, ⟨fun i => Finset.mem_insert_of_mem (obs.1 i), ?_⟩,
      Finset.mem_insert_self _ _⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact le
    · exact obs.2 _ hy

private def label : U32 ↪ Fin (2^32) :=
  ⟨fun x => ⟨x.val, x.bv.isLt⟩, fun _ _ h => UScalar.eq_of_val_eq (congrArg Fin.val h)⟩

/-- Every starter appears, provided the bound is supplied independently. -/
theorem narrow_iff (table : starter_masks = ok t) (obs : Fits t d s)
    (small : s.card ≤ 3) (x : U32) : (∃ i, d i = x) ↔ x ∈ s := by
  obtain ⟨u, h, cover⟩ := table_exact
  obtain rfl := Result.ok.inj (h.symm.trans table)
  refine ⟨fun ⟨i, eq⟩ => eq ▸ obs.1 i, fun hx => ?_⟩
  have all := shows_narrow (fun _ : Unit => s) (fun _ => small) label cover
  obtain ⟨i, top⟩ := all () x hx
  refine ⟨i, ?_⟩
  by_contra ne
  exact (top _ (obs.1 i) ne).not_ge ((retained _ _ _).mp (obs.2 x hx i))

/-- Complete recovery of possible last discoveries (Γ.3 1112b15-25)
from the extracted folds on any enumeration of a narrow route. -/
theorem discovery_iff (table : starter_masks = ok t) (r : Route U32)
    (small : (starts r).card ≤ 3) (a : U32) (xs : List U32)
    (row : (a :: xs).toFinset = starts r) (x : U32) :
    (∃ i, scan (atIndex t i) a xs = ok x) ↔ ∃ ys, Analysis r (ys ++ [x]) := by
  choose d run _ using fun i => maximum_score (atIndex t i) a xs
  have obs := (fits_iff t d a xs).mpr run
  rw [row] at obs
  rw [last_in_analysis_iff, ← narrow_iff table obs small]
  simp only [run, Result.ok.injEq]

/-- With at most two distinct winners the observer knows the whole set,
even when no bound on the true number of starters was supplied. -/
theorem two_winners (table : starter_masks = ok t) (obs : Fits t d s)
    (few : (Finset.univ.image d).card ≤ 2) : s = Finset.univ.image d := by
  let shown := Finset.univ.image d
  have subset : shown ⊆ s := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact obs.1 i
  refine Finset.Subset.antisymm (fun x hx => ?_) subset
  have fits : Fits t d (insert x shown) := by
    refine ⟨fun i => Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), fun y hy => obs.2 y ?_⟩
    exact Finset.insert_subset hx subset hy
  have small : (insert x shown).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ few)
  obtain ⟨i, eq⟩ := (narrow_iff table fits small x).mpr (Finset.mem_insert_self _ _)
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, eq⟩

/-- Three winners can hide a fourth starter. -/
theorem hidden_fourth (table : starter_masks = ok t) :
    ∀ i, scan (atIndex t i) 0#u32 [2#u32, 16#u32] =
      scan (atIndex t i) 0#u32 [1#u32, 2#u32, 16#u32] := by
  unfold starter_masks at table
  obtain rfl := Result.ok.inj table
  intro i
  fin_cases i <;> rfl

/-- info: 'Ethos.Verification.StarterReadings.table_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms table_exact

/-- info: 'Ethos.Verification.StarterReadings.scan_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan_iff

/-- info: 'Ethos.Verification.StarterReadings.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fits_iff

/-- info: 'Ethos.Verification.StarterReadings.established_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms established_iff

/-- info: 'Ethos.Verification.StarterReadings.possible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms possible_iff

/-- info: 'Ethos.Verification.StarterReadings.narrow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms narrow_iff

/-- info: 'Ethos.Verification.StarterReadings.discovery_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms discovery_iff

/-- info: 'Ethos.Verification.StarterReadings.two_winners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_winners

/-- info: 'Ethos.Verification.StarterReadings.hidden_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hidden_fourth

end Ethos.Verification.StarterReadings
