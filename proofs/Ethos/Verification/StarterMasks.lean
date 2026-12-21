import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.LYM

/-!
An observer can keep a fixed list of priorities across all routes
with at most three starters. To win against two rivals, a starter needs
at most two bit positions oriented in its favour. The rivals may coincide,
as on a route with only two starters.
-/

set_option autoImplicit false

namespace DeliberationOrder

variable {m w : Nat} {mask : Fin m → Nat}

/-- A row of the mask table for every consistent pair of bit requests.
Taking the same index twice requires each single bit to occur both ways. -/
def CoversBits (w : Nat) (mask : Fin m → Nat) : Prop :=
  ∀ i j : Fin w, ∀ a b : Bool, (i = j → a = b) → ∃ k : Fin m,
    (mask k).testBit i.val = a ∧ (mask k).testBit j.val = b

/-- Higher priority wins. Each one in the mask reverses one bit comparison. -/
def xorPriority (mask : Fin m → Nat) (k : Fin m) (x : Nat) : Nat := x ^^^ mask k

theorem xorPriority_injective (mask : Fin m → Nat) (k : Fin m) :
    Function.Injective (xorPriority mask k) :=
  fun _ _ eq => Nat.xor_left_inj.mp eq

/-- Above the leading difference the two priorities agree for every mask.
At the difference itself choose the mask bit that gives x a one. -/
private theorem decisive_bit {x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (ne : x ≠ y) :
    ∃ i : Fin w, ∀ t : Nat, t.testBit i.val = !(x.testBit i.val) → y ^^^ t < x ^^^ t := by
  obtain ⟨i, hi, above⟩ := Nat.exists_most_significant_bit (Nat.xor_ne_zero_iff.mpr ne)
  have bound := (Nat.ge_two_pow_of_testBit hi).trans_lt (Nat.xor_lt_two_pow hx hy)
  refine ⟨⟨i, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound⟩, ?_⟩
  intro t ht
  change t.testBit i = !(x.testBit i) at ht
  have win : (x ^^^ t).testBit i = true := by simp [ht]
  rw [show y ^^^ t = (x ^^^ y) ^^^ (x ^^^ t) by
    rw [Nat.xor_comm x y, ← Nat.xor_assoc, Nat.xor_xor_cancel_right]]
  refine Nat.lt_of_testBit i ?_ win fun j hj => ?_
  · rw [Nat.testBit_xor, hi, win]
    rfl
  · rw [Nat.testBit_xor, above j hj, Bool.false_xor]

/-- Simultaneous victory over the two named rivals. When the two leading
differences coincide the requested orientations agree automatically. -/
theorem CoversBits.wins (h : CoversBits w mask) {x y z : Nat}
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hz : z < 2 ^ w) (hxy : x ≠ y) (hxz : x ≠ z) :
    ∃ k, xorPriority mask k y < xorPriority mask k x ∧
      xorPriority mask k z < xorPriority mask k x := by
  obtain ⟨i, left⟩ := decisive_bit hx hy hxy
  obtain ⟨j, right⟩ := decisive_bit hx hz hxz
  obtain ⟨k, hi, hj⟩ := h i j (!(x.testBit i.val)) (!(x.testBit j.val)) (by rintro rfl; rfl)
  exact ⟨k, left _ hi, right _ hj⟩

/-! ## Constructing the table -/

private def pack (f : Fin w → Bool) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn f)).toNat

private theorem pack_bit (f : Fin w → Bool) (i : Fin w) :
    (pack f).testBit i.val = f i := by
  rw [pack, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem pack_lt (f : Fin w → Bool) : pack f < 2 ^ w := by
  simpa [pack] using (BitVec.ofBoolListLE (List.ofFn f)).isLt

variable {r : Nat}

/-- Take the first w sets of size r in colexicographic order. -/
private def columns (hw : w ≤ m.choose r) : Fin w ↪ Finset (Fin m) :=
  let sets := ((Finset.univ : Finset (Fin m)).powersetCard r).map toColex.toEmbedding
  (sets.orderEmbOfCardLe (by simpa [sets] using hw)).toEmbedding.trans ofColex.toEmbedding

private theorem columns_card (hw : w ≤ m.choose r) (i : Fin w) :
    (columns hw i).card = r := by
  let sets := ((Finset.univ : Finset (Fin m)).powersetCard r).map toColex.toEmbedding
  have h : w ≤ sets.card := by simpa [sets] using hw
  obtain ⟨s, hs, eq⟩ := Finset.mem_map.mp (sets.orderEmbOfCardLe_mem h i)
  change (ofColex (sets.orderEmbOfCardLe h i)).card = r
  rw [← eq]
  exact (Finset.mem_powersetCard.mp hs).2

/-- Row zero is all ones. The remaining rows encode distinct columns
of weight r, one column per bit of the starter identifier. -/
def layerMasks (hw : w ≤ m.choose r) : Fin (m + 1) → Nat :=
  Fin.cases (pack (fun _ : Fin w => true))
    (fun k => pack (fun i => decide (k ∈ columns hw i)))

theorem layerMasks_lt (hw : w ≤ m.choose r) (k : Fin (m + 1)) :
    layerMasks hw k < 2 ^ w := by
  cases k using Fin.cases <;> exact pack_lt _

/-- The all-ones row supplies 11. Two columns occupy at most 2r other rows,
leaving a common zero. Equal weights prevent strict containment, supplying
both 10 and 01 for distinct columns. -/
theorem layerMasks_cover (hw : w ≤ m.choose r) (hr : 2 * r < m) :
    CoversBits w (layerMasks hw) := by
  have single (i j : Fin w) (ne : i ≠ j) : ∃ k ∈ columns hw i, k ∉ columns hw j := by
    apply Finset.not_subset.mp
    exact fun sub => ne ((columns hw).injective (Finset.eq_of_subset_of_card_le sub
      (by rw [columns_card, columns_card])))
  intro i j a b agree
  cases a <;> cases b
  · have small : (columns hw i ∪ columns hw j).card < (Finset.univ : Finset (Fin m)).card := by
      apply (Finset.card_union_le _ _).trans_lt
      simpa [columns_card, two_mul] using hr
    obtain ⟨k, _, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    refine ⟨k.succ, ?_⟩
    simpa [layerMasks, pack_bit] using outside
  · obtain ⟨k, hj, hi⟩ := single j i (fun eq => Bool.false_ne_true (agree eq.symm))
    exact ⟨k.succ, by simp [layerMasks, pack_bit, hi, hj]⟩
  · obtain ⟨k, hi, hj⟩ := single i j (fun eq => Bool.false_ne_true (agree eq).symm)
    exact ⟨k.succ, by simp [layerMasks, pack_bit, hi, hj]⟩
  · exact ⟨0, by simp [layerMasks, pack_bit]⟩

/-- In particular, 2d + 2 common priorities suffice on doubly exponential
identifier spaces. The binomial construction can do better, for example
eight priorities already cover 35-bit identifiers. -/
theorem masks_for_powers (d : Nat) :
    ∃ mask : Fin (2 * d + 2) → Nat, (∀ k, mask k < 2 ^ (2 ^ d)) ∧ CoversBits (2 ^ d) mask := by
  have width : 2 ^ d ≤ (2 * d + 1).choose d := by
    induction d with
    | zero => decide
    | succ d ih =>
      have eq : (2 * d + 1).choose (d + 1) = (2 * d + 1).choose d := by
        rw [show 2 * d + 1 = d + 1 + d by omega, Nat.choose_symm_add]
      calc
        2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, Nat.mul_two]
        _ ≤ (2 * d + 1).choose d + (2 * d + 1).choose (d + 1) := by rw [eq]; exact add_le_add ih ih
        _ = (2 * d + 2).choose (d + 1) := (Nat.choose_succ_succ' _ _).symm
        _ ≤ (2 * (d + 1) + 1).choose (d + 1) := Nat.choose_le_choose _ (by omega)
  exact ⟨layerMasks width, layerMasks_lt width, layerMasks_cover width (Nat.lt_succ_self _)⟩

/-! ## Testing the specification on the full identifier space -/

private theorem flip_forces_bit {x t i : Nat} (lt : (x ^^^ 2 ^ i) ^^^ t < x ^^^ t) :
    t.testBit i = !(x.testBit i) := by
  apply Bool.eq_not_of_ne
  intro eq
  have lose : (x ^^^ t).testBit i = false := by simp [eq]
  rw [Nat.xor_assoc, Nat.xor_comm (2 ^ i), ← Nat.xor_assoc] at lt
  refine lt.asymm (Nat.lt_of_testBit i lose ?_ fun j hj => ?_)
  · simp [lose]
  · simp [Nat.testBit_two_pow_of_ne hj.ne]

/-- On the full domain the bit test is also necessary. Start with x
encoding the two desired orientations and give it one rival per request,
differing from x only at the corresponding bit. -/
theorem coversBits_iff (w : Nat) (mask : Fin m → Nat) :
    CoversBits w mask ↔ ∀ x y z : Nat, x < 2 ^ w → y < 2 ^ w → z < 2 ^ w → x ≠ y → x ≠ z →
      ∃ k, xorPriority mask k y < xorPriority mask k x ∧
        xorPriority mask k z < xorPriority mask k x := by
  refine ⟨fun h _ _ _ => h.wins, ?_⟩
  intro wins i j a b agree
  let x := pack (fun l : Fin w => if l = i then !a else !b)
  have hx : x < 2 ^ w := pack_lt _
  have bound (l : Fin w) : x ^^^ 2 ^ l.val < 2 ^ w :=
    Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) l.isLt)
  have ne (l : Fin w) : x ≠ x ^^^ 2 ^ l.val := by
    intro eq
    have diff : x ^^^ 0 = x ^^^ 2 ^ l.val := (Nat.xor_zero _).trans eq
    exact (Nat.pow_pos (by decide : 0 < 2) (n := l.val)).ne (Nat.xor_right_inj.mp diff)
  obtain ⟨k, hi, hj⟩ := wins x _ _ hx (bound i) (bound j) (ne i) (ne j)
  refine ⟨k, (flip_forces_bit hi).trans ?_, (flip_forces_bit hj).trans ?_⟩
  · simp [x, pack_bit]
  · by_cases eq : j = i
    · simp [x, pack_bit, eq, agree eq.symm]
    · simp [x, pack_bit, eq]

/-! ## Exact capacity of XOR priorities -/

/-- Extend an intersecting antichain of small sets to the middle layer.
Its upward closure there is still intersecting. The unused middle sets
can be adjoined to the original antichain, so Sperner's theorem says
that the extension has at least as many sets as we started with. -/
private theorem small_antichain (col : Fin w → Finset (Fin m))
    (size : ∀ i, (col i).card ≤ m / 2) (sep : ∀ i j, col i ⊆ col j → i = j)
    (hit : ∀ i j, ∃ k ∈ col i, k ∈ col j) :
    w ≤ (m - 1).choose (m / 2 - 1) := by
  let middle := (Finset.univ : Finset (Fin m)).powersetCard (m / 2)
  let active (s : Finset (Fin m)) := ∃ i, col i ⊆ s
  let used := middle.filter active
  let unused := middle.filter fun s => ¬ active s
  let original := Finset.univ.image col
  have disj : Disjoint original unused := by
    refine Finset.disjoint_left.mpr ?_
    intro s hs bad
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact (Finset.mem_filter.mp bad).2 ⟨i, Finset.Subset.refl _⟩
  have bound {s} (hs : s ∈ unused) : s.card = m / 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
  have anti : IsAntichain (· ⊆ ·) (↑(original ∪ unused) : Set (Finset (Fin m))) := by
    intro s hs t ht ne sub
    have lt := Finset.card_lt_card (ssubset_of_subset_of_ne sub ne)
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      rcases Finset.mem_union.mp ht with ht | ht
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        exact ne (congrArg col (sep i j sub))
      · exact (Finset.mem_filter.mp ht).2 ⟨i, sub⟩
    · rw [bound hs] at lt
      rcases Finset.mem_union.mp ht with ht | ht
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        exact (size j).not_gt lt
      · exact (bound ht).le.not_gt lt
  have lower : w ≤ used.card := by
    have slots : used.card + unused.card = middle.card := Finset.card_filter_add_card_filter_not _
    have count : original.card = w := by
      have inj : Function.Injective col := fun i j eq => sep i j (by rw [eq])
      simp [original, Finset.card_image_of_injective _ inj]
    have upper := anti.sperner
    rw [Finset.card_union_of_disjoint disj, count, Fintype.card_fin] at upper
    simp only [middle, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at slots
    omega
  apply lower.trans
  refine Finset.erdos_ko_rado ?_ (fun _ hs =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2) (le_refl _)
  intro s hs t ht bad
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨k, hki, hkj⟩ := hit i j
  exact Finset.disjoint_left.mp bad (hi hki) (hj hkj)

/-- Keep the less frequent bit of each column, breaking ties arbitrarily.
Coverage forces these sets to meet and forbids one from containing another. -/
private theorem width_bound (h : CoversBits w mask) :
    w ≤ (m - 1).choose (m / 2 - 1) := by
  let rows (i : Fin w) (b : Bool) := Finset.univ.filter fun k => (mask k).testBit i.val = b
  have small (i : Fin w) : ∃ b, (rows i b).card ≤ m / 2 := by
    have total : (rows i false).card + (rows i true).card = m := by
      simpa [rows] using Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun k => (mask k).testBit i.val = false)
    by_cases ok : (rows i false).card ≤ m / 2
    · exact ⟨false, ok⟩
    · exact ⟨true, by omega⟩
  choose a ha using small
  refine small_antichain (fun i => rows i (a i)) ha ?_ ?_
  · intro i j sub
    by_contra ne
    obtain ⟨k, hi, hj⟩ := h i j (a i) (!(a j)) (fun eq => (ne eq).elim)
    have bad := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi⟩))).2
    simp [bad] at hj
  · intro i j
    obtain ⟨k, hi, hj⟩ := h i j (a i) (a j) (congrArg a)
    exact ⟨k, by simp [rows, hi], by simp [rows, hj]⟩

/-- Exact bit capacity for m masks. On the full identifier domain this
also characterizes simultaneous victory by XOR priorities. -/
theorem masks_capacity (m w : Nat) :
    (∃ mask : Fin m → Nat, CoversBits w mask) ↔
      w = 0 ∨ 2 ≤ m ∧ w ≤ (m - 1).choose (m / 2 - 1) := by
  constructor
  · rintro ⟨mask, h⟩
    by_cases hw : w = 0
    · exact Or.inl hw
    have i : Fin w := ⟨0, Nat.pos_of_ne_zero hw⟩
    obtain ⟨k, hk, _⟩ := h i i true true (fun _ => rfl)
    obtain ⟨l, hl, _⟩ := h i i false false (fun _ => rfl)
    have ne : k ≠ l := by rintro rfl; simp [hk] at hl
    exact Or.inr ⟨by omega, width_bound h⟩
  · rintro (rfl | ⟨hm, hw⟩)
    · exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩
    cases m with
    | zero => omega
    | succ m => exact ⟨layerMasks hw, layerMasks_cover hw (by omega)⟩

/-- info: 'DeliberationOrder.xorPriority_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms xorPriority_injective

/-- info: 'DeliberationOrder.CoversBits.wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoversBits.wins

/-- info: 'DeliberationOrder.layerMasks_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms layerMasks_lt

/-- info: 'DeliberationOrder.layerMasks_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms layerMasks_cover

/-- info: 'DeliberationOrder.masks_for_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms masks_for_powers

/-- info: 'DeliberationOrder.coversBits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coversBits_iff

/-- info: 'DeliberationOrder.masks_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms masks_capacity

end DeliberationOrder
