import Ethos.Verification.StarterMasks
import Ethos.Verification.StarterTriples
import Mathlib.Data.Sym.Card

/-!
How many step labels can seven shared priorities distinguish on every
triple? Splitting an upward closed family on one coordinate gives two
nested families. Their inclusion recovers the order from an unordered
pair. Iterating that bound saves counting the families explicitly.
-/

namespace StarterTriples

set_option autoImplicit false

private abbrev Up (m : Nat) := {F : Finset (Finset (Fin m)) //
  ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F}

variable {m : Nat}

private def liftBits (high : Bool) (s : Finset (Fin m)) : Finset (Fin (m+1)) :=
  if high then insert 0 (s.image Fin.succ) else s.image Fin.succ

private def sectionAt (f : Up (m+1)) (high : Bool) : Up m :=
  ⟨Finset.univ.filter (fun s => liftBits high s ∈ f.val), by
    intro s hs t sub
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    apply f.property _ hs
    cases high
    · exact Finset.image_mono Fin.succ sub
    · exact Finset.insert_subset_insert 0 (Finset.image_mono Fin.succ sub)⟩

private theorem nested (f : Up (m+1)) : sectionAt f false ≤ sectionAt f true := by
  change (sectionAt f false).val ⊆ (sectionAt f true).val
  intro s hs
  simp only [sectionAt, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact f.property _ hs _ (Finset.subset_insert 0 _)

private theorem sections_injective :
    Function.Injective (fun f : Up (m+1) => s(sectionAt f false, sectionAt f true)) := by
  intro f g eq
  have both : ∀ b, sectionAt f b = sectionAt g b := by
    rcases Sym2.eq_iff.mp eq with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · rintro (_ | _) <;> assumption
    · have same := le_antisymm (nested f) (by rw [lo,hi]; exact nested g)
      rintro (_ | _)
      · exact same.trans hi
      · exact same.symm.trans lo
  apply Subtype.ext
  ext s
  let t := Finset.univ.filter (fun i : Fin m => i.succ ∈ s)
  have recover : liftBits (decide (0 ∈ s)) t = s := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> by_cases bit : 0 ∈ s <;>
      simp [liftBits, t, bit, Finset.mem_image]
  have h := Finset.ext_iff.mp (congrArg Subtype.val (both (decide (0 ∈ s)))) t
  simpa only [sectionAt, Finset.mem_filter, Finset.mem_univ, true_and, recover] using h

private def bound : Nat → Nat
  | 0 => 2
  | n + 1 => (bound n + 1).choose 2

private theorem up_card (m : Nat) : Fintype.card (Up m) ≤ bound m := by
  induction m with
  | zero =>
    apply (Fintype.card_subtype_le _).trans
    simp [Fintype.card_finset, bound]
  | succ m ih =>
    apply (Fintype.card_le_of_injective _ (sections_injective (m := m))).trans
    rw [Sym2.card, bound]
    exact Nat.choose_le_choose 2 (Nat.succ_le_succ ih)

private theorem below : bound 6 < 2^32 := by
  simp only [bound, Nat.choose_two_right]
  decide

open DeliberationOrder

/-- The comparison applies to arbitrary priorities, even with ties. -/
theorem seven_insufficient (p : Fin 7 → Fin (2^32) → Nat) : ¬ ShowsEach triples p := by
  intro all
  have cap := profile_bound (m := 6) (by rw [Fintype.card_fin]; decide) all
  rw [Fintype.card_fin] at cap
  let forget : Profile 6 → Up 6 := fun f => ⟨f.val, f.property.1⟩
  have inj : Function.Injective forget := fun _ _ eq => Subtype.ext (congrArg (fun f : Up 6 => f.val) eq)
  exact below.not_ge (cap.trans ((Fintype.card_le_of_injective forget inj).trans (up_card 6)))

/-- The explicit construction also works on subsets of triples and on
sparse labels. There is no need to compress an identifier into a rank. -/
theorem shows_narrow {E R : Type*} (rows : R → Finset E) (small : ∀ i, (rows i).card ≤ 3)
    (label : E ↪ Fin (2^32)) {mask : Fin m → Nat} (cover : CoversBits 32 mask) :
    ShowsEach rows (fun i x => xorPriority mask i (label x).val) := by
  classical
  have all : ShowsEach triples (fun i (x : Fin (2^32)) => xorPriority mask i x.val) :=
    of_pairs fun x y z yx zx =>
      cover.wins x.isLt y.isLt z.isLt (fun e => yx (Fin.ext e.symm)) (fun e => zx (Fin.ext e.symm))
  intro r x hx
  obtain ⟨s, sub, card⟩ := Finset.exists_superset_card_eq
    (show ((rows r).map label).card ≤ 3 by simpa using small r)
    (by rw [Fintype.card_fin]; decide)
  have incl (y : E) (hy : y ∈ rows r) : label y ∈ s := sub (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
  obtain ⟨k, win⟩ := all ⟨s, card⟩ _ (incl x hx)
  exact ⟨k, fun y hy ne => win _ (incl y hy) (fun e => ne (label.injective e))⟩

private theorem more {E R : Type*} {rows : R → Finset E} {n : Nat} (le : m ≤ n)
    (h : ∃ p : Fin m → E → Nat, ShowsEach rows p) : ∃ p : Fin n → E → Nat, ShowsEach rows p := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun i => if h : i.val < m then p ⟨i.val,h⟩ else fun _ => 0, fun r x hx => ?_⟩
  obtain ⟨k, win⟩ := hp r x hx
  exact ⟨Fin.castLE le k, by simpa using win⟩

/-- Eight is the worst-case minimum across all 32-bit labels. -/
theorem word_budget_iff (k : Nat) :
    (∃ p : Fin k → Fin (2^32) → Nat, ShowsEach triples p) ↔ 8 ≤ k := by
  constructor
  · intro yes
    by_contra! few
    obtain ⟨p, all⟩ := more (show k ≤ 7 by omega) yes
    exact seven_insufficient p all
  · intro le
    exact more le ⟨_, shows_narrow triples (fun t => t.property.le) (Function.Embedding.refl _)
      (layerMasks_cover (w := 32) (m := 7) (r := 3) (by decide) (by decide))⟩

/-- info: 'StarterTriples.seven_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seven_insufficient

/-- info: 'StarterTriples.shows_narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shows_narrow

/-- info: 'StarterTriples.word_budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word_budget_iff

end StarterTriples
