import Ethos.Verification.StarterCapacity

/-! A one-priority loss on a supplied route. The missing index may differ by route. -/

namespace StarterLoss

open DeliberationOrder StarterTriples

set_option autoImplicit false

/-- Three four-row blocks. Within each block the support of a column
is a side of one of the three partitions into pairs. Choose partitions
a, b, a+b modulo three, fix the first side and vary the other two.
These masks retain the first 32 of the resulting 36 columns. -/
def mask (i : Fin 12) : Nat :=
  match i.val with
  | 0 => 0xffffffff
  | 1 => 0x00000fff
  | 2 => 0x00fff000
  | 3 => 0xff000000
  | 4 => 0x33333333
  | 5 => 0xc3cc3cc3
  | 6 => 0x3cc3cc3c
  | 7 => 0xcc3cc3cc
  | 8 => 0x55555555
  | 9 => 0x5a5aaaa5
  | 10 => 0xaaaa5a5a
  | _ => 0xa5a5a5aa

private def hit (i j : Fin 32) (a b : Bool) (k : Fin 12) : Prop :=
  (mask k).testBit i.val = a ∧ (mask k).testBit j.val = b

-- Two distinct witnesses remove the need to enumerate the lost index.
set_option maxHeartbeats 1200000 in
private theorem twice : ∀ i j : Fin 32, ∀ a b : Bool, (i = j → a = b) →
    ∃ k, hit i j a b k ∧ ∃ l, l ≠ k ∧ hit i j a b l := by
  unfold hit
  decide +kernel

theorem robust : ∀ gone : Fin 12, CoversBits 32 (fun i : Fin 11 => mask (gone.succAbove i)) := by
  intro gone i j a b agree
  obtain ⟨k, hk, l, ne, hl⟩ := twice i j a b agree
  by_cases same : k = gone
  · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (show l ≠ gone from same ▸ ne)
    exact ⟨z, show hit i j a b (gone.succAbove z) from hz.symm ▸ hl⟩
  · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq same
    exact ⟨z, show hit i j a b (gone.succAbove z) from hz.symm ▸ hk⟩

/-- The lost index can depend on the route. The witness still refers
to one of the original twelve priorities. -/
theorem survives {E R : Type*} (rows : R → Finset E) (small : ∀ r, (rows r).card ≤ 3)
    (label : E ↪ Fin (2^32)) (gone : R → Fin 12) (r : R) (x : E) (hx : x ∈ rows r) :
    ∃ i, i ≠ gone r ∧ ∀ y ∈ rows r, y ≠ x →
      xorPriority mask i (label y).val < xorPriority mask i (label x).val := by
  obtain ⟨j, wins⟩ := shows_narrow rows small label (robust (gone r)) r x hx
  exact ⟨(gone r).succAbove j, Fin.succAbove_ne _ _, wins⟩

/-- Losing even a single fixed priority leaves the eight-priority
lower bound in force, including for families outside the XOR construction. -/
theorem at_least_nine {k : Nat} (p : Fin (k + 1) → Fin (2^32) → Nat)
    (resilient : ∀ r, ∀ x ∈ triples r, ∀ gone, ∃ i, i ≠ gone ∧
      ∀ y ∈ triples r, y ≠ x → p i y < p i x) : 9 ≤ k + 1 := by
  apply Nat.succ_le_succ
  apply (word_budget_iff k).mp
  refine ⟨fun j => p j.succ, fun r x hx => ?_⟩
  obtain ⟨i, ne, win⟩ := resilient r x hx 0
  obtain ⟨j, eq⟩ := Fin.exists_succAbove_eq ne
  rw [Fin.succAbove_zero] at eq
  subst i
  exact ⟨j, win⟩

/-- info: 'StarterLoss.robust' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms robust

/-- info: 'StarterLoss.survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms survives

/-- info: 'StarterLoss.at_least_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms at_least_nine

end StarterLoss
