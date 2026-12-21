import Ethos.Verification.AppraisalCut
import Ethos.Verification.OrderExtensions

/-!
IX.1 1164b15-21. A pair of appraisals specifies reports that must fall
before and after acquisition. In a partial order a cut is a downset.
-/

namespace OrderCuts

open OrderExtensions

set_option autoImplicit false

variable {E U V : Type*} {pre : E → E → Prop} {B A : Set E}

def Lower (pre : E → E → Prop) (B : Set E) : Set E := {x | ∃ b ∈ B, pre x b}
def Upper (pre : E → E → Prop) (A : Set E) : Set E := {x | ¬ ∃ a ∈ A, pre a x}

/-- The least and greatest possible prefixes, when consistent. -/
theorem bounds (h : IsPartialOrder E pre) (clear : Consistent pre B A) :
    Cut pre B A (Lower pre B) ∧ Cut pre B A (Upper pre A) := by
  constructor
  · refine ⟨?_, fun b hb => ⟨b, hb, h.refl b⟩, ?_⟩
    · rintro i j ij ⟨b, hb, jb⟩
      exact ⟨b, hb, h.trans i j b ij jb⟩
    · rintro a ha ⟨b, hb, ab⟩
      exact clear a ha b hb ab
  · refine ⟨?_, ?_, fun a ha bad => bad ⟨a, ha, h.refl a⟩⟩
    · rintro i j ij ok ⟨a, ha, ai⟩
      exact ok ⟨a, ha, h.trans a i j ai ij⟩
    · rintro b hb ⟨a, ha, ab⟩
      exact clear a ha b hb ab

theorem cut_iff (h : IsPartialOrder E pre) (B A s : Set E) :
    Cut pre B A s ↔ Prefix pre s ∧ Lower pre B ⊆ s ∧ s ⊆ Upper pre A := by
  constructor
  · refine fun cut => ⟨cut.1, ?_, ?_⟩
    · rintro i ⟨b, hb, ib⟩
      exact cut.1 i b ib (cut.2.1 hb)
    · rintro j hj ⟨a, ha, aj⟩
      exact cut.2.2 a ha (cut.1 a j aj hj)
  · rintro ⟨closed, lo, hi⟩
    exact ⟨closed, fun b hb => lo ⟨b, hb, h.refl b⟩, fun a ha hit => hi hit ⟨a, ha, h.refl a⟩⟩

/-- Prefix implication is weaker than precedence in every compatible chronology. -/
theorem implication_iff (h : IsPartialOrder E pre) (clear : Consistent pre B A) (x y : E) :
    (∀ s, Cut pre B A s → y ∈ s → x ∈ s) ↔
      pre x y ∨ (∃ b ∈ B, pre x b) ∨ (∃ a ∈ A, pre a y) := by
  constructor
  · intro all
    by_cases blocked : ∃ a ∈ A, pre a y
    · exact .inr (.inr blocked)
    have larger : Consistent pre (insert y B) A := by
      rintro a ha b (rfl | hb) ab
      · exact blocked ⟨a, ha, ab⟩
      · exact clear a ha b hb ab
    have cut := (bounds h larger).1
    obtain ⟨b, hb, xb⟩ := all _ ⟨cut.1, fun _ hit => cut.2.1 (.inr hit), cut.2.2⟩
      (cut.2.1 (.inl rfl))
    rcases hb with rfl | inB
    · exact .inl xb
    · exact .inr (.inl ⟨b, inB, xb⟩)
  · rintro (xy | ⟨b, hb, xb⟩ | ⟨a, ha, ay⟩) s cut hy
    · exact cut.1 x y xy hy
    · exact cut.1 x b xb (cut.2.1 hb)
    · exact (cut.2.2 a ha (cut.1 a y ay hy)).elim

def Admits (pre : E → E → Prop) (before : E → Set U) (after : E → Set V)
    (u : U) (v : V) : Prop :=
  ∃ s, Cut pre {j | v ∉ after j} {i | u ∉ before i} s

/-- The two descriptions agree on the original ordered file, including its end cuts. -/
theorem linear_iff {n : Nat} (before : Fin n → Set U) (after : Fin n → Set V) (u : U) (v : V) :
    Admits (· ≤ ·) before after u v ↔ ∃ t, AppraisalCut.AtCut before after u v t := by
  classical
  constructor
  · rintro ⟨s, closed, yes, no⟩
    let out := Finset.univ.filter fun i => i ∉ s
    by_cases existsOut : out.Nonempty
    · let first := out.min' existsOut
      have miss : first ∉ s := (Finset.mem_filter.mp (out.min'_mem existsOut)).2
      refine ⟨first.val, first.isLt.le, ?_, ?_⟩
      · intro i early
        by_contra bad
        have inside : i ∈ s := by
          by_contra notIn
          exact Nat.not_le_of_gt early (out.min'_le i (Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, notIn⟩))
        exact no i bad inside
      · intro j late
        exact Classical.byContradiction fun bad => miss (closed first j late (yes bad))
    · refine ⟨n, le_rfl, ?_, fun i hi => (i.isLt.not_ge hi).elim⟩
      intro i _
      by_contra bad
      exact existsOut ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, no i bad⟩⟩
  · rintro ⟨t, _, left, right⟩
    refine ⟨{i | i.val < t}, fun _ _ ij hj => Nat.lt_of_le_of_lt ij hj, ?_, ?_⟩
    · exact fun j bad => Nat.lt_of_not_ge fun late => bad (right j late)
    · exact fun i bad early => bad (left i early)

/-- Every failure has a certificate consisting of two comparable reports, possibly one. -/
theorem comparable_obstruction {pre : E → E → Prop} (refl : ∀ i, pre i i)
    (trans : ∀ i j k, pre i j → pre j k → pre i k)
    (before : E → Set U) (after : E → Set V) (u : U) (v : V) :
    Admits pre before after u v ↔ ¬ ∃ i j, pre i j ∧ u ∉ before i ∧ v ∉ after j := by
  constructor
  · rintro ⟨s, closed, left, right⟩ ⟨i, j, ij, hi, hj⟩
    exact right i hi (closed i j ij (left hj))
  · intro clear
    refine ⟨Lower pre {j | v ∉ after j}, ?_, fun j bad => ⟨j, bad, refl j⟩, ?_⟩
    · rintro i j ij ⟨k, bad, jk⟩
      exact ⟨k, bad, trans i j k ij jk⟩
    · rintro i bad ⟨j, miss, ij⟩
      exact clear ⟨i, j, ij, bad, miss⟩

/-- Each report contributes one rectangle to the forbidden relation. -/
def Rectangles (E : Type*) (R : U → Set V) : Prop :=
  ∃ (row : E → Set U) (col : E → Set V), ∀ u v, v ∉ R u ↔ ∃ i, u ∈ row i ∧ v ∈ col i

def Explained (pre : E → E → Prop) (R : U → Set V) : Prop :=
  ∃ (before : E → Set U) (after : E → Set V), ∀ u v, v ∈ R u ↔ Admits pre before after u v

/-- If no order evidence survives, choosing discrete order always suffices. -/
theorem order_free (R : U → Set V) :
    ((∃ pre : E → E → Prop, (∀ i, pre i i) ∧
      (∀ i j k, pre i j → pre j k → pre i k) ∧ Explained pre R) ↔ Rectangles E R) ∧
    (Rectangles E R ↔ Explained (@Eq E) R) := by
  classical
  have toRect {pre : E → E → Prop} (refl : ∀ i, pre i i)
      (trans : ∀ i j k, pre i j → pre j k → pre i k) (model : Explained pre R) : Rectangles E R := by
    obtain ⟨before, after, pairs⟩ := model
    refine ⟨fun i => (before i)ᶜ, fun i => {v | i ∈ Lower pre {j | v ∉ after j}}, ?_⟩
    intro u v
    rw [pairs, comparable_obstruction refl trans, not_not]
    exact ⟨fun ⟨i, j, ij, left, right⟩ => ⟨i, left, j, right, ij⟩,
      fun ⟨i, left, j, right, ij⟩ => ⟨i, j, ij, left, right⟩⟩
  have discrete (h : Rectangles E R) : Explained (@Eq E) R := by
    obtain ⟨row, col, bad⟩ := h
    refine ⟨fun i => (row i)ᶜ, fun j => (col j)ᶜ, ?_⟩
    intro u v
    rw [comparable_obstruction (fun _ => rfl) (fun _ _ _ => Eq.trans)]
    simpa using (not_congr (bad u v))
  exact ⟨⟨fun ⟨_, h, t, model⟩ => toRect h t model,
    fun h => ⟨Eq, fun _ => rfl, fun _ _ _ => Eq.trans, discrete h⟩⟩,
    discrete, toRect (fun _ => rfl) (fun _ _ _ => Eq.trans)⟩

/-- Without any order constraints one report per prior label explains any table. -/
theorem arbitrary (R : U → Set V) : Explained (@Eq U) R := by
  apply (order_free R).2.mp
  refine ⟨fun i => {i}, fun i => (R i)ᶜ, ?_⟩
  intro u v
  simp

/-- Two incomparable reports can retain a diagonal that no linear history can explain. -/
theorem diagonal :
    Explained (@Eq Bool) (fun i : Bool => {i}) ∧
      ∀ n, ¬ AppraisalCut.Realizable (fun i : Bool => {i}) n := by
  refine ⟨arbitrary _, ?_⟩
  intro n h
  have nested := ((AppraisalCut.realizable_iff _ _).mp h).1
  exact (AppraisalCut.nested_iff _).mp nested ⟨false, true, false, true, by simp⟩

/-- info: 'OrderCuts.bounds' does not depend on any axioms -/
#guard_msgs in
#print axioms bounds

/-- info: 'OrderCuts.cut_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms cut_iff

/-- info: 'OrderCuts.implication_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms implication_iff

/-- info: 'OrderCuts.linear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms linear_iff

/-- info: 'OrderCuts.comparable_obstruction' does not depend on any axioms -/
#guard_msgs in
#print axioms comparable_obstruction

/-- info: 'OrderCuts.order_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms order_free

/-- info: 'OrderCuts.arbitrary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms arbitrary

/-- info: 'OrderCuts.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms diagonal

end OrderCuts
