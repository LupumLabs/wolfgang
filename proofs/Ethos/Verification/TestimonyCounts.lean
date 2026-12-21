import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Relation

/-!
Two witnesses retain occurrences but lose the pairing between them.
Fix a compatible pairing p. Giving row a the route held by b changes
the total by w a (p b) - w a (p a) at that row. A potential bounding
these changes certifies a maximum. Equality on the support characterizes
when the total is determined. Labels need not distinguish occurrences.
-/

set_option autoImplicit false

namespace TestimonyCounts

variable {A R : Type*}

section Paths

variable {edge : A → A → Prop} {d : A → A → ℤ}
  {a b c : A} {t : ℤ} {S : Set A}

-- A simple path with its weight and the vertices it visits.
private inductive Path (edge : A → A → Prop) (d : A → A → ℤ) :
    A → A → ℤ → Set A → Prop
  | start (a : A) : Path edge d a a 0 {a}
  | step {a b c : A} {t : ℤ} {S : Set A} :
      Path edge d a b t S → edge b c → c ∉ S →
      Path edge d a c (t + d b c) (insert c S)

private theorem Path.last_mem (h : Path edge d a b t S) : b ∈ S := by
  cases h with
  | start => exact Set.mem_singleton _
  | step => exact Set.mem_insert _ _

private theorem Path.split (h : Path edge d a b t S) (hc : c ∈ S) :
    ∃ u v T U, Path edge d a c u T ∧ Path edge d c b v U ∧ U ⊆ S ∧ t = u + v := by
  induction h with
  | start =>
    obtain rfl := Set.mem_singleton_iff.mp hc
    exact ⟨0, 0, _, _, .start _, .start _, Set.Subset.rfl, by simp⟩
  | step path e fresh ih =>
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact ⟨_, 0, _, _, .step path e fresh, .start _, Set.singleton_subset_iff.mpr
        (Set.mem_insert _ _), by simp⟩
    obtain ⟨u, v, T, U, left, right, sub, eq⟩ := ih hc
    exact ⟨u, _, T, _, left, .step right e (fun hz => fresh (sub hz)),
      Set.insert_subset_insert sub, by omega⟩

variable [Fintype A]

-- Close the path into a permutation. Its last edge is the only one
-- whose compatibility remains to be checked.
private theorem Path.close (h : Path edge d a b t S)
    (loops : ∀ i, edge i i) (zero : ∀ i, d i i = 0) :
    ∃ σ : Equiv.Perm A, σ b = a ∧ (∀ i, i ∉ S → σ i = i) ∧
      (∀ i, i ≠ b → edge i (σ i)) ∧ (∑ i, d i (σ i)) = t + d b a := by
  classical
  induction h with
  | start =>
    exact ⟨Equiv.refl A, rfl, fun _ _ => rfl, fun i _ => loops i, by simp [zero]⟩
  | @step y z w V path e fresh ih =>
    obtain ⟨σ, last, outside, ok, weight⟩ := ih
    have ne : y ≠ z := fun eq => fresh (eq ▸ path.last_mem)
    let τ := (Equiv.swap y z).trans σ
    have hy : τ y = z := by simp [τ, outside z fresh]
    have hz : τ z = a := by simp [τ, last]
    have rest (i : A) (iy : i ≠ y) (iz : i ≠ z) : τ i = σ i := by
      simp only [τ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne iy iz]
    refine ⟨τ, hz, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨iz, hv⟩ := not_or.mp (mt Set.mem_insert_iff.mpr hi)
      exact (rest i (fun eq => hv (eq.symm ▸ path.last_mem)) iz).trans (outside i hv)
    · intro i iz
      by_cases iy : i = y
      · subst i
        rw [hy]
        exact e
      · rw [rest i iy iz]
        exact ok i iy
    · have diff : (∑ i, (d i (τ i) - d i (σ i))) = (d y z - d y a) + d z a := by
        rw [← Fintype.sum_ite_eq' y (fun _ => d y z - d y a),
            ← Fintype.sum_ite_eq' z (fun _ => d z a), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases iy : i = y
        · subst i
          simp [hy, last, ne]
        by_cases iz : i = z
        · subst i
          simp [hz, outside z fresh, zero, iy]
        simp [rest i iy iz, iy, iz]
      rw [Finset.sum_sub_distrib, weight] at diff
      omega

-- At most one unit of gain per new vertex. The first vertex is free.
private theorem Path.bound (h : Path edge d a b t S) (unit : ∀ i j, edge i j → d i j ≤ 1) :
    t < (Fintype.card A : ℤ) := by
  classical
  let vertices (V : Set A) := Finset.univ.filter (· ∈ V)
  have small : t < ((vertices S).card : ℤ) := by
    induction h with
    | start =>
      simp [vertices]
      exact ⟨a, by simp⟩
    | @step y z w V _ e fresh ih =>
      have add : vertices (insert z V) = insert z (vertices V) := by
        ext i
        simp [vertices]
      rw [add, Finset.card_insert_of_notMem (by simpa [vertices] using fresh)]
      have := unit y z e
      omega
  have := Finset.card_le_univ (vertices S)
  omega

private theorem potential (loops : ∀ i, edge i i) (zero : ∀ i, d i i = 0)
    (optimal : ∀ σ : Equiv.Perm A, (∀ i, edge i (σ i)) → (∑ i, d i (σ i)) ≤ 0) :
    ∃ v : A → ℤ, (∀ a b, edge a b → v a + d a b ≤ v b) ∧
      ((∀ i j, edge i j → d i j ≤ 1) → ∀ a, 0 ≤ v a ∧ v a < Fintype.card A) := by
  classical
  -- The possible weights of paths ending at b form a finite nonempty set.
  let weights (b : A) : Set ℤ := {t | ∃ a S, Path edge d a b t S}
  have best (b : A) : ∃ t ∈ weights b, ∀ u ∈ weights b, u ≤ t := by
    apply Set.exists_max_image (weights b) id
    · apply (Set.finite_range (fun σ : Equiv.Perm A => (∑ i, d i (σ i)) - d b (σ b))).subset
      rintro t ⟨a, S, path⟩
      obtain ⟨σ, last, _, _, weight⟩ := path.close loops zero
      exact ⟨σ, by simp only [last, weight, add_sub_cancel_right]⟩
    · exact ⟨0, b, _, .start b⟩
  choose v hv upper using best
  have bounds (unit : ∀ i j, edge i j → d i j ≤ 1) (b : A) : 0 ≤ v b ∧ v b < Fintype.card A := by
    obtain ⟨_, _, path⟩ := hv b
    exact ⟨upper b 0 ⟨b, _, .start b⟩, path.bound unit⟩
  refine ⟨v, fun a b e => ?_, bounds⟩
  obtain ⟨x, S, path⟩ := hv a
  by_cases visited : b ∈ S
  · -- Returning to b closes a cycle. Removing it cannot lose weight.
    obtain ⟨u, t, T, U, left, right, _, sum⟩ := path.split visited
    obtain ⟨σ, last, _, ok, weight⟩ := right.close loops zero
    have bound := optimal σ (by
      intro i
      by_cases eq : i = a
      · subst i
        rw [last]
        exact e
      exact ok i eq)
    have := upper b u ⟨x, T, left⟩
    omega
  · exact upper b _ ⟨x, _, .step path e visited⟩

end Paths

variable [Fintype A] {E : A → R → Prop} {p q : A ≃ R}

/-- Sum over occurrences, even when several carry identical labels. -/
def total (w : A → R → ℤ) (p : A ≃ R) : ℤ := ∑ a, w a (p a)

/-- A single compatible pairing suffices to establish attainment. -/
theorem exists_maximum (hp : ∀ a, E a (p a)) (w : A → R → ℤ) :
    ∃ q : A ≃ R, (∀ a, E a (q a)) ∧
      ∀ q' : A ≃ R, (∀ a, E a (q' a)) → total w q' ≤ total w q := by
  classical
  letI := Fintype.ofEquiv A p
  exact Set.exists_max_image {q : A ≃ R | ∀ a, E a (q a)} (total w) (Set.toFinite _) ⟨p, hp⟩

private theorem balance (w : A → R → ℤ) (p q : A ≃ R) (v : A → ℤ) :
    (∑ a, (v a + (w a (q a) - w a (p a)))) =
      (∑ a, v (p.symm (q a))) + (total w q - total w p) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← (q.trans p.symm).sum_comp v]
  rfl

omit [Fintype A] in
private theorem along (hq : ∀ a, E a (q a)) {w : A → R → ℤ} {v : A → ℤ}
    (dual : ∀ a b, E a (p b) → v a + (w a (p b) - w a (p a)) ≤ v b)
    (a : A) : v a + (w a (q a) - w a (p a)) ≤ v (p.symm (q a)) := by
  simpa only [p.apply_symm_apply] using
    dual a (p.symm (q a)) (by simpa only [p.apply_symm_apply] using hq a)

private theorem certificate (hp : ∀ a, E a (p a)) (w : A → R → ℤ)
    (opt : ∀ q : A ≃ R, (∀ a, E a (q a)) → total w q ≤ total w p) :
    ∃ v : A → ℤ, (∀ a b, E a (p b) → v a + (w a (p b) - w a (p a)) ≤ v b) ∧
      ((∀ a b, E a (p b) → w a (p b) - w a (p a) ≤ 1) →
        ∀ a, 0 ≤ v a ∧ v a < Fintype.card A) := by
  apply potential hp (fun i => sub_self (w i (p i)))
  intro σ ok
  rw [Finset.sum_sub_distrib]
  exact sub_nonpos.mpr (opt (σ.trans p) ok)

/-- Every compatible edge must satisfy the inequality, even if its
compatibility alone does not guarantee it can occur in a pairing. -/
theorem maximum_iff (hp : ∀ a, E a (p a)) (w : A → R → ℤ) :
    (∀ q : A ≃ R, (∀ a, E a (q a)) → total w q ≤ total w p) ↔
      ∃ v : A → ℤ, ∀ a b, E a (p b) → v a + (w a (p b) - w a (p a)) ≤ v b := by
  constructor
  · intro opt
    obtain ⟨v, dual, _⟩ := certificate hp w opt
    exact ⟨v, dual⟩
  · rintro ⟨v, dual⟩ q hq
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => along hq dual a)
    rw [balance] at h
    omega

/-- A compatible pairing reaches the certified total exactly when it
uses only tight edges. -/
theorem tight_iff (hq : ∀ a, E a (q a)) {w : A → R → ℤ} {v : A → ℤ}
    (dual : ∀ a b, E a (p b) → v a + (w a (p b) - w a (p a)) ≤ v b) :
    total w q = total w p ↔ ∀ a, v a + (w a (q a) - w a (p a)) = v (p.symm (q a)) := by
  have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun a _ => along hq dual a)
  rw [balance] at h
  simp only [Finset.mem_univ, forall_const, add_eq_left, sub_eq_zero] at h
  exact h

/-- On the support (the union of compatible pairings), equality suffices
without checking any other edges. This writes each supported weight as
a row term w a (p a) - v a plus the column term v b for route p b. -/
theorem constant_iff (hp : ∀ a, E a (p a)) (w : A → R → ℤ) :
    (∀ q : A ≃ R, (∀ a, E a (q a)) → total w q = total w p) ↔
      ∃ v : A → ℤ, ∀ a b, (∃ q : A ≃ R, (∀ i, E i (q i)) ∧ q a = p b) →
        v a + (w a (p b) - w a (p a)) = v b := by
  constructor
  · intro same
    obtain ⟨v, dual⟩ := (maximum_iff hp w).mp (fun q hq => (same q hq).le)
    refine ⟨v, ?_⟩
    rintro a b ⟨q, hq, eq⟩
    simpa only [eq, p.symm_apply_apply] using (tight_iff hq dual).mp (same q hq) a
  · rintro ⟨v, tight⟩ q hq
    have h : (∑ a, (v a + (w a (q a) - w a (p a)))) = ∑ a, v (p.symm (q a)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simpa only [p.apply_symm_apply] using
        tight a (p.symm (q a)) ⟨q, hq, (p.apply_symm_apply _).symm⟩
    rw [balance] at h
    omega

omit [Fintype A] in
/-- Apply to the supported arcs and differences of `constant_iff`.
Root each component and propagate v on the edges that discover new
vertices. Checking v on all arcs now decides existence, regardless of
the chosen roots, their initial values or the traversal order. -/
theorem propagation_iff (edge : A → A → Prop) (d : A → A → ℤ) (root : A → A) (v : A → ℤ)
    (same : ∀ a b, edge a b → root a = root b)
    (seen : ∀ a, Relation.ReflTransGen (fun x y => edge x y ∧ v x + d x y = v y) (root a) a) :
    (∃ u : A → ℤ, ∀ a b, edge a b → u a + d a b = u b) ↔
      ∀ a b, edge a b → v a + d a b = v b := by
  constructor
  · rintro ⟨u, all⟩ a b arc
    have shift {x y : A} (path : Relation.ReflTransGen
        (fun i j => edge i j ∧ v i + d i j = v j) x y) : v y - u y = v x - u x := by
      induction path with
      | refl => rfl
      | tail _ e ih =>
        obtain ⟨h, eq⟩ := e
        have := all _ _ h
        omega
    have ha := shift (seen a)
    rw [same a b arc] at ha
    have hb := shift (seen b)
    have := all a b arc
    omega
  · exact fun h => ⟨v, h⟩

section Counts

variable (P : A → R → Prop) [∀ a r, Decidable (P a r)]

/-- Count any specified set of associations. For example P can require
both a given action label and a given route label. -/
def count (p : A ≃ R) : ℕ := (Finset.univ.filter (fun a => P a (p a))).card

def indicator (a : A) (r : R) : ℤ := if P a r then 1 else 0

theorem total_indicator (p : A ≃ R) : total (indicator P) p = (count P p : ℤ) := by
  exact Finset.sum_boole (fun a => P a (p a)) Finset.univ

/-- Complementing the reward keeps both optimizations binary. -/
theorem total_complement (p : A ≃ R) :
    total (indicator (fun a r => ¬ P a r)) p = (Fintype.card A : ℤ) - count P p := by
  have split (a : A) : indicator (fun i r => ¬ P i r) a (p a) =
      1 - indicator P a (p a) := by
    by_cases h : P a (p a) <;> simp [indicator, h]
  rw [← total_indicator]
  simp only [total, split, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

theorem count_maximum_iff (hp : ∀ a, E a (p a)) :
    (∀ q : A ≃ R, (∀ a, E a (q a)) → count P q ≤ count P p) ↔
      ∃ v : A → ℤ, ∀ a b, E a (p b) → v a + (indicator P a (p b) - indicator P a (p a)) ≤ v b := by
  simpa only [total_indicator, Int.ofNat_le] using maximum_iff hp (indicator P)

/-- The dual values for a binary reward fit in the same range as the
occurrence indices. This also applies to the complementary reward. -/
theorem count_maximum_bounded_iff (hp : ∀ a, E a (p a)) :
    (∀ q : A ≃ R, (∀ a, E a (q a)) → count P q ≤ count P p) ↔
      ∃ v : A → ℤ, (∀ a, 0 ≤ v a ∧ v a < Fintype.card A) ∧
        ∀ a b, E a (p b) → v a + (indicator P a (p b) - indicator P a (p a)) ≤ v b := by
  constructor
  · intro opt
    obtain ⟨v, dual, bounds⟩ := certificate hp (indicator P) (by
      simpa only [total_indicator, Int.ofNat_le] using opt)
    refine ⟨v, bounds ?_, dual⟩
    intro a b _
    unfold indicator
    split <;> split <;> omega
  · rintro ⟨v, _, dual⟩
    exact (count_maximum_iff P hp).mpr ⟨v, dual⟩

theorem count_minimum_iff (hp : ∀ a, E a (p a)) :
    (∀ q : A ≃ R, (∀ a, E a (q a)) → count P p ≤ count P q) ↔
      ∃ v : A → ℤ, ∀ a b, E a (p b) → v a +
        (indicator (fun i r => ¬ P i r) a (p b) - indicator (fun i r => ¬ P i r) a (p a)) ≤ v b := by
  simpa only [total_complement, sub_le_sub_iff_left, Int.ofNat_le] using
    maximum_iff hp (indicator (fun i r => ¬ P i r))

theorem count_constant_iff (hp : ∀ a, E a (p a)) :
    (∀ q : A ≃ R, (∀ a, E a (q a)) → count P q = count P p) ↔
      ∃ v : A → ℤ, ∀ a b, (∃ q : A ≃ R, (∀ i, E i (q i)) ∧ q a = p b) →
        v a + (indicator P a (p b) - indicator P a (p a)) = v b := by
  simpa only [total_indicator, Int.natCast_inj] using constant_iff hp (indicator P)

end Counts

section Gaps

-- An alternating ring of two labels. Each occurrence may keep its
-- route or take the next one, which has the other label.
private def rotate (n : ℕ) : Equiv.Perm (Bool × Fin (n + 1)) where
  toFun
    | (false, i) => (true, i)
    | (true, i) => (false, finRotate _ i)
  invFun
    | (false, i) => (true, (finRotate _).symm i)
    | (true, i) => (false, i)
  left_inv := by rintro ⟨_ | _, i⟩ <;> simp
  right_inv := by rintro ⟨_ | _, i⟩ <;> simp

omit [Fintype A] in
private theorem fixed_iff (σ q : Equiv.Perm A) (ok : ∀ a, q a = a ∨ q a = σ a) (a : A) :
    q (σ a) = σ a ↔ q a = a := by
  constructor
  · intro fix
    rcases ok a with h | h
    · exact h
    · exact h.trans (q.injective (fix.trans h.symm))
  · intro fix
    obtain ⟨b, hb⟩ := q.surjective (σ a)
    rcases ok b with h | h
    · exact (congrArg q (hb.symm.trans h)).trans hb
    · have eq := σ.injective (h.symm.trans hb)
      subst b
      rw [← hb, fix, fix]

private theorem whole (n : ℕ) (q : Equiv.Perm (Bool × Fin (n + 1)))
    (ok : ∀ a, q a = a ∨ q a = rotate n a) : q = Equiv.refl _ ∨ q = rotate n := by
  have step := fixed_iff (rotate n) q ok
  have even (i : Fin (n + 1)) :
      q (false, i) = (false, i) ↔ q (false, 0) = (false, 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have move : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [← move]
      exact (step (true, i.castSucc)).trans ((step (false, i.castSucc)).trans ih)
  have all (a : Bool × Fin (n + 1)) : q a = a ↔ q (false, 0) = (false, 0) := by
    rcases a with ⟨_ | _, i⟩
    · exact even i
    · exact (step (false, i)).trans (even i)
  by_cases h : q (false, 0) = (false, 0)
  · exact .inl (Equiv.ext fun a => (all a).mpr h)
  · exact .inr (Equiv.ext fun a => (ok a).resolve_left (mt (all a).mp h))

/-- The exact endpoints leave arbitrarily large gaps. On two copies
of each of n+1 positions, label by the first coordinate. Even though
every allowed edge occurs, the only counts of (false, false) are n+1
and zero. Mixing the two pairings at individual rows cannot work. -/
theorem arbitrary_gap (n : ℕ) :
    ∃ σ : Equiv.Perm (Bool × Fin (n + 1)),
      (∀ q : Equiv.Perm (Bool × Fin (n + 1)),
        (∀ a, q a = a ∨ q a = σ a) ↔ q = Equiv.refl _ ∨ q = σ) ∧
      count (fun a r => a.1 = false ∧ r.1 = false) (Equiv.refl (Bool × Fin (n + 1))) = n + 1 ∧
      count (fun a r => a.1 = false ∧ r.1 = false) σ = 0 := by
  refine ⟨rotate n, fun q => ⟨whole n q, ?_⟩, ?_, ?_⟩
  · rintro (rfl | rfl) a
    · exact .inl rfl
    · exact .inr rfl
  · rw [← Int.natCast_inj, ← total_indicator, total, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [indicator]
  · rw [← Int.natCast_inj, ← total_indicator, total, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [indicator, rotate]

end Gaps

/-- info: 'TestimonyCounts.exists_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_maximum

/-- info: 'TestimonyCounts.maximum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maximum_iff

/-- info: 'TestimonyCounts.tight_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tight_iff

/-- info: 'TestimonyCounts.constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constant_iff

/-- info: 'TestimonyCounts.propagation_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms propagation_iff

/-- info: 'TestimonyCounts.total_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms total_indicator

/-- info: 'TestimonyCounts.total_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms total_complement

/-- info: 'TestimonyCounts.count_maximum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_maximum_iff

/-- info: 'TestimonyCounts.count_maximum_bounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_maximum_bounded_iff

/-- info: 'TestimonyCounts.count_minimum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_minimum_iff

/-- info: 'TestimonyCounts.count_constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_constant_iff

/-- info: 'TestimonyCounts.arbitrary_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms arbitrary_gap

end TestimonyCounts
