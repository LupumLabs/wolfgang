import Ethos.Verification.TestimonyCounts

/-!
An association count need not fill its range. It does when, within the
rectangle being counted, the selected action occurrences all admit the
same routes, or the selected route occurrences all admit the same actions.
Incidence outside the rectangle is unrestricted.

Freeze all selected actions except one. If none of these restrictions
permits improvement, their maximum certificates combine into one binary
certificate for the unrestricted problem.
-/

set_option autoImplicit false

namespace TestimonyInterval

open TestimonyCounts

variable {A R : Type*} [Fintype A] {E : A → R → Prop} {p q : A ≃ R}
  (P : A → Prop) (Q : R → Prop) [DecidablePred P] [DecidablePred Q]

-- A strict gain while fixing all other selected rows adds exactly one.
private theorem unit_gain {x : A} (fixed : ∀ a, P a → a ≠ x → q a = p a)
    (better : count (fun a r => P a ∧ Q r) p < count (fun a r => P a ∧ Q r) q) :
    Q (q x) ∧ count (fun a r => P a ∧ Q r) q = count (fun a r => P a ∧ Q r) p + 1 := by
  classical
  let hits (t : A ≃ R) := Finset.univ.filter (fun a => P a ∧ Q (t a))
  have other (a : A) (ha : a ∈ hits q) (ne : a ≠ x) : a ∈ hits p := by
    obtain ⟨hu, hP, hQ⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hu, hP, fixed a hP ne ▸ hQ⟩
  change (hits p).card < (hits q).card at better
  have hx : x ∈ hits q := by
    by_contra miss
    exact better.not_ge (Finset.card_le_card fun a ha =>
      other a ha (fun eq => miss (eq ▸ ha)))
  have sub : hits q ⊆ insert x (hits p) := by
    intro a ha
    by_cases ne : a = x
    · exact Finset.mem_insert.mpr (.inl ne)
    exact Finset.mem_insert.mpr (.inr (other a ha ne))
  exact ⟨(Finset.mem_filter.mp hx).2.2, le_antisymm
    ((Finset.card_le_card sub).trans (Finset.card_insert_le x (hits p))) better⟩

/-- If any compatible pairing scores higher, there is a gain of exactly
one that keeps all but one selected action's route. Unselected actions may
need to move together. Only incidence inside the counted rectangle matters
for the interchangeability hypothesis. -/
theorem count_step_of_rows
    (same : ∀ a b, P a → P b → ∀ r, Q r → (E a r ↔ E b r))
    (hp : ∀ a, E a (p a)) (hq : ∀ a, E a (q a))
    (better : count (fun a r => P a ∧ Q r) p < count (fun a r => P a ∧ Q r) q) :
    ∃ x, P x ∧ ¬ Q (p x) ∧ ∃ t : A ≃ R, (∀ a, E a (t a)) ∧ Q (t x) ∧
      (∀ a, P a → a ≠ x → t a = p a) ∧
      count (fun a r => P a ∧ Q r) t = count (fun a r => P a ∧ Q r) p + 1 := by
  classical
  by_contra none
  let Miss := {x : A // P x ∧ ¬ Q (p x)}
  let freeze (x : Miss) (a : A) (r : R) := E a r ∧ (P a → a ≠ x.val → r = p a)
  let hit := fun a r => P a ∧ Q r
  have localMax (x : Miss) : ∀ t : A ≃ R, (∀ a, freeze x a (t a)) →
      count hit t ≤ count hit p := by
    intro t ok
    by_contra! gain
    have fixed := fun a => (ok a).2
    obtain ⟨yes, one⟩ := unit_gain P Q fixed gain
    exact none ⟨x, x.property.1, x.property.2, t, fun a => (ok a).1, yes, fixed, one⟩
  have base (x : Miss) (a : A) : freeze x a (p a) := ⟨hp a, fun _ _ => rfl⟩
  choose v dual using fun x => (count_maximum_iff hit (base x)).mp (localMax x)
  -- Every missed row x has a potential v x separating it from the
  -- owners of all eligible good routes. Intersect the upper sets.
  let high (b : A) := ∀ x : Miss, v x x.val < v x b
  have good (a b : A) (ha : P a) (e : E a (p b)) (hb : Q (p b)) : high b := by
    intro x
    have hx : freeze x x.val (p b) :=
      ⟨(same a x.val ha x.property.1 _ hb).mp e, fun _ ne => (ne rfl).elim⟩
    have h := dual x x.val b hx
    apply Int.add_one_le_iff.mp
    simpa [indicator, hit, x.property.1, x.property.2, hb] using h
  have low (a : A) (ha : P a) (miss : ¬ Q (p a)) : ¬ high a :=
    fun above => lt_irrefl _ (above ⟨a, ha, miss⟩)
  have closed (a b : A) (ha : ¬ P a) (e : E a (p b)) (above : high a) : high b := by
    intro x
    have h := dual x a b ⟨e, fun pa => (ha pa).elim⟩
    simp [indicator, hit, ha] at h
    exact (above x).trans_le h
  -- The indicator of this intersection is a global potential. On selected
  -- rows it equals the old reward, and elsewhere it cannot decrease.
  have mono {s t : Prop} [Decidable s] [Decidable t] (imp : s → t) :
      (if s then (1 : ℤ) else 0) ≤ (if t then 1 else 0) := by
    by_cases hs : s
    · simp [hs, imp hs]
    · rw [if_neg hs]
      split <;> omega
  apply better.not_ge
  refine (count_maximum_iff hit hp).mpr ⟨fun b => if high b then 1 else 0, ?_⟩ q hq
  intro a b e
  by_cases ha : P a
  · have own : high a ↔ Q (p a) := ⟨fun h => by_contra fun m => low a ha m h,
      good a a ha (hp a)⟩
    simp only [indicator, hit, ha, true_and, own, add_sub_cancel]
    exact mono (good a b ha e)
  · simp only [indicator, hit, ha, false_and, if_false, sub_zero, add_zero]
    exact mono (closed a b ha e)

/-- Every intermediate count is attainable if the selected actions have
the same compatible routes among the selected route occurrences. -/
theorem count_interval_of_rows
    (same : ∀ a b, P a → P b → ∀ r, Q r → (E a r ↔ E b r))
    (hp : ∀ a, E a (p a)) (hq : ∀ a, E a (q a)) {k : ℕ}
    (lo : count (fun a r => P a ∧ Q r) p ≤ k)
    (hi : k ≤ count (fun a r => P a ∧ Q r) q) :
    ∃ t : A ≃ R, (∀ a, E a (t a)) ∧ count (fun a r => P a ∧ Q r) t = k := by
  induction k, lo using Nat.le_induction with
  | base => exact ⟨p, hp, rfl⟩
  | succ k _ ih =>
    obtain ⟨s, hs, eq⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨_, _, _, t, ht, _, _, gain⟩ :=
      count_step_of_rows P Q same hs hq (by rw [eq]; exact hi)
    exact ⟨t, ht, by rw [gain, eq]⟩

private theorem transpose [Fintype R] (p : A ≃ R) :
    count (fun r a => Q r ∧ P a) p.symm = count (fun a r => P a ∧ Q r) p := by
  unfold count
  exact Finset.card_equiv p.symm (fun r => by simp [and_comm])

/-- The same interval conclusion holds if the selected routes have the
same compatible actions among the selected action occurrences. -/
theorem count_interval_of_columns
    (same : ∀ r s, Q r → Q s → ∀ a, P a → (E a r ↔ E a s))
    (hp : ∀ a, E a (p a)) (hq : ∀ a, E a (q a)) {k : ℕ}
    (lo : count (fun a r => P a ∧ Q r) p ≤ k)
    (hi : k ≤ count (fun a r => P a ∧ Q r) q) :
    ∃ t : A ≃ R, (∀ a, E a (t a)) ∧ count (fun a r => P a ∧ Q r) t = k := by
  letI := Fintype.ofEquiv A p
  have rev (s : A ≃ R) (hs : ∀ a, E a (s a)) (r : R) : E (s.symm r) r := by
    simpa only [Equiv.apply_symm_apply] using hs (s.symm r)
  rw [← transpose P Q p] at lo
  rw [← transpose P Q q] at hi
  obtain ⟨t, ht, eq⟩ := count_interval_of_rows Q P (E := fun r a => E a r)
    same (rev p hp) (rev q hq) lo hi
  refine ⟨t.symm, fun a => ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using ht (t.symm a)
  · exact (transpose Q P t).trans eq

/-- info: 'TestimonyInterval.count_step_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_step_of_rows

/-- info: 'TestimonyInterval.count_interval_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_interval_of_rows

/-- info: 'TestimonyInterval.count_interval_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_interval_of_columns

end TestimonyInterval
