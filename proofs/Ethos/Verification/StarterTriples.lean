import Ethos.Verification.DeliberationOrder
import Mathlib.Data.Fin.VecNotation

/-!
Keep the end fixed (Γ.3 1112b15-25). An observer now wants to retain
each first action on *each* viable route offering it. Supply every triple
as a route with no prerequisites. How many actions can a fixed number of
common priorities accommodate? Scores may tie. Only strict wins count.
-/

set_option autoImplicit false

namespace StarterTriples

variable {E R : Type*} {m : Nat}

/-- The priority witnessing an action may depend on both the action and the route. -/
def ShowsEach (starts : R → Finset E) (p : Fin m → E → Nat) : Prop :=
  ∀ r, ∀ x ∈ starts r, ∃ i, ∀ y ∈ starts r, y ≠ x → p i y < p i x

abbrev Triple (E : Type*) := {s : Finset E // s.card = 3}

def triples (s : Triple E) : Finset E := s.val

def route (s : Triple E) : DeliberationOrder.Route E where
  steps := triples s
  pre _ _ := False
  nonempty := Finset.card_pos.mp (by rw [triples, s.property]; decide)
  irrefl _ _ := id
  trans _ _ _ _ _ _ h := h.elim

theorem starts_route (s : Triple E) : DeliberationOrder.starts (route s) = triples s := by
  ext x
  simp [DeliberationOrder.mem_starts, route]

/-! ## A finite alphabet for the actions

Set aside priority zero. For each action, a profile records coalitions of
the remaining priorities. It is closed under enlargement and any two of
its members meet, including a member paired with itself.
-/

abbrev Profile (m : Nat) := {F : Finset (Finset (Fin m)) //
  (∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) ∧ (∀ A ∈ F, ∀ B ∈ F, ∃ i ∈ A, i ∈ B)}

/-- If x cannot beat y at zero, beating y and z together requires a
remaining priority. The rivals may coincide. Extend to a full triple. -/
private theorem beat [Fintype E] {p : Fin (m + 1) → E → Nat}
    (size : 3 ≤ Fintype.card E) (h : ShowsEach triples p)
    {x y z : E} (yx : y ≠ x) (zx : z ≠ x) (low : p 0 x ≤ p 0 y) :
    ∃ i : Fin m, p i.succ y < p i.succ x ∧ p i.succ z < p i.succ x := by
  classical
  obtain ⟨s, sub, hs⟩ := Finset.exists_superset_card_eq (s := {x, y, z}) Finset.card_le_three size
  obtain ⟨i, win⟩ := h ⟨s, hs⟩ x (sub (by simp))
  have a := win y (sub (by simp)) yx
  have b := win z (sub (by simp)) zx
  cases i using Fin.cases with
  | zero => exact (low.not_gt a).elim
  | succ i => exact ⟨i, a, b⟩

/-- For each rival y that x fails to beat at zero, include every set
containing all remaining priorities where x strictly beats y. -/
private noncomputable def incoming (p : Fin (m + 1) → E → Nat) (x : E) :
    Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter fun A => ∃ y, y ≠ x ∧ p 0 x ≤ p 0 y ∧
    ∀ i : Fin m, p i.succ y < p i.succ x → i ∈ A

private theorem mem_incoming {p : Fin (m + 1) → E → Nat} {x : E} {A : Finset (Fin m)} :
    A ∈ incoming p x ↔ ∃ y, y ≠ x ∧ p 0 x ≤ p 0 y ∧
      ∀ i : Fin m, p i.succ y < p i.succ x → i ∈ A := by
  simp [incoming]

private theorem distinguish [Fintype E] {p : Fin (m + 1) → E → Nat}
    (size : 3 ≤ Fintype.card E) (h : ShowsEach triples p)
    {x y : E} (yx : y ≠ x) (low : p 0 x ≤ p 0 y) : incoming p x ≠ incoming p y := by
  let A := Finset.univ.filter fun i : Fin m => p i.succ y < p i.succ x
  have hit : A ∈ incoming p x := mem_incoming.mpr
    ⟨y, yx, low, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  intro eq
  rw [eq] at hit
  obtain ⟨z, zy, bound, sub⟩ := mem_incoming.mp hit
  obtain ⟨i, a, b⟩ := beat size h zy yx.symm bound
  exact b.asymm (Finset.mem_filter.mp (sub i a)).2

/-- Each action has a different profile, even if priority zero has ties. -/
theorem profile_bound [Fintype E] {p : Fin (m + 1) → E → Nat}
    (size : 3 ≤ Fintype.card E) (h : ShowsEach triples p) :
    Fintype.card E ≤ Fintype.card (Profile m) := by
  let f : E → Profile m := fun x => ⟨incoming p x, by
    constructor
    · intro A ha B sub
      obtain ⟨y, yx, low, hit⟩ := mem_incoming.mp ha
      exact mem_incoming.mpr ⟨y, yx, low, fun i hi => sub (hit i hi)⟩
    · intro A ha B hb
      obtain ⟨y, yx, low, a⟩ := mem_incoming.mp ha
      obtain ⟨z, zx, _, b⟩ := mem_incoming.mp hb
      obtain ⟨i, u, v⟩ := beat size h yx zx low
      exact ⟨i, a i u, b i v⟩⟩
  apply Fintype.card_le_of_injective f
  intro x y eq
  have same : incoming p x = incoming p y := congrArg Subtype.val eq
  by_contra ne
  rcases le_total (p 0 x) (p 0 y) with low | low
  · exact distinguish size h (Ne.symm ne) low same
  · exact distinguish size h ne low same.symm

/-- Counting all families, without either restriction, already gives
a uniform finite bound. On fewer than three actions there are no routes. -/
theorem card_le [Fintype E] {p : Fin (m + 1) → E → Nat} (h : ShowsEach triples p) :
    Fintype.card E ≤ 2 ^ (2 ^ m) := by
  by_cases size : 3 ≤ Fintype.card E
  · have bound := (profile_bound size h).trans (Fintype.card_subtype_le _)
    simpa only [Fintype.card_finset, Fintype.card_fin] using bound
  · have := Nat.one_lt_two_pow (n := 2 ^ m) (Nat.ne_of_gt Nat.one_le_two_pow)
    omega

/-- No fixed budget works for all three-starter families. Add a dummy
priority so the same argument also covers an empty budget. -/
theorem unbounded (m : Nat) :
    ∃ n : Nat, ∀ p : Fin m → Fin n → Nat, ¬ ShowsEach triples p := by
  refine ⟨2 ^ (2 ^ m) + 1, fun p h => ?_⟩
  have lifted : ShowsEach triples (Fin.cons (fun _ => 0) p) := by
    intro r x hx
    obtain ⟨i, hi⟩ := h r x hx
    exact ⟨i.succ, by simpa using hi⟩
  have bound := card_le lifted
  rw [Fintype.card_fin] at bound
  exact Nat.not_succ_le_self _ bound

/-! ## Realizing profiles by common priorities

Read the membership bits in a fixed order, with the last bit most
significant. At the last place A where two profiles differ, priority zero
prefers absence. Priority i.succ prefers membership just when i ∈ A.
-/

/-- Beating any two rivals together suffices for all triples. -/
theorem of_pairs {p : Fin m → E → Nat}
    (pairs : ∀ x y z, y ≠ x → z ≠ x → ∃ i, p i y < p i x ∧ p i z < p i x) :
    ShowsEach triples p := by
  classical
  rintro ⟨s, hs⟩ x hx
  change x ∈ s at hx
  have two : (s.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hs]
  obtain ⟨y, z, _, eq⟩ := Finset.card_eq_two.mp two
  have yx := (Finset.mem_erase.mp (show y ∈ s.erase x by simp [eq])).1
  have zx := (Finset.mem_erase.mp (show z ∈ s.erase x by simp [eq])).1
  obtain ⟨i, a, b⟩ := pairs x y z yx zx
  refine ⟨i, fun w hw ne => ?_⟩
  have hit : w ∈ s.erase x := Finset.mem_erase.mpr ⟨ne, hw⟩
  rw [eq, Finset.mem_insert, Finset.mem_singleton] at hit
  rcases hit with rfl | rfl
  · exact a
  · exact b

private def score (F : Profile m) (i : Fin (m + 1)) : List (Finset (Fin m)) → Nat
  | [] => 0
  | A :: rest => 2 * score F i rest + if A ∈ F.val ↔ i ∈ A.image Fin.succ then 1 else 0

/-- Either all listed bits agree, or a single bit decides the comparison
for every priority. Only the priorities favouring F are needed. -/
private theorem compare_bits (F G : Profile m) (l : List (Finset (Fin m))) :
    (∀ A ∈ l, A ∈ F.val ↔ A ∈ G.val) ∧ (∀ i, score F i l = score G i l) ∨
      ∃ A, ∀ i, (A ∈ F.val ↔ i ∈ A.image Fin.succ) → score G i l < score F i l := by
  induction l with
  | nil => simp [score]
  | cons A l ih =>
    rcases ih with ⟨same, tie⟩ | ⟨B, wins⟩
    · by_cases eq : A ∈ F.val ↔ A ∈ G.val
      · exact Or.inl ⟨by simpa [eq] using same, fun i => by simp [score, tie i, eq]⟩
      · refine Or.inr ⟨A, fun i hi => ?_⟩
        have other : ¬ (A ∈ G.val ↔ i ∈ A.image Fin.succ) := fun h => eq (hi.trans h.symm)
        simp only [score, tie i, if_pos hi, if_neg other]
        omega
    · refine Or.inr ⟨B, fun i hi => ?_⟩
      have := wins i hi
      simp only [score]
      split <;> split <;> omega

/-- Two decisive bits always have a common priority favouring F. For
two members use intersection, for one use closure, for neither use zero. -/
private theorem overlap (F : Profile m) (A B : Finset (Fin m)) :
    ∃ i, (A ∈ F.val ↔ i ∈ A.image Fin.succ) ∧ (B ∈ F.val ↔ i ∈ B.image Fin.succ) := by
  by_cases a : A ∈ F.val
  · by_cases b : B ∈ F.val
    · obtain ⟨i, u, v⟩ := F.property.2 A a B b
      exact ⟨i.succ, by simp [a, b, u, v]⟩
    · obtain ⟨i, u, v⟩ := Finset.not_subset.mp (fun sub : A ⊆ B => b (F.property.1 A a B sub))
      exact ⟨i.succ, by simp [a, b, u, v]⟩
  · by_cases b : B ∈ F.val
    · obtain ⟨i, v, u⟩ := Finset.not_subset.mp (fun sub : B ⊆ A => a (F.property.1 B b A sub))
      exact ⟨i.succ, by simp [a, b, u, v]⟩
    · exact ⟨0, by simp [a, b]⟩

/-- Any injection into profiles supplies all the required priorities. -/
theorem of_profiles (f : E ↪ Profile m) :
    ∃ p : Fin (m + 1) → E → Nat, ShowsEach triples p := by
  let l := (Finset.univ : Finset (Finset (Fin m))).toList
  let p (i : Fin (m + 1)) (x : E) := score (f x) i l
  have rival (x y : E) (ne : y ≠ x) :
      ∃ A, ∀ i, (A ∈ (f x).val ↔ i ∈ A.image Fin.succ) → p i y < p i x := by
    refine (compare_bits (f x) (f y) l).resolve_left ?_
    rintro ⟨same, _⟩
    exact ne (f.injective (Subtype.ext (Finset.ext fun A => (same A (by simp [l])).symm)))
  refine ⟨p, of_pairs fun x y z yx zx => ?_⟩
  obtain ⟨A, a⟩ := rival x y yx
  obtain ⟨B, b⟩ := rival x z zx
  obtain ⟨i, u, v⟩ := overlap (f x) A B
  exact ⟨i, a i u, b i v⟩

/-- Exact capacity, including the vacuous cases with no triple. -/
theorem capacity_iff (E : Type*) [Fintype E] (m : Nat) :
    (∃ p : Fin (m + 1) → E → Nat, ShowsEach triples p) ↔
      Fintype.card E ≤ 2 ∨ Fintype.card E ≤ Fintype.card (Profile m) := by
  constructor
  · rintro ⟨p, h⟩
    by_cases size : 3 ≤ Fintype.card E
    · exact Or.inr (profile_bound size h)
    · exact Or.inl (by omega)
  · rintro (small | bound)
    · refine ⟨fun _ _ => 0, fun s => ?_⟩
      have := Finset.card_le_univ s.val
      rw [s.property] at this
      omega
    · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le bound
      exact of_profiles f

/-! ## Five actions and all ten triples -/

theorem five_impossible (p : Fin 3 → Fin 5 → Nat) : ¬ ShowsEach triples p := by
  intro h
  have cap : Fintype.card (Profile 2) = 4 := by decide
  have bound := profile_bound (m := 2) (by decide) h
  rw [cap, Fintype.card_fin] at bound
  exact (by decide : ¬ 5 ≤ 4) bound

/-- Four explicit priorities, in columns a through e. -/
theorem five_suffices : ∃ p : Fin 4 → Fin 5 → Nat, ShowsEach triples p := by
  refine ⟨![![4, 3, 2, 1, 0], ![4, 0, 2, 1, 3], ![0, 3, 2, 1, 4], ![0, 2, 3, 4, 1]], ?_⟩
  apply of_pairs
  decide

/-- info: 'StarterTriples.starts_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms starts_route

/-- info: 'StarterTriples.profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms profile_bound

/-- info: 'StarterTriples.card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_le

/-- info: 'StarterTriples.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unbounded

/-- info: 'StarterTriples.of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms of_pairs

/-- info: 'StarterTriples.of_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms of_profiles

/-- info: 'StarterTriples.capacity_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capacity_iff

/-- info: 'StarterTriples.five_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_impossible

/-- info: 'StarterTriples.five_suffices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_suffices

end StarterTriples
