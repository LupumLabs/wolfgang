import Mathlib.Combinatorics.Hall.Finite

/-!
# When the pairing of two testimonies is lost

The observer retains first-action occurrences A, route occurrences R and
their compatibility C. Equal labels need not denote equal occurrences.
No order on either report is supplied. These are questions about evidence
for an association, given the incidence constraints.
-/

set_option autoImplicit false

namespace TestimonyHall

variable {A R : Type*}

/-- Each occurrence in either report participates exactly once. -/
def Admissible (C : A → R → Prop) (p : A ≃ R) : Prop :=
  ∀ a, C a (p a)

def Consistent (C : A → R → Prop) : Prop :=
  ∃ p, Admissible C p

/-- A negative certificate. All routes available to S lie in T.
The checker need not establish that T is the smallest such set. -/
def Deficient (C : A → R → Prop) (S : Finset A) (T : Finset R) : Prop :=
  T.card < S.card ∧ ∀ a ∈ S, ∀ r, C a r → r ∈ T

/-- Soundness only needs the finite sets in the certificate. -/
theorem Deficient.inconsistent {C : A → R → Prop} {S : Finset A} {T : Finset R}
    (bad : Deficient C S T) : ¬ Consistent C := by
  rintro ⟨p, hp⟩
  exact bad.1.not_ge (Finset.card_le_card_of_injOn p
    (fun a ha => bad.2 a ha _ (hp a)) p.injective.injOn)

section Finite

variable [Fintype R] {C : A → R → Prop}

/-- Check each allowed route out of S against T. No pairing is required. -/
def check [DecidableEq R] (C : A → R → Prop) [DecidableRel C]
    (S : Finset A) (T : Finset R) : Bool :=
  decide (T.card < S.card ∧ ∀ a ∈ S, ∀ r, C a r → r ∈ T)

theorem check_iff [DecidableEq R] [DecidableRel C] (S : Finset A) (T : Finset R) :
    check C S T = true ↔ Deficient C S T := by
  simp [check, Deficient]

variable [Fintype A]

/-- Hall's condition produces an injection, and equality of the two
report sizes makes the injection a pairing. The empty reports are allowed. -/
theorem inconsistent_iff (size : Fintype.card A = Fintype.card R) :
    ¬ Consistent C ↔ ∃ S T, Deficient C S T := by
  classical
  refine ⟨fun dead => ?_, fun ⟨_, _, bad⟩ => bad.inconsistent⟩
  let rows (a : A) := Finset.univ.filter (C a)
  by_contra none
  have hall (S : Finset A) : S.card ≤ (S.biUnion rows).card := by
    by_contra! lt
    exact none ⟨S, S.biUnion rows, lt, fun a ha r h =>
      Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩⟩⟩
  obtain ⟨f, inj, ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' rows).mp hall
  exact dead ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, size⟩), fun a => (Finset.mem_filter.mp (ok a)).2⟩

/-- Enumerate all deficient sets for decidable incidence, without
choosing an order or enumerating pairings. This search is exponential. -/
def obstructions (C : A → R → Prop) [DecidableRel C] : Finset (Finset A) :=
  Finset.univ.filter fun S =>
    (Finset.univ.filter fun r => ∃ a ∈ S, C a r).card < S.card

theorem mem_obstructions_iff [DecidableRel C] (S : Finset A) :
    S ∈ obstructions C ↔ ∃ T, Deficient C S T := by
  simp only [obstructions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro lt
    exact ⟨_, lt, fun a ha r h => Finset.mem_filter.mpr ⟨Finset.mem_univ r, a, ha, h⟩⟩
  · rintro ⟨T, lt, bound⟩
    refine lt_of_le_of_lt (Finset.card_le_card ?_) lt
    intro r hr
    obtain ⟨a, ha, edge⟩ := (Finset.mem_filter.mp hr).2
    exact bound a ha r edge

theorem search_iff [DecidableRel C] (size : Fintype.card A = Fintype.card R) :
    (obstructions C).Nonempty ↔ ¬ Consistent C := by
  rw [inconsistent_iff size]
  exact exists_congr fun S => mem_obstructions_iff S

/-- Delete every requested edge at once. Different pairings may witness
the request at different occurrences. Consistency rules out vacuous testimony. -/
theorem unavoidable_iff (live : Consistent C) (Q : A → R → Prop) :
    (∀ p, Admissible C p → ∃ a, Q a (p a)) ↔
      ∃ S T, Deficient (fun a r => C a r ∧ ¬ Q a r) S T := by
  obtain ⟨p, _⟩ := live
  rw [← inconsistent_iff (Fintype.card_congr p)]
  constructor
  · rintro all ⟨q, hq⟩
    obtain ⟨a, ha⟩ := all q (fun a => (hq a).1)
    exact (hq a).2 ha
  · intro dead q hq
    by_contra! misses
    exact dead ⟨q, fun a => ⟨hq a, misses a⟩⟩

end Finite

section Labels

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype A] [Fintype R]

/-- Count occurrences by taking the cardinality of this preimage. -/
def occurrences (first : A → X) (U : Finset X) : Finset A :=
  Finset.univ.filter fun a => first a ∈ U

/-- When compatibility depends only on labels, it suffices to look for
a shortfall on entire label classes. Count every occurrence in each
class. The label types themselves may be infinite. -/
theorem compressed_iff (first : A → X) (route : R → Y) (C : X → Y → Prop) :
    (∃ S T, Deficient (fun a r => C (first a) (route r)) S T) ↔
      ∃ U V, (occurrences route V).card < (occurrences first U).card ∧
        ∀ x ∈ U, ∀ r, C x (route r) → route r ∈ V := by
  classical
  constructor
  · rintro ⟨S, T, lt, bound⟩
    let U := S.image first
    let N := Finset.univ.filter fun r => ∃ x ∈ U, C x (route r)
    have more : S ⊆ occurrences first U := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, Finset.mem_image_of_mem first ha⟩
    have fewer : occurrences route (N.image route) ⊆ T := by
      intro r hr
      obtain ⟨s, hs, same⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).2
      obtain ⟨x, hx, edge⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      rw [same] at edge
      exact bound a ha r edge
    refine ⟨U, N.image route,
      lt_of_le_of_lt (Finset.card_le_card fewer) (lt.trans_le (Finset.card_le_card more)), ?_⟩
    intro x hx r edge
    exact Finset.mem_image_of_mem route (Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, x, hx, edge⟩)
  · rintro ⟨U, V, lt, bound⟩
    exact ⟨occurrences first U, occurrences route V, lt, fun a ha r edge =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ r,
        bound _ (Finset.mem_filter.mp ha).2 r edge⟩⟩

/-- To test a particular label pair, take Q x y to say that x and y
equal the two specified labels. Neither report need have unique labels. -/
theorem label_unavoidable_iff (first : A → X) (route : R → Y) {C : X → Y → Prop}
    (live : Consistent (fun a r => C (first a) (route r))) (Q : X → Y → Prop) :
    (∀ p, Admissible (fun a r => C (first a) (route r)) p →
      ∃ a, Q (first a) (route (p a))) ↔
      ∃ U V, (occurrences route V).card < (occurrences first U).card ∧
        ∀ x ∈ U, ∀ r, C x (route r) ∧ ¬ Q x (route r) → route r ∈ V :=
  (unavoidable_iff live (fun a r => Q (first a) (route r))).trans
    (compressed_iff first route (fun x y => C x y ∧ ¬ Q x y))

/-- Each report has one false label and two true labels. A true-true
association survives even though every individual edge can be avoided. -/
theorem repeated_label :
    let label := fun i : Fin 3 => i != 0
    let C := fun _ _ : Fin 3 => True
    Consistent C ∧
    (∀ p, Admissible C p → ∃ a, label a = true ∧ label (p a) = true) ∧
    (∀ a r, ∃ p, Admissible C p ∧ p a ≠ r) := by
  intro label C
  have live : Consistent C := ⟨Equiv.refl _, fun _ => trivial⟩
  refine ⟨live, ?_, ?_⟩
  · apply (unavoidable_iff live (fun a r => label a = true ∧ label r = true)).mpr
    refine ⟨{1, 2}, {0}, ?_⟩
    apply (check_iff _ _).mp
    unfold C label
    decide
  · intro a r
    by_cases h : a = r
    · obtain ⟨b, hb⟩ := exists_ne r
      exact ⟨Equiv.swap a b, fun _ => trivial, by simpa using hb⟩
    · exact ⟨Equiv.refl _, fun _ => trivial, h⟩

end Labels

section Prescriptions

variable {I : Type*} {C : A → R → Prop}

/-- A partial pairing is indexed by I, with no repeated endpoint on
either side. Remove both sets of endpoints before testing for a shortfall. -/
def residual (C : A → R → Prop) (f : I ↪ A) (g : I ↪ R)
    (a : ((Set.range f)ᶜ : Set A)) (r : ((Set.range g)ᶜ : Set R)) : Prop :=
  C a.val r.val

private theorem extend_residual (f : I ↪ A) (g : I ↪ R) :
    (∃ p, Admissible C p ∧ ∀ i, p (f i) = g i) ↔
      (∀ i, C (f i) (g i)) ∧ Consistent (residual C f g) := by
  classical
  constructor
  · rintro ⟨p, hp, pins⟩
    have mem (a : A) : a ∈ ((Set.range f)ᶜ : Set A) ↔ p a ∈ ((Set.range g)ᶜ : Set R) := by
      simp only [Set.mem_compl_iff, Set.mem_range, ← pins, p.injective.eq_iff]
    exact ⟨fun i => pins i ▸ hp (f i), p.subtypeEquiv mem, fun a => hp a.val⟩
  · rintro ⟨ok, q, hq⟩
    let left := Equiv.ofInjective f f.injective
    let right := Equiv.ofInjective g g.injective
    let block := left.symm.trans right
    obtain ⟨⟨p, fixed⟩, rfl⟩ := (Equiv.Set.compl block).surjective q
    have pins (i : I) : p (f i) = g i := by
      have h := fixed (left i)
      rw [show block (left i) = right i by simp [block]] at h
      exact h
    refine ⟨p, fun a => ?_, pins⟩
    by_cases used : a ∈ Set.range f
    · obtain ⟨i, rfl⟩ := used
      rw [pins]
      exact ok i
    · exact hq ⟨a, used⟩

variable [Fintype A] [Fintype R]

/-- A compatible prescription extends exactly when the unassigned
occurrences admit no deficient set. No prior consistency assumption. -/
theorem extends_iff (size : Fintype.card A = Fintype.card R) (f : I ↪ A) (g : I ↪ R) :
    (∃ p, Admissible C p ∧ ∀ i, p (f i) = g i) ↔
      (∀ i, C (f i) (g i)) ∧ ¬ ∃ S T, Deficient (residual C f g) S T := by
  classical
  letI := Fintype.ofInjective f f.injective
  have same : Fintype.card ((Set.range f)ᶜ : Set A) = Fintype.card ((Set.range g)ᶜ : Set R) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set,
      Fintype.card_range, Fintype.card_range, size]
  rw [← inconsistent_iff same, not_not, extend_residual]

end Prescriptions

/-- Requests may overlap. Choose at most one edge per request, allowing
the same edge to serve several requests. These choices can occur together
exactly when they form one compatible partial pairing whose remainder
passes Hall's test. This includes the empty family of requests. -/
theorem simultaneous_iff {I : Type*} [Fintype I] [Fintype A] [Fintype R]
    {C : A → R → Prop} (size : Fintype.card A = Fintype.card R)
    (Q : I → A → R → Prop) :
    (∃ p, Admissible C p ∧ ∀ i, ∃ a, Q i a (p a)) ↔
      ∃ (D : Finset A) (g : D ↪ R), D.card ≤ Fintype.card I ∧
        (∀ i, ∃ a : D, Q i a.val (g a)) ∧ (∀ a : D, C a.val (g a)) ∧
        ¬ ∃ S T, Deficient (residual C (Function.Embedding.subtype (· ∈ D)) g) S T := by
  classical
  constructor
  · rintro ⟨p, hp, hits⟩
    choose pick hpick using hits
    let D := Finset.univ.image pick
    let f : D ↪ A := Function.Embedding.subtype (· ∈ D)
    let g := f.trans p.toEmbedding
    refine ⟨D, g, Finset.card_image_le.trans (Finset.card_univ.le), ?_,
      (extends_iff size f g).mp ⟨p, hp, fun _ => rfl⟩⟩
    intro i
    exact ⟨⟨pick i, Finset.mem_image_of_mem pick (Finset.mem_univ i)⟩, hpick i⟩
  · rintro ⟨D, g, _, covers, ok, noBad⟩
    obtain ⟨p, hp, pins⟩ :=
      (extends_iff size (Function.Embedding.subtype (· ∈ D)) g).mpr ⟨ok, noBad⟩
    refine ⟨p, hp, fun i => ?_⟩
    obtain ⟨a, ha⟩ := covers i
    rw [← pins] at ha
    exact ⟨a.val, ha⟩

/-- Forbid only the pair (0, 0). Request the other n diagonal edges.
All endpoints in the requests are disjoint. Every proper subset extends,
by exchanging 0 with an omitted index, yet the whole family fails.
Thus for n ≥ 2 each edge is possible and no fixed bound on the size
of subfamilies tested can establish joint possibility. -/
theorem minimal_conflict (n : Nat) (S : Finset (Fin n)) :
    let C := fun a r : Fin (n + 1) => a = 0 → r ≠ 0
    (∃ p, Admissible C p ∧ ∀ i ∈ S, p i.succ = i.succ) ↔ S ≠ Finset.univ := by
  intro C
  constructor
  · rintro ⟨p, hp, pins⟩ rfl
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero (hp 0 rfl)
    have eq := p.injective ((pins i (Finset.mem_univ _)).trans hi)
    exact Fin.succ_ne_zero _ eq
  · intro proper
    obtain ⟨i, _, out⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr proper)
    refine ⟨Equiv.swap 0 i.succ, ?_, ?_⟩
    · rintro a rfl
      rw [Equiv.swap_apply_left]
      exact Fin.succ_ne_zero _
    · intro j hj
      exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun eq => out (Fin.succ_inj.mp eq ▸ hj))

/-- info: 'TestimonyHall.Deficient.inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deficient.inconsistent

/-- info: 'TestimonyHall.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check_iff

/-- info: 'TestimonyHall.inconsistent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inconsistent_iff

/-- info: 'TestimonyHall.mem_obstructions_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_obstructions_iff

/-- info: 'TestimonyHall.search_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms search_iff

/-- info: 'TestimonyHall.unavoidable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unavoidable_iff

/-- info: 'TestimonyHall.compressed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compressed_iff

/-- info: 'TestimonyHall.label_unavoidable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms label_unavoidable_iff

/-- info: 'TestimonyHall.repeated_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repeated_label

/-- info: 'TestimonyHall.extends_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extends_iff

/-- info: 'TestimonyHall.simultaneous_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms simultaneous_iff

/-- info: 'TestimonyHall.minimal_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimal_conflict

end TestimonyHall
