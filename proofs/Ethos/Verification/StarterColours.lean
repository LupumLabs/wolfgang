import Ethos.Verification.DeliberationOrder

/-!
Keep the supplied end and viable routes fixed (Γ.3 1112b15-25). Each
observer uses one priority across all routes. How many observers suffice
to show every requested first step somewhere? Different steps may win
on different routes. No observer has to show each step on every route
that admits it.
-/

set_option autoImplicit false

namespace DeliberationOrder

variable {E R : Type*} {starts : R → Finset E} {goals : Finset E} {k : Nat}

/-- Each requested step must win under at least one of the k priorities. -/
def CoversWith (starts : R → Finset E) (goals : Finset E) (k : Nat) : Prop :=
  ∃ p : Fin k → E → Nat, ∀ x ∈ goals, ∃ j, Wins starts (p j) x

/-- A nonempty set that no row meets in exactly one member. -/
def Stalled (starts : R → Finset E) (s : Finset E) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, ¬ Private starts s x

/-- No stalled subset can be assigned to just one observer. Only requested
steps need colours, so zero observers suffice for the empty request. -/
def Colouring (starts : R → Finset E) (goals : Finset E) {k : Nat}
    (c : goals → Fin k) : Prop :=
  ∀ (s : Finset E) (sub : s ⊆ goals), Stalled starts s →
    ¬ ∃ j, ∀ x (hx : x ∈ s), c ⟨x, sub hx⟩ = j

/-- A prescribed assignment works exactly when every observer's class
passes the single priority criterion. -/
theorem colouring_iff (c : goals → Fin k) :
    Colouring starts goals c ↔ ∃ p : Fin k → E → Nat, ∀ x : goals, Wins starts (p (c x)) x := by
  classical
  constructor
  · intro clean
    let fibre (j : Fin k) := goals.filter fun x => ∃ hx : x ∈ goals, c ⟨x, hx⟩ = j
    have each (j : Fin k) : Covers starts (fibre j) := by
      apply (covers_iff _ _).mpr
      intro s sub ne
      by_contra none
      refine clean s (sub.trans (Finset.filter_subset _ _))
        ⟨ne, fun x hx only => none ⟨x, hx, only⟩⟩ ⟨j, fun x hx => ?_⟩
      exact (Finset.mem_filter.mp (sub hx)).2.choose_spec
    choose p wins using each
    exact ⟨p, fun x => wins (c x) x (Finset.mem_filter.mpr ⟨x.property, x.property, rfl⟩)⟩
  · rintro ⟨p, wins⟩ s sub ⟨ne, stalled⟩ ⟨j, same⟩
    have covered : Covers starts s := by
      refine ⟨p j, fun x hx => ?_⟩
      rw [← same x hx]
      exact wins ⟨x, sub hx⟩
    obtain ⟨x, hx, only⟩ := (covers_iff _ _).mp covered s (Finset.Subset.refl _) ne
    exact stalled x hx only

/-- Colour each goal by an observer who sees it win. Conversely the
priorities for the separate colour classes can be chosen independently. -/
theorem coversWith_iff_colouring (starts : R → Finset E) (goals : Finset E) (k : Nat) :
    CoversWith starts goals k ↔ ∃ c : goals → Fin k, Colouring starts goals c := by
  constructor
  · rintro ⟨p, wins⟩
    choose c seen using fun x : goals => wins x x.property
    exact ⟨c, (colouring_iff c).mpr ⟨p, seen⟩⟩
  · rintro ⟨c, clean⟩
    obtain ⟨p, wins⟩ := (colouring_iff c).mp clean
    exact ⟨p, fun x hx => ⟨_, wins ⟨x, hx⟩⟩⟩

/-! ## Reusing observers across rows -/

/-- Remove one nonempty intersection at a time. Within this block each
goal gets a different permitted observer. A monochromatic stalled set
meeting the block would therefore have a private member on its row. -/
private theorem colour_from_lists [DecidableEq E] {d : Nat}
    (allowed : E → Finset (Fin k)) (lists : ∀ x ∈ goals, d ≤ (allowed x).card)
    (bound : ∀ s ⊆ goals, s.Nonempty →
      ∃ i, (s ∩ starts i).Nonempty ∧ (s ∩ starts i).card ≤ d) :
    ∃ c : goals → Fin k, (∀ x : goals, c x ∈ allowed x) ∧ Colouring starts goals c := by
  induction goals using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hit, size⟩ := bound s (Finset.Subset.refl _) hs
      let block := s ∩ starts i
      have sub : block ⊆ s := Finset.inter_subset_left
      have hall (t : Finset block) : t.card ≤ (t.biUnion fun x => allowed x).card := by
        by_cases ht : t.Nonempty
        · obtain ⟨x, hx⟩ := ht
          calc
            t.card ≤ block.card := by simpa using Finset.card_le_univ t
            _ ≤ d := size
            _ ≤ (allowed x).card := lists x (sub x.property)
            _ ≤ _ := Finset.card_le_card
              (Finset.subset_biUnion_of_mem (fun y : block => allowed y) hx)
        · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
      obtain ⟨a, inj, ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
        (fun x : block => allowed x)).mp hall
      obtain ⟨c, valid, clean⟩ := ih _ (Finset.sdiff_ssubset sub hit)
        (fun x hx => lists x (Finset.sdiff_subset hx))
        (fun t ht => bound t (ht.trans Finset.sdiff_subset))
      let f (x : s) := if h : x.val ∈ block then a ⟨x, h⟩
        else c ⟨x, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
      refine ⟨f, fun x => ?_, ?_⟩
      · unfold f
        split
        · exact ok _
        · exact valid _
      · rintro t inc stalled ⟨j, same⟩
        by_cases meet : ∃ x ∈ t, x ∈ block
        · obtain ⟨x, hx, xb⟩ := meet
          refine stalled.2 x hx ⟨i, (Finset.mem_inter.mp xb).2, fun y hy hyt => ?_⟩
          have yb : y ∈ block := Finset.mem_inter.mpr ⟨inc hyt, hy⟩
          have eq := (same y hyt).trans (same x hx).symm
          simp only [f, dif_pos xb, dif_pos yb] at eq
          exact congrArg Subtype.val (inj eq)
        · have rest : t ⊆ s \ block := fun x hx =>
            Finset.mem_sdiff.mpr ⟨inc hx, fun hb => meet ⟨x, hx, hb⟩⟩
          refine clean t rest stalled ⟨j, fun x hx => ?_⟩
          simpa [f, (Finset.mem_sdiff.mp (rest hx)).2] using same x hx
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      refine ⟨fun x => (Finset.notMem_empty _ x.property).elim, ?_, ?_⟩
      · exact fun x => (Finset.notMem_empty _ x.property).elim
      · rintro t sub ⟨⟨x, hx⟩, _⟩
        exact (Finset.notMem_empty _ (sub hx)).elim

/-- Even if each goal has its own list of permitted observers, d choices
per goal suffice when every nonempty remainder has a row meeting it in
one to d members. The same observers may serve again in later blocks. -/
theorem coversFrom_of_intersections [DecidableEq E] {d : Nat}
    (allowed : E → Finset (Fin k)) (lists : ∀ x ∈ goals, d ≤ (allowed x).card)
    (bound : ∀ s ⊆ goals, s.Nonempty →
      ∃ i, (s ∩ starts i).Nonempty ∧ (s ∩ starts i).card ≤ d) :
    ∃ p : Fin k → E → Nat, ∀ x ∈ goals, ∃ j ∈ allowed x, Wins starts (p j) x := by
  obtain ⟨c, valid, clean⟩ := colour_from_lists allowed lists bound
  obtain ⟨p, wins⟩ := (colouring_iff c).mp clean
  exact ⟨p, fun x hx => ⟨_, valid ⟨x, hx⟩, wins ⟨x, hx⟩⟩⟩

theorem coversWith_of_intersections [DecidableEq E]
    (bound : ∀ s ⊆ goals, s.Nonempty →
      ∃ i, (s ∩ starts i).Nonempty ∧ (s ∩ starts i).card ≤ k) :
    CoversWith starts goals k := by
  simpa [CoversWith] using coversFrom_of_intersections
    (fun _ => (Finset.univ : Finset (Fin k))) (by simp) bound

/-- The maximum row size suffices whenever each request occurs on some row. -/
theorem coversWith_of_row_bound (supported : ∀ x ∈ goals, ∃ i, x ∈ starts i)
    (bound : ∀ i, (starts i).card ≤ k) : CoversWith starts goals k := by
  classical
  apply coversWith_of_intersections
  rintro s sub ⟨x, hx⟩
  obtain ⟨i, hi⟩ := supported x (sub hx)
  exact ⟨i, ⟨x, Finset.mem_inter.mpr ⟨hx, hi⟩⟩,
    (Finset.card_le_card Finset.inter_subset_right).trans (bound i)⟩

/-- Sharp for every row size. A single row offers at most one strict
winner per observer, even if priorities are allowed to tie. -/
theorem coversWith_single_row_iff (goals : Finset E) (k : Nat) :
    CoversWith (fun _ : Unit => goals) goals k ↔ goals.card ≤ k := by
  constructor
  · rintro ⟨p, wins⟩
    choose c seen using fun x : goals => wins x x.property
    have inj : Function.Injective c := by
      intro x y eq
      obtain ⟨_, _, best⟩ := seen x
      obtain ⟨_, _, other⟩ := seen y
      rw [eq] at best
      by_contra ne
      exact (best y y.property (fun h => ne (Subtype.ext h.symm))).asymm
        (other x x.property (fun h => ne (Subtype.ext h)))
    simpa using Fintype.card_le_of_injective c inj
  · exact fun bound => coversWith_of_row_bound (fun _ hx => ⟨(), hx⟩) (fun _ => bound)

/-- All triples on five labels need only two opposite priorities to show
each label somewhere. Each label has two others above or two below it.
A single priority fails because the whole request stalls. -/
theorem five_triples_somewhere :
    CoversWith (fun t : {s : Finset (Fin 5) // s.card = 3} => t.val) Finset.univ 2 ∧
    ¬ Covers (fun t : {s : Finset (Fin 5) // s.card = 3} => t.val) Finset.univ := by
  constructor
  · let p (j : Fin 2) (x : Fin 5) := if j = 0 then x.val else 4 - x.val
    refine ⟨p, fun x _ => ?_⟩
    by_cases lo : x.val ≤ 2
    · have size : ({x, 3, 4} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega)]
        decide
      refine ⟨1, ⟨_, size⟩, by simp, fun y hy ne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp [p] <;> omega
    · have size : ({x, 0, 1} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega)]
        decide
      refine ⟨0, ⟨_, size⟩, by simp, fun y hy ne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp [p] <;> omega
  · intro cover
    obtain ⟨x, _, t, _, only⟩ :=
      (covers_iff _ _).mp cover _ (Finset.Subset.refl _) Finset.univ_nonempty
    have small : t.val.card ≤ 1 := Finset.card_le_one.mpr fun y hy z hz =>
      (only y hy (Finset.mem_univ _)).trans (only z hz (Finset.mem_univ _)).symm
    rw [t.property] at small
    omega

/-- info: 'DeliberationOrder.colouring_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms colouring_iff

/-- info: 'DeliberationOrder.coversWith_iff_colouring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coversWith_iff_colouring

/-- info: 'DeliberationOrder.coversFrom_of_intersections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coversFrom_of_intersections

/-- info: 'DeliberationOrder.coversWith_of_intersections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coversWith_of_intersections

/-- info: 'DeliberationOrder.coversWith_of_row_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coversWith_of_row_bound

/-- info: 'DeliberationOrder.coversWith_single_row_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coversWith_single_row_iff

/-- info: 'DeliberationOrder.five_triples_somewhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_triples_somewhere

end DeliberationOrder
