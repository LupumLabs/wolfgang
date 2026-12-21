import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Combinatorics.Hall.Finite

/-!
III.3 1112b15-25. The end is fixed. Supply its viable routes, the steps
of each route and their strict prerequisites. Discovery can run in the
opposite direction to doing. This model neither discovers the routes nor
judges which way is easiest or finest. A step names an occurrence, so a
task needed twice must be supplied as two steps.

Which possible first steps survive when an observer keeps one ordering
of each route? The observer can choose orders independently or use a
common priority to resolve initial ties. Throughout, "goals" names the
requested first steps, distinct from the end of deliberation.
-/

set_option autoImplicit false

namespace DeliberationOrder

variable {E R : Type*}

/-! ## One priority across all routes -/

/-- A strict winner on some route. A higher number wins. -/
def Wins (starts : R → Finset E) (priority : E → Nat) (x : E) : Prop :=
  ∃ i, x ∈ starts i ∧ ∀ y ∈ starts i, y ≠ x → priority y < priority x

/-- The requested first steps may be any finite set, including a proper
subset of the candidates or even a step with no supporting route. -/
def Covers (starts : R → Finset E) (goals : Finset E) : Prop :=
  ∃ priority, ∀ x ∈ goals, Wins starts priority x

/-- Some route offers x and no other step still in s. -/
def Private (starts : R → Finset E) (s : Finset E) (x : E) : Prop :=
  ∃ i, x ∈ starts i ∧ ∀ y ∈ starts i, y ∈ s → y = x

/-- Use distinct priorities from 1 to the number of goals. All other steps
are tied at zero, so none interferes with the requested winners. -/
def Ranking (goals : Finset E) (p : E → Nat) : Prop :=
  (∀ x, p x ≤ goals.card) ∧ (∀ x, 0 < p x ↔ x ∈ goals) ∧ Set.InjOn p goals

private theorem rank_of_private (starts : R → Finset E) (goals : Finset E)
    (h : ∀ s ⊆ goals, s.Nonempty → ∃ x ∈ s, Private starts s x) :
    ∃ p, Ranking goals p ∧ ∀ x ∈ goals, Wins starts p x := by
  classical
  induction goals using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx, i, hi, only⟩ := h s (Finset.Subset.refl _) hs
      obtain ⟨p, ⟨bound, pos, inj⟩, wins⟩ := ih _ (Finset.erase_ssubset hx)
        (fun t ht => h t (ht.trans (Finset.erase_subset _ _)))
      let q (z : E) := if z ∈ s then p z + 1 else 0
      have zero (z : E) (hz : z ∈ s) : p z = 0 ↔ z = x := by
        rw [show p z = 0 ↔ ¬ 0 < p z by omega, pos]
        simp [hz]
      refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro z
        have := (bound z).trans_lt (Finset.card_lt_card (Finset.erase_ssubset hx))
        unfold q
        split <;> omega
      · intro z
        by_cases hz : z ∈ s <;> simp [q, hz]
      · intro y hy z hz eq
        change y ∈ s at hy
        change z ∈ s at hz
        have same : p y = p z := by simpa [q, hy, hz] using eq
        by_cases a : y = x
        · exact a.trans (((zero z hz).mp (same.symm.trans ((zero y hy).mpr a))).symm)
        · have b : z ≠ x := fun he => a ((zero y hy).mp (same.trans ((zero z hz).mpr he)))
          exact inj (Finset.mem_erase.mpr ⟨a, hy⟩) (Finset.mem_erase.mpr ⟨b, hz⟩) same
      · intro y hy
        by_cases eq : y = x
        · subst y
          refine ⟨i, hi, fun z hz ne => ?_⟩
          have out : z ∉ s := fun hit => ne (only z hz hit)
          simp [q, out, hx]
        · obtain ⟨j, hj, best⟩ := wins y (Finset.mem_erase.mpr ⟨eq, hy⟩)
          refine ⟨j, hj, fun z hz ne => ?_⟩
          have := best z hz ne
          by_cases mem : z ∈ s <;> simp [q, mem, hy, this]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => 0, by simp [Ranking]⟩

/-- In any nonempty subset the lowest priority goal must win somewhere
without meeting any other member. Conversely, give any such goal lowest
priority and recurse on the remaining goals. -/
theorem covers_iff (starts : R → Finset E) (goals : Finset E) :
    Covers starts goals ↔ ∀ s ⊆ goals, s.Nonempty → ∃ x ∈ s, Private starts s x := by
  constructor
  · rintro ⟨p, wins⟩ s sub ne
    obtain ⟨x, hx, least⟩ := s.exists_min_image p ne
    obtain ⟨i, hi, best⟩ := wins x (sub hx)
    exact ⟨x, hx, i, hi, fun y hy mem => Classical.byContradiction fun bad =>
      (least y mem).not_gt (best y hy bad)⟩
  · intro h
    obtain ⟨p, _, wins⟩ := rank_of_private starts goals h
    exact ⟨p, wins⟩

theorem ranked_iff (starts : R → Finset E) (goals : Finset E) :
    Covers starts goals ↔ ∃ p, Ranking goals p ∧ ∀ x ∈ goals, Wins starts p x :=
  ⟨fun h => rank_of_private starts goals ((covers_iff _ _).mp h),
    fun ⟨p, _, wins⟩ => ⟨p, wins⟩⟩

theorem peel_iff [DecidableEq E] {starts : R → Finset E} {s : Finset E} {x : E}
    (h : Private starts s x) : Covers starts s ↔ Covers starts (s.erase x) := by
  constructor
  · exact fun ⟨p, wins⟩ => ⟨p, fun y hy => wins y (Finset.mem_erase.mp hy).2⟩
  · intro reduced
    apply (covers_iff _ _).mpr
    intro t sub ne
    by_cases mem : x ∈ t
    · obtain ⟨i, hi, only⟩ := h
      exact ⟨x, mem, i, hi, fun y hy hit => only y hy (sub hit)⟩
    · exact (covers_iff _ _).mp reduced t (Finset.subset_erase.mpr ⟨sub, mem⟩) ne

/-- A maximal removal trace. Every step is certified by a route. -/
inductive Peel [DecidableEq E] (starts : R → Finset E) : Finset E → Finset E → Prop
  | stop {s} (stalled : ∀ x ∈ s, ¬ Private starts s x) : Peel starts s s
  | step {s x t} (mem : x ∈ s) (only : Private starts s x)
      (rest : Peel starts (s.erase x) t) : Peel starts s t

section

variable [DecidableEq E] {starts : R → Finset E} {s t u : Finset E}

theorem peel_exists (starts : R → Finset E) (s : Finset E) : ∃ t, Peel starts s t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ x ∈ s, Private starts s x
    · obtain ⟨x, hx, only⟩ := h
      obtain ⟨t, rest⟩ := ih _ (Finset.erase_ssubset hx)
      exact ⟨t, .step hx only rest⟩
    · exact ⟨s, .stop fun x hx only => h ⟨x, hx, only⟩⟩

/-- Every run leaves the largest subset with no private member. In particular
one cannot remove a member of *any* such subset by a different earlier choice. -/
theorem Peel.residue (run : Peel starts s t) :
    t ⊆ s ∧ (∀ x ∈ t, ¬ Private starts t x) ∧
      ∀ u ⊆ s, (∀ x ∈ u, ¬ Private starts u x) → u ⊆ t := by
  induction run with
  | stop h => exact ⟨Finset.Subset.refl _, h, fun _ sub _ => sub⟩
  | @step s x t _ only _ ih =>
    refine ⟨ih.1.trans (Finset.erase_subset _ _), ih.2.1, ?_⟩
    intro u sub stalled
    apply ih.2.2 u _ stalled
    obtain ⟨i, hi, single⟩ := only
    exact Finset.subset_erase.mpr ⟨sub, fun mem =>
      stalled x mem ⟨i, hi, fun y hy hit => single y hy (sub hit)⟩⟩

theorem Peel.unique (a : Peel starts s t) (b : Peel starts s u) : t = u :=
  Finset.Subset.antisymm (b.residue.2.2 t a.residue.1 a.residue.2.1)
    (a.residue.2.2 u b.residue.1 b.residue.2.1)

theorem Peel.complete (run : Peel starts s t) : Covers starts s ↔ t = ∅ := by
  induction run with
  | step _ only _ ih => exact (peel_iff only).trans ih
  | @stop s stalled =>
    constructor
    · intro cover
      by_contra ne
      obtain ⟨x, hx, only⟩ := (covers_iff _ _).mp cover s (Finset.Subset.refl _)
        (Finset.nonempty_iff_ne_empty.mpr ne)
      exact stalled x hx only
    · rintro rfl
      exact ⟨fun _ => 0, by simp⟩

end

/-! ## Discovery and execution -/

/-- One nonempty way to the supplied end. Only edges within the route
constrain its executions. The model assumes the route is complete. -/
structure Route (E : Type*) where
  steps : Finset E
  pre : E → E → Prop
  nonempty : steps.Nonempty
  irrefl : ∀ x ∈ steps, ¬ pre x x
  trans : ∀ x ∈ steps, ∀ y ∈ steps, ∀ z ∈ steps, pre x y → pre y z → pre x z

def Execution (r : Route E) (xs : List E) : Prop :=
  xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ r.steps) ∧ xs.Pairwise fun x y => ¬ r.pre y x

def Analysis (r : Route E) (xs : List E) : Prop :=
  xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ r.steps) ∧ xs.Pairwise fun x y => ¬ r.pre x y

noncomputable def starts (r : Route E) : Finset E := by
  classical
  exact r.steps.filter fun x => ¬ ∃ y ∈ r.steps, r.pre y x

theorem mem_starts (r : Route E) (x : E) :
    x ∈ starts r ↔ x ∈ r.steps ∧ ¬ ∃ y ∈ r.steps, r.pre y x := by
  classical
  exact Finset.mem_filter

theorem reverse_iff (r : Route E) (xs : List E) :
    Analysis r xs.reverse ↔ Execution r xs := by
  simp [Analysis, Execution, List.pairwise_reverse]

private theorem first_in (r : Route E) (s : Finset E) (sub : s ⊆ r.steps) (ne : s.Nonempty) :
    ∃ x ∈ s, ¬ ∃ y ∈ s, r.pre y x := by
  classical
  let pred (x : E) := s.filter fun y => r.pre y x
  obtain ⟨x, hx, least⟩ := s.exists_min_image (fun x => (pred x).card) ne
  refine ⟨x, hx, ?_⟩
  rintro ⟨y, hy, yx⟩
  have incl : pred y ⊆ pred x := by
    intro z hz
    obtain ⟨mem, edge⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨mem, r.trans z (sub mem) y (sub hy) x (sub hx) edge yx⟩
  have lt : pred y ⊂ pred x :=
    (Finset.ssubset_iff_of_subset incl).mpr ⟨y, Finset.mem_filter.mpr ⟨hy, yx⟩,
      fun hit => r.irrefl y (sub hy) (Finset.mem_filter.mp hit).2⟩
  exact (least y hy).not_gt (Finset.card_lt_card lt)

/-- Sort an arbitrary subset, including the empty remainder. -/
private theorem linearize (r : Route E) (s : Finset E) (sub : s ⊆ r.steps) :
    ∃ xs : List E, xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ s) ∧
      xs.Pairwise fun x y => ¬ r.pre y x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x, hx, first⟩ := first_in r s sub h
      obtain ⟨xs, nd, mem, sorted⟩ := ih _ (Finset.erase_ssubset hx)
        ((Finset.erase_subset _ _).trans sub)
      refine ⟨x :: xs, List.nodup_cons.mpr ⟨by simp [mem], nd⟩, ?_, ?_⟩
      · intro y
        by_cases eq : y = x <;> simp [eq, hx, mem]
      · exact List.pairwise_cons.mpr ⟨fun y hy edge =>
          first ⟨y, (Finset.mem_erase.mp ((mem y).mp hy)).2, edge⟩, sorted⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨[], by simp⟩

theorem execution_exists (r : Route E) : ∃ xs, Execution r xs :=
  linearize r r.steps (Finset.Subset.refl _)

theorem can_start_iff (r : Route E) (x : E) :
    (∃ tail, Execution r (x :: tail)) ↔ x ∈ starts r := by
  classical
  rw [mem_starts]
  constructor
  · rintro ⟨tail, _, mem, sorted⟩
    have hx := (mem x).mp List.mem_cons_self
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy, edge⟩
    rcases List.mem_cons.mp ((mem y).mpr hy) with rfl | hit
    · exact r.irrefl _ hx edge
    · exact (List.pairwise_cons.mp sorted).1 y hit edge
  · rintro ⟨hx, first⟩
    obtain ⟨tail, nd, mem, sorted⟩ := linearize r _ (Finset.erase_subset x r.steps)
    refine ⟨tail, List.nodup_cons.mpr ⟨by simp [mem], nd⟩, ?_, ?_⟩
    · intro y
      by_cases eq : y = x <;> simp [eq, hx, mem]
    · exact List.pairwise_cons.mpr ⟨fun y hy edge =>
        first ⟨y, (Finset.mem_erase.mp ((mem y).mp hy)).2, edge⟩, sorted⟩

/-- The possible last discoveries are exactly the possible first actions. -/
theorem last_in_analysis_iff (r : Route E) (x : E) :
    (∃ xs, Analysis r (xs ++ [x])) ↔ x ∈ starts r := by
  rw [← can_start_iff]
  constructor
  · rintro ⟨xs, h⟩
    exact ⟨xs.reverse, (reverse_iff _ _).mp (by simpa using h)⟩
  · rintro ⟨xs, h⟩
    exact ⟨xs.reverse, by simpa using (reverse_iff _ _).mpr h⟩

theorem starts_nonempty (r : Route E) : (starts r).Nonempty := by
  obtain ⟨x, hx, first⟩ := first_in r r.steps (Finset.Subset.refl _) r.nonempty
  exact ⟨x, (mem_starts r x).mpr ⟨hx, first⟩⟩

/-! ## Alternatives for the same end

The index type ranges over viable routes. It can be empty. Necessity in
either sense requires a witness, so no step is forced in that case.
-/

def PossibleFirst (routes : R → Route E) (x : E) : Prop :=
  ∃ i tail, Execution (routes i) (x :: tail)

def MustFirst (routes : R → Route E) (x : E) : Prop :=
  PossibleFirst routes x ∧ ∀ i y tail, Execution (routes i) (y :: tail) → y = x

def Necessary (routes : R → Route E) (x : E) : Prop :=
  (∃ i xs, Execution (routes i) xs) ∧ ∀ i xs, Execution (routes i) xs → x ∈ xs

theorem possible_first_iff (routes : R → Route E) (x : E) :
    PossibleFirst routes x ↔ ∃ i, x ∈ starts (routes i) := by
  simp only [PossibleFirst, can_start_iff]

theorem must_first_iff (routes : R → Route E) (x : E) :
    MustFirst routes x ↔ (∃ i, x ∈ starts (routes i)) ∧
      ¬ ∃ i y, y ∈ starts (routes i) ∧ y ≠ x := by
  rw [MustFirst, possible_first_iff]
  simp only [← can_start_iff, not_exists, not_and, not_not, exists_imp]

theorem necessary_iff (routes : R → Route E) (x : E) :
    Necessary routes x ↔ Nonempty R ∧ ∀ i, x ∈ (routes i).steps := by
  constructor
  · rintro ⟨⟨i, _, _⟩, all⟩
    refine ⟨⟨i⟩, fun j => ?_⟩
    obtain ⟨xs, h⟩ := execution_exists (routes j)
    exact (h.2.1 x).mp (all j xs h)
  · rintro ⟨⟨i⟩, all⟩
    exact ⟨⟨i, execution_exists _⟩, fun j _ h => (h.2.1 x).mpr (all j)⟩

/-! ## One enumeration per route

Independent choices satisfy Hall's condition. A common priority further
requires a selection of witnessing routes on which the assignment of
first steps is unique. Other routes may still offer those same steps.
-/

/-- All requested first steps occur in a single family of complete traces. -/
def Independent (routes : R → Route E) (goals : Finset E) : Prop :=
  ∃ trace : R → List E, (∀ i, Execution (routes i) (trace i)) ∧
    ∀ x ∈ goals, ∃ i tail, trace i = x :: tail

/-- Different goals must use different rows. -/
def Assignment (starts : R → Finset E) (goals : Finset E) (f : goals → R) : Prop :=
  Function.Injective f ∧ ∀ x, x.val ∈ starts (f x)

/-- No nonidentity permutation of the requested steps fits the selected rows. -/
def Rigid (starts : R → Finset E) (goals : Finset E) (f : goals → R) : Prop :=
  ∀ σ : Equiv.Perm goals, (∀ x, (σ x).val ∈ starts (f x)) → ∀ x, σ x = x

theorem independent_iff (routes : R → Route E) (goals : Finset E) :
    Independent routes goals ↔ ∃ f, Assignment (fun i => starts (routes i)) goals f := by
  classical
  constructor
  · rintro ⟨trace, exec, all⟩
    choose f tail head using fun x : goals => all x x.property
    refine ⟨f, ?_, fun x => (can_start_iff _ _).mp ⟨tail x, head x ▸ exec (f x)⟩⟩
    intro x y eq
    have := (head x).symm.trans ((congrArg trace eq).trans (head y))
    exact Subtype.ext (List.cons.inj this).1
  · rintro ⟨f, inj, mem⟩
    have possible (i : R) : ∃ xs, Execution (routes i) xs ∧
        ∀ x : goals, f x = i → ∃ tail, xs = x.val :: tail := by
      by_cases h : ∃ x, f x = i
      · obtain ⟨x, rfl⟩ := h
        obtain ⟨tail, exec⟩ := (can_start_iff _ _).mpr (mem x)
        exact ⟨_, exec, fun y eq => ⟨tail, by rw [inj eq]⟩⟩
      · obtain ⟨xs, exec⟩ := execution_exists (routes i)
        exact ⟨xs, exec, fun x eq => (h ⟨x, eq⟩).elim⟩
    choose trace exec head using possible
    exact ⟨trace, exec, fun x hx => ⟨_, head _ ⟨x, hx⟩ rfl⟩⟩

/-- Every group of k requested labels must have at least k supporting routes
between them. This condition suffices for independent enumerations. -/
theorem hall_iff [Fintype R] [DecidableEq R] [DecidableEq E]
    (routes : R → Route E) (goals : Finset E) :
    Independent routes goals ↔ ∀ s : Finset goals, s.card ≤
      (s.biUnion fun x => Finset.univ.filter fun i => x.val ∈ starts (routes i)).card := by
  rw [independent_iff, Finset.all_card_le_biUnion_card_iff_existsInjective']
  simp [Assignment]

/-- A finite set of alternatives closed under choosing a different label
contains a cycle. Take a smallest nonempty subset closed under the choice.
Its image is such a subset too, so the choice permutes it. -/
private theorem rearrange {α : Type*} [Fintype α] (s : Finset α) (ne : s.Nonempty)
    (fits : α → α → Prop) (self : ∀ x, fits x x)
    (other : ∀ x ∈ s, ∃ y ∈ s, fits x y ∧ y ≠ x) :
    ∃ σ : Equiv.Perm α, (∀ x, fits x (σ x)) ∧ ∃ x, σ x ≠ x := by
  classical
  have move (x : α) : ∃ y, x ∈ s → y ∈ s ∧ fits x y ∧ y ≠ x := by
    by_cases hx : x ∈ s
    · obtain ⟨y, hy⟩ := other x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose g hg using move
  let closed := s.powerset.filter fun t => t.Nonempty ∧ t.image g ⊆ t
  have hit : s ∈ closed := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
    ne, Finset.image_subset_iff.mpr fun x hx => (hg x hx).1⟩
  obtain ⟨t, ht, least⟩ := closed.exists_min_image Finset.card ⟨s, hit⟩
  obtain ⟨sub, nonempty, back⟩ := Finset.mem_filter.mp ht
  have inc := Finset.mem_powerset.mp sub
  have again : t.image g ∈ closed := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (back.trans inc), nonempty.image g, Finset.image_mono g back⟩
  have onto := Finset.eq_of_subset_of_card_le back (least _ again)
  let p (x : α) := if x ∈ t then g x else x
  have surj : Function.Surjective p := by
    intro y
    by_cases hy : y ∈ t
    · obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp (onto.symm ▸ hy : y ∈ t.image g)
      exact ⟨x, by simp [p, hx, eq]⟩
    · exact ⟨y, by simp [p, hy]⟩
  obtain ⟨a, ha⟩ := nonempty
  refine ⟨Equiv.ofBijective p ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨surj, rfl⟩),
    fun x => ?_, a, ?_⟩
  · change fits x (p x)
    unfold p
    split
    · exact (hg _ (inc ‹_›)).2.1
    · exact self x
  · simpa [p, ha] using (hg a (inc ha)).2.2

theorem covers_iff_rigid (starts : R → Finset E) (goals : Finset E) :
    Covers starts goals ↔ ∃ f, Assignment starts goals f ∧ Rigid starts goals f := by
  classical
  constructor
  · rintro ⟨p, wins⟩
    choose f mem best using fun x : goals => wins x x.property
    refine ⟨f, ⟨?_, mem⟩, ?_⟩
    · intro x y eq
      by_contra ne
      exact (best x y (eq.symm ▸ mem y) (fun h => ne (Subtype.ext h.symm))).asymm
        (best y x (eq ▸ mem x) (fun h => ne (Subtype.ext h)))
    · intro σ fits z
      by_contra ne
      let moved := goals.attach.filter fun x => σ x ≠ x
      obtain ⟨x, hx, least⟩ := moved.exists_min_image (fun x => p x.val)
        ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ne⟩⟩
      have diff := (Finset.mem_filter.mp hx).2
      have next : σ x ∈ moved := Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, fun h => diff (σ.injective h)⟩
      exact (least _ next).not_gt (best x _ (fits x) (fun h => diff (Subtype.ext h)))
  · rintro ⟨f, ⟨_, mem⟩, rigid⟩
    apply (covers_iff _ _).mpr
    intro s sub ne
    by_contra none
    let t := goals.attach.filter fun x => x.val ∈ s
    obtain ⟨a, ha⟩ := ne
    have hit : t.Nonempty := ⟨⟨a, sub ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ha⟩⟩
    have other (x : goals) (hx : x ∈ t) : ∃ y ∈ t, y.val ∈ starts (f x) ∧ y ≠ x := by
      by_contra no
      refine none ⟨x, (Finset.mem_filter.mp hx).2, f x, mem x, ?_⟩
      intro y hy hs
      by_contra diff
      exact no ⟨⟨y, sub hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hs⟩,
        hy, fun eq => diff (congrArg Subtype.val eq)⟩
    obtain ⟨σ, fits, x, diff⟩ :=
      rearrange t hit (fun x y => y.val ∈ starts (f x)) mem other
    exact diff (rigid σ fits x)

/-- Both routes require all three steps. On route i, carrying out the step
named none requires first doing some i. The other step can occur anywhere. -/
def fork (i : Bool) : Route (Option Bool) where
  steps := {some false, some true, none}
  pre x y := x = some i ∧ y = none
  nonempty := ⟨none, by simp⟩
  irrefl := by intro x _; simp; rintro rfl; simp
  trans := by rintro _ _ _ _ _ _ ⟨_, rfl⟩ ⟨h, _⟩; cases h

private theorem fork_starts (i : Bool) : starts (fork i) = {some false, some true} := by
  ext x
  rw [mem_starts]
  cases i <;> rcases x with _ | (_ | _) <;> simp [fork]

/-- Both routes allow either first step. Independent enumerations can show
both steps, while any common priority suppresses one of them everywhere. -/
theorem independent_without_priority :
    Independent fork {some false, some true} ∧
      ¬ Covers (fun i => starts (fork i)) {some false, some true} := by
  constructor
  · rw [independent_iff]
    refine ⟨fun x => x.val.getD false, ?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    · intro x
      simp only [fork_starts]
      exact x.property
  · rintro ⟨p, wins⟩
    obtain ⟨i, _, a⟩ := wins (some false) (by simp)
    obtain ⟨j, _, b⟩ := wins (some true) (by simp)
    exact (a (some true) (by simp [fork_starts]) (by simp)).asymm
      (b (some false) (by simp [fork_starts]) (by simp))
/-- info: 'DeliberationOrder.covers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms covers_iff

/-- info: 'DeliberationOrder.ranked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ranked_iff

/-- info: 'DeliberationOrder.peel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms peel_iff

/-- info: 'DeliberationOrder.peel_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms peel_exists

/-- info: 'DeliberationOrder.Peel.residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Peel.residue

/-- info: 'DeliberationOrder.Peel.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Peel.unique

/-- info: 'DeliberationOrder.Peel.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Peel.complete

/-- info: 'DeliberationOrder.mem_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_starts

/-- info: 'DeliberationOrder.reverse_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reverse_iff

/-- info: 'DeliberationOrder.execution_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms execution_exists

/-- info: 'DeliberationOrder.can_start_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms can_start_iff

/-- info: 'DeliberationOrder.last_in_analysis_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms last_in_analysis_iff

/-- info: 'DeliberationOrder.starts_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms starts_nonempty

/-- info: 'DeliberationOrder.possible_first_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms possible_first_iff

/-- info: 'DeliberationOrder.must_first_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms must_first_iff

/-- info: 'DeliberationOrder.necessary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms necessary_iff

/-- info: 'DeliberationOrder.independent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms independent_iff

/-- info: 'DeliberationOrder.hall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hall_iff

/-- info: 'DeliberationOrder.covers_iff_rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms covers_iff_rigid

/-- info: 'DeliberationOrder.independent_without_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms independent_without_priority

end DeliberationOrder
