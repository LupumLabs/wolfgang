import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation

/-!
Two witnesses retain the action and route occurrences separately. Even equal
labels may identify different occurrences. Assume a compatible pairing has
been supplied. It names each route by its current owner, so a directed step
x to y means that x could take y's route according to the incidence data.

We first leave out one action and one route, then ask whether they may be
paired. No order on either witness's occurrences is needed.
-/

set_option autoImplicit false

namespace TestimonyExchange

open Relation

variable {A R I A' R' : Type*} {ok : A → R → Prop} {ref : A ≃ R}

def Fits (ok : A → R → Prop) (p : A ≃ R) : Prop :=
  ∀ a, ok a (p a)

/-- The strongly connected components of the directed steps. -/
def SameBlock (ok : A → R → Prop) (ref : A ≃ R) (a b : A) : Prop :=
  ReflTransGen (fun x y => ok x (ref y)) a b ∧
  ReflTransGen (fun x y => ok x (ref y)) b a

theorem sameBlock_equivalence (ok : A → R → Prop) (ref : A ≃ R) :
    Equivalence (SameBlock ok ref) where
  refl _ := ⟨.refl, .refl⟩
  symm h := ⟨h.2, h.1⟩
  trans h k := ⟨h.1.trans k.1, k.2.trans h.2⟩

/-- Renumbering the two lists independently preserves every possibility
test on a complete pairing. The predicate may also test for a counterexample
to a proposed forced association. No reference pairing is needed. -/
theorem reindex_iff (ok : A → R → Prop) (e : A' ≃ A) (f : R' ≃ R)
    (test : (A' ≃ R') → Prop) :
    (∃ q : A' ≃ R', Fits (fun a r => ok (e a) (f r)) q ∧ test q) ↔
      ∃ p : A ≃ R, Fits ok p ∧ test ((e.trans p).trans f.symm) := by
  constructor
  · rintro ⟨q, fits, yes⟩
    refine ⟨(e.symm.trans q).trans f, ?_, ?_⟩
    · intro a
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using fits (e.symm a)
    · have back : (e.trans ((e.symm.trans q).trans f)).trans f.symm = q := by
        ext a
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact back.symm ▸ yes
  · rintro ⟨p, fits, yes⟩
    refine ⟨(e.trans p).trans f.symm, ?_, yes⟩
    intro a
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using fits (e a)

/-- Both occurrence types can be changed independently when computing
the blocks as well. -/
theorem reindex_block_iff (ok : A → R → Prop) (ref : A ≃ R)
    (e : A' ≃ A) (f : R' ≃ R) (a b : A') :
    SameBlock (fun x r => ok (e x) (f r)) ((e.trans ref).trans f.symm) a b ↔
    SameBlock ok ref (e a) (e b) := by
  have path (u v : A') :
      ReflTransGen (fun x y => ok (e x) (ref (e y))) u v ↔
      ReflTransGen (fun x y => ok x (ref y)) (e u) (e v) := by
    constructor
    · exact fun h => h.lift e (fun _ _ edge => edge)
    · intro h
      have moved : ReflTransGen (fun x y => ok (e x) (ref (e y)))
          (e.symm (e u)) (e.symm (e v)) := by
        apply h.lift e.symm
        intro x y edge
        simpa only [Equiv.apply_symm_apply] using edge
      simpa only [Equiv.symm_apply_apply] using moved
  simpa only [SameBlock, Equiv.trans_apply, Equiv.apply_symm_apply] using
    and_congr (path a b) (path b a)

-- For every endpoint visited so far, store a rotation fixing all unvisited
-- owners. Revisiting an endpoint can then reuse its earlier rotation.
private theorem rotations (h : Fits ok ref) {a b : A}
    (path : ReflTransGen (fun x y => ok x (ref y)) b a) :
    ∃ s : Set A, a ∈ s ∧ ∀ y ∈ s, ∃ p : A ≃ R, p y = ref b ∧
      (∀ x, x ≠ y → ok x (p x)) ∧ ∀ x ∉ s, p x = ref x := by
  classical
  induction path with
  | refl =>
    refine ⟨{b}, rfl, ?_⟩
    rintro y (rfl : y = b)
    exact ⟨ref, rfl, fun x _ => h x, fun _ _ => rfl⟩
  | @tail u v _ edge ih =>
    obtain ⟨s, hu, old⟩ := ih
    refine ⟨insert v s, Set.mem_insert v s, ?_⟩
    intro y hy
    by_cases seen : y ∈ s
    · obtain ⟨p, hp, fits, fixes⟩ := old y seen
      exact ⟨p, hp, fits, fun x hx => fixes x (fun hxs => hx (Set.mem_insert_of_mem v hxs))⟩
    have eq := (Set.mem_insert_iff.mp hy).resolve_right seen
    subst y
    obtain ⟨p, hp, fits, fixes⟩ := old u hu
    refine ⟨(Equiv.swap u v).trans p, ?_, ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_right, hp]
    · intro x hx
      by_cases xu : x = u
      · subst x
        rw [Equiv.trans_apply, Equiv.swap_apply_left, fixes v seen]
        exact edge
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne xu hx]
      exact fits x xu
    · intro x hx
      have xv : x ≠ v := fun e => hx (Set.mem_insert_iff.mpr (.inl e))
      have hxs : x ∉ s := fun hs => hx (Set.mem_insert_of_mem v hs)
      have xu : x ≠ u := fun e => hxs (e.symm ▸ hu)
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne xu xv, fixes x hxs]

variable [Finite A]

/-- Remove action a and route ref b. A bijection on the remainder is encoded
by putting the removed pair back without testing its compatibility. -/
theorem leave_out_iff (h : Fits ok ref) (a b : A) :
    (∃ p : A ≃ R, p a = ref b ∧ ∀ x, x ≠ a → ok x (p x)) ↔
      ReflTransGen (fun x y => ok x (ref y)) b a := by
  constructor
  · rintro ⟨p, pair, fits⟩
    -- If a is unreachable, the reassignment sends the reachable owners
    -- into themselves. Finiteness forces it to cover b, whose preimage is a.
    by_contra missing
    let S := { x : A // ReflTransGen (fun u v => ok u (ref v)) b x }
    let f : S → S := fun x => ⟨ref.symm (p x), x.property.tail (by
      rw [ref.apply_symm_apply]
      exact fits x (fun e => missing (e ▸ x.property)))⟩
    have inj : Function.Injective f := by
      intro x y e
      exact Subtype.ext (p.injective (ref.symm.injective (congrArg Subtype.val e)))
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj ⟨b, .refl⟩
    have pre : p x = ref b := ref.symm_apply_eq.mp (congrArg Subtype.val hx)
    have eq : x.val = a := p.injective (pre.trans pair.symm)
    exact missing (eq ▸ x.property)
  · intro path
    obtain ⟨_, ha, all⟩ := rotations h path
    obtain ⟨p, hp, fits, _⟩ := all a ha
    exact ⟨p, hp, fits⟩

/-- A compatible edge occurs in some pairing exactly when it closes a
return path. The empty path includes the reference pair itself. -/
theorem possible_iff (h : Fits ok ref) (a b : A) :
    (∃ p : A ≃ R, Fits ok p ∧ p a = ref b) ↔
      ok a (ref b) ∧ ReflTransGen (fun x y => ok x (ref y)) b a := by
  rw [← leave_out_iff h]
  constructor
  · rintro ⟨p, fits, hp⟩
    exact ⟨hp ▸ fits a, p, hp, fun x _ => fits x⟩
  · rintro ⟨edge, p, hp, fits⟩
    refine ⟨p, ?_, hp⟩
    intro x
    by_cases e : x = a
    · rw [e, hp]
      exact edge
    exact fits x e

private theorem owner_block (h : Fits ok ref) {p : A ≃ R} (hp : Fits ok p) (a : A) :
    SameBlock ok ref a (ref.symm (p a)) := by
  obtain ⟨edge, back⟩ := (possible_iff h a (ref.symm (p a))).mp
    ⟨p, hp, (ref.apply_symm_apply _).symm⟩
  exact ⟨.single edge, back⟩

/-- A property of one action's route is certain exactly when it holds
for all compatible routes owned within that action's block. -/
theorem certain_iff (h : Fits ok ref) (a : A) (test : R → Prop) :
    (∀ p : A ≃ R, Fits ok p → test (p a)) ↔
      ∀ b, SameBlock ok ref a b → ok a (ref b) → test (ref b) := by
  constructor
  · intro certain b block edge
    obtain ⟨p, hp, eq⟩ := (possible_iff h a b).mpr ⟨edge, block.2⟩
    exact eq ▸ certain p hp
  · intro good p hp
    have localTest := good _ (owner_block h hp a)
    rw [ref.apply_symm_apply] at localTest
    exact localTest (hp a)

private theorem transfer (h : Fits ok ref) {p : A ≃ R} (hp : Fits ok p) {a b : A}
    (path : ReflTransGen (fun x y => ok x (ref y)) a b) :
    ReflTransGen (fun x y => ok x (p y)) a b := by
  induction path with
  | refl => exact .refl
  | @tail u v _ edge ih =>
    have step : ok u (p (p.symm (ref v))) := by
      rw [p.apply_symm_apply]
      exact edge
    exact (ih.tail step).trans (owner_block hp h v).2

/-- Changing the reference preserves even one-way reachability. -/
theorem reach_iff (h : Fits ok ref) {p : A ≃ R} (hp : Fits ok p) (a b : A) :
    ReflTransGen (fun x y => ok x (ref y)) a b ↔
    ReflTransGen (fun x y => ok x (p y)) a b :=
  ⟨transfer h hp, transfer hp h⟩

theorem sameBlock_iff (h : Fits ok ref) {p : A ≃ R} (hp : Fits ok p) (a b : A) :
    SameBlock ok ref a b ↔ SameBlock ok p a b :=
  and_congr (reach_iff h hp a b) (reach_iff h hp b a)

-- Every edge on a closed walk belongs to some pairing. The witnesses for
-- the different edges need not be the same pairing.
private theorem constant_iff (h : Fits ok ref) (part : A → I) :
    (∀ p : A ≃ R, Fits ok p → ∀ a, part a = part (ref.symm (p a))) ↔
      ∀ a b, SameBlock ok ref a b → part a = part b := by
  constructor
  · rintro keep a b ⟨path, back⟩
    induction path with
    | refl => rfl
    | @tail u v path edge ih =>
      obtain ⟨p, hp, eq⟩ := (possible_iff h u v).mpr ⟨edge, back.trans path⟩
      apply (ih (back.head edge)).trans
      simpa only [eq, Equiv.symm_apply_apply] using keep p hp u
  · exact fun same _ hp a => same a _ (owner_block h hp a)

/-- The route label assigned to each action is determined exactly when
the reference labels are constant on each block. -/
theorem determined_iff (h : Fits ok ref) (label : R → I) :
    (∀ p : A ≃ R, Fits ok p → ∀ a, label (p a) = label (ref a)) ↔
      ∀ a b, SameBlock ok ref a b → label (ref a) = label (ref b) := by
  rw [← constant_iff h (fun a => label (ref a))]
  simp only [Equiv.apply_symm_apply, eq_comm]

/-- An individual reference association survives every admissible pairing
exactly in a singleton block. -/
theorem forced_iff (h : Fits ok ref) (a : A) :
    (∀ p : A ≃ R, Fits ok p → p a = ref a) ↔ ∀ b, SameBlock ok ref a b → b = a := by
  constructor
  · intro forced b block
    have keep : ∀ p : A ≃ R, Fits ok p → ∀ x, (p x = ref a) = (ref x = ref a) := by
      intro p hp x
      rw [← forced p hp, p.injective.eq_iff, forced p hp, ref.injective.eq_iff]
    have eq := (determined_iff h (fun r => r = ref a)).mp keep a b block
    exact ref.injective (eq.mp rfl)
  · intro single p hp
    exact ref.symm_apply_eq.mp (single _ (owner_block h hp a))

/-- The blocks are the finest partition allowing independent choices.
Each part can select a different complete witness and use it on all its
own actions. Splitting a block permits a choice that repeats a route. -/
theorem independent_iff (h : Fits ok ref) (part : A → I) :
    (∀ p : I → A ≃ R, (∀ i, Fits ok (p i)) →
      ∃ q : A ≃ R, Fits ok q ∧ ∀ a, q a = p (part a) a) ↔
    ∀ a b, SameBlock ok ref a b → part a = part b := by
  classical
  rw [← constant_iff h part]
  constructor
  · intro mix p hp a
    let b := ref.symm (p a)
    change part a = part b
    by_contra diff
    let choices := fun i => if i = part a then p else ref
    have fits : ∀ i, Fits ok (choices i) := by
      intro i
      unfold choices
      split
      · exact hp
      · exact h
    obtain ⟨q, _, selected⟩ := mix choices fits
    have eq : a = b := by
      apply q.injective
      rw [selected a, selected b]
      simp only [choices, if_pos rfl, if_neg (Ne.symm diff)]
      exact (ref.apply_symm_apply _).symm
    exact diff (congrArg part eq)
  · intro keep p hp
    let q : A ≃ R :=
      { toFun := fun a => p (part a) a
        invFun := fun r => (p (part (ref.symm r))).symm r
        left_inv := by
          intro a
          dsimp only
          rw [← keep _ (hp (part a)) a, Equiv.symm_apply_apply]
        right_inv := by
          intro r
          let i := part (ref.symm r)
          have eq := keep _ (hp i) ((p i).symm r)
          rw [Equiv.apply_symm_apply] at eq
          change p (part ((p i).symm r)) ((p i).symm r) = r
          rw [eq]
          exact (p i).apply_symm_apply r }
    exact ⟨q, fun a => hp (part a) a, fun _ => rfl⟩

/-- Additional requirements on the pairs can be met jointly iff, for
each block, one witness meets all the requirements of that block. -/
theorem joint_iff (h : Fits ok ref) (test : A → R → Prop) :
    (∃ p : A ≃ R, Fits ok p ∧ Fits test p) ↔
      ∀ a, ∃ p : A ≃ R, Fits ok p ∧ ∀ x, SameBlock ok ref a x → test x (p x) := by
  constructor
  · rintro ⟨p, fits, yes⟩ a
    exact ⟨p, fits, fun x _ => yes x⟩
  · intro perBlock
    let s : Setoid A := ⟨_, sameBlock_equivalence ok ref⟩
    let part : A → Quotient s := Quotient.mk s
    have each : ∀ i : Quotient s, ∃ p : A ≃ R, Fits ok p ∧
        ∀ x, part x = i → test x (p x) := by
      intro i
      refine Quotient.inductionOn i ?_
      intro a
      obtain ⟨p, hp, yes⟩ := perBlock a
      exact ⟨p, hp, fun x eq => yes x (Quotient.exact eq.symm)⟩
    choose p hp yes using each
    have same : ∀ a b, SameBlock ok ref a b → part a = part b :=
      fun _ _ block => Quotient.sound block
    obtain ⟨q, hq, selected⟩ := (independent_iff h part).mpr same p hp
    refine ⟨q, hq, ?_⟩
    intro x
    rw [selected x]
    exact yes (part x) x rfl

/-- info: 'TestimonyExchange.sameBlock_equivalence' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms sameBlock_equivalence

/-- info: 'TestimonyExchange.reindex_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reindex_iff

/-- info: 'TestimonyExchange.reindex_block_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms reindex_block_iff

/-- info: 'TestimonyExchange.leave_out_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leave_out_iff

/-- info: 'TestimonyExchange.possible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms possible_iff

/-- info: 'TestimonyExchange.certain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certain_iff

/-- info: 'TestimonyExchange.reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_iff

/-- info: 'TestimonyExchange.sameBlock_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sameBlock_iff

/-- info: 'TestimonyExchange.determined_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms determined_iff

/-- info: 'TestimonyExchange.forced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forced_iff

/-- info: 'TestimonyExchange.independent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms independent_iff

/-- info: 'TestimonyExchange.joint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_iff

end TestimonyExchange
