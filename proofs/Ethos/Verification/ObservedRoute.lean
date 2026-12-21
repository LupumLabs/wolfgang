import Ethos.Verification.DeliberationOrder
import Ethos.Verification.OrderExtensions

/-!
An observer sees a finite route to a supplied end (Γ.3 1112b15-25), some
prerequisites and some reports about which actions fell on which side of
each observation. Marker vertices are observations, never actions.
-/

namespace ObservedRoute

open Relation DeliberationOrder OrderExtensions

set_option autoImplicit false

variable {E I : Type*} [Fintype E] [Nonempty E] {g : E → E → Prop} {B A : I → Set E}

/-- Restrict strict reachability to actions, retaining paths through markers. -/
def route (dag : Acyclic (Step g B A)) : Route E where
  steps := Finset.univ
  pre x y := TransGen (Step g B A) (.inl x) (.inl y)
  nonempty := Finset.univ_nonempty
  irrefl _ _ := dag _
  trans _ _ _ _ _ _ := TransGen.trans

/-- All starts admitted by the restricted route occur in actual common chronologies. -/
theorem starts_iff (dag : Acyclic (Step g B A)) (x : E) :
    x ∈ starts (route dag) ↔
      ∃ lin, Common (ReflTransGen g) B A lin ∧ ∀ y, lin x y := by
  obtain ⟨base, joint⟩ := (acyclic_iff g B A).mp dag
  rw [mem_starts, and_iff_right (show x ∈ (route dag).steps from Finset.mem_univ x)]
  constructor
  · intro first
    have clear : Consistent (Consequence (ReflTransGen g) B A) {x} {y | y ≠ x} := by
      intro y hy z hz path
      have equal : z = x := hz
      subst z
      rcases reflTransGen_iff_eq_or_transGen.mp ((path_iff g B A y x).mpr path) with eq | strict
      · exact hy (Sum.inl.inj eq.symm)
      · exact first ⟨y, Finset.mem_univ _, strict⟩
    obtain ⟨lin, ext, fits⟩ := (compatible_iff (consequence_order base.partialOrder joint) _ _).mpr clear
    refine ⟨lin, (common_extension_iff base.partialOrder joint _).mpr ext, fun y => ?_⟩
    by_cases same : y = x
    · exact same ▸ ext.1.refl y
    · exact (ext.1.total x y).resolve_right (fits y same x rfl)
  · rintro ⟨lin, common, first⟩ ⟨y, _, earlier⟩
    have yx := (common_forced_iff dag y x).mpr (TransGen.to_reflTransGen earlier) lin common
    obtain rfl := common.1.1.antisymm y x yx (first y)
    exact dag _ earlier

/-- A source is removed only by a cut that actually requires something before it. -/
theorem source_iff (dag : Acyclic (Step g B A)) (x : E) :
    x ∈ starts (route dag) ↔
    (¬ ∃ y, g y x) ∧ ¬ ∃ i, (B i).Nonempty ∧ x ∈ A i := by
  rw [mem_starts, and_iff_right (show x ∈ (route dag).steps from Finset.mem_univ x)]
  constructor
  · intro first
    constructor
    · rintro ⟨y, edge⟩
      exact first ⟨y, Finset.mem_univ _, TransGen.single (.report edge)⟩
    · rintro ⟨i, ⟨y, hy⟩, hx⟩
      exact first ⟨y, Finset.mem_univ _, TransGen.tail (.single (.before hy)) (.after hx)⟩
  · rintro ⟨source, clean⟩ ⟨y, _, earlier⟩
    change TransGen (Step g B A) (.inl y) (.inl x) at earlier
    obtain ⟨_, path, edge⟩ := TransGen.tail'_iff.mp earlier
    cases edge with
    | report edge => exact source ⟨_, edge⟩
    | @after i _ hx =>
      rcases reflTransGen_iff_eq_or_transGen.mp path with eq | strict
      · cases eq
      obtain ⟨_, _, enter⟩ := TransGen.tail'_iff.mp strict
      cases enter with
      | before hy => exact clean ⟨i, ⟨_, hy⟩, hx⟩

theorem discovery_iff (dag : Acyclic (Step g B A)) (x : E) :
    (∃ xs, Analysis (route dag) (xs ++ [x])) ↔
      ∃ lin, Common (ReflTransGen g) B A lin ∧ ∀ y, lin x y :=
  (last_in_analysis_iff (route dag) x).trans (starts_iff dag x)

/-- info: 'ObservedRoute.starts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms starts_iff

/-- info: 'ObservedRoute.source_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms source_iff

/-- info: 'ObservedRoute.discovery_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms discovery_iff

end ObservedRoute
