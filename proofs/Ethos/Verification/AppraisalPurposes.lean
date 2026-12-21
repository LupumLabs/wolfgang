import Ethos.Verification.AppraisalBounds

/-!
IX.1 1164a15-20 distinguishes what each party sought. We ask a separate
question about missing labels. Each positive observation must fit under
some purpose. Each purpose has an independent history of the same length.
Negative observations rule out a pair under every purpose.
-/

namespace HiddenPurposes

open AppraisalCut

set_option autoImplicit false

variable {U V I : Type*}

def Cover (P : Type*) (no : U → Set V) (n : Nat) (u : I → U) (v : I → V) : Prop :=
  ∃ family : P → U → Set V,
    (∀ p, Completion (fun _ => ∅) no (family p) n) ∧
    ∀ i, ∃ p, v i ∈ family p (u i)

def Colorable (P : Type*) (no : U → Set V) (n : Nat) (u : I → U) (v : I → V) : Prop :=
  ∃ color : I → P, ∀ p (s : Finset I), s.card ≤ n → (∀ i ∈ s, color i = p) →
    ∃ R, Completion (fun _ => ∅) no R n ∧ ∀ i ∈ s, v i ∈ R (u i)

/-- The conflict sets have size at most n even when the observation type is infinite. -/
theorem cover_iff_coloring (P : Type*) (no : U → Set V) (n : Nat) (u : I → U) (v : I → V) :
    Cover P no n u v ↔ Colorable P no n u v := by
  classical
  constructor
  · rintro ⟨family, ok, covers⟩
    choose color hits using covers
    refine ⟨color, fun p s _ same => ⟨family p, ok p, ?_⟩⟩
    intro i hi
    rw [← same i hi]
    exact hits i
  · rintro ⟨color, small⟩
    have each (p : P) : ∃ R, Completion (fun _ => ∅) no R n ∧
        ∀ i : {i // color i = p}, v i.val ∈ R (u i.val) := by
      apply (undated_iff _ _ _ (fun i : {i // color i = p} => u i.val)
        (fun i => v i.val)).mpr
      intro s size
      obtain ⟨R, ok, hits⟩ := small p (s.image Subtype.val) (Finset.card_image_le.trans size)
        (by
          rintro i hi
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
          exact x.property)
      exact ⟨R, ok, fun i hi => hits i.val (Finset.mem_image_of_mem _ hi)⟩
    choose family how using each
    exact ⟨family, fun p => (how p).1, fun i => ⟨color i, (how _).2 ⟨i, rfl⟩⟩⟩

/-- At most one report per purpose collapses to a single history. -/
theorem one_history (P : Type*) [Nonempty P] (no : U → Set V) (n : Nat) (short : n ≤ 1)
    (u : I → U) (v : I → V) :
    Cover P no n u v ↔ ∃ R, Completion (fun _ => ∅) no R n ∧ ∀ i, v i ∈ R (u i) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  constructor
  · rintro ⟨family, model, hits⟩
    apply (undated_iff _ _ _ u v).mpr
    intro s size
    by_cases some : s.Nonempty
    · obtain ⟨i, hi⟩ := some
      obtain ⟨q, hit⟩ := hits i
      refine ⟨family q, model q, ?_⟩
      intro j hj
      rwa [Finset.card_le_one.mp (size.trans short) j hj i hi]
    · exact ⟨family p, model p, fun i h => (some ⟨i, h⟩).elim⟩
  · rintro ⟨R, ok, hits⟩
    exact ⟨fun _ => R, fun _ => ok, fun i => ⟨p, hits i⟩⟩

/-- A family of independent histories can encode arbitrary graph coloring, already
at two reports. Require the diagonal pairs and forbid both orientations of each edge. -/
theorem graph_instance (P : Type*) (adj : I → I → Prop) (symm : ∀ i j, adj i j → adj j i)
    (n : Nat) (room : 2 ≤ n) :
    Cover P (fun i => {j | adj i j}) n id id ↔
      ∃ color : I → P, ∀ i j, adj i j → color i ≠ color j := by
  classical
  constructor
  · rintro ⟨family, ok, covers⟩
    choose color hits using covers
    refine ⟨color, ?_⟩
    intro i j edge same
    obtain ⟨level, fit, cells⟩ := (completion_levels_iff _ _ _ _).mp (ok (color i))
    have left := (cells i i).mp (hits i)
    have right := (cells j j).mp (by
      rw [same]
      exact hits j)
    have ij := fit.forbidden (u := i) (v := j) edge
    have ji := fit.forbidden (u := j) (v := i) (symm i j edge)
    omega
  · rintro ⟨color, proper⟩
    let a (p : P) (i) := if color i = p then 1 else 0
    let b (p : P) (i) := if color i = p then 1 else 2
    let family (p : P) (i) := {j | b p j ≤ a p i}
    refine ⟨family, ?_, fun i => ⟨color i, by simp [family, a, b]⟩⟩
    intro p
    refine (completion_levels_iff _ _ _ _).mpr ⟨Sum.elim (a p) (b p), ⟨?_, ?_, ?_⟩, fun _ _ => Iff.rfl⟩
    · intro x
      cases x <;> simp [a, b] <;> split <;> omega
    · intro i j hit
      exact hit.elim
    · intro i j edge
      change a p i < b p j
      have h := proper i j edge
      unfold a b
      split_ifs <;> grind

/-- info: 'HiddenPurposes.cover_iff_coloring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cover_iff_coloring

/-- info: 'HiddenPurposes.one_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_history

/-- info: 'HiddenPurposes.graph_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms graph_instance

end HiddenPurposes
