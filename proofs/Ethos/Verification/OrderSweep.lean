import Readings.Funs
import Mathlib.Logic.Relation

/-!
An observation occupies one of 64 independent bits. An edge copies a
source bit to its target. The list can have duplicates, but an incoming
edge must never come after an outgoing edge at the same vertex.
-/

namespace Ethos.Verification.OrderSweep

open Aeneas Aeneas.Std Result readings Relation

set_option autoImplicit false

variable {E : Type}

def On (m : U64) (i : Fin 64) : Prop := m.bv.getLsbD i.val = true

def Edge (es : List (E × E)) (x y : E) : Prop := (x, y) ∈ es

def Scheduled (es : List (E × E)) : Prop :=
  es.Pairwise fun earlier later => earlier.1 ≠ later.2

section

variable [DecidableEq E]

def pass (s : E → U64) (e : E × E) : Result (E → U64) := do
  let w ← propagate_order (s e.2) (s e.1)
  ok (Function.update s e.2 w)

private def push (s : E → U64) (e : E × E) : E → U64 :=
  Function.update s e.2 (s e.2 ||| s e.1)

private theorem run (es : List (E × E)) (s : E → U64) :
    es.foldlM pass s = ok (es.foldl push s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have step : pass s e = ok (push s e) := rfl
    rw [List.foldlM_cons, step]
    exact ih (push s e)

private theorem effect (e : E × E) (s : E → U64) (i : Fin 64) (x : E) :
    On (push s e x) i ↔ On (s x) i ∨ x = e.2 ∧ On (s e.1) i := by
  by_cases same : x = e.2
  · subst x
    simp [push, On]
  · simp [push, same]

private theorem persists (es : List (E × E)) (s : E → U64) {i : Fin 64} {x : E}
    (hit : On (s x) i) : On (es.foldl push s x) i := by
  induction es generalizing s with
  | nil => exact hit
  | cons e es ih => exact ih _ ((effect e s i x).mpr (.inl hit))

private theorem fixed (es : List (E × E)) (s : E → U64) (x : E)
    (untouched : ∀ e ∈ es, x ≠ e.2) : es.foldl push s x = s x := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (fun f h => untouched f (by simp [h]))]
    exact Function.update_of_ne (untouched e (by simp)) _ _

private theorem closed {es : List (E × E)} (order : Scheduled es) (s : E → U64)
    {i : Fin 64} {x y : E} (edge : Edge es x y) (hit : On (es.foldl push s x) i) :
    On (es.foldl push s y) i := by
  induction es generalizing s with
  | nil => cases edge
  | cons e es ih =>
    obtain ⟨early, tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp edge with he | later
    · subst e
      rw [List.foldl_cons, fixed _ _ x early] at hit
      apply persists es (push s (x,y))
      rw [effect] at hit ⊢
      exact .inr ⟨rfl, hit.elim id And.right⟩
    · exact ih tail _ later hit

private theorem justified (es : List (E × E)) (s : E → U64) {i : Fin 64} {y : E}
    (hit : On (es.foldl push s y) i) :
    ∃ x, On (s x) i ∧ ReflTransGen (Edge es) x y := by
  induction es generalizing s with
  | nil => exact ⟨y, hit, .refl⟩
  | cons e es ih =>
    obtain ⟨x, start, path⟩ := ih (push s e) hit
    have lift : ReflTransGen (Edge (e :: es)) x y :=
      path.mono (fun _ _ h => List.mem_cons_of_mem _ h)
    rcases (effect _ _ _ _).mp start with seed | ⟨same, seed⟩
    · exact ⟨x, seed, lift⟩
    · subst x
      exact ⟨e.1, seed, lift.head (by simp [Edge])⟩

/-- A single scheduled sweep computes the full reflexive transitive closure of each seed. -/
theorem exact_sweep {es : List (E × E)} (order : Scheduled es) (s : E → U64) :
    ∃ out, es.foldlM pass s = ok out ∧
      ∀ i y, On (out y) i ↔ ∃ x, On (s x) i ∧ ReflTransGen (Edge es) x y := by
  refine ⟨_, run es s, fun i y => ⟨justified es s, ?_⟩⟩
  rintro ⟨x, start, path⟩
  induction path with
  | refl => exact persists es s start
  | tail _ edge ih => exact closed order s edge ih

end

def conflicts (before after : E → U64) (all : List E) : Result U64 :=
  all.foldlM (fun prior x => cut_conflicts prior (before x) (after x)) 0#u64

private theorem accumulate (b a : E → U64) (xs : List E) (start : U64) :
    ∃ out, xs.foldlM (fun p x => cut_conflicts p (b x) (a x)) start = ok out ∧
      ∀ i, On out i ↔ On start i ∨ ∃ e ∈ xs, On (b e) i ∧ On (a e) i := by
  induction xs generalizing start with
  | nil => exact ⟨start, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨out, eq, law⟩ := ih (start ||| (b x &&& a x))
    refine ⟨out, eq, fun i => ?_⟩
    rw [law]
    simp [On, or_assoc]

theorem conflict_exact (b a : E → U64) (xs : List E) (every : ∀ x, x ∈ xs) :
    ∃ out, conflicts b a xs = ok out ∧
      ∀ i, On out i ↔ ∃ x, On (b x) i ∧ On (a x) i := by
  obtain ⟨out, run, spec⟩ := accumulate b a xs 0#u64
  refine ⟨out, run, fun i => ?_⟩
  simp [spec, every, show ¬ On 0#u64 i by simp [On]]

/-- info: 'Ethos.Verification.OrderSweep.exact_sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exact_sweep

/-- info: 'Ethos.Verification.OrderSweep.conflict_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conflict_exact

end Ethos.Verification.OrderSweep
