import Readings.Funs
import Ethos.Verification.DeliberationOrder

/-!
The observer folds over the supplied viable routes, retaining occurrence,
omission and rival first actions. A second fold looks for the only
remaining start on a route. Step names are opaque 32-bit labels.
-/

namespace Ethos.Verification.DeliberationReadings

open Aeneas Aeneas.Std Result readings DeliberationOrder

set_option autoImplicit false

variable {E R : Type}

def Occurs (routes : R → Route E) (x : E) : Prop :=
  ∃ i xs, Execution (routes i) xs ∧ x ∈ xs

private theorem occurs_iff (routes : R → Route E) (x : E) :
    Occurs routes x ↔ ∃ i, x ∈ (routes i).steps := by
  constructor
  · rintro ⟨i, xs, exec, member⟩
    exact ⟨i, (exec.2.1 x).mp member⟩
  · rintro ⟨i, member⟩
    obtain ⟨xs, exec⟩ := execution_exists (routes i)
    exact ⟨i, xs, exec, (exec.2.1 x).mpr member⟩

/-- Each cell records what has a witness in the visited rows. -/
def Records (routes : R → Route E) (x : E) (rows : List R) (s : RouteSummary) : Prop :=
  (s.present = true ↔ ∃ i ∈ rows, x ∈ (routes i).steps) ∧
  (s.omitted = true ↔ ∃ i ∈ rows, x ∉ (routes i).steps) ∧
  (s.starts = true ↔ ∃ i ∈ rows, x ∈ starts (routes i)) ∧
  (s.rival = true ↔ ∃ i ∈ rows, ∃ y ∈ starts (routes i), y ≠ x)

open Classical in
noncomputable def includeRow (routes : R → Route E) (x : E) (s : RouteSummary) (i : R) :
    Result RouteSummary :=
  include_route s (decide (x ∈ (routes i).steps)) (decide (x ∈ starts (routes i)))
    (decide (∃ y ∈ starts (routes i), y ≠ x))

private theorem fold_records (routes : R → Route E) (x : E) (rows : List R) :
    ∃ s, rows.foldlM (includeRow routes x) ⟨false, false, false, false⟩ = ok s ∧
      Records routes x rows s := by
  classical
  induction rows using List.reverseRecOn with
  | nil => exact ⟨_, rfl, by simp [Records]⟩
  | append_singleton rows i ih =>
    obtain ⟨s, run, hp, ho, hs, hr⟩ := ih
    rw [List.foldlM_append, run]
    simp only [bind_tc_ok, List.foldlM_cons, includeRow, include_route, List.foldlM_nil]
    refine ⟨_, rfl, ?_⟩
    simp [Records, hp, ho, hs, hr, or_and_right, exists_or]

def ExactRole (routes : R → Route E) (x : E) (role : StepRole) : Prop :=
  match role with
  | .NoRoute => IsEmpty R
  | .Absent => Nonempty R ∧ ¬ Occurs routes x
  | .OptionalLater => Occurs routes x ∧ ¬ Necessary routes x ∧ ¬ PossibleFirst routes x
  | .OptionalCanStart => Occurs routes x ∧ ¬ Necessary routes x ∧ PossibleFirst routes x
  | .NecessaryLater => Necessary routes x ∧ ¬ PossibleFirst routes x
  | .NecessaryCanStart => Necessary routes x ∧ PossibleFirst routes x ∧ ¬ MustFirst routes x
  | .NecessaryFirst => Necessary routes x ∧ MustFirst routes x

/-- Empty evidence never makes a step necessary. Route repetitions and order are immaterial. -/
theorem role_exact (routes : R → Route E) (x : E) (rows : List R) (all : ∀ i, i ∈ rows) :
    ∃ s role, rows.foldlM (includeRow routes x) ⟨false, false, false, false⟩ = ok s ∧
      assess_step s = ok role ∧ ExactRole routes x role := by
  classical
  obtain ⟨s, run, hp, ho, hs, hr⟩ := fold_records routes x rows
  simp only [all, true_and] at hp ho hs hr
  have inhabited : Nonempty R ↔ s.present = true ∨ s.omitted = true := by
    rw [hp, ho]
    exact ⟨fun ⟨i⟩ => (Classical.em (x ∈ (routes i).steps)).imp (fun h => ⟨i, h⟩)
      (fun h => ⟨i, h⟩), fun h => h.elim (fun ⟨i, _⟩ => ⟨i⟩) (fun ⟨i, _⟩ => ⟨i⟩)⟩
  have necessary : Necessary routes x ↔ Nonempty R ∧ ¬s.omitted = true := by
    simp [necessary_iff, ho]
  refine ⟨s, ?_⟩
  simp only [assess_step, ExactRole, run, true_and, necessary, ← not_nonempty_iff, inhabited,
    occurs_iff, possible_first_iff, must_first_iff, ← hp, ← hs, ← hr]
  split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> grind

def collect (active : Finset U32) (xs : List U32) : Result Starters :=
  xs.foldlM (fun prior x => include_starter prior x (decide (x ∈ active))) .None

private def Represents (offered : U32 → Prop) (s : Starters) : Prop :=
  match s with
  | .None => ∀ x, ¬ offered x
  | .Sole x => offered x ∧ ∀ y, offered y → y = x
  | .Several => ∃ x y, offered x ∧ offered y ∧ x ≠ y

private theorem grow {offered : U32 → Prop} {s : Starters} (h : Represents offered s)
    (x : U32) (active : Bool) :
    ∃ t, include_starter s x active = ok t ∧
      Represents (fun y => offered y ∨ y = x ∧ active = true) t := by
  cases active with
  | false => exact ⟨s, rfl, by simpa using h⟩
  | true =>
    cases s with
    | None => exact ⟨.Sole x, rfl, ⟨.inr ⟨rfl,rfl⟩, fun y hit =>
        hit.elim (fun bad => (h y bad).elim) And.left⟩⟩
    | Sole z =>
      by_cases same : x = z
      · subst z
        exact ⟨.Sole x, by simp [include_starter],
          ⟨.inl h.1, fun y hit => hit.elim (h.2 y) And.left⟩⟩
      · exact ⟨.Several, by simp [include_starter, same],
          ⟨x, z, .inr ⟨rfl, rfl⟩, .inl h.1, same⟩⟩
    | Several =>
      obtain ⟨a, b, ha, hb, ne⟩ := h
      exact ⟨.Several, rfl, ⟨a, b, .inl ha, .inl hb, ne⟩⟩

/-- Repeated mentions of one step do not manufacture a rival. -/
theorem sole_iff (active : Finset U32) (xs : List U32) (x : U32) :
    collect active xs = ok (.Sole x) ↔
      x ∈ active ∧ x ∈ xs ∧ ∀ y ∈ xs, y ∈ active → y = x := by
  have spec : ∃ s, collect active xs = ok s ∧ Represents (fun y => y ∈ xs ∧ y ∈ active) s := by
    induction xs using List.reverseRecOn with
    | nil => exact ⟨.None, rfl, by simp [Represents]⟩
    | append_singleton xs y ih =>
      obtain ⟨s, run, h⟩ := ih
      obtain ⟨t, next, ht⟩ := grow h y (decide (y ∈ active))
      refine ⟨t, ?_, ?_⟩
      · unfold collect at *
        rw [List.foldlM_append, run]
        simpa [List.foldlM_cons] using next
      · have eq : (fun z => z ∈ xs ++ [y] ∧ z ∈ active) =
            (fun z => (z ∈ xs ∧ z ∈ active) ∨ z = y ∧ decide (y ∈ active) = true) := by
          funext z
          simp only [List.mem_append, List.mem_singleton, decide_eq_true_eq]
          grind
        rw [eq]
        exact ht
  obtain ⟨s, run, h⟩ := spec
  rw [run]
  cases s <;> simp only [Represents] at h <;> simp <;> grind

/-- A maximal sequence of deletions, each justified by the extracted scan of one row. -/
inductive Replay (rows : R → List U32) : Finset U32 → Finset U32 → Prop where
  | stop {s} (blocked : ∀ i x, collect s (rows i) ≠ ok (.Sole x)) : Replay rows s s
  | step {s t x i} (uniqueHit : collect s (rows i) = ok (.Sole x))
      (rest : Replay rows (s.erase x) t) : Replay rows s t

variable {rows : R → List U32} {s t : Finset U32}

theorem replay_iff : Replay rows s t ↔ Peel (fun i => (rows i).toFinset) s t := by
  constructor
  · intro run
    induction run with
    | stop blocked =>
      apply Peel.stop
      rintro x active ⟨i, member, sole⟩
      exact blocked i x ((sole_iff _ _ _).mpr ⟨active, List.mem_toFinset.mp member,
        fun y hy => sole y (List.mem_toFinset.mpr hy)⟩)
    | @step s t x i uniqueHit _ ih =>
      obtain ⟨active, member, sole⟩ := (sole_iff _ _ _).mp uniqueHit
      exact .step active ⟨i, List.mem_toFinset.mpr member,
        fun y hy => sole y (List.mem_toFinset.mp hy)⟩ ih
  · intro run
    induction run with
    | stop stalled =>
      apply Replay.stop
      intro i x uniqueHit
      obtain ⟨active, member, sole⟩ := (sole_iff _ _ _).mp uniqueHit
      exact stalled x active ⟨i, List.mem_toFinset.mpr member,
        fun y hy => sole y (List.mem_toFinset.mp hy)⟩
    | step active priv _ ih =>
      obtain ⟨i, member, sole⟩ := priv
      exact .step (i := i) ((sole_iff _ _ _).mpr ⟨active, List.mem_toFinset.mp member,
        fun y hy => sole y (List.mem_toFinset.mpr hy)⟩) ih

/-- The answer and the stalled set are independent of the order of removals. -/
theorem replay_exact (run : Replay rows s t) :
    (Covers (fun i => (rows i).toFinset) s ↔ t = ∅) ∧
      ∀ u, Replay rows s u → t = u :=
  ⟨(replay_iff.mp run).complete, fun _ other => (replay_iff.mp run).unique (replay_iff.mp other)⟩

/-- info: 'Ethos.Verification.DeliberationReadings.role_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms role_exact

/-- info: 'Ethos.Verification.DeliberationReadings.sole_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sole_iff

/-- info: 'Ethos.Verification.DeliberationReadings.replay_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_iff

/-- info: 'Ethos.Verification.DeliberationReadings.replay_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_exact

end Ethos.Verification.DeliberationReadings
