import Readings.Funs
import Ethos.Verification.AdaptiveIdentification
import Mathlib.Tactic.FinCases

/-!
The Rust experiment supplies two probes on three possible initial states
(Β.2 1104a30-35).
The observed bit selects which candidates continue with their updated states.
On a fresh specimen only the response at the initial state is used.
-/

namespace Ethos.Verification.AdaptiveReadings

open Aeneas Aeneas.Std Result readings AdaptiveIdentification

private def index : ProbeState → Fin 3
  | .A => 0
  | .B => 1
  | .C => 2

private def named (x : Fin 3) : ProbeState :=
  if x = 0 then .A else if x = 1 then .B else .C

private theorem named_index (x : ProbeState) : named (index x) = x := by
  cases x <;> rfl

private theorem index_named (x : Fin 3) : index (named x) = x := by
  fin_cases x <;> rfl

private def read (p : TrainingProbe) : ProbeState → ProbeResult
  | .A => p.a
  | .B => p.b
  | .C => p.c

private def pick (m : ProbeModel) (probe : Bool) : TrainingProbe :=
  if probe then m.second else m.first

def output (m : ProbeModel) (probe : Bool) (x : Fin 3) : Bool :=
  (read (pick m probe) (named x)).answer

def step (m : ProbeModel) (probe : Bool) (x : Fin 3) : Fin 3 :=
  index (read (pick m probe) (named x)).next

private def mark (known : PairWins) : ProbeState → ProbeState → Bool
  | .A, .B | .B, .A => known.ab
  | .A, .C | .C, .A => known.ac
  | .B, .C | .C, .B => known.bc
  | _, _ => false

private theorem mark_swap (known : PairWins) (x y : ProbeState) :
    mark known x y = mark known y x := by
  cases x <;> cases y <;> rfl

private theorem mark_self (known : PairWins) (x : ProbeState) : mark known x x = false := by
  cases x <;> rfl

private theorem response_at_readback (probe : TrainingProbe) (s : ProbeState) :
    response_at probe s = ok (read probe s) := by
  cases s <;> rfl

private theorem pair_wins_readback (known : PairWins) (x y : ProbeState) :
    pair_wins known x y = ok (mark known x y) := by
  cases x <;> cases y <;> rfl

private def viaProbe (probe : TrainingProbe) (known : PairWins) (x y : ProbeState) : Bool :=
  ((read probe x).answer != (read probe y).answer) ||
    mark known (read probe x).next (read probe y).next

private theorem via_swap (probe : TrainingProbe) (known : PairWins) (x y : ProbeState) :
    viaProbe probe known x y = viaProbe probe known y x := by
  unfold viaProbe
  rw [mark_swap known (read probe x).next (read probe y).next, bne_comm]

private theorem via_self (probe : TrainingProbe) (known : PairWins) (x : ProbeState) :
    viaProbe probe known x x = false := by
  simp [viaProbe, mark_self]

private theorem pair_probe_readback (probe : TrainingProbe) (known : PairWins) (x y : ProbeState) :
    probe_resolves_pair probe known x y = ok (viaProbe probe known x y) := by
  simp only [probe_resolves_pair, response_at_readback, pair_wins_readback, bind_tc_ok]
  rfl

private def viaEither (m : ProbeModel) (known : PairWins) (x y : ProbeState) : Bool :=
  viaProbe m.first known x y || viaProbe m.second known x y

private def advance (m : ProbeModel) (known : PairWins) : PairWins :=
  ⟨viaEither m known .A .B, viaEither m known .A .C, viaEither m known .B .C⟩

private theorem advance_readback (m : ProbeModel) (known : PairWins) :
    advance_pair_wins m known = ok (advance m known) := by
  simp only [advance_pair_wins, pair_probe_readback, bind_tc_ok]
  rfl

private theorem mark_advance (m : ProbeModel) (known : PairWins) (x y : ProbeState) :
    mark (advance m known) x y = viaEither m known x y := by
  have swap (x y : ProbeState) : viaEither m known x y = viaEither m known y x := by
    unfold viaEither
    rw [via_swap m.first known x y, via_swap m.second known x y]
  have same (x : ProbeState) : viaEither m known x x = false := by
    simp [viaEither, via_self]
  cases x <;> cases y <;> first
  | rfl
  | exact (same _).symm
  | exact swap ..

private def Records (m : ProbeModel) (depth : Nat) (known : PairWins) : Prop :=
  ∀ x y, mark known x y = true ↔ PairWithin (output m) (step m) depth (index x) (index y)

private def empty : PairWins := ⟨false, false, false⟩

private theorem empty_records (m : ProbeModel) : Records m 0 empty := by
  intro x y
  cases x <;> cases y <;> simp [mark, empty, PairWithin]

/-- The extracted pair table advances the decision criterion by one test. -/
private theorem advance_records (m : ProbeModel) (depth : Nat) (prior : PairWins)
    (holds : Records m depth prior) : Records m (depth + 1) (advance m prior) := by
  unfold Records at holds
  intro x y
  simp only [mark_advance, viaEither, viaProbe, Bool.or_eq_true, bne_iff_ne, holds, PairWithin]
  simp [Bool.exists_bool, output, step, pick, named_index]

private def split (p : TrainingProbe) : Bool :=
  (p.a.answer != p.b.answer) || (p.a.answer != p.c.answer)

private def opens (p : TrainingProbe) (wins : PairWins) : Bool :=
  split p && viaProbe p wins .A .B && viaProbe p wins .A .C && viaProbe p wins .B .C

private theorem three_probe_readback (p : TrainingProbe) (wins : PairWins) :
    probe_resolves_three p wins = ok (opens p wins) := by
  simp only [probe_resolves_three, pair_probe_readback, bind_tc_ok]
  rfl

private theorem all_pairs {R : Fin 3 → Fin 3 → Prop} (symmetric : ∀ x y, R x y ↔ R y x) :
    (R 0 1 ∧ R 0 2 ∧ R 1 2) ↔ ∀ x y, x ≠ y → R x y := by
  constructor
  · rintro ⟨ab, ac, bc⟩ x y distinct
    fin_cases x <;> fin_cases y <;>
      first | exact (distinct rfl).elim | exact ab | exact ac | exact bc
            | exact (symmetric 0 1).mp ab
            | exact (symmetric 0 2).mp ac
            | exact (symmetric 1 2).mp bc
  · intro each
    exact ⟨each 0 1 (by decide), each 0 2 (by decide), each 1 2 (by decide)⟩

private theorem differing_bits (o : Fin 3 → Bool) :
    (o 0 ≠ o 1 ∨ o 0 ≠ o 2) ↔ ∃ x y, o x ≠ o y := by
  constructor
  · rintro (ab | ac)
    · exact ⟨0, 1, ab⟩
    · exact ⟨0, 2, ac⟩
  · rintro ⟨x, y, separated⟩
    by_contra h
    have ab : o 0 = o 1 := not_ne_iff.mp (not_or.mp h).1
    have ac : o 0 = o 2 := not_ne_iff.mp (not_or.mp h).2
    have same (i : Fin 3) : o i = o 0 := by
      fin_cases i
      · rfl
      · exact ab.symm
      · exact ac.symm
    exact separated ((same x).trans (same y).symm)

private theorem via_same_output (m : ProbeModel) (wins : PairWins)
    (holds : Records m 2 wins) (probe : Bool) (x y : ProbeState) :
    viaProbe (pick m probe) wins x y = true ↔
      (output m probe (index x) = output m probe (index y) →
        PairWithin (output m) (step m) 2 (step m probe (index x)) (step m probe (index y))) := by
  unfold Records at holds
  simp only [viaProbe, Bool.or_eq_true, bne_iff_ne, holds, output, step, named_index]
  tauto

private theorem opening_iff (m : ProbeModel) (wins : PairWins) (holds : Records m 2 wins)
    (p : Bool) :
    opens (pick m p) wins = true ↔
      (∃ x y, output m p x ≠ output m p y) ∧
        ∀ x y, x ≠ y → output m p x = output m p y →
          PairWithin (output m) (step m) 2 (step m p x) (step m p y) := by
  have symmetric (x y : Fin 3) :
      (output m p x = output m p y →
        PairWithin (output m) (step m) 2 (step m p x) (step m p y)) ↔
      (output m p y = output m p x →
        PairWithin (output m) (step m) 2 (step m p y) (step m p x)) := by
    have hxy := via_same_output m wins holds p (named x) (named y)
    have hyx := via_same_output m wins holds p (named y) (named x)
    simp only [index_named] at hxy hyx
    rw [← hxy, ← hyx, via_swap (pick m p) wins (named x) (named y)]
  have splits : split (pick m p) = true ↔
      output m p 0 ≠ output m p 1 ∨ output m p 0 ≠ output m p 2 := by
    simp only [split, Bool.or_eq_true, bne_iff_ne]
    rfl
  rw [← all_pairs symmetric, ← differing_bits]
  simp only [opens, Bool.and_eq_true, splits, via_same_output m wins holds p, and_assoc]
  rfl

private def allMarked (wins : PairWins) : Bool :=
  wins.ab && wins.ac && wins.bc

private theorem fresh_readback (m : ProbeModel) (wins : PairWins) (holds : Records m 1 wins) :
    allMarked wins = true ↔
      ∀ x y, x ≠ y → ∃ p : Bool, output m p x ≠ output m p y := by
  have symmetric (x y : Fin 3) :
      (∃ p : Bool, output m p x ≠ output m p y) ↔
        ∃ p : Bool, output m p y ≠ output m p x :=
    ⟨fun ⟨p, h⟩ => ⟨p, h.symm⟩, fun ⟨p, h⟩ => ⟨p, h.symm⟩⟩
  have pair (x y : ProbeState) : mark wins x y = true ↔
      ∃ p, output m p (index x) ≠ output m p (index y) := by
    rw [holds x y]
    simp [PairWithin]
  have ab : wins.ab = true ↔ ∃ p, output m p 0 ≠ output m p 1 := pair .A .B
  have ac : wins.ac = true ↔ ∃ p, output m p 0 ≠ output m p 2 := pair .A .C
  have bc : wins.bc = true ↔ ∃ p, output m p 1 ≠ output m p 2 := pair .B .C
  rw [← all_pairs symmetric]
  simp only [allMarked, Bool.and_eq_true, ab, ac, bc, and_assoc]

/-- For every supplied table the two extracted flags are the exact fresh and single-subject tests. -/
theorem probe_assessment_exact (m : ProbeModel) :
    ∃ result, assess_probes m = ok result ∧
      (result.fresh_identifies = true ↔ FullPlan (output m) (fun _ x => x)) ∧
      (result.single_identifies = true ↔ FullPlan (output m) (step m)) := by
  let once := advance m empty
  let twice := advance m once
  have h1 : Records m 1 once := advance_records m 0 empty (empty_records m)
  have h2 : Records m 2 twice := advance_records m 1 once h1
  refine ⟨⟨allMarked once, opens m.first twice || opens m.second twice⟩, ?_, ?_, ?_⟩
  · simp only [assess_probes, advance_readback, three_probe_readback, bind_tc_ok]
    rfl
  · rw [fresh_identifiable_iff (output m) (Or.inl inferInstance)]
    exact fresh_readback m once h1
  · rw [three_identifiable_iff, ThreeCriterion, Bool.exists_bool, Bool.or_eq_true]
    change (opens (pick m false) twice = true ∨ opens (pick m true) twice = true) ↔ _
    rw [opening_iff m twice h2 false, opening_iff m twice h2 true]

private def resetControl : ProbeModel :=
  ⟨⟨⟨true, .C⟩, ⟨false, .C⟩, ⟨false, .C⟩⟩,
   ⟨⟨false, .C⟩, ⟨true, .C⟩, ⟨false, .C⟩⟩⟩

example : assess_probes resetControl = ok ⟨true, false⟩ := rfl

private def sharpControl : ProbeModel :=
  ⟨⟨⟨false, .C⟩, ⟨true, .A⟩, ⟨false, .A⟩⟩,
   ⟨⟨false, .B⟩, ⟨false, .A⟩, ⟨false, .A⟩⟩⟩

example : assess_probes sharpControl = ok ⟨false, true⟩ := rfl

/-- info: 'Ethos.Verification.AdaptiveReadings.probe_assessment_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms probe_assessment_exact

end Ethos.Verification.AdaptiveReadings
