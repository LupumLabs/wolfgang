import Readings.Funs

/-!
# The attainable alternatives to a poetic defense

The impossible depiction under discussion has served its supplied poetic end.
Poetics 25 asks whether a treatment according to the craft could have served
that end at least as well (Ποιητ. 25 1460b22-29). Technical correctness and
comparative effect are supplied judgments about each alternative. The model
tests this specific defense over the supplied range of attainable alternatives.
-/

namespace Ethos.Verification.SceneDefense

variable {α : Type*}

structure Evidence (α : Type*) where
  confirmed : α → Prop
  possible : α → Prop
  confirmed_possible : ∀ x, confirmed x → possible x
  technicallyCorrect : α → Prop
  atLeastAsEffective : α → Prop

def Completion (e : Evidence α) (actual : α → Prop) : Prop :=
  (∀ x, e.confirmed x → actual x) ∧ (∀ x, actual x → e.possible x)

def Defeats (e : Evidence α) (actual : α → Prop) : Prop :=
  ∃ x, actual x ∧ e.technicallyCorrect x ∧ e.atLeastAsEffective x

def SurvivesEvery (e : Evidence α) : Prop :=
  ∀ actual, Completion e actual → ¬ Defeats e actual

def FailsEvery (e : Evidence α) : Prop :=
  ∀ actual, Completion e actual → Defeats e actual

def RemainsOpen (e : Evidence α) : Prop :=
  (∃ actual, Completion e actual ∧ ¬ Defeats e actual) ∧
  (∃ actual, Completion e actual ∧ Defeats e actual)

private theorem lower_completion (e : Evidence α) : Completion e e.confirmed :=
  ⟨fun _ h => h, e.confirmed_possible⟩

private theorem upper_completion (e : Evidence α) : Completion e e.possible :=
  ⟨e.confirmed_possible, fun _ h => h⟩

private theorem defeats_mono (e : Evidence α) {a b : α → Prop} (sub : ∀ x, a x → b x) :
    Defeats e a → Defeats e b := fun ⟨x, hx, correct, effective⟩ =>
  ⟨x, sub x hx, correct, effective⟩

theorem survives_iff (e : Evidence α) :
    SurvivesEvery e ↔ ¬ Defeats e e.possible :=
  ⟨fun h => h _ (upper_completion e), fun h _ c d => h (defeats_mono e c.2 d)⟩

theorem fails_iff (e : Evidence α) :
    FailsEvery e ↔ Defeats e e.confirmed :=
  ⟨fun h => h _ (lower_completion e), fun h _ c => defeats_mono e c.1 h⟩

/-- If every completion defeats the defense, one technically correct,
sufficiently effective alternative witnesses failure in all of them. -/
theorem fails_iff_common_witness (e : Evidence α) :
    FailsEvery e ↔ ∃ x, e.technicallyCorrect x ∧ e.atLeastAsEffective x ∧
      ∀ actual, Completion e actual → actual x := by
  constructor
  · intro h
    obtain ⟨x, hc, correct, effective⟩ := (fails_iff e).1 h
    exact ⟨x, correct, effective, fun _ c => c.1 x hc⟩
  · rintro ⟨x, correct, effective, always⟩ actual c
    exact ⟨x, always actual c, correct, effective⟩

/-- In the open case the confirmed set and the possible set themselves
supply admissible completions with opposite verdicts. -/
theorem open_iff (e : Evidence α) :
    RemainsOpen e ↔ ¬ Defeats e e.confirmed ∧ Defeats e e.possible := by
  constructor
  · rintro ⟨⟨_, ca, ha⟩, ⟨_, cb, hb⟩⟩
    exact ⟨fun d => ha (defeats_mono e ca.1 d), defeats_mono e cb.2 hb⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨e.confirmed, lower_completion e, h₁⟩, ⟨e.possible, upper_completion e, h₂⟩⟩

/-- A single unconfirmed alternative suffices to separate two completions.
The smaller completion contains exactly the confirmed alternatives. -/
theorem open_single_addition (e : Evidence α) (h : RemainsOpen e) :
    ∃ x, e.possible x ∧ ¬ e.confirmed x ∧ e.technicallyCorrect x ∧ e.atLeastAsEffective x ∧
      Completion e e.confirmed ∧ ¬ Defeats e e.confirmed ∧
      Completion e (fun y => e.confirmed y ∨ y = x) ∧ Defeats e (fun y => e.confirmed y ∨ y = x) := by
  obtain ⟨noneConfirmed, x, possible, correct, effective⟩ := (open_iff e).1 h
  have unconfirmed : ¬ e.confirmed x := fun hc => noneConfirmed ⟨x, hc, correct, effective⟩
  refine ⟨x, possible, unconfirmed, correct, effective, lower_completion e, noneConfirmed,
    ⟨fun _ hc => Or.inl hc, ?_⟩, x, Or.inr rfl, correct, effective⟩
  rintro y (hc | rfl)
  · exact e.confirmed_possible y hc
  · exact possible

theorem defense_partition (e : Evidence α) :
    (SurvivesEvery e ∧ ¬ RemainsOpen e ∧ ¬ FailsEvery e) ∨
    (RemainsOpen e ∧ ¬ SurvivesEvery e ∧ ¬ FailsEvery e) ∨
    (FailsEvery e ∧ ¬ SurvivesEvery e ∧ ¬ RemainsOpen e) := by
  rw [survives_iff, open_iff, fails_iff]
  have sub := defeats_mono e e.confirmed_possible
  by_cases hc : Defeats e e.confirmed <;> by_cases hp : Defeats e e.possible <;> simp_all

/-! ## The extracted three-alternative fixture -/

open Aeneas Aeneas.Std Result readings

inductive Slot where
  | first | second | third

def atSlot (a : SceneAlternatives) : Slot → SceneAlternative
  | .first => a.first
  | .second => a.second
  | .third => a.third

def supplied (a : SceneAlternatives) : Evidence Slot where
  confirmed i := (atSlot a i).attainability = .Confirmed
  possible i := (atSlot a i).attainability ≠ .Excluded
  confirmed_possible _ h := by rw [h]; intro impossible; cases impossible
  technicallyCorrect i := (atSlot a i).technically_correct = true
  atLeastAsEffective i := (atSlot a i).at_least_as_effective = true

def ConfirmedDefeater (a : SceneAlternative) : Prop :=
  a.attainability = .Confirmed ∧ a.technically_correct = true ∧ a.at_least_as_effective = true

def PossibleDefeater (a : SceneAlternative) : Prop :=
  a.attainability ≠ .Excluded ∧ a.technically_correct = true ∧ a.at_least_as_effective = true

theorem scene_alternative_defense_exact (a : SceneAlternative) :
    ∃ d, scene_alternative_defense a = ok d ∧
      (d = .Fails ↔ ConfirmedDefeater a) ∧ (d ≠ .Survives ↔ PossibleDefeater a) := by
  rcases a with ⟨availability, correct, effective⟩
  cases availability <;> cases correct <;> cases effective <;>
    simp [scene_alternative_defense, ConfirmedDefeater, PossibleDefeater]

/-- Merging accumulates the existence of each kind of counterexample.
A confirmed counterexample already counts as a possible one. -/
theorem merge_scene_defenses_exact (l r : readings.SceneDefense) :
    ∃ d, merge_scene_defenses l r = ok d ∧
      (d = .Fails ↔ l = .Fails ∨ r = .Fails) ∧ (d ≠ .Survives ↔ l ≠ .Survives ∨ r ≠ .Survives) := by
  cases l <;> cases r <;> simp [merge_scene_defenses]

private theorem slot_exists (p : Slot → Prop) :
    (∃ i, p i) ↔ p .first ∨ p .second ∨ p .third := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | first => exact Or.inl hi
    | second => exact Or.inr (Or.inl hi)
    | third => exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨.first, h⟩
    · exact ⟨.second, h⟩
    · exact ⟨.third, h⟩

private theorem confirmed_slots (a : SceneAlternatives) :
    Defeats (supplied a) (supplied a).confirmed ↔
      ConfirmedDefeater a.first ∨ ConfirmedDefeater a.second ∨ ConfirmedDefeater a.third :=
  slot_exists _

private theorem possible_slots (a : SceneAlternatives) :
    Defeats (supplied a) (supplied a).possible ↔
      PossibleDefeater a.first ∨ PossibleDefeater a.second ∨ PossibleDefeater a.third :=
  slot_exists _

theorem scene_defense_exact (a : SceneAlternatives) :
    ∃ d, scene_defense a = ok d ∧ (d = .Fails ↔ Defeats (supplied a) (supplied a).confirmed) ∧
      (d ≠ .Survives ↔ Defeats (supplied a) (supplied a).possible) := by
  obtain ⟨d₁, h₁, c₁, p₁⟩ := scene_alternative_defense_exact a.first
  obtain ⟨d₂, h₂, c₂, p₂⟩ := scene_alternative_defense_exact a.second
  obtain ⟨d₃, h₃, c₃, p₃⟩ := scene_alternative_defense_exact a.third
  obtain ⟨d₁₂, h₁₂, c₁₂, p₁₂⟩ := merge_scene_defenses_exact d₁ d₂
  obtain ⟨d, h, c, p⟩ := merge_scene_defenses_exact d₁₂ d₃
  refine ⟨d, ?_, ?_, ?_⟩
  · simp only [scene_defense, h₁, h₂, h₃, h₁₂, h, bind_tc_ok]
  · rw [c, c₁₂, c₁, c₂, c₃, confirmed_slots, or_assoc]
  · rw [p, p₁₂, p₁, p₂, p₃, possible_slots, or_assoc]

theorem scene_defense_survives_iff (a : SceneAlternatives) :
    scene_defense a = ok .Survives ↔ SurvivesEvery (supplied a) := by
  obtain ⟨d, run, _, possible⟩ := scene_defense_exact a
  rw [run, Result.ok.injEq, survives_iff, ← possible]
  cases d <;> simp

theorem scene_defense_fails_iff (a : SceneAlternatives) :
    scene_defense a = ok .Fails ↔ FailsEvery (supplied a) := by
  obtain ⟨d, run, confirmed, _⟩ := scene_defense_exact a
  rw [run, Result.ok.injEq, fails_iff]
  exact confirmed

theorem scene_defense_open_iff (a : SceneAlternatives) :
    scene_defense a = ok .Open ↔ RemainsOpen (supplied a) := by
  obtain ⟨d, run, confirmed, possible⟩ := scene_defense_exact a
  rw [run, Result.ok.injEq, open_iff, ← confirmed, ← possible]
  cases d <;> simp

/-- An actual open verdict admits a pair of completions differing in just
one slot, whose supplied judgments and attainability tag identify the counterexample. -/
theorem scene_open_single_slot {a : SceneAlternatives} (h : scene_defense a = ok .Open) :
    ∃ i, (atSlot a i).attainability = .PossibleOnly ∧
      (atSlot a i).technically_correct = true ∧ (atSlot a i).at_least_as_effective = true ∧
      ¬ Defeats (supplied a) (supplied a).confirmed ∧
      Completion (supplied a) (fun j => (supplied a).confirmed j ∨ j = i) ∧
      Defeats (supplied a) (fun j => (supplied a).confirmed j ∨ j = i) := by
  obtain ⟨i, hp, hc, correct, effective, _, safe, completion, defeats⟩ :=
    open_single_addition _ ((scene_defense_open_iff a).1 h)
  refine ⟨i, ?_, correct, effective, safe, completion, defeats⟩
  change (atSlot a i).attainability ≠ .Excluded at hp
  change (atSlot a i).attainability ≠ .Confirmed at hc
  cases tag : (atSlot a i).attainability <;> simp_all

/-- info: 'Ethos.Verification.SceneDefense.survives_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms survives_iff

/-- info: 'Ethos.Verification.SceneDefense.fails_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms fails_iff

/-- info: 'Ethos.Verification.SceneDefense.fails_iff_common_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms fails_iff_common_witness

/-- info: 'Ethos.Verification.SceneDefense.open_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms open_iff

/-- info: 'Ethos.Verification.SceneDefense.open_single_addition' does not depend on any axioms -/
#guard_msgs in
#print axioms open_single_addition

/-- info: 'Ethos.Verification.SceneDefense.defense_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defense_partition

/-- info: 'Ethos.Verification.SceneDefense.scene_alternative_defense_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms scene_alternative_defense_exact

/-- info: 'Ethos.Verification.SceneDefense.merge_scene_defenses_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms merge_scene_defenses_exact

/-- info: 'Ethos.Verification.SceneDefense.scene_defense_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scene_defense_exact

/-- info: 'Ethos.Verification.SceneDefense.scene_defense_survives_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scene_defense_survives_iff

/-- info: 'Ethos.Verification.SceneDefense.scene_defense_fails_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scene_defense_fails_iff

/-- info: 'Ethos.Verification.SceneDefense.scene_defense_open_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scene_defense_open_iff

/-- info: 'Ethos.Verification.SceneDefense.scene_open_single_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scene_open_single_slot

end Ethos.Verification.SceneDefense
