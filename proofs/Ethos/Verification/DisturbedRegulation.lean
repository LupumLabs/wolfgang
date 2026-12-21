import Ethos.Verification.Regulation

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.DisturbedRegulation

open Ethos.Verification.Correction (State)
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence
open Ethos.Verification.Regulation

/- RQ13 §12.1, T9. The operational model remains Disturbed and the catalogue
   row remains fixed. Every action below is an actual optional-pull activity;
   no sensing, waiting, termination, fairness, or hidden observation is added. -/

private theorem appliedLean_middle (current : State) (drawn : Option Pull) :
    appliedLean current drawn = .«Μέσον» ↔ current = cancellingLean drawn := by
  cases drawn with
  | none => cases current <;> decide
  | some drawn => cases current <;> cases drawn <;> decide

private theorem realization_middle (row : Triad) (current : State) (drawn : Option Pull) :
    delayed_evidence.realize row current drawn = atState row .«Μέσον» ↔
      appliedLean current drawn = .«Μέσον» :=
  (middle_fiber row current drawn).trans (appliedLean_middle current drawn).symm

/-- This full report contains the completed source output, its declared stage,
    and the pre-action lean. In particular it contains no successor lean. -/
private def oneBackReport (row : Triad) (current : State) (drawn : Option Pull) : Report :=
  ⟨completedOutput row current drawn, .OneBack, current⟩

/-- An extreme lean defeats each known next action. -/
private def avoidingLean : Option Pull → State
  | some .«ΠρὸςἜλλειψιν» => .«Ἔλλειψις»
  | _ => .«Ὑπερβολή»

private theorem avoiding_not_middle (row : Triad) (drawn : Option Pull) :
    delayed_evidence.realize row (avoidingLean drawn) drawn ≠ atState row .«Μέσον» := by
  intro middle
  have cancellation := (middle_fiber row (avoidingLean drawn) drawn).mp middle
  cases drawn with
  | none => cases cancellation
  | some drawn => cases drawn <;> cases cancellation

/-- After a middle output the new lean defeats the already determined next
    pull. Otherwise the zero disturbance supplies a legal continuation. -/
private def nextLean (current : State) (drawn nextDrawn : Option Pull) : State :=
  if appliedLean current drawn = .«Μέσον» then avoidingLean nextDrawn
  else appliedLean current drawn

private theorem next_legal (current : State) (drawn nextDrawn : Option Pull) :
    Evolves .Disturbed current (appliedLean current drawn) (nextLean current drawn nextDrawn) := by
  unfold nextLean
  split
  · rename_i middle
    refine ⟨avoidingLean nextDrawn, ?_⟩
    rw [middle]
    cases avoidingLean nextDrawn <;> rfl
  · refine ⟨.«Μέσον», ?_⟩
    cases appliedLean current drawn <;> rfl

private theorem one_back_step (row : Triad) (source : AugmentedState)
    (drawn nextDrawn : Option Pull) :
    Step .Disturbed row drawn (oneBackReport row source.current drawn) source
      ⟨source.current, nextLean source.current drawn nextDrawn⟩ := by
  exact ⟨rfl, (source_realization row source.current drawn).1,
    ⟨appliedLean source.current drawn, (source_realization row source.current drawn).2,
      next_legal source.current drawn nextDrawn⟩, rfl⟩

private structure Configuration where
  state : AugmentedState
  history : List Event

/-- The next report is computed before the next action is consulted. The
    report and the extended visible history are independent of the
    disturbance that chooses the successor's current lean. -/
private def advance (row : Triad) (policy : RichPolicy) (startup : State)
    (configuration : Configuration) : Configuration :=
  let drawn := policy startup configuration.history
  let report := oneBackReport row configuration.state.current drawn
  let history := configuration.history ++ [(drawn, report)]
  ⟨⟨configuration.state.current,
      nextLean configuration.state.current drawn (policy startup history)⟩, history⟩

/-- One coherent infinite recursion, from every admitted startup current lean.
    No choice of different or conflicting finite witnesses is involved. -/
private def configuration (row : Triad) (policy : RichPolicy) (startup current : State) :
    Nat → Configuration
  | 0 => ⟨⟨startup, current⟩, []⟩
  | n + 1 => advance row policy startup (configuration row policy startup current n)

/-- A constructive adversarial run against any fixed deterministic causal
    policy. Its first current lean is arbitrary, as allowed by initialization. -/
def adversarialRun (row : Triad) (policy : RichPolicy) (startup current : State) :
    Run .Disturbed row policy startup where
  states n := (configuration row policy startup current n).state
  history n := (configuration row policy startup current n).history
  reports n := oneBackReport row (configuration row policy startup current n).state.current
    (policy startup (configuration row policy startup current n).history)
  initial_old := rfl
  initial_history := rfl
  next_history _ := rfl
  step n := one_back_step row (configuration row policy startup current n).state
    (policy startup (configuration row policy startup current n).history)
    (policy startup (advance row policy startup
      (configuration row policy startup current n)).history)

/-- The adversary uses the same initial state at every prefix and only the
    admitted delay-one reporting branch; activity continues at every index. -/
theorem adversarial_initial_and_stage (row : Triad) (policy : RichPolicy)
    (startup current : State) :
    ((adversarialRun row policy startup current).states 0).current = current ∧
      ∀ n, ((adversarialRun row policy startup current).reports n).stage = .OneBack :=
  ⟨rfl, fun _ => rfl⟩

/-- A middle output at round n is followed by a nonmiddle output at round
    n+1. The next pull can depend on the entire action and full-report prefix. -/
theorem middle_followed_by_nonmiddle (row : Triad) (policy : RichPolicy)
    (startup current : State) (n : Nat) :
    GoodAt (adversarialRun row policy startup current) n →
      ¬ GoodAt (adversarialRun row policy startup current) (n + 1) := by
  intro middle nextMiddle
  have appliedMiddle := (good_iff_application _ n).mp middle
  have zero := (realization_middle row _ _).mp appliedMiddle
  have nextApplied := (good_iff_application _ (n + 1)).mp nextMiddle
  change delayed_evidence.realize row
    (nextLean (configuration row policy startup current n).state.current
      (policy startup (configuration row policy startup current n).history)
      (policy startup (advance row policy startup
        (configuration row policy startup current n)).history))
    (policy startup (advance row policy startup
      (configuration row policy startup current n)).history) = atState row .«Μέσον»
    at nextApplied
  change appliedLean (configuration row policy startup current n).state.current
    (policy startup (configuration row policy startup current n).history) = .«Μέσον» at zero
  rw [nextLean, if_pos zero] at nextApplied
  exact avoiding_not_middle row _ nextApplied

/-- In this single infinite admitted run, a nonmiddle completed activity
    occurs at or after every bound. This is stronger than one bad prefix for
    each bound and directly refutes pathwise eventual permanence. -/
theorem infinitely_many_nonmiddle (row : Triad) (policy : RichPolicy)
    (startup current : State) :
    ∀ bound, ∃ n, bound ≤ n ∧ ¬ GoodAt (adversarialRun row policy startup current) n := by
  intro bound
  have decidable : Decidable (GoodAt (adversarialRun row policy startup current) bound) := by
    unfold GoodAt
    infer_instance
  cases decidable with
  | isTrue middle => exact ⟨bound + 1, Nat.le_succ bound,
      middle_followed_by_nonmiddle row policy startup current bound middle⟩
  | isFalse nonmiddle => exact ⟨bound, Nat.le_refl bound, nonmiddle⟩

/-- Every edge of the same infinite witness is accepted by the actual
    extracted transition function, not only by a separate abstract relation. -/
theorem adversarial_transition (row : Triad) (policy : RichPolicy)
    (startup current : State) (n : Nat) :
    delayed_evidence.transition .Disturbed row
      ((adversarialRun row policy startup current).states n)
      ((adversarialRun row policy startup current).states (n + 1))
      (policy startup ((adversarialRun row policy startup current).history n))
      ((adversarialRun row policy startup current).reports n) = ok true := by
  let run := adversarialRun row policy startup current
  obtain ⟨flag, actual, exact⟩ := transition_exact .Disturbed row
    (run.states n) (run.states (n + 1)) (policy startup (run.history n)) (run.reports n)
  have admitted : flag = true := exact.mpr (run.step n)
  simpa only [admitted] using actual

/-- T9 supplies one genuine infinite admitted witness for every policy and
    every admitted initial current lean. Disturbance and delay-one remain
    available on every round, and all completed-output reports are public. -/
theorem disturbed_infinite_witness (row : Triad) (policy : RichPolicy)
    (startup current : State) :
    ∃ run : Run .Disturbed row policy startup,
      (run.states 0).current = current ∧
      (∀ n, (run.reports n).stage = .OneBack) ∧
      (∀ n, GoodAt run n → ¬ GoodAt run (n + 1)) ∧
      ∀ bound, ∃ n, bound ≤ n ∧ ¬ GoodAt run n := by
  refine ⟨adversarialRun row policy startup current, rfl, fun _ => rfl, ?_,
    infinitely_many_nonmiddle row policy startup current⟩
  exact middle_followed_by_nonmiddle row policy startup current

/-- Even with a cutoff chosen separately for each concrete run, no fixed
    deterministic causal policy guarantees eventual permanent middle output.
    The initial current lean can be fixed arbitrarily before quantifying runs. -/
theorem no_policy_guarantees_eventual_middle (row : Triad) (startup current : State) :
    ¬ ∃ policy : RichPolicy,
      ∀ run : Run .Disturbed row policy startup,
        (run.states 0).current = current →
        ∃ cutoff, ∀ n, cutoff ≤ n → GoodAt run n := by
  rintro ⟨policy, guaranteed⟩
  let run := adversarialRun row policy startup current
  obtain ⟨cutoff, permanent⟩ := guaranteed run rfl
  obtain ⟨n, later, bad⟩ := infinitely_many_nonmiddle row policy startup current cutoff
  exact bad (permanent n later)

/-- info: 'Ethos.Verification.DisturbedRegulation.adversarialRun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms adversarialRun

/-- info: 'Ethos.Verification.DisturbedRegulation.adversarial_initial_and_stage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms adversarial_initial_and_stage

/-- info: 'Ethos.Verification.DisturbedRegulation.middle_followed_by_nonmiddle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms middle_followed_by_nonmiddle

/-- info: 'Ethos.Verification.DisturbedRegulation.infinitely_many_nonmiddle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms infinitely_many_nonmiddle

/-- info: 'Ethos.Verification.DisturbedRegulation.adversarial_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adversarial_transition

/-- info: 'Ethos.Verification.DisturbedRegulation.disturbed_infinite_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms disturbed_infinite_witness

/-- info: 'Ethos.Verification.DisturbedRegulation.no_policy_guarantees_eventual_middle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms no_policy_guarantees_eventual_middle

/- RQ19 §7.1. A strengthened counterstrategy: the disturbance avoids the lean
   cancelled by the already fixed next pull at every round, not only after a
   middle output. -/

/-- A disturbed successor of an applied lean that the next pull does not
    cancel. Zero disturbance keeps the applied lean; from an extreme the
    other admitted successor is the middle, and from the middle any lean. -/
private def escapeLean (applied : State) (nextDrawn : Option Pull) : State :=
  if applied = cancellingLean nextDrawn then
    (if applied = .«Μέσον» then avoidingLean nextDrawn else .«Μέσον»)
  else applied

private theorem escape_legal (applied : State) (nextDrawn : Option Pull) :
    ∃ disturbance, CorrectionAdvice.compose applied disturbance =
      ok (escapeLean applied nextDrawn) := by
  rcases nextDrawn with _ | ⟨_ | _⟩ <;> cases applied <;>
    first
    | exact ⟨.«Μέσον», by decide⟩
    | exact ⟨.«Ὑπερβολή», by decide⟩
    | exact ⟨.«Ἔλλειψις», by decide⟩

private theorem escape_avoids (applied : State) (nextDrawn : Option Pull) :
    escapeLean applied nextDrawn ≠ cancellingLean nextDrawn := by
  rcases nextDrawn with _ | ⟨_ | _⟩ <;> cases applied <;> decide

private theorem escape_step (row : Triad) (source : AugmentedState)
    (drawn nextDrawn : Option Pull) :
    Step .Disturbed row drawn (oneBackReport row source.current drawn) source
      ⟨source.current, escapeLean (appliedLean source.current drawn) nextDrawn⟩ :=
  ⟨rfl, (source_realization row source.current drawn).1,
    ⟨appliedLean source.current drawn, (source_realization row source.current drawn).2,
      escape_legal _ _⟩, rfl⟩

/-- As `advance`, but the successor escapes the next pull on every round. -/
private def escapeAdvance (row : Triad) (policy : RichPolicy) (startup : State)
    (configuration : Configuration) : Configuration :=
  let drawn := policy startup configuration.history
  let report := oneBackReport row configuration.state.current drawn
  let history := configuration.history ++ [(drawn, report)]
  ⟨⟨configuration.state.current,
      escapeLean (appliedLean configuration.state.current drawn) (policy startup history)⟩,
    history⟩

private def escapeConfiguration (row : Triad) (policy : RichPolicy) (startup current : State) :
    Nat → Configuration
  | 0 => ⟨⟨startup, current⟩, []⟩
  | n + 1 => escapeAdvance row policy startup (escapeConfiguration row policy startup current n)

/-- One admitted Disturbed run against a fixed policy whose disturbance
    avoids the next pull's cancelled lean on every round. -/
def escapingRun (row : Triad) (policy : RichPolicy) (startup current : State) :
    Run .Disturbed row policy startup where
  states n := (escapeConfiguration row policy startup current n).state
  history n := (escapeConfiguration row policy startup current n).history
  reports n := oneBackReport row (escapeConfiguration row policy startup current n).state.current
    (policy startup (escapeConfiguration row policy startup current n).history)
  initial_old := rfl
  initial_history := rfl
  next_history _ := rfl
  step n := escape_step row (escapeConfiguration row policy startup current n).state
    (policy startup (escapeConfiguration row policy startup current n).history)
    (policy startup (escapeAdvance row policy startup
      (escapeConfiguration row policy startup current n)).history)

private theorem escaping_current (row : Triad) (policy : RichPolicy) (startup current : State)
    (n : Nat) :
    ((escapingRun row policy startup current).states (n + 1)).current =
      escapeLean (appliedLean ((escapingRun row policy startup current).states n).current
        (policy startup ((escapingRun row policy startup current).history n)))
        (policy startup ((escapingRun row policy startup current).history (n + 1))) :=
  rfl

/-- RQ19 §7.1: for every policy, startup and initial lean one admitted
    Disturbed run with OneBack reports has a nonmiddle output at every round
    after the first. Not proved: anything for a loss, queue or pipeline
    variant, or under a disturbance budget or a post-disturbance sensor. -/
theorem disturbed_every_round_after_first (row : Triad) (policy : RichPolicy)
    (startup current : State) :
    ∃ run : Run .Disturbed row policy startup,
      (run.states 0).current = current ∧
      (∀ n, (run.reports n).stage = .OneBack) ∧
      ∀ n, 1 ≤ n → ¬ GoodAt run n := by
  refine ⟨escapingRun row policy startup current, rfl, fun _ => rfl, ?_⟩
  intro n later middle
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have applied := (middle_fiber row _ _).mp ((good_iff_application _ (n + 1)).mp middle)
  rw [escaping_current] at applied
  exact escape_avoids _ _ applied

/-- The new witness yields the conclusion of `disturbed_infinite_witness`. -/
theorem disturbed_every_round_implies_infinite (row : Triad) (policy : RichPolicy)
    (startup current : State) :
    ∃ run : Run .Disturbed row policy startup,
      (run.states 0).current = current ∧
      (∀ n, (run.reports n).stage = .OneBack) ∧
      (∀ n, GoodAt run n → ¬ GoodAt run (n + 1)) ∧
      ∀ bound, ∃ n, bound ≤ n ∧ ¬ GoodAt run n := by
  obtain ⟨run, initial, stages, bad⟩ := disturbed_every_round_after_first row policy startup current
  exact ⟨run, initial, stages, fun n _ => bad (n + 1) (by omega),
    fun bound => ⟨bound + 1, by omega, bad (bound + 1) (by omega)⟩⟩

/-- info: 'Ethos.Verification.DisturbedRegulation.escapingRun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms escapingRun

/-- info: 'Ethos.Verification.DisturbedRegulation.disturbed_every_round_after_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms disturbed_every_round_after_first

/-- info: 'Ethos.Verification.DisturbedRegulation.disturbed_every_round_implies_infinite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms disturbed_every_round_implies_infinite

end Ethos.Verification.DisturbedRegulation
