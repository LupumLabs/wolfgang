import Ethos.Verification.Regulation

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.PairRegulation

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence
open Ethos.Verification.Regulation

/- RQ19 §6.2, the unknown Frozen/Assimilation pair. The pair is `KnownLaw`
   read as an unknown member: one fixed law per run, never named to the
   policy. Immediate actuation, no channel, no loss; every output is public. -/

/-- The lean a public output displays. The fallback is unreachable, since the
    catalogue position is total. -/
def outputLean (output : Spectrum) : State :=
  match position output with
  | ok lean => lean
  | _ => .«Μέσον»

/-- The public leans of a history, in order. Pulls, stages and sampled leans
    are dropped. -/
def publicLeans (events : List Event) : List State :=
  events.map fun event => outputLean event.2.output

/-- The diagnostic pull a(c) of RQ19 §8.1: toward excess from deficiency,
    otherwise toward deficiency. It always moves the lean. -/
def diagnostic : State → Option Pull
  | .«Ἔλλειψις» => some .«ΠρὸςὙπερβολήν»
  | _ => some .«ΠρὸςἜλλειψιν»

/-- Apply zero, then a(c), then zero. A third output equal to the first names
    Frozen, which is cancelled forever; otherwise Assimilation, whose current
    lean is the last output, which is cancelled. -/
def pairRule (outputs : List State) : Option Pull :=
  match outputs with
  | [] => none
  | [first] => diagnostic first
  | [_, _] => none
  | first :: _ :: third :: _ =>
    if third = first then cancellingPull first
    else cancellingPull (outputs.getLast?.getD .«Μέσον»)

/-- One policy for both laws and every row. It ignores the startup sample. -/
def pairPolicy : RichPolicy := fun _ events => pairRule (publicLeans events)

/-- The policy is a function of the public outputs alone: equal output
    sequences give equal pulls, whatever the startups, pulls or reports. -/
theorem pair_policy_reads_outputs (leftStartup rightStartup : State)
    (left right : List Event) (same : publicLeans left = publicLeans right) :
    pairPolicy leftStartup left = pairPolicy rightStartup right := by
  simp only [pairPolicy, same]

private theorem applied_none (lean : State) : appliedLean lean none = lean := by
  cases lean <;> rfl

private theorem cancel_pull (lean : State) : cancellingLean (cancellingPull lean) = lean := by
  cases lean <;> rfl

private theorem cancelling_iff (drawn : Option Pull) (lean : State) :
    lean = cancellingLean drawn ↔ drawn = cancellingPull lean := by
  cases drawn with
  | none => cases lean <;> decide
  | some drawn => cases drawn <;> cases lean <;> decide

private theorem diagnostic_moves (lean : State) : appliedLean lean (diagnostic lean) ≠ lean := by
  cases lean <;> decide

section Runs

variable {model : Model} {row : Triad} {policy : RichPolicy} {startup : State}

private theorem output_lean (run : Run model row policy startup) (n : Nat) :
    outputLean (run.reports n).output =
      appliedLean (run.states n).current (policy startup (run.history n)) := by
  obtain ⟨source, projected⟩ :=
    source_realization row (run.states n).current (policy startup (run.history n))
  have same : (run.reports n).output = completedOutput row (run.states n).current
      (policy startup (run.history n)) :=
    Result.ok.inj ((run.step n).2.1.symm.trans source)
  simp only [outputLean, same, projected]

private theorem good_iff_cancels (run : Run model row policy startup) (n : Nat) :
    GoodAt run n ↔ (run.states n).current = cancellingLean (policy startup (run.history n)) :=
  (good_iff_application run n).trans (middle_fiber _ _ _)

private theorem leans_succ (run : Run model row policy startup) (n : Nat) :
    publicLeans (run.history (n + 1)) =
      publicLeans (run.history n) ++ [outputLean (run.reports n).output] := by
  rw [run.next_history]
  simp only [publicLeans, List.map_append, List.map_cons, List.map_nil]

private theorem leans_shape (run : Run model row policy startup) (n : Nat) :
    ∃ rest, publicLeans (run.history (n + 3)) =
      outputLean (run.reports 0).output :: outputLean (run.reports 1).output ::
        outputLean (run.reports 2).output :: rest := by
  induction n with
  | zero =>
    refine ⟨[], ?_⟩
    rw [leans_succ, leans_succ, leans_succ, run.initial_history]
    rfl
  | succ n ih =>
    obtain ⟨rest, shape⟩ := ih
    refine ⟨rest ++ [outputLean (run.reports (n + 3)).output], ?_⟩
    rw [leans_succ, shape]
    rfl

/-- One OneBack report is fixed by the source lean and the applied pull. -/
private theorem one_back_report {drawn : Option Pull} {report : Report}
    {source target : AugmentedState} (step : Step model row drawn report source target)
    (oneBack : report.stage = .OneBack) :
    report = ⟨completedOutput row source.current drawn, .OneBack, source.current⟩ := by
  obtain ⟨old, realized, _, sample⟩ := step
  have out := Result.ok.inj (realized.symm.trans (source_realization row source.current drawn).1)
  obtain ⟨output, stage, lean⟩ := report
  simp only at out oneBack sample
  subst oneBack
  simp only [sampled] at sample
  rw [out, sample, old]

end Runs

section Laws

variable {row : Triad} {policy : RichPolicy} {startup : State}

private theorem frozen_constant (run : Run .Frozen row policy startup) (n : Nat) :
    (run.states n).current = (run.states 0).current := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_, _, evolves⟩ := (run.step n).2.2.1
    exact evolves.trans ih

private theorem assimilation_next (run : Run .Assimilation row policy startup) (n : Nat) :
    (run.states (n + 1)).current = outputLean (run.reports n).output := by
  obtain ⟨lean, projected, evolves⟩ := (run.step n).2.2.1
  simp only [outputLean, projected]
  exact evolves

private theorem assimilation_applied (run : Run .Assimilation row policy startup) (n : Nat) :
    (run.states (n + 1)).current =
      appliedLean (run.states n).current (policy startup (run.history n)) :=
  (assimilation_next run n).trans (output_lean run n)

end Laws

section Pulls

variable {model : Model} {row : Triad} {startup : State}

private theorem pull_zero (run : Run model row pairPolicy startup) :
    pairPolicy startup (run.history 0) = none := by
  rw [run.initial_history]
  rfl

private theorem pull_one (run : Run model row pairPolicy startup) :
    pairPolicy startup (run.history 1) = diagnostic (outputLean (run.reports 0).output) := by
  show pairRule _ = _
  rw [leans_succ, run.initial_history]
  rfl

private theorem pull_two (run : Run model row pairPolicy startup) :
    pairPolicy startup (run.history 2) = none := by
  show pairRule _ = _
  rw [leans_succ, leans_succ, run.initial_history]
  rfl

private theorem pull_late (run : Run model row pairPolicy startup) (n : Nat) :
    pairPolicy startup (run.history (n + 3)) =
      if outputLean (run.reports 2).output = outputLean (run.reports 0).output then
        cancellingPull (outputLean (run.reports 0).output)
      else cancellingPull (outputLean (run.reports (n + 2)).output) := by
  obtain ⟨rest, shape⟩ := leans_shape run n
  have last : (publicLeans (run.history (n + 3))).getLast? =
      some (outputLean (run.reports (n + 2)).output) := by
    rw [leans_succ]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rw [shape] at last
  show pairRule _ = _
  rw [shape]
  simp only [pairRule, last, Option.getD_some]

end Pulls

/-- RQ19 §6.2: every output from activity index three is the middle, under
    either law of the pair, every startup and every stage schedule. Not
    proved: anything about a delayed, lossy or queued channel, or a hidden
    output; Disturbed is outside the pair. -/
theorem pair_outputs_from_fourth (model : Model) (known : KnownLaw model) (row : Triad)
    (startup : State) (run : Run model row pairPolicy startup) :
    ∀ n, 3 ≤ n → GoodAt run n := by
  intro n later
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [good_iff_cancels, pull_late]
  have first : outputLean (run.reports 0).output = (run.states 0).current := by
    rw [output_lean, pull_zero, applied_none]
  rcases known with rfl | rfl
  · have third : outputLean (run.reports 2).output = (run.states 0).current := by
      rw [output_lean, pull_two, applied_none, frozen_constant]
    rw [if_pos (third.trans first.symm), first, cancel_pull, frozen_constant]
  · have one : (run.states 1).current = (run.states 0).current :=
      (assimilation_next run 0).trans first
    have third : outputLean (run.reports 2).output =
        appliedLean (run.states 0).current (diagnostic (run.states 0).current) := by
      rw [output_lean, pull_two, applied_none, assimilation_applied, pull_one, first, one]
    have differs : outputLean (run.reports 2).output ≠ outputLean (run.reports 0).output := by
      rw [third, first]
      exact diagnostic_moves _
    rw [if_neg differs, cancel_pull, assimilation_next]

/-- RQ19 §6.2: one policy and the cutoff 3 precede the law, the row, the
    startup and every admitted run; the existence clause keeps the run class
    nonempty. Not proved: any channel, loss or report delay beyond the stage
    choice; the output is public; Disturbed is excluded. -/
theorem pair_uniform_regulation :
    ∃ policy : RichPolicy, ∃ cutoff : Nat, cutoff = 3 ∧ ∀ row : Triad,
      (∀ model startup current (stages : Nat → Stage), ∃ run : Run model row policy startup,
        (run.states 0).current = current ∧ ∀ n, (run.reports n).stage = stages n) ∧
      ∀ model, KnownLaw model → ∀ startup (run : Run model row policy startup) n,
        cutoff ≤ n → GoodAt run n :=
  ⟨pairPolicy, 3, rfl, fun row =>
    ⟨fun model => admitted_run_exists model row pairPolicy,
      fun model known => pair_outputs_from_fourth model known row⟩⟩

/-- A nonmiddle initial lean on which the policy's first pull is inert. -/
private def inertLean : Option Pull → State
  | some .«ΠρὸςἜλλειψιν» => .«Ἔλλειψις»
  | _ => .«Ὑπερβολή»

private theorem inert_not_middle (drawn : Option Pull) : inertLean drawn ≠ .«Μέσον» := by
  rcases drawn with _ | ⟨_ | _⟩ <;> decide

private theorem inert_first (drawn : Option Pull) : appliedLean (inertLean drawn) drawn = inertLean drawn := by
  rcases drawn with _ | ⟨_ | _⟩ <;> rfl

/-- On a nonmiddle lean every pull but its cancellation is inert. -/
private theorem inert_unless_cancel (lean : State) (notMiddle : lean ≠ .«Μέσον»)
    (drawn : Option Pull) (other : drawn ≠ cancellingPull lean) : appliedLean lean drawn = lean := by
  cases lean
  · exact absurd rfl notMiddle
  all_goals rcases drawn with _ | ⟨_ | _⟩ <;> first | rfl | exact absurd rfl other

private theorem cancel_applied (lean : State) : appliedLean lean (cancellingPull lean) = .«Μέσον» := by
  cases lean <;> rfl

/-- Two runs of any laws with equal history and equal current lean, both
    reporting OneBack, extend to equal histories. -/
private theorem shared_history {left right : Model} {row : Triad} {policy : RichPolicy}
    {startup : State} (runL : Run left row policy startup) (runR : Run right row policy startup)
    (stagesL : ∀ k, (runL.reports k).stage = .OneBack)
    (stagesR : ∀ k, (runR.reports k).stage = .OneBack) (k : Nat)
    (history : runL.history k = runR.history k)
    (current : (runL.states k).current = (runR.states k).current) :
    runL.history (k + 1) = runR.history (k + 1) := by
  rw [runL.next_history, runR.next_history, one_back_report (runL.step k) (stagesL k),
    one_back_report (runR.step k) (stagesR k), history, current]

/-- RQ19 §6.2, the lower witness: for every policy and startup some law of the
    pair has a OneBack run whose output at index two or three is not the
    middle. The failing law is fixed for the whole run. Not proved: a bound
    for any channel; the witness uses public outputs and full reports. -/
theorem pair_no_cutoff_two (row : Triad) (policy : RichPolicy) (startup : State) :
    ∃ model, KnownLaw model ∧ ∃ run : Run model row policy startup,
      (∀ k, (run.reports k).stage = .OneBack) ∧ ∃ n, 2 ≤ n ∧ n ≤ 3 ∧ ¬ GoodAt run n := by
  let lean := inertLean (policy startup [])
  have notMiddle : lean ≠ .«Μέσον» := inert_not_middle _
  obtain ⟨runF, initialF, stagesF⟩ :=
    admitted_run_exists .Frozen row policy startup lean (fun _ => .OneBack)
  obtain ⟨runA, initialA, stagesA⟩ :=
    admitted_run_exists .Assimilation row policy startup lean (fun _ => .OneBack)
  have constant (n : Nat) : (runF.states n).current = lean :=
    (frozen_constant runF n).trans initialF
  have frozenFails (n : Nat) (other : policy startup (runF.history n) ≠ cancellingPull lean) :
      ¬ GoodAt runF n := by
    rw [good_iff_cancels, constant, cancelling_iff]
    exact other
  have assimilationFails (n : Nat) (middle : (runA.states n).current = .«Μέσον»)
      (cancels : policy startup (runA.history n) = cancellingPull lean) : ¬ GoodAt runA n := by
    rw [good_iff_cancels, middle, cancels, cancel_pull]
    exact fun same => notMiddle same.symm
  have history0 : runF.history 0 = runA.history 0 := by
    rw [runF.initial_history, runA.initial_history]
  have history1 := shared_history runF runA stagesF stagesA 0 history0 (initialF.trans initialA.symm)
  have current1 : (runA.states 1).current = lean := by
    rw [assimilation_applied, runA.initial_history, initialA]
    exact inert_first _
  have history2 := shared_history runF runA stagesF stagesA 1 history1
    ((constant 1).trans current1.symm)
  by_cases first : policy startup (runF.history 1) = cancellingPull lean
  · have current2 : (runA.states 2).current = .«Μέσον» := by
      rw [assimilation_applied, current1, ← history1, first, cancel_applied]
    by_cases second : policy startup (runF.history 2) = cancellingPull lean
    · exact ⟨_, Or.inr rfl, runA, fun _ => stagesA _, 2, le_refl _, by omega,
        assimilationFails 2 current2 (history2 ▸ second)⟩
    · exact ⟨_, Or.inl rfl, runF, fun _ => stagesF _, 2, le_refl _, by omega,
        frozenFails 2 second⟩
  · have current2 : (runA.states 2).current = lean := by
      rw [assimilation_applied, current1, ← history1]
      exact inert_unless_cancel lean notMiddle _ first
    by_cases second : policy startup (runF.history 2) = cancellingPull lean
    · have history3 := shared_history runF runA stagesF stagesA 2 history2
        ((constant 2).trans current2.symm)
      have current3 : (runA.states 3).current = .«Μέσον» := by
        rw [assimilation_applied, current2, ← history2, second, cancel_applied]
      by_cases third : policy startup (runF.history 3) = cancellingPull lean
      · exact ⟨_, Or.inr rfl, runA, fun _ => stagesA _, 3, by omega, le_refl _,
          assimilationFails 3 current3 (history3 ▸ third)⟩
      · exact ⟨_, Or.inl rfl, runF, fun _ => stagesF _, 3, by omega, le_refl _,
          frozenFails 3 third⟩
    · exact ⟨_, Or.inl rfl, runF, fun _ => stagesF _, 2, le_refl _, by omega,
        frozenFails 2 second⟩

/-- RQ19 §6.2: the cutoff two is not uniform over the pair, so three is sharp.
    Not proved: sharpness for any channel variant. -/
theorem pair_cutoff_two_not_uniform (row : Triad) :
    ¬ ∃ policy : RichPolicy, ∀ model, KnownLaw model →
      ∀ startup (run : Run model row policy startup) n, 2 ≤ n → GoodAt run n := by
  rintro ⟨policy, uniform⟩
  obtain ⟨model, known, run, _, n, lower, _, bad⟩ :=
    pair_no_cutoff_two row policy .«Μέσον»
  exact bad (uniform model known _ run n lower)

/-- info: 'Ethos.Verification.PairRegulation.pair_policy_reads_outputs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pair_policy_reads_outputs

/-- info: 'Ethos.Verification.PairRegulation.pair_outputs_from_fourth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pair_outputs_from_fourth

/-- info: 'Ethos.Verification.PairRegulation.pair_uniform_regulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pair_uniform_regulation

/-- info: 'Ethos.Verification.PairRegulation.pair_no_cutoff_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pair_no_cutoff_two

/-- info: 'Ethos.Verification.PairRegulation.pair_cutoff_two_not_uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pair_cutoff_two_not_uniform

end Ethos.Verification.PairRegulation
