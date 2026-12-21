import Ethos.Verification.Regulation

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.RegimeFamily

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence
open Ethos.Verification.ObservationErasure
open Ethos.Verification.Regulation (source_realization)

abbrev Family := delayed_evidence.Family
abbrev Inquiry := delayed_evidence.Inquiry
abbrev Identification := delayed_evidence.Identification
abbrev Sample := delayed_evidence.Sample

deriving instance DecidableEq for delayed_evidence.Family, delayed_evidence.Inquiry,
  delayed_evidence.Identification

/-- The component of one law. Every law has its own; none is a union. -/
def part (family : Family) : Model → Belief
  | .Frozen => family.frozen
  | .Assimilation => family.assimilation
  | .Disturbed => family.disturbed

/-- The source projection is exactly the component of the named law. -/
theorem component_exact (family : Family) (model : Model) :
    delayed_evidence.component family model = ok (part family model) := by
  cases model <;> rfl

private theorem forall_model (p : Model → Prop) :
    (∀ model, p model) ↔ (p .Frozen ∧ p .Assimilation ∧ p .Disturbed) := by
  constructor
  · intro h; exact ⟨h _, h _, h _⟩
  · rintro ⟨frozen, assimilation, disturbed⟩ model; cases model <;> assumption

private theorem exists_model (p : Model → Prop) :
    (∃ model, p model) ↔ (p .Frozen ∨ p .Assimilation ∨ p .Disturbed) := by
  constructor
  · rintro ⟨model, h⟩; cases model
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (frozen | assimilation | disturbed)
    · exact ⟨_, frozen⟩
    · exact ⟨_, assimilation⟩
    · exact ⟨_, disturbed⟩

private theorem forall_lean (p : State → Prop) :
    (∀ lean, p lean) ↔ (p .«Μέσον» ∧ p .«Ὑπερβολή» ∧ p .«Ἔλλειψις») := by
  constructor
  · intro h; exact ⟨h _, h _, h _⟩
  · rintro ⟨middle, high, low⟩ lean; cases lean <;> assumption

/- Boolean values of the source membership checks. These restate private
   lemmas of `DelayedEvidence`, which another module cannot name. -/

private def currentFlag (belief : Belief) (current : State) : Bool :=
  slot belief.old_deficiency current || slot belief.old_mean current ||
    slot belief.old_excess current

private def nonemptyFlag (belief : Belief) : Bool :=
  currentFlag belief .«Ἔλλειψις» || currentFlag belief .«Μέσον» ||
    currentFlag belief .«Ὑπερβολή»

private theorem member_value (set : LeanSet) (lean : State) :
    delayed_evidence.member set lean = ok (slot set lean) := by
  cases lean <;> rfl

private theorem current_value (belief : Belief) (current : State) :
    delayed_evidence.current_possible belief current = ok (currentFlag belief current) := by
  simp only [delayed_evidence.current_possible, member_value, bind_tc_ok]
  cases low : slot belief.old_deficiency current <;>
    cases middle : slot belief.old_mean current <;>
    simp [currentFlag, low, middle]

private theorem nonempty_value (belief : Belief) :
    delayed_evidence.nonempty belief = ok (nonemptyFlag belief) := by
  simp only [delayed_evidence.nonempty, current_value, bind_tc_ok]
  cases low : currentFlag belief .«Ἔλλειψις» <;>
    cases middle : currentFlag belief .«Μέσον» <;>
    simp [nonemptyFlag, low, middle]

private theorem current_flag_iff (belief : Belief) (current : State) :
    currentFlag belief current = true ↔ HasCurrent belief current := by
  rw [← current_possible_exact, current_value, Result.ok.injEq]

private theorem nonempty_flag_iff (belief : Belief) :
    nonemptyFlag belief = true ↔ Nonempty belief := by
  rw [← nonempty_exact, nonempty_value, Result.ok.injEq]

private theorem lean_eq_value (left right : State) :
    leanEq left right = ok (decide (left = right)) := by
  cases left <;> cases right <;>
    simp [leanEq, delayed_evidence.ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».Insts.«CoreCmpPartialEqἨθικὴΚατάστασις».eq,
      read_discriminant, ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».read_discriminant]

/-- One rich occasion updates every component by its own law's exact
    relational image. The image of a component reads only that component:
    laws are never mixed and no label switches (RQ14 §4.1, P1). -/
theorem family_update_exact (row : Triad) (family : Family) (drawn : Option Pull)
    (report : Report) :
    ∃ next, delayed_evidence.family_update row family drawn report = ok next ∧
      ∀ model target, Contains (part next model) target ↔
        ∃ source, Contains (part family model) source ∧
          Step model row drawn report source target := by
  obtain ⟨frozen, frozenRun, frozenFits⟩ :=
    update_exact .Frozen row family.frozen drawn report
  obtain ⟨assimilation, assimilationRun, assimilationFits⟩ :=
    update_exact .Assimilation row family.assimilation drawn report
  obtain ⟨disturbed, disturbedRun, disturbedFits⟩ :=
    update_exact .Disturbed row family.disturbed drawn report
  refine ⟨⟨frozen, assimilation, disturbed⟩, ?_, ?_⟩
  · simp only [delayed_evidence.family_update, frozenRun, assimilationRun, disturbedRun,
      bind_tc_ok]
  · intro model
    cases model
    · exact frozenFits
    · exact assimilationFits
    · exact disturbedFits

private theorem update_sample_exact (model : Model) (row : Triad) (belief : Belief)
    (drawn : Option Pull) (sample : Sample) :
    ∃ next, delayed_evidence.update_sample model row belief drawn sample = ok next ∧
      ∀ target, Contains next target ↔ ∃ source, Contains belief source ∧
        ErasedStep model row drawn sample.stage sample.lean source target := by
  obtain ⟨next, run, _, _, fits⟩ := consume_sample_exact ⟨model, row, belief⟩ drawn sample
  cases updated : delayed_evidence.update_sample model row belief drawn sample with
  | ok value =>
    simp only [delayed_evidence.consume_sample, updated, bind_tc_ok, Result.ok.injEq] at run
    subst run
    exact ⟨value, rfl, fits⟩
  | fail error => simp [delayed_evidence.consume_sample, updated] at run
  | div => simp [delayed_evidence.consume_sample, updated] at run

/-- The coarse interface likewise updates each component by its own law's
    output-erased image; erasure unions completions within one law only. -/
theorem family_update_sample_exact (row : Triad) (family : Family) (drawn : Option Pull)
    (sample : Sample) :
    ∃ next, delayed_evidence.family_update_sample row family drawn sample = ok next ∧
      ∀ model target, Contains (part next model) target ↔
        ∃ source, Contains (part family model) source ∧
          ErasedStep model row drawn sample.stage sample.lean source target := by
  obtain ⟨frozen, frozenRun, frozenFits⟩ :=
    update_sample_exact .Frozen row family.frozen drawn sample
  obtain ⟨assimilation, assimilationRun, assimilationFits⟩ :=
    update_sample_exact .Assimilation row family.assimilation drawn sample
  obtain ⟨disturbed, disturbedRun, disturbedFits⟩ :=
    update_sample_exact .Disturbed row family.disturbed drawn sample
  refine ⟨⟨frozen, assimilation, disturbed⟩, ?_, ?_⟩
  · simp only [delayed_evidence.family_update_sample, frozenRun, assimilationRun, disturbedRun,
      bind_tc_ok]
  · intro model
    cases model
    · exact frozenFits
    · exact assimilationFits
    · exact disturbedFits

theorem family_consume_exact (inquiry : Inquiry) (drawn : Option Pull) (report : Report) :
    ∃ next, delayed_evidence.family_consume inquiry drawn report = ok next ∧
      next.row = inquiry.row ∧
      ∀ model target, Contains (part next.family model) target ↔
        ∃ source, Contains (part inquiry.family model) source ∧
          Step model inquiry.row drawn report source target := by
  obtain ⟨family, run, fits⟩ := family_update_exact inquiry.row inquiry.family drawn report
  exact ⟨{ inquiry with family }, by simp only [delayed_evidence.family_consume, run, bind_tc_ok],
    rfl, fits⟩

theorem family_consume_sample_exact (inquiry : Inquiry) (drawn : Option Pull) (sample : Sample) :
    ∃ next, delayed_evidence.family_consume_sample inquiry drawn sample = ok next ∧
      next.row = inquiry.row ∧
      ∀ model target, Contains (part next.family model) target ↔
        ∃ source, Contains (part inquiry.family model) source ∧
          ErasedStep model inquiry.row drawn sample.stage sample.lean source target := by
  obtain ⟨family, run, fits⟩ :=
    family_update_sample_exact inquiry.row inquiry.family drawn sample
  exact ⟨{ inquiry with family },
    by simp only [delayed_evidence.family_consume_sample, run, bind_tc_ok], rfl, fits⟩

/-- Every component starts from the same sampled old lean and every current
    lean; the regime is unknown, not unconstrained per component. -/
theorem family_initial_exact (row : Triad) (sample : State) :
    ∃ inquiry, delayed_evidence.family_initial row sample = ok inquiry ∧
      inquiry.row = row ∧
      ∀ model state, Contains (part inquiry.family model) state ↔ state.old = sample := by
  obtain ⟨frozen, frozenRun, _, _, frozenFits, _⟩ := initial_exact .Frozen row sample
  obtain ⟨assimilation, assimilationRun, _, _, assimilationFits, _⟩ :=
    initial_exact .Assimilation row sample
  obtain ⟨disturbed, disturbedRun, _, _, disturbedFits, _⟩ := initial_exact .Disturbed row sample
  refine ⟨⟨row, ⟨frozen.belief, assimilation.belief, disturbed.belief⟩⟩, ?_, rfl, ?_⟩
  · simp only [delayed_evidence.family_initial, frozenRun, assimilationRun, disturbedRun,
      bind_tc_ok]
  · intro model
    cases model
    · exact frozenFits
    · exact assimilationFits
    · exact disturbedFits

/-- A finite recorded prefix composes the actual family consumer. -/
def followFamily (inquiry : Inquiry) : List Event → Result Inquiry
  | [] => ok inquiry
  | (drawn, report) :: rest => do
    let next ← delayed_evidence.family_consume inquiry drawn report
    followFamily next rest

def followFamilySamples (inquiry : Inquiry) : List SampleEvent → Result Inquiry
  | [] => ok inquiry
  | (drawn, sample) :: rest => do
    let next ← delayed_evidence.family_consume_sample inquiry drawn sample
    followFamilySamples next rest

private theorem follow_family_exact (events : List Event) (inquiry : Inquiry)
    (initial : Model → AugmentedState → Prop)
    (represented : ∀ model state, Contains (part inquiry.family model) state ↔ initial model state) :
    ∃ final, followFamily inquiry events = ok final ∧ final.row = inquiry.row ∧
      ∀ model state, Contains (part final.family model) state ↔
        Paths model inquiry.row (initial model) events state := by
  induction events generalizing inquiry initial with
  | nil => exact ⟨inquiry, rfl, rfl, represented⟩
  | cons event rest ih =>
    obtain ⟨drawn, report⟩ := event
    obtain ⟨next, consumed, sameRow, fits⟩ := family_consume_exact inquiry drawn report
    let advanced : Model → AugmentedState → Prop := fun model target =>
      ∃ source, initial model source ∧ Step model inquiry.row drawn report source target
    have nextRepresents (model : Model) (target : AugmentedState) :
        Contains (part next.family model) target ↔ advanced model target := by
      rw [fits model target]
      exact exists_congr (fun source => and_congr (represented model source) Iff.rfl)
    obtain ⟨final, followed, finalRow, finalFits⟩ := ih next advanced nextRepresents
    refine ⟨final, ?_, finalRow.trans sameRow, ?_⟩
    · simp only [followFamily, consumed, bind_tc_ok, followed]
    · intro model state
      simpa only [Paths, sameRow, advanced] using finalFits model state

private theorem follow_family_samples_exact (events : List SampleEvent) (inquiry : Inquiry)
    (initial : Model → AugmentedState → Prop)
    (represented : ∀ model state, Contains (part inquiry.family model) state ↔ initial model state) :
    ∃ final, followFamilySamples inquiry events = ok final ∧ final.row = inquiry.row ∧
      ∀ model state, Contains (part final.family model) state ↔
        SamplePaths model inquiry.row (initial model) events state := by
  induction events generalizing inquiry initial with
  | nil => exact ⟨inquiry, rfl, rfl, represented⟩
  | cons event rest ih =>
    obtain ⟨drawn, sample⟩ := event
    obtain ⟨next, consumed, sameRow, fits⟩ := family_consume_sample_exact inquiry drawn sample
    let advanced : Model → AugmentedState → Prop := fun model target =>
      ∃ source, initial model source ∧
        ErasedStep model inquiry.row drawn sample.stage sample.lean source target
    have nextRepresents (model : Model) (target : AugmentedState) :
        Contains (part next.family model) target ↔ advanced model target := by
      rw [fits model target]
      exact exists_congr (fun source => and_congr (represented model source) Iff.rfl)
    obtain ⟨final, followed, finalRow, finalFits⟩ := ih next advanced nextRepresents
    refine ⟨final, ?_, finalRow.trans sameRow, ?_⟩
    · simp only [followFamilySamples, consumed, bind_tc_ok, followed]
    · intro model state
      simpa only [SamplePaths, sameRow, advanced] using finalFits model state

/-- Along every finite rich history, the component of each law is exactly
    the set of states that law alone admits by paths producing that history. -/
theorem family_prefix_exact (row : Triad) (sample : State) (events : List Event) :
    ∃ final,
      (do let inquiry ← delayed_evidence.family_initial row sample
          followFamily inquiry events) = ok final ∧
      final.row = row ∧
      ∀ model state, Contains (part final.family model) state ↔
        Paths model row (fun start => start.old = sample) events state := by
  obtain ⟨inquiry, started, sameRow, represented⟩ := family_initial_exact row sample
  obtain ⟨final, followed, finalRow, fits⟩ :=
    follow_family_exact events inquiry (fun _ start => start.old = sample) represented
  refine ⟨final, ?_, finalRow.trans sameRow, ?_⟩
  · simp only [started, bind_tc_ok, followed]
  · intro model state
    simpa only [sameRow] using fits model state

/-- Each component equals the known-law session of `prefix_exact` on the
    same history: the family adds no information and loses none. -/
theorem family_prefix_known_law (row : Triad) (sample : State) (events : List Event)
    (model : Model) :
    ∃ final session,
      (do let inquiry ← delayed_evidence.family_initial row sample
          followFamily inquiry events) = ok final ∧
      (do let session ← delayed_evidence.initial model row sample
          follow session events) = ok session ∧
      ∀ state, Contains (part final.family model) state ↔ Contains session.belief state := by
  obtain ⟨final, run, _, fits⟩ := family_prefix_exact row sample events
  obtain ⟨session, known, _, _, knownFits⟩ := prefix_exact model row sample events
  exact ⟨final, session, run, known, fun state => (fits model state).trans (knownFits state).symm⟩

theorem family_sample_prefix_exact (row : Triad) (sample : State) (events : List SampleEvent) :
    ∃ final,
      (do let inquiry ← delayed_evidence.family_initial row sample
          followFamilySamples inquiry events) = ok final ∧
      final.row = row ∧
      ∀ model state, Contains (part final.family model) state ↔
        SamplePaths model row (fun start => start.old = sample) events state := by
  obtain ⟨inquiry, started, sameRow, represented⟩ := family_initial_exact row sample
  obtain ⟨final, followed, finalRow, fits⟩ :=
    follow_family_samples_exact events inquiry (fun _ start => start.old = sample) represented
  refine ⟨final, ?_, finalRow.trans sameRow, ?_⟩
  · simp only [started, bind_tc_ok, followed]
  · intro model state
    simpa only [sameRow] using fits model state

/-- Disturbed emulates Assimilation by the zero disturbance (RQ14 §8.1). -/
theorem disturbed_admits_assimilation (current output next : State) :
    delayed_evidence.model_admits .Assimilation current output next = ok true →
      delayed_evidence.model_admits .Disturbed current output next = ok true := by
  cases current <;> cases output <;> cases next <;>
    simp [delayed_evidence.model_admits, lean_eq_value,
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι»]

/-- Under every row and applied pull, the realized output lean is within one
    step of the current lean: some disturbance returns it to the current. -/
theorem realize_within_one_step (row : Triad) (current : State) (drawn : Option Pull) :
    ∃ output outputLean, delayed_evidence.realize row current drawn = ok output ∧
      position output = ok outputLean ∧
      ∃ disturbance, CorrectionAdvice.compose outputLean disturbance = ok current := by
  obtain ⟨realized, projected⟩ := source_realization row current drawn
  refine ⟨_, _, realized, projected, ?_⟩
  cases current <;> rcases drawn with _ | (_ | _) <;>
    first
    | exact ⟨.«Μέσον», rfl⟩
    | exact ⟨.«Ὑπερβολή», rfl⟩
    | exact ⟨.«Ἔλλειψις», rfl⟩

theorem step_assimilation_disturbed (row : Triad) (drawn : Option Pull) (report : Report)
    (source target : AugmentedState) :
    Step .Assimilation row drawn report source target →
      Step .Disturbed row drawn report source target := by
  rintro ⟨sameOld, realized, ⟨outputLean, projected, evolves⟩, observed⟩
  have assimilated : target.current = outputLean := evolves
  refine ⟨sameOld, realized, ⟨outputLean, projected, .«Μέσον», ?_⟩, observed⟩
  rw [assimilated]
  cases outputLean <;> rfl

theorem step_frozen_disturbed (row : Triad) (drawn : Option Pull) (report : Report)
    (source target : AugmentedState) :
    Step .Frozen row drawn report source target →
      Step .Disturbed row drawn report source target := by
  rintro ⟨sameOld, realized, ⟨outputLean, projected, evolves⟩, observed⟩
  have kept : target.current = source.current := evolves
  obtain ⟨output, lean, actual, actualProjected, disturbance, composed⟩ :=
    realize_within_one_step row source.current drawn
  have sameOutput : output = report.output := Result.ok.inj (actual.symm.trans realized)
  subst sameOutput
  have sameLean : lean = outputLean := Result.ok.inj (actualProjected.symm.trans projected)
  subst sameLean
  exact ⟨sameOld, realized, ⟨lean, projected, disturbance, by rw [kept]; exact composed⟩, observed⟩

/-- Disturbed emulates Frozen by the disturbance that cancels the realized
    pull, since the output lean is within one step (RQ14 §8.1). -/
theorem disturbed_admits_frozen (row : Triad) (source target : AugmentedState)
    (drawn : Option Pull) (report : Report) :
    delayed_evidence.transition .Frozen row source target drawn report = ok true →
      delayed_evidence.transition .Disturbed row source target drawn report = ok true := by
  intro admitted
  obtain ⟨frozenFlag, frozenRun, frozenFits⟩ :=
    transition_exact .Frozen row source target drawn report
  obtain ⟨flag, run, fits⟩ := transition_exact .Disturbed row source target drawn report
  have frozen : frozenFlag = true := Result.ok.inj (frozenRun.symm.trans admitted)
  rw [run, fits.mpr (step_frozen_disturbed row drawn report source target (frozenFits.mp frozen))]

theorem disturbed_transition_admits_assimilation (row : Triad) (source target : AugmentedState)
    (drawn : Option Pull) (report : Report) :
    delayed_evidence.transition .Assimilation row source target drawn report = ok true →
      delayed_evidence.transition .Disturbed row source target drawn report = ok true := by
  intro admitted
  obtain ⟨assimilationFlag, assimilationRun, assimilationFits⟩ :=
    transition_exact .Assimilation row source target drawn report
  obtain ⟨flag, run, fits⟩ := transition_exact .Disturbed row source target drawn report
  have assimilation : assimilationFlag = true :=
    Result.ok.inj (assimilationRun.symm.trans admitted)
  rw [run, fits.mpr (step_assimilation_disturbed row drawn report source target
    (assimilationFits.mp assimilation))]

/-- Families reached from any startup sample by the actual rich consumer,
    under any supplied applied pulls and reports. -/
inductive Reachable : Inquiry → Prop
  | start (row : Triad) (sample : State) (inquiry : Inquiry) :
      delayed_evidence.family_initial row sample = ok inquiry → Reachable inquiry
  | step (inquiry next : Inquiry) (drawn : Option Pull) (report : Report) :
      Reachable inquiry → delayed_evidence.family_consume inquiry drawn report = ok next →
      Reachable next

/-- The same under the actual coarse consumer. -/
inductive SampleReachable : Inquiry → Prop
  | start (row : Triad) (sample : State) (inquiry : Inquiry) :
      delayed_evidence.family_initial row sample = ok inquiry → SampleReachable inquiry
  | step (inquiry next : Inquiry) (drawn : Option Pull) (sample : Sample) :
      SampleReachable inquiry →
      delayed_evidence.family_consume_sample inquiry drawn sample = ok next →
      SampleReachable next

def Dominated (family : Family) : Prop :=
  Included family.frozen family.disturbed ∧ Included family.assimilation family.disturbed

private theorem initial_dominated (row : Triad) (sample : State) (inquiry : Inquiry)
    (started : delayed_evidence.family_initial row sample = ok inquiry) :
    Dominated inquiry.family := by
  obtain ⟨actual, run, _, represented⟩ := family_initial_exact row sample
  have same : inquiry = actual := Result.ok.inj (started.symm.trans run)
  subst same
  exact ⟨fun state present => (represented .Disturbed state).mpr ((represented .Frozen state).mp present),
    fun state present =>
      (represented .Disturbed state).mpr ((represented .Assimilation state).mp present)⟩

/-- In every reachable family, every state of the Frozen or Assimilation
    component is in the Disturbed component. -/
theorem disturbed_component_dominates {inquiry : Inquiry} (reachable : Reachable inquiry) :
    Dominated inquiry.family := by
  induction reachable with
  | start row sample inquiry started => exact initial_dominated row sample inquiry started
  | step inquiry next drawn report _ consumed dominated =>
    obtain ⟨actual, run, _, fits⟩ := family_consume_exact inquiry drawn report
    have same : next = actual := Result.ok.inj (consumed.symm.trans run)
    subst same
    constructor
    · intro target present
      obtain ⟨source, prior, step⟩ := (fits .Frozen target).mp present
      exact (fits .Disturbed target).mpr ⟨source, dominated.1 source prior,
        step_frozen_disturbed _ _ _ _ _ step⟩
    · intro target present
      obtain ⟨source, prior, step⟩ := (fits .Assimilation target).mp present
      exact (fits .Disturbed target).mpr ⟨source, dominated.2 source prior,
        step_assimilation_disturbed _ _ _ _ _ step⟩

theorem disturbed_component_dominates_samples {inquiry : Inquiry}
    (reachable : SampleReachable inquiry) : Dominated inquiry.family := by
  induction reachable with
  | start row sample inquiry started => exact initial_dominated row sample inquiry started
  | step inquiry next drawn sample _ consumed dominated =>
    obtain ⟨actual, run, _, fits⟩ := family_consume_sample_exact inquiry drawn sample
    have same : next = actual := Result.ok.inj (consumed.symm.trans run)
    subst same
    constructor
    · intro target present
      obtain ⟨source, prior, output, step⟩ := (fits .Frozen target).mp present
      exact (fits .Disturbed target).mpr ⟨source, dominated.1 source prior, output,
        step_frozen_disturbed _ _ _ _ _ step⟩
    · intro target present
      obtain ⟨source, prior, output, step⟩ := (fits .Assimilation target).mp present
      exact (fits .Disturbed target).mpr ⟨source, dominated.2 source prior, output,
        step_assimilation_disturbed _ _ _ _ _ step⟩

/-- The terminal regime language: a law is named exactly when its component
    alone is inhabited; inconsistency is exactly an empty family; otherwise
    the regime is unresolved, which is not a failure (RQ14 §18). -/
theorem identify_exact (family : Family) :
    (∃ result, delayed_evidence.identify family = ok result) ∧
    (∀ model, delayed_evidence.identify family = ok (.Named model) ↔
      Nonempty (part family model) ∧ ∀ other, other ≠ model → ¬ Nonempty (part family other)) ∧
    (delayed_evidence.identify family = ok .InconsistentHistory ↔
      ∀ model, ¬ Nonempty (part family model)) ∧
    (delayed_evidence.identify family = ok .Unresolved ↔
      ∃ left right, left ≠ right ∧ Nonempty (part family left) ∧ Nonempty (part family right)) := by
  simp only [← nonempty_flag_iff, forall_model, exists_model, part]
  simp only [delayed_evidence.identify, nonempty_value, bind_tc_ok]
  cases nonemptyFlag family.frozen <;> cases nonemptyFlag family.assimilation <;>
    cases nonemptyFlag family.disturbed <;> simp

private theorem dominated_never_named (family : Family) (dominated : Dominated family) :
    delayed_evidence.identify family ≠ ok (.Named .Frozen) ∧
      delayed_evidence.identify family ≠ ok (.Named .Assimilation) := by
  have named := (identify_exact family).2.1
  constructor
  · intro identified
    obtain ⟨⟨state, present⟩, others⟩ := (named .Frozen).mp identified
    exact others .Disturbed (by decide) ⟨state, dominated.1 state present⟩
  · intro identified
    obtain ⟨⟨state, present⟩, others⟩ := (named .Assimilation).mp identified
    exact others .Disturbed (by decide) ⟨state, dominated.2 state present⟩

/-- RQ14 T2 by emulation rather than enumeration (§8.1): no reachable family
    names Frozen or Assimilation, under any pulls and reports, since Disturbed
    admits every successor either admits. -/
theorem never_named_frozen_or_assimilation {inquiry : Inquiry} (reachable : Reachable inquiry) :
    delayed_evidence.identify inquiry.family ≠ ok (.Named .Frozen) ∧
      delayed_evidence.identify inquiry.family ≠ ok (.Named .Assimilation) :=
  dominated_never_named _ (disturbed_component_dominates reachable)

theorem never_named_frozen_or_assimilation_samples {inquiry : Inquiry}
    (reachable : SampleReachable inquiry) :
    delayed_evidence.identify inquiry.family ≠ ok (.Named .Frozen) ∧
      delayed_evidence.identify inquiry.family ≠ ok (.Named .Assimilation) :=
  dominated_never_named _ (disturbed_component_dominates_samples reachable)

def FamilyNonempty (family : Family) : Prop := ∃ model, Nonempty (part family model)

def FamilyHasCurrent (family : Family) (current : State) : Prop :=
  ∃ model, HasCurrent (part family model) current

private def familyCurrentFlag (family : Family) (current : State) : Bool :=
  currentFlag family.frozen current || currentFlag family.assimilation current ||
    currentFlag family.disturbed current

private theorem family_current_value (family : Family) (current : State) :
    delayed_evidence.family_current_possible family current =
      ok (familyCurrentFlag family current) := by
  simp only [delayed_evidence.family_current_possible, current_value, bind_tc_ok]
  cases frozen : currentFlag family.frozen current <;>
    cases assimilation : currentFlag family.assimilation current <;>
    simp [familyCurrentFlag, frozen, assimilation]

private theorem family_current_flag_iff (family : Family) (current : State) :
    familyCurrentFlag family current = true ↔ FamilyHasCurrent family current := by
  simp only [familyCurrentFlag, Bool.or_eq_true, current_flag_iff, FamilyHasCurrent, exists_model,
    part, or_assoc]

theorem family_nonempty_exact (family : Family) :
    delayed_evidence.family_nonempty family = ok true ↔ FamilyNonempty family := by
  simp only [FamilyNonempty, exists_model, part, ← nonempty_flag_iff]
  simp only [delayed_evidence.family_nonempty, nonempty_value, bind_tc_ok]
  cases nonemptyFlag family.frozen <;> cases nonemptyFlag family.assimilation <;> simp

theorem family_current_possible_exact (family : Family) (current : State) :
    delayed_evidence.family_current_possible family current = ok true ↔
      FamilyHasCurrent family current := by
  rw [family_current_value, Result.ok.injEq, family_current_flag_iff]

private theorem singleton_iff (family : Family) (current : State) :
    (FamilyNonempty family ∧ ∀ model state, Contains (part family model) state →
        state.current = current) ↔
      (FamilyHasCurrent family current ∧
        ∀ other, other ≠ current → ¬ FamilyHasCurrent family other) := by
  constructor
  · rintro ⟨⟨model, state, present⟩, all⟩
    refine ⟨⟨model, state.old, ?_⟩, ?_⟩
    · have same := all model state present
      rw [← same]
      exact present
    · rintro other different ⟨model', old, present'⟩
      exact different (all model' ⟨old, other⟩ present')
  · rintro ⟨⟨model, old, present⟩, alone⟩
    refine ⟨⟨model, ⟨old, current⟩, present⟩, ?_⟩
    intro model' state present'
    by_contra different
    exact alone state.current different ⟨model', state.old, present'⟩

/-- The singleton current projection across laws (RQ14 §10.2): the source
    returns a lean exactly when the family is inhabited and every state of
    every component has that current lean. -/
theorem family_current_exact (family : Family) (current : State) :
    delayed_evidence.family_current family = ok (some current) ↔
      FamilyNonempty family ∧
        ∀ model state, Contains (part family model) state → state.current = current := by
  rw [singleton_iff]
  simp only [← family_current_flag_iff, forall_lean]
  simp only [delayed_evidence.family_current, family_current_value, bind_tc_ok]
  cases current <;> cases familyCurrentFlag family .«Ἔλλειψις» <;>
    cases familyCurrentFlag family .«Μέσον» <;> cases familyCurrentFlag family .«Ὑπερβολή» <;>
    simp

theorem family_current_total (family : Family) :
    ∃ result, delayed_evidence.family_current family = ok result := by
  simp only [delayed_evidence.family_current, family_current_value, bind_tc_ok]
  cases familyCurrentFlag family .«Ἔλλειψις» <;> cases familyCurrentFlag family .«Μέσον» <;>
    cases familyCurrentFlag family .«Ὑπερβολή» <;> simp

private def emptyRow : LeanSet := ⟨false, false, false⟩
private def fullRow : LeanSet := ⟨true, true, true⟩
private def middleRow : LeanSet := ⟨false, true, false⟩
private def highRow : LeanSet := ⟨false, false, true⟩
private def startBelief : Belief := ⟨emptyRow, fullRow, emptyRow⟩
private def emptyBelief : Belief := ⟨emptyRow, emptyRow, emptyRow⟩
private def departedBelief : Belief := ⟨emptyRow, highRow, emptyRow⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem witness_runs :
    delayed_evidence.family_initial .«Ἀλήθεια» .«Μέσον» =
      ok ⟨.«Ἀλήθεια», ⟨startBelief, startBelief, startBelief⟩⟩ ∧
    delayed_evidence.family_consume ⟨.«Ἀλήθεια», ⟨startBelief, startBelief, startBelief⟩⟩
      none ⟨.«Ἀλήθεια», .Now, .«Ὑπερβολή»⟩ =
      ok ⟨.«Ἀλήθεια», ⟨emptyBelief, emptyBelief, departedBelief⟩⟩ ∧
    delayed_evidence.family_consume_sample ⟨.«Ἀλήθεια», ⟨startBelief, startBelief, startBelief⟩⟩
      none ⟨.OneBack, .«Μέσον»⟩ =
      ok ⟨.«Ἀλήθεια», ⟨⟨emptyRow, middleRow, emptyRow⟩, ⟨emptyRow, middleRow, emptyRow⟩,
        startBelief⟩⟩ ∧
    delayed_evidence.family_consume_sample ⟨.«Ἀλήθεια», ⟨⟨emptyRow, middleRow, emptyRow⟩,
        ⟨emptyRow, middleRow, emptyRow⟩, startBelief⟩⟩
      none ⟨.Now, .«Ὑπερβολή»⟩ =
      ok ⟨.«Ἀλήθεια», ⟨emptyBelief, emptyBelief, ⟨emptyRow, highRow, highRow⟩⟩⟩ := by
  simp [delayed_evidence.family_initial, delayed_evidence.initial, delayed_evidence.constant_row,
    delayed_evidence.family_consume, delayed_evidence.family_update,
    delayed_evidence.family_consume_sample, delayed_evidence.family_update_sample,
    delayed_evidence.update_sample, delayed_evidence.union_belief, delayed_evidence.union_row,
    delayed_evidence.update, delayed_evidence.update_row, delayed_evidence.successor,
    delayed_evidence.current_possible, delayed_evidence.member, delayed_evidence.transition,
    delayed_evidence.model_admits, delayed_evidence.realize, bind_tc_ok, lean_eq_value,
    emptyRow, fullRow, middleRow, highRow, startBelief, emptyBelief, departedBelief,
    ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».read_discriminant,
    ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».Insts.«CoreCmpPartialEqἨθικὸνΦάσμα».eq,
    ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς».«κατὰ_κατάστασιν»,
    ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς».«θέσεις»,
    ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«κατάστασις»,
    ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«πραγματοῦσθαι_κατὰ_ἦθος»,
    ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι»]

/-- From the mean startup, one zero-pull activity with a middle output and a
    current excess report names Disturbed (RQ14 §8.2); the current lean is
    then singleton across laws. -/
theorem disturbed_named_witness :
    ∃ start next, delayed_evidence.family_initial .«Ἀλήθεια» .«Μέσον» = ok start ∧
      delayed_evidence.family_consume start none ⟨.«Ἀλήθεια», .Now, .«Ὑπερβολή»⟩ = ok next ∧
      Reachable next ∧
      delayed_evidence.identify start.family = ok .Unresolved ∧
      delayed_evidence.identify next.family = ok (.Named .Disturbed) ∧
      delayed_evidence.family_current next.family = ok (some .«Ὑπερβολή») :=
  ⟨_, _, witness_runs.1, witness_runs.2.1,
    .step _ _ _ _ (.start _ _ _ witness_runs.1) witness_runs.2.1, rfl, rfl, rfl⟩

/-- The coarse interface needs two zero-pull rounds: a one-back mean, then a
    current excess. The first leaves the regime unresolved. -/
theorem disturbed_named_coarse_witness :
    ∃ start first next, delayed_evidence.family_initial .«Ἀλήθεια» .«Μέσον» = ok start ∧
      delayed_evidence.family_consume_sample start none ⟨.OneBack, .«Μέσον»⟩ = ok first ∧
      delayed_evidence.family_consume_sample first none ⟨.Now, .«Ὑπερβολή»⟩ = ok next ∧
      SampleReachable next ∧
      delayed_evidence.identify first.family = ok .Unresolved ∧
      delayed_evidence.identify next.family = ok (.Named .Disturbed) :=
  ⟨_, _, _, witness_runs.1, witness_runs.2.2.1, witness_runs.2.2.2,
    .step _ _ _ _ (.step _ _ _ _ (.start _ _ _ witness_runs.1) witness_runs.2.2.1)
      witness_runs.2.2.2, rfl, rfl⟩

/-- At the mean under zero pull the realized output lean is the mean;
    Frozen and Assimilation then admit only the mean, while Disturbed admits
    both departures, so no robust zero invariant holds under it (RQ14 §10.1). -/
theorem zero_pull_departure (row : Triad) :
    ∃ output, delayed_evidence.realize row .«Μέσον» none = ok output ∧
      position output = ok .«Μέσον» ∧
      (∀ next, delayed_evidence.model_admits .Frozen .«Μέσον» .«Μέσον» next = ok true ↔
        next = .«Μέσον») ∧
      (∀ next, delayed_evidence.model_admits .Assimilation .«Μέσον» .«Μέσον» next = ok true ↔
        next = .«Μέσον») ∧
      delayed_evidence.model_admits .Disturbed .«Μέσον» .«Μέσον» .«Ἔλλειψις» = ok true ∧
      delayed_evidence.model_admits .Disturbed .«Μέσον» .«Μέσον» .«Ὑπερβολή» = ok true := by
  obtain ⟨realized, projected⟩ := source_realization row .«Μέσον» none
  refine ⟨_, realized, projected, ?_, ?_, ?_, ?_⟩
  · intro next; cases next <;> simp [delayed_evidence.model_admits, lean_eq_value]
  · intro next; cases next <;> simp [delayed_evidence.model_admits, lean_eq_value]
  · simp [delayed_evidence.model_admits, lean_eq_value,
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι»]
  · simp [delayed_evidence.model_admits, lean_eq_value,
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι»]

/-- info: 'Ethos.Verification.RegimeFamily.component_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms component_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_update_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_update_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_update_sample_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_update_sample_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_consume_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_consume_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_consume_sample_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_consume_sample_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_initial_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_initial_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_prefix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_prefix_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_prefix_known_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_prefix_known_law

/-- info: 'Ethos.Verification.RegimeFamily.family_sample_prefix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_sample_prefix_exact

/-- info: 'Ethos.Verification.RegimeFamily.disturbed_admits_assimilation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disturbed_admits_assimilation

/-- info: 'Ethos.Verification.RegimeFamily.realize_within_one_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms realize_within_one_step

/-- info: 'Ethos.Verification.RegimeFamily.step_assimilation_disturbed' does not depend on any axioms -/
#guard_msgs in
#print axioms step_assimilation_disturbed

/-- info: 'Ethos.Verification.RegimeFamily.step_frozen_disturbed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_frozen_disturbed

/-- info: 'Ethos.Verification.RegimeFamily.disturbed_admits_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disturbed_admits_frozen

/-- info: 'Ethos.Verification.RegimeFamily.disturbed_transition_admits_assimilation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disturbed_transition_admits_assimilation

/-- info: 'Ethos.Verification.RegimeFamily.disturbed_component_dominates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disturbed_component_dominates

/-- info: 'Ethos.Verification.RegimeFamily.disturbed_component_dominates_samples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disturbed_component_dominates_samples

/-- info: 'Ethos.Verification.RegimeFamily.identify_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identify_exact

/-- info: 'Ethos.Verification.RegimeFamily.never_named_frozen_or_assimilation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms never_named_frozen_or_assimilation

/-- info: 'Ethos.Verification.RegimeFamily.never_named_frozen_or_assimilation_samples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms never_named_frozen_or_assimilation_samples

/-- info: 'Ethos.Verification.RegimeFamily.family_nonempty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_nonempty_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_current_possible_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms family_current_possible_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_current_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_current_exact

/-- info: 'Ethos.Verification.RegimeFamily.family_current_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms family_current_total

/-- info: 'Ethos.Verification.RegimeFamily.disturbed_named_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disturbed_named_witness

/-- info: 'Ethos.Verification.RegimeFamily.disturbed_named_coarse_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disturbed_named_coarse_witness

/-- info: 'Ethos.Verification.RegimeFamily.zero_pull_departure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_pull_departure

end Ethos.Verification.RegimeFamily
