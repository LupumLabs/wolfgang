import Ethos.Verification.DelayedEvidence

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.ObservationErasure

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence

/-- Equality of current projections leaves the retained old/current relation
    and the source checker's actual adverse witness unconstrained. -/
def SameCurrent (left right : Belief) : Prop :=
  ∀ current, HasCurrent left current ↔ HasCurrent right current

/-- A transition reads the application lean, never the source's prior old
    value. The target still retains that application lean. -/
theorem step_ignores_prior_old (model : Model) (row : Triad) (drawn : Option Pull)
    (report : Report) (left right target : AugmentedState)
    (same : left.current = right.current) :
    Step model row drawn report left target ↔ Step model row drawn report right target := by
  obtain ⟨leftOld, leftCurrent⟩ := left
  obtain ⟨rightOld, rightCurrent⟩ := right
  cases same
  rfl

/-- A one-back report names the application lean, so any compatible completed
    output is determined by that lean, row and actually applied pull. -/
theorem one_back_determines_output (model : Model) (row : Triad) (drawn : Option Pull)
    (report : Report) (source target : AugmentedState)
    (stage : report.stage = .OneBack) (step : Step model row drawn report source target) :
    delayed_evidence.realize row report.lean drawn = ok report.output := by
  have observed : report.lean = source.current := by
    simpa only [stage, sampled, step.1] using step.2.2.2
  simpa only [observed] using step.2.1

/-- A current report fixes the successor lean, regardless of how much the
    completed output narrows its retained application lean. -/
theorem now_fixes_current (model : Model) (row : Triad) (drawn : Option Pull)
    (report : Report) (source target : AugmentedState)
    (stage : report.stage = .Now) (step : Step model row drawn report source target) :
    target.current = report.lean := by
  have observed : report.lean = target.current := by
    simpa only [stage, sampled] using step.2.2.2
  exact observed.symm

/-- Erasing the completed output existentially quantifies a completion of the
    same sampled stage and lean. It does not erase the applied pull. -/
def ErasedStep (model : Model) (row : Triad) (drawn : Option Pull)
    (stage : Stage) (lean : State) (source target : AugmentedState) : Prop :=
  ∃ output, Step model row drawn ⟨output, stage, lean⟩ source target

/-- When its output is the source realization of the reported application
    lean, a one-back report loses no joint information on erasure. This holds
    even for an empty prior; an impossible completed output is excluded. -/
theorem one_back_erasure_iff (model : Model) (row : Triad) (drawn : Option Pull)
    (report : Report) (stage : report.stage = .OneBack)
    (realized : delayed_evidence.realize row report.lean drawn = ok report.output)
    (source target : AugmentedState) :
    ErasedStep model row drawn report.stage report.lean source target ↔
      Step model row drawn report source target := by
  constructor
  · rintro ⟨output, step⟩
    have completed := one_back_determines_output model row drawn
      ⟨output, report.stage, report.lean⟩ source target stage step
    have same : output = report.output := Result.ok.inj (completed.symm.trans realized)
    subst output
    exact step
  · intro step
    exact ⟨report.output, step⟩

private def marginal (relation : AugmentedState → Prop) (current : State) : Prop :=
  ∃ old, relation ⟨old, current⟩

private theorem image_same_current (model : Model) (row : Triad) (drawn : Option Pull)
    (report : Report) (left right : AugmentedState → Prop)
    (same : ∀ current, marginal left current ↔ marginal right current)
    (inhabited : ∃ source target, left source ∧ Step model row drawn report source target) :
    (∀ current,
      (∃ old source, left source ∧ Step model row drawn report source ⟨old, current⟩) ↔
      (∃ old source, right source ∧
        ErasedStep model row drawn report.stage report.lean source ⟨old, current⟩)) ∧
    (report.stage = .OneBack → ∀ target,
      (∃ source, left source ∧ Step model row drawn report source target) ↔
      (∃ source, right source ∧
        ErasedStep model row drawn report.stage report.lean source target)) := by
  have forward (target : AugmentedState)
      (present : ∃ source, left source ∧ Step model row drawn report source target) :
      ∃ source, right source ∧
        ErasedStep model row drawn report.stage report.lean source target := by
    obtain ⟨source, previous, step⟩ := present
    obtain ⟨old, found⟩ := (same source.current).mp ⟨source.old, previous⟩
    refine ⟨⟨old, source.current⟩, found, report.output, ?_⟩
    exact (step_ignores_prior_old model row drawn report source _ target rfl).mp step
  have reverse (stage : report.stage = .OneBack) (target : AugmentedState)
      (present : ∃ source, right source ∧
        ErasedStep model row drawn report.stage report.lean source target) :
      ∃ source, left source ∧ Step model row drawn report source target := by
    obtain ⟨witness, result, _, compatible⟩ := inhabited
    obtain ⟨source, previous, output, step⟩ := present
    have fixed := one_back_determines_output model row drawn report witness result stage compatible
    have completed := one_back_determines_output model row drawn
      ⟨output, report.stage, report.lean⟩ source target stage step
    have equalOutput : output = report.output := Result.ok.inj (completed.symm.trans fixed)
    obtain ⟨old, found⟩ := (same source.current).mpr ⟨source.old, previous⟩
    refine ⟨⟨old, source.current⟩, found, ?_⟩
    subst output
    exact (step_ignores_prior_old model row drawn report source _ target rfl).mp step
  refine ⟨?_, fun stage target => ⟨forward target, reverse stage target⟩⟩
  intro current
  constructor
  · rintro ⟨old, source, previous, step⟩
    obtain ⟨source, previous, step⟩ := forward ⟨old, current⟩ ⟨source, previous, step⟩
    exact ⟨old, source, previous, step⟩
  · rintro ⟨old, source, previous, output, step⟩
    cases stage : report.stage with
    | OneBack =>
      obtain ⟨source, previous, step⟩ := reverse stage ⟨old, current⟩
        ⟨source, previous, output, step⟩
      exact ⟨old, source, previous, step⟩
    | Now =>
      obtain ⟨witness, result, present, compatible⟩ := inhabited
      have sameResult := now_fixes_current model row drawn report witness result stage compatible
      have sameCurrent := now_fixes_current model row drawn
        ⟨output, report.stage, report.lean⟩ source ⟨old, current⟩ stage step
      have equalCurrent : result.current = current := sameResult.trans sameCurrent.symm
      refine ⟨result.old, witness, present, ?_⟩
      simpa only [← equalCurrent] using compatible

private theorem same_nonempty (left right : Belief) (same : SameCurrent left right) :
    Nonempty left ↔ Nonempty right := by
  constructor
  · rintro ⟨state, present⟩
    obtain ⟨old, found⟩ := (same state.current).mp ⟨state.old, present⟩
    exact ⟨⟨old, state.current⟩, found⟩
  · rintro ⟨state, present⟩
    obtain ⟨old, found⟩ := (same state.current).mpr ⟨state.old, present⟩
    exact ⟨⟨old, state.current⟩, found⟩

private theorem same_uniform (left right : Belief) (row : Triad) (drawn : Option Pull)
    (same : SameCurrent left right) :
    UniformMiddle left row drawn ↔ UniformMiddle right row drawn := by
  constructor
  · intro uniform state present
    obtain ⟨old, found⟩ := (same state.current).mpr ⟨state.old, present⟩
    exact uniform ⟨old, state.current⟩ found
  · intro uniform state present
    obtain ⟨old, found⟩ := (same state.current).mp ⟨state.old, present⟩
    exact uniform ⟨old, state.current⟩ found

/-- The three observable assessment branches, with adverse evidence erased.
    This does not identify the actual returned historical witnesses. -/
def assessmentTag : Assessment → Nat
  | .Established => 0
  | .AdmittedRefutation _ => 1
  | .InconsistentHistory => 2

/-- Equal current projections suffice for agreement of actual checker branches
    at the same row, for every supplied pull. The session models may differ. -/
theorem query_same_current (left right : Session) (sameRow : left.row = right.row)
    (same : SameCurrent left.belief right.belief) (drawn : Option Pull) :
    (delayed_evidence.query left drawn = ok .Established ↔
      delayed_evidence.query right drawn = ok .Established) ∧
    (delayed_evidence.query left drawn = ok .InconsistentHistory ↔
      delayed_evidence.query right drawn = ok .InconsistentHistory) ∧
    ∃ leftResult rightResult,
      delayed_evidence.query left drawn = ok leftResult ∧
      delayed_evidence.query right drawn = ok rightResult ∧
      assessmentTag leftResult = assessmentTag rightResult := by
  have populated := same_nonempty left.belief right.belief same
  have uniform : UniformMiddle left.belief left.row drawn ↔
      UniformMiddle right.belief right.row drawn := by
    rw [← sameRow]
    exact same_uniform left.belief right.belief left.row drawn same
  have established := (query_exact left drawn).2.1.trans
    ((and_congr populated uniform).trans (query_exact right drawn).2.1.symm)
  have inconsistent := (query_exact left drawn).2.2.1.trans
    ((not_congr populated).trans (query_exact right drawn).2.2.1.symm)
  obtain ⟨leftResult, leftRun⟩ := (query_exact left drawn).1
  obtain ⟨rightResult, rightRun⟩ := (query_exact right drawn).1
  refine ⟨established, inconsistent, leftResult, rightResult, leftRun, rightRun, ?_⟩
  rw [leftRun, rightRun] at established inconsistent
  cases leftResult <;> cases rightResult <;> simp_all [assessmentTag]

abbrev Sample := delayed_evidence.Sample

def eraseReport (report : Report) : Sample := ⟨report.stage, report.lean⟩

/-- The source eraser retains exactly the tagged lean. -/
theorem forget_output_exact (report : Report) :
    delayed_evidence.forget_output report = ok (eraseReport report) := rfl

private theorem union_row_value (left right : LeanSet) :
    delayed_evidence.union_row left right =
      ok ⟨left.deficiency || right.deficiency, left.mean || right.mean,
        left.excess || right.excess⟩ := by
  obtain ⟨low, middle, high⟩ := left
  cases low <;> cases middle <;> cases high <;> rfl

private theorem union_exact (left right : Belief) :
    ∃ joined, delayed_evidence.union_belief left right = ok joined ∧
      ∀ state, Contains joined state ↔ Contains left state ∨ Contains right state := by
  simp only [delayed_evidence.union_belief, union_row_value, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  rintro ⟨old, current⟩
  cases old <;> cases current <;> simp [Contains, oldRow, slot, Bool.or_eq_true]

private theorem row_total (row : Triad) (lean : State) :
    ∃ output, atState row lean = ok output := by
  cases row <;> cases lean <;> exact ⟨_, rfl⟩

private theorem realization_in_row (row : Triad) (current : State) (drawn : Option Pull) :
    ∃ output outputLean, delayed_evidence.realize row current drawn = ok output ∧
      position output = ok outputLean ∧ atState row outputLean = ok output := by
  cases drawn with
  | none => cases row <;> cases current <;> exact ⟨_, _, rfl, rfl, rfl⟩
  | some drawn => cases row <;> cases current <;> cases drawn <;> exact ⟨_, _, rfl, rfl, rfl⟩

private theorem update_sample_exact (model : Model) (row : Triad) (belief : Belief)
    (drawn : Option Pull) (sample : Sample) :
    ∃ next, delayed_evidence.update_sample model row belief drawn sample = ok next ∧
      ∀ target, Contains next target ↔ ∃ source, Contains belief source ∧
        ErasedStep model row drawn sample.stage sample.lean source target := by
  obtain ⟨lowOutput, lowOutputRun⟩ := row_total row .«Ἔλλειψις»
  obtain ⟨middleOutput, middleOutputRun⟩ := row_total row .«Μέσον»
  obtain ⟨highOutput, highOutputRun⟩ := row_total row .«Ὑπερβολή»
  obtain ⟨low, lowRun, lowFits⟩ :=
    update_exact model row belief drawn ⟨lowOutput, sample.stage, sample.lean⟩
  obtain ⟨middle, middleRun, middleFits⟩ :=
    update_exact model row belief drawn ⟨middleOutput, sample.stage, sample.lean⟩
  obtain ⟨high, highRun, highFits⟩ :=
    update_exact model row belief drawn ⟨highOutput, sample.stage, sample.lean⟩
  obtain ⟨first, firstRun, firstFits⟩ := union_exact low middle
  obtain ⟨next, nextRun, nextFits⟩ := union_exact first high
  refine ⟨next, ?_, ?_⟩
  · simp only [delayed_evidence.update_sample, lowOutputRun, middleOutputRun, highOutputRun,
      lowRun, middleRun, highRun, firstRun, nextRun, bind_tc_ok]
  · intro target
    rw [nextFits target, firstFits target, lowFits target, middleFits target, highFits target]
    constructor
    · rintro ((⟨source, present, step⟩ | ⟨source, present, step⟩) | ⟨source, present, step⟩)
      · exact ⟨source, present, lowOutput, step⟩
      · exact ⟨source, present, middleOutput, step⟩
      · exact ⟨source, present, highOutput, step⟩
    · rintro ⟨source, present, output, step⟩
      obtain ⟨actual, outputLean, realized, _, inRow⟩ :=
        realization_in_row row source.current drawn
      have sameOutput : actual = output := Result.ok.inj (realized.symm.trans step.2.1)
      rw [sameOutput] at inRow
      cases outputLean
      · have same : output = middleOutput := Result.ok.inj (inRow.symm.trans middleOutputRun)
        exact Or.inl (Or.inr ⟨source, present, by simpa only [same] using step⟩)
      · have same : output = highOutput := Result.ok.inj (inRow.symm.trans highOutputRun)
        exact Or.inr ⟨source, present, by simpa only [same] using step⟩
      · have same : output = lowOutput := Result.ok.inj (inRow.symm.trans lowOutputRun)
        exact Or.inl (Or.inl ⟨source, present, by simpa only [same] using step⟩)

/-- The actual erased consumer is total and computes exactly the union of
    admissible full-output completions. Output is existential, not arbitrary. -/
theorem consume_sample_exact (session : Session) (drawn : Option Pull) (sample : Sample) :
    ∃ next, delayed_evidence.consume_sample session drawn sample = ok next ∧
      next.model = session.model ∧ next.row = session.row ∧
      ∀ target, Contains next.belief target ↔ ∃ source, Contains session.belief source ∧
        ErasedStep session.model session.row drawn sample.stage sample.lean source target := by
  obtain ⟨belief, run, fits⟩ :=
    update_sample_exact session.model session.row session.belief drawn sample
  exact ⟨{ session with belief }, by simp only [delayed_evidence.consume_sample, run, bind_tc_ok],
    rfl, rfl, fits⟩

/-- Equivalently, erased membership is the union of the actual rich consumers
    over full outputs completing precisely this sample. -/
theorem consume_sample_completions (session : Session) (drawn : Option Pull) (sample : Sample) :
    ∃ next, delayed_evidence.consume_sample session drawn sample = ok next ∧
      ∀ target, Contains next.belief target ↔ ∃ output completed,
        delayed_evidence.consume session drawn ⟨output, sample.stage, sample.lean⟩ = ok completed ∧
        Contains completed.belief target := by
  obtain ⟨next, run, _, _, fits⟩ := consume_sample_exact session drawn sample
  refine ⟨next, run, ?_⟩
  intro target
  rw [fits target]
  constructor
  · rintro ⟨source, previous, output, step⟩
    obtain ⟨completed, consumed, _, _, richFits⟩ :=
      consume_exact session drawn ⟨output, sample.stage, sample.lean⟩
    exact ⟨output, completed, consumed, (richFits target).mpr ⟨source, previous, step⟩⟩
  · rintro ⟨output, completed, consumed, present⟩
    obtain ⟨actual, run, _, _, richFits⟩ :=
      consume_exact session drawn ⟨output, sample.stage, sample.lean⟩
    have equal : actual = completed := Result.ok.inj (run.symm.trans consumed)
    rw [equal] at richFits
    obtain ⟨source, previous, step⟩ := (richFits target).mp present
    exact ⟨source, previous, output, step⟩

abbrev SampleEvent := Option Pull × Sample

def eraseEvents (events : List Event) : List SampleEvent :=
  events.map fun (drawn, report) => (drawn, eraseReport report)

/-- Finite execution calls the extracted erased consumer at each supplied
    occasion, without choosing an applied pull or a model. -/
def followSamples (session : Session) : List SampleEvent → Result Session
  | [] => ok session
  | (drawn, sample) :: rest => do
    let next ← delayed_evidence.consume_sample session drawn sample
    followSamples next rest

def SamplePaths (model : Model) (row : Triad) (initial : AugmentedState → Prop) :
    List SampleEvent → AugmentedState → Prop
  | [], state => initial state
  | (drawn, sample) :: rest, state =>
    SamplePaths model row (fun target => ∃ source, initial source ∧
      ErasedStep model row drawn sample.stage sample.lean source target) rest state

private theorem follow_samples_exact (events : List SampleEvent) (session : Session)
    (initial : AugmentedState → Prop)
    (represented : ∀ state, Contains session.belief state ↔ initial state) :
    ∃ final, followSamples session events = ok final ∧
      final.model = session.model ∧ final.row = session.row ∧
      ∀ state, Contains final.belief state ↔
        SamplePaths session.model session.row initial events state := by
  induction events generalizing session initial with
  | nil => exact ⟨session, rfl, rfl, rfl, represented⟩
  | cons event rest ih =>
    obtain ⟨drawn, sample⟩ := event
    obtain ⟨next, consumed, sameModel, sameRow, fits⟩ := consume_sample_exact session drawn sample
    let advanced : AugmentedState → Prop := fun target => ∃ source, initial source ∧
      ErasedStep session.model session.row drawn sample.stage sample.lean source target
    have nextRepresents (target : AugmentedState) : Contains next.belief target ↔ advanced target := by
      rw [fits target]
      exact exists_congr (fun source => and_congr (represented source) Iff.rfl)
    obtain ⟨final, followed, finalModel, finalRow, finalFits⟩ := ih next advanced nextRepresents
    refine ⟨final, ?_, finalModel.trans sameModel, finalRow.trans sameRow, ?_⟩
    · simp only [followSamples, consumed, bind_tc_ok, followed]
    · intro state
      simpa only [SamplePaths, sameModel, sameRow, advanced] using finalFits state

/-- Every finite erased prefix has exactly the paths of one fixed model,
    triad, initial old sample, and supplied applied-pull/sample sequence. -/
theorem sample_prefix_exact (model : Model) (row : Triad) (sample : State)
    (events : List SampleEvent) :
    ∃ final,
      (do let session ← delayed_evidence.initial model row sample
          followSamples session events) = ok final ∧
      final.model = model ∧ final.row = row ∧
      ∀ state, Contains final.belief state ↔
        SamplePaths model row (fun start => start.old = sample) events state := by
  obtain ⟨session, started, sameModel, sameRow, represented, _⟩ := initial_exact model row sample
  obtain ⟨final, followed, finalModel, finalRow, fits⟩ :=
    follow_samples_exact events session (fun start => start.old = sample) represented
  refine ⟨final, ?_, finalModel.trans sameModel, finalRow.trans sameRow, ?_⟩
  · simp only [started, bind_tc_ok, followed]
  · intro state
    simpa only [sameModel, sameRow] using fits state

private theorem paths_included (model : Model) (row : Triad) (events : List Event)
    (left right : AugmentedState → Prop) (included : ∀ state, left state → right state) :
    ∀ state, Paths model row left events state →
      SamplePaths model row right (eraseEvents events) state := by
  induction events generalizing left right with
  | nil => exact included
  | cons event rest ih =>
    obtain ⟨drawn, report⟩ := event
    apply ih
    rintro target ⟨source, present, step⟩
    exact ⟨source, included source present, report.output, step⟩

private theorem paths_origin (model : Model) (row : Triad) (events : List Event)
    (initial : AugmentedState → Prop) (state : AugmentedState)
    (present : Paths model row initial events state) : ∃ source, initial source := by
  induction events generalizing initial with
  | nil => exact ⟨state, present⟩
  | cons event rest ih =>
    obtain ⟨target, source, previous, _⟩ := ih _ present
    exact ⟨source, previous⟩

private theorem paths_same_current (model : Model) (row : Triad) (events : List Event)
    (left right : AugmentedState → Prop)
    (same : ∀ current, marginal left current ↔ marginal right current)
    (inhabited : ∃ state, Paths model row left events state) :
    ∀ current, marginal (Paths model row left events) current ↔
      marginal (SamplePaths model row right (eraseEvents events)) current := by
  induction events generalizing left right with
  | nil => exact same
  | cons event rest ih =>
    obtain ⟨drawn, report⟩ := event
    let rich : AugmentedState → Prop := fun target => ∃ source, left source ∧
      Step model row drawn report source target
    let erased : AugmentedState → Prop := fun target => ∃ source, right source ∧
      ErasedStep model row drawn report.stage report.lean source target
    have nextInhabited : ∃ state, Paths model row rich rest state := inhabited
    obtain ⟨state, present⟩ := nextInhabited
    obtain ⟨target, source, previous, step⟩ := paths_origin model row rest rich state present
    have nextSame := (image_same_current model row drawn report left right same
      ⟨source, target, previous, step⟩).1
    exact ih rich erased nextSame ⟨state, present⟩

/-- At every finite prefix the richer joint relation is included in its erased
    counterpart, unconditionally. If the richer history has a path, their
    current projections agree and every actual query has the same tag.
    Refutation evidence itself is deliberately not equated. -/
theorem prefix_comparison (model : Model) (row : Triad) (sample : State)
    (events : List Event) :
    ∃ rich erased,
      (do let session ← delayed_evidence.initial model row sample
          follow session events) = ok rich ∧
      (do let session ← delayed_evidence.initial model row sample
          followSamples session (eraseEvents events)) = ok erased ∧
      Included rich.belief erased.belief ∧
      (Nonempty rich.belief → SameCurrent rich.belief erased.belief ∧
        ∀ drawn,
          (delayed_evidence.query rich drawn = ok .Established ↔
            delayed_evidence.query erased drawn = ok .Established) ∧
          (delayed_evidence.query rich drawn = ok .InconsistentHistory ↔
            delayed_evidence.query erased drawn = ok .InconsistentHistory) ∧
          ∃ richResult erasedResult,
            delayed_evidence.query rich drawn = ok richResult ∧
            delayed_evidence.query erased drawn = ok erasedResult ∧
            assessmentTag richResult = assessmentTag erasedResult) := by
  obtain ⟨rich, richRun, _, richRow, richFits⟩ := prefix_exact model row sample events
  obtain ⟨erased, erasedRun, _, erasedRow, erasedFits⟩ :=
    sample_prefix_exact model row sample (eraseEvents events)
  refine ⟨rich, erased, richRun, erasedRun, ?_, ?_⟩
  · intro state present
    exact (erasedFits state).mpr
      (paths_included model row events _ _ (fun _ h => h) state ((richFits state).mp present))
  · intro inhabited
    have compatible : ∃ state, Paths model row (fun start => start.old = sample) events state :=
      (exists_congr richFits).mp inhabited
    have projected := paths_same_current model row events _ _ (fun _ => Iff.rfl) compatible
    have same : SameCurrent rich.belief erased.belief := fun current =>
      (exists_congr (fun old => richFits ⟨old, current⟩)).trans
        ((projected current).trans (exists_congr (fun old => erasedFits ⟨old, current⟩)).symm)
    exact ⟨same, query_same_current rich erased (richRow.trans erasedRow.symm) same⟩

private theorem lean_equality_value (left right : State) :
    leanEq left right = ok (decide (left = right)) := by
  cases left <;> cases right <;>
    simp [leanEq, delayed_evidence.ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».Insts.«CoreCmpPartialEqἨθικὴΚατάστασις».eq,
      read_discriminant, ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».read_discriminant]

private theorem initial_mean_value (model : Model) (row : Triad) :
    delayed_evidence.initial model row .«Μέσον» = ok
      ⟨model, row, ⟨⟨false, false, false⟩, ⟨true, true, true⟩, ⟨false, false, false⟩⟩⟩ := by
  simp [delayed_evidence.initial, lean_equality_value, delayed_evidence.constant_row]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem sample_example_runs :
    delayed_evidence.consume_sample
      ⟨.Disturbed, .«Ἀλήθεια», ⟨⟨false, false, false⟩, ⟨true, true, true⟩, ⟨false, false, false⟩⟩⟩
      none ⟨.Now, .«Μέσον»⟩ = ok
      ⟨.Disturbed, .«Ἀλήθεια», ⟨⟨false, true, false⟩, ⟨false, true, false⟩, ⟨false, true, false⟩⟩⟩ ∧
    delayed_evidence.consume_sample
      ⟨.Frozen, .«Ἀλήθεια», ⟨⟨false, false, false⟩, ⟨true, true, true⟩, ⟨false, false, false⟩⟩⟩
      none ⟨.OneBack, .«Μέσον»⟩ = ok
      ⟨.Frozen, .«Ἀλήθεια», ⟨⟨false, false, false⟩, ⟨false, true, false⟩, ⟨false, false, false⟩⟩⟩ ∧
    delayed_evidence.consume
      ⟨.Disturbed, .«Ἀλήθεια», ⟨⟨false, false, false⟩, ⟨true, true, true⟩, ⟨false, false, false⟩⟩⟩
      none ⟨.«Ἀλαζονεία», .Now, .«Μέσον»⟩ = ok
      ⟨.Disturbed, .«Ἀλήθεια», ⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, true, false⟩⟩⟩ ∧
    delayed_evidence.consume
      ⟨.Frozen, .«Ἀλήθεια», ⟨⟨false, false, false⟩, ⟨true, true, true⟩, ⟨false, false, false⟩⟩⟩
      none ⟨.«Ἀλαζονεία», .OneBack, .«Μέσον»⟩ = ok
      ⟨.Frozen, .«Ἀλήθεια», ⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩⟩⟩ := by
    simp [delayed_evidence.consume_sample, delayed_evidence.consume, delayed_evidence.update_sample,
      delayed_evidence.update, delayed_evidence.update_row, delayed_evidence.successor,
      delayed_evidence.current_possible, delayed_evidence.member, delayed_evidence.transition,
      delayed_evidence.model_admits, delayed_evidence.realize, delayed_evidence.union_belief,
      delayed_evidence.union_row, bind_tc_ok, lean_equality_value,
      ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».read_discriminant,
      ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».Insts.«CoreCmpPartialEqἨθικὸνΦάσμα».eq,
      ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς».«κατὰ_κατάστασιν»,
      ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς».«θέσεις»,
      ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«κατάστασις»,
      ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«πραγματοῦσθαι_κατὰ_ἦθος»,
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι»]

/-- A reachable disturbed current sample has equal current projections but
    different joint relations and different actual refutation witnesses.
    The reported high output restricts the application lean; erasure admits
    all three application leans that can reach the sampled mean. -/
theorem disturbed_joint_and_refutation_differ :
    ∃ initial rich erased,
      delayed_evidence.initial .Disturbed .«Ἀλήθεια» .«Μέσον» = ok initial ∧
      delayed_evidence.consume initial none ⟨.«Ἀλαζονεία», .Now, .«Μέσον»⟩ = ok rich ∧
      delayed_evidence.consume_sample initial none ⟨.Now, .«Μέσον»⟩ = ok erased ∧
      Contains erased.belief ⟨.«Ἔλλειψις», .«Μέσον»⟩ ∧
      ¬ Contains rich.belief ⟨.«Ἔλλειψις», .«Μέσον»⟩ ∧
      delayed_evidence.query rich (some .«ΠρὸςἜλλειψιν») =
        ok (.AdmittedRefutation ⟨.«Ὑπερβολή», .«Μέσον»⟩) ∧
      delayed_evidence.query erased (some .«ΠρὸςἜλλειψιν») =
        ok (.AdmittedRefutation ⟨.«Ἔλλειψις», .«Μέσον»⟩) := by
  let emptyRow : LeanSet := ⟨false, false, false⟩
  let middleRow : LeanSet := ⟨false, true, false⟩
  let fullRow : LeanSet := ⟨true, true, true⟩
  let initial : Session := ⟨.Disturbed, .«Ἀλήθεια», ⟨emptyRow, fullRow, emptyRow⟩⟩
  let rich : Session := ⟨.Disturbed, .«Ἀλήθεια», ⟨emptyRow, emptyRow, middleRow⟩⟩
  let erased : Session := ⟨.Disturbed, .«Ἀλήθεια», ⟨middleRow, middleRow, middleRow⟩⟩
  exact ⟨initial, rich, erased, initial_mean_value _ _, sample_example_runs.2.2.1, sample_example_runs.1,
    rfl, Bool.false_ne_true, rfl, rfl⟩

/-- Compatibility of the richer history is necessary: a one-back mean with
    zero applied pull cannot have produced the reported high output. Its
    erased sample is consistent and even establishes the zero-pull query. -/
theorem impossible_output_projection_consistent :
    ∃ initial rich erased,
      delayed_evidence.initial .Frozen .«Ἀλήθεια» .«Μέσον» = ok initial ∧
      delayed_evidence.consume initial none ⟨.«Ἀλαζονεία», .OneBack, .«Μέσον»⟩ = ok rich ∧
      delayed_evidence.consume_sample initial none ⟨.OneBack, .«Μέσον»⟩ = ok erased ∧
      delayed_evidence.query rich none = ok .InconsistentHistory ∧
      delayed_evidence.query erased none = ok .Established := by
  let emptyRow : LeanSet := ⟨false, false, false⟩
  let middleRow : LeanSet := ⟨false, true, false⟩
  let fullRow : LeanSet := ⟨true, true, true⟩
  let initial : Session := ⟨.Frozen, .«Ἀλήθεια», ⟨emptyRow, fullRow, emptyRow⟩⟩
  let rich : Session := ⟨.Frozen, .«Ἀλήθεια», ⟨emptyRow, emptyRow, emptyRow⟩⟩
  let erased : Session := ⟨.Frozen, .«Ἀλήθεια», ⟨emptyRow, middleRow, emptyRow⟩⟩
  exact ⟨initial, rich, erased, initial_mean_value _ _, sample_example_runs.2.2.2, sample_example_runs.2.1, rfl, rfl⟩

/-- info: 'Ethos.Verification.ObservationErasure.step_ignores_prior_old' does not depend on any axioms -/
#guard_msgs in
#print axioms step_ignores_prior_old
/-- info: 'Ethos.Verification.ObservationErasure.one_back_determines_output' does not depend on any axioms -/
#guard_msgs in
#print axioms one_back_determines_output
/-- info: 'Ethos.Verification.ObservationErasure.now_fixes_current' does not depend on any axioms -/
#guard_msgs in
#print axioms now_fixes_current
/-- info: 'Ethos.Verification.ObservationErasure.one_back_erasure_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms one_back_erasure_iff
/-- info: 'Ethos.Verification.ObservationErasure.query_same_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms query_same_current
/-- info: 'Ethos.Verification.ObservationErasure.forget_output_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms forget_output_exact
/-- info: 'Ethos.Verification.ObservationErasure.consume_sample_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms consume_sample_exact
/-- info: 'Ethos.Verification.ObservationErasure.consume_sample_completions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms consume_sample_completions
/-- info: 'Ethos.Verification.ObservationErasure.sample_prefix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sample_prefix_exact
/-- info: 'Ethos.Verification.ObservationErasure.prefix_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_comparison
/-- info: 'Ethos.Verification.ObservationErasure.disturbed_joint_and_refutation_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disturbed_joint_and_refutation_differ
/-- info: 'Ethos.Verification.ObservationErasure.impossible_output_projection_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms impossible_output_projection_consistent

end Ethos.Verification.ObservationErasure
