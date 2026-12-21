import Ethos.Verification.StockComposition
import DelayedEvidence.Funs

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.DelayedEvidence

open Ethos.Verification.Correction
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.ResponseReader (Brief Reading read)
open Ethos.Verification.StockComposition

/-- An applied optional pull names an undertaking branch. Absence is an actual
    zero-pull activity; desisting is a different source outcome. -/
def readingOfPull : Option Pull → Reading
  | none => .«ἌνευΠροτεινομένου»
  | some drawn => .«Ἀφέλκειν» drawn

/-- Source realization under the supplied current lean and actual applied pull.
    This introduces neither a controller nor a latent-state transition. -/
def application (aim : Spectrum) (lean : State) (drawn : Option Pull) : Result Spectrum := do
  let dragged ← CorrectionAdvice.drag lean drawn
  realize aim dragged

private theorem observations_middle_iff (result : Deliberation) (actual aim : Spectrum)
    (drawn : Option Pull) (observed : Observes result actual drawn) :
    Observes result aim drawn ↔ actual = aim := by
  constructor
  · intro middle
    exact Result.ok.inj (observed.1.symm.trans middle.1)
  · intro same
    simpa only [same] using observed

/-- The optional-pull application is exactly the actual Stock undertaking,
    including its declared pull, empty positions and zero kairos. -/
theorem application_reading_iff (aim : Spectrum) (lean : State) (drawn : Option Pull) :
    (∃ result, realizeReading (readingOfPull drawn) lean aim = ok (.«Ἐγχειρεῖν» result) ∧
      Observes result aim drawn) ↔ application aim lean drawn = ok aim := by
  cases drawn with
  | none =>
    obtain ⟨actual, result, realized, composed, observed⟩ := compose_observations lean aim
    have source : realizeReading (readingOfPull none) lean aim = ok (.«Ἐγχειρεῖν» result) := by
      simp only [readingOfPull, realizeReading,
        ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_reading, composed, bind_tc_ok]
    have applied : application aim lean none = ok actual := realized
    rw [applied, Result.ok.injEq]
    constructor
    · rintro ⟨returned, run, middle⟩
      have same : result = returned := by
        injection (Result.ok.inj (source.symm.trans run))
      subst returned
      exact (observations_middle_iff result actual aim none observed).mp middle
    · intro same
      exact ⟨result, source, (observations_middle_iff result actual aim none observed).mpr same⟩
  | some drawn =>
    obtain ⟨dragged, actual, result, dragRun, realized, source, observed⟩ :=
      realize_reading_observations lean aim drawn
    have applied : application aim lean (some drawn) = ok actual := by
      simp only [application, dragRun, realized, bind_tc_ok]
    rw [applied, Result.ok.injEq]
    constructor
    · rintro ⟨returned, run, middle⟩
      have same : result = returned := by
        injection (Result.ok.inj (source.symm.trans run))
      subst returned
      exact (observations_middle_iff result actual aim (some drawn) observed).mp middle
    · intro same
      exact ⟨result, source,
        (observations_middle_iff result actual aim (some drawn) observed).mpr same⟩

/-- The bridge is conditional on the actual same-aim reader selecting this
    applied decision. It is a helper theorem, not a whole-actor extraction. -/
theorem application_stock_iff (brief : Brief) (aim : Spectrum) (lean : State)
    (drawn : Option Pull) (selected : read brief aim = ok (readingOfPull drawn)) :
    (∃ result, realizeBrief brief lean aim = ok (.«Ἐγχειρεῖν» result) ∧
      Observes result aim drawn) ↔ application aim lean drawn = ok aim := by
  have source : realizeBrief brief lean aim = realizeReading (readingOfPull drawn) lean aim := by
    simp only [realizeBrief, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_brief,
      selected, bind_tc_ok]
  rw [source]
  exact application_reading_iff aim lean drawn

/-- A selected desist retains the exact source reason and completes no activity.
    It cannot be used as the zero-pull case of a middle guarantee. -/
theorem stock_desist_no_completion (brief : Brief) (aim : Spectrum) (lean : State)
    (selected : read brief aim = ok .«Ἀφίστασθαι») :
    realizeBrief brief lean aim = ok (.«Ἀφίστασθαι» .«ΤέλοςἈνασκεπτέον») ∧
      ¬ ∃ result, realizeBrief brief lean aim = ok (.«Ἐγχειρεῖν» result) := by
  have source : realizeBrief brief lean aim = ok (.«Ἀφίστασθαι» .«ΤέλοςἈνασκεπτέον») := by
    simp only [realizeBrief, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_brief,
      selected, bind_tc_ok,
      ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_reading]
  exact ⟨source, fun ⟨_, run⟩ => by rw [source] at run; cases run⟩

abbrev Model := delayed_evidence.Model
abbrev Stage := delayed_evidence.Stage
abbrev AugmentedState := delayed_evidence.State
abbrev LeanSet := delayed_evidence.LeanSet
abbrev Belief := delayed_evidence.Belief
abbrev Report := delayed_evidence.Report
abbrev Session := delayed_evidence.Session
abbrev Assessment := delayed_evidence.Assessment
abbrev Triad := ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς»
abbrev atState := ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς».«κατὰ_κατάστασιν»
abbrev position := ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«κατάστασις»
abbrev leanEq := delayed_evidence.ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».Insts.«CoreCmpPartialEqἨθικὴΚατάστασις».eq
abbrev spectrumEq := ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».Insts.«CoreCmpPartialEqἨθικὸνΦάσμα».eq

deriving instance DecidableEq for delayed_evidence.Model, delayed_evidence.Stage, delayed_evidence.State,
  delayed_evidence.LeanSet, delayed_evidence.Belief, delayed_evidence.Report, delayed_evidence.Session, delayed_evidence.Assessment

private theorem exists_lean (p : State → Prop) :
    (∃ lean, p lean) ↔ (p .«Μέσον» ∨ p .«Ὑπερβολή» ∨ p .«Ἔλλειψις») := by
  constructor
  · rintro ⟨lean, h⟩; cases lean
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (middle | high | low)
    · exact ⟨_, middle⟩
    · exact ⟨_, high⟩
    · exact ⟨_, low⟩

private theorem forall_lean (p : State → Prop) :
    (∀ lean, p lean) ↔ (p .«Μέσον» ∧ p .«Ὑπερβολή» ∧ p .«Ἔλλειψις») := by
  constructor
  · intro h; exact ⟨h _, h _, h _⟩
  · rintro ⟨middle, high, low⟩ lean; cases lean <;> assumption

/-- The Boolean carrier denotes a relation on the two retained stages. -/
def slot (set : LeanSet) : State → Bool
  | .«Μέσον» => set.mean
  | .«Ὑπερβολή» => set.excess
  | .«Ἔλλειψις» => set.deficiency

def oldRow (belief : Belief) : State → LeanSet
  | .«Μέσον» => belief.old_mean
  | .«Ὑπερβολή» => belief.old_excess
  | .«Ἔλλειψις» => belief.old_deficiency

def Contains (belief : Belief) (state : AugmentedState) : Prop :=
  slot (oldRow belief state.old) state.current = true

def HasCurrent (belief : Belief) (current : State) : Prop :=
  ∃ old, Contains belief ⟨old, current⟩

def Nonempty (belief : Belief) : Prop := ∃ state, Contains belief state

def Included (left right : Belief) : Prop :=
  ∀ state, Contains left state → Contains right state

private def currentFlag (belief : Belief) (current : State) : Bool :=
  slot belief.old_deficiency current || slot belief.old_mean current ||
    slot belief.old_excess current

private def nonemptyFlag (belief : Belief) : Bool :=
  currentFlag belief .«Ἔλλειψις» || currentFlag belief .«Μέσον» ||
    currentFlag belief .«Ὑπερβολή»

private theorem member_value (set : LeanSet) (lean : State) :
    delayed_evidence.member set lean = ok (slot set lean) := by
  cases lean <;> rfl

private theorem contains_value (belief : Belief) (state : AugmentedState) :
    delayed_evidence.contains belief state = ok (slot (oldRow belief state.old) state.current) := by
  obtain ⟨old, current⟩ := state
  cases old <;> cases current <;> rfl

private theorem current_value (belief : Belief) (current : State) :
    delayed_evidence.current_possible belief current = ok (currentFlag belief current) := by
  simp only [delayed_evidence.current_possible, member_value, bind_tc_ok]
  cases low : slot belief.old_deficiency current <;>
    cases middle : slot belief.old_mean current <;>
    simp [currentFlag, low, middle]

private theorem current_flag_iff (belief : Belief) (current : State) :
    currentFlag belief current = true ↔ HasCurrent belief current := by
  simp only [currentFlag, Bool.or_eq_true, HasCurrent, exists_lean, Contains, oldRow]
  tauto

private theorem nonempty_value (belief : Belief) :
    delayed_evidence.nonempty belief = ok (nonemptyFlag belief) := by
  simp only [delayed_evidence.nonempty, current_value, bind_tc_ok]
  cases low : currentFlag belief .«Ἔλλειψις» <;>
    cases middle : currentFlag belief .«Μέσον» <;>
    simp [nonemptyFlag, low, middle]

private theorem nonempty_flag_iff (belief : Belief) :
    nonemptyFlag belief = true ↔ Nonempty belief := by
  simp only [nonemptyFlag, Bool.or_eq_true, current_flag_iff]
  constructor
  · rintro ((⟨old, low⟩ | ⟨old, middle⟩) | ⟨old, high⟩)
    · exact ⟨⟨old, .«Ἔλλειψις»⟩, low⟩
    · exact ⟨⟨old, .«Μέσον»⟩, middle⟩
    · exact ⟨⟨old, .«Ὑπερβολή»⟩, high⟩
  · rintro ⟨⟨old, current⟩, present⟩
    cases current
    · exact Or.inl (Or.inr ⟨old, present⟩)
    · exact Or.inr ⟨old, present⟩
    · exact Or.inl (Or.inl ⟨old, present⟩)

/-- Source membership, marginalization and emptiness agree with the carrier's
    relational interpretation, including the empty inconsistent relation. -/
theorem membership_exact (belief : Belief) (state : AugmentedState) :
    delayed_evidence.contains belief state = ok true ↔ Contains belief state := by
  simp only [contains_value, Result.ok.injEq, Contains]

theorem current_possible_exact (belief : Belief) (current : State) :
    delayed_evidence.current_possible belief current = ok true ↔ HasCurrent belief current := by
  simp only [current_value, Result.ok.injEq, current_flag_iff]

theorem nonempty_exact (belief : Belief) :
    delayed_evidence.nonempty belief = ok true ↔ Nonempty belief := by
  simp only [nonempty_value, Result.ok.injEq, nonempty_flag_iff]

private theorem lean_eq_value (left right : State) :
    leanEq left right = ok (decide (left = right)) := by
  cases left <;> cases right <;>
    simp [leanEq, delayed_evidence.ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».Insts.«CoreCmpPartialEqἨθικὴΚατάστασις».eq,
      read_discriminant, ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».read_discriminant]

private theorem spectrum_eq_value (left right : Spectrum) :
    spectrumEq left right = ok (decide (left = right)) := by
  cases left <;> cases right <;> rfl

private theorem realization_total (row : Triad) (current : State) (drawn : Option Pull) :
    ∃ output, delayed_evidence.realize row current drawn = ok output := by
  cases drawn with
  | none => cases row <;> cases current <;> exact ⟨_, rfl⟩
  | some drawn => cases row <;> cases current <;> cases drawn <;> exact ⟨_, rfl⟩

private theorem position_total (output : Spectrum) :
    ∃ lean, position output = ok lean := by
  cases output <;> exact ⟨_, rfl⟩

/-- These are the three explicitly named experimental dynamics. They describe
    no transition of the production hidden disposition. -/
def Evolves : Model → State → State → State → Prop
  | .Frozen, current, _, next => next = current
  | .Assimilation, _, output, next => next = output
  | .Disturbed, _, output, next =>
    ∃ disturbance, CorrectionAdvice.compose output disturbance = ok next

private theorem model_exact (model : Model) (current output next : State) :
    ∃ flag, delayed_evidence.model_admits model current output next = ok flag ∧
      (flag = true ↔ Evolves model current output next) := by
  cases model <;> cases current <;> cases output <;> cases next <;>
    simp [delayed_evidence.model_admits, lean_eq_value, CorrectionAdvice.compose,
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι»,
      Evolves, exists_lean]

def sampled (stage : Stage) (target : AugmentedState) : State :=
  match stage with
  | .Now => target.current
  | .OneBack => target.old

/-- The independent step relation retains the previous application lean,
    couples the completed output to the actual source realization, applies the
    named model, and reads the declared report stage. -/
def Step (model : Model) (row : Triad) (drawn : Option Pull) (report : Report)
    (source target : AugmentedState) : Prop :=
  target.old = source.current ∧ delayed_evidence.realize row source.current drawn = ok report.output ∧
    (∃ outputLean, position report.output = ok outputLean ∧
      Evolves model source.current outputLean target.current) ∧
    report.lean = sampled report.stage target

/-- Every source transition returns normally and recognizes exactly the named
    dynamics and the report's actual stage. -/
theorem transition_exact (model : Model) (row : Triad) (source target : AugmentedState)
    (drawn : Option Pull) (report : Report) :
    ∃ flag, delayed_evidence.transition model row source target drawn report = ok flag ∧
      (flag = true ↔ Step model row drawn report source target) := by
  obtain ⟨output, realized⟩ := realization_total row source.current drawn
  obtain ⟨outputLean, projected⟩ := position_total output
  obtain ⟨admitted, modelRun, modelFits⟩ :=
    model_exact model source.current outputLean target.current
  refine ⟨decide (target.old = source.current) && decide (report.output = output) &&
    admitted && decide (report.lean = sampled report.stage target), ?_, ?_⟩
  · cases stage : report.stage <;>
      simp only [delayed_evidence.transition, realized, stage, lean_eq_value, spectrum_eq_value,
        projected, modelRun, bind_tc_ok] <;>
      (by_cases sameOld : target.old = source.current <;>
        by_cases sameOutput : report.output = output <;> cases admitted <;>
        simp [sameOld, sameOutput, sampled])
  · have flags :
        (decide (target.old = source.current) && decide (report.output = output) &&
          admitted && decide (report.lean = sampled report.stage target)) = true ↔
          target.old = source.current ∧ report.output = output ∧
            Evolves model source.current outputLean target.current ∧
            report.lean = sampled report.stage target := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, modelFits]
      tauto
    rw [flags]
    constructor
    · rintro ⟨sameOld, sameOutput, evolves, observed⟩
      refine ⟨sameOld, ?_, ⟨outputLean, ?_, evolves⟩, observed⟩
      · simpa only [sameOutput] using realized
      · simpa only [sameOutput] using projected
    · rintro ⟨sameOld, sourceOutput, ⟨reportedLean, reportProjection, evolves⟩, observed⟩
      have sameOutput : report.output = output :=
        Result.ok.inj (sourceOutput.symm.trans realized)
      have sameLean : reportedLean = outputLean := by
        rw [sameOutput] at reportProjection
        exact Result.ok.inj (reportProjection.symm.trans projected)
      subst reportedLean
      exact ⟨sameOld, sameOutput, evolves, observed⟩

private theorem successor_exact (model : Model) (row : Triad) (belief : Belief)
    (target : AugmentedState) (drawn : Option Pull) (report : Report) :
    ∃ flag, delayed_evidence.successor model row belief target drawn report = ok flag ∧
      (flag = true ↔ ∃ source, Contains belief source ∧
        Step model row drawn report source target) := by
  obtain ⟨transitionFlag, transitionRun, transitionFits⟩ :=
    transition_exact model row ⟨.«Μέσον», target.old⟩ target drawn report
  have image :
      (HasCurrent belief target.old ∧
        Step model row drawn report ⟨.«Μέσον», target.old⟩ target) ↔
      ∃ source, Contains belief source ∧ Step model row drawn report source target := by
    constructor
    · rintro ⟨⟨old, present⟩, step⟩
      exact ⟨⟨old, target.old⟩, present, step⟩
    · rintro ⟨⟨old, current⟩, present, step⟩
      have same : current = target.old := step.1.symm
      subst current
      exact ⟨⟨old, present⟩, step⟩
  refine ⟨currentFlag belief target.old && transitionFlag, ?_, ?_⟩
  · simp only [delayed_evidence.successor, current_value, bind_tc_ok]
    cases flag : currentFlag belief target.old <;> simp [transitionRun]
  · simpa only [Bool.and_eq_true, current_flag_iff, transitionFits] using image

private theorem update_row_exact (model : Model) (row : Triad) (belief : Belief)
    (old : State) (drawn : Option Pull) (report : Report) :
    ∃ next, delayed_evidence.update_row model row belief old drawn report = ok next ∧
      ∀ current, slot next current = true ↔
        ∃ source, Contains belief source ∧
          Step model row drawn report source ⟨old, current⟩ := by
  obtain ⟨low, lowRun, lowFits⟩ :=
    successor_exact model row belief ⟨old, .«Ἔλλειψις»⟩ drawn report
  obtain ⟨middle, middleRun, middleFits⟩ :=
    successor_exact model row belief ⟨old, .«Μέσον»⟩ drawn report
  obtain ⟨high, highRun, highFits⟩ :=
    successor_exact model row belief ⟨old, .«Ὑπερβολή»⟩ drawn report
  refine ⟨⟨low, middle, high⟩, ?_, ?_⟩
  · simp only [delayed_evidence.update_row, lowRun, middleRun, highRun, bind_tc_ok]
  · intro current
    cases current
    · exact middleFits
    · exact highFits
    · exact lowFits

/-- The actual fixed-size filter is exactly relational image, rather than an
    approximation or an intersection with a sample from another stage. -/
theorem update_exact (model : Model) (row : Triad) (belief : Belief)
    (drawn : Option Pull) (report : Report) :
    ∃ next, delayed_evidence.update model row belief drawn report = ok next ∧
      ∀ target, Contains next target ↔
        ∃ source, Contains belief source ∧ Step model row drawn report source target := by
  obtain ⟨low, lowRun, lowFits⟩ :=
    update_row_exact model row belief .«Ἔλλειψις» drawn report
  obtain ⟨middle, middleRun, middleFits⟩ :=
    update_row_exact model row belief .«Μέσον» drawn report
  obtain ⟨high, highRun, highFits⟩ :=
    update_row_exact model row belief .«Ὑπερβολή» drawn report
  refine ⟨⟨low, middle, high⟩, ?_, ?_⟩
  · simp only [delayed_evidence.update, lowRun, middleRun, highRun, bind_tc_ok]
  · rintro ⟨old, current⟩
    cases old
    · exact middleFits current
    · exact highFits current
    · exact lowFits current

/-- Applying the same operation/report to included prior relations preserves
    inclusion. This compares two priors at one occasion, not successive times. -/
theorem update_monotone (model : Model) (row : Triad) (left right : Belief)
    (drawn : Option Pull) (report : Report) (included : Included left right) :
    ∃ leftNext rightNext,
      delayed_evidence.update model row left drawn report = ok leftNext ∧
      delayed_evidence.update model row right drawn report = ok rightNext ∧ Included leftNext rightNext := by
  obtain ⟨leftNext, leftRun, leftFits⟩ := update_exact model row left drawn report
  obtain ⟨rightNext, rightRun, rightFits⟩ := update_exact model row right drawn report
  refine ⟨leftNext, rightNext, leftRun, rightRun, ?_⟩
  intro target present
  obtain ⟨source, oldPresent, step⟩ := (leftFits target).mp present
  exact (rightFits target).mpr ⟨source, included source oldPresent, step⟩

/-- The session wrapper retains its model and row while updating exactly the
    stored compatibility relation. Empty relations remain meaningful inputs. -/
theorem consume_exact (session : Session) (drawn : Option Pull) (report : Report) :
    ∃ next, delayed_evidence.consume session drawn report = ok next ∧
      next.model = session.model ∧ next.row = session.row ∧
      ∀ target, Contains next.belief target ↔
        ∃ source, Contains session.belief source ∧
          Step session.model session.row drawn report source target := by
  obtain ⟨belief, run, fits⟩ :=
    update_exact session.model session.row session.belief drawn report
  exact ⟨{ session with belief }, by simp only [delayed_evidence.consume, run, bind_tc_ok],
    rfl, rfl, fits⟩

private theorem witness_exact (belief : Belief) (current : State) :
    ∃ found, delayed_evidence.witness belief current = ok found ∧
      (found = none ↔ ¬ HasCurrent belief current) ∧
      ∀ state, found = some state → Contains belief state ∧ state.current = current := by
  cases low : slot belief.old_deficiency current <;>
    cases middle : slot belief.old_mean current <;>
    cases high : slot belief.old_excess current <;>
    simp [delayed_evidence.witness, member_value, low, middle, high,
      HasCurrent, exists_lean, Contains, oldRow]

private theorem spectrum_ne_value (left right : Spectrum) :
    core.cmp.PartialEq.ne.trait_default
      delayed_evidence.ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».Insts.«CoreCmpPartialEqἨθικὸνΦάσμα»
      left right = ok (decide (left ≠ right)) := by
  cases left <;> cases right <;> rfl

/-- The specified numerical objective requires a completed middle activity for
    every compatible augmented state. Empty compatibility is excluded separately. -/
def UniformMiddle (belief : Belief) (row : Triad) (drawn : Option Pull) : Prop :=
  ∀ state, Contains belief state →
    delayed_evidence.realize row state.current drawn = atState row .«Μέσον»

private theorem uniform_current_iff (belief : Belief) (row : Triad) (drawn : Option Pull) :
    UniformMiddle belief row drawn ↔
      ∀ current, HasCurrent belief current →
        delayed_evidence.realize row current drawn = atState row .«Μέσον» := by
  constructor
  · rintro all current ⟨old, present⟩
    exact all ⟨old, current⟩ present
  · intro all state present
    exact all state.current ⟨state.old, present⟩

private theorem middle_total (row : Triad) :
    ∃ target, atState row .«Μέσον» = ok target := by
  cases row <;> exact ⟨_, rfl⟩

/-- The real checker is total. Establishment is exactly a nonempty universal
    one-step claim; inconsistency is exactly empty compatibility. Every returned
    adverse witness belongs to that same relation and violates that objective. -/
theorem query_exact (session : Session) (drawn : Option Pull) :
    (∃ assessment, delayed_evidence.query session drawn = ok assessment) ∧
    (delayed_evidence.query session drawn = ok .Established ↔
      Nonempty session.belief ∧ UniformMiddle session.belief session.row drawn) ∧
    (delayed_evidence.query session drawn = ok .InconsistentHistory ↔ ¬ Nonempty session.belief) ∧
    (∀ state, delayed_evidence.query session drawn = ok (.AdmittedRefutation state) →
      Contains session.belief state ∧
        delayed_evidence.realize session.row state.current drawn ≠ atState session.row .«Μέσον») := by
  obtain ⟨target, targetRun⟩ := middle_total session.row
  obtain ⟨low, lowRun⟩ := realization_total session.row .«Ἔλλειψις» drawn
  obtain ⟨middle, middleRun⟩ := realization_total session.row .«Μέσον» drawn
  obtain ⟨high, highRun⟩ := realization_total session.row .«Ὑπερβολή» drawn
  obtain ⟨lowFound, lowWitness, lowNone, lowFits⟩ := witness_exact session.belief .«Ἔλλειψις»
  obtain ⟨middleFound, middleWitness, middleNone, middleFits⟩ := witness_exact session.belief .«Μέσον»
  obtain ⟨highFound, highWitness, highNone, highFits⟩ := witness_exact session.belief .«Ὑπερβολή»
  have uniform : UniformMiddle session.belief session.row drawn ↔
      (lowFound ≠ none → low = target) ∧
      (middleFound ≠ none → middle = target) ∧
      (highFound ≠ none → high = target) := by
    rw [uniform_current_iff, forall_lean]
    simp only [lowRun, middleRun, highRun, targetRun, Result.ok.injEq]
    classical
    tauto
  have nonempty : Nonempty session.belief ↔ nonemptyFlag session.belief = true :=
    (nonempty_flag_iff session.belief).symm
  rw [uniform, nonempty]
  simp only [delayed_evidence.query, nonempty_value, targetRun, lowRun, middleRun, highRun,
    spectrum_ne_value, lowWitness, middleWitness, highWitness, bind_tc_ok]
  cases populated : nonemptyFlag session.belief <;>
    by_cases lowGood : low = target <;>
    by_cases middleGood : middle = target <;>
    by_cases highGood : high = target <;>
    cases lowFound <;> cases middleFound <;> cases highFound <;>
    simp_all

/-- Initialization keeps the sampled old lean and admits every startup current
    lean. The fixed operational model starts after that unrestricted change. -/
theorem initial_exact (model : Model) (row : Triad) (sample : State) :
    ∃ session, delayed_evidence.initial model row sample = ok session ∧
      session.model = model ∧ session.row = row ∧
      (∀ state, Contains session.belief state ↔ state.old = sample) ∧
      Nonempty session.belief := by
  let belief : Belief :=
    ⟨⟨decide (sample = .«Ἔλλειψις»), decide (sample = .«Ἔλλειψις»), decide (sample = .«Ἔλλειψις»)⟩,
      ⟨decide (sample = .«Μέσον»), decide (sample = .«Μέσον»), decide (sample = .«Μέσον»)⟩,
      ⟨decide (sample = .«Ὑπερβολή»), decide (sample = .«Ὑπερβολή»), decide (sample = .«Ὑπερβολή»)⟩⟩
  have represented (state : AugmentedState) : Contains belief state ↔ state.old = sample := by
    obtain ⟨old, current⟩ := state
    cases old <;> cases current <;> simp [Contains, oldRow, slot, belief, eq_comm]
  refine ⟨⟨model, row, belief⟩, ?_, rfl, rfl, represented, ?_⟩
  · simp only [delayed_evidence.initial, lean_eq_value, delayed_evidence.constant_row, bind_tc_ok]
    rfl
  · exact ⟨⟨sample, .«Μέσον»⟩, (represented _).mpr rfl⟩

abbrev Event := Option Pull × Report

/-- A finite recorded prefix is evaluated by composing the actual Rust consume
    function. Operations are supplied; this chooses no policy. -/
def follow (session : Session) : List Event → Result Session
  | [] => ok session
  | (drawn, report) :: rest => do
    let next ← delayed_evidence.consume session drawn report
    follow next rest

/-- Relational paths under one fixed model and row, from the supplied initial
    compatibility relation. This is a proposition, not a second analyzer. -/
def Paths (model : Model) (row : Triad) (initial : AugmentedState → Prop) :
    List Event → AugmentedState → Prop
  | [], state => initial state
  | (drawn, report) :: rest, state =>
    Paths model row (fun target => ∃ source, initial source ∧
      Step model row drawn report source target) rest state

private theorem follow_exact (events : List Event) (session : Session)
    (initial : AugmentedState → Prop)
    (represented : ∀ state, Contains session.belief state ↔ initial state) :
    ∃ final, follow session events = ok final ∧
      final.model = session.model ∧ final.row = session.row ∧
      ∀ state, Contains final.belief state ↔ Paths session.model session.row initial events state := by
  induction events generalizing session initial with
  | nil => exact ⟨session, rfl, rfl, rfl, represented⟩
  | cons event rest ih =>
    obtain ⟨drawn, report⟩ := event
    obtain ⟨next, consumed, sameModel, sameRow, fits⟩ := consume_exact session drawn report
    let advanced : AugmentedState → Prop := fun target =>
      ∃ source, initial source ∧ Step session.model session.row drawn report source target
    have nextRepresents (target : AugmentedState) : Contains next.belief target ↔ advanced target := by
      rw [fits target]
      exact exists_congr (fun source => and_congr (represented source) Iff.rfl)
    obtain ⟨final, followed, finalModel, finalRow, finalFits⟩ :=
      ih next advanced nextRepresents
    refine ⟨final, ?_, finalModel.trans sameModel, finalRow.trans sameRow, ?_⟩
    · simp only [follow, consumed, bind_tc_ok, followed]
    · intro state
      simpa only [Paths, sameModel, sameRow, advanced] using finalFits state

/-- For every finite recorded prefix, the actual filter contains exactly the
    admitted paths from initialization. No successful-run premise is needed. -/
theorem prefix_exact (model : Model) (row : Triad) (sample : State) (events : List Event) :
    ∃ final,
      (do let session ← delayed_evidence.initial model row sample
          follow session events) = ok final ∧
      final.model = model ∧ final.row = row ∧
      ∀ state, Contains final.belief state ↔
        Paths model row (fun start => start.old = sample) events state := by
  obtain ⟨session, started, sameModel, sameRow, represented, _⟩ := initial_exact model row sample
  obtain ⟨final, followed, finalModel, finalRow, fits⟩ :=
    follow_exact events session (fun start => start.old = sample) represented
  refine ⟨final, ?_, finalModel.trans sameModel, finalRow.trans sameRow, ?_⟩
  · simp only [started, bind_tc_ok, followed]
  · intro state
    simpa only [sameModel, sameRow] using fits state

/-- Realizable prefixes have nonempty compatibility, while inconsistent prefixes
    take the source checker's distinct inconsistency branch. -/
theorem prefix_nonvacuity (model : Model) (row : Triad) (sample : State) (events : List Event) :
    ∃ final,
      (do let session ← delayed_evidence.initial model row sample
          follow session events) = ok final ∧
      (Nonempty final.belief ↔
        ∃ state, Paths model row (fun start => start.old = sample) events state) ∧
      ∀ drawn, delayed_evidence.query final drawn = ok .InconsistentHistory ↔
        ¬ ∃ state, Paths model row (fun start => start.old = sample) events state := by
  obtain ⟨final, run, _, _, represented⟩ := prefix_exact model row sample events
  have inhabited : Nonempty final.belief ↔
      ∃ state, Paths model row (fun start => start.old = sample) events state :=
    exists_congr represented
  refine ⟨final, run, inhabited, ?_⟩
  intro drawn
  exact (query_exact final drawn).2.2.1.trans (not_congr inhabited)

/-- The unique current lean cancelled by each actual optional pull. -/
def cancellingLean : Option Pull → State
  | none => .«Μέσον»
  | some .«ΠρὸςἜλλειψιν» => .«Ὑπερβολή»
  | some .«ΠρὸςὙπερβολήν» => .«Ἔλλειψις»

private def cancellingPull : State → Option Pull
  | .«Μέσον» => none
  | .«Ὑπερβολή» => some .«ΠρὸςἜλλειψιν»
  | .«Ἔλλειψις» => some .«ΠρὸςὙπερβολήν»

/-- Every triadic catalogue middle has the same exact single-lean application
    fiber, including the zero-pull activity. -/
theorem middle_fiber (row : Triad) (current : State) (drawn : Option Pull) :
    delayed_evidence.realize row current drawn = atState row .«Μέσον» ↔
      current = cancellingLean drawn := by
  cases drawn with
  | none => cases row <;> cases current <;> decide
  | some drawn => cases row <;> cases current <;> cases drawn <;> decide

/-- The exact intersection criterion: one applied pull works throughout the
    relation exactly when every possible current lean is its cancelling lean. -/
theorem uniform_middle_iff (belief : Belief) (row : Triad) (drawn : Option Pull) :
    UniformMiddle belief row drawn ↔
      ∀ state, Contains belief state → state.current = cancellingLean drawn := by
  simp only [UniformMiddle, middle_fiber]

/-- A common exact pull exists precisely for a nonempty singleton current
    marginal. The retained historical component may still be ambiguous. -/
theorem common_exact_pull (belief : Belief) (row : Triad) (inhabited : Nonempty belief) :
    (∃ drawn, UniformMiddle belief row drawn) ↔
      ∃ current, HasCurrent belief current ∧
        ∀ state, Contains belief state → state.current = current := by
  constructor
  · rintro ⟨drawn, uniform⟩
    obtain ⟨state, present⟩ := inhabited
    have same := (uniform_middle_iff belief row drawn).mp uniform state present
    refine ⟨cancellingLean drawn, ?_, (uniform_middle_iff belief row drawn).mp uniform⟩
    exact ⟨state.old, by simpa only [← same] using present⟩
  · rintro ⟨current, _, singleton⟩
    refine ⟨cancellingPull current, (uniform_middle_iff belief row _).mpr ?_⟩
    intro state present
    have cancels : cancellingLean (cancellingPull current) = current := by cases current <;> rfl
    exact (singleton state present).trans cancels.symm

/-- Additional same-occasion possibilities can only remove uniformly valid
    pulls. This is information order, not an assertion about state evolution. -/
theorem uniform_antitone (left right : Belief) (row : Triad) (drawn : Option Pull)
    (included : Included left right) :
    UniformMiddle right row drawn → UniformMiddle left row drawn := by
  intro uniform state present
  exact uniform state (included state present)

private theorem pilot_application_eq (row : Triad) (current : State) (drawn : Option Pull)
    (target : Spectrum) (canonical : atState row .«Μέσον» = ok target) :
    delayed_evidence.realize row current drawn = application target current drawn := by
  cases row <;> cases canonical <;> cases drawn with
  | none => cases current <;> rfl
  | some drawn => cases current <;> cases drawn <;> rfl

/-- When the real same-aim reader selects this applied optional pull, the
    source-checked universal application claim is exactly a universal Stock
    undertaking with all four actual result observations. -/
theorem query_stock_iff (session : Session) (drawn : Option Pull) (brief : Brief)
    (target : Spectrum) (canonical : atState session.row .«Μέσον» = ok target)
    (selected : read brief target = ok (readingOfPull drawn)) :
    delayed_evidence.query session drawn = ok .Established ↔
      Nonempty session.belief ∧ ∀ state, Contains session.belief state →
        ∃ result, realizeBrief brief state.current target = ok (.«Ἐγχειρεῖν» result) ∧
          Observes result target drawn := by
  rw [(query_exact session drawn).2.1]
  constructor
  · rintro ⟨inhabited, uniform⟩
    refine ⟨inhabited, ?_⟩
    intro state present
    apply (application_stock_iff brief target state.current drawn selected).mpr
    have realized := uniform state present
    rwa [pilot_application_eq session.row state.current drawn target canonical, canonical] at realized
  · rintro ⟨inhabited, uniform⟩
    refine ⟨inhabited, ?_⟩
    intro state present
    have realized := (application_stock_iff brief target state.current drawn selected).mp
      (uniform state present)
    rwa [pilot_application_eq session.row state.current drawn target canonical, canonical]

/-- Consistent narrowing at a fixed occasion preserves an established decision.
    The two session models need not agree because no transition is taken here. -/
theorem established_under_narrowing (left right : Session) (drawn : Option Pull)
    (sameRow : left.row = right.row) (included : Included left.belief right.belief)
    (inhabited : Nonempty left.belief)
    (established : delayed_evidence.query right drawn = ok .Established) :
    delayed_evidence.query left drawn = ok .Established := by
  apply (query_exact left drawn).2.1.mpr
  have uniform := (query_exact right drawn).2.1.mp established |>.2
  rw [← sameRow] at uniform
  exact ⟨inhabited, uniform_antitone left.belief right.belief left.row drawn included uniform⟩

/-- A completed compensated activity followed by one-back reporting leaves
    both unchanged excess and a changed mean compatible in the disturbed model.
    The same old pull then succeeds in one admitted state and overshoots in the
    other, whose zero-pull baseline is middle. This is a reachable witness. -/
theorem delayed_stale_witness :
    ∃ initial after,
      delayed_evidence.initial .Disturbed .«Ἀλήθεια» .«Ὑπερβολή» = ok initial ∧
      delayed_evidence.consume initial (some .«ΠρὸςἜλλειψιν»)
        ⟨.«Ἀλήθεια», .OneBack, .«Ὑπερβολή»⟩ = ok after ∧
      Contains after.belief ⟨.«Ὑπερβολή», .«Ὑπερβολή»⟩ ∧
      Contains after.belief ⟨.«Ὑπερβολή», .«Μέσον»⟩ ∧
      delayed_evidence.realize .«Ἀλήθεια» .«Ὑπερβολή» (some .«ΠρὸςἜλλειψιν») = ok .«Ἀλήθεια» ∧
      delayed_evidence.realize .«Ἀλήθεια» .«Μέσον» (some .«ΠρὸςἜλλειψιν») = ok .«Εἰρωνεία» ∧
      delayed_evidence.realize .«Ἀλήθεια» .«Μέσον» none = ok .«Ἀλήθεια» ∧
      delayed_evidence.query after (some .«ΠρὸςἜλλειψιν») ≠ ok .Established := by
  obtain ⟨initial, started, initialModel, initialRow, initialFits, _⟩ :=
    initial_exact .Disturbed .«Ἀλήθεια» .«Ὑπερβολή»
  let report : Report := ⟨.«Ἀλήθεια», .OneBack, .«Ὑπερβολή»⟩
  obtain ⟨after, consumed, _, afterRow, afterFits⟩ :=
    consume_exact initial (some .«ΠρὸςἜλλειψιν») report
  have previous : Contains initial.belief ⟨.«Ὑπερβολή», .«Ὑπερβολή»⟩ :=
    (initialFits _).mpr rfl
  have unchanged : Step initial.model initial.row (some .«ΠρὸςἜλλειψιν») report
      ⟨.«Ὑπερβολή», .«Ὑπερβολή»⟩ ⟨.«Ὑπερβολή», .«Ὑπερβολή»⟩ := by
    rw [initialModel, initialRow]
    exact ⟨rfl, rfl, ⟨.«Μέσον», rfl, ⟨.«Ὑπερβολή», rfl⟩⟩, rfl⟩
  have changed : Step initial.model initial.row (some .«ΠρὸςἜλλειψιν») report
      ⟨.«Ὑπερβολή», .«Ὑπερβολή»⟩ ⟨.«Ὑπερβολή», .«Μέσον»⟩ := by
    rw [initialModel, initialRow]
    exact ⟨rfl, rfl, ⟨.«Μέσον», rfl, ⟨.«Μέσον», rfl⟩⟩, rfl⟩
  have retained := (afterFits ⟨.«Ὑπερβολή», .«Ὑπερβολή»⟩).mpr ⟨_, previous, unchanged⟩
  have shifted := (afterFits ⟨.«Ὑπερβολή», .«Μέσον»⟩).mpr ⟨_, previous, changed⟩
  refine ⟨initial, after, started, consumed, retained, shifted, rfl, rfl, rfl, ?_⟩
  intro established
  have uniform := (query_exact after (some .«ΠρὸςἜλλειψιν»)).2.1.mp established |>.2
  have impossible := uniform ⟨.«Ὑπερβολή», .«Μέσον»⟩ shifted
  rw [afterRow.trans initialRow] at impossible
  change ok (.«Εἰρωνεία» : Spectrum) = ok .«Ἀλήθεια» at impossible
  cases impossible

/-- info: 'Ethos.Verification.DelayedEvidence.application_reading_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms application_reading_iff
/-- info: 'Ethos.Verification.DelayedEvidence.application_stock_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms application_stock_iff
/-- info: 'Ethos.Verification.DelayedEvidence.stock_desist_no_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stock_desist_no_completion
/-- info: 'Ethos.Verification.DelayedEvidence.membership_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms membership_exact
/-- info: 'Ethos.Verification.DelayedEvidence.current_possible_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms current_possible_exact
/-- info: 'Ethos.Verification.DelayedEvidence.nonempty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonempty_exact
/-- info: 'Ethos.Verification.DelayedEvidence.transition_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transition_exact
/-- info: 'Ethos.Verification.DelayedEvidence.update_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms update_exact
/-- info: 'Ethos.Verification.DelayedEvidence.update_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms update_monotone
/-- info: 'Ethos.Verification.DelayedEvidence.consume_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms consume_exact
/-- info: 'Ethos.Verification.DelayedEvidence.query_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms query_exact
/-- info: 'Ethos.Verification.DelayedEvidence.initial_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial_exact
/-- info: 'Ethos.Verification.DelayedEvidence.prefix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_exact
/-- info: 'Ethos.Verification.DelayedEvidence.prefix_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_nonvacuity
/-- info: 'Ethos.Verification.DelayedEvidence.middle_fiber' does not depend on any axioms -/
#guard_msgs in
#print axioms middle_fiber
/-- info: 'Ethos.Verification.DelayedEvidence.uniform_middle_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms uniform_middle_iff
/-- info: 'Ethos.Verification.DelayedEvidence.common_exact_pull' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms common_exact_pull
/-- info: 'Ethos.Verification.DelayedEvidence.uniform_antitone' does not depend on any axioms -/
#guard_msgs in
#print axioms uniform_antitone
/-- info: 'Ethos.Verification.DelayedEvidence.query_stock_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms query_stock_iff
/-- info: 'Ethos.Verification.DelayedEvidence.established_under_narrowing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms established_under_narrowing
/-- info: 'Ethos.Verification.DelayedEvidence.delayed_stale_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delayed_stale_witness

end Ethos.Verification.DelayedEvidence
