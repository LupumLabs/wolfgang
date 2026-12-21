import Ethos.Verification.ObservationErasure

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.Regulation

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence
open Ethos.Verification.ObservationErasure

/-- A deterministic causal undertaking policy sees its startup sample and
    completed public history. The optional pull never denotes desisting. -/
abbrev RichPolicy := State → List Event → Option Pull

/-- Every natural-numbered round completes a source realization, advances
    under one fixed model, and delivers one stage-bound report before the next
    choice. Hidden states constrain the run; they are not policy inputs. -/
structure Run (model : Model) (row : Triad) (policy : RichPolicy) (startup : State) where
  states : Nat → AugmentedState
  reports : Nat → Report
  history : Nat → List Event
  initial_old : (states 0).old = startup
  initial_history : history 0 = []
  next_history : ∀ n, history (n + 1) =
    history n ++ [(policy startup (history n), reports n)]
  step : ∀ n, Step model row (policy startup (history n)) (reports n)
    (states n) (states (n + 1))

/-- Goodness concerns the completed output of this activity, not a latent
    disposition or the mere absence of a completed bad activity. -/
def GoodAt {model : Model} {row : Triad} {policy : RichPolicy} {startup : State}
    (run : Run model row policy startup) (n : Nat) : Prop :=
  ok (run.reports n).output = atState row .«Μέσον»

/-- The reported output is the actual source undertaking output of its round. -/
theorem good_iff_application {model : Model} {row : Triad} {policy : RichPolicy}
    {startup : State} (run : Run model row policy startup) (n : Nat) :
    GoodAt run n ↔ delayed_evidence.realize row (run.states n).current
      (policy startup (run.history n)) = atState row .«Μέσον» := by
  rw [(run.step n).2.1]
  rfl

/-- These two operational laws are separate known experiments. -/
def KnownLaw (model : Model) : Prop := model = .Frozen ∨ model = .Assimilation

/-- Source-realization determinism propagates equal application leans to
    equal successor leans under either known law. -/
theorem known_successor_current (model : Model) (known : KnownLaw model) (row : Triad)
    (drawn : Option Pull) (leftReport rightReport : Report)
    (leftSource rightSource leftTarget rightTarget : AugmentedState)
    (same : leftSource.current = rightSource.current)
    (left : Step model row drawn leftReport leftSource leftTarget)
    (right : Step model row drawn rightReport rightSource rightTarget) :
    leftTarget.current = rightTarget.current := by
  have sameOutput : leftReport.output = rightReport.output := by
    have realized := left.2.1
    rw [same] at realized
    exact Result.ok.inj (realized.symm.trans right.2.1)
  obtain ⟨leftLean, leftProjection, leftEvolution⟩ := left.2.2.1
  obtain ⟨rightLean, rightProjection, rightEvolution⟩ := right.2.2.1
  have sameLean : leftLean = rightLean := by
    rw [sameOutput] at leftProjection
    exact Result.ok.inj (leftProjection.symm.trans rightProjection)
  rcases known with frozen | assimilation
  · subst model
    exact leftEvolution.trans (same.trans rightEvolution.symm)
  · subst model
    exact leftEvolution.trans (sameLean.trans rightEvolution.symm)

/-- A current report identifies the successor directly. A one-back report
    identifies its application lean, and the known law and applied pull then
    reconstruct that same successor. No completed output is needed here. -/
theorem sample_identifies_current (model : Model) (known : KnownLaw model) (row : Triad)
    (drawn : Option Pull) (sample : Sample)
    (leftSource rightSource leftTarget rightTarget : AugmentedState)
    (left : ErasedStep model row drawn sample.stage sample.lean leftSource leftTarget)
    (right : ErasedStep model row drawn sample.stage sample.lean rightSource rightTarget) :
    leftTarget.current = rightTarget.current := by
  obtain ⟨leftOutput, left⟩ := left
  obtain ⟨rightOutput, right⟩ := right
  cases stage : sample.stage with
  | Now =>
    exact (now_fixes_current model row drawn _ _ _ stage left).trans
      (now_fixes_current model row drawn _ _ _ stage right).symm
  | OneBack =>
    have leftObserved : sample.lean = leftSource.current := by
      simpa only [stage, sampled, left.1] using left.2.2.2
    have rightObserved : sample.lean = rightSource.current := by
      simpa only [stage, sampled, right.1] using right.2.2.2
    exact known_successor_current model known row drawn _ _ _ _ _ _
      (leftObserved.symm.trans rightObserved) left right

/-- Both observers consume the same real episode. The sample observer alone
    erases its completed output before invoking the extracted consumer. -/
inductive Observer where
  | rich
  | sample

def consumeObserved : Observer → Session → Option Pull → Report → Result Session
  | .rich, session, drawn, report => delayed_evidence.consume session drawn report
  | .sample, session, drawn, report =>
    delayed_evidence.consume_sample session drawn (eraseReport report)

def VisibleStep : Observer → Model → Triad → Option Pull → Report →
    AugmentedState → AugmentedState → Prop
  | .rich, model, row, drawn, report, source, target => Step model row drawn report source target
  | .sample, model, row, drawn, report, source, target =>
    ErasedStep model row drawn report.stage report.lean source target

private theorem step_visible (observer : Observer) (model : Model) (row : Triad)
    (drawn : Option Pull) (report : Report) (source target : AugmentedState)
    (step : Step model row drawn report source target) :
    VisibleStep observer model row drawn report source target := by
  cases observer
  · exact step
  · exact ⟨report.output, step⟩

private theorem visible_erased (observer : Observer) (model : Model) (row : Triad)
    (drawn : Option Pull) (report : Report) (source target : AugmentedState)
    (step : VisibleStep observer model row drawn report source target) :
    ErasedStep model row drawn report.stage report.lean source target := by
  cases observer
  · exact ⟨report.output, step⟩
  · exact step

/-- This common interface reuses the two actual consumers, including their
    exact relation rather than merely a safety-preserving overapproximation. -/
theorem consume_observed_exact (observer : Observer) (session : Session)
    (drawn : Option Pull) (report : Report) :
    ∃ next, consumeObserved observer session drawn report = ok next ∧
      next.model = session.model ∧ next.row = session.row ∧
      ∀ target, Contains next.belief target ↔ ∃ source, Contains session.belief source ∧
        VisibleStep observer session.model session.row drawn report source target := by
  cases observer
  · exact consume_exact session drawn report
  · exact consume_sample_exact session drawn (eraseReport report)

/-- A real member supplies nonemptiness. Every other admitted completion of
    that same observation has the same current lean under the fixed known law. -/
theorem observed_posterior (observer : Observer) (session : Session)
    (known : KnownLaw session.model) (drawn : Option Pull) (report : Report)
    (source target : AugmentedState) (present : Contains session.belief source)
    (step : Step session.model session.row drawn report source target) :
    ∃ next, consumeObserved observer session drawn report = ok next ∧
      next.model = session.model ∧ next.row = session.row ∧
      Contains next.belief target ∧
      ∀ state, Contains next.belief state → state.current = target.current := by
  obtain ⟨next, consumed, sameModel, sameRow, fits⟩ :=
    consume_observed_exact observer session drawn report
  refine ⟨next, consumed, sameModel, sameRow,
    (fits target).mpr ⟨source, present, step_visible observer _ _ _ _ _ _ step⟩, ?_⟩
  intro state admitted
  obtain ⟨previous, _, compatible⟩ := (fits state).mp admitted
  exact sample_identifies_current session.model known session.row drawn
    (eraseReport report) previous source state target
    (visible_erased observer _ _ _ _ _ _ compatible) ⟨report.output, step⟩

/-- Replay retains the actual applied input in every event and invokes one
    native consumer per completed activity. -/
def followObserved (observer : Observer) (session : Session) : List Event → Result Session
  | [] => ok session
  | (drawn, report) :: rest => do
    let next ← consumeObserved observer session drawn report
    followObserved observer next rest

def replay (observer : Observer) (model : Model) (row : Triad) (startup : State)
    (events : List Event) : Result Session := do
  let session ← delayed_evidence.initial model row startup
  followObserved observer session events

private theorem follow_append_one (observer : Observer) (events : List Event)
    (session final : Session) (finished : followObserved observer session events = ok final)
    (drawn : Option Pull) (report : Report) :
    followObserved observer session (events ++ [(drawn, report)]) =
      consumeObserved observer final drawn report := by
  induction events generalizing session with
  | nil =>
    have same : session = final := Result.ok.inj finished
    subst session
    obtain ⟨next, consumed, _, _, _⟩ := consume_observed_exact observer final drawn report
    simp only [List.nil_append, followObserved, consumed, bind_tc_ok]
  | cons event rest ih =>
    obtain ⟨previousPull, previousReport⟩ := event
    obtain ⟨next, consumed, _, _, _⟩ :=
      consume_observed_exact observer session previousPull previousReport
    simp only [followObserved, consumed, bind_tc_ok] at finished
    simpa only [List.cons_append, followObserved, consumed, bind_tc_ok] using ih next finished

theorem replay_append_one (observer : Observer) (model : Model) (row : Triad)
    (startup : State) (events : List Event) (session : Session)
    (finished : replay observer model row startup events = ok session)
    (drawn : Option Pull) (report : Report) :
    replay observer model row startup (events ++ [(drawn, report)]) =
      consumeObserved observer session drawn report := by
  obtain ⟨initial, initialized, _, _, _, _⟩ := initial_exact model row startup
  simp only [replay, initialized, bind_tc_ok] at finished ⊢
  exact follow_append_one observer events initial session finished drawn report

/-- Every actual prefix replays normally and contains its real hidden state.
    After one completed round its current marginal is a singleton under either
    known law, with either native consumer and either report stage. -/
theorem actual_replay (observer : Observer) (model : Model) (known : KnownLaw model)
    (row : Triad) (policy : RichPolicy) (startup : State)
    (run : Run model row policy startup) (n : Nat) :
    ∃ session, replay observer model row startup (run.history n) = ok session ∧
      session.model = model ∧ session.row = row ∧
      Contains session.belief (run.states n) ∧
      (0 < n → ∀ state, Contains session.belief state →
        state.current = (run.states n).current) := by
  induction n with
  | zero =>
    obtain ⟨session, initialized, sameModel, sameRow, fits, _⟩ :=
      initial_exact model row startup
    exact ⟨session, by simp only [run.initial_history, replay, initialized, bind_tc_ok,
      followObserved], sameModel, sameRow, (fits _).mpr run.initial_old, by omega⟩
  | succ n ih =>
    obtain ⟨session, replayed, sameModel, sameRow, present, _⟩ := ih
    have compatible : Step session.model session.row (policy startup (run.history n))
        (run.reports n) (run.states n) (run.states (n + 1)) := by
      simpa only [sameModel, sameRow] using run.step n
    have sessionKnown : KnownLaw session.model := by simpa only [sameModel] using known
    obtain ⟨next, consumed, nextModel, nextRow, actual, singleton⟩ :=
      observed_posterior observer session sessionKnown _ _ _ _ present compatible
    refine ⟨next, ?_, nextModel.trans sameModel, nextRow.trans sameRow, actual,
      fun _ => singleton⟩
    rw [run.next_history, replay_append_one observer model row startup _ session replayed]
    exact consumed

/-- An executable total projection of the source result; the error fallback
    is excluded by the native constructor check below. -/
def completedOutput (row : Triad) (current : State) (drawn : Option Pull) : Spectrum :=
  match delayed_evidence.realize row current drawn with
  | ok output => output
  | _ => .«Ἀνδρεία»

def appliedLean (current : State) (drawn : Option Pull) : State :=
  match CorrectionAdvice.drag current drawn with
  | ok lean => lean
  | _ => .«Μέσον»

theorem source_realization (row : Triad) (current : State) (drawn : Option Pull) :
    delayed_evidence.realize row current drawn = ok (completedOutput row current drawn) ∧
      position (completedOutput row current drawn) = ok (appliedLean current drawn) := by
  cases drawn with
  | none => cases row <;> cases current <;> exact ⟨rfl, rfl⟩
  | some drawn => cases row <;> cases current <;> cases drawn <;> exact ⟨rfl, rfl⟩

private def ordinaryNext (model : Model) (current output : State) : State :=
  match model with
  | .Frozen => current
  | .Assimilation | .Disturbed => output

private theorem ordinary_evolves (model : Model) (current output : State) :
    Evolves model current output (ordinaryNext model current output) := by
  cases model
  · rfl
  · rfl
  · exact ⟨.«Μέσον», by cases output <;> rfl⟩

private structure Configuration where
  state : AugmentedState
  history : List Event

private def ordinaryTarget (model : Model) (source : AugmentedState)
    (drawn : Option Pull) : AugmentedState :=
  ⟨source.current, ordinaryNext model source.current (appliedLean source.current drawn)⟩

private def ordinaryReport (model : Model) (row : Triad) (stage : Stage)
    (source : AugmentedState) (drawn : Option Pull) : Report :=
  ⟨completedOutput row source.current drawn, stage,
    sampled stage (ordinaryTarget model source drawn)⟩

private def advance (model : Model) (row : Triad) (policy : RichPolicy) (startup : State)
    (stage : Stage) (configuration : Configuration) : Configuration :=
  let drawn := policy startup configuration.history
  ⟨ordinaryTarget model configuration.state drawn,
    configuration.history ++ [(drawn, ordinaryReport model row stage configuration.state drawn)]⟩

private def configuration (model : Model) (row : Triad) (policy : RichPolicy)
    (startup current : State) (stages : Nat → Stage) : Nat → Configuration
  | 0 => ⟨⟨startup, current⟩, []⟩
  | n + 1 => advance model row policy startup (stages n)
    (configuration model row policy startup current stages n)

/-- A constructive infinite admitted run from every startup current lean and
    every prescribed stage stream. The disturbed case selects zero disturbance;
    this witness asserts existence, while the positive theorem quantifies all
    runs of either known law. -/
def ordinaryRun (model : Model) (row : Triad) (policy : RichPolicy)
    (startup current : State) (stages : Nat → Stage) : Run model row policy startup where
  states n := (configuration model row policy startup current stages n).state
  history n := (configuration model row policy startup current stages n).history
  reports n := ordinaryReport model row (stages n)
    (configuration model row policy startup current stages n).state
    (policy startup (configuration model row policy startup current stages n).history)
  initial_old := rfl
  initial_history := rfl
  next_history _ := rfl
  step _ := ⟨rfl, (source_realization row _ _).1,
    ⟨_, (source_realization row _ _).2, ordinary_evolves model _ _⟩, rfl⟩

/-- Nonvacuity includes all three initial current states and arbitrary mixed
    zero-delay/one-back schedules, rather than one fortunate finite trace. -/
theorem admitted_run_exists (model : Model) (row : Triad) (policy : RichPolicy)
    (startup current : State) (stages : Nat → Stage) :
    ∃ run : Run model row policy startup, (run.states 0).current = current ∧
      ∀ n, (run.reports n).stage = stages n :=
  ⟨ordinaryRun model row policy startup current stages, rfl, fun _ => rfl⟩

/-- The sole optional pull whose exact source fiber contains this lean. -/
def cancellingPull : State → Option Pull
  | .«Μέσον» => none
  | .«Ὑπερβολή» => some .«ΠρὸςἜλλειψιν»
  | .«Ἔλλειψις» => some .«ΠρὸςὙπερβολήν»

private theorem cancelling_iff (drawn : Option Pull) (current : State) :
    current = cancellingLean drawn ↔ drawn = cancellingPull current := by
  cases drawn with
  | none => cases current <;> decide
  | some drawn => cases drawn <;> cases current <;> decide

/-- A nonempty singleton current marginal establishes exactly one actual
    optional pull. The historical coordinate may remain ambiguous. -/
theorem singleton_query (session : Session) (current : State)
    (inhabited : Nonempty session.belief)
    (singleton : ∀ state, Contains session.belief state → state.current = current)
    (drawn : Option Pull) :
    delayed_evidence.query session drawn = ok .Established ↔ drawn = cancellingPull current := by
  rw [(query_exact session drawn).2.1, uniform_middle_iff]
  constructor
  · rintro ⟨_, uniform⟩
    obtain ⟨state, present⟩ := inhabited
    exact (cancelling_iff drawn current).mp ((singleton state present).symm.trans
      (uniform state present))
  · intro cancels
    refine ⟨inhabited, ?_⟩
    intro state present
    exact (singleton state present).trans ((cancelling_iff drawn current).mpr cancels)

private theorem query_refutation (session : Session) (drawn : Option Pull)
    (inhabited : Nonempty session.belief)
    (notEstablished : delayed_evidence.query session drawn ≠ ok .Established) :
    ∃ state, delayed_evidence.query session drawn = ok (.AdmittedRefutation state) := by
  obtain ⟨assessment, queried⟩ := (query_exact session drawn).1
  cases assessment with
  | Established => exact False.elim (notEstablished queried)
  | AdmittedRefutation state => exact ⟨state, queried⟩
  | InconsistentHistory =>
    exact False.elim (((query_exact session drawn).2.2.1.mp queried) inhabited)

/-- All three current leans are genuinely admitted before the first activity;
    no possible first optional pull can uniformly guarantee the middle. -/
theorem initial_has_no_middle_pull (model : Model) (row : Triad) (startup : State) :
    ∃ session, delayed_evidence.initial model row startup = ok session ∧
      Nonempty session.belief ∧ ∀ drawn,
        delayed_evidence.query session drawn ≠ ok .Established := by
  obtain ⟨session, initialized, _, _, fits, inhabited⟩ := initial_exact model row startup
  refine ⟨session, initialized, inhabited, ?_⟩
  intro drawn established
  have uniform := (uniform_middle_iff session.belief session.row drawn).mp
    ((query_exact session drawn).2.1.mp established).2
  have all (current : State) : current = cancellingLean drawn :=
    uniform ⟨startup, current⟩ ((fits _).mpr rfl)
  have impossible : (.«Μέσον» : State) = .«Ὑπερβολή» :=
    (all .«Μέσον»).trans (all .«Ὑπερβολή»).symm
  cases impossible

/-- The extracted controller returns normally, rejects exactly empty
    compatibility, and certifies every Apply result through the real query.
    Preparation is distinct from an established zero-pull activity. -/
theorem regulate_exact (session : Session) :
    (∃ selection, delayed_evidence.regulate session = ok selection) ∧
    (delayed_evidence.regulate session = ok none ↔ ¬ Nonempty session.belief) ∧
    (∀ drawn, delayed_evidence.regulate session = ok (some (.Apply drawn)) →
      delayed_evidence.query session drawn = ok .Established) ∧
    (delayed_evidence.regulate session = ok (some .Prepare) ↔
      Nonempty session.belief ∧ ∀ drawn,
        delayed_evidence.query session drawn ≠ ok .Established) := by
  obtain ⟨zero, zeroRun⟩ := (query_exact session none).1
  obtain ⟨high, highRun⟩ := (query_exact session (some .«ΠρὸςὙπερβολήν»)).1
  obtain ⟨low, lowRun⟩ := (query_exact session (some .«ΠρὸςἜλλειψιν»)).1
  have inconsistent := (query_exact session none).2.2.1
  have allPulls (p : Option Pull → Prop) :
      (∀ drawn, p drawn) ↔ p none ∧ p (some .«ΠρὸςὙπερβολήν») ∧
        p (some .«ΠρὸςἜλλειψιν») := by
    constructor
    · intro h; exact ⟨h _, h _, h _⟩
    · rintro ⟨empty, high, low⟩ drawn
      cases drawn with
      | none => exact empty
      | some drawn => cases drawn <;> assumption
  rw [allPulls]
  cases zero <;> cases high <;> cases low <;>
    simp_all [delayed_evidence.regulate, bind_tc_ok]

/-- The source controller recovers the unique current lean through its exact
    nonempty matrix and applies its sole cancelling optional pull. -/
theorem regulate_singleton (session : Session) (current : State)
    (inhabited : Nonempty session.belief)
    (singleton : ∀ state, Contains session.belief state → state.current = current) :
    delayed_evidence.regulate session = ok (some (.Apply (cancellingPull current))) := by
  have established := (singleton_query session current inhabited singleton
    (cancellingPull current)).mpr rfl
  have rejected (drawn : Option Pull) (different : drawn ≠ cancellingPull current) :
      ∃ state, delayed_evidence.query session drawn = ok (.AdmittedRefutation state) :=
    query_refutation session drawn inhabited
      (fun queried => different ((singleton_query session current inhabited singleton drawn).mp queried))
  cases current with
  | «Μέσον» =>
    simp only [cancellingPull] at established ⊢
    simp only [delayed_evidence.regulate, established, bind_tc_ok]
  | «Ὑπερβολή» =>
    obtain ⟨zero, zeroRun⟩ := rejected none (by decide)
    obtain ⟨high, highRun⟩ := rejected (some .«ΠρὸςὙπερβολήν») (by decide)
    simp only [cancellingPull] at established ⊢
    simp only [delayed_evidence.regulate, zeroRun, highRun, established, bind_tc_ok]
  | «Ἔλλειψις» =>
    obtain ⟨zero, zeroRun⟩ := rejected none (by decide)
    simp only [cancellingPull] at established ⊢
    simp only [delayed_evidence.regulate, zeroRun, established, bind_tc_ok]

/-- The initial all-three matrix explicitly authorizes the single zero-pull
    preparation; it does not certify that first output as middle. -/
theorem initial_preparation (model : Model) (row : Triad) (startup : State) :
    ∃ session, delayed_evidence.initial model row startup = ok session ∧
      delayed_evidence.regulate session = ok (some .Prepare) := by
  obtain ⟨session, initialized, inhabited, rejected⟩ := initial_has_no_middle_pull model row startup
  exact ⟨session, initialized, (regulate_exact session).2.2.2.mpr ⟨inhabited, rejected⟩⟩

/-- The controller replays only the supplied public prefix and queries the
    exact resulting source session. -/
def decision (observer : Observer) (model : Model) (row : Triad) (startup : State)
    (events : List Event) : Result (Option delayed_evidence.Regulation) := do
  let session ← replay observer model row startup events
  delayed_evidence.regulate session

/-- Mathematical totalization on unreachable error or inconsistent histories
    supplies an arbitrary pull. Actual runs below always return a valid typed
    source choice, so neither fallback is counted as successful regulation. -/
def closedPolicy (observer : Observer) (model : Model) (row : Triad) : RichPolicy :=
  fun startup events =>
    match decision observer model row startup events with
    | ok (some choice) =>
      match delayed_evidence.regulation_pull choice with
      | ok drawn => drawn
      | _ => none
    | _ => none

/-- Every actually reached decision has a native nonempty compatibility
    witness and an explicit valid source choice, including the preparation. -/
theorem actual_decision_valid (observer : Observer) (model : Model) (known : KnownLaw model)
    (row : Triad) (policy : RichPolicy) (startup : State)
    (run : Run model row policy startup) (n : Nat) :
    ∃ session choice, replay observer model row startup (run.history n) = ok session ∧
      Contains session.belief (run.states n) ∧
      delayed_evidence.regulate session = ok (some choice) ∧
      decision observer model row startup (run.history n) = ok (some choice) := by
  obtain ⟨session, replayed, _, _, present, _⟩ :=
    actual_replay observer model known row policy startup run n
  obtain ⟨selection, selected⟩ := (regulate_exact session).1
  cases selection with
  | none =>
    exact False.elim (((regulate_exact session).2.1.mp selected) ⟨run.states n, present⟩)
  | some choice =>
    exact ⟨session, choice, replayed, present, selected,
      by simp only [decision, replayed, bind_tc_ok, selected]⟩

/-- One completed startup round uses zero pull because its all-three current
    matrix admits no certified exact pull. It is the sole preparation round. -/
theorem closed_policy_prepares (observer : Observer) (model : Model) (row : Triad)
    (startup : State) :
    decision observer model row startup [] = ok (some .Prepare) ∧
      closedPolicy observer model row startup [] = none := by
  obtain ⟨session, initialized, prepares⟩ := initial_preparation model row startup
  have selected : decision observer model row startup [] = ok (some .Prepare) := by
    simp only [decision, replay, initialized, bind_tc_ok, followObserved, prepares]
  exact ⟨selected, by simp only [closedPolicy, selected, delayed_evidence.regulation_pull]⟩

/-- Every later reached phase is a certified source application, rather than
    further preparation or an inconsistent-history fallback. -/
theorem closed_policy_applies (observer : Observer) (model : Model) (known : KnownLaw model)
    (row : Triad) (startup : State)
    (run : Run model row (closedPolicy observer model row) startup) (n : Nat) (later : 1 ≤ n) :
    decision observer model row startup (run.history n) =
      ok (some (.Apply (cancellingPull (run.states n).current))) := by
  obtain ⟨session, replayed, _, _, present, singleton⟩ :=
    actual_replay observer model known row _ startup run n
  have selected := regulate_singleton session (run.states n).current
    ⟨run.states n, present⟩ (singleton (by omega))
  simp only [decision, replayed, bind_tc_ok, selected]

/-- After that actual round, the policy's next pull comes only from its
    recovered singleton current marginal and cancels the actual current lean. -/
theorem closed_policy_cancels (observer : Observer) (model : Model) (known : KnownLaw model)
    (row : Triad) (startup : State)
    (run : Run model row (closedPolicy observer model row) startup) (n : Nat) (later : 1 ≤ n) :
    closedPolicy observer model row startup (run.history n) =
      cancellingPull (run.states n).current := by
  simp only [closedPolicy, closed_policy_applies observer model known row startup run n later,
    delayed_evidence.regulation_pull]

/-- The uniform cutoff is exactly one completed preparation activity: every
    actual output from the second activity onward is the row's middle, under
    either report stage at every round and either actual observation consumer. -/
theorem known_outputs_from_second (observer : Observer) (model : Model) (known : KnownLaw model)
    (row : Triad) (startup : State)
    (run : Run model row (closedPolicy observer model row) startup) :
    ∀ n, 1 ≤ n → GoodAt run n := by
  intro n later
  rw [good_iff_application, closed_policy_cancels observer model known row startup run n later,
    middle_fiber]
  exact (cancelling_iff _ _).mpr rfl

/-- One causal policy and the explicit cutoff 1 precede all startup current
    states and every admitted infinite environmental continuation. The run
    existence clause prevents a universal claim over an empty run class. -/
theorem known_uniform_regulation (observer : Observer) (model : Model) (known : KnownLaw model)
    (row : Triad) :
    ∃ policy : RichPolicy, ∃ cutoff : Nat, cutoff = 1 ∧
      (∀ startup current (stages : Nat → Stage), ∃ run : Run model row policy startup,
        (run.states 0).current = current ∧ ∀ n, (run.reports n).stage = stages n) ∧
      ∀ startup (run : Run model row policy startup) n, cutoff ≤ n → GoodAt run n := by
  exact ⟨closedPolicy observer model row, 1, rfl,
    admitted_run_exists model row _, known_outputs_from_second observer model known row⟩

/-- The unrestricted startup current states make a first-output guarantee
    impossible for every causal policy, despite the later uniform guarantee. -/
theorem first_output_not_guaranteed (model : Model) (row : Triad) (startup : State)
    (policy : RichPolicy) : ∃ run : Run model row policy startup, ¬ GoodAt run 0 := by
  have fails (current : State) (different : current ≠ cancellingLean (policy startup [])) :
      ¬ GoodAt (ordinaryRun model row policy startup current (fun _ => .Now)) 0 := by
    intro good
    exact different ((middle_fiber row current (policy startup [])).mp
      ((good_iff_application _ 0).mp good))
  cases applied : policy startup [] with
  | none =>
    exact ⟨ordinaryRun model row policy startup .«Ὑπερβολή» (fun _ => .Now),
      fails _ (by simp only [applied, cancellingLean]; decide)⟩
  | some drawn =>
    refine ⟨ordinaryRun model row policy startup .«Μέσον» (fun _ => .Now), fails _ ?_⟩
    cases drawn <;> simp only [applied, cancellingLean] <;> decide

/-- Frozen lean retains its original state while every later output is
    corrected. A nonmiddle initial lean therefore needs continuing pull. -/
theorem frozen_retains_and_compensates (observer : Observer) (row : Triad) (startup : State)
    (run : Run .Frozen row (closedPolicy observer .Frozen row) startup) :
    (∀ n, (run.states n).current = (run.states 0).current) ∧
    (∀ n, 1 ≤ n → closedPolicy observer .Frozen row startup (run.history n) =
      cancellingPull (run.states 0).current) ∧
    ((run.states 0).current ≠ .«Μέσον» → ∀ n, 1 ≤ n →
      closedPolicy observer .Frozen row startup (run.history n) ≠ none) := by
  have retained (n : Nat) : (run.states n).current = (run.states 0).current := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_, _, evolves⟩ := (run.step n).2.2.1
      exact evolves.trans ih
  have compensated (n : Nat) (later : 1 ≤ n) :=
    (closed_policy_cancels observer .Frozen (Or.inl rfl) row startup run n later).trans
      (congrArg cancellingPull (retained n))
  refine ⟨retained, compensated, ?_⟩
  intro notMiddle n later
  rw [compensated n later]
  cases current : (run.states 0).current
  · exact False.elim (notMiddle current)
  · decide
  · decide

private theorem middle_position (row : Triad) (output : Spectrum)
    (middle : ok output = atState row .«Μέσον») : position output = ok .«Μέσον» := by
  cases row <;> cases middle <;> rfl

/-- Assimilation turns the first guaranteed corrected middle output into
    middle current lean. From index 2 onward that state persists with zero
    actual pull; this stronger state conclusion comes from its named law. -/
theorem assimilation_reaches_and_rests (observer : Observer) (row : Triad) (startup : State)
    (run : Run .Assimilation row (closedPolicy observer .Assimilation row) startup) :
    ∀ n, 2 ≤ n → (run.states n).current = .«Μέσον» ∧
      closedPolicy observer .Assimilation row startup (run.history n) = none := by
  intro n later
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨outputLean, projected, evolved⟩ := (run.step n).2.2.1
    have projectedMiddle := middle_position row (run.reports n).output
      (known_outputs_from_second observer .Assimilation (Or.inr rfl) row startup run n (by omega))
    have mean : (run.states (n + 1)).current = .«Μέσον» :=
      evolved.trans (Result.ok.inj (projected.symm.trans projectedMiddle))
    exact ⟨mean, by rw [closed_policy_cancels observer .Assimilation (Or.inr rfl)
      row startup run (n + 1) (by omega), mean]; rfl⟩

private theorem sample_follow (session : Session) (events : List Event) :
    followObserved .sample session events = followSamples session (eraseEvents events) := by
  induction events generalizing session with
  | nil => rfl
  | cons event rest ih =>
    obtain ⟨drawn, report⟩ := event
    obtain ⟨next, consumed, _, _, _⟩ := consume_sample_exact session drawn (eraseReport report)
    simpa only [followObserved, consumeObserved, eraseEvents, List.map_cons,
      followSamples, consumed, bind_tc_ok] using ih next

/-- The sample policy has no completed-output input in substance: equal
    applied-pull/sample prefixes give equal choices, even if every erased
    completed output differs. -/
theorem sample_policy_ignores_output (model : Model) (row : Triad) (startup : State)
    (left right : List Event) (same : eraseEvents left = eraseEvents right) :
    closedPolicy .sample model row startup left = closedPolicy .sample model row startup right := by
  unfold closedPolicy decision replay
  simp only [sample_follow, same]

/-- info: 'Ethos.Verification.Regulation.good_iff_application' does not depend on any axioms -/
#guard_msgs in
#print axioms good_iff_application

/-- info: 'Ethos.Verification.Regulation.known_successor_current' does not depend on any axioms -/
#guard_msgs in
#print axioms known_successor_current

/-- info: 'Ethos.Verification.Regulation.sample_identifies_current' does not depend on any axioms -/
#guard_msgs in
#print axioms sample_identifies_current

/-- info: 'Ethos.Verification.Regulation.consume_observed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms consume_observed_exact

/-- info: 'Ethos.Verification.Regulation.observed_posterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms observed_posterior

/-- info: 'Ethos.Verification.Regulation.replay_append_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_append_one

/-- info: 'Ethos.Verification.Regulation.actual_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms actual_replay

/-- info: 'Ethos.Verification.Regulation.source_realization' depends on axioms: [propext] -/
#guard_msgs in
#print axioms source_realization

/-- info: 'Ethos.Verification.Regulation.admitted_run_exists' depends on axioms: [propext] -/
#guard_msgs in
#print axioms admitted_run_exists

/-- info: 'Ethos.Verification.Regulation.singleton_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms singleton_query

/-- info: 'Ethos.Verification.Regulation.initial_has_no_middle_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial_has_no_middle_pull

/-- info: 'Ethos.Verification.Regulation.regulate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regulate_exact

/-- info: 'Ethos.Verification.Regulation.regulate_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regulate_singleton

/-- info: 'Ethos.Verification.Regulation.initial_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial_preparation

/-- info: 'Ethos.Verification.Regulation.actual_decision_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms actual_decision_valid

/-- info: 'Ethos.Verification.Regulation.closed_policy_prepares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closed_policy_prepares

/-- info: 'Ethos.Verification.Regulation.closed_policy_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closed_policy_applies

/-- info: 'Ethos.Verification.Regulation.closed_policy_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closed_policy_cancels

/-- info: 'Ethos.Verification.Regulation.known_outputs_from_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms known_outputs_from_second

/-- info: 'Ethos.Verification.Regulation.known_uniform_regulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms known_uniform_regulation

/-- info: 'Ethos.Verification.Regulation.first_output_not_guaranteed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms first_output_not_guaranteed

/-- info: 'Ethos.Verification.Regulation.frozen_retains_and_compensates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms frozen_retains_and_compensates

/-- info: 'Ethos.Verification.Regulation.assimilation_reaches_and_rests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms assimilation_reaches_and_rests

/-- info: 'Ethos.Verification.Regulation.sample_policy_ignores_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sample_policy_ignores_output

end Ethos.Verification.Regulation
