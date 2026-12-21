import Ethos.Verification.DisturbedRegulation
import Channel.Funs
import Ethos.Verification.ChannelTable

open Aeneas Aeneas.Std Result

/-!
# Stop-and-wait over one command (RQ19 SW(1, 1))

The private `channel` test target wraps the baseline augmented state in a
transaction transducer: one outstanding command, at most one silent wait in
transport each way, public application output, no plant update while a
message is in transport (RQ19 §3.9). The theorems are about the extracted
bodies for every input:

* `step_exact`: the transition returns normally and recognizes `ChannelStep`;
* `update_exact`, `consume_exact`, `prefix_exact`: the belief after a
  microevent word is exactly the set of channel states reachable by paths
  producing it (§4.1, the augmented-state theorem for this rung);
* `erase_sound`, `erase_complete`: stop-and-wait is a stuttering refinement
  of the baseline on the sequence of applications (§6.4);
* `boundary_sound`, `boundary_exact`: at the idle boundary the filter agrees
  with the baseline filter on the erased word (exactly, on expansions);
* `microevent_bound`: the worst case to identification of the Frozen and
  Assimilation pair is 13 microevents, 3D + 2M + 8 at D = M = 1 (§6.4), by a
  rank table the kernel checks entry by entry (`table_upper`, `table_lower`).

The run-level transfers of the known-law cutoff and of the Disturbed
obstruction are not restated; see the section on transfer below.
-/

namespace Ethos.Verification.Channel

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)

abbrev Law := channel.Law
abbrev Stage := channel.Sampling
abbrev Plant := channel.State
abbrev Sample := channel.Sample
abbrev Microevent := channel.Microevent
abbrev Phase := channel.Phase
abbrev Hidden := channel.Hidden
abbrev Config := channel.Channel
abbrev LeanSet := channel.LeanSet
abbrev Fiber := channel.Plant
abbrev Belief := channel.Belief
abbrev Session := channel.Session
abbrev Ledger := channel.Ledger
abbrev Triad := DelayedEvidence.Triad
abbrev position := DelayedEvidence.position
abbrev leanEq := channel.ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».Insts.«CoreCmpPartialEqἨθικὴΚατάστασις».eq

deriving instance DecidableEq for channel.Law, channel.Sampling, channel.State, channel.Sample,
  channel.Microevent, channel.Phase, channel.Hidden, channel.Channel, channel.LeanSet,
  channel.Plant, channel.Belief, channel.Session, channel.Report, channel.Ledger,
  channel.Choice

/-! ## Value lemmas -/

theorem lean_eq_value (left right : State) :
    leanEq left right = ok (decide (left = right)) := by
  cases left <;> cases right <;>
    simp [leanEq, channel.ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».Insts.«CoreCmpPartialEqἨθικὴΚατάστασις».eq,
      read_discriminant, ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».read_discriminant]

theorem spectrum_eq_value (left right : Spectrum) :
    DelayedEvidence.spectrumEq left right = ok (decide (left = right)) := by
  cases left <;> cases right <;> rfl

theorem u8_lt_one (waited : U8) : waited < 1#u8 ↔ waited = 0#u8 := by
  constructor
  · intro below; apply UScalar.eq_of_val_eq; simp_all [UScalar.lt_equiv]
  · rintro rfl; decide

theorem zero_succ : (0#u8 + 1#u8 : Result U8) = ok 1#u8 := by rfl

theorem same_pull_value (left right : Option Pull) :
    channel.same_pull left right = ok (decide (left = right)) := by
  rcases left with _ | ⟨_ | _⟩ <;> rcases right with _ | ⟨_ | _⟩ <;> rfl

theorem same_stage_value (left right : Stage) :
    channel.same_stage left right = ok (decide (left = right)) := by
  cases left <;> cases right <;> rfl

theorem same_pending_value (left right : Option Stage) :
    channel.same_pending left right = ok (decide (left = right)) := by
  rcases left with _ | ⟨_ | _⟩ <;> rcases right with _ | ⟨_ | _⟩ <;> rfl

theorem same_phase_value (left right : Phase) :
    channel.same_phase left right = ok (decide (left = right)) := by
  cases left <;> cases right <;> simp [channel.same_phase, same_pull_value]
  case Command.Command pull waited other elapsed =>
    by_cases same : pull = other <;> simp [same]

theorem same_state_value (left right : Plant) :
    channel.same_state left right = ok (decide (left = right)) := by
  obtain ⟨lo, lc⟩ := left; obtain ⟨ro, rc⟩ := right
  by_cases old : lo = ro <;> by_cases current : lc = rc <;>
    simp [channel.same_state, lean_eq_value, old, current]

theorem same_hidden_value (left right : Hidden) :
    channel.same_hidden left right = ok (decide (left = right)) := by
  obtain ⟨lp, ls⟩ := left; obtain ⟨rp, rs⟩ := right
  by_cases plant : lp = rp <;> by_cases pending : ls = rs <;>
    simp [channel.same_hidden, same_state_value, same_pending_value, plant, pending]

/-! ## The transition relation -/

def toModel : Law → DelayedEvidence.Model
  | .Frozen => .Frozen
  | .Assimilation => .Assimilation
  | .Disturbed => .Disturbed

def toAugmented (plant : Plant) : DelayedEvidence.AugmentedState := ⟨plant.old, plant.current⟩

def sampledLean : Stage → Plant → State
  | .Now, plant => plant.current
  | .OneBack, plant => plant.old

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

/-- The restated realization has the baseline's body. -/
theorem realize_eq (row : Triad) (current : State) (drawn : Option Pull) :
    channel.realize row current drawn = delayed_evidence.realize row current drawn := rfl

theorem realization_total (row : Triad) (current : State) (drawn : Option Pull) :
    ∃ output, delayed_evidence.realize row current drawn = ok output := by
  cases drawn with
  | none => cases row <;> cases current <;> exact ⟨_, rfl⟩
  | some drawn => cases row <;> cases current <;> cases drawn <;> exact ⟨_, rfl⟩

theorem position_total (output : Spectrum) : ∃ lean, position output = ok lean := by
  cases output <;> exact ⟨_, rfl⟩

/-- The restated law admission is the baseline's named dynamics. -/
theorem model_exact (law : Law) (current output next : State) :
    ∃ flag, channel.model_admits law current output next = ok flag ∧
      (flag = true ↔ DelayedEvidence.Evolves (toModel law) current output next) := by
  cases law <;> cases current <;> cases output <;> cases next <;>
    simp [channel.model_admits, lean_eq_value, CorrectionAdvice.compose,
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι»,
      DelayedEvidence.Evolves, toModel, exists_lean]

/-- An application is the baseline transition without its report: the old
    lean is the source current lean, the public output is the actual source
    realization, and the fixed law admits the successor lean. -/
def Applies (law : Law) (row : Triad) (drawn : Option Pull) (output : Spectrum)
    (source target : Plant) : Prop :=
  target.old = source.current ∧ delayed_evidence.realize row source.current drawn = ok output ∧
    ∃ outputLean, position output = ok outputLean ∧
      DelayedEvidence.Evolves (toModel law) source.current outputLean target.current

/-- The baseline step is exactly an application followed by a sample bound to
    its stage. -/
theorem step_iff_applies (law : Law) (row : Triad) (drawn : Option Pull)
    (report : DelayedEvidence.Report) (source target : Plant) :
    DelayedEvidence.Step (toModel law) row drawn report (toAugmented source) (toAugmented target) ↔
      Applies law row drawn report.output source target ∧
        report.lean = DelayedEvidence.sampled report.stage (toAugmented target) := by
  simp only [DelayedEvidence.Step, Applies, toAugmented, and_assoc]

theorem applies_exact (law : Law) (row : Triad) (source target : Plant) (drawn : Option Pull)
    (output : Spectrum) :
    ∃ flag, channel.applies law row source target drawn output = ok flag ∧
      (flag = true ↔ Applies law row drawn output source target) := by
  obtain ⟨realized, run⟩ := realization_total row source.current drawn
  obtain ⟨outputLean, projected⟩ := position_total realized
  obtain ⟨admitted, admitRun, admitFits⟩ := model_exact law source.current outputLean target.current
  refine ⟨decide (target.old = source.current) && decide (output = realized) && admitted, ?_, ?_⟩
  · simp only [channel.applies, realize_eq, run, lean_eq_value, spectrum_eq_value, projected,
      admitRun, bind_tc_ok]
    by_cases sameOld : target.old = source.current <;> by_cases sameOutput : output = realized <;>
      cases admitted <;> simp [sameOld, sameOutput]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, admitFits, Applies]
    constructor
    · rintro ⟨⟨sameOld, rfl⟩, evolves⟩
      exact ⟨sameOld, run, outputLean, projected, evolves⟩
    · rintro ⟨sameOld, sourceOutput, reported, reportedRun, evolves⟩
      have same : output = realized := Result.ok.inj (sourceOutput.symm.trans run)
      subst same
      have : reported = outputLean := Result.ok.inj (reportedRun.symm.trans projected)
      subst this
      exact ⟨⟨sameOld, rfl⟩, evolves⟩

/-- The stop-and-wait transaction (RQ19 §3.9). Sending leaves the hidden state;
    a wait is permitted only before its one-wait deadline and changes only the
    public counter; application publishes the output, adapts once and chooses a
    hidden stage; receipt delivers the stage and its value and returns to idle. -/
def ChannelStep (law : Law) (row : Triad) (source : Config) (event : Microevent)
    (target : Config) : Prop :=
  match source.phase, event with
  | .Idle, .Send drawn =>
    target.phase = .Command drawn 0#u8 ∧ source.hidden.pending = none ∧
      source.hidden = target.hidden
  | .Command drawn waited, .Wait =>
    waited = 0#u8 ∧ target.phase = .Command drawn 1#u8 ∧ source.hidden.pending = none ∧
      source.hidden = target.hidden
  | .Command drawn _, .Apply output =>
    target.phase = .Report 0#u8 ∧ source.hidden.pending = none ∧ target.hidden.pending ≠ none ∧
      Applies law row drawn output source.hidden.plant target.hidden.plant
  | .Report waited, .Wait =>
    waited = 0#u8 ∧ target.phase = .Report 1#u8 ∧ source.hidden.pending ≠ none ∧
      source.hidden = target.hidden
  | .Report _, .Receive sample =>
    ∃ stage, source.hidden.pending = some stage ∧ target.phase = .Idle ∧ sample.stage = stage ∧
      sample.lean = sampledLean stage source.hidden.plant ∧
      source.hidden.plant = target.hidden.plant ∧ target.hidden.pending = none
  | _, _ => False

private theorem wait_cases {α : Type} (waited : U8) (body : U8 → Result α) (other : Result α) :
    (if waited < 1#u8 then do let next ← waited + 1#u8; body next else other) =
      if waited = 0#u8 then body 1#u8 else other := by
  by_cases w : waited = 0#u8
  · subst w
    rw [if_pos (show (0#u8 : U8) < 1#u8 by decide), if_pos rfl, zero_succ, bind_tc_ok]
  · have : ¬ waited < 1#u8 := fun below => w ((u8_lt_one waited).mp below)
    rw [if_neg this, if_neg w]

/-- Every source transition returns normally and recognizes exactly
    `ChannelStep`, the relation the report's ledger declares. -/
theorem step_exact (law : Law) (row : Triad) (source : Config) (event : Microevent)
    (target : Config) :
    ∃ flag, channel.step law row source event target = ok flag ∧
      (flag = true ↔ ChannelStep law row source event target) := by
  obtain ⟨phase, plant, pending⟩ := source
  obtain ⟨tphase, tplant, tpending⟩ := target
  cases phase with
  | Idle =>
    cases event with
    | Send drawn =>
      refine ⟨decide (tphase = .Command drawn 0#u8) && decide (pending = none) &&
        decide ((⟨plant, pending⟩ : Hidden) = ⟨tplant, tpending⟩), ?_, ?_⟩
      · simp only [channel.step, same_phase_value, same_pending_value, same_hidden_value,
          bind_tc_ok]
        by_cases a : tphase = .Command drawn 0#u8 <;> by_cases b : pending = none <;>
          simp [a, b]
      · simp [ChannelStep, and_assoc]
    | Wait => exact ⟨false, rfl, by simp [ChannelStep]⟩
    | Apply _ => exact ⟨false, rfl, by simp [ChannelStep]⟩
    | Receive _ => exact ⟨false, rfl, by simp [ChannelStep]⟩
  | Command drawn waited =>
    cases event with
    | Send _ => exact ⟨false, rfl, by simp [ChannelStep]⟩
    | Wait =>
      refine ⟨decide (waited = 0#u8) && decide (tphase = .Command drawn 1#u8) &&
        decide (pending = none) && decide ((⟨plant, pending⟩ : Hidden) = ⟨tplant, tpending⟩),
        ?_, ?_⟩
      · simp only [channel.step, channel.command_deadline, bind_tc_ok]
        rw [wait_cases]
        by_cases w : waited = 0#u8 <;> by_cases a : tphase = .Command drawn 1#u8 <;>
          by_cases b : pending = none <;>
          simp [w, a, b, same_phase_value, same_pending_value, same_hidden_value]
      · simp [ChannelStep, and_assoc]
    | Apply output =>
      obtain ⟨applied, appliedRun, appliedFits⟩ := applies_exact law row plant tplant drawn output
      refine ⟨decide (tphase = .Report 0#u8) && decide (pending = none) &&
        decide (tpending ≠ none) && applied, ?_, ?_⟩
      · simp only [channel.step, same_phase_value, same_pending_value, appliedRun, bind_tc_ok]
        by_cases a : tphase = .Report 0#u8 <;> by_cases b : pending = none <;>
          by_cases c : tpending = none <;> simp [a, b, c]
      · simp [ChannelStep, appliedFits, and_assoc]
    | Receive _ => exact ⟨false, rfl, by simp [ChannelStep]⟩
  | Report waited =>
    cases event with
    | Send _ => exact ⟨false, rfl, by simp [ChannelStep]⟩
    | Apply _ => exact ⟨false, rfl, by simp [ChannelStep]⟩
    | Wait =>
      refine ⟨decide (waited = 0#u8) && decide (tphase = .Report 1#u8) &&
        decide (pending ≠ none) && decide ((⟨plant, pending⟩ : Hidden) = ⟨tplant, tpending⟩),
        ?_, ?_⟩
      · simp only [channel.step, channel.report_deadline, bind_tc_ok]
        rw [wait_cases]
        by_cases w : waited = 0#u8 <;> by_cases a : tphase = .Report 1#u8 <;>
          by_cases b : pending = none <;>
          simp [w, a, b, same_phase_value, same_pending_value, same_hidden_value]
      · simp [ChannelStep, and_assoc]
    | Receive sample =>
      cases pending with
      | none => exact ⟨false, rfl, by simp [ChannelStep]⟩
      | some stage =>
        refine ⟨decide (tphase = .Idle) && decide (sample.stage = stage) &&
          decide (sample.lean = sampledLean stage plant) && decide (plant = tplant) &&
          decide (tpending = none), ?_, ?_⟩
        · have sampledRun : channel.sampled stage plant = ok (sampledLean stage plant) := by
            cases stage <;> rfl
          simp only [channel.step, same_phase_value, same_stage_value, sampledRun, lean_eq_value,
            same_state_value, same_pending_value, bind_tc_ok]
          by_cases a : tphase = .Idle <;> by_cases b : sample.stage = stage <;>
            by_cases c : sample.lean = sampledLean stage plant <;> by_cases d : plant = tplant <;>
            simp_all
        · simp only [ChannelStep, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq,
            exists_eq_left', and_assoc]

/-! ## The exact filter -/

/-- The Boolean carrier denotes a relation on hidden states: the plant pair and
    the pending stage. The public phase sits beside it in the session. -/
def slot (set : LeanSet) : State → Bool
  | .«Μέσον» => set.mean
  | .«Ὑπερβολή» => set.excess
  | .«Ἔλλειψις» => set.deficiency

def oldRow (fiber : Fiber) : State → LeanSet
  | .«Μέσον» => fiber.old_mean
  | .«Ὑπερβολή» => fiber.old_excess
  | .«Ἔλλειψις» => fiber.old_deficiency

def fiberOf (belief : Belief) : Option Stage → Fiber
  | none => belief.quiescent
  | some .Now => belief.now
  | some .OneBack => belief.one_back

def Contains (belief : Belief) (hidden : Hidden) : Prop :=
  slot (oldRow (fiberOf belief hidden.pending) hidden.plant.old) hidden.plant.current = true

def Nonempty (belief : Belief) : Prop := ∃ hidden, Contains belief hidden

private def currentFlag (fiber : Fiber) (current : State) : Bool :=
  slot fiber.old_deficiency current || slot fiber.old_mean current || slot fiber.old_excess current

private theorem member_value (set : LeanSet) (lean : State) :
    channel.member set lean = ok (slot set lean) := by
  cases lean <;> rfl

theorem contains_value (belief : Belief) (hidden : Hidden) :
    channel.contains belief hidden =
      ok (slot (oldRow (fiberOf belief hidden.pending) hidden.plant.old) hidden.plant.current) := by
  obtain ⟨⟨old, current⟩, pending⟩ := hidden
  rcases pending with _ | ⟨_ | _⟩ <;> cases old <;> cases current <;> rfl

theorem contains_exact (belief : Belief) (hidden : Hidden) :
    channel.contains belief hidden = ok true ↔ Contains belief hidden := by
  simp only [contains_value, Result.ok.injEq, Contains]

private theorem current_value (fiber : Fiber) (current : State) :
    channel.current_possible fiber current = ok (currentFlag fiber current) := by
  simp only [channel.current_possible, member_value, bind_tc_ok]
  cases low : slot fiber.old_deficiency current <;>
    cases middle : slot fiber.old_mean current <;>
    simp [currentFlag, low, middle]

private theorem quiescent_current (belief : Belief) (current : State) :
    currentFlag belief.quiescent current = true ↔
      ∃ old, Contains belief ⟨⟨old, current⟩, none⟩ := by
  simp only [currentFlag, Bool.or_eq_true, exists_lean, Contains, fiberOf, oldRow]
  tauto

private theorem advance_total (phase : Phase) (event : Microevent) :
    ∃ next, channel.advance phase event = ok next := by
  cases phase <;> cases event <;>
    simp only [channel.advance, channel.command_deadline, channel.report_deadline, bind_tc_ok,
      wait_cases] <;>
    first
      | exact ⟨_, rfl⟩
      | (split <;> exact ⟨_, rfl⟩)

/-- An admitted transition moves the public phase exactly as the extracted
    public update does; the phase is a function of the microevent word. -/
theorem step_phase (law : Law) (row : Triad) (phase : Phase) (source : Hidden)
    (event : Microevent) (target : Config)
    (admitted : ChannelStep law row ⟨phase, source⟩ event target) :
    channel.advance phase event = ok target.phase := by
  cases phase <;> cases event <;> simp only [ChannelStep] at admitted
  · rw [admitted.1]; rfl
  · obtain ⟨zero, phased, _⟩ := admitted
    subst zero
    simp [channel.advance, channel.command_deadline, zero_succ, phased]
  · rw [admitted.1]; rfl
  · obtain ⟨zero, phased, _⟩ := admitted
    subst zero
    simp [channel.advance, channel.report_deadline, zero_succ, phased]
  · obtain ⟨_, _, phased, _⟩ := admitted
    rw [phased]; rfl

private theorem stutter_hidden (law : Law) (row : Triad) (phase : Phase) (source : Hidden)
    (event : Microevent) (target : Config) (stutters : event = .Wait ∨ ∃ drawn, event = .Send drawn)
    (admitted : ChannelStep law row ⟨phase, source⟩ event target) : source = target.hidden := by
  rcases stutters with rfl | ⟨drawn, rfl⟩ <;> cases phase <;> simp only [ChannelStep] at admitted
  all_goals first
    | exact admitted.elim
    | exact admitted.2.2.2
    | exact admitted.2.2

private theorem apply_source (law : Law) (row : Triad) (phase : Phase) (source : Hidden)
    (output : Spectrum) (target : Config) :
    ChannelStep law row ⟨phase, source⟩ (.Apply output) target ↔
      source.pending = none ∧ source.plant.current = target.hidden.plant.old ∧
        ChannelStep law row ⟨phase, ⟨⟨.«Μέσον», source.plant.current⟩, none⟩⟩
          (.Apply output) target := by
  cases phase with
  | Command drawn waited =>
    simp only [ChannelStep, Applies]
    constructor
    · rintro ⟨a, b, c, d, e⟩
      refine ⟨b, d.symm, a, ?_, c, d, e⟩
      trivial
    · rintro ⟨b, _, a, _, c, d, e⟩
      exact ⟨a, b, c, d, e⟩
  | Idle => simp [ChannelStep]
  | Report _ => simp [ChannelStep]

private theorem receive_source (law : Law) (row : Triad) (phase : Phase) (source : Hidden)
    (sample : Sample) (target : Config)
    (admitted : ChannelStep law row ⟨phase, source⟩ (.Receive sample) target) :
    source = ⟨target.hidden.plant, some .Now⟩ ∨ source = ⟨target.hidden.plant, some .OneBack⟩ := by
  cases phase <;> simp only [ChannelStep] at admitted
  obtain ⟨stage, pending, _, _, _, plant, _⟩ := admitted
  obtain ⟨sourcePlant, sourcePending⟩ := source
  simp only at pending plant
  subst pending plant
  cases stage
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem successor_exact (law : Law) (row : Triad) (phase next : Phase) (belief : Belief)
    (event : Microevent) (target : Hidden) (advanced : channel.advance phase event = ok next) :
    ∃ flag, channel.successor law row phase belief event target = ok flag ∧
      (flag = true ↔ ∃ source, Contains belief source ∧
        ChannelStep law row ⟨phase, source⟩ event ⟨next, target⟩) := by
  have carried (source : Hidden) : ∃ flag,
      channel.carried law row belief event ⟨phase, source⟩ ⟨next, target⟩ = ok flag ∧
        (flag = true ↔ Contains belief source ∧
          ChannelStep law row ⟨phase, source⟩ event ⟨next, target⟩) := by
    obtain ⟨stepped, stepRun, stepFits⟩ := step_exact law row ⟨phase, source⟩ event ⟨next, target⟩
    refine ⟨slot (oldRow (fiberOf belief source.pending) source.plant.old) source.plant.current &&
      stepped, ?_, ?_⟩
    · simp only [channel.carried, contains_value, bind_tc_ok]
      cases slot (oldRow (fiberOf belief source.pending) source.plant.old) source.plant.current <;>
        simp [stepRun]
    · simp only [Bool.and_eq_true, stepFits, Contains]
  cases event with
  | Send drawn =>
    obtain ⟨flag, run, fits⟩ := carried target
    refine ⟨flag, by simpa only [channel.successor, advanced, bind_tc_ok] using run, ?_⟩
    rw [fits]
    constructor
    · rintro ⟨present, step⟩; exact ⟨target, present, step⟩
    · rintro ⟨source, present, step⟩
      have same := stutter_hidden law row phase source _ _ (Or.inr ⟨drawn, rfl⟩) step
      subst same
      exact ⟨present, step⟩
  | Wait =>
    obtain ⟨flag, run, fits⟩ := carried target
    refine ⟨flag, by simpa only [channel.successor, advanced, bind_tc_ok] using run, ?_⟩
    rw [fits]
    constructor
    · rintro ⟨present, step⟩; exact ⟨target, present, step⟩
    · rintro ⟨source, present, step⟩
      have same := stutter_hidden law row phase source _ _ (Or.inl rfl) step
      subst same
      exact ⟨present, step⟩
  | Apply output =>
    let canonical : Hidden := ⟨⟨.«Μέσον», target.plant.old⟩, none⟩
    obtain ⟨stepped, stepRun, stepFits⟩ :=
      step_exact law row ⟨phase, canonical⟩ (.Apply output) ⟨next, target⟩
    refine ⟨currentFlag belief.quiescent target.plant.old && stepped, ?_, ?_⟩
    · simp only [channel.successor, advanced, current_value, bind_tc_ok]
      cases currentFlag belief.quiescent target.plant.old <;> simp [canonical, stepRun]
    · rw [Bool.and_eq_true, quiescent_current, stepFits]
      constructor
      · rintro ⟨⟨old, present⟩, step⟩
        refine ⟨_, present, (apply_source law row phase _ output _).mpr ⟨rfl, rfl, step⟩⟩
      · rintro ⟨source, present, step⟩
        obtain ⟨pending, current, canonicalStep⟩ := (apply_source law row phase _ output _).mp step
        obtain ⟨⟨old, sourceCurrent⟩, sourcePending⟩ := source
        simp only at pending current canonicalStep
        subst pending current
        exact ⟨⟨old, present⟩, canonicalStep⟩
  | Receive sample =>
    obtain ⟨now, nowRun, nowFits⟩ := carried ⟨target.plant, some .Now⟩
    obtain ⟨back, backRun, backFits⟩ := carried ⟨target.plant, some .OneBack⟩
    refine ⟨now || back, ?_, ?_⟩
    · simp only [channel.successor, advanced, bind_tc_ok]
      rw [show ({ target with pending := some channel.Sampling.Now } : Hidden) =
        ⟨target.plant, some .Now⟩ from rfl, nowRun]
      cases now
      · simp only [Bool.false_or]
        exact backRun
      · simp
    · rw [Bool.or_eq_true, nowFits, backFits]
      constructor
      · rintro (⟨present, step⟩ | ⟨present, step⟩)
        · exact ⟨_, present, step⟩
        · exact ⟨_, present, step⟩
      · rintro ⟨source, present, step⟩
        rcases receive_source law row phase source sample _ step with same | same <;> subst same
        · exact Or.inl ⟨present, step⟩
        · exact Or.inr ⟨present, step⟩

private theorem update_row_exact (law : Law) (row : Triad) (phase next : Phase)
    (belief : Belief) (event : Microevent) (pending : Option Stage) (old : State)
    (advanced : channel.advance phase event = ok next) :
    ∃ set, channel.update_row law row phase belief event pending old = ok set ∧
      ∀ current, slot set current = true ↔ ∃ source, Contains belief source ∧
        ChannelStep law row ⟨phase, source⟩ event ⟨next, ⟨⟨old, current⟩, pending⟩⟩ := by
  obtain ⟨low, lowRun, lowFits⟩ :=
    successor_exact law row phase next belief event ⟨⟨old, .«Ἔλλειψις»⟩, pending⟩ advanced
  obtain ⟨middle, middleRun, middleFits⟩ :=
    successor_exact law row phase next belief event ⟨⟨old, .«Μέσον»⟩, pending⟩ advanced
  obtain ⟨high, highRun, highFits⟩ :=
    successor_exact law row phase next belief event ⟨⟨old, .«Ὑπερβολή»⟩, pending⟩ advanced
  refine ⟨⟨low, middle, high⟩, ?_, ?_⟩
  · simp only [channel.update_row, lowRun, middleRun, highRun, bind_tc_ok]
  · intro current
    cases current
    · exact middleFits
    · exact highFits
    · exact lowFits

private theorem update_plant_exact (law : Law) (row : Triad) (phase next : Phase)
    (belief : Belief) (event : Microevent) (pending : Option Stage)
    (advanced : channel.advance phase event = ok next) :
    ∃ fiber, channel.update_plant law row phase belief event pending = ok fiber ∧
      ∀ plant : Plant, slot (oldRow fiber plant.old) plant.current = true ↔
        ∃ source, Contains belief source ∧
          ChannelStep law row ⟨phase, source⟩ event ⟨next, ⟨plant, pending⟩⟩ := by
  obtain ⟨low, lowRun, lowFits⟩ :=
    update_row_exact law row phase next belief event pending .«Ἔλλειψις» advanced
  obtain ⟨middle, middleRun, middleFits⟩ :=
    update_row_exact law row phase next belief event pending .«Μέσον» advanced
  obtain ⟨high, highRun, highFits⟩ :=
    update_row_exact law row phase next belief event pending .«Ὑπερβολή» advanced
  refine ⟨⟨low, middle, high⟩, ?_, ?_⟩
  · simp only [channel.update_plant, lowRun, middleRun, highRun, bind_tc_ok]
  · rintro ⟨old, current⟩
    cases old
    · exact middleFits current
    · exact highFits current
    · exact lowFits current

/-- The actual fixed-size filter is exactly the relational image: a hidden
    state is retained precisely when some retained source reaches it by an
    admitted transition producing the microevent (RQ19 §4.1). -/
theorem update_exact (law : Law) (row : Triad) (phase next : Phase) (belief : Belief)
    (event : Microevent) (advanced : channel.advance phase event = ok next) :
    ∃ updated, channel.update law row phase belief event = ok updated ∧
      ∀ target, Contains updated target ↔
        ∃ source, Contains belief source ∧ ChannelStep law row ⟨phase, source⟩ event ⟨next, target⟩ := by
  obtain ⟨quiet, quietRun, quietFits⟩ :=
    update_plant_exact law row phase next belief event none advanced
  obtain ⟨now, nowRun, nowFits⟩ :=
    update_plant_exact law row phase next belief event (some .Now) advanced
  obtain ⟨back, backRun, backFits⟩ :=
    update_plant_exact law row phase next belief event (some .OneBack) advanced
  refine ⟨⟨quiet, now, back⟩, ?_, ?_⟩
  · simp only [channel.update, quietRun, nowRun, backRun, bind_tc_ok]
  · rintro ⟨plant, pending⟩
    rcases pending with _ | ⟨_ | _⟩
    · exact quietFits plant
    · exact nowFits plant
    · exact backFits plant

/-- The session retains its law and row, moves its public phase, and updates
    exactly: a channel state is represented after the microevent precisely when
    an admitted transition reaches it from a represented state. -/
theorem consume_exact (session : Session) (event : Microevent) :
    ∃ next, channel.consume session event = ok next ∧
      next.model = session.model ∧ next.row = session.row ∧
      ∀ target : Config, (target.phase = next.phase ∧ Contains next.belief target.hidden) ↔
        ∃ source, Contains session.belief source ∧
          ChannelStep session.model session.row ⟨session.phase, source⟩ event target := by
  obtain ⟨phase, advanced⟩ := advance_total session.phase event
  obtain ⟨belief, run, fits⟩ :=
    update_exact session.model session.row session.phase phase session.belief event advanced
  refine ⟨{ session with phase, belief }, ?_, rfl, rfl, ?_⟩
  · simp only [channel.consume, run, advanced, bind_tc_ok]
  · rintro ⟨targetPhase, hidden⟩
    constructor
    · rintro ⟨same, present⟩
      simp only at same
      subst same
      exact (fits hidden).mp present
    · rintro ⟨source, present, step⟩
      have moved := step_phase _ _ _ _ _ _ step
      rw [advanced] at moved
      have same : phase = targetPhase := Result.ok.inj moved
      subst same
      exact ⟨rfl, (fits hidden).mpr ⟨source, present, step⟩⟩

/-- Startup: idle, no pending stage, the sampled old lean, any current lean. -/
def Start (sample : State) (config : Config) : Prop :=
  config.phase = .Idle ∧ config.hidden.pending = none ∧ config.hidden.plant.old = sample

theorem initial_exact (law : Law) (row : Triad) (sample : State) :
    ∃ session, channel.initial law row sample = ok session ∧
      session.model = law ∧ session.row = row ∧
      ∀ config : Config, (config.phase = session.phase ∧ Contains session.belief config.hidden) ↔
        Start sample config := by
  refine ⟨⟨law, row, .Idle,
    ⟨⟨⟨decide (sample = .«Ἔλλειψις»), decide (sample = .«Ἔλλειψις»), decide (sample = .«Ἔλλειψις»)⟩,
      ⟨decide (sample = .«Μέσον»), decide (sample = .«Μέσον»), decide (sample = .«Μέσον»)⟩,
      ⟨decide (sample = .«Ὑπερβολή»), decide (sample = .«Ὑπερβολή»), decide (sample = .«Ὑπερβολή»)⟩⟩,
     ⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩⟩,
     ⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩⟩⟩⟩, ?_, rfl, rfl, ?_⟩
  · simp only [channel.initial, lean_eq_value, channel.constant_row, channel.empty_plant, bind_tc_ok]
  · rintro ⟨phase, ⟨old, current⟩, pending⟩
    rcases pending with _ | ⟨_ | _⟩ <;> cases old <;> cases current <;>
      simp [Contains, Start, fiberOf, oldRow, slot, eq_comm]

/-- A recorded microevent word is evaluated by composing the actual consumer. -/
def follow (session : Session) : List Microevent → Result Session
  | [] => ok session
  | event :: rest => do
    let next ← channel.consume session event
    follow next rest

/-- Relational paths under one fixed law and row from the supplied initial
    set of channel states. A proposition, not a second analyzer. -/
def Paths (law : Law) (row : Triad) (initial : Config → Prop) :
    List Microevent → Config → Prop
  | [], config => initial config
  | event :: rest, config =>
    Paths law row (fun target => ∃ source, initial source ∧ ChannelStep law row source event target)
      rest config

private theorem follow_exact (events : List Microevent) (session : Session)
    (initial : Config → Prop)
    (represented : ∀ config : Config,
      (config.phase = session.phase ∧ Contains session.belief config.hidden) ↔ initial config) :
    ∃ final, follow session events = ok final ∧
      final.model = session.model ∧ final.row = session.row ∧
      ∀ config : Config, (config.phase = final.phase ∧ Contains final.belief config.hidden) ↔
        Paths session.model session.row initial events config := by
  induction events generalizing session initial with
  | nil => exact ⟨session, rfl, rfl, rfl, represented⟩
  | cons event rest ih =>
    obtain ⟨next, consumed, sameModel, sameRow, fits⟩ := consume_exact session event
    let advanced : Config → Prop := fun target =>
      ∃ source, initial source ∧ ChannelStep session.model session.row source event target
    have nextRepresents (target : Config) :
        (target.phase = next.phase ∧ Contains next.belief target.hidden) ↔ advanced target := by
      rw [fits target]
      constructor
      · rintro ⟨source, present, step⟩
        exact ⟨⟨session.phase, source⟩, (represented _).mp ⟨rfl, present⟩, step⟩
      · rintro ⟨⟨sourcePhase, source⟩, start, step⟩
        obtain ⟨same, present⟩ := (represented _).mpr start
        simp only at same
        subst same
        exact ⟨source, present, step⟩
    obtain ⟨final, followed, finalModel, finalRow, finalFits⟩ := ih next advanced nextRepresents
    refine ⟨final, ?_, finalModel.trans sameModel, finalRow.trans sameRow, ?_⟩
    · simp only [follow, consumed, bind_tc_ok, followed]
    · intro config
      simpa only [Paths, sameModel, sameRow, advanced] using finalFits config

/-- For every finite microevent word, the actual filter holds exactly the
    channel states reachable by admitted paths producing it from startup. No
    successful-run premise is needed: an inadmissible word yields the empty
    relation. -/
theorem prefix_exact (law : Law) (row : Triad) (sample : State) (events : List Microevent) :
    ∃ final,
      (do let session ← channel.initial law row sample
          follow session events) = ok final ∧
      final.model = law ∧ final.row = row ∧
      ∀ config : Config, (config.phase = final.phase ∧ Contains final.belief config.hidden) ↔
        Paths law row (Start sample) events config := by
  obtain ⟨session, started, sameModel, sameRow, represented⟩ := initial_exact law row sample
  obtain ⟨final, followed, finalModel, finalRow, fits⟩ :=
    follow_exact events session (Start sample) represented
  refine ⟨final, ?_, finalModel.trans sameModel, finalRow.trans sameRow, ?_⟩
  · simp only [started, bind_tc_ok, followed]
  · intro config
    simpa only [sameModel, sameRow] using fits config

/-! ## Erasure: stop-and-wait refines the baseline on applications (§6.4) -/

abbrev BaseEvent := DelayedEvidence.Event

def toStage : Stage → DelayedEvidence.Stage
  | .Now => .Now
  | .OneBack => .OneBack

def fromStage : DelayedEvidence.Stage → Stage
  | .Now => .Now
  | .OneBack => .OneBack

def toReport (report : channel.Report) : DelayedEvidence.Report :=
  ⟨report.output, toStage report.stage, report.lean⟩

def ofAugmented (state : DelayedEvidence.AugmentedState) : Plant := ⟨state.old, state.current⟩

/-- The pure image of the extracted erasure transducer. -/
def eraseF (ledger : Ledger) : Microevent → Ledger × Option (Option Pull × channel.Report)
  | .Send drawn => (⟨drawn, none⟩, none)
  | .Wait => (ledger, none)
  | .Apply output => ({ ledger with output := some output }, none)
  | .Receive sample =>
    match ledger.output with
    | none => (ledger, none)
    | some output => (⟨none, none⟩, some (ledger.pull, ⟨output, sample.stage, sample.lean⟩))

theorem erase_value (ledger : Ledger) (event : Microevent) :
    channel.erase ledger event = ok (eraseF ledger event) := by
  cases event with
  | Receive sample =>
    obtain ⟨pull, output⟩ := ledger
    cases output <;> rfl
  | _ => rfl

/-- A word erased by folding the actual transducer: sends, waits and receipts
    vanish; each application survives with its output and is bound, at its
    receipt, to the delivered stage and value. -/
def eraseWord (ledger : Ledger) : List Microevent → Result (Ledger × List BaseEvent)
  | [] => ok (ledger, [])
  | event :: rest => do
    let (next, emitted) ← channel.erase ledger event
    let (final, events) ← eraseWord next rest
    ok (final, (emitted.map fun completed => (completed.1, toReport completed.2)).toList ++ events)

/-- The public application outputs of a word, in order. -/
def outputs : List Microevent → List Spectrum
  | [] => []
  | .Apply output :: rest => output :: outputs rest
  | _ :: rest => outputs rest

/-- A finite admitted stop-and-wait path with both endpoints. -/
inductive Walk (law : Law) (row : Triad) : Config → List Microevent → Config → Prop
  | nil (config : Config) : Walk law row config [] config
  | cons {source middle target : Config} {event : Microevent} {rest : List Microevent} :
      ChannelStep law row source event middle → Walk law row middle rest target →
      Walk law row source (event :: rest) target

/-- A finite admitted baseline path under the baseline `Step`. -/
inductive Chain (model : DelayedEvidence.Model) (row : Triad) :
    DelayedEvidence.AugmentedState → List BaseEvent → DelayedEvidence.AugmentedState → Prop
  | nil (state : DelayedEvidence.AugmentedState) : Chain model row state [] state
  | cons {source middle target : DelayedEvidence.AugmentedState} {drawn : Option Pull}
      {report : DelayedEvidence.Report} {rest : List BaseEvent} :
      DelayedEvidence.Step model row drawn report source middle → Chain model row middle rest target →
      Chain model row source ((drawn, report) :: rest) target

theorem Walk.append {law : Law} {row : Triad} {source middle target : Config}
    {first second : List Microevent} (left : Walk law row source first middle)
    (right : Walk law row middle second target) : Walk law row source (first ++ second) target := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

/-- The baseline relational paths are exactly chains from an initial state. -/
theorem paths_iff_chain (model : DelayedEvidence.Model) (row : Triad)
    (initial : DelayedEvidence.AugmentedState → Prop) (events : List BaseEvent)
    (state : DelayedEvidence.AugmentedState) :
    DelayedEvidence.Paths model row initial events state ↔
      ∃ start, initial start ∧ Chain model row start events state := by
  induction events generalizing initial with
  | nil =>
    simp only [DelayedEvidence.Paths]
    constructor
    · intro start; exact ⟨state, start, .nil state⟩
    · rintro ⟨start, holds, chain⟩; cases chain; exact holds
  | cons event rest ih =>
    obtain ⟨drawn, report⟩ := event
    simp only [DelayedEvidence.Paths, ih]
    constructor
    · rintro ⟨middle, ⟨start, holds, step⟩, chain⟩
      exact ⟨start, holds, .cons step chain⟩
    · rintro ⟨start, holds, chain⟩
      cases chain with
      | cons step chain => exact ⟨_, ⟨start, holds, step⟩, chain⟩

/-- The simulation between a channel configuration with its erasure ledger and
    a baseline state. Idle and in command transport, the baseline stands at the
    same plant. In report transport the application has happened but its
    baseline event is not yet complete: the baseline stands at the
    pre-application plant, and the channel plant is an application of it under
    the ledger's pull and output. -/
def Sim (law : Law) (row : Triad) (config : Config) (ledger : Ledger)
    (base : DelayedEvidence.AugmentedState) : Prop :=
  match config.phase with
  | .Idle => config.hidden.pending = none ∧ base = toAugmented config.hidden.plant ∧
      ledger.output = none
  | .Command drawn _ => config.hidden.pending = none ∧ base = toAugmented config.hidden.plant ∧
      ledger.pull = drawn ∧ ledger.output = none
  | .Report _ => ∃ stage output, config.hidden.pending = some stage ∧ ledger.output = some output ∧
      Applies law row ledger.pull output (ofAugmented base) config.hidden.plant

private theorem to_of (state : DelayedEvidence.AugmentedState) : toAugmented (ofAugmented state) = state := rfl
private theorem of_to (plant : Plant) : ofAugmented (toAugmented plant) = plant := rfl

private theorem sampled_to (stage : Stage) (plant : Plant) :
    DelayedEvidence.sampled (toStage stage) (toAugmented plant) = sampledLean stage plant := by
  cases stage <;> rfl

private theorem sampled_from (stage : DelayedEvidence.Stage) (plant : Plant) :
    sampledLean (fromStage stage) plant = DelayedEvidence.sampled stage (toAugmented plant) := by
  cases stage <;> rfl

private theorem to_from (stage : DelayedEvidence.Stage) : toStage (fromStage stage) = stage := by
  cases stage <;> rfl

/-- One admitted microevent preserves the simulation; a receipt contributes
    exactly one baseline step, every other microevent none. -/
theorem erase_step (law : Law) (row : Triad) {source target : Config} {event : Microevent}
    (step : ChannelStep law row source event target) (ledger : Ledger)
    (base : DelayedEvidence.AugmentedState) (related : Sim law row source ledger base) :
    ∃ next base', channel.erase ledger event = ok next ∧
      (match next.2 with
        | none => base' = base
        | some completed =>
          DelayedEvidence.Step (toModel law) row completed.1 (toReport completed.2) base base') ∧
      Sim law row target next.1 base' ∧
      (next.2.map fun completed => completed.2.output).toList ++ next.1.output.toList =
        ledger.output.toList ++ outputs [event] := by
  obtain ⟨phase, plant, pending⟩ := source
  obtain ⟨tphase, tplant, tpending⟩ := target
  cases phase <;> cases event <;> simp only [ChannelStep] at step <;>
    simp only [Sim] at related
  · -- send from idle
    obtain ⟨phased, _, same⟩ := step
    obtain ⟨_, based, quiet⟩ := related
    simp only [channel.Hidden.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    refine ⟨_, base, erase_value _ _, rfl, ?_, ?_⟩
    · simp_all [Sim, eraseF]
    · simp [eraseF, quiet, outputs]
  · -- wait in command transport
    obtain ⟨_, phased, _, same⟩ := step
    obtain ⟨quietPending, based, pulled, quiet⟩ := related
    simp only [channel.Hidden.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    refine ⟨_, base, erase_value _ _, rfl, ?_, ?_⟩
    · simp only [Sim, eraseF, phased]; exact ⟨quietPending, based, pulled, quiet⟩
    · simp [eraseF, quiet, outputs]
  · -- application
    obtain ⟨phased, _, staged, applied⟩ := step
    obtain ⟨_, based, pulled, quiet⟩ := related
    obtain ⟨stage, hasStage⟩ := Option.ne_none_iff_exists'.mp staged
    refine ⟨_, base, erase_value _ _, rfl, ?_, ?_⟩
    · simp only [Sim, eraseF, phased]
      refine ⟨stage, _, hasStage, rfl, ?_⟩
      rw [based, of_to, pulled]
      exact applied
    · simp [eraseF, quiet, outputs]
  · -- wait in report transport
    obtain ⟨_, phased, _, same⟩ := step
    obtain ⟨stage, output, staged, held, applied⟩ := related
    simp only [channel.Hidden.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    refine ⟨_, base, erase_value _ _, rfl, ?_, ?_⟩
    · simp only [Sim, eraseF, phased]; exact ⟨stage, output, staged, held, applied⟩
    · simp [eraseF, outputs]
  · -- receipt
    rename_i sample
    obtain ⟨stage, staged, phased, sameStage, sameLean, samePlant, quiet⟩ := step
    obtain ⟨stage', output, staged', held, applied⟩ := related
    try simp only at staged staged' samePlant quiet
    rw [staged] at staged'
    cases staged'
    subst samePlant quiet
    obtain ⟨pull, ledgerOutput⟩ := ledger
    simp only at held
    subst held
    refine ⟨_, toAugmented plant, erase_value _ _, ?_, ?_, ?_⟩
    · simp only [eraseF, toReport]
      rw [show base = toAugmented (ofAugmented base) from rfl]
      refine (step_iff_applies law row pull _ (ofAugmented base) plant).mpr ⟨applied, ?_⟩
      simp only [sampled_to, sameStage, sameLean]
    · simp [Sim, eraseF, phased]
    · simp [eraseF, outputs]

/-- RQ19 §6.4, soundness. Every admitted stop-and-wait word, from any state
    simulated by a baseline state, erases through the actual transducer to an
    admitted baseline word from that state, and the completed outputs followed
    by the pending one are exactly the word's applications in order. -/
theorem erase_sound (law : Law) (row : Triad) {source target : Config}
    {events : List Microevent} (walk : Walk law row source events target) (ledger : Ledger)
    (base : DelayedEvidence.AugmentedState) (related : Sim law row source ledger base) :
    ∃ final emitted base', eraseWord ledger events = ok (final, emitted) ∧
      Chain (toModel law) row base emitted base' ∧ Sim law row target final base' ∧
      emitted.map (fun event => event.2.output) ++ final.output.toList =
        ledger.output.toList ++ outputs events := by
  induction walk generalizing ledger base with
  | nil config => exact ⟨ledger, [], base, rfl, .nil base, related, by simp [outputs]⟩
  | @cons source middle target event rest step _ ih =>
    obtain ⟨next, middleBase, run, advanced, middleRelated, single⟩ :=
      erase_step law row step ledger base related
    obtain ⟨final, emitted, base', erased, chain, finalRelated, counted⟩ :=
      ih next.1 middleBase middleRelated
    obtain ⟨nextLedger, completed⟩ := next
    refine ⟨final, (completed.map fun c => (c.1, toReport c.2)).toList ++ emitted, base', ?_, ?_,
      finalRelated, ?_⟩
    · simp [eraseWord, run, erased]
    · cases completed with
      | none =>
        simp only at advanced
        subst advanced
        simpa using chain
      | some completed =>
        exact .cons advanced chain
    · have outputs_cons : outputs (event :: rest) = outputs [event] ++ outputs rest := by
        cases event <;> rfl
      have mapped : List.map (fun event => event.2.output)
          (completed.map fun c => (c.1, toReport c.2)).toList =
            (completed.map fun c => c.2.output).toList := by
        cases completed <;> rfl
      rw [outputs_cons, List.map_append, mapped, List.append_assoc, counted, ← List.append_assoc,
        single, List.append_assoc]

/-- Soundness from startup: an admitted word from an idle startup erases to an
    admitted baseline word from the same plant, with the same applications. -/
theorem erase_sound_start (law : Law) (row : Triad) {source target : Config}
    {events : List Microevent} (walk : Walk law row source events target)
    (startup : source.phase = .Idle ∧ source.hidden.pending = none) :
    ∃ final emitted base', eraseWord ⟨none, none⟩ events = ok (final, emitted) ∧
      Chain (toModel law) row (toAugmented source.hidden.plant) emitted base' ∧
      Sim law row target final base' ∧
      emitted.map (fun event => event.2.output) ++ final.output.toList = outputs events := by
  have related : Sim law row source ⟨none, none⟩ (toAugmented source.hidden.plant) := by
    simp [Sim, startup.1, startup.2]
  simpa using erase_sound law row walk ⟨none, none⟩ _ related

/-- The expansion of one baseline event with chosen waits (§6.4): send its
    pull, optionally wait, apply its output, optionally wait, receive its
    stage and value. -/
def expand (waits : Bool × Bool) (event : BaseEvent) : List Microevent :=
  [.Send event.1] ++ (if waits.1 then [.Wait] else []) ++ [.Apply event.2.output] ++
    (if waits.2 then [.Wait] else []) ++ [.Receive ⟨fromStage event.2.stage, event.2.lean⟩]

def expandAll : List ((Bool × Bool) × BaseEvent) → List Microevent
  | [] => []
  | (waits, event) :: rest => expand waits event ++ expandAll rest

private theorem expand_walk (law : Law) (row : Triad) (waits : Bool × Bool)
    (drawn : Option Pull) (report : DelayedEvidence.Report) (source target : Plant)
    (step : DelayedEvidence.Step (toModel law) row drawn report (toAugmented source) (toAugmented target)) :
    Walk law row ⟨.Idle, ⟨source, none⟩⟩ (expand waits (drawn, report)) ⟨.Idle, ⟨target, none⟩⟩ := by
  obtain ⟨applied, observed⟩ := (step_iff_applies law row drawn report source target).mp step
  let pending : Hidden := ⟨target, some (fromStage report.stage)⟩
  have receive (elapsed : U8) :
      Walk law row ⟨.Report elapsed, pending⟩ [.Receive ⟨fromStage report.stage, report.lean⟩]
        ⟨.Idle, ⟨target, none⟩⟩ :=
    .cons (by simp [ChannelStep, pending, observed, sampled_from]) (.nil _)
  have apply (waited : U8) : ChannelStep law row ⟨.Command drawn waited, ⟨source, none⟩⟩
      (.Apply report.output) ⟨.Report 0#u8, pending⟩ := by
    simpa [ChannelStep, pending] using applied
  have later : ChannelStep law row ⟨.Report 0#u8, pending⟩ .Wait ⟨.Report 1#u8, pending⟩ := by
    simp [ChannelStep, pending]
  have start : ChannelStep law row ⟨.Idle, ⟨source, none⟩⟩ (.Send drawn)
      ⟨.Command drawn 0#u8, ⟨source, none⟩⟩ := by
    simp [ChannelStep]
  have waited : ChannelStep law row ⟨.Command drawn 0#u8, ⟨source, none⟩⟩ .Wait
      ⟨.Command drawn 1#u8, ⟨source, none⟩⟩ := by
    simp [ChannelStep]
  obtain ⟨commandWait, reportWait⟩ := waits
  cases commandWait <;> cases reportWait <;> simp only [expand, if_true, if_false,
      Bool.false_eq_true, List.cons_append, List.nil_append]
  · exact .cons start (.cons (apply _) (receive _))
  · exact .cons start (.cons (apply _) (.cons later (receive _)))
  · exact .cons start (.cons waited (.cons (apply _) (receive _)))
  · exact .cons start (.cons waited (.cons (apply _) (.cons later (receive _))))

/-- RQ19 §6.4, completeness. Every admitted baseline word is the erasure of an
    admitted stop-and-wait word, for every choice of the permitted waits in
    each transaction: the expansion walks from idle to idle over the same plant
    states and erases back to the baseline word itself. -/
theorem erase_complete (law : Law) (row : Triad) {source target : DelayedEvidence.AugmentedState}
    {events : List BaseEvent} (chain : Chain (toModel law) row source events target)
    (waits : List (Bool × Bool)) (sized : waits.length = events.length) :
    Walk law row ⟨.Idle, ⟨ofAugmented source, none⟩⟩ (expandAll (waits.zip events))
        ⟨.Idle, ⟨ofAugmented target, none⟩⟩ ∧
      eraseWord ⟨none, none⟩ (expandAll (waits.zip events)) = ok (⟨none, none⟩, events) := by
  induction chain generalizing waits with
  | nil state =>
    cases waits with
    | nil => exact ⟨.nil _, rfl⟩
    | cons _ _ => simp at sized
  | @cons source middle target drawn report rest step _ ih =>
    cases waits with
    | nil => simp at sized
    | cons first others =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at sized
      obtain ⟨walk, erased⟩ := ih others sized
      have head :=
        expand_walk law row first drawn report (ofAugmented source) (ofAugmented middle)
          (by simpa only [to_of] using step)
      refine ⟨?_, ?_⟩
      · simpa only [List.zip_cons_cons, expandAll] using head.append walk
      · obtain ⟨commandWait, reportWait⟩ := first
        obtain ⟨output, stage, lean⟩ := report
        cases commandWait <;> cases reportWait <;>
          simp [List.zip_cons_cons, expandAll, expand, eraseWord, erase_value, eraseF, erased,
            toReport, to_from]


/-! ## Transfer at the boundary (§6.4)

The baseline `Run` of `Regulation` and `DisturbedRegulation` is an infinite
sequence of completed rounds chosen by a `RichPolicy` over completed events. A
stop-and-wait run is a different object: its policy sees microevents, and it
has no completed round while a transaction is open. The transfers below are
stated for the step relations and for finite words; the run-level corollaries
(known-law cutoff of one completed application, the pathwise Disturbed
obstruction) are not restated here. They need a stop-and-wait run structure
and a policy translation in each direction, which this module does not yet
define. -/

theorem paths_iff_walk (law : Law) (row : Triad) (initial : Config → Prop)
    (events : List Microevent) (config : Config) :
    Paths law row initial events config ↔ ∃ start, initial start ∧ Walk law row start events config := by
  induction events generalizing initial with
  | nil =>
    simp only [Paths]
    constructor
    · intro holds; exact ⟨config, holds, .nil config⟩
    · rintro ⟨start, holds, walk⟩; cases walk; exact holds
  | cons event rest ih =>
    simp only [Paths, ih]
    constructor
    · rintro ⟨middle, ⟨start, holds, step⟩, walk⟩
      exact ⟨start, holds, .cons step walk⟩
    · rintro ⟨start, holds, walk⟩
      cases walk with
      | cons step walk => exact ⟨_, ⟨start, holds, step⟩, walk⟩

theorem erase_word_total (ledger : Ledger) (events : List Microevent) :
    ∃ result, eraseWord ledger events = ok result := by
  induction events generalizing ledger with
  | nil => exact ⟨_, rfl⟩
  | cons event rest ih =>
    obtain ⟨⟨final, erased⟩, run⟩ := ih (eraseF ledger event).1
    refine ⟨(final, ((eraseF ledger event).2.map fun completed =>
      (completed.1, toReport completed.2)).toList ++ erased), ?_⟩
    simp only [eraseWord, erase_value, bind_tc_ok]
    rcases split : eraseF ledger event with ⟨next, emitted⟩
    rw [split] at run
    simp only at run
    simp [run]

/-- Boundary filtering, sound half. After any microevent word whose filter ends
    idle, every plant the actual stop-and-wait filter retains is retained by
    the baseline relational filter after the erased word, from the same
    startup sample. The baseline side is `DelayedEvidence.Paths`, which
    `DelayedEvidence.prefix_exact` identifies with the actual baseline filter. -/
theorem boundary_sound (law : Law) (row : Triad) (sample : State) (events : List Microevent) :
    ∃ final ledger erased,
      (do let session ← channel.initial law row sample
          follow session events) = ok final ∧
      eraseWord ⟨none, none⟩ events = ok (ledger, erased) ∧
      (final.phase = .Idle → ∀ plant, Contains final.belief ⟨plant, none⟩ →
        DelayedEvidence.Paths (toModel law) row (fun start => start.old = sample) erased
          (toAugmented plant)) := by
  obtain ⟨final, run, _, _, represented⟩ := prefix_exact law row sample events
  obtain ⟨⟨ledger, erased⟩, erasedRun⟩ := erase_word_total ⟨none, none⟩ events
  refine ⟨final, ledger, erased, run, erasedRun, ?_⟩
  intro idle plant present
  have reached := (represented ⟨final.phase, ⟨plant, none⟩⟩).mp ⟨rfl, present⟩
  obtain ⟨start, started, walk⟩ := (paths_iff_walk law row _ events _).mp reached
  obtain ⟨phase, pending, old⟩ := started
  obtain ⟨final', emitted, base', erasedRun', chain, related, _⟩ :=
    erase_sound_start law row walk ⟨phase, pending⟩
  rw [erasedRun] at erasedRun'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok.inj erasedRun')
  simp only [Sim, idle] at related
  obtain ⟨_, based, _⟩ := related
  rw [paths_iff_chain]
  rw [based] at chain
  exact ⟨_, old, chain⟩

/-- The expansion erases back to its baseline word, whatever the waits. -/
theorem erase_expand (events : List BaseEvent) (waits : List (Bool × Bool))
    (sized : waits.length = events.length) :
    eraseWord ⟨none, none⟩ (expandAll (waits.zip events)) = ok (⟨none, none⟩, events) := by
  induction events generalizing waits with
  | nil => cases waits <;> simp_all [expandAll, eraseWord]
  | cons event rest ih =>
    cases waits with
    | nil => simp at sized
    | cons first others =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at sized
      have erased := ih others sized
      obtain ⟨commandWait, reportWait⟩ := first
      obtain ⟨drawn, output, stage, lean⟩ := event
      cases commandWait <;> cases reportWait <;>
        simp [List.zip_cons_cons, expandAll, expand, eraseWord, erase_value, eraseF, erased,
          toReport, to_from]

/-- Boundary filtering, exact on expansions (§6.4). For every baseline word and
    every choice of the permitted waits, the stop-and-wait filter after the
    expanded word retains exactly the plants the baseline relational filter
    retains after the baseline word, from the same startup sample. -/
theorem boundary_exact (law : Law) (row : Triad) (sample : State) (events : List BaseEvent)
    (waits : List (Bool × Bool)) (sized : waits.length = events.length) :
    ∃ final,
      (do let session ← channel.initial law row sample
          follow session (expandAll (waits.zip events))) = ok final ∧
      ∀ plant, Contains final.belief ⟨plant, none⟩ ↔
        DelayedEvidence.Paths (toModel law) row (fun start => start.old = sample) events
          (toAugmented plant) := by
  obtain ⟨final, run, _, _, represented⟩ := prefix_exact law row sample (expandAll (waits.zip events))
  refine ⟨final, run, fun plant => ?_⟩
  rw [paths_iff_chain]
  constructor
  · intro present
    have reached := (represented ⟨final.phase, ⟨plant, none⟩⟩).mp ⟨rfl, present⟩
    obtain ⟨start, ⟨phase, pending, old⟩, walk⟩ := (paths_iff_walk law row _ _ _).mp reached
    obtain ⟨final', emitted, base', erasedRun, chain, related, _⟩ :=
      erase_sound_start law row walk ⟨phase, pending⟩
    rw [erase_expand events waits sized] at erasedRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj erasedRun)
    have based : base' = toAugmented plant := by
      unfold Sim at related
      split at related
      · exact related.2.1
      · exact related.2.1
      · obtain ⟨_, _, _, held, _⟩ := related
        cases held
    rw [based] at chain
    exact ⟨_, old, chain⟩
  · rintro ⟨start, old, chain⟩
    obtain ⟨walk, _⟩ := erase_complete law row chain waits sized
    have reached : Paths law row (Start sample) (expandAll (waits.zip events))
        ⟨.Idle, ⟨ofAugmented (toAugmented plant), none⟩⟩ :=
      (paths_iff_walk law row _ _ _).mpr ⟨_, ⟨rfl, rfl, old⟩, walk⟩
    exact ((represented _).mpr reached).2

end Ethos.Verification.Channel

/-! ## Kernel-evaluable restatements

The extracted lean and output equalities compare `Isize` discriminants, which
the kernel cannot evaluate. Each definition below copies one extracted body
with only those two primitives replaced by `decide`, and is proved equal to the
extracted function for every input (`*_kernel`). Evaluation runs on the copy;
every result transfers to the extracted code. -/

namespace channel.kernel

open Aeneas Aeneas.Std Result

def eqK (left right : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις») : Result Bool :=
  ok (decide (left = right))

def spectrumK (left right : ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα») : Result Bool :=
  ok (decide (left = right))

def model_admitsK
  (model : Law) (current : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις»)
  (output : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις»)
  (next : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις») :
  Result Bool
  := do
  match model with
  | Law.Frozen =>
    eqK
      next current
  | Law.Assimilation =>
    eqK
      next output
  | Law.Disturbed =>
    let x ←
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι» output
        ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ἔλλειψις»
    let b ←
      eqK
        next x
    if b
    then ok true
    else
      let x1 ←
        ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι» output
          ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Μέσον»
      let b1 ←
        eqK
          next x1
      if b1
      then ok true
      else
        let x2 ←
          ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι» output
            ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ὑπερβολή»
        eqK
          next x2

def same_stateK (left : State) (right : State) : Result Bool := do
  let b ←
    eqK
      left.old right.old
  if b
  then
    eqK
      left.current right.current
  else ok false

def same_hiddenK (left : Hidden) (right : Hidden) : Result Bool := do
  let b ← same_stateK left.plant right.plant
  if b
  then same_pending left.pending right.pending
  else ok false

def appliesK
  (model : Law) (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (source : State)
  (target : State) (applied_pull : Option ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις»)
  (output : ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα») :
  Result Bool
  := do
  let realized ← realize row source.current applied_pull
  let b ←
    eqK
      target.old source.current
  if b
  then
    let b1 ←
      spectrumK
        output realized
    if b1
    then
      let x ← ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«κατάστασις» realized
      model_admitsK model source.current x target.current
    else ok false
  else ok false

def stepK
  (model : Law) (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (source : Channel)
  (event : Microevent) (target : Channel) :
  Result Bool
  := do
  match source.phase with
  | Phase.Idle =>
    match event with
    | Microevent.Send pull =>
      let b ← same_phase target.phase (Phase.Command pull 0#u8)
      if b
      then
        let b1 ← same_pending source.hidden.pending none
        if b1
        then same_hiddenK source.hidden target.hidden
        else ok false
      else ok false
    | Microevent.Wait => ok false
    | Microevent.Apply _ => ok false
    | Microevent.Receive _ => ok false
  | Phase.Command pull waited =>
    match event with
    | Microevent.Send _ => ok false
    | Microevent.Wait =>
      let i ← command_deadline
      if waited < i
      then
        let i1 ← waited + 1#u8
        let b ← same_phase target.phase (Phase.Command pull i1)
        if b
        then
          let b1 ← same_pending source.hidden.pending none
          if b1
          then same_hiddenK source.hidden target.hidden
          else ok false
        else ok false
      else ok false
    | Microevent.Apply output =>
      let b ← same_phase target.phase (Phase.Report 0#u8)
      if b
      then
        let b1 ← same_pending source.hidden.pending none
        if b1
        then
          let b2 ← same_pending target.hidden.pending none
          if b2
          then ok false
          else
            appliesK model row source.hidden.plant target.hidden.plant pull
              output
        else ok false
      else ok false
    | Microevent.Receive _ => ok false
  | Phase.Report waited =>
    match event with
    | Microevent.Send _ => ok false
    | Microevent.Wait =>
      let i ← report_deadline
      if waited < i
      then
        let i1 ← waited + 1#u8
        let b ← same_phase target.phase (Phase.Report i1)
        if b
        then
          let b1 ← same_pending source.hidden.pending none
          if b1
          then ok false
          else same_hiddenK source.hidden target.hidden
        else ok false
      else ok false
    | Microevent.Apply _ => ok false
    | Microevent.Receive sample =>
      match source.hidden.pending with
      | none => ok false
      | some stage =>
        let b ← same_phase target.phase Phase.Idle
        if b
        then
          let b1 ← same_stage sample.stage stage
          if b1
          then
            let x ← sampled stage source.hidden.plant
            let b2 ←
              eqK
                sample.lean x
            if b2
            then
              let b3 ← same_stateK source.hidden.plant target.hidden.plant
              if b3
              then same_pending target.hidden.pending none
              else ok false
            else ok false
          else ok false
        else ok false

def carriedK
  (model : Law) (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (belief : Belief)
  (event : Microevent) (source : Channel) (target : Channel) :
  Result Bool
  := do
  let b ← contains belief source.hidden
  if b
  then stepK model row source event target
  else ok false

def successorK
  (model : Law) (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (phase : Phase)
  (belief : Belief) (event : Microevent) (target : Hidden) :
  Result Bool
  := do
  let p ← advance phase event
  match event with
  | Microevent.Send _ =>
    carriedK model row belief event { phase, hidden := target }
      { phase := p, hidden := target }
  | Microevent.Wait =>
    carriedK model row belief Microevent.Wait { phase, hidden := target }
      { phase := p, hidden := target }
  | Microevent.Apply _ =>
    let b ← current_possible belief.quiescent target.plant.old
    if b
    then
      stepK model row
        {
          phase,
          hidden :=
            {
              plant :=
                {
                  old := ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Μέσον»,
                  current := target.plant.old
                },
              pending := none
            }
        } event { phase := p, hidden := target }
    else ok false
  | Microevent.Receive _ =>
    let present ←
      carriedK model row belief event
        { phase, hidden := { target with pending := (some Sampling.Now) } }
        { phase := p, hidden := target }
    if present
    then ok true
    else
      carriedK model row belief event
        { phase, hidden := { target with pending := (some Sampling.OneBack) } }
        { phase := p, hidden := target }

def update_rowK
  (model : Law) (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (phase : Phase)
  (belief : Belief) (event : Microevent) (pending : Option Sampling)
  (old : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις») :
  Result LeanSet
  := do
  let b ←
    successorK model row phase belief event
      {
        plant :=
          {
            old,
            current := ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ἔλλειψις»
          },
        pending
      }
  let b1 ←
    successorK model row phase belief event
      {
        plant :=
          { old, current := ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Μέσον»
          },
        pending
      }
  let b2 ←
    successorK model row phase belief event
      {
        plant :=
          {
            old,
            current := ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ὑπερβολή»
          },
        pending
      }
  ok { deficiency := b, mean := b1, excess := b2 }

def update_plantK
  (model : Law) (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (phase : Phase)
  (belief : Belief) (event : Microevent) (pending : Option Sampling) :
  Result Plant
  := do
  let ls ←
    update_rowK model row phase belief event pending
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ἔλλειψις»
  let ls1 ←
    update_rowK model row phase belief event pending
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Μέσον»
  let ls2 ←
    update_rowK model row phase belief event pending
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ὑπερβολή»
  ok { old_deficiency := ls, old_mean := ls1, old_excess := ls2 }

def updateK
  (model : Law) (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (phase : Phase)
  (belief : Belief) (event : Microevent) :
  Result Belief
  := do
  let p ← update_plantK model row phase belief event none
  let p1 ← update_plantK model row phase belief event (some Sampling.Now)
  let p2 ← update_plantK model row phase belief event (some Sampling.OneBack)
  ok { quiescent := p, now := p1, one_back := p2 }

def consumeK (session : Session) (event : Microevent) : Result Session := do
  let belief ←
    updateK session.model session.row session.phase session.belief event
  let phase ← advance session.phase event
  ok { session with phase, belief }

def initialK
  (model : Law) (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς»)
  (sample : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις») :
  Result Session
  := do
  let b ←
    eqK
      sample ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ἔλλειψις»
  let ls ← constant_row b
  let b1 ←
    eqK
      sample ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Μέσον»
  let ls1 ← constant_row b1
  let b2 ←
    eqK
      sample ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ὑπερβολή»
  let ls2 ← constant_row b2
  let p ← empty_plant
  ok
    {
      model,
      row,
      phase := Phase.Idle,
      belief :=
        {
          quiescent :=
            { old_deficiency := ls, old_mean := ls1, old_excess := ls2 },
          now := p,
          one_back := p
        }
    }


/-- The extracted emptiness flag, total. -/
def nonemptyB (belief : Belief) : Bool :=
  match nonempty belief with
  | ok flag => flag
  | _ => false

/-- Exactly one of the two fixed-law components is inhabited. -/
def namedB (frozen assimilation : Session) : Bool :=
  nonemptyB frozen.belief != nonemptyB assimilation.belief

def nextK (session : Session) (event : Microevent) : Session :=
  match consumeK session event with
  | ok next => next
  | _ => session

def admittedB (frozen assimilation : Session) (event : Microevent) : Bool :=
  nonemptyB (nextK frozen event).belief || nonemptyB (nextK assimilation event).belief

def sends : List Microevent :=
  [.Send none, .Send (some .«ΠρὸςἜλλειψιν»), .Send (some .«ΠρὸςὙπερβολήν»)]

def outputsOf (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») :
    List ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα» :=
  [ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ἔλλειψις»,
    ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Μέσον»,
    ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ὑπερβολή»].filterMap fun lean =>
    match ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς».«κατὰ_κατάστασιν» row lean with
    | ok output => some output
    | _ => none

def receipts : List Microevent :=
  [Sampling.Now, Sampling.OneBack].flatMap fun stage =>
    [ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ἔλλειψις»,
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Μέσον»,
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«Ὑπερβολή»].map fun lean =>
      .Receive ⟨stage, lean⟩

/-- The environment's microevents outside idle: a wait, an application with
    one of the row's three outputs, a receipt of one of six packets. -/
def environment (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») : List Microevent :=
  .Wait :: (outputsOf row).map .Apply ++ receipts

def startK (law : Law) (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς»)
    (sample : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις») : Session :=
  match initialK law row sample with
  | ok session => session
  | _ => ⟨law, row, .Idle, ⟨⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩⟩,
      ⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩⟩,
      ⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩⟩⟩⟩

def maskFiber (bits : Nat) : Plant :=
  ⟨⟨bits.testBit 0, bits.testBit 1, bits.testBit 2⟩, ⟨bits.testBit 3, bits.testBit 4, bits.testBit 5⟩,
    ⟨bits.testBit 6, bits.testBit 7, bits.testBit 8⟩⟩

/-- A 27-bit belief mask: the quiescent fiber, then `Now`, then `OneBack`. -/
def maskBelief (bits : Nat) : Belief :=
  ⟨maskFiber bits, maskFiber (bits >>> 9), maskFiber (bits >>> 18)⟩

def frozenOf (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (entry : Entry) : Session :=
  ⟨.Frozen, row, entry.phase, maskBelief entry.frozen⟩

def assimilationOf (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (entry : Entry) : Session :=
  ⟨.Assimilation, row, entry.phase, maskBelief entry.assimilation⟩

/-- The joint successor is the table entry at this index. -/
def lands (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (frozen assimilation : Session)
    (index : Nat) : Bool :=
  match table[index]? with
  | some entry => decide (frozen = frozenOf row entry) && decide (assimilation = assimilationOf row entry)
  | none => false

/-- An empty slot means the microevent is not admitted; a filled slot means it
    is admitted and the actual joint successor is that entry. -/
def edgeOk (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (frozen assimilation : Session)
    (event : Microevent) : Option Nat → Bool
  | none => !admittedB frozen assimilation event
  | some index => admittedB frozen assimilation event &&
      lands row (nextK frozen event) (nextK assimilation event) index

def rankAt (index : Nat) : Nat :=
  match table[index]? with
  | some entry => entry.rank
  | none => 0

/-- One entry is locally consistent: every slot is the actual successor, a
    named belief has rank 0, an idle one has rank one more than its best send,
    and a busy one rank one more than its worst admitted microevent. -/
def entryOk (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») (entry : Entry) : Bool :=
  let frozen := frozenOf row entry
  let assimilation := assimilationOf row entry
  let sent := sends.zip entry.sendNext
  let heard := (environment row).zip entry.envNext
  (entry.sendNext.length == 3 && entry.envNext.length == 10 &&
    sent.all (fun slot => edgeOk row frozen assimilation slot.1 slot.2) &&
    heard.all (fun slot => edgeOk row frozen assimilation slot.1 slot.2)) &&
  if namedB frozen assimilation then entry.rank == 0
  else
    entry.rank != 0 &&
      match entry.phase with
      | .Idle =>
        sent.any (fun slot => slot.2.any fun index => rankAt index + 1 == entry.rank) &&
          sent.all (fun slot => slot.2.all fun index => entry.rank ≤ rankAt index + 1)
      | _ =>
        heard.any (fun slot => slot.2.any fun index => entry.rank ≤ rankAt index + 1) &&
          heard.all (fun slot => slot.2.all fun index => rankAt index + 1 ≤ entry.rank)

def tableOk (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς») : Bool := table.all (entryOk row)

def startIndex : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις» → Nat
  | .«Ἔλλειψις» => 0
  | .«Μέσον» => 1
  | .«Ὑπερβολή» => 2

/-- The startup sessions are the leading entries, with rank 13. -/
def startOk (row : ethos.«ἦθος».«φάσμα».«κατάλογος».«Τριάς»)
    (sample : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις») : Bool :=
  match table[startIndex sample]? with
  | some entry => decide (startK .Frozen row sample = frozenOf row entry) &&
      decide (startK .Assimilation row sample = assimilationOf row entry) && entry.rank == 13
  | none => false

end channel.kernel

namespace Ethos.Verification.Channel

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)

theorem eq_kernel :
    channel.ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».Insts.«CoreCmpPartialEqἨθικὴΚατάστασις».eq =
      channel.kernel.eqK := by
  funext left right; exact lean_eq_value left right

theorem spectrum_kernel :
    ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».Insts.«CoreCmpPartialEqἨθικὸνΦάσμα».eq =
      channel.kernel.spectrumK := by
  funext left right; exact spectrum_eq_value left right

theorem model_admits_kernel : channel.model_admits = channel.kernel.model_admitsK := by
  funext law current output next
  unfold channel.model_admits channel.kernel.model_admitsK
  simp only [eq_kernel]
  rfl

theorem same_state_kernel : channel.same_state = channel.kernel.same_stateK := by
  funext left right
  unfold channel.same_state channel.kernel.same_stateK
  simp only [eq_kernel]

theorem same_hidden_kernel : channel.same_hidden = channel.kernel.same_hiddenK := by
  funext left right
  unfold channel.same_hidden channel.kernel.same_hiddenK
  simp only [same_state_kernel]

theorem applies_kernel : channel.applies = channel.kernel.appliesK := by
  funext law row source target drawn output
  unfold channel.applies channel.kernel.appliesK
  simp only [eq_kernel, spectrum_kernel, model_admits_kernel]

theorem step_kernel : channel.step = channel.kernel.stepK := by
  funext law row source event target
  unfold channel.step channel.kernel.stepK
  simp only [eq_kernel, same_hidden_kernel, same_state_kernel, applies_kernel]
  rfl

theorem carried_kernel : channel.carried = channel.kernel.carriedK := by
  funext law row belief event source target
  unfold channel.carried channel.kernel.carriedK
  simp only [step_kernel]

theorem successor_kernel : channel.successor = channel.kernel.successorK := by
  funext law row phase belief event target
  unfold channel.successor channel.kernel.successorK
  simp only [step_kernel, carried_kernel]
  rfl

theorem update_row_kernel : channel.update_row = channel.kernel.update_rowK := by
  funext law row phase belief event pending old
  unfold channel.update_row channel.kernel.update_rowK
  simp only [successor_kernel]

theorem update_plant_kernel : channel.update_plant = channel.kernel.update_plantK := by
  funext law row phase belief event pending
  unfold channel.update_plant channel.kernel.update_plantK
  simp only [update_row_kernel]

theorem update_kernel : channel.update = channel.kernel.updateK := by
  funext law row phase belief event
  unfold channel.update channel.kernel.updateK
  simp only [update_plant_kernel]

theorem consume_kernel : channel.consume = channel.kernel.consumeK := by
  funext session event
  unfold channel.consume channel.kernel.consumeK
  simp only [update_kernel]

theorem initial_kernel : channel.initial = channel.kernel.initialK := by
  funext law row sample
  unfold channel.initial channel.kernel.initialK
  simp only [eq_kernel]

/-! ## The microevent bound (RQ19 §6.4) -/

private def fiberFlag (fiber : Fiber) : Bool :=
  currentFlag fiber .«Ἔλλειψις» || currentFlag fiber .«Μέσον» || currentFlag fiber .«Ὑπερβολή»

private theorem current_flag_iff (fiber : Fiber) (current : State) :
    currentFlag fiber current = true ↔ ∃ old, slot (oldRow fiber old) current = true := by
  simp only [currentFlag, Bool.or_eq_true, exists_lean, oldRow]
  tauto

private theorem fiber_flag_iff (fiber : Fiber) :
    fiberFlag fiber = true ↔ ∃ old current, slot (oldRow fiber old) current = true := by
  simp only [fiberFlag, Bool.or_eq_true, current_flag_iff]
  constructor
  · rintro ((⟨old, h⟩ | ⟨old, h⟩) | ⟨old, h⟩) <;> exact ⟨old, _, h⟩
  · rintro ⟨old, current, h⟩
    cases current
    · exact Or.inl (Or.inr ⟨old, h⟩)
    · exact Or.inr ⟨old, h⟩
    · exact Or.inl (Or.inl ⟨old, h⟩)

private theorem plant_nonempty_value (fiber : Fiber) :
    channel.plant_nonempty fiber = ok (fiberFlag fiber) := by
  simp only [channel.plant_nonempty, current_value, bind_tc_ok]
  cases a : currentFlag fiber .«Ἔλλειψις» <;> cases b : currentFlag fiber .«Μέσον» <;>
    simp [fiberFlag, a, b]

theorem nonempty_exact (belief : Belief) :
    channel.nonempty belief = ok true ↔ Nonempty belief := by
  have value : channel.nonempty belief = ok (fiberFlag belief.quiescent || fiberFlag belief.now ||
      fiberFlag belief.one_back) := by
    simp only [channel.nonempty, plant_nonempty_value, bind_tc_ok]
    cases fiberFlag belief.quiescent <;> cases fiberFlag belief.now <;> simp
  rw [value, Result.ok.injEq, Bool.or_eq_true, Bool.or_eq_true, fiber_flag_iff, fiber_flag_iff,
    fiber_flag_iff]
  constructor
  · rintro ((⟨old, current, h⟩ | ⟨old, current, h⟩) | ⟨old, current, h⟩)
    · exact ⟨⟨⟨old, current⟩, none⟩, h⟩
    · exact ⟨⟨⟨old, current⟩, some .Now⟩, h⟩
    · exact ⟨⟨⟨old, current⟩, some .OneBack⟩, h⟩
  · rintro ⟨⟨⟨old, current⟩, pending⟩, h⟩
    rcases pending with _ | ⟨_ | _⟩
    · exact Or.inl (Or.inl ⟨old, current, h⟩)
    · exact Or.inl (Or.inr ⟨old, current, h⟩)
    · exact Or.inr ⟨old, current, h⟩

/-- Exactly one fixed-law component is inhabited: the law is named. -/
def Named (frozen assimilation : Session) : Prop :=
  (Nonempty frozen.belief ∧ ¬ Nonempty assimilation.belief) ∨
    (¬ Nonempty frozen.belief ∧ Nonempty assimilation.belief)

/-- The joint successor exists in the extracted consumer and is inhabited. -/
def Admitted (frozen assimilation : Session) (event : Microevent) (frozen' assimilation' : Session) :
    Prop :=
  channel.consume frozen event = ok frozen' ∧ channel.consume assimilation event = ok assimilation' ∧
    (Nonempty frozen'.belief ∨ Nonempty assimilation'.belief)

/-- Identification of the Frozen/Assimilation pair within `n` public
    microevents, over the extracted consumer: named now, or in idle some send
    after which it is identified within `n`, or outside idle some microevent is
    admitted and after every admitted one it is identified within `n`. Every
    microevent counts one: send, silent wait, application, receipt (§6.4). -/
def Identifies : Nat → Session → Session → Prop
  | 0, frozen, assimilation => Named frozen assimilation
  | n + 1, frozen, assimilation =>
    Named frozen assimilation ∨
      (frozen.phase = .Idle ∧ ∃ drawn frozen' assimilation',
        Admitted frozen assimilation (.Send drawn) frozen' assimilation' ∧
          Identifies n frozen' assimilation') ∨
      (frozen.phase ≠ .Idle ∧ (∃ event frozen' assimilation',
          Admitted frozen assimilation event frozen' assimilation') ∧
        ∀ event frozen' assimilation', Admitted frozen assimilation event frozen' assimilation' →
          Identifies n frozen' assimilation')

private theorem consume_next (session : Session) (event : Microevent) :
    channel.consume session event = ok (channel.kernel.nextK session event) := by
  obtain ⟨next, run, _⟩ := consume_exact session event
  rw [consume_kernel] at run ⊢
  simp only [channel.kernel.nextK, run]

private theorem nonempty_b (belief : Belief) :
    channel.kernel.nonemptyB belief = true ↔ Nonempty belief := by
  rw [← nonempty_exact]
  unfold channel.kernel.nonemptyB
  cases channel.nonempty belief <;> simp

private theorem named_b (frozen assimilation : Session) :
    channel.kernel.namedB frozen assimilation = true ↔ Named frozen assimilation := by
  unfold channel.kernel.namedB Named
  rw [← nonempty_b, ← nonempty_b]
  cases channel.kernel.nonemptyB frozen.belief <;> cases channel.kernel.nonemptyB assimilation.belief <;>
    decide

private theorem admitted_b (frozen assimilation : Session) (event : Microevent) :
    channel.kernel.admittedB frozen assimilation event = true ↔
      Admitted frozen assimilation event (channel.kernel.nextK frozen event)
        (channel.kernel.nextK assimilation event) := by
  simp only [channel.kernel.admittedB, Bool.or_eq_true, nonempty_b, Admitted, consume_next,
    true_and]

private theorem admitted_next {frozen assimilation frozen' assimilation' : Session}
    {event : Microevent} (admitted : Admitted frozen assimilation event frozen' assimilation') :
    frozen' = channel.kernel.nextK frozen event ∧
      assimilation' = channel.kernel.nextK assimilation event := by
  obtain ⟨left, right, _⟩ := admitted
  rw [consume_next] at left right
  exact ⟨(Result.ok.inj left).symm, (Result.ok.inj right).symm⟩

private theorem realize_output (row : Triad) (current : State) (drawn : Option Pull)
    (output : Spectrum) (realized : delayed_evidence.realize row current drawn = ok output) :
    output ∈ channel.kernel.outputsOf row := by
  revert realized
  cases row <;> cases current <;> rcases drawn with _ | ⟨_ | _⟩ <;> intro realized <;>
    cases realized <;> decide

/-- Outside idle, only the environment's thirteen-symbol fragment can be
    admitted: no second send while a command is outstanding, and an
    application can only publish one of the row's three outputs. -/
private theorem admitted_environment (session next : Session) (event : Microevent)
    (busy : session.phase ≠ .Idle) (run : channel.consume session event = ok next)
    (inhabited : Nonempty next.belief) : event ∈ channel.kernel.environment session.row := by
  obtain ⟨next', run', _, _, fits⟩ := consume_exact session event
  rw [run] at run'
  cases Result.ok.inj run'
  obtain ⟨hidden, present⟩ := inhabited
  obtain ⟨source, _, step⟩ := (fits ⟨next.phase, hidden⟩).mp ⟨rfl, present⟩
  obtain ⟨model, row, phase, belief⟩ := session
  simp only at busy step ⊢
  cases phase with
  | Idle => exact absurd rfl busy
  | Command drawn waited =>
    cases event with
    | Send _ => simp [ChannelStep] at step
    | Receive _ => simp [ChannelStep] at step
    | Wait => simp [channel.kernel.environment]
    | Apply output =>
      simp only [ChannelStep] at step
      have := realize_output row _ drawn output step.2.2.2.2.1
      simp [channel.kernel.environment, this]
  | Report waited =>
    cases event with
    | Send _ => simp [ChannelStep] at step
    | Apply _ => simp [ChannelStep] at step
    | Wait => simp [channel.kernel.environment]
    | Receive sample =>
      obtain ⟨stage, lean⟩ := sample
      cases stage <;> cases lean <;> simp [channel.kernel.environment, channel.kernel.receipts]

private theorem next_row (session : Session) (event : Microevent) :
    (channel.kernel.nextK session event).row = session.row := by
  obtain ⟨next, run, _, sameRow, _⟩ := consume_exact session event
  rw [consume_next] at run
  rw [Result.ok.inj run]; exact sameRow

private theorem next_model (session : Session) (event : Microevent) :
    (channel.kernel.nextK session event).model = session.model := by
  obtain ⟨next, run, sameModel, _, _⟩ := consume_exact session event
  rw [consume_next] at run
  rw [Result.ok.inj run]; exact sameModel

/-- More microevents never hurt. -/
theorem identifies_mono {m n : Nat} {frozen assimilation : Session}
    (identified : Identifies m frozen assimilation) (fewer : m ≤ n) :
    Identifies n frozen assimilation := by
  induction n generalizing m frozen assimilation with
  | zero => cases Nat.le_zero.mp fewer; exact identified
  | succ n ih =>
    cases m with
    | zero => exact Or.inl identified
    | succ m =>
      have fewer : m ≤ n := Nat.le_of_succ_le_succ fewer
      rcases identified with named | ⟨idle, drawn, frozen', assimilation', admitted, later⟩ |
        ⟨busy, some, every⟩
      · exact Or.inl named
      · exact Or.inr (Or.inl ⟨idle, drawn, frozen', assimilation', admitted, ih later fewer⟩)
      · exact Or.inr (Or.inr ⟨busy, some, fun event frozen' assimilation' admitted =>
          ih (every event frozen' assimilation' admitted) fewer⟩)

private theorem mem_zip_left {α β : Type} {x : α} {left : List α} {right : List β}
    (present : x ∈ left) (sized : left.length = right.length) : ∃ y, (x, y) ∈ left.zip right := by
  induction left generalizing right with
  | nil => cases present
  | cons head tail ih =>
    cases right with
    | nil => simp at sized
    | cons first rest =>
      rcases List.mem_cons.mp present with rfl | later
      · exact ⟨first, by simp⟩
      · obtain ⟨y, found⟩ := ih later (by simpa using sized)
        exact ⟨y, by simp [found]⟩

private theorem edge_some {row : Triad} {frozen assimilation : Session} {event : Microevent}
    {index : Nat} (checked : channel.kernel.edgeOk row frozen assimilation event (some index) = true) :
    Admitted frozen assimilation event (channel.kernel.nextK frozen event)
        (channel.kernel.nextK assimilation event) ∧
      ∃ entry, channel.kernel.table[index]? = some entry ∧
        channel.kernel.nextK frozen event = channel.kernel.frozenOf row entry ∧
        channel.kernel.nextK assimilation event = channel.kernel.assimilationOf row entry ∧
        channel.kernel.rankAt index = entry.rank := by
  simp only [channel.kernel.edgeOk, Bool.and_eq_true] at checked
  refine ⟨(admitted_b _ _ _).mp checked.1, ?_⟩
  have lands := checked.2
  unfold channel.kernel.lands at lands
  cases found : channel.kernel.table[index]? with
  | none => rw [found] at lands; cases lands
  | some entry =>
    rw [found] at lands
    simp only [Bool.and_eq_true, decide_eq_true_eq] at lands
    exact ⟨entry, rfl, lands.1, lands.2, by simp [channel.kernel.rankAt, found]⟩

private theorem edge_none {row : Triad} {frozen assimilation : Session} {event : Microevent}
    (checked : channel.kernel.edgeOk row frozen assimilation event none = true) :
    ¬ Admitted frozen assimilation event (channel.kernel.nextK frozen event)
      (channel.kernel.nextK assimilation event) := by
  simp only [channel.kernel.edgeOk, Bool.not_eq_true'] at checked
  intro admitted
  rw [(admitted_b _ _ _).mpr admitted] at checked
  cases checked

private theorem environment_length (row : Triad) :
    (channel.kernel.environment row).length = 10 := by
  cases row <;> rfl

private theorem entry_checked {row : Triad} (checked : channel.kernel.tableOk row = true)
    {entry : channel.kernel.Entry} (member : entry ∈ channel.kernel.table) :
    channel.kernel.entryOk row entry = true :=
  List.all_eq_true.mp checked entry member

private theorem successor_member {index : Nat} {entry : channel.kernel.Entry}
    (found : channel.kernel.table[index]? = some entry) : entry ∈ channel.kernel.table :=
  List.mem_of_getElem? found

private theorem busy_listed {row : Triad} {entry : channel.kernel.Entry}
    (busy : entry.phase ≠ .Idle) {event : Microevent} {frozen' assimilation' : Session}
    (admitted : Admitted (channel.kernel.frozenOf row entry) (channel.kernel.assimilationOf row entry)
      event frozen' assimilation') :
    event ∈ channel.kernel.environment row := by
  obtain ⟨left, right, inhabited⟩ := admitted
  rcases inhabited with inhabited | inhabited
  · exact admitted_environment (channel.kernel.frozenOf row entry) _ event busy left inhabited
  · exact admitted_environment (channel.kernel.assimilationOf row entry) _ event busy right inhabited

/-- A consistent table is sound upward: every entry is identified within its
    rank. -/
theorem table_upper (row : Triad) (checked : channel.kernel.tableOk row = true) (n : Nat) :
    ∀ entry ∈ channel.kernel.table, entry.rank = n →
      Identifies n (channel.kernel.frozenOf row entry) (channel.kernel.assimilationOf row entry) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro entry member ranked
    have ok := entry_checked checked member
    unfold channel.kernel.entryOk at ok
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨sendSized, envSized⟩, sentOk⟩, heardOk⟩, rest⟩ := ok
    by_cases named : channel.kernel.namedB (channel.kernel.frozenOf row entry)
        (channel.kernel.assimilationOf row entry) = true
    · rw [if_pos named, beq_iff_eq] at rest
      subst ranked; rw [rest]
      exact (named_b _ _).mp named
    · rw [if_neg named, Bool.and_eq_true, bne_iff_ne, ne_eq] at rest
      obtain ⟨positive, choice⟩ := rest
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (ranked ▸ positive)
      cases phase : entry.phase with
      | Idle =>
        rw [phase] at choice
        simp only [Bool.and_eq_true, List.any_eq_true, Option.any_eq_true, beq_iff_eq] at choice
        obtain ⟨⟨⟨event, slot⟩, slotted, index, rfl, closer⟩, _⟩ := choice
        obtain ⟨admitted, next, found, frozenNext, assimilationNext, rankNext⟩ :=
          edge_some (sentOk _ slotted)
        have listed := (List.of_mem_zip slotted).1
        simp only [channel.kernel.sends, List.mem_cons, List.not_mem_nil, or_false] at listed
        have identified : Identifies k (channel.kernel.frozenOf row next)
            (channel.kernel.assimilationOf row next) :=
          ih next.rank (by omega) next (successor_member found) rfl |> fun h =>
            identifies_mono h (by omega)
        refine Or.inr (Or.inl ⟨phase, ?_⟩)
        rcases listed with rfl | rfl | rfl <;>
          exact ⟨_, _, _, admitted, by rw [frozenNext, assimilationNext]; exact identified⟩
      | Command drawn waited | Report waited =>
        all_goals
          rw [phase] at choice
          simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Option.any_eq_true,
            Option.all_eq_true, decide_eq_true_eq] at choice
          have busy : entry.phase ≠ .Idle := by rw [phase]; exact fun h => by cases h
          obtain ⟨⟨⟨event, slot⟩, slotted, index, rfl, _⟩, bounded⟩ := choice
          refine Or.inr (Or.inr ⟨busy, ?_, ?_⟩)
          · exact ⟨event, _, _, (edge_some (heardOk _ slotted)).1⟩
          · intro event frozen' assimilation' admitted
            have listed := busy_listed busy admitted
            obtain ⟨frozenSame, assimilationSame⟩ := admitted_next admitted
            obtain ⟨target, paired⟩ := mem_zip_left listed (by rw [envSized, environment_length])
            cases target with
            | none => exact absurd (by rw [← frozenSame, ← assimilationSame]; exact admitted) (edge_none (heardOk _ paired))
            | some index =>
              obtain ⟨_, next, found, frozenNext, assimilationNext, rankNext⟩ :=
                edge_some (heardOk _ paired)
              have below := bounded _ paired index rfl
              rw [rankNext] at below
              have identified := ih next.rank (by omega) next (successor_member found) rfl
              rw [frozenSame, assimilationSame, frozenNext, assimilationNext]
              exact identifies_mono identified (by omega)

/-- A consistent table is sound downward: no entry is identified in fewer
    microevents than its rank. -/
theorem table_lower (row : Triad) (checked : channel.kernel.tableOk row = true) (n : Nat) :
    ∀ entry ∈ channel.kernel.table,
      Identifies n (channel.kernel.frozenOf row entry) (channel.kernel.assimilationOf row entry) →
        entry.rank ≤ n := by
  induction n with
  | zero =>
    intro entry member identified
    have ok := entry_checked checked member
    unfold channel.kernel.entryOk at ok
    simp only [Bool.and_eq_true] at ok
    rw [if_pos ((named_b _ _).mpr identified), beq_iff_eq] at ok
    exact Nat.le_of_eq (beq_iff_eq.mp ok.2)
  | succ n ih =>
    intro entry member identified
    have ok := entry_checked checked member
    unfold channel.kernel.entryOk at ok
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨sendSized, envSized⟩, sentOk⟩, heardOk⟩, rest⟩ := ok
    by_cases named : channel.kernel.namedB (channel.kernel.frozenOf row entry)
        (channel.kernel.assimilationOf row entry) = true
    · rw [if_pos named, beq_iff_eq] at rest; omega
    rw [if_neg named, Bool.and_eq_true] at rest
    obtain ⟨_, choice⟩ := rest
    rcases identified with direct | ⟨idle, drawn, frozen', assimilation', admitted, later⟩ |
      ⟨busy, _, every⟩
    · exact absurd ((named_b _ _).mpr direct) named
    · have phase : entry.phase = .Idle := idle
      rw [phase] at choice
      simp only [Bool.and_eq_true, List.all_eq_true, Option.all_eq_true, decide_eq_true_eq] at choice
      have listed : channel.Microevent.Send drawn ∈ channel.kernel.sends := by
        rcases drawn with _ | ⟨_ | _⟩ <;> simp [channel.kernel.sends]
      obtain ⟨target, paired⟩ := mem_zip_left listed (by rw [sendSized]; rfl)
      obtain ⟨frozenSame, assimilationSame⟩ := admitted_next admitted
      cases target with
      | none => exact absurd (by rw [← frozenSame, ← assimilationSame]; exact admitted) (edge_none (sentOk _ paired))
      | some index =>
        obtain ⟨_, next, found, frozenNext, assimilationNext, rankNext⟩ :=
          edge_some (sentOk _ paired)
        have bound := choice.2 _ paired index rfl
        rw [frozenSame, frozenNext, assimilationSame, assimilationNext] at later
        have := ih next (successor_member found) later
        omega
    · cases phase : entry.phase with
      | Idle => exact absurd phase busy
      | Command drawn waited | Report waited =>
        all_goals
          rw [phase] at choice
          simp only [Bool.and_eq_true, List.any_eq_true, Option.any_eq_true, decide_eq_true_eq] at choice
          obtain ⟨⟨⟨event, slot⟩, slotted, index, rfl, above⟩, _⟩ := choice
          obtain ⟨admitted, next, found, frozenNext, assimilationNext, rankNext⟩ :=
            edge_some (heardOk _ slotted)
          have later := every _ _ _ admitted
          rw [frozenNext, assimilationNext] at later
          have := ih next (successor_member found) later
          rw [rankNext] at above
          omega

private theorem start_value (law : Law) (row : Triad) (sample : State) :
    channel.initial law row sample = ok (channel.kernel.startK law row sample) := by
  obtain ⟨session, run, _⟩ := initial_exact law row sample
  rw [initial_kernel] at run ⊢
  simp only [channel.kernel.startK, run]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
private theorem table_checked (row : Triad) : channel.kernel.tableOk row = true := by
  cases row <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem start_checked (row : Triad) (sample : State) :
    channel.kernel.startOk row sample = true := by
  cases row <;> cases sample <;> decide +kernel

/-- RQ19 §6.4: from every idle startup, under every triad row, the worst case
    to naming the Frozen/Assimilation pair is 3D + 2M + 8 = 13 public
    microevents at D = M = 1, sharp: some causal sending forces a named law
    within 13 microevents on every admitted continuation, and none within 12.
    The rank table is checked entry by entry by the kernel against the
    extracted consumer (`table_upper`, `table_lower`). -/
theorem microevent_bound (row : Triad) (sample : State) :
    ∃ frozen assimilation,
      channel.initial .Frozen row sample = ok frozen ∧
      channel.initial .Assimilation row sample = ok assimilation ∧
      Identifies (3 * 1 + 2 * 1 + 8) frozen assimilation ∧ ¬ Identifies 12 frozen assimilation := by
  have started := start_checked row sample
  unfold channel.kernel.startOk at started
  cases found : channel.kernel.table[channel.kernel.startIndex sample]? with
  | none => rw [found] at started; cases started
  | some entry =>
    rw [found] at started
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at started
    obtain ⟨⟨frozenStart, assimilationStart⟩, ranked⟩ := started
    refine ⟨_, _, start_value .Frozen row sample, start_value .Assimilation row sample, ?_, ?_⟩
    · rw [frozenStart, assimilationStart]
      exact table_upper row (table_checked row) 13 entry (successor_member found) ranked
    · rw [frozenStart, assimilationStart]
      intro identified
      have := table_lower row (table_checked row) 12 entry (successor_member found) identified
      omega

/-- info: 'Ethos.Verification.Channel.lean_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lean_eq_value
/-- info: 'Ethos.Verification.Channel.spectrum_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spectrum_eq_value
/-- info: 'Ethos.Verification.Channel.same_phase_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms same_phase_value
/-- info: 'Ethos.Verification.Channel.same_hidden_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_hidden_value
/-- info: 'Ethos.Verification.Channel.realize_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms realize_eq
/-- info: 'Ethos.Verification.Channel.model_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms model_exact
/-- info: 'Ethos.Verification.Channel.step_iff_applies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_iff_applies
/-- info: 'Ethos.Verification.Channel.applies_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms applies_exact
/-- info: 'Ethos.Verification.Channel.step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_exact
/-- info: 'Ethos.Verification.Channel.contains_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms contains_exact
/-- info: 'Ethos.Verification.Channel.step_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_phase
/-- info: 'Ethos.Verification.Channel.update_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms update_exact
/-- info: 'Ethos.Verification.Channel.consume_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms consume_exact
/-- info: 'Ethos.Verification.Channel.initial_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial_exact
/-- info: 'Ethos.Verification.Channel.prefix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_exact
/-- info: 'Ethos.Verification.Channel.paths_iff_chain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms paths_iff_chain
/-- info: 'Ethos.Verification.Channel.paths_iff_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paths_iff_walk
/-- info: 'Ethos.Verification.Channel.erase_value' does not depend on any axioms -/
#guard_msgs in
#print axioms erase_value
/-- info: 'Ethos.Verification.Channel.erase_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erase_step
/-- info: 'Ethos.Verification.Channel.erase_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erase_sound
/-- info: 'Ethos.Verification.Channel.erase_sound_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erase_sound_start
/-- info: 'Ethos.Verification.Channel.erase_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erase_complete
/-- info: 'Ethos.Verification.Channel.erase_word_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_word_total
/-- info: 'Ethos.Verification.Channel.erase_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erase_expand
/-- info: 'Ethos.Verification.Channel.boundary_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_sound
/-- info: 'Ethos.Verification.Channel.boundary_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_exact
/-- info: 'Ethos.Verification.Channel.consume_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms consume_kernel
/-- info: 'Ethos.Verification.Channel.initial_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial_kernel
/-- info: 'Ethos.Verification.Channel.nonempty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonempty_exact
/-- info: 'Ethos.Verification.Channel.identifies_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identifies_mono
/-- info: 'Ethos.Verification.Channel.table_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms table_upper
/-- info: 'Ethos.Verification.Channel.table_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms table_lower
/-- info: 'Ethos.Verification.Channel.microevent_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms microevent_bound

end Ethos.Verification.Channel
