import Ethos.Verification.CertificateBundle

open Aeneas Aeneas.Std Result

/-!
# The T0 strategy-certificate checker, its traps and its statuses (RQ18)

The extracted `check_positive` validates a forward-indexed certificate of at
most 64 nodes against a context (row, interface, goal) and a start the caller
supplies, computes every exact belief and the height itself, and in DAG mode
requires equal beliefs where branches join. `check_trap` validates a negative
certificate; `standing` is the five-status layer. The theorems below are
about the extracted functions for every in-memory value:

* `check_post`: acceptance establishes `Valid` (every obligation of RQ18 §5);
* `scratch_exact` (PT1), `height_bound` (PT2), `check_positive_sound` (PT3);
* `goal_binding`, `lean_certificate_not_regime`;
* `trap_disjoint` (N1), `trap_bounded_sound` (N2), `no_conflict`;
* `standing_exact`;
* kernel evaluations of the tracked fixtures.

The capacity is 64 nodes or rows; a certificate that does not fit is
rejected, which says nothing of whether one exists.
-/

namespace Ethos.Verification.Certificate

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence
open Ethos.Verification.ObservationErasure
open Ethos.Verification.RegimeFamily

abbrev Claim := delayed_evidence.Claim
abbrev Interface := delayed_evidence.Interface
abbrev Goal := delayed_evidence.Goal
abbrev Context := delayed_evidence.Context
abbrev Sharing := delayed_evidence.Sharing
abbrev Kind := delayed_evidence.Kind
abbrev Node := delayed_evidence.Node
abbrev Scratch := delayed_evidence.Scratch
abbrev Verdict := delayed_evidence.Verdict
abbrev Step' := delayed_evidence.Step
abbrev TrapRow := delayed_evidence.TrapRow
abbrev Trap := delayed_evidence.Trap
abbrev TrapVerdict := delayed_evidence.TrapVerdict
abbrev Standing := delayed_evidence.Standing

deriving instance DecidableEq for delayed_evidence.Claim, delayed_evidence.Interface,
  delayed_evidence.Goal, delayed_evidence.Sharing, delayed_evidence.Kind,
  delayed_evidence.Verdict, delayed_evidence.TrapVerdict, delayed_evidence.Standing

/-! ## Kernel-evaluable restatements

The extracted lean and output equalities compare `Isize` discriminants, and
array indices are `Usize`; both widths are the opaque platform word, so the
kernel cannot evaluate the extracted bodies. Each definition below copies one
extracted body with only those primitives replaced, and each is proved equal
to the extracted function for every input. Evaluation then runs on the copy,
and every result transfers to the extracted checker. -/

def eqF (left right : State) : Result Bool := ok (decide (left = right))

private theorem lean_eq_value (left right : State) :
    leanEq left right = eqF left right := by
  cases left <;> cases right <;>
    simp [eqF, leanEq, delayed_evidence.ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».Insts.«CoreCmpPartialEqἨθικὴΚατάστασις».eq,
      read_discriminant, ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».read_discriminant]

private theorem spectrum_eq_value (left right : Spectrum) :
    spectrumEq left right = ok (decide (left = right)) := by
  cases left <;> cases right <;> rfl

def admitsF (model : Model) (current output next : State) : Result Bool :=
  match model with
  | .Frozen => eqF next current
  | .Assimilation => eqF next output
  | .Disturbed => do
    let x ← ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι» output .«Ἔλλειψις»
    let b ← eqF next x
    if b then ok true
    else
      let x1 ← ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι» output .«Μέσον»
      let b1 ← eqF next x1
      if b1 then ok true
      else
        let x2 ← ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι» output .«Ὑπερβολή»
        eqF next x2

private theorem admits_value (model : Model) (current output next : State) :
    delayed_evidence.model_admits model current output next = admitsF model current output next := by
  cases model <;> simp only [delayed_evidence.model_admits, admitsF, lean_eq_value]

def transitionF (model : Model) (row : Triad) (source target : AugmentedState)
    (drawn : Option Pull) (report : Report) : Result Bool := do
  let output ← delayed_evidence.realize row source.current drawn
  let sampled ← match report.stage with
    | .Now => ok target.current
    | .OneBack => ok target.old
  let b ← eqF target.old source.current
  if b then
    let b1 ← ok (decide (report.output = output))
    if b1 then
      let x ← position output
      let b2 ← admitsF model source.current x target.current
      if b2 then eqF report.lean sampled else ok false
    else ok false
  else ok false

private theorem transition_value (model : Model) (row : Triad) (source target : AugmentedState)
    (drawn : Option Pull) (report : Report) :
    delayed_evidence.transition model row source target drawn report =
      transitionF model row source target drawn report := by
  simp only [delayed_evidence.transition, transitionF, lean_eq_value, spectrum_eq_value,
    admits_value]
  rfl

def successorF (model : Model) (row : Triad) (belief : Belief) (target : AugmentedState)
    (drawn : Option Pull) (report : Report) : Result Bool := do
  let b ← delayed_evidence.current_possible belief target.old
  if b then transitionF model row ⟨.«Μέσον», target.old⟩ target drawn report else ok false

def updateRowF (model : Model) (row : Triad) (belief : Belief) (old : State)
    (drawn : Option Pull) (report : Report) : Result LeanSet := do
  let deficiency ← successorF model row belief ⟨old, .«Ἔλλειψις»⟩ drawn report
  let mean ← successorF model row belief ⟨old, .«Μέσον»⟩ drawn report
  let excess ← successorF model row belief ⟨old, .«Ὑπερβολή»⟩ drawn report
  ok ⟨deficiency, mean, excess⟩

def updateF (model : Model) (row : Triad) (belief : Belief) (drawn : Option Pull)
    (report : Report) : Result Belief := do
  let deficiency ← updateRowF model row belief .«Ἔλλειψις» drawn report
  let mean ← updateRowF model row belief .«Μέσον» drawn report
  let excess ← updateRowF model row belief .«Ὑπερβολή» drawn report
  ok ⟨deficiency, mean, excess⟩

private theorem update_value (model : Model) (row : Triad) (belief : Belief)
    (drawn : Option Pull) (report : Report) :
    delayed_evidence.update model row belief drawn report = updateF model row belief drawn report := by
  simp only [delayed_evidence.update, delayed_evidence.update_row, delayed_evidence.successor,
    transition_value, updateF, updateRowF, successorF]

def updateSampleF (model : Model) (row : Triad) (belief : Belief) (drawn : Option Pull)
    (sample : delayed_evidence.Sample) : Result Belief := do
  let x ← atState row .«Ἔλλειψις»
  let deficiency ← updateF model row belief drawn ⟨x, sample.stage, sample.lean⟩
  let x1 ← atState row .«Μέσον»
  let mean ← updateF model row belief drawn ⟨x1, sample.stage, sample.lean⟩
  let x2 ← atState row .«Ὑπερβολή»
  let excess ← updateF model row belief drawn ⟨x2, sample.stage, sample.lean⟩
  let b ← delayed_evidence.union_belief deficiency mean
  delayed_evidence.union_belief b excess

private theorem update_sample_value (model : Model) (row : Triad) (belief : Belief)
    (drawn : Option Pull) (sample : delayed_evidence.Sample) :
    delayed_evidence.update_sample model row belief drawn sample =
      updateSampleF model row belief drawn sample := by
  simp only [delayed_evidence.update_sample, update_value, updateSampleF]

def familyUpdateF (row : Triad) (family : Family) (drawn : Option Pull) (report : Report) :
    Result Family := do
  let frozen ← updateF .Frozen row family.frozen drawn report
  let assimilation ← updateF .Assimilation row family.assimilation drawn report
  let disturbed ← updateF .Disturbed row family.disturbed drawn report
  ok ⟨frozen, assimilation, disturbed⟩

def familyUpdateSampleF (row : Triad) (family : Family) (drawn : Option Pull)
    (sample : delayed_evidence.Sample) : Result Family := do
  let frozen ← updateSampleF .Frozen row family.frozen drawn sample
  let assimilation ← updateSampleF .Assimilation row family.assimilation drawn sample
  let disturbed ← updateSampleF .Disturbed row family.disturbed drawn sample
  ok ⟨frozen, assimilation, disturbed⟩

private theorem family_update_value (row : Triad) (family : Family) (drawn : Option Pull)
    (report : Report) :
    delayed_evidence.family_update row family drawn report = familyUpdateF row family drawn report := by
  simp only [delayed_evidence.family_update, update_value, familyUpdateF]

private theorem family_update_sample_value (row : Triad) (family : Family) (drawn : Option Pull)
    (sample : delayed_evidence.Sample) :
    delayed_evidence.family_update_sample row family drawn sample =
      familyUpdateSampleF row family drawn sample := by
  simp only [delayed_evidence.family_update_sample, update_sample_value, familyUpdateSampleF]

def claimHoldsF (claim : Claim) (family : Family) : Result Bool :=
  match claim with
  | .Regime model => do
    let i ← delayed_evidence.identify family
    match i with
    | .Named named => delayed_evidence.same_model named model
    | .Unresolved => ok false
    | .InconsistentHistory => ok false
  | .Current lean => do
    let o ← delayed_evidence.family_current family
    match o with
    | none => ok false
    | some current => eqF current lean

private theorem claim_holds_value (claim : Claim) (family : Family) :
    delayed_evidence.claim_holds claim family = claimHoldsF claim family := by
  cases claim <;> simp only [delayed_evidence.claim_holds, claimHoldsF, lean_eq_value] <;> rfl

def reportAtN (row : Triad) : Nat → Result (Option Report)
  | 0 => do let r ← delayed_evidence.alphabet_report row .«Ἔλλειψις» .Now .«Ἔλλειψις»; ok (some r)
  | 1 => do let r ← delayed_evidence.alphabet_report row .«Ἔλλειψις» .Now .«Μέσον»; ok (some r)
  | 2 => do let r ← delayed_evidence.alphabet_report row .«Ἔλλειψις» .Now .«Ὑπερβολή»; ok (some r)
  | 3 => do let r ← delayed_evidence.alphabet_report row .«Ἔλλειψις» .OneBack .«Ἔλλειψις»; ok (some r)
  | 4 => do let r ← delayed_evidence.alphabet_report row .«Ἔλλειψις» .OneBack .«Μέσον»; ok (some r)
  | 5 => do let r ← delayed_evidence.alphabet_report row .«Ἔλλειψις» .OneBack .«Ὑπερβολή»; ok (some r)
  | 6 => do let r ← delayed_evidence.alphabet_report row .«Μέσον» .Now .«Ἔλλειψις»; ok (some r)
  | 7 => do let r ← delayed_evidence.alphabet_report row .«Μέσον» .Now .«Μέσον»; ok (some r)
  | 8 => do let r ← delayed_evidence.alphabet_report row .«Μέσον» .Now .«Ὑπερβολή»; ok (some r)
  | 9 => do let r ← delayed_evidence.alphabet_report row .«Μέσον» .OneBack .«Ἔλλειψις»; ok (some r)
  | 10 => do let r ← delayed_evidence.alphabet_report row .«Μέσον» .OneBack .«Μέσον»; ok (some r)
  | 11 => do let r ← delayed_evidence.alphabet_report row .«Μέσον» .OneBack .«Ὑπερβολή»; ok (some r)
  | 12 => do let r ← delayed_evidence.alphabet_report row .«Ὑπερβολή» .Now .«Ἔλλειψις»; ok (some r)
  | 13 => do let r ← delayed_evidence.alphabet_report row .«Ὑπερβολή» .Now .«Μέσον»; ok (some r)
  | 14 => do let r ← delayed_evidence.alphabet_report row .«Ὑπερβολή» .Now .«Ὑπερβολή»; ok (some r)
  | 15 => do let r ← delayed_evidence.alphabet_report row .«Ὑπερβολή» .OneBack .«Ἔλλειψις»; ok (some r)
  | 16 => do let r ← delayed_evidence.alphabet_report row .«Ὑπερβολή» .OneBack .«Μέσον»; ok (some r)
  | 17 => do let r ← delayed_evidence.alphabet_report row .«Ὑπερβολή» .OneBack .«Ὑπερβολή»; ok (some r)
  | _ => ok none

theorem report_at_value (row : Triad) (index : Usize) :
    delayed_evidence.report_at row index = reportAtN row index.val := by
  rfl

def sampleAtN : Nat → Result (Option delayed_evidence.Sample)
  | 0 => ok (some ⟨.Now, .«Ἔλλειψις»⟩)
  | 1 => ok (some ⟨.Now, .«Μέσον»⟩)
  | 2 => ok (some ⟨.Now, .«Ὑπερβολή»⟩)
  | 3 => ok (some ⟨.OneBack, .«Ἔλλειψις»⟩)
  | 4 => ok (some ⟨.OneBack, .«Μέσον»⟩)
  | 5 => ok (some ⟨.OneBack, .«Ὑπερβολή»⟩)
  | _ => ok none

theorem sample_at_value (index : Usize) :
    delayed_evidence.sample_at index = sampleAtN index.val := by
  rfl

def successorAtF (row : Triad) (interface : Interface) (family : Family)
    (drawn : Option Pull) (position : U8) : Result (Option Family) :=
  match interface with
  | .Rich => do
    let o ← reportAtN row position.val
    match o with
    | none => ok none
    | some report =>
      let next ← familyUpdateF row family drawn report
      let b ← delayed_evidence.family_nonempty next
      if b then ok (some next) else ok none
  | .Coarse => do
    let o ← sampleAtN position.val
    match o with
    | none => ok none
    | some sample =>
      let next ← familyUpdateSampleF row family drawn sample
      let b ← delayed_evidence.family_nonempty next
      if b then ok (some next) else ok none

private theorem successor_at_value (row : Triad) (interface : Interface) (family : Family)
    (drawn : Option Pull) (position : U8) :
    delayed_evidence.successor_at row interface family drawn position =
      successorAtF row interface family drawn position := by
  cases interface <;>
    simp only [delayed_evidence.successor_at, successorAtF, lift, bind_tc_ok, report_at_value,
      sample_at_value, U8.cast_Usize_val_eq, family_update_value, family_update_sample_value] <;>
    rfl

/-! ## The report and sample alphabets -/

/-- The row's term at each lean, as a total function. -/
def rowAt (row : Triad) (lean : State) : Spectrum :=
  match atState row lean with
  | ok output => output
  | _ => .«Ἀνδρεία»

private theorem at_state_value (row : Triad) (lean : State) :
    atState row lean = ok (rowAt row lean) := by
  cases row <;> cases lean <;> rfl

private theorem position_row_at (row : Triad) (lean : State) :
    position (rowAt row lean) = ok lean := by
  cases row <;> cases lean <;> rfl

private theorem alphabet_value (row : Triad) (output : State) (stage : Stage) (lean : State) :
    delayed_evidence.alphabet_report row output stage lean = ok ⟨rowAt row output, stage, lean⟩ := by
  simp only [delayed_evidence.alphabet_report, at_state_value, bind_tc_ok]

/-- A report of the row's alphabet: its completed output is the row's term at
    the output's own lean. Every admitted report is one (`step_in_alphabet`). -/
def InAlphabet (row : Triad) (report : Report) : Prop :=
  ∃ lean, position report.output = ok lean ∧ atState row lean = ok report.output

/-- The rich index is a bijection between the row's alphabet and `0..18`:
    `report_at` inverts `report_index`, every index below 18 names a report of
    the alphabet, and every other index names nothing. -/
theorem report_index_bijective (row : Triad) :
    (∀ report, InAlphabet row report → ∃ index,
      delayed_evidence.report_index report = ok index ∧ index.val < 18 ∧
        delayed_evidence.report_at row index = ok (some report)) ∧
    (∀ index report, delayed_evidence.report_at row index = ok (some report) →
      InAlphabet row report ∧ delayed_evidence.report_index report = ok index) ∧
    (∀ index : Usize, index.val < 18 → ∃ report,
      delayed_evidence.report_at row index = ok (some report)) ∧
    (∀ index : Usize, 18 ≤ index.val → delayed_evidence.report_at row index = ok none) ∧
    (∀ left right, InAlphabet row left → InAlphabet row right →
      delayed_evidence.report_index left = delayed_evidence.report_index right → left = right) := by
  have forward : ∀ report, InAlphabet row report → ∃ index,
      delayed_evidence.report_index report = ok index ∧ index.val < 18 ∧
        delayed_evidence.report_at row index = ok (some report) := by
    rintro ⟨output, stage, lean⟩ ⟨outputLean, projected, inRow⟩
    have same : output = rowAt row outputLean := by
      rw [at_state_value] at inRow; exact (Result.ok.inj inRow).symm
    subst same
    cases outputLean <;> cases stage <;> cases lean <;>
      exact ⟨_, by simp only [delayed_evidence.report_index, projected, bind_tc_ok]; rfl,
        by simp, by simp [report_at_value, reportAtN, alphabet_value]⟩
  have backward : ∀ index report, delayed_evidence.report_at row index = ok (some report) →
      InAlphabet row report ∧ delayed_evidence.report_index report = ok index := by
    intro index report found
    rw [report_at_value] at found
    obtain ⟨n, hn⟩ : ∃ n, index.val = n := ⟨_, rfl⟩
    rw [hn] at found
    by_cases small : n < 18
    · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [reportAtN, alphabet_value, bind_tc_ok, Result.ok.injEq, Option.some.injEq]
           at found
         subst found
         exact ⟨⟨_, position_row_at row _, at_state_value row _⟩, by
           simp only [delayed_evidence.report_index, position_row_at, bind_tc_ok, Result.ok.injEq]
           rw [UScalar.eq_equiv]; simp [hn]⟩)
    · simp only [reportAtN] at found
      split at found <;> first | omega | simp at found
  refine ⟨forward, backward, ?_, ?_, ?_⟩
  · intro index small
    rw [report_at_value]
    obtain ⟨n, hn⟩ : ∃ n, index.val = n := ⟨_, rfl⟩
    rw [hn]; rw [hn] at small
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [reportAtN, alphabet_value]
  · intro index large
    rw [report_at_value]
    simp only [reportAtN]
    split <;> first | omega | rfl
  · intro left right inLeft inRight same
    obtain ⟨index, indexed, _, found⟩ := forward left inLeft
    obtain ⟨index', indexed', _, found'⟩ := forward right inRight
    rw [indexed, indexed'] at same
    have := Result.ok.inj same
    subst this
    exact Option.some.inj (Result.ok.inj (found.symm.trans found'))

/-- The coarse index is a bijection between all samples and `0..6`. -/
theorem sample_index_bijective :
    (∀ sample, ∃ index, delayed_evidence.sample_index sample = ok index ∧ index.val < 6 ∧
      delayed_evidence.sample_at index = ok (some sample)) ∧
    (∀ index sample, delayed_evidence.sample_at index = ok (some sample) →
      delayed_evidence.sample_index sample = ok index) ∧
    (∀ index : Usize, index.val < 6 → ∃ sample,
      delayed_evidence.sample_at index = ok (some sample)) ∧
    (∀ index : Usize, 6 ≤ index.val → delayed_evidence.sample_at index = ok none) ∧
    (∀ left right, delayed_evidence.sample_index left = delayed_evidence.sample_index right →
      left = right) := by
  have forward : ∀ sample, ∃ index, delayed_evidence.sample_index sample = ok index ∧
      index.val < 6 ∧ delayed_evidence.sample_at index = ok (some sample) := by
    rintro ⟨stage, lean⟩
    cases stage <;> cases lean <;>
      exact ⟨_, rfl, by simp, by simp [sample_at_value, sampleAtN]⟩
  refine ⟨forward, ?_, ?_, ?_, ?_⟩
  · intro index sample found
    rw [sample_at_value] at found
    obtain ⟨n, hn⟩ : ∃ n, index.val = n := ⟨_, rfl⟩
    rw [hn] at found
    by_cases small : n < 6
    · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [sampleAtN, Result.ok.injEq, Option.some.injEq] at found
         subst found
         simp only [delayed_evidence.sample_index, Result.ok.injEq]
         rw [UScalar.eq_equiv]; simp [hn])
    · simp only [sampleAtN] at found
      split at found <;> first | omega | simp at found
  · intro index small
    rw [sample_at_value]
    obtain ⟨n, hn⟩ : ∃ n, index.val = n := ⟨_, rfl⟩
    rw [hn]; rw [hn] at small
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sampleAtN]
  · intro index large
    rw [sample_at_value]
    simp only [sampleAtN]
    split <;> first | omega | rfl
  · intro left right same
    obtain ⟨index, indexed, _, found⟩ := forward left
    obtain ⟨index', indexed', _, found'⟩ := forward right
    rw [indexed, indexed'] at same
    have := Result.ok.inj same
    subst this
    exact Option.some.inj (Result.ok.inj (found.symm.trans found'))

private theorem realization_in_row (row : Triad) (current : State) (drawn : Option Pull) :
    ∃ output outputLean, delayed_evidence.realize row current drawn = ok output ∧
      position output = ok outputLean ∧ atState row outputLean = ok output := by
  cases drawn with
  | none => cases row <;> cases current <;> exact ⟨_, _, rfl, rfl, rfl⟩
  | some drawn => cases row <;> cases current <;> cases drawn <;> exact ⟨_, _, rfl, rfl, rfl⟩

/-- Every report an admitted round delivers belongs to the row's alphabet. -/
theorem step_in_alphabet {model : Model} {row : Triad} {drawn : Option Pull} {report : Report}
    {source target : AugmentedState} (step : Step model row drawn report source target) :
    InAlphabet row report := by
  obtain ⟨output, outputLean, realized, projected, inRow⟩ :=
    realization_in_row row source.current drawn
  have same : report.output = output := Result.ok.inj (step.2.1.symm.trans realized)
  exact ⟨outputLean, by rw [same]; exact projected, by rw [same]; exact inRow⟩

/-! ## The terminal claims -/

private theorem same_model_value (left right : Model) :
    delayed_evidence.same_model left right = ok (decide (left = right)) := by
  cases left <;> cases right <;> rfl

/-- A leaf claim holds of a family exactly in RQ14 §18's terminal language:
    a regime claim when `identify` names that law, a current-lean claim when
    the current lean is that lean in every component. -/
theorem claim_holds_exact (claim : Claim) (family : Family) :
    (∃ flag, delayed_evidence.claim_holds claim family = ok flag) ∧
    (delayed_evidence.claim_holds claim family = ok true ↔
      match claim with
      | .Regime model => delayed_evidence.identify family = ok (.Named model)
      | .Current lean => delayed_evidence.family_current family = ok (some lean)) := by
  rw [claim_holds_value]
  cases claim with
  | Regime model =>
    obtain ⟨result, identified⟩ := (identify_exact family).1
    simp only [claimHoldsF, identified, bind_tc_ok]
    cases result with
    | Named named =>
      simp only [same_model_value, Result.ok.injEq, decide_eq_true_eq,
        delayed_evidence.Identification.Named.injEq]
      exact ⟨⟨_, rfl⟩, trivial⟩
    | Unresolved => simp
    | InconsistentHistory => simp
  | Current lean =>
    obtain ⟨result, projected⟩ := family_current_total family
    simp only [claimHoldsF, projected, bind_tc_ok]
    cases result with
    | none => simp
    | some current => simp [eqF]

/-- The actual meaning of a claim at one law and one state: a regime claim
    names the law; a current-lean claim names the state's current lean. -/
def ClaimTrue : Claim → Model → AugmentedState → Prop
  | .Regime named, model, _ => named = model
  | .Current lean, _, state => state.current = lean

/-- A claim that holds of a family is true of every member of every
    component: the leaf speaks for each law and state it still admits. -/
theorem claim_sound {claim : Claim} {family : Family}
    (holds : delayed_evidence.claim_holds claim family = ok true) (model : Model)
    (state : AugmentedState) (member : Contains (part family model) state) :
    ClaimTrue claim model state := by
  have meaning := (claim_holds_exact claim family).2.mp holds
  cases claim with
  | Regime named =>
    obtain ⟨_, others⟩ := ((identify_exact family).2.1 named).mp meaning
    by_contra different
    exact others model (Ne.symm different) ⟨state, member⟩
  | Current lean =>
    exact ((family_current_exact family lean).mp meaning).2 model state member

/-! ## Fieldwise family equality -/

private theorem same_set_value (left right : LeanSet) :
    delayed_evidence.same_set left right = ok (decide (left = right)) := by
  obtain ⟨a, b, c⟩ := left
  obtain ⟨d, e, f⟩ := right
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem same_belief_value (left right : Belief) :
    delayed_evidence.same_belief left right = ok (decide (left = right)) := by
  obtain ⟨a, b, c⟩ := left
  obtain ⟨d, e, f⟩ := right
  simp only [delayed_evidence.same_belief, same_set_value, bind_tc_ok]
  by_cases first : a = d <;> by_cases second : b = e <;> by_cases third : c = f <;>
    simp [first, second, third]

/-- The fieldwise annotation check is equality of families. -/
theorem same_family_value (left right : Family) :
    delayed_evidence.same_family left right = ok (decide (left = right)) := by
  obtain ⟨a, b, c⟩ := left
  obtain ⟨d, e, f⟩ := right
  simp only [delayed_evidence.same_family, same_belief_value, bind_tc_ok]
  by_cases first : a = d <;> by_cases second : b = e <;> by_cases third : c = f <;>
    simp [first, second, third]

/-! ## Pure values of the checker's leaf functions

Every leaf function of the checker returns normally; its value is a pure
function, itself kernel-evaluable. The bodies below and all reasoning use
these values. -/

private def slotFlag (set : LeanSet) : State → Bool
  | .«Ἔλλειψις» => set.deficiency
  | .«Μέσον» => set.mean
  | .«Ὑπερβολή» => set.excess

private def currentB (belief : Belief) (current : State) : Bool :=
  slotFlag belief.old_deficiency current || slotFlag belief.old_mean current ||
    slotFlag belief.old_excess current

private def beliefB (belief : Belief) : Bool :=
  currentB belief .«Ἔλλειψις» || currentB belief .«Μέσον» || currentB belief .«Ὑπερβολή»

/-- The checker's nonemptiness flag of a family. -/
def nonemptyB (family : Family) : Bool :=
  beliefB family.frozen || beliefB family.assimilation || beliefB family.disturbed

private theorem member_ok (set : LeanSet) (lean : State) :
    delayed_evidence.member set lean = ok (slotFlag set lean) := by
  cases lean <;> rfl

private theorem current_ok (belief : Belief) (current : State) :
    delayed_evidence.current_possible belief current = ok (currentB belief current) := by
  simp only [delayed_evidence.current_possible, member_ok, bind_tc_ok]
  cases a : slotFlag belief.old_deficiency current <;> cases b : slotFlag belief.old_mean current <;>
    cases c : slotFlag belief.old_excess current <;> simp [currentB, a, b, c]

private theorem belief_ok (belief : Belief) :
    delayed_evidence.nonempty belief = ok (beliefB belief) := by
  simp only [delayed_evidence.nonempty, current_ok, bind_tc_ok]
  cases a : currentB belief .«Ἔλλειψις» <;> cases b : currentB belief .«Μέσον» <;>
    cases c : currentB belief .«Ὑπερβολή» <;> simp [beliefB, a, b, c]

theorem nonempty_value (family : Family) :
    delayed_evidence.family_nonempty family = ok (nonemptyB family) := by
  simp only [delayed_evidence.family_nonempty, belief_ok, bind_tc_ok]
  cases a : beliefB family.frozen <;> cases b : beliefB family.assimilation <;>
    cases c : beliefB family.disturbed <;> simp [nonemptyB, a, b, c]

theorem nonemptyB_iff (family : Family) : nonemptyB family = true ↔ FamilyNonempty family := by
  rw [← family_nonempty_exact, nonempty_value, Result.ok.injEq]

/-- The value of a claim on a family. -/
def holdsB (claim : Claim) (family : Family) : Bool :=
  match claimHoldsF claim family with
  | ok flag => flag
  | _ => false

theorem holds_value (claim : Claim) (family : Family) :
    delayed_evidence.claim_holds claim family = ok (holdsB claim family) := by
  obtain ⟨flag, holds⟩ := (claim_holds_exact claim family).1
  have same := holds
  rw [claim_holds_value] at same
  rw [holds, holdsB, same]

/-- Which claims a goal accepts. -/
def allowedB : Goal → Claim → Bool
  | .IdentifyRegime, .Regime _ => true
  | .AssertRegime model, .Regime named => decide (named = model)
  | .IdentifyLean, .Current _ => true
  | .AssertLean lean, .Current current => decide (current = lean)
  | _, _ => false

theorem allowed_value (goal : Goal) (claim : Claim) :
    delayed_evidence.claim_allowed goal claim = ok (allowedB goal claim) := by
  cases goal <;> cases claim <;>
    simp only [delayed_evidence.claim_allowed, allowedB, same_model_value, lean_eq_value, eqF]

theorem terminal_value (goal : Goal) (claim : Claim) (family : Family) :
    delayed_evidence.terminal goal claim family =
      ok (allowedB goal claim && holdsB claim family) := by
  simp only [delayed_evidence.terminal, allowed_value, holds_value, bind_tc_ok]
  cases allowedB goal claim <;> simp

private def identifyV (family : Family) : Identification :=
  match delayed_evidence.identify family with
  | ok value => value
  | _ => .InconsistentHistory

private def currentV (family : Family) : Option State :=
  match delayed_evidence.family_current family with
  | ok value => value
  | _ => none

private theorem identify_ok (family : Family) :
    delayed_evidence.identify family = ok (identifyV family) := by
  obtain ⟨value, found⟩ := (identify_exact family).1
  simp [identifyV, found]

private theorem current_value' (family : Family) :
    delayed_evidence.family_current family = ok (currentV family) := by
  obtain ⟨value, found⟩ := family_current_total family
  simp [currentV, found]

/-- The claim, if any, that the goal accepts of the family. -/
def reachedB (goal : Goal) (family : Family) : Option Claim :=
  match goal with
  | .IdentifyRegime | .AssertRegime _ =>
    match identifyV family with
    | .Named model =>
      if allowedB goal (.Regime model) && holdsB (.Regime model) family then some (.Regime model)
      else none
    | _ => none
  | .IdentifyLean | .AssertLean _ =>
    match currentV family with
    | some lean =>
      if allowedB goal (.Current lean) && holdsB (.Current lean) family then some (.Current lean)
      else none
    | none => none

theorem reached_value (goal : Goal) (family : Family) :
    delayed_evidence.reached goal family = ok (reachedB goal family) := by
  cases goal <;>
    simp only [delayed_evidence.reached, reachedB, identify_ok, current_value', terminal_value,
      bind_tc_ok] <;>
    split <;> simp_all <;> split_ifs <;> rfl

/-- The checker's successor at a slot, as a value. -/
def succ (row : Triad) (interface : Interface) (family : Family) (u : Option Pull)
    (p : Nat) : Option Family :=
    match interface with
    | .Rich =>
      match reportAtN row p with
      | ok (some report) =>
        match familyUpdateF row family u report with
        | ok next => if nonemptyB next then some next else none
        | _ => none
      | _ => none
    | .Coarse =>
      match sampleAtN p with
      | ok (some sample) =>
        match familyUpdateSampleF row family u sample with
        | ok next => if nonemptyB next then some next else none
        | _ => none
      | _ => none

private theorem update_total (row : Triad) (family : Family) (u : Option Pull) (report : Report) :
    ∃ next, familyUpdateF row family u report = ok next := by
  obtain ⟨next, run, _⟩ := family_update_exact row family u report
  rw [family_update_value] at run
  exact ⟨next, run⟩

private theorem update_sample_total (row : Triad) (family : Family) (u : Option Pull)
    (sample : delayed_evidence.Sample) :
    ∃ next, familyUpdateSampleF row family u sample = ok next := by
  obtain ⟨next, run, _⟩ := family_update_sample_exact row family u sample
  rw [family_update_sample_value] at run
  exact ⟨next, run⟩

private theorem report_at_total (row : Triad) (p : Nat) :
    reportAtN row p = ok none ∨ ∃ report, reportAtN row p = ok (some report) := by
  unfold reportAtN
  split <;> simp [alphabet_value]

private theorem sample_at_total (p : Nat) :
    sampleAtN p = ok none ∨ ∃ sample, sampleAtN p = ok (some sample) := by
  unfold sampleAtN
  split <;> simp

theorem successor_value (row : Triad) (interface : Interface) (family : Family)
    (u : Option Pull) (position : U8) :
    delayed_evidence.successor_at row interface family u position =
      ok (succ row interface family u position.val) := by
  rw [successor_at_value]
  cases interface with
  | Rich =>
    simp only [successorAtF, succ]
    rcases report_at_total row position.val with none' | ⟨report, found⟩
    · simp [none']
    · obtain ⟨next, updated⟩ := update_total row family u report
      simp only [found, updated, bind_tc_ok, nonempty_value]
      cases nonemptyB next <;> rfl
  | Coarse =>
    simp only [successorAtF, succ]
    rcases sample_at_total position.val with none' | ⟨sample, found⟩
    · simp [none']
    · obtain ⟨next, updated⟩ := update_sample_total row family u sample
      simp only [found, updated, bind_tc_ok, nonempty_value]
      cases nonemptyB next <;> rfl

/-! ## Array access by natural index -/

def getF {α : Type} {n : Usize} (a : Array α n) (k : Nat) : Result α :=
  match a.val[k]? with
  | none => fail .arrayOutOfBounds
  | some x => ok x

def setF {α : Type} {n : Usize} (a : Array α n) (k : Nat) (x : α) : Result (Array α n) :=
  match a.val[k]? with
  | none => fail .arrayOutOfBounds
  | some _ => ok ⟨a.val.set k x, by have := a.property; simp [*]⟩

def repeatF {α : Type} (x : α) : Array α 64#usize := ⟨List.replicate 64 x, by simp⟩

theorem index_cast {α : Type} {n : Usize} (a : Array α n) (x : U8) :
    Array.index_usize a (UScalar.cast .Usize x) = getF a x.val := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq, U8.cast_Usize_val_eq, getF]; rfl

theorem index_zero {α : Type} {n : Usize} (a : Array α n) :
    Array.index_usize a 0#usize = getF a 0 := by
  have : (0#usize).val = 0 := by simp
  simp only [Array.index_usize, Array.getElem?_Usize_eq, getF, this]; rfl

theorem index_one {α : Type} {n : Usize} (a : Array α n) :
    Array.index_usize a 1#usize = getF a 1 := by
  have : (1#usize).val = 1 := by simp
  simp only [Array.index_usize, Array.getElem?_Usize_eq, getF, this]; rfl

theorem index_two {α : Type} {n : Usize} (a : Array α n) :
    Array.index_usize a 2#usize = getF a 2 := by
  have : (2#usize).val = 2 := by simp
  simp only [Array.index_usize, Array.getElem?_Usize_eq, getF, this]; rfl

theorem update_cast {α : Type} {n : Usize} (a : Array α n) (x : U8) (v : α) :
    Array.update a (UScalar.cast .Usize x) v = setF a x.val v := by
  simp only [Array.update, Array.getElem?_Usize_eq, U8.cast_Usize_val_eq, setF]; rfl

theorem update_zero {α : Type} {n : Usize} (a : Array α n) (v : α) :
    Array.update a 0#usize v = setF a 0 v := by
  have : (0#usize).val = 0 := by simp
  simp only [Array.update, Array.getElem?_Usize_eq, setF, this]; rfl

theorem repeat_value {α : Type} (x : α) : Array.repeat 64#usize x = repeatF x := by
  apply Subtype.ext; simp [repeatF]

/-! ## Bodies with their recursive calls as parameters

Each recursive checker function is its own body applied to itself
(`*_unfold`). The fuel-indexed iterate of a body (`*N`) is kernel-evaluable,
and every result it returns is the extracted function's (`*_of_N`), because
each body is monotone in its calls (`Refines`). -/

/-- Every normal result of the first computation is one of the second. -/
def Refines {α : Type} (left right : Result α) : Prop := ∀ v, left = ok v → right = ok v

theorem refines_refl {α : Type} (m : Result α) : Refines m m := fun _ h => h

theorem refines_bind {α β : Type} {m1 m2 : Result α} {k1 k2 : α → Result β}
    (hm : Refines m1 m2) (hk : ∀ x, Refines (k1 x) (k2 x)) :
    Refines (m1 >>= k1) (m2 >>= k2) := by
  intro v h
  cases e : m1 with
  | ok x => rw [e] at h; rw [hm x e]; exact hk x v h
  | fail _ => rw [e] at h; cases h
  | div => rw [e] at h; cases h

theorem refines_ite {α : Type} (c : Prop) [Decidable c] {a1 a2 b1 b2 : Result α}
    (ha : Refines a1 a2) (hb : Refines b1 b2) :
    Refines (if c then a1 else b1) (if c then a2 else b2) := by
  split <;> assumption

macro "refines" : tactic => `(tactic| repeat' (first
  | exact refines_refl _
  | (apply refines_bind <;> intros)
  | apply refines_ite
  | apply_assumption
  | split))

def slotsB (rec : U8 → Result (Option U8)) (children : Array U8 18#usize) (used slot : U8) :
    Result (Option U8) :=
  if slot >= 18#u8 then ok none
  else do
    let child ← getF children slot.val
    if child != 255#u8 then
      if child >= used then ok (some slot)
      else do let i1 ← slot + 1#u8; rec i1
    else do let i1 ← slot + 1#u8; rec i1

theorem slots_unfold (children : Array U8 18#usize) (used slot : U8) :
    delayed_evidence.slots_bounded children used slot =
      slotsB (delayed_evidence.slots_bounded children used) children used slot := by
  rw [delayed_evidence.slots_bounded]
  simp only [slotsB, lift, bind_tc_ok, index_cast]

theorem slotsB_mono {r1 r2 : U8 → Result (Option U8)} (h : ∀ s, Refines (r1 s) (r2 s))
    (children : Array U8 18#usize) (used slot : U8) :
    Refines (slotsB r1 children used slot) (slotsB r2 children used slot) := by
  unfold slotsB
  refines

def validateB (rec : U8 → Result (Option Verdict))
    (sb : Array U8 18#usize → U8 → U8 → Result (Option U8))
    (cert : delayed_evidence.Certificate) (index : U8) : Result (Option Verdict) :=
  if index >= cert.used then ok none
  else do
    let node ← getF cert.nodes index.val
    match node.kind with
    | .Stop =>
      match node.input with
      | none => do
        let o ← sb node.children cert.used 0#u8
        match o with
        | none => do let i1 ← index + 1#u8; rec i1
        | some slot => ok (some (.IndexBound index slot))
      | some _ => ok (some (.NodeTag index))
    | .Act => do
      let b ← delayed_evidence.canonical_claim node.claim
      if b then do
        let o ← sb node.children cert.used 0#u8
        match o with
        | none => do let i1 ← index + 1#u8; rec i1
        | some slot => ok (some (.IndexBound index slot))
      else ok (some (.Payload index))

theorem validate_unfold (cert : delayed_evidence.Certificate) (index : U8) :
    delayed_evidence.validate cert index =
      validateB (delayed_evidence.validate cert) delayed_evidence.slots_bounded cert index := by
  rw [delayed_evidence.validate]
  simp only [validateB, lift, bind_tc_ok, index_cast]
  rfl

theorem validateB_mono {r1 r2 : U8 → Result (Option Verdict)}
    {s1 s2 : Array U8 18#usize → U8 → U8 → Result (Option U8)}
    (h : ∀ i, Refines (r1 i) (r2 i)) (hs : ∀ c u s, Refines (s1 c u s) (s2 c u s))
    (cert : delayed_evidence.Certificate) (index : U8) :
    Refines (validateB r1 s1 cert index) (validateB r2 s2 cert index) := by
  unfold validateB
  refines

def absentB (rec : U8 → Result Bool) (children : Array U8 18#usize) (slot : U8) : Result Bool :=
  if slot >= 18#u8 then ok true
  else do
    let i1 ← getF children slot.val
    if i1 != 255#u8 then ok false
    else do let i2 ← slot + 1#u8; rec i2

theorem absent_unfold (children : Array U8 18#usize) (slot : U8) :
    delayed_evidence.all_absent children slot =
      absentB (delayed_evidence.all_absent children) children slot := by
  rw [delayed_evidence.all_absent]
  simp only [absentB, lift, bind_tc_ok, index_cast]
  try rfl

theorem absentB_mono {r1 r2 : U8 → Result Bool} (h : ∀ s, Refines (r1 s) (r2 s))
    (children : Array U8 18#usize) (slot : U8) :
    Refines (absentB r1 children slot) (absentB r2 children slot) := by
  unfold absentB
  refines

def branchB (rec : U8 → Scratch → Result Step') (ctx : Context) (sharing : Sharing)
    (index : U8) (family : Family) (node : Node) (slot : U8) (scratch : Scratch) :
    Result Step' :=
  if slot >= 18#u8 then ok (.Continue scratch false)
  else do
    let child ← getF node.children slot.val
    match succ ctx.row ctx.interface family node.input slot.val with
    | none =>
      if child != 255#u8 then ok (.Reject (.ImpossibleReport index slot))
      else do
        let i1 ← slot + 1#u8
        let s ← rec i1 scratch
        match s with
        | .Reject _ => ok s
        | .Continue _ _ => ok s
    | some next =>
      if child = 255#u8 then ok (.Reject (.MissingReport index slot))
      else if child <= index then ok (.Reject (.BackwardChild index slot))
      else do
        let b ← getF scratch.seen child.val
        if b then
          match sharing with
          | .Tree => ok (.Reject (.MultipleParents child))
          | .Dag => do
            let f ← getF scratch.exact child.val
            if decide (f = next) then do
              let i3 ← slot + 1#u8
              let s ← rec i3 scratch
              match s with
              | .Reject _ => ok s
              | .Continue scratch1 _ => ok (.Continue scratch1 true)
            else ok (.Reject (.MergeMismatch child))
        else do
          let a ← setF scratch.exact child.val next
          let a1 ← setF scratch.seen child.val true
          let i4 ← slot + 1#u8
          let s ← rec i4 { exact := a, seen := a1 }
          match s with
          | .Reject _ => ok s
          | .Continue scratch1 _ => ok (.Continue scratch1 true)

theorem branch_unfold (ctx : Context) (sharing : Sharing) (index : U8) (family : Family)
    (node : Node) (slot : U8) (scratch : Scratch) :
    delayed_evidence.branch ctx sharing index family node slot scratch =
      branchB (delayed_evidence.branch ctx sharing index family node) ctx sharing index family
        node slot scratch := by
  rw [delayed_evidence.branch]
  simp only [branchB, lift, bind_tc_ok, index_cast, update_cast, successor_value,
    same_family_value]
  cases sharing <;> rfl

theorem branchB_mono {r1 r2 : U8 → Scratch → Result Step'}
    (h : ∀ s c, Refines (r1 s c) (r2 s c)) (ctx : Context) (sharing : Sharing) (index : U8)
    (family : Family) (node : Node) (slot : U8) (scratch : Scratch) :
    Refines (branchB r1 ctx sharing index family node slot scratch)
      (branchB r2 ctx sharing index family node slot scratch) := by
  unfold branchB
  refines

/-- One visit of an active node, whose belief is known and nonempty. -/
def visitB (rec : U8 → Scratch → Result (Option Verdict))
    (br : Context → Sharing → U8 → Family → Node → U8 → Scratch → Result Step')
    (ab : Array U8 18#usize → U8 → Result Bool) (cert : delayed_evidence.Certificate)
    (ctx : Context) (sharing : Sharing) (index : U8) (family : Family) (scratch : Scratch) :
    Result (Option Verdict) := do
  let node ← getF cert.nodes index.val
  match node.kind with
  | .Stop => do
    let b2 ← ab node.children 0#u8
    if b2 then
      if allowedB ctx.goal node.claim then
        if (allowedB ctx.goal node.claim && holdsB node.claim family) then do
          let i3 ← index + 1#u8
          rec i3 scratch
        else ok (some (.TerminalClaim index))
      else ok (some (.ClaimNotAllowed index))
    else ok (some (.LeafChild index))
  | .Act => do
    let b2 ← delayed_evidence.permitted ctx family node.input
    if b2 then do
      let s ← br ctx sharing index family node 0#u8 scratch
      match s with
      | .Reject verdict => ok (some verdict)
      | .Continue scratch1 possible =>
        if possible then do
          let i3 ← index + 1#u8
          rec i3 scratch1
        else ok (some (.NonTotalRound index))
    else ok (some (.Payload index))

def forwardB (rec : U8 → Scratch → Result (Option Verdict))
    (br : Context → Sharing → U8 → Family → Node → U8 → Scratch → Result Step')
    (ab : Array U8 18#usize → U8 → Result Bool) (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (ctx : Context) (sharing : Sharing)
    (index : U8) (scratch : Scratch) : Result (Option Verdict) :=
  if index >= cert.used then ok none
  else do
    let b ← getF scratch.seen index.val
    if b then do
      let family ← getF scratch.exact index.val
      if nonemptyB family then
        match annotations with
        | none => visitB rec br ab cert ctx sharing index family scratch
        | some table => do
          let f ← getF table index.val
          if decide (f = family) then visitB rec br ab cert ctx sharing index family scratch
          else ok (some (.AnnotationMismatch index))
      else ok (some (.EmptyBelief index))
    else ok (some (.Unreached index))

theorem forward_unfold (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (ctx : Context) (sharing : Sharing)
    (index : U8) (scratch : Scratch) :
    delayed_evidence.forward cert annotations ctx sharing index scratch =
      forwardB (delayed_evidence.forward cert annotations ctx sharing) delayed_evidence.branch
        delayed_evidence.all_absent cert annotations ctx sharing index scratch := by
  rw [delayed_evidence.forward]
  simp only [forwardB, visitB, lift, bind_tc_ok, index_cast, nonempty_value, same_family_value,
    allowed_value, terminal_value]
  cases annotations <;> rfl

theorem forwardB_mono {r1 r2 : U8 → Scratch → Result (Option Verdict)}
    {b1 b2 : Context → Sharing → U8 → Family → Node → U8 → Scratch → Result Step'}
    {a1 a2 : Array U8 18#usize → U8 → Result Bool}
    (h : ∀ i s, Refines (r1 i s) (r2 i s))
    (hb : ∀ c sh i f n s sc, Refines (b1 c sh i f n s sc) (b2 c sh i f n s sc))
    (ha : ∀ c s, Refines (a1 c s) (a2 c s)) (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (ctx : Context) (sharing : Sharing)
    (index : U8) (scratch : Scratch) :
    Refines (forwardB r1 b1 a1 cert annotations ctx sharing index scratch)
      (forwardB r2 b2 a2 cert annotations ctx sharing index scratch) := by
  unfold forwardB visitB
  refines

def highestB (rec : U8 → U8 → Result U8) (children : Array U8 18#usize)
    (height : Array U8 64#usize) (slot best : U8) : Result U8 :=
  if slot >= 18#u8 then ok best
  else do
    let child ← getF children slot.val
    let best1 ←
      if child != 255#u8 then do
        let i2 ← getF height child.val
        if i2 > best then getF height child.val else ok best
      else ok best
    let i1 ← slot + 1#u8
    rec i1 best1

theorem highest_unfold (children : Array U8 18#usize) (height : Array U8 64#usize)
    (slot best : U8) :
    delayed_evidence.highest children height slot best =
      highestB (delayed_evidence.highest children height) children height slot best := by
  rw [delayed_evidence.highest]
  simp only [highestB, lift, bind_tc_ok, index_cast]
  try rfl

theorem highestB_mono {r1 r2 : U8 → U8 → Result U8} (h : ∀ s b, Refines (r1 s b) (r2 s b))
    (children : Array U8 18#usize) (height : Array U8 64#usize) (slot best : U8) :
    Refines (highestB r1 children height slot best) (highestB r2 children height slot best) := by
  unfold highestB
  refines

def backwardB (rec : U8 → Array U8 64#usize → Result Verdict)
    (hi : Array U8 18#usize → Array U8 64#usize → U8 → U8 → Result U8)
    (cert : delayed_evidence.Certificate) (remaining : U8) (height : Array U8 64#usize) :
    Result Verdict :=
  if remaining = 0#u8 then do
    let i ← getF height 0
    ok (.Accepted i)
  else do
    let index ← remaining - 1#u8
    let node ← getF cert.nodes index.val
    match node.kind with
    | .Stop => do
      let height1 ← setF height index.val 0#u8
      rec index height1
    | .Act => do
      let best ← hi node.children height 0#u8 0#u8
      let i1 ← cert.used - 1#u8
      if best >= i1 then ok (.HeightOverflow index)
      else do
        let i2 ← best + 1#u8
        let height1 ← setF height index.val i2
        rec index height1

theorem backward_unfold (cert : delayed_evidence.Certificate) (remaining : U8)
    (height : Array U8 64#usize) :
    delayed_evidence.backward cert remaining height =
      backwardB (delayed_evidence.backward cert) delayed_evidence.highest cert remaining
        height := by
  rw [delayed_evidence.backward]
  simp only [backwardB, lift, bind_tc_ok, index_cast, index_zero, update_cast]
  try rfl

theorem backwardB_mono {r1 r2 : U8 → Array U8 64#usize → Result Verdict}
    {h1 h2 : Array U8 18#usize → Array U8 64#usize → U8 → U8 → Result U8}
    (h : ∀ i a, Refines (r1 i a) (r2 i a)) (hh : ∀ c a s b, Refines (h1 c a s b) (h2 c a s b))
    (cert : delayed_evidence.Certificate) (remaining : U8) (height : Array U8 64#usize) :
    Refines (backwardB r1 h1 cert remaining height) (backwardB r2 h2 cert remaining height) := by
  unfold backwardB
  refines

def checkB (va : delayed_evidence.Certificate → U8 → Result (Option Verdict))
    (fw : delayed_evidence.Certificate → Option (Array Family 64#usize) → Context → Sharing →
      U8 → Scratch → Result (Option Verdict))
    (bw : delayed_evidence.Certificate → U8 → Array U8 64#usize → Result Verdict)
    (cert : delayed_evidence.Certificate) (annotations : Option (Array Family 64#usize))
    (ctx : Context) (sharing : Sharing) (start : Family) : Result Verdict :=
  if cert.used = 0#u8 then ok .NodeCount
  else if cert.used > 64#u8 then ok .NodeCount
  else do
    let o ← va cert 0#u8
    match o with
    | none =>
      if nonemptyB start then do
        let seen1 ← setF (repeatF false) 0 true
        let o1 ← fw cert annotations ctx sharing 0#u8 { exact := repeatF start, seen := seen1 }
        match o1 with
        | none => bw cert cert.used (repeatF 0#u8)
        | some verdict => ok verdict
      else ok .EmptyStart
    | some verdict => ok verdict

theorem check_unfold (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (ctx : Context) (sharing : Sharing)
    (start : Family) :
    delayed_evidence.check cert annotations ctx sharing start =
      checkB delayed_evidence.validate delayed_evidence.forward delayed_evidence.backward cert
        annotations ctx sharing start := by
  rw [delayed_evidence.check]
  simp only [checkB, bind_tc_ok, nonempty_value, repeat_value, update_zero]
  try rfl

theorem checkB_mono {v1 v2 : delayed_evidence.Certificate → U8 → Result (Option Verdict)}
    {f1 f2 : delayed_evidence.Certificate → Option (Array Family 64#usize) → Context →
      Sharing → U8 → Scratch → Result (Option Verdict)}
    {w1 w2 : delayed_evidence.Certificate → U8 → Array U8 64#usize → Result Verdict}
    (hv : ∀ c i, Refines (v1 c i) (v2 c i))
    (hf : ∀ c a x s i sc, Refines (f1 c a x s i sc) (f2 c a x s i sc))
    (hw : ∀ c r h, Refines (w1 c r h) (w2 c r h)) (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (ctx : Context) (sharing : Sharing)
    (start : Family) :
    Refines (checkB v1 f1 w1 cert annotations ctx sharing start)
      (checkB v2 f2 w2 cert annotations ctx sharing start) := by
  unfold checkB
  refines

def trapCellF (trap : Trap) (ctx : Context) (index : U8) (family : Family)
    (input : Option Pull) (cell : U8 × U8) (position : U8) : Result (Option TrapVerdict) := do
  let b ← delayed_evidence.permitted ctx family input
  if b then
    match cell with
    | (report, destination) => do
      let i ← delayed_evidence.width ctx.interface
      if report >= i then ok (some (.CellIndex index position))
      else if destination >= trap.used then ok (some (.CellIndex index position))
      else
        match succ ctx.row ctx.interface family input report.val with
        | none => ok (some (.EmptySuccessor index position))
        | some next => do
          let tr ← getF trap.rows destination.val
          if decide (next = tr.family) then ok none
          else ok (some (.DestinationMismatch index position))
  else ok none

theorem trap_cell_value (trap : Trap) (ctx : Context) (index : U8) (family : Family)
    (input : Option Pull) (cell : U8 × U8) (position : U8) :
    delayed_evidence.trap_cell trap ctx index family input cell position =
      trapCellF trap ctx index family input cell position := by
  simp only [delayed_evidence.trap_cell, trapCellF, lift, bind_tc_ok, index_cast,
    successor_value, same_family_value]
  try rfl

def trapRowsB (rec : U8 → Result TrapVerdict)
    (tc : Trap → Context → U8 → Family → Option Pull → U8 × U8 → U8 →
      Result (Option TrapVerdict))
    (trap : Trap) (ctx : Context) (index : U8) : Result TrapVerdict :=
  if index >= trap.used then ok .Accepted
  else do
    let row ← getF trap.rows index.val
    if nonemptyB row.family then
      match reachedB ctx.goal row.family with
      | none => do
        let p ← getF row.cells 0
        let o1 ← tc trap ctx index row.family none p 0#u8
        match o1 with
        | none => do
          let p1 ← getF row.cells 1
          let o2 ← tc trap ctx index row.family (some .«ΠρὸςἜλλειψιν») p1 1#u8
          match o2 with
          | none => do
            let p2 ← getF row.cells 2
            let o3 ← tc trap ctx index row.family (some .«ΠρὸςὙπερβολήν») p2 2#u8
            match o3 with
            | none => do let i1 ← index + 1#u8; rec i1
            | some verdict => ok verdict
          | some verdict => ok verdict
        | some verdict => ok verdict
      | some _ => ok (.TerminalRow index)
    else ok (.EmptyRow index)

theorem trap_rows_unfold (trap : Trap) (ctx : Context) (index : U8) :
    delayed_evidence.trap_rows trap ctx index =
      trapRowsB (delayed_evidence.trap_rows trap ctx) delayed_evidence.trap_cell trap ctx
        index := by
  rw [delayed_evidence.trap_rows]
  simp only [trapRowsB, lift, bind_tc_ok, index_cast, index_zero, index_one, index_two,
    nonempty_value, reached_value]
  try rfl

theorem trapRowsB_mono {r1 r2 : U8 → Result TrapVerdict}
    {c1 c2 : Trap → Context → U8 → Family → Option Pull → U8 × U8 → U8 →
      Result (Option TrapVerdict)}
    (h : ∀ i, Refines (r1 i) (r2 i))
    (hc : ∀ t x i f u c p, Refines (c1 t x i f u c p) (c2 t x i f u c p))
    (trap : Trap) (ctx : Context) (index : U8) :
    Refines (trapRowsB r1 c1 trap ctx index) (trapRowsB r2 c2 trap ctx index) := by
  unfold trapRowsB
  refines

def checkTrapB (tr : Trap → Context → U8 → Result TrapVerdict) (trap : Trap) (ctx : Context)
    (start : Family) : Result TrapVerdict :=
  if trap.used = 0#u8 then ok .RowCount
  else if trap.used > 64#u8 then ok .RowCount
  else do
    let tr0 ← getF trap.rows 0
    if decide (tr0.family = start) then tr trap ctx 0#u8 else ok .StartMismatch

theorem check_trap_unfold (trap : Trap) (ctx : Context) (start : Family) :
    delayed_evidence.check_trap trap ctx start =
      checkTrapB delayed_evidence.trap_rows trap ctx start := by
  simp only [delayed_evidence.check_trap, checkTrapB, bind_tc_ok, index_zero, same_family_value]
  try rfl

/-! ### Fuel-indexed iterates and the transfer to the extracted checker -/

def slotsN : Nat → Array U8 18#usize → U8 → U8 → Result (Option U8)
  | 0, _, _, _ => div
  | n + 1, children, used, slot => slotsB (slotsN n children used) children used slot

def validateN : Nat → delayed_evidence.Certificate → U8 → Result (Option Verdict)
  | 0, _, _ => div
  | n + 1, cert, index => validateB (validateN n cert) (slotsN 20) cert index

def absentN : Nat → Array U8 18#usize → U8 → Result Bool
  | 0, _, _ => div
  | n + 1, children, slot => absentB (absentN n children) children slot

def branchN : Nat → Context → Sharing → U8 → Family → Node → U8 → Scratch → Result Step'
  | 0, _, _, _, _, _, _, _ => div
  | n + 1, ctx, sharing, index, family, node, slot, scratch =>
    branchB (branchN n ctx sharing index family node) ctx sharing index family node slot scratch

def forwardN : Nat → delayed_evidence.Certificate → Option (Array Family 64#usize) → Context →
    Sharing → U8 → Scratch → Result (Option Verdict)
  | 0, _, _, _, _, _, _ => div
  | n + 1, cert, annotations, ctx, sharing, index, scratch =>
    forwardB (forwardN n cert annotations ctx sharing) (branchN 20) (absentN 20) cert
      annotations ctx sharing index scratch

def highestN : Nat → Array U8 18#usize → Array U8 64#usize → U8 → U8 → Result U8
  | 0, _, _, _, _ => div
  | n + 1, children, height, slot, best =>
    highestB (highestN n children height) children height slot best

def backwardN : Nat → delayed_evidence.Certificate → U8 → Array U8 64#usize → Result Verdict
  | 0, _, _, _ => div
  | n + 1, cert, remaining, height => backwardB (backwardN n cert) (highestN 20) cert remaining height

def checkN (cert : delayed_evidence.Certificate) (annotations : Option (Array Family 64#usize))
    (ctx : Context) (sharing : Sharing) (start : Family) : Result Verdict :=
  checkB (validateN 70) (forwardN 70) (backwardN 70) cert annotations ctx sharing start

def trapRowsN : Nat → Trap → Context → U8 → Result TrapVerdict
  | 0, _, _, _ => div
  | n + 1, trap, ctx, index => trapRowsB (trapRowsN n trap ctx) trapCellF trap ctx index

def checkTrapN (trap : Trap) (ctx : Context) (start : Family) : Result TrapVerdict :=
  checkTrapB (trapRowsN 70) trap ctx start

theorem slots_of_N : ∀ n c u s, Refines (slotsN n c u s) (delayed_evidence.slots_bounded c u s) := by
  intro n; induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro c u s v h; rw [slots_unfold]; exact slotsB_mono (ih c u) c u s v h

theorem validate_of_N : ∀ n c i, Refines (validateN n c i) (delayed_evidence.validate c i) := by
  intro n; induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro c i v h; rw [validate_unfold]; exact validateB_mono (ih c) (slots_of_N 20) c i v h

theorem absent_of_N : ∀ n c s, Refines (absentN n c s) (delayed_evidence.all_absent c s) := by
  intro n; induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro c s v h; rw [absent_unfold]; exact absentB_mono (ih c) c s v h

theorem branch_of_N : ∀ n x sh i f nd s sc,
    Refines (branchN n x sh i f nd s sc) (delayed_evidence.branch x sh i f nd s sc) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro x sh i f nd s sc v h; rw [branch_unfold]
    exact branchB_mono (ih x sh i f nd) x sh i f nd s sc v h

theorem forward_of_N : ∀ n c a x sh i sc,
    Refines (forwardN n c a x sh i sc) (delayed_evidence.forward c a x sh i sc) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro c a x sh i sc v h; rw [forward_unfold]
    exact forwardB_mono (ih c a x sh) (branch_of_N 20) (absent_of_N 20) c a x sh i sc v h

theorem highest_of_N : ∀ n c a s b,
    Refines (highestN n c a s b) (delayed_evidence.highest c a s b) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih =>
    intro c a s b v h; rw [highest_unfold]; exact highestB_mono (ih c a) c a s b v h

theorem backward_of_N : ∀ n c r a, Refines (backwardN n c r a) (delayed_evidence.backward c r a) := by
  intro n; induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro c r a v h; rw [backward_unfold]; exact backwardB_mono (ih c) (highest_of_N 20) c r a v h

theorem check_of_N (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (ctx : Context) (sharing : Sharing)
    (start : Family) :
    Refines (checkN cert annotations ctx sharing start)
      (delayed_evidence.check cert annotations ctx sharing start) := by
  intro v h; rw [check_unfold]
  exact checkB_mono (validate_of_N 70) (forward_of_N 70) (backward_of_N 70) _ _ _ _ _ v h

theorem trap_rows_of_N : ∀ n t x i, Refines (trapRowsN n t x i) (delayed_evidence.trap_rows t x i) := by
  intro n; induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro t x i v h; rw [trap_rows_unfold]
    exact trapRowsB_mono (ih t x) (fun t x i f u c p v h => by rw [trap_cell_value]; exact h)
      t x i v h

theorem checkTrapB_mono {r1 r2 : Trap → Context → U8 → Result TrapVerdict}
    (h : ∀ t x i, Refines (r1 t x i) (r2 t x i)) (trap : Trap) (ctx : Context) (start : Family) :
    Refines (checkTrapB r1 trap ctx start) (checkTrapB r2 trap ctx start) := by
  unfold checkTrapB
  refines

theorem check_trap_of_N (trap : Trap) (ctx : Context) (start : Family) :
    Refines (checkTrapN trap ctx start) (delayed_evidence.check_trap trap ctx start) := by
  intro v h; rw [check_trap_unfold]; exact checkTrapB_mono (trap_rows_of_N 70) trap ctx start v h

theorem positive_of_N {cert : delayed_evidence.Certificate} {ctx : Context} {sharing : Sharing}
    {start : Family} {v : Verdict} (h : checkN cert none ctx sharing start = ok v) :
    delayed_evidence.check_positive cert ctx sharing start = ok v := by
  simp only [delayed_evidence.check_positive]; exact check_of_N _ _ _ _ _ v h

theorem annotated_of_N {cert : delayed_evidence.Certificate} {table : Array Family 64#usize}
    {ctx : Context} {sharing : Sharing} {start : Family} {v : Verdict}
    (h : checkN cert (some table) ctx sharing start = ok v) :
    delayed_evidence.check_annotated cert table ctx sharing start = ok v := by
  simp only [delayed_evidence.check_annotated]; exact check_of_N _ _ _ _ _ v h

/-! ## Views by natural index -/

def zeroFamily : Family := ⟨⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩⟩,
  ⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩⟩,
  ⟨⟨false, false, false⟩, ⟨false, false, false⟩, ⟨false, false, false⟩⟩⟩

def blankNode : Node := ⟨.Stop, none, .Regime .Frozen, ⟨List.replicate 18 255#u8, by simp⟩⟩

/-- The node at an index; past the table, a blank stop. -/
def nodeAt (cert : delayed_evidence.Certificate) (k : Nat) : Node := cert.nodes.val.getD k blankNode

/-- The child slot of a node; past the slots, absent. -/
def childAt (node : Node) (q : Nat) : U8 := node.children.val.getD q 255#u8

def exactAt (scratch : Scratch) (k : Nat) : Family := scratch.exact.val.getD k zeroFamily

def seenAt (scratch : Scratch) (k : Nat) : Bool := scratch.seen.val.getD k false

theorem getF_of_lt {α : Type} {n : Usize} {a : Array α n} {k : Nat} (h : k < a.val.length)
    (d : α) : getF a k = ok (a.val.getD k d) := by
  simp [getF, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD]

theorem getF_ok {α : Type} {n : Usize} {a : Array α n} {k : Nat} {x : α} (h : getF a k = ok x)
    (d : α) : k < a.val.length ∧ a.val.getD k d = x := by
  unfold getF at h
  split at h
  · cases h
  · rename_i y found
    cases h
    have small : k < a.val.length := by
      by_contra large; rw [List.getElem?_eq_none (by omega)] at found; cases found
    exact ⟨small, by simp [List.getD_eq_getElem?_getD, found]⟩

theorem setF_of_lt {α : Type} {n : Usize} {a : Array α n} {k : Nat} (h : k < a.val.length)
    (x : α) : setF a k x = ok ⟨a.val.set k x, by have := a.property; simp [*]⟩ := by
  simp [setF, List.getElem?_eq_getElem h]

theorem getD_set {α : Type} (l : List α) (k j : Nat) (x d : α) (h : k < l.length) :
    (l.set k x).getD j d = if j = k then x else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases same : k = j
  · subst same; simp [h]
  · simp [same, Ne.symm same]

theorem len64 {α : Type} (a : Array α 64#usize) : a.val.length = 64 := by
  simp

theorem len18 {α : Type} (a : Array α 18#usize) : a.val.length = 18 := by
  simp

theorem u8_ge (a b : U8) : a >= b ↔ b.val ≤ a.val := by simp [GE.ge, UScalar.le_equiv]
theorem u8_gt (a b : U8) : a > b ↔ b.val < a.val := by simp [GT.gt, UScalar.lt_equiv]
theorem u8_le (a b : U8) : a <= b ↔ a.val ≤ b.val := by simp [UScalar.le_equiv]
theorem u8_eq (a b : U8) : a = b ↔ a.val = b.val := UScalar.eq_equiv a b
theorem u8_val_255 : (255#u8).val = 255 := by simp
theorem u8_val_18 : (18#u8).val = 18 := by simp
theorem u8_val_64 : (64#u8).val = 64 := by simp
theorem u8_val_0 : (0#u8).val = 0 := by simp
theorem u8_bound (a : U8) : a.val < 256 := by
  have := a.hBounds; simpa [UScalarTy.numBits] using this

theorem u8_succ (x : U8) (h : x.val < 255) : ∃ y, x + 1#u8 = ok y ∧ y.val = x.val + 1 := by
  have sum := UScalar.add_equiv x 1#u8
  split at sum <;> simp_all
  omega

theorem u8_pred (x : U8) (h : x.val ≠ 0) : ∃ y, x - 1#u8 = ok y ∧ y.val + 1 = x.val := by
  have difference := UScalar.sub_equiv x 1#u8
  split at difference <;> simp_all

theorem children_get (node : Node) (q : Nat) (h : q < 18) :
    getF node.children q = ok (childAt node q) :=
  getF_of_lt (by rw [len18]; exact h) _

/-! ## The slot loop -/

/-- What one slot of an accepted act node establishes: an impossible report
    has no child; a possible one has a later child carrying exactly its
    successor. -/
def SlotOK (ctx : Context) (index : Nat) (family : Family) (node : Node) (E : Nat → Family)
    (S : Nat → Bool) (q : Nat) : Prop :=
  match succ ctx.row ctx.interface family node.input q with
  | none => childAt node q = 255#u8
  | some f => childAt node q ≠ 255#u8 ∧ index < (childAt node q).val ∧
      E (childAt node q).val = f ∧ S (childAt node q).val = true

theorem branch_post (ctx : Context) (sharing : Sharing) (index : U8) (family : Family)
    (node : Node) (bounded : ∀ q < 18, childAt node q ≠ 255#u8 → (childAt node q).val < 64) :
    ∀ n (slot : U8) (s s' : Scratch) (p : Bool), slot.val + n = 18 →
      delayed_evidence.branch ctx sharing index family node slot s = ok (.Continue s' p) →
      (∀ j, seenAt s j = true → seenAt s' j = true ∧ exactAt s' j = exactAt s j) ∧
      (∀ q, slot.val ≤ q → q < 18 →
        SlotOK ctx index.val family node (exactAt s') (seenAt s') q) ∧
      (p = true → ∃ q, slot.val ≤ q ∧ q < 18 ∧
        succ ctx.row ctx.interface family node.input q ≠ none) ∧
      (∀ j, seenAt s' j = true → seenAt s j = true ∨
        ∃ q, slot.val ≤ q ∧ q < 18 ∧ childAt node q ≠ 255#u8 ∧ (childAt node q).val = j) ∧
      (sharing = .Tree → ∀ q, slot.val ≤ q → q < 18 → childAt node q ≠ 255#u8 →
        seenAt s (childAt node q).val = false ∧
        ∀ q', slot.val ≤ q' → q' < 18 → childAt node q' = childAt node q → q' = q) := by
  intro n
  induction n with
  | zero =>
    intro slot s s' p sum h
    rw [branch_unfold] at h; unfold branchB at h
    have late : slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp only [late, if_true, Result.ok.injEq, delayed_evidence.Step.Continue.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; exact ⟨hj, rfl⟩
    · intro q l u; omega
    · intro f; simp at f
    · intro j hj; exact Or.inl hj
    · intro _ q l u; omega
  | succ n ih =>
    intro slot s s' p sum h
    have small : slot.val < 18 := by omega
    rw [branch_unfold] at h; unfold branchB at h
    have early : ¬ slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp only [early, if_false, children_get node slot.val small, bind_tc_ok] at h
    obtain ⟨i1, added, i1v⟩ := u8_succ slot (by omega)
    have next_sum : i1.val + n = 18 := by omega
    generalize hc : childAt node slot.val = c at h
    cases hsucc : succ ctx.row ctx.interface family node.input slot.val with
    | none =>
      simp only [hsucc] at h
      by_cases present : c = 255#u8
      · subst present
        simp only [bne_self_eq_false, Bool.false_eq_true, if_false, added, bind_tc_ok] at h
        cases rest : delayed_evidence.branch ctx sharing index family node i1 s with
        | ok st =>
          rw [rest] at h
          cases st with
          | Reject v => simp at h
          | Continue s1 p1 =>
            simp only [bind_tc_ok, Result.ok.injEq, delayed_evidence.Step.Continue.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨agree, slots, possible, cover, tree⟩ := ih i1 s s1 p1 next_sum rest
            refine ⟨agree, ?_, ?_, ?_, ?_⟩
            · intro q l u
              by_cases at_slot : q = slot.val
              · subst at_slot; simp only [SlotOK, hsucc]; exact hc
              · exact slots q (by omega) u
            · intro hp; obtain ⟨q, l, u, ne⟩ := possible hp; exact ⟨q, by omega, u, ne⟩
            · intro j hj
              rcases cover j hj with old | ⟨q, l, u, ne, eq⟩
              · exact Or.inl old
              · exact Or.inr ⟨q, by omega, u, ne, eq⟩
            · intro isTree q l u ne
              have qslot : q ≠ slot.val := by intro e; subst e; exact ne hc
              obtain ⟨unseen, unique⟩ := tree isTree q (by omega) u ne
              refine ⟨unseen, fun q' l' u' same => ?_⟩
              by_cases at_slot : q' = slot.val
              · subst at_slot; rw [hc] at same; exact absurd same.symm ne
              · exact unique q' (by omega) u' same
        | fail e => rw [rest] at h; simp at h
        | div => rw [rest] at h; simp at h
      · have : (c != 255#u8) = true := by simpa using present
        simp [this] at h
    | some next =>
      simp only [hsucc] at h
      by_cases absent : c = 255#u8
      · simp [absent] at h
      simp only [absent, if_false] at h
      by_cases backward : c <= index
      · simp [backward] at h
      simp only [backward, if_false] at h
      have later : index.val < c.val := by rw [u8_le] at backward; omega
      have inside : c.val < 64 := by rw [← hc]; exact bounded _ small (by rw [hc]; exact absent)
      rw [getF_of_lt (a := s.seen) (by rw [len64]; exact inside) false] at h
      simp only [bind_tc_ok] at h
      by_cases seen : s.seen.val.getD c.val false = true
      · simp only [seen, if_true] at h
        cases sharing with
        | Tree => simp at h
        | Dag =>
          simp only [getF_of_lt (a := s.exact) (by rw [len64]; exact inside) zeroFamily,
            bind_tc_ok] at h
          by_cases same : s.exact.val.getD c.val zeroFamily = next
          · simp only [same, decide_true, if_true, added, bind_tc_ok] at h
            cases rest : delayed_evidence.branch ctx .Dag index family node i1 s with
            | ok st =>
              rw [rest] at h
              cases st with
              | Reject v => simp at h
              | Continue s1 p1 =>
                simp only [bind_tc_ok, Result.ok.injEq, delayed_evidence.Step.Continue.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨agree, slots, _, cover, _⟩ := ih i1 s s1 p1 next_sum rest
                refine ⟨agree, ?_, ?_, ?_, fun t => by cases t⟩
                · intro q l u
                  by_cases at_slot : q = slot.val
                  · subst at_slot
                    obtain ⟨seen', exact'⟩ := agree c.val seen
                    simp only [SlotOK, hsucc, hc]
                    exact ⟨absent, later, by rw [exactAt] at exact' ⊢; rw [exact']; exact same,
                      seen'⟩
                  · exact slots q (by omega) u
                · intro _; exact ⟨slot.val, le_refl _, small, by rw [hsucc]; simp⟩
                · intro j hj
                  rcases cover j hj with old | ⟨q, l, u, ne, eq⟩
                  · exact Or.inl old
                  · exact Or.inr ⟨q, by omega, u, ne, eq⟩
            | fail e => rw [rest] at h; simp at h
            | div => rw [rest] at h; simp at h
          · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
              reduceCtorEq] at h
      · simp only [seen, Bool.false_eq_true, if_false] at h
        simp only [setF_of_lt (a := s.exact) (by rw [len64]; exact inside),
          setF_of_lt (a := s.seen) (by rw [len64]; exact inside), added, bind_tc_ok] at h
        generalize hs2 : (⟨⟨s.exact.val.set c.val next, _⟩, ⟨s.seen.val.set c.val true, _⟩⟩ :
          Scratch) = s2 at h
        have seen2 : ∀ j, seenAt s2 j = if j = c.val then true else seenAt s j := by
          intro j; rw [← hs2]; simp only [seenAt]
          exact getD_set _ _ _ _ _ (by rw [len64]; exact inside)
        have exact2 : ∀ j, exactAt s2 j = if j = c.val then next else exactAt s j := by
          intro j; rw [← hs2]; simp only [exactAt]
          exact getD_set _ _ _ _ _ (by rw [len64]; exact inside)
        cases rest : delayed_evidence.branch ctx sharing index family node i1 s2 with
        | ok st =>
          rw [rest] at h
          cases st with
          | Reject v => simp at h
          | Continue s1 p1 =>
            simp only [bind_tc_ok, Result.ok.injEq, delayed_evidence.Step.Continue.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨agree, slots, _, cover, tree⟩ := ih i1 s2 s1 p1 next_sum rest
            have unseen : seenAt s c.val = false := by simpa [seenAt] using seen
            have grow : ∀ j, seenAt s j = true → seenAt s2 j = true ∧ exactAt s2 j = exactAt s j := by
              intro j hj
              have : j ≠ c.val := by intro e; subst e; rw [unseen] at hj; cases hj
              simp [seen2, exact2, this, hj]
            have here : seenAt s2 c.val = true := by simp [seen2]
            refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
            · obtain ⟨a, b⟩ := grow j hj; obtain ⟨a', b'⟩ := agree j a; exact ⟨a', b'.trans b⟩
            · intro q l u
              by_cases at_slot : q = slot.val
              · subst at_slot
                obtain ⟨seen', exact'⟩ := agree c.val here
                simp only [SlotOK, hsucc, hc]
                exact ⟨absent, later, by rw [exact', exact2]; simp, seen'⟩
              · exact slots q (by omega) u
            · intro _; exact ⟨slot.val, le_refl _, small, by rw [hsucc]; simp⟩
            · intro j hj
              rcases cover j hj with old | ⟨q, l, u, ne, eq⟩
              · rw [seen2] at old
                by_cases e : j = c.val
                · exact Or.inr ⟨slot.val, le_refl _, small, by rw [hc]; exact absent,
                    by rw [hc, e]⟩
                · simp only [e, if_false] at old; exact Or.inl old
              · exact Or.inr ⟨q, by omega, u, ne, eq⟩
            · intro isTree q l u ne
              by_cases at_slot : q = slot.val
              · subst at_slot
                refine ⟨by rw [hc]; exact unseen, fun q' l' u' same' => ?_⟩
                by_cases e : q' = slot.val
                · exact e
                · obtain ⟨unseen', _⟩ := tree isTree q' (by omega) u' (by rw [same', hc]; exact absent)
                  rw [same', hc, here] at unseen'; cases unseen'
              · obtain ⟨unseen', unique⟩ := tree isTree q (by omega) u ne
                have : seenAt s (childAt node q).val = false := by
                  cases e : seenAt s (childAt node q).val
                  · rfl
                  · rw [(grow _ e).1] at unseen'; cases unseen'
                refine ⟨this, fun q' l' u' same' => ?_⟩
                by_cases e : q' = slot.val
                · subst e; rw [hc] at same'; rw [← same', here] at unseen'; cases unseen'
                · exact unique q' (by omega) u' same'
        | fail e => rw [rest] at h; simp at h
        | div => rw [rest] at h; simp at h

theorem absent_post (children : Array U8 18#usize) :
    ∀ n (slot : U8), slot.val + n = 18 → delayed_evidence.all_absent children slot = ok true →
      ∀ q, slot.val ≤ q → q < 18 → children.val.getD q 255#u8 = 255#u8 := by
  intro n
  induction n with
  | zero => intro slot sum _ q l u; omega
  | succ n ih =>
    intro slot sum h q l u
    rw [absent_unfold] at h; unfold absentB at h
    have early : ¬ slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp only [early, if_false, getF_of_lt (a := children) (k := slot.val) (by rw [len18]; omega) 255#u8,
      bind_tc_ok] at h
    by_cases present : children.val.getD slot.val 255#u8 = 255#u8
    · obtain ⟨i1, added, i1v⟩ := u8_succ slot (by omega)
      simp only [present, bne_self_eq_false, Bool.false_eq_true, if_false, added, bind_tc_ok] at h
      by_cases at_slot : q = slot.val
      · subst at_slot; exact present
      · exact ih i1 (by omega) h q (by omega) u
    · have : (children.val.getD slot.val 255#u8 != 255#u8) = true := by simpa using present
      simp only [this, ↓reduceIte, Result.ok.injEq, Bool.false_eq_true] at h

theorem slots_post (children : Array U8 18#usize) (used : U8) :
    ∀ n (slot : U8), slot.val + n = 18 → delayed_evidence.slots_bounded children used slot = ok none →
      ∀ q, slot.val ≤ q → q < 18 → children.val.getD q 255#u8 ≠ 255#u8 →
        (children.val.getD q 255#u8).val < used.val := by
  intro n
  induction n with
  | zero => intro slot sum _ q l u; omega
  | succ n ih =>
    intro slot sum h q l u ne
    rw [slots_unfold] at h; unfold slotsB at h
    have early : ¬ slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp only [early, if_false, getF_of_lt (a := children) (k := slot.val) (by rw [len18]; omega) 255#u8,
      bind_tc_ok] at h
    obtain ⟨i1, added, i1v⟩ := u8_succ slot (by omega)
    by_cases present : children.val.getD slot.val 255#u8 = 255#u8
    · simp only [present, bne_self_eq_false, Bool.false_eq_true, if_false, added, bind_tc_ok] at h
      by_cases at_slot : q = slot.val
      · subst at_slot; exact absurd present ne
      · exact ih i1 (by omega) h q (by omega) u ne
    · have this' : (children.val.getD slot.val 255#u8 != 255#u8) = true := by simpa using present
      simp only [this', if_true] at h
      by_cases big : children.val.getD slot.val 255#u8 >= used
      · simp only [big, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
      · simp only [big, if_false, added, bind_tc_ok] at h
        by_cases at_slot : q = slot.val
        · subst at_slot; rw [u8_ge] at big; omega
        · exact ih i1 (by omega) h q (by omega) u ne

/-- What the validation pass establishes of every active node. -/
theorem validate_post (cert : delayed_evidence.Certificate) :
    ∀ n (index : U8), index.val + n = cert.used.val → delayed_evidence.validate cert index = ok none →
      cert.used.val ≤ 64 →
      ∀ k, index.val ≤ k → k < cert.used.val → ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
        (childAt (nodeAt cert k) q).val < cert.used.val := by
  intro n
  induction n with
  | zero => intro index sum _ _ k l u; omega
  | succ n ih =>
    intro index sum h cap k l u q hq ne
    rw [validate_unfold] at h; unfold validateB at h
    have early : ¬ index >= cert.used := by rw [u8_ge]; omega
    simp only [early, if_false, getF_of_lt (a := cert.nodes) (k := index.val) (by rw [len64]; omega) blankNode,
      bind_tc_ok] at h
    obtain ⟨i1, added, i1v⟩ := u8_succ index (by have := u8_bound cert.used; omega)
    have bounds : delayed_evidence.slots_bounded (nodeAt cert index.val).children cert.used 0#u8 =
        ok none → ∀ q < 18, childAt (nodeAt cert index.val) q ≠ 255#u8 →
          (childAt (nodeAt cert index.val) q).val < cert.used.val :=
      fun hs q hq ne => slots_post _ _ 18 0#u8 (by simp) hs q (by simp) hq ne
    have rest : delayed_evidence.validate cert i1 = ok none ∧
        delayed_evidence.slots_bounded (nodeAt cert index.val).children cert.used 0#u8 =
          ok none := by
      unfold nodeAt at bounds ⊢
      revert h
      cases (cert.nodes.val.getD index.val blankNode).kind <;> simp only
      · cases (cert.nodes.val.getD index.val blankNode).input <;> simp only
        · cases e : delayed_evidence.slots_bounded (cert.nodes.val.getD index.val blankNode).children
              cert.used 0#u8 with
          | ok o => cases o <;> simp [added]
          | fail _ => simp
          | div => simp
        · simp
      · cases delayed_evidence.canonical_claim (cert.nodes.val.getD index.val blankNode).claim with
        | ok b =>
          cases b <;> simp only [bind_tc_ok, Bool.false_eq_true, if_false, if_true]
          · simp
          · cases e : delayed_evidence.slots_bounded (cert.nodes.val.getD index.val blankNode).children
                cert.used 0#u8 with
            | ok o => cases o <;> simp [added]
            | fail _ => simp
            | div => simp
        | fail _ => simp
        | div => simp
    by_cases at_index : k = index.val
    · subst at_index; exact bounds rest.2 q hq ne
    · exact ih i1 (by omega) rest.1 cap k (by omega) u q hq ne

/-- An accepted node against the final scratch: reached, nonempty, and a stop
    with no child and an allowed true claim, or an act every slot of which is
    exact (`SlotOK`) and some report of which is possible. -/
def NodeOK (ctx : Context) (cert : delayed_evidence.Certificate) (E : Nat → Family)
    (S : Nat → Bool) (k : Nat) : Prop :=
  S k = true ∧ nonemptyB (E k) = true ∧
  match (nodeAt cert k).kind with
  | .Stop => (∀ q < 18, childAt (nodeAt cert k) q = 255#u8) ∧
      allowedB ctx.goal (nodeAt cert k).claim = true ∧ holdsB (nodeAt cert k).claim (E k) = true
  | .Act => (∀ q < 18, SlotOK ctx k (E k) (nodeAt cert k) E S q) ∧
      ∃ q < 18, succ ctx.row ctx.interface (E k) (nodeAt cert k).input q ≠ none

/-- An edge of the certificate: a present slot of an act node. -/
def Edge (cert : delayed_evidence.Certificate) (p q j : Nat) : Prop :=
  q < 18 ∧ (nodeAt cert p).kind = .Act ∧ childAt (nodeAt cert p) q ≠ 255#u8 ∧
    (childAt (nodeAt cert p) q).val = j

theorem slot_transfer {ctx : Context} {index : Nat} {family : Family} {node : Node}
    {E E' : Nat → Family} {S S' : Nat → Bool} {q : Nat}
    (agree : ∀ j, S j = true → S' j = true ∧ E' j = E j)
    (h : SlotOK ctx index family node E S q) : SlotOK ctx index family node E' S' q := by
  unfold SlotOK at h ⊢
  split at h
  · exact h
  · obtain ⟨ne, later, exact, seen⟩ := h
    obtain ⟨seen', exact'⟩ := agree _ seen
    exact ⟨ne, later, exact'.trans exact, seen'⟩

theorem slot_seen {ctx : Context} {index : Nat} {family : Family} {node : Node}
    {E : Nat → Family} {S : Nat → Bool} {q : Nat} (h : SlotOK ctx index family node E S q)
    (ne : childAt node q ≠ 255#u8) : S (childAt node q).val = true := by
  unfold SlotOK at h
  split at h
  · exact absurd h ne
  · exact h.2.2.2

theorem forward_post (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (ctx : Context) (sharing : Sharing)
    (cap : cert.used.val ≤ 64)
    (bounded : ∀ k < cert.used.val, ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
      (childAt (nodeAt cert k) q).val < cert.used.val) :
    ∀ n (index : U8) (s : Scratch), index.val + n = cert.used.val →
      delayed_evidence.forward cert annotations ctx sharing index s = ok none →
      ∃ s' : Scratch, (∀ j, seenAt s j = true → seenAt s' j = true ∧ exactAt s' j = exactAt s j) ∧
        (∀ k, index.val ≤ k → k < cert.used.val →
          NodeOK ctx cert (exactAt s') (seenAt s') k ∧
          ∀ table, annotations = some table → table.val.getD k zeroFamily = exactAt s' k) ∧
        (∀ k, index.val ≤ k → k < cert.used.val →
          seenAt s k = true ∨ ∃ p q, index.val ≤ p ∧ p < k ∧ Edge cert p q k) ∧
        (sharing = .Tree → ∀ p q j, index.val ≤ p → p < cert.used.val → Edge cert p q j →
          seenAt s j = false ∧
          ∀ p' q', index.val ≤ p' → p' < cert.used.val → Edge cert p' q' j → p' = p ∧ q' = q) := by
  intro n
  induction n with
  | zero =>
    intro index s sum _
    refine ⟨s, fun j hj => ⟨hj, rfl⟩, fun k l u => by omega, fun k l u => by omega,
      fun _ p q j l u => by omega⟩
  | succ n ih =>
    intro index s sum h
    have small : index.val < cert.used.val := by omega
    have inside : index.val < 64 := by omega
    obtain ⟨i1, added, i1v⟩ := u8_succ index (by omega)
    have next_sum : i1.val + n = cert.used.val := by omega
    rw [forward_unfold] at h; unfold forwardB at h
    have early : ¬ index >= cert.used := by rw [u8_ge]; omega
    simp only [early, if_false, getF_of_lt (a := s.seen) (k := index.val) (by rw [len64]; omega)
      false, getF_of_lt (a := s.exact) (k := index.val) (by rw [len64]; omega) zeroFamily,
      bind_tc_ok] at h
    by_cases reached : s.seen.val.getD index.val false = true
    swap
    · simp only [reached, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    simp only [reached, ↓reduceIte] at h
    have seenIndex : seenAt s index.val = true := reached
    generalize hfam : s.exact.val.getD index.val zeroFamily = family at h
    have famIndex : exactAt s index.val = family := hfam
    by_cases full : nonemptyB family = true
    swap
    · simp only [full, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    simp only [full, ↓reduceIte] at h
    -- The annotation check, then one visit.
    have visit : visitB (delayed_evidence.forward cert annotations ctx sharing)
        delayed_evidence.branch delayed_evidence.all_absent cert ctx sharing index family s =
          ok none ∧ ∀ table, annotations = some table → table.val.getD index.val zeroFamily = family := by
      cases annotations with
      | none => exact ⟨h, fun _ e => by cases e⟩
      | some table =>
        simp only [getF_of_lt (a := table) (k := index.val) (by rw [len64]; omega) zeroFamily,
          bind_tc_ok] at h
        by_cases same : table.val.getD index.val zeroFamily = family
        · simp only [same, decide_true, ↓reduceIte] at h
          exact ⟨h, fun t e => by cases e; exact same⟩
        · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
            reduceCtorEq] at h
    obtain ⟨visited, annotated⟩ := visit
    unfold visitB at visited
    simp only [getF_of_lt (a := cert.nodes) (k := index.val) (by rw [len64]; omega) blankNode,
      bind_tc_ok] at visited
    have nodeIs : cert.nodes.val.getD index.val blankNode = nodeAt cert index.val := rfl
    rw [nodeIs] at visited
    generalize hnode : nodeAt cert index.val = node at visited
    cases kind : node.kind with
    | Stop =>
      simp only [kind] at visited
      cases absentRun : delayed_evidence.all_absent node.children 0#u8 with
      | fail _ => rw [absentRun] at visited; simp at visited
      | div => rw [absentRun] at visited; simp at visited
      | ok b2 =>
      rw [absentRun] at visited
      simp only [bind_tc_ok] at visited
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at visited
      have absent := absent_post node.children 18 0#u8 (by simp) absentRun
      simp only [↓reduceIte] at visited
      by_cases allowed : allowedB ctx.goal node.claim = true
      swap
      · simp only [allowed, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at visited
      by_cases holds : holdsB node.claim family = true
      swap
      · simp only [allowed, holds, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
          reduceCtorEq] at visited
      simp only [allowed, holds, Bool.and_self, ↓reduceIte, added, bind_tc_ok] at visited
      obtain ⟨s', agree, nodes, cover, tree⟩ := ih i1 s next_sum visited
      refine ⟨s', agree, ?_, ?_, ?_⟩
      · intro k l u
        by_cases at_index : k = index.val
        · subst at_index
          obtain ⟨seen', exact'⟩ := agree _ seenIndex
          refine ⟨⟨seen', ?_, ?_⟩, ?_⟩
          · rw [exact', famIndex]; exact full
          · rw [hnode, kind]
            refine ⟨fun q hq => absent q (by simp) hq, allowed, ?_⟩
            rw [exact', famIndex]; exact holds
          · intro table e; rw [annotated table e, exact', famIndex]
        · exact nodes k (by omega) u
      · intro k l u
        by_cases at_index : k = index.val
        · subst at_index; exact Or.inl seenIndex
        · rcases cover k (by omega) u with old | ⟨p, q, lp, up, edge⟩
          · exact Or.inl old
          · exact Or.inr ⟨p, q, by omega, up, edge⟩
      · intro isTree p q j l u edge
        have notIndex : p ≠ index.val := by
          intro e; subst e; have := edge.2.1; rw [hnode, kind] at this; cases this
        obtain ⟨unseen, unique⟩ := tree isTree p q j (by omega) u edge
        refine ⟨unseen, fun p' q' l' u' edge' => ?_⟩
        by_cases e : p' = index.val
        · subst e; have := edge'.2.1; rw [hnode, kind] at this; cases this
        · exact unique p' q' (by omega) u' edge'
    | Act =>
      simp only [kind, delayed_evidence.permitted, bind_tc_ok, ↓reduceIte] at visited
      cases run : delayed_evidence.branch ctx sharing index family node 0#u8 s with
      | fail _ => rw [run] at visited; simp at visited
      | div => rw [run] at visited; simp at visited
      | ok st =>
      rw [run] at visited
      cases st with
      | Reject v => simp at visited
      | Continue s1 possible =>
      simp only [bind_tc_ok] at visited
      cases possible
      · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at visited
      simp only [↓reduceIte, added, bind_tc_ok] at visited
      have nodeBound : ∀ q < 18, childAt node q ≠ 255#u8 → (childAt node q).val < 64 := by
        intro q hq ne; rw [← hnode] at ne ⊢; have := bounded _ small q hq ne; omega
      obtain ⟨agree1, slots, some1, cover1, tree1⟩ :=
        branch_post ctx sharing index family node nodeBound 18 0#u8 s s1 true (by simp) run
      obtain ⟨s', agree, nodes, cover, tree⟩ := ih i1 s1 next_sum visited
      have agreeAll : ∀ j, seenAt s j = true → seenAt s' j = true ∧ exactAt s' j = exactAt s j := by
        intro j hj; obtain ⟨a, b⟩ := agree1 j hj; obtain ⟨a', b'⟩ := agree j a; exact ⟨a', b'.trans b⟩
      -- Every present child of the visited node is seen after its slot loop.
      have childSeen : ∀ q < 18, childAt node q ≠ 255#u8 → seenAt s1 (childAt node q).val = true :=
        fun q hq ne => slot_seen (slots q (by simp) hq) ne
      refine ⟨s', agreeAll, ?_, ?_, ?_⟩
      · intro k l u
        by_cases at_index : k = index.val
        · subst at_index
          obtain ⟨seen', exact'⟩ := agreeAll _ seenIndex
          refine ⟨⟨seen', ?_, ?_⟩, ?_⟩
          · rw [exact', famIndex]; exact full
          · rw [hnode, kind]
            rw [exact', famIndex]
            refine ⟨fun q hq => slot_transfer agree (slots q (by simp) hq), ?_⟩
            obtain ⟨q, _, hq, ne⟩ := some1 rfl
            exact ⟨q, hq, ne⟩
          · intro table e; rw [annotated table e, exact', famIndex]
        · exact nodes k (by omega) u
      · intro k l u
        by_cases at_index : k = index.val
        · subst at_index; exact Or.inl seenIndex
        · rcases cover k (by omega) u with old | ⟨p, q, lp, up, edge⟩
          · rcases cover1 k old with older | ⟨q, _, hq, ne, eq⟩
            · exact Or.inl older
            · refine Or.inr ⟨index.val, q, le_refl _, ?_, ⟨hq, by rw [hnode]; exact kind,
                by rw [hnode]; exact ne, by rw [hnode]; exact eq⟩⟩
              have := (slots q (by simp) hq)
              unfold SlotOK at this
              split at this
              · exact absurd this ne
              · omega
          · exact Or.inr ⟨p, q, by omega, up, edge⟩
      · intro isTree p q j l u edge
        obtain ⟨hq, pk, ne, eq⟩ := edge
        by_cases at_index : p = index.val
        · subst at_index
          rw [hnode] at ne eq
          obtain ⟨unseen, unique⟩ := tree1 isTree q (by simp) hq ne
          rw [eq] at unseen
          refine ⟨unseen, fun p' q' l' u' edge' => ?_⟩
          by_cases e : p' = index.val
          · subst e
            obtain ⟨hq', _, ne', eq'⟩ := edge'
            rw [hnode] at ne' eq'
            have := unique q' (by simp) hq' (by rw [u8_eq, eq, eq'])
            exact ⟨rfl, this⟩
          · obtain ⟨unseen', _⟩ := tree isTree p' q' j (by omega) u' edge'
            rw [← eq, childSeen q hq ne] at unseen'; cases unseen'
        · obtain ⟨unseen1, unique⟩ := tree isTree p q j (by omega) u ⟨hq, pk, ne, eq⟩
          have unseen : seenAt s j = false := by
            cases e : seenAt s j
            · rfl
            · rw [(agree1 j e).1] at unseen1; cases unseen1
          refine ⟨unseen, fun p' q' l' u' edge' => ?_⟩
          by_cases e : p' = index.val
          · subst e
            obtain ⟨hq', _, ne', eq'⟩ := edge'
            rw [hnode] at ne' eq'
            rw [← eq', childSeen q' hq' ne'] at unseen1; cases unseen1
          · exact unique p' q' (by omega) u' edge'

/-- A height table read by natural index. -/
def heightAt (height : Array U8 64#usize) (k : Nat) : Nat := (height.val.getD k 0#u8).val

theorem highest_post (node : Node) (height : Array U8 64#usize)
    (bounded : ∀ q < 18, childAt node q ≠ 255#u8 → (childAt node q).val < 64) :
    ∀ n (slot best r : U8), slot.val + n = 18 →
      delayed_evidence.highest node.children height slot best = ok r →
      best.val ≤ r.val ∧
      (∀ q, slot.val ≤ q → q < 18 → childAt node q ≠ 255#u8 →
        heightAt height (childAt node q).val ≤ r.val) ∧
      (r = best ∨ ∃ q, slot.val ≤ q ∧ q < 18 ∧ childAt node q ≠ 255#u8 ∧
        r.val = heightAt height (childAt node q).val) := by
  intro n
  induction n with
  | zero =>
    intro slot best r sum h
    rw [highest_unfold] at h; unfold highestB at h
    have late : slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp only [late, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact ⟨le_refl _, fun q l u => by omega, Or.inl rfl⟩
  | succ n ih =>
    intro slot best r sum h
    rw [highest_unfold] at h; unfold highestB at h
    have small : slot.val < 18 := by omega
    have early : ¬ slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp only [early, if_false, children_get node slot.val small, bind_tc_ok] at h
    obtain ⟨i1, added, i1v⟩ := u8_succ slot (by omega)
    generalize hc : childAt node slot.val = c at h
    by_cases present : c = 255#u8
    · subst present
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false, bind_tc_ok, added] at h
      obtain ⟨le, all, which⟩ := ih i1 best r (by omega) h
      refine ⟨le, fun q l u ne => ?_, ?_⟩
      · by_cases e : q = slot.val
        · subst e; exact absurd hc ne
        · exact all q (by omega) u ne
      · rcases which with same | ⟨q, l, u, ne, eq⟩
        · exact Or.inl same
        · exact Or.inr ⟨q, by omega, u, ne, eq⟩
    · have ne : (c != 255#u8) = true := by simpa using present
      have inside : c.val < 64 := by rw [← hc]; exact bounded _ small (by rw [hc]; exact present)
      simp only [ne, ↓reduceIte, getF_of_lt (a := height) (k := c.val) (by rw [len64]; exact inside)
        0#u8, bind_tc_ok] at h
      by_cases bigger : height.val.getD c.val 0#u8 > best
      · simp only [bigger, ↓reduceIte, bind_tc_ok, added] at h
        obtain ⟨le, all, which⟩ := ih i1 _ r (by omega) h
        rw [u8_gt] at bigger
        refine ⟨by omega, fun q l u ne' => ?_, ?_⟩
        · by_cases e : q = slot.val
          · subst e; rw [hc]; exact le
          · exact all q (by omega) u ne'
        · rcases which with same | ⟨q, l, u, ne', eq⟩
          · exact Or.inr ⟨slot.val, le_refl _, small, by rw [hc]; exact present,
              by rw [same, hc]; rfl⟩
          · exact Or.inr ⟨q, by omega, u, ne', eq⟩
      · simp only [bigger, ↓reduceIte, bind_tc_ok, added] at h
        obtain ⟨le, all, which⟩ := ih i1 best r (by omega) h
        rw [u8_gt] at bigger
        refine ⟨le, fun q l u ne' => ?_, ?_⟩
        · by_cases e : q = slot.val
          · subst e; rw [hc]; unfold heightAt; omega
          · exact all q (by omega) u ne'
        · rcases which with same | ⟨q, l, u, ne', eq⟩
          · exact Or.inl same
          · exact Or.inr ⟨q, by omega, u, ne', eq⟩

/-- The height equation at one node: a stop has height 0; an act one more
    than the greatest height of its present children (1 when it has none). -/
def HeightEq (cert : delayed_evidence.Certificate) (H : Nat → Nat) (k : Nat) : Prop :=
  H k < cert.used.val ∧
  match (nodeAt cert k).kind with
  | .Stop => H k = 0
  | .Act => (∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
        H (childAt (nodeAt cert k) q).val < H k) ∧
      (H k = 1 ∨ ∃ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 ∧
        H k = H (childAt (nodeAt cert k) q).val + 1)

theorem height_eq_frame {cert : delayed_evidence.Certificate} {H H' : Nat → Nat} {k : Nat}
    (later : ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 → k < (childAt (nodeAt cert k) q).val)
    (same : ∀ j, k ≤ j → H' j = H j) (h : HeightEq cert H k) : HeightEq cert H' k := by
  obtain ⟨bound, rest⟩ := h
  refine ⟨by rw [same k (le_refl _)]; exact bound, ?_⟩
  revert rest
  cases (nodeAt cert k).kind
  · intro h; rw [same k (le_refl _)]; exact h
  · rintro ⟨all, which⟩
    refine ⟨fun q hq ne => ?_, ?_⟩
    · rw [same k (le_refl _), same _ (by have := later q hq ne; omega)]; exact all q hq ne
    · rw [same k (le_refl _)]
      rcases which with one | ⟨q, hq, ne, eq⟩
      · exact Or.inl one
      · exact Or.inr ⟨q, hq, ne, by rw [same _ (by have := later q hq ne; omega)]; exact eq⟩

theorem backward_post (cert : delayed_evidence.Certificate) (cap : cert.used.val ≤ 64)
    (positive : 0 < cert.used.val)
    (bounded : ∀ k < cert.used.val, ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
      (childAt (nodeAt cert k) q).val < cert.used.val)
    (later : ∀ k < cert.used.val, ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
      k < (childAt (nodeAt cert k) q).val) :
    ∀ (remaining : U8) (height : Array U8 64#usize) (h : U8), remaining.val ≤ cert.used.val →
      (∀ k, remaining.val ≤ k → k < cert.used.val → HeightEq cert (heightAt height) k) →
      delayed_evidence.backward cert remaining height = ok (.Accepted h) →
      ∃ final : Array U8 64#usize, h.val = heightAt final 0 ∧
        ∀ k < cert.used.val, HeightEq cert (heightAt final) k := by
  intro remaining
  induction hr : remaining.val generalizing remaining with
  | zero =>
    intro height h le inv run
    rw [backward_unfold] at run; unfold backwardB at run
    have zero : remaining = 0#u8 := by rw [u8_eq]; simp [hr]
    simp only [zero, ↓reduceIte, getF_of_lt (a := height) (k := 0) (by rw [len64]; omega) 0#u8,
      bind_tc_ok, Result.ok.injEq, delayed_evidence.Verdict.Accepted.injEq] at run
    subst run
    exact ⟨height, rfl, fun k u => inv k (by omega) u⟩
  | succ m ih =>
    intro height h le inv run
    rw [backward_unfold] at run; unfold backwardB at run
    have nonzero : ¬ remaining = 0#u8 := by rw [u8_eq]; simp [hr]
    obtain ⟨index, sub, indexv⟩ := u8_pred remaining (by omega)
    have inside : index.val < cert.used.val := by omega
    simp only [nonzero, ↓reduceIte, sub, bind_tc_ok, getF_of_lt (a := cert.nodes) (k := index.val)
      (by rw [len64]; omega) blankNode] at run
    have nodeIs : cert.nodes.val.getD index.val blankNode = nodeAt cert index.val := rfl
    rw [nodeIs] at run
    have frame : ∀ (v : U8) k, index.val < k →
        heightAt ⟨height.val.set index.val v, by have := height.property; simp [*]⟩ k =
          heightAt height k := by
      intro v k lk
      unfold heightAt
      rw [getD_set _ _ _ _ _ (by rw [len64]; omega)]
      simp [show k ≠ index.val by omega]
    have atIndex : ∀ (v : U8), heightAt ⟨height.val.set index.val v,
        by have := height.property; simp [*]⟩ index.val = v.val := by
      intro v; unfold heightAt; rw [getD_set _ _ _ _ _ (by rw [len64]; omega)]; simp
    cases kind : (nodeAt cert index.val).kind with
    | Stop =>
      simp only [kind, setF_of_lt (a := height) (k := index.val) (by rw [len64]; omega),
        bind_tc_ok] at run
      refine ih index (by omega) _ h (by omega) ?_ run
      intro k l u
      by_cases e : k = index.val
      · subst e
        refine ⟨by rw [atIndex]; simp; omega, ?_⟩
        rw [kind]; rw [atIndex]; simp
      · exact height_eq_frame (later k u) (fun j lj => frame _ j (by omega))
          (inv k (by omega) u)
    | Act =>
      simp only [kind] at run
      cases best : delayed_evidence.highest (nodeAt cert index.val).children height 0#u8 0#u8 with
      | fail _ => rw [best] at run; simp at run
      | div => rw [best] at run; simp at run
      | ok b =>
      rw [best] at run
      obtain ⟨top, sub1, topv⟩ := u8_pred cert.used (by omega)
      simp only [bind_tc_ok, sub1] at run
      by_cases over : b >= top
      · simp only [over, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at run
      rw [u8_ge] at over
      obtain ⟨b1, added, b1v⟩ := u8_succ b (by have := u8_bound cert.used; omega)
      simp only [show ¬ b >= top by rw [u8_ge]; omega, ↓reduceIte, added, bind_tc_ok,
        setF_of_lt (a := height) (k := index.val) (by rw [len64]; omega)] at run
      have nodeBound : ∀ q < 18, childAt (nodeAt cert index.val) q ≠ 255#u8 →
          (childAt (nodeAt cert index.val) q).val < 64 := by
        intro q hq ne; have := bounded _ inside q hq ne; omega
      obtain ⟨_, all, which⟩ :=
        highest_post (nodeAt cert index.val) height nodeBound 18 0#u8 0#u8 b (by simp) best
      refine ih index (by omega) _ h (by omega) ?_ run
      intro k l u
      by_cases e : k = index.val
      · subst e
        refine ⟨by rw [atIndex]; omega, ?_⟩
        rw [kind]
        refine ⟨fun q hq ne => ?_, ?_⟩
        · rw [atIndex, frame _ _ (later _ inside q hq ne)]
          have := all q (by simp) hq ne; omega
        · rcases which with same | ⟨q, _, hq, ne, eq⟩
          · left; rw [atIndex, b1v, same]; simp
          · right; refine ⟨q, hq, ne, ?_⟩
            rw [atIndex, frame _ _ (later _ inside q hq ne), b1v, eq]
      · exact height_eq_frame (later k u) (fun j lj => frame _ j (by omega))
          (inv k (by omega) u)

/-! ### No early verdict is an acceptance -/

theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {v : β} :
    (m >>= k) = ok v ↔ ∃ x, m = ok x ∧ k x = ok v := by
  cases m <;> simp

theorem add_one_val {x y : U8} (h : x + 1#u8 = ok y) : y.val = x.val + 1 := by
  have sum := UScalar.add_equiv x 1#u8
  rw [h] at sum; simp at sum; omega

def NotAccepted : Verdict → Prop
  | .Accepted _ => False
  | _ => True

theorem validate_rejects (cert : delayed_evidence.Certificate) :
    ∀ n (index : U8) (v : Verdict), index.val + n = 256 →
      delayed_evidence.validate cert index = ok (some v) → NotAccepted v := by
  intro n
  induction n with
  | zero => intro index v sum; have := u8_bound index; omega
  | succ n ih =>
    intro index v sum hv
    rw [validate_unfold] at hv; unfold validateB at hv
    repeat' (first
      | (simp only [Result.ok.injEq, Option.some.injEq, reduceCtorEq] at hv; done)
      | (obtain ⟨_, _, hv⟩ := bind_eq_ok.mp hv)
      | split at hv)
    all_goals first
      | (simp only [Result.ok.injEq, Option.some.injEq] at hv; subst hv; trivial)
      | skip
    all_goals (rename_i y added; exact ih y v (by rw [add_one_val added]; omega) hv)

theorem branch_rejects (ctx : Context) (sharing : Sharing) (index : U8) (family : Family)
    (node : Node) :
    ∀ n (slot : U8) (s : Scratch) (v : Verdict), slot.val + n = 256 →
      delayed_evidence.branch ctx sharing index family node slot s = ok (.Reject v) →
      NotAccepted v := by
  intro n
  induction n with
  | zero => intro slot s v sum; have := u8_bound slot; omega
  | succ n ih =>
    intro slot s v sum hv
    rw [branch_unfold] at hv; unfold branchB at hv
    repeat' (first
      | (simp only [Result.ok.injEq, delayed_evidence.Step.Reject.injEq, reduceCtorEq] at hv; done)
      | (obtain ⟨_, _, hv⟩ := bind_eq_ok.mp hv)
      | split at hv)
    all_goals first
      | (simp only [Result.ok.injEq, delayed_evidence.Step.Reject.injEq] at hv; subst hv; trivial)
      | skip
    all_goals (simp only [Result.ok.injEq, delayed_evidence.Step.Reject.injEq] at hv; subst hv
               have hy := ‹slot + 1#u8 = ok _›
               exact ih _ _ _ (by rw [add_one_val hy]; omega) ‹_›)

theorem forward_rejects (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (ctx : Context) (sharing : Sharing) :
    ∀ n (index : U8) (s : Scratch) (v : Verdict), index.val + n = 256 →
      delayed_evidence.forward cert annotations ctx sharing index s = ok (some v) →
      NotAccepted v := by
  intro n
  induction n with
  | zero => intro index s v sum; have := u8_bound index; omega
  | succ n ih =>
    intro index s v sum hv
    rw [forward_unfold] at hv; unfold forwardB visitB at hv
    repeat' (first
      | (simp only [Result.ok.injEq, Option.some.injEq, reduceCtorEq] at hv; done)
      | (obtain ⟨_, _, hv⟩ := bind_eq_ok.mp hv)
      | split at hv)
    all_goals first
      | (simp only [Result.ok.injEq, Option.some.injEq] at hv; subst hv; trivial)
      | skip
    all_goals first
      | (simp only [Result.ok.injEq, Option.some.injEq] at hv; subst hv
         exact branch_rejects _ _ _ _ _ 256 0#u8 _ _ (by simp) ‹_›)
      | (have hy := ‹index + 1#u8 = ok _›
         exact ih _ _ _ (by rw [add_one_val hy]; omega) ‹_›)

/-! ## What acceptance establishes -/

/-- The facts an accepted certificate carries, for the computed beliefs `E`,
    reach flags `S` and heights `H`: the active count in range, the start
    nonempty and at the root, every child active, every active node accepted
    (`NodeOK`) and reached from an earlier node, a single parent per node in a
    tree, the height equation at every node, and the annotations, if any,
    equal to the computed beliefs. -/
structure Valid (ctx : Context) (sharing : Sharing) (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (start : Family) (E : Nat → Family)
    (S : Nat → Bool) (H : Nat → Nat) : Prop where
  positive : 0 < cert.used.val
  cap : cert.used.val ≤ 64
  started : nonemptyB start = true
  root : E 0 = start
  bounded : ∀ k < cert.used.val, ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
    (childAt (nodeAt cert k) q).val < cert.used.val
  nodes : ∀ k < cert.used.val, NodeOK ctx cert E S k
  covered : ∀ k < cert.used.val, k = 0 ∨ ∃ p q, p < k ∧ Edge cert p q k
  single : sharing = .Tree → ∀ p q p' q' j, p < cert.used.val → p' < cert.used.val →
    Edge cert p q j → Edge cert p' q' j → p' = p ∧ q' = q
  heights : ∀ k < cert.used.val, HeightEq cert H k
  annotated : ∀ table, annotations = some table → ∀ k < cert.used.val,
    table.val.getD k zeroFamily = E k

theorem node_later {ctx : Context} {cert : delayed_evidence.Certificate} {E : Nat → Family}
    {S : Nat → Bool} {k : Nat} (h : NodeOK ctx cert E S k) :
    ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 → k < (childAt (nodeAt cert k) q).val := by
  intro q hq ne
  obtain ⟨_, _, rest⟩ := h
  revert rest
  cases kind : (nodeAt cert k).kind
  · rintro ⟨absent, _⟩; exact absurd (absent q hq) ne
  · rintro ⟨slots, _⟩
    have := slots q hq
    unfold SlotOK at this
    split at this
    · exact absurd this ne
    · exact this.2.1

theorem check_post (cert : delayed_evidence.Certificate)
    (annotations : Option (Array Family 64#usize)) (ctx : Context) (sharing : Sharing)
    (start : Family) (h : U8)
    (accepted : delayed_evidence.check cert annotations ctx sharing start = ok (.Accepted h)) :
    ∃ E S H, Valid ctx sharing cert annotations start E S H ∧ H 0 = h.val := by
  rw [check_unfold] at accepted; unfold checkB at accepted
  by_cases zero : cert.used = 0#u8
  · simp [zero] at accepted
  simp only [zero, ↓reduceIte] at accepted
  by_cases large : cert.used > 64#u8
  · simp [large] at accepted
  simp only [large, ↓reduceIte] at accepted
  have positive : 0 < cert.used.val := by
    rw [u8_eq] at zero; simp at zero; omega
  have cap : cert.used.val ≤ 64 := by rw [u8_gt] at large; simpa using large
  obtain ⟨o, validated, accepted⟩ := bind_eq_ok.mp accepted
  cases o with
  | some v =>
    simp only [Result.ok.injEq] at accepted; subst accepted
    exact (validate_rejects cert 256 0#u8 _ (by simp) validated).elim
  | none =>
  simp only at accepted
  have bounded := fun k hk => validate_post cert cert.used.val 0#u8 (by simp) validated cap k
    (by simp) hk
  by_cases started : nonemptyB start = true
  swap
  · simp only [started, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at accepted
  simp only [started, ↓reduceIte] at accepted
  rw [setF_of_lt (a := repeatF false) (k := 0) (by simp [repeatF])] at accepted
  simp only [bind_tc_ok] at accepted
  obtain ⟨o1, forwarded, accepted⟩ := bind_eq_ok.mp accepted
  cases o1 with
  | some v =>
    simp only [Result.ok.injEq] at accepted; subst accepted
    exact (forward_rejects cert annotations ctx sharing 256 0#u8 _ _ (by simp) forwarded).elim
  | none =>
  simp only at accepted
  generalize hinit : (⟨repeatF start, ⟨(repeatF false).val.set 0 true, _⟩⟩ : Scratch) = init
    at forwarded
  have initSeen : ∀ j, seenAt init j = decide (j = 0) := by
    intro j; rw [← hinit]; unfold seenAt
    rw [getD_set _ _ _ _ _ (by simp [repeatF])]
    by_cases e : j = 0
    · simp [e]
    · simp only [e, if_false, decide_false]
      show (List.replicate 64 false).getD j false = false
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  have initExact : exactAt init 0 = start := by
    rw [← hinit]; simp [exactAt, repeatF]
  obtain ⟨s', agree, nodes, cover, tree⟩ :=
    forward_post cert annotations ctx sharing cap bounded cert.used.val 0#u8 init (by simp)
      forwarded
  have later : ∀ k < cert.used.val, ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
      k < (childAt (nodeAt cert k) q).val :=
    fun k hk => node_later (nodes k (by simp) hk).1
  obtain ⟨final, top, heights⟩ :=
    backward_post cert cap positive bounded later cert.used (repeatF 0#u8) h (le_refl _)
      (fun k l u => by omega) accepted
  refine ⟨exactAt s', seenAt s', heightAt final, ⟨positive, cap, started, ?_, bounded,
    fun k hk => (nodes k (by simp) hk).1, ?_, ?_, heights,
    fun table e k hk => (nodes k (by simp) hk).2 table e⟩, top.symm⟩
  · rw [(agree 0 (by rw [initSeen]; simp)).2, initExact]
  · intro k hk
    rcases cover k (by simp) hk with old | ⟨p, q, _, lt, edge⟩
    · left; rw [initSeen] at old; simpa using old
    · exact Or.inr ⟨p, q, lt, edge⟩
  · intro isTree p q p' q' j hp hp' edge edge'
    exact (tree isTree p q j (by simp) hp edge).2 p' q' (by simp) hp' edge'

/-! ## The successor is the exact image of one slot -/

/-- The report `report` occupies slot `q` of the interface: in rich order its
    index, in coarse order the index of its stage and lean. -/
def ReportIn (row : Triad) (interface : Interface) (q : Nat) (report : Report) : Prop :=
  match interface with
  | .Rich => reportAtN row q = ok (some report)
  | .Coarse => sampleAtN q = ok (some ⟨report.stage, report.lean⟩)

/-- Every state of a successor came from a state of the family by one
    admitted round whose report occupies the slot, and conversely. -/
theorem succ_exact (row : Triad) (interface : Interface) (family : Family) (u : Option Pull)
    (q : Nat) (model : Model) (target : AugmentedState) :
    (∃ next, succ row interface family u q = some next ∧ Contains (part next model) target) ↔
      ∃ source report, Contains (part family model) source ∧
        Step model row u report source target ∧ ReportIn row interface q report := by
  cases interface with
  | Rich =>
    simp only [succ, ReportIn]
    rcases report_at_total row q with none' | ⟨report, found⟩
    · simp only [none']
      constructor
      · rintro ⟨_, e, _⟩; cases e
      · rintro ⟨_, _, _, _, e⟩; cases e
    · obtain ⟨next, updated, fits⟩ := family_update_exact row family u report
      rw [family_update_value] at updated
      simp only [found, updated]
      constructor
      · rintro ⟨next', e, member⟩
        split at e
        · cases e
          obtain ⟨source, member', step⟩ := (fits model target).mp member
          exact ⟨source, report, member', step, rfl⟩
        · cases e
      · rintro ⟨source, report', member, step, e⟩
        cases e
        have admitted := (fits model target).mpr ⟨source, member, step⟩
        have full : nonemptyB next = true := (nonemptyB_iff next).mpr ⟨model, target, admitted⟩
        exact ⟨next, by simp [full], admitted⟩
  | Coarse =>
    simp only [succ, ReportIn]
    rcases sample_at_total q with none' | ⟨sample, found⟩
    · simp only [none']
      constructor
      · rintro ⟨_, e, _⟩; cases e
      · rintro ⟨_, _, _, _, e⟩; cases e
    · obtain ⟨next, updated, fits⟩ := family_update_sample_exact row family u sample
      rw [family_update_sample_value] at updated
      simp only [found, updated]
      constructor
      · rintro ⟨next', e, member⟩
        split at e
        · cases e
          obtain ⟨source, member', output, step⟩ := (fits model target).mp member
          exact ⟨source, ⟨output, sample.stage, sample.lean⟩, member', step, rfl⟩
        · cases e
      · rintro ⟨source, report, member, step, e⟩
        cases e
        have admitted := (fits model target).mpr ⟨source, member, report.output, step⟩
        have full : nonemptyB next = true := (nonemptyB_iff next).mpr ⟨model, target, admitted⟩
        exact ⟨next, by simp [full], admitted⟩

/-- The slot an actual report occupies under an interface: its rich index, or
    the index of its stage and lean when the output is erased. -/
def slotOf (interface : Interface) (report : Report) : Result Usize :=
  match interface with
  | .Rich => delayed_evidence.report_index report
  | .Coarse => delayed_evidence.sample_index ⟨report.stage, report.lean⟩

/-- The interpreter's slot of an admitted report is a slot below 18 that the
    report occupies. -/
theorem slot_report_in {model : Model} {row : Triad} {u : Option Pull} {report : Report}
    {source target : AugmentedState} (step : Step model row u report source target)
    (interface : Interface) :
    ∃ slot, slotOf interface report = ok slot ∧ slot.val < 18 ∧
      ReportIn row interface slot.val report := by
  cases interface with
  | Rich =>
    obtain ⟨index, indexed, small, found⟩ :=
      (report_index_bijective row).1 report (step_in_alphabet step)
    rw [report_at_value] at found
    exact ⟨index, indexed, small, found⟩
  | Coarse =>
    obtain ⟨index, indexed, small, found⟩ := sample_index_bijective.1 ⟨report.stage, report.lean⟩
    rw [sample_at_value] at found
    exact ⟨index, indexed, by omega, found⟩

/-- A report occupies only the interpreter's own slot. -/
theorem slot_unique {row : Triad} {report : Report} (interface : Interface) (slot : Usize) (q : Nat) (slotted : slotOf interface report = ok slot)
    (inside : ReportIn row interface q report) : q = slot.val := by
  cases interface with
  | Rich =>
    have small : q < 18 := by
      by_contra large
      simp only [ReportIn, reportAtN] at inside
      split at inside <;> first | omega | cases inside
    let index : Usize := ⟨BitVec.ofNat _ q⟩
    have indexv : index.val = q := by
      simp only [index, UScalar.val]; rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
    have found : delayed_evidence.report_at row index = ok (some report) := by
      rw [report_at_value, indexv]; exact inside
    have := ((report_index_bijective row).2.1 index report found).2
    simp only [slotOf] at slotted
    rw [this] at slotted
    rw [← indexv, Result.ok.inj slotted]
  | Coarse =>
    have small : q < 6 := by
      by_contra large
      simp only [ReportIn, sampleAtN] at inside
      split at inside <;> first | omega | cases inside
    let index : Usize := ⟨BitVec.ofNat _ q⟩
    have indexv : index.val = q := by
      simp only [index, UScalar.val]; rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
    have found : delayed_evidence.sample_at index = ok (some ⟨report.stage, report.lean⟩) := by
      rw [sample_at_value, indexv]; exact inside
    have := sample_index_bijective.2.1 index _ found
    simp only [slotOf] at slotted
    rw [this] at slotted
    rw [← indexv, Result.ok.inj slotted]

/-! ## PT1: every node's belief is the exact belief of every history reaching it -/

/-- A visible history: the inputs applied and the slots observed. -/
abbrev History := List (Option Pull × Nat)

/-- The exact belief of a visible history from a start, by the checker's own
    successor; `none` once a report is impossible. -/
def along (ctx : Context) (start : Family) (history : History) : Option Family :=
  history.foldl (fun belief entry =>
    belief.bind (fun family => succ ctx.row ctx.interface family entry.1 entry.2)) (some start)

theorem along_snoc (ctx : Context) (start : Family) (history : History) (u : Option Pull)
    (q : Nat) :
    along ctx start (history ++ [(u, q)]) =
      (along ctx start history).bind (fun family => succ ctx.row ctx.interface family u q) := by
  simp [along, List.foldl_append]

/-- A concrete run of one fixed law realizing a visible history. -/
inductive Run (ctx : Context) (model : Model) : AugmentedState → History → AugmentedState → Prop
  | nil (state : AugmentedState) : Run ctx model state [] state
  | snoc {start state next : AugmentedState} {history : History} {u : Option Pull} {q : Nat}
      {report : Report} :
      Run ctx model start history state → Step model ctx.row u report state next →
      ReportIn ctx.row ctx.interface q report → Run ctx model start (history ++ [(u, q)]) next

theorem run_snoc_inv {ctx : Context} {model : Model} {start next : AugmentedState}
    {history : History} {u : Option Pull} {q : Nat}
    (run : Run ctx model start (history ++ [(u, q)]) next) :
    ∃ state report, Run ctx model start history state ∧ Step model ctx.row u report state next ∧
      ReportIn ctx.row ctx.interface q report := by
  generalize e : history ++ [(u, q)] = whole at run
  cases run with
  | nil => simp at e
  | snoc run' step inside =>
    obtain ⟨rfl, same⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨_, _, run', step, inside⟩

/-- The belief of a history is exact: it holds a law's state exactly when some
    admitted start of that law and some run of that law realize the history
    and end there; an impossible history admits no run. -/
theorem along_exact (ctx : Context) (start : Family) (model : Model) :
    ∀ history : History,
      (∀ family, along ctx start history = some family → ∀ target,
        Contains (part family model) target ↔
          ∃ origin, Contains (part start model) origin ∧ Run ctx model origin history target) ∧
      (along ctx start history = none → ∀ origin target,
        Contains (part start model) origin → ¬ Run ctx model origin history target) := by
  intro history
  induction history using List.reverseRecOn with
  | nil =>
    refine ⟨fun family e target => ?_, fun e => by simp [along] at e⟩
    simp only [along, List.foldl_nil, Option.some.injEq] at e
    subst e
    constructor
    · intro member; exact ⟨target, member, .nil target⟩
    · rintro ⟨origin, member, run⟩
      generalize e' : ([] : History) = whole at run
      cases run with
      | nil => exact member
      | snoc _ _ _ => simp at e'
  | append_singleton history entry ih =>
    obtain ⟨u, q⟩ := entry
    obtain ⟨present, absent⟩ := ih
    rw [along_snoc]
    refine ⟨fun family e target => ?_, fun e origin target member run => ?_⟩
    · cases before : along ctx start history with
      | none => rw [before] at e; cases e
      | some prior =>
      rw [before] at e
      simp only [Option.bind_some] at e
      constructor
      · intro member
        obtain ⟨source, report, member', step, inside⟩ :=
          (succ_exact ctx.row ctx.interface prior u q model target).mp ⟨family, e, member⟩
        obtain ⟨origin, start', run⟩ := ((present prior before) source).mp member'
        exact ⟨origin, start', .snoc run step inside⟩
      · rintro ⟨origin, start', run⟩
        obtain ⟨state, report, run', step, inside⟩ := run_snoc_inv run
        have member := ((present prior before) state).mpr ⟨origin, start', run'⟩
        obtain ⟨next, e', member''⟩ :=
          (succ_exact ctx.row ctx.interface prior u q model target).mpr
            ⟨state, report, member, step, inside⟩
        rw [e] at e'; cases e'; exact member''
    · obtain ⟨state, report, run', step, inside⟩ := run_snoc_inv run
      cases before : along ctx start history with
      | none => exact absent before origin state member run'
      | some prior =>
        rw [before] at e
        simp only [Option.bind_some] at e
        have member' := ((present prior before) state).mpr ⟨origin, member, run'⟩
        obtain ⟨next, e', _⟩ :=
          (succ_exact ctx.row ctx.interface prior u q model target).mpr
            ⟨state, report, member', step, inside⟩
        rw [e] at e'; cases e'

/-- A path of the certificate from the root: the inputs of the act nodes it
    passes and the slots it takes. -/
inductive Path (cert : delayed_evidence.Certificate) : Nat → History → Prop
  | root : Path cert 0 []
  | step {p q j : Nat} {history : History} :
      Path cert p history → Edge cert p q j →
      Path cert j (history ++ [((nodeAt cert p).input, q)])

theorem path_active {ctx : Context} {sharing : Sharing} {cert : delayed_evidence.Certificate}
    {annotations : Option (Array Family 64#usize)} {start : Family} {E : Nat → Family}
    {S : Nat → Bool} {H : Nat → Nat} (valid : Valid ctx sharing cert annotations start E S H)
    {k : Nat} {history : History} (path : Path cert k history) : k < cert.used.val := by
  induction path with
  | root => exact valid.positive
  | step _ edge ih =>
    obtain ⟨hq, _, ne, eq⟩ := edge
    rw [← eq]; exact valid.bounded _ ih _ hq ne

theorem edge_later {ctx : Context} {sharing : Sharing} {cert : delayed_evidence.Certificate}
    {annotations : Option (Array Family 64#usize)} {start : Family} {E : Nat → Family}
    {S : Nat → Bool} {H : Nat → Nat} (valid : Valid ctx sharing cert annotations start E S H)
    {p q j : Nat} (hp : p < cert.used.val) (edge : Edge cert p q j) : p < j := by
  obtain ⟨hq, _, ne, eq⟩ := edge
  rw [← eq]; exact node_later (valid.nodes p hp) q hq ne

theorem edge_succ {ctx : Context} {sharing : Sharing} {cert : delayed_evidence.Certificate}
    {annotations : Option (Array Family 64#usize)} {start : Family} {E : Nat → Family}
    {S : Nat → Bool} {H : Nat → Nat} (valid : Valid ctx sharing cert annotations start E S H)
    {p q j : Nat} (hp : p < cert.used.val) (edge : Edge cert p q j) :
    succ ctx.row ctx.interface (E p) (nodeAt cert p).input q = some (E j) := by
  obtain ⟨hq, kind, ne, eq⟩ := edge
  obtain ⟨_, _, rest⟩ := valid.nodes p hp
  rw [kind] at rest
  have := rest.1 q hq
  unfold SlotOK at this
  split at this
  · exact absurd this ne
  · rename_i f e; rw [e, ← eq, this.2.2.1]

/-- **PT1** (RQ18 §6). On acceptance every active node is reached by some
    root path; the belief the checker computed for it is the exact belief of
    every history reaching it (`along`, itself exact by `along_exact`); and in
    tree mode the history is unique. In DAG mode several histories may reach
    one node; the exact join makes their beliefs one. -/
theorem scratch_exact {ctx : Context} {sharing : Sharing} {cert : delayed_evidence.Certificate}
    {annotations : Option (Array Family 64#usize)} {start : Family} {E : Nat → Family}
    {S : Nat → Bool} {H : Nat → Nat} (valid : Valid ctx sharing cert annotations start E S H) :
    ∀ k < cert.used.val, (∃ history, Path cert k history) ∧
      (∀ history, Path cert k history → along ctx start history = some (E k)) ∧
      (sharing = .Tree → ∀ history history', Path cert k history → Path cert k history' →
        history = history') := by
  have exact : ∀ k history, Path cert k history → along ctx start history = some (E k) := by
    intro k history path
    induction path with
    | root => simp [along, valid.root]
    | step path' edge ih =>
      rw [along_snoc, ih, Option.bind_some, edge_succ valid (path_active valid path') edge]
  intro k hk
  refine ⟨?_, exact k, ?_⟩
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases valid.covered k hk with zero | ⟨p, q, lt, edge⟩
      · subst zero; exact ⟨[], .root⟩
      · obtain ⟨history, path⟩ := ih p lt (by omega)
        exact ⟨_, .step path edge⟩
  · intro isTree
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro history history' path path'
      cases path with
      | root =>
        cases path' with
        | root => rfl
        | step path'' edge =>
          have := edge_later valid (path_active valid path'') edge; omega
      | step path₁ edge₁ =>
        cases path' with
        | root =>
          have := edge_later valid (path_active valid path₁) edge₁; omega
        | step path₂ edge₂ =>
          obtain ⟨rfl, rfl⟩ := valid.single isTree _ _ _ _ _ (path_active valid path₁)
            (path_active valid path₂) edge₁ edge₂
          have lt := edge_later valid (path_active valid path₁) edge₁
          rw [ih _ lt (by omega) _ _ path₁ path₂]

/-! ## PT2: the computed height is a round bound and an attractor layer -/

/-- The goal set `G` (RQ18 §2.3): a nonempty belief with some claim the goal
    allows and the belief makes true. -/
def GoalSet (ctx : Context) (family : Family) : Prop :=
  nonemptyB family = true ∧ ∃ claim, allowedB ctx.goal claim = true ∧ holdsB claim family = true

/-- The attractor layers for the goal (RQ18 §2.4, S4): `W 0` the goal set;
    `W (n + 1)` adds every nonempty belief with an input some report of which
    is possible and every possible successor of which lies in `W n`. Every
    input is permitted here. -/
def W (ctx : Context) : Nat → Family → Prop
  | 0, family => GoalSet ctx family
  | n + 1, family => W ctx n family ∨
      (nonemptyB family = true ∧ ∃ u, (∃ q < 18, succ ctx.row ctx.interface family u q ≠ none) ∧
        ∀ q < 18, ∀ next, succ ctx.row ctx.interface family u q = some next → W ctx n next)

theorem W_mono (ctx : Context) {n m : Nat} (le : n ≤ m) {family : Family}
    (h : W ctx n family) : W ctx m family := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

/-- **PT2** (RQ18 §6). On acceptance a stop has height 0, an act one more
    than the greatest height of its children (`HeightEq`), every height is
    below the active count, and a node of height `h` has its belief in the
    attractor layer `W h`. No membership oracle is trusted. -/
theorem height_bound {ctx : Context} {sharing : Sharing} {cert : delayed_evidence.Certificate}
    {annotations : Option (Array Family 64#usize)} {start : Family} {E : Nat → Family}
    {S : Nat → Bool} {H : Nat → Nat} (valid : Valid ctx sharing cert annotations start E S H) :
    ∀ k < cert.used.val, HeightEq cert H k ∧ H k < cert.used.val ∧ W ctx (H k) (E k) := by
  intro k hk
  refine ⟨valid.heights k hk, (valid.heights k hk).1, ?_⟩
  induction hd : cert.used.val - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    obtain ⟨_, rest⟩ := valid.heights k hk
    obtain ⟨_, full, node⟩ := valid.nodes k hk
    revert rest node
    cases kind : (nodeAt cert k).kind
    · intro zero ⟨_, allowed, holds⟩
      rw [zero]; exact ⟨full, _, allowed, holds⟩
    · rintro ⟨below, which⟩ ⟨slots, possible⟩
      have positive : 0 < H k := by
        rcases which with one | ⟨q, _, _, eq⟩ <;> omega
      obtain ⟨m, hm⟩ : ∃ m, H k = m + 1 := ⟨H k - 1, by omega⟩
      rw [hm]
      refine Or.inr ⟨full, (nodeAt cert k).input, possible, fun q hq next e => ?_⟩
      have slot := slots q hq
      unfold SlotOK at slot
      rw [e] at slot
      obtain ⟨ne, later, exact, _⟩ := slot
      have child := valid.bounded k hk q hq ne
      have lower := below q hq ne
      rw [← exact]
      exact W_mono ctx (by omega) (ih _ (by omega) _ child rfl)

/-! ## PT3: the interpreter the certificate induces -/

/-- An admitted run of the law `model` under the policy the certificate
    induces: at an act node its input is applied, the state moves by an
    admitted round, and the interpreter moves to the child at the slot of the
    report it received (`slotOf`). The policy reads only the node and the
    report, never the law or the state. -/
inductive Follows (cert : delayed_evidence.Certificate) (ctx : Context) (model : Model) :
    Nat → AugmentedState → List Report → Nat → AugmentedState → Prop
  | stop (k : Nat) (state : AugmentedState) : Follows cert ctx model k state [] k state
  | step {k : Nat} {state next : AugmentedState} {report : Report} {slot : Usize}
      {rest : List Report} {last : Nat} {final : AugmentedState} :
      (nodeAt cert k).kind = .Act → Step model ctx.row (nodeAt cert k).input report state next →
      slotOf ctx.interface report = ok slot → childAt (nodeAt cert k) slot.val ≠ 255#u8 →
      Follows cert ctx model (childAt (nodeAt cert k) slot.val).val next rest last final →
      Follows cert ctx model k state (report :: rest) last final

theorem follows_snoc {cert : delayed_evidence.Certificate} {ctx : Context} {model : Model}
    {k : Nat} {state : AugmentedState} {reports : List Report} {last : Nat}
    {final : AugmentedState} (run : Follows cert ctx model k state reports last final)
    {next : AugmentedState} {report : Report} {slot : Usize}
    (kind : (nodeAt cert last).kind = .Act)
    (step : Step model ctx.row (nodeAt cert last).input report final next)
    (slotted : slotOf ctx.interface report = ok slot)
    (present : childAt (nodeAt cert last) slot.val ≠ 255#u8) :
    Follows cert ctx model k state (reports ++ [report])
      (childAt (nodeAt cert last) slot.val).val next := by
  induction run with
  | stop k state => exact .step kind step slotted present (.stop _ _)
  | step kind' step' slotted' present' _ ih => exact .step kind' step' slotted' present' (ih kind step present)

theorem claim_sound_value {claim : Claim} {family : Family} (holds : holdsB claim family = true)
    (model : Model) (state : AugmentedState) (member : Contains (part family model) state) :
    ClaimTrue claim model state :=
  claim_sound (by rw [holds_value, holds]) model state member

/-- The invariant of an admitted run: it stays on active nodes, the actual
    state stays in the reached node's belief, and each report costs one unit
    of height. -/
theorem follows_valid {ctx : Context} {sharing : Sharing} {cert : delayed_evidence.Certificate}
    {annotations : Option (Array Family 64#usize)} {start : Family} {E : Nat → Family}
    {S : Nat → Bool} {H : Nat → Nat} (valid : Valid ctx sharing cert annotations start E S H)
    {model : Model} {k : Nat} {state : AugmentedState} {reports : List Report} {last : Nat}
    {final : AugmentedState} (run : Follows cert ctx model k state reports last final)
    (hk : k < cert.used.val) (member : Contains (part (E k) model) state) :
    last < cert.used.val ∧ Contains (part (E last) model) final ∧
      reports.length + H last ≤ H k := by
  induction run with
  | stop => exact ⟨hk, member, by simp⟩
  | @step k state next report slot rest last final kind step slotted present _ ih =>
    obtain ⟨_, _, node⟩ := valid.nodes k hk
    rw [kind] at node
    obtain ⟨slot', slotted', small, inside⟩ := slot_report_in step ctx.interface
    rw [slotted] at slotted'; cases slotted'
    obtain ⟨family, e, member'⟩ :=
      (succ_exact ctx.row ctx.interface (E k) (nodeAt cert k).input slot.val model next).mpr
        ⟨state, report, member, step, inside⟩
    have slotOK := node.1 slot.val small
    unfold SlotOK at slotOK
    rw [e] at slotOK
    obtain ⟨_, _, exact, _⟩ := slotOK
    have child := valid.bounded k hk _ small present
    obtain ⟨hl, ml, cost⟩ := ih child (by rw [exact]; exact member')
    have lower := ((valid.heights k hk).2)
    rw [kind] at lower
    have := lower.1 _ small present
    exact ⟨hl, ml, by simp only [List.length_cons]; omega⟩

/-- **PT3, the slice theorem** (RQ18 §6, for the interpreter that runs). One
    certificate, one context and one start, fixed before the law, the state
    and the run. If `check_positive` accepts with computed height `h`, then
    for every law, every state its component of the start admits, and every
    admitted run under the induced interpreter (`Follows`): the run has used
    at most `h` reports and stands on an active node whose belief admits the
    actual state; at a stop the claim is allowed by the goal and true of the
    actual law and state; at an act fewer than `h` reports were used and
    every admitted next round has its child, so the run continues inside the
    certificate. Every admitted run therefore stops within `h` rounds with a
    true terminal claim the goal allows. The existential policy is this
    interpreter. -/
theorem check_positive_sound (cert : delayed_evidence.Certificate) (ctx : Context)
    (sharing : Sharing) (start : Family) (h : U8)
    (accepted : delayed_evidence.check_positive cert ctx sharing start = ok (.Accepted h))
    (model : Model) (origin : AugmentedState) (admitted : Contains (part start model) origin)
    (reports : List Report) (last : Nat) (final : AugmentedState)
    (run : Follows cert ctx model 0 origin reports last final) :
    reports.length ≤ h.val ∧ last < cert.used.val ∧
      ((nodeAt cert last).kind = .Stop →
        allowedB ctx.goal (nodeAt cert last).claim = true ∧
          ClaimTrue (nodeAt cert last).claim model final) ∧
      ((nodeAt cert last).kind = .Act → reports.length < h.val ∧
        ∀ report next, Step model ctx.row (nodeAt cert last).input report final next →
          ∃ slot, slotOf ctx.interface report = ok slot ∧
            childAt (nodeAt cert last) slot.val ≠ 255#u8 ∧
            Follows cert ctx model 0 origin (reports ++ [report])
              (childAt (nodeAt cert last) slot.val).val next) := by
  obtain ⟨E, S, H, valid, top⟩ := check_post cert none ctx sharing start h accepted
  obtain ⟨hl, member, cost⟩ := follows_valid valid run valid.positive (by rw [valid.root]; exact admitted)
  obtain ⟨_, _, node⟩ := valid.nodes last hl
  have heights := (valid.heights last hl).2
  refine ⟨by omega, hl, fun stop => ?_, fun act => ?_⟩
  · rw [stop] at node
    exact ⟨node.2.1, claim_sound_value node.2.2 model final member⟩
  · rw [act] at node heights
    have positive : 0 < H last := by rcases heights.2 with one | ⟨q, _, _, eq⟩ <;> omega
    refine ⟨by omega, fun report next step => ?_⟩
    obtain ⟨slot, slotted, small, inside⟩ := slot_report_in step ctx.interface
    obtain ⟨family, e, _⟩ :=
      (succ_exact ctx.row ctx.interface (E last) (nodeAt cert last).input slot.val model next).mpr
        ⟨final, report, member, step, inside⟩
    have slotOK := node.1 slot.val small
    unfold SlotOK at slotOK
    rw [e] at slotOK
    exact ⟨slot, slotted, slotOK.1, follows_snoc run act step slotted slotOK.1⟩

/-- The annotated entry is the same checker with every annotation compared;
    its acceptance is sound in the same sense, and every annotation is the
    computed exact belief. -/
theorem check_annotated_exact (cert : delayed_evidence.Certificate)
    (table : Array Family 64#usize) (ctx : Context) (sharing : Sharing) (start : Family) (h : U8)
    (accepted : delayed_evidence.check_annotated cert table ctx sharing start = ok (.Accepted h)) :
    ∃ E S H, Valid ctx sharing cert (some table) start E S H ∧ H 0 = h.val ∧
      ∀ k < cert.used.val, table.val.getD k zeroFamily = E k := by
  obtain ⟨E, S, H, valid, top⟩ := check_post cert (some table) ctx sharing start h accepted
  exact ⟨E, S, H, valid, top, valid.annotated table rfl⟩

/-- **Goal binding** (RQ18 §5, first obligation). The goal is the caller's: an
    accepted certificate has every stop claim allowed by it. -/
theorem goal_binding (cert : delayed_evidence.Certificate) (ctx : Context) (sharing : Sharing)
    (start : Family) (h : U8)
    (accepted : delayed_evidence.check_positive cert ctx sharing start = ok (.Accepted h)) :
    ∀ k < cert.used.val, (nodeAt cert k).kind = .Stop →
      allowedB ctx.goal (nodeAt cert k).claim = true := by
  obtain ⟨E, S, H, valid, _⟩ := check_post cert none ctx sharing start h accepted
  intro k hk stop
  obtain ⟨_, _, node⟩ := valid.nodes k hk
  rw [stop] at node
  exact node.2.1

/-- An accepted certificate has a stop: its last active node has no later
    child to take. -/
theorem accepted_has_stop {ctx : Context} {sharing : Sharing} {cert : delayed_evidence.Certificate}
    {annotations : Option (Array Family 64#usize)} {start : Family} {E : Nat → Family}
    {S : Nat → Bool} {H : Nat → Nat} (valid : Valid ctx sharing cert annotations start E S H) :
    (nodeAt cert (cert.used.val - 1)).kind = .Stop := by
  have hk : cert.used.val - 1 < cert.used.val := by have := valid.positive; omega
  obtain ⟨_, _, node⟩ := valid.nodes _ hk
  revert node
  cases kind : (nodeAt cert (cert.used.val - 1)).kind
  · intro _; rfl
  · rintro ⟨slots, q, hq, possible⟩
    have slot := slots q hq
    unfold SlotOK at slot
    split at slot
    · contradiction
    · have := valid.bounded _ hk q hq slot.1; omega

/-- Goal binding as a rejection: a certificate whose stops all claim a
    current lean is never accepted for a regime goal, whatever its shape. -/
theorem lean_certificate_not_regime (cert : delayed_evidence.Certificate) (row : Triad)
    (interface : Interface) (sharing : Sharing) (start : Family) (h : U8)
    (leans : ∀ k < cert.used.val, (nodeAt cert k).kind = .Stop →
      ∃ lean, (nodeAt cert k).claim = .Current lean) :
    delayed_evidence.check_positive cert ⟨row, interface, .IdentifyRegime⟩ sharing start ≠
      ok (.Accepted h) := by
  intro accepted
  obtain ⟨E, S, H, valid, _⟩ := check_post cert none _ sharing start h accepted
  have hk : cert.used.val - 1 < cert.used.val := by have := valid.positive; omega
  have stop := accepted_has_stop valid
  have allowed := goal_binding cert _ sharing start h accepted _ hk stop
  obtain ⟨lean, e⟩ := leans _ hk stop
  rw [e] at allowed
  simp [allowedB] at allowed

/-! ## The complete terminal test -/

private theorem holds_regime (model : Model) (family : Family) :
    holdsB (.Regime model) family = true ↔ identifyV family = .Named model := by
  have := (claim_holds_exact (.Regime model) family).2
  rw [holds_value, Result.ok.injEq, identify_ok] at this
  simpa using this

private theorem holds_current (lean : State) (family : Family) :
    holdsB (.Current lean) family = true ↔ currentV family = some lean := by
  have := (claim_holds_exact (.Current lean) family).2
  rw [holds_value, Result.ok.injEq, current_value'] at this
  simpa using this

/-- `reached` is the whole terminal set: it returns a claim exactly when the
    goal allows that claim and the family makes it true, and returns nothing
    exactly when no claim the goal allows is true. -/
theorem reached_exact (goal : Goal) (family : Family) :
    (∀ claim, reachedB goal family = some claim ↔
      allowedB goal claim = true ∧ holdsB claim family = true) ∧
    (reachedB goal family = none ↔
      ∀ claim, ¬ (allowedB goal claim = true ∧ holdsB claim family = true)) := by
  have some_iff : ∀ claim, reachedB goal family = some claim ↔
      allowedB goal claim = true ∧ holdsB claim family = true := by
    intro claim
    constructor
    · intro e
      unfold reachedB at e
      split at e <;> (try split at e) <;> (try split at e) <;>
        simp only [Option.some.injEq, reduceCtorEq] at e <;> subst e <;>
        (rename_i h; simp only [Bool.and_eq_true] at h; exact h)
    · rintro ⟨allowed, holds⟩
      cases claim with
      | Regime model =>
        have named := (holds_regime model family).mp holds
        cases goal <;> simp_all [reachedB, allowedB]
      | Current lean =>
        have current := (holds_current lean family).mp holds
        cases goal <;> simp_all [reachedB, allowedB]
  refine ⟨some_iff, ?_⟩
  constructor
  · intro e claim both; rw [(some_iff claim).mpr both] at e; cases e
  · intro none'
    cases e : reachedB goal family with
    | none => rfl
    | some claim => exact absurd ((some_iff claim).mp e) (none' claim)

theorem reached_goal_set {ctx : Context} {family : Family} (full : nonemptyB family = true) :
    reachedB ctx.goal family = none ↔ ¬ GoalSet ctx family := by
  rw [(reached_exact ctx.goal family).2]
  constructor
  · rintro none' ⟨_, claim, both⟩; exact none' claim both
  · intro outside claim both; exact outside ⟨full, claim, both⟩

/-! ## The trap checker -/

def blankTrapRow : TrapRow := ⟨zeroFamily, ⟨[(0#u8, 0#u8), (0#u8, 0#u8), (0#u8, 0#u8)], by simp⟩⟩

/-- The belief of a trap row; past the table, the empty family. -/
def trapRowAt (trap : Trap) (r : Nat) : Family := (trap.rows.val.getD r blankTrapRow).family

/-- What one accepted row establishes: nonempty, no claim the goal allows is
    true, and under each input a recorded possible report leading to a row. -/
def RowOK (ctx : Context) (trap : Trap) (r : Nat) : Prop :=
  nonemptyB (trapRowAt trap r) = true ∧ reachedB ctx.goal (trapRowAt trap r) = none ∧
  ∀ u : Option Pull, ∃ q d, q < 18 ∧ d < trap.used.val ∧
    succ ctx.row ctx.interface (trapRowAt trap r) u q = some (trapRowAt trap d)

theorem width_le (interface : Interface) :
    ∃ w, delayed_evidence.width interface = ok w ∧ w.val ≤ 18 := by
  cases interface
  · exact ⟨18#u8, rfl, by simp⟩
  · exact ⟨6#u8, rfl, by simp⟩

theorem trap_cell_post (trap : Trap) (ctx : Context) (cap : trap.used.val ≤ 64) (index : U8)
    (family : Family) (u : Option Pull) (cell : U8 × U8) (position : U8)
    (h : delayed_evidence.trap_cell trap ctx index family u cell position = ok none) :
    cell.1.val < 18 ∧ cell.2.val < trap.used.val ∧
      succ ctx.row ctx.interface family u cell.1.val = some (trapRowAt trap cell.2.val) := by
  rw [trap_cell_value] at h
  unfold trapCellF at h
  simp only [delayed_evidence.permitted, bind_tc_ok, ↓reduceIte] at h
  obtain ⟨report, destination⟩ := cell
  obtain ⟨w, hw, small⟩ := width_le ctx.interface
  simp only [hw, bind_tc_ok] at h
  by_cases big : report >= w
  · simp [big] at h
  by_cases far : destination >= trap.used
  · simp [big, far] at h
  simp only [big, far, ↓reduceIte] at h
  rw [u8_ge] at big far
  cases e : succ ctx.row ctx.interface family u report.val with
  | none => rw [e] at h; simp at h
  | some next =>
    rw [e] at h
    have inside : destination.val < 64 := by omega
    simp only [getF_of_lt (a := trap.rows) (k := destination.val) (by rw [len64]; exact inside)
      blankTrapRow, bind_tc_ok] at h
    by_cases same : next = (trap.rows.val.getD destination.val blankTrapRow).family
    · exact ⟨show report.val < 18 by omega, show destination.val < trap.used.val by omega,
        by rw [same]; rfl⟩
    · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
        reduceCtorEq] at h

theorem trap_cell_rejects (trap : Trap) (ctx : Context) (index : U8) (family : Family)
    (u : Option Pull) (cell : U8 × U8) (position : U8) (v : TrapVerdict)
    (h : delayed_evidence.trap_cell trap ctx index family u cell position = ok (some v)) :
    v ≠ .Accepted := by
  rw [trap_cell_value] at h
  unfold trapCellF at h
  intro e; subst e
  repeat' (first
    | (simp only [Result.ok.injEq, Option.some.injEq, reduceCtorEq] at h; done)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok.mp h)
    | split at h)

theorem trap_rows_post (trap : Trap) (ctx : Context) (cap : trap.used.val ≤ 64) :
    ∀ n (index : U8), index.val + n = 256 →
      delayed_evidence.trap_rows trap ctx index = ok .Accepted →
      ∀ r, index.val ≤ r → r < trap.used.val → RowOK ctx trap r := by
  intro n
  induction n with
  | zero => intro index sum; have := u8_bound index; omega
  | succ n ih =>
    intro index sum h r l u
    rw [trap_rows_unfold] at h; unfold trapRowsB at h
    by_cases done' : index >= trap.used
    · rw [u8_ge] at done'; omega
    simp only [done', ↓reduceIte] at h
    rw [u8_ge] at done'
    simp only [getF_of_lt (a := trap.rows) (k := index.val) (by rw [len64]; omega)
      blankTrapRow, bind_tc_ok] at h
    generalize hrow : trap.rows.val.getD index.val blankTrapRow = row at h
    have rowFam : row.family = trapRowAt trap index.val := by rw [← hrow]; rfl
    by_cases full : nonemptyB row.family = true
    swap
    · simp only [full, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
    simp only [full, ↓reduceIte] at h
    cases reach : reachedB ctx.goal row.family with
    | some _ => rw [reach] at h; simp at h
    | none =>
    rw [reach] at h
    simp only [getF_of_lt (a := row.cells) (k := 0) (by rw [show row.cells.val.length = 3 by simp]; omega)
      (0#u8, 0#u8), getF_of_lt (a := row.cells) (k := 1)
      (by rw [show row.cells.val.length = 3 by simp]; omega) (0#u8, 0#u8),
      getF_of_lt (a := row.cells) (k := 2) (by rw [show row.cells.val.length = 3 by simp]; omega)
      (0#u8, 0#u8), bind_tc_ok] at h
    obtain ⟨o1, c1, h⟩ := bind_eq_ok.mp h
    cases o1 with
    | some v => simp only [Result.ok.injEq] at h; exact absurd h (trap_cell_rejects _ _ _ _ _ _ _ _ c1)
    | none =>
    simp only at h
    obtain ⟨o2, c2, h⟩ := bind_eq_ok.mp h
    cases o2 with
    | some v => simp only [Result.ok.injEq] at h; exact absurd h (trap_cell_rejects _ _ _ _ _ _ _ _ c2)
    | none =>
    simp only at h
    obtain ⟨o3, c3, h⟩ := bind_eq_ok.mp h
    cases o3 with
    | some v => simp only [Result.ok.injEq] at h; exact absurd h (trap_cell_rejects _ _ _ _ _ _ _ _ c3)
    | none =>
    simp only at h
    obtain ⟨i1, added, h⟩ := bind_eq_ok.mp h
    by_cases at_index : r = index.val
    · subst at_index
      refine ⟨by rw [← rowFam]; exact full, by rw [← rowFam]; exact reach, fun u => ?_⟩
      rcases u with _ | (_ | _)
      · obtain ⟨a, b, c⟩ := trap_cell_post trap ctx cap index row.family _ _ _ c1
        exact ⟨_, _, a, b, by rw [← rowFam]; exact c⟩
      · obtain ⟨a, b, c⟩ := trap_cell_post trap ctx cap index row.family _ _ _ c2
        exact ⟨_, _, a, b, by rw [← rowFam]; exact c⟩
      · obtain ⟨a, b, c⟩ := trap_cell_post trap ctx cap index row.family _ _ _ c3
        exact ⟨_, _, a, b, by rw [← rowFam]; exact c⟩
    · exact ih i1 (by rw [add_one_val added]; omega) h r (by rw [add_one_val added]; omega) u

/-- What an accepted trap establishes: its rows are in range, the first is
    the start, and every row is `RowOK`. -/
theorem trap_post (trap : Trap) (ctx : Context) (start : Family)
    (accepted : delayed_evidence.check_trap trap ctx start = ok .Accepted) :
    0 < trap.used.val ∧ trap.used.val ≤ 64 ∧ trapRowAt trap 0 = start ∧
      ∀ r < trap.used.val, RowOK ctx trap r := by
  rw [check_trap_unfold] at accepted; unfold checkTrapB at accepted
  by_cases zero : trap.used = 0#u8
  · simp [zero] at accepted
  by_cases large : trap.used > 64#u8
  · simp [zero, large] at accepted
  simp only [zero, large, ↓reduceIte] at accepted
  have positive : 0 < trap.used.val := by rw [u8_eq] at zero; simp at zero; omega
  have cap : trap.used.val ≤ 64 := by rw [u8_gt] at large; simpa using large
  simp only [getF_of_lt (a := trap.rows) (k := 0) (by rw [len64]; omega) blankTrapRow,
    bind_tc_ok] at accepted
  by_cases same : (trap.rows.val.getD 0 blankTrapRow).family = start
  · simp only [same, decide_true, ↓reduceIte] at accepted
    exact ⟨positive, cap, same, fun r hr =>
      trap_rows_post trap ctx cap 256 0#u8 (by simp) accepted r (by simp) hr⟩
  · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
      reduceCtorEq] at accepted

/-- **N1** (RQ18 §6). An accepted trap is disjoint from every attractor
    layer; in particular its start is outside `W n` for every `n`. -/
theorem trap_disjoint (trap : Trap) (ctx : Context) (start : Family)
    (accepted : delayed_evidence.check_trap trap ctx start = ok .Accepted) :
    ∀ n, ∀ r < trap.used.val, ¬ W ctx n (trapRowAt trap r) := by
  obtain ⟨_, _, _, rows⟩ := trap_post trap ctx start accepted
  intro n
  induction n with
  | zero =>
    intro r hr inside
    obtain ⟨full, reach, _⟩ := rows r hr
    exact (reached_goal_set full).mp reach inside
  | succ n ih =>
    intro r hr inside
    rcases inside with lower | ⟨_, u, _, all⟩
    · exact ih r hr lower
    · obtain ⟨_, _, cells⟩ := rows r hr
      obtain ⟨q, d, hq, hd, e⟩ := cells u
      exact ih d hd (all q hq _ e)

/-! ## N2: bounded negative soundness -/

/-- A controller's decision on a visible history: stop with a claim, or apply
    an input. -/
inductive Decision
  | stop (claim : Claim)
  | act (u : Option Pull)

/-- A causal policy reads only the visible history, never the law or the
    state. -/
abbrev Policy := History → Decision

/-- A compatible execution of one fixed law under a policy: every round
    applies the policy's input on the history so far, moves the state by an
    admitted round, and appends the observed slot. -/
inductive Exec (ctx : Context) (policy : Policy) (model : Model) :
    AugmentedState → History → AugmentedState → Prop
  | nil (state : AugmentedState) : Exec ctx policy model state [] state
  | snoc {origin state next : AugmentedState} {history : History} {u : Option Pull} {q : Nat}
      {report : Report} :
      Exec ctx policy model origin history state → policy history = .act u →
      Step model ctx.row u report state next → ReportIn ctx.row ctx.interface q report →
      Exec ctx policy model origin (history ++ [(u, q)]) next

private def Consistent (policy : Policy) (history : History) : Prop :=
  ∀ i (hi : i < history.length), policy (history.take i) = .act (history[i]'hi).1

private theorem consistent_snoc {policy : Policy} {history : History} {u : Option Pull} {q : Nat}
    (h : Consistent policy (history ++ [(u, q)])) :
    Consistent policy history ∧ policy history = .act u := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h i (by simp; omega)
    rw [List.take_append_of_le_length (by omega)] at this
    simpa [List.getElem_append_left hi] using this
  · have := h history.length (by simp)
    simpa using this

private theorem run_exec {ctx : Context} {policy : Policy} {model : Model}
    {origin state : AugmentedState} {history : History} (run : Run ctx model origin history state)
    (consistent : Consistent policy history) : Exec ctx policy model origin history state := by
  induction run with
  | nil => exact .nil _
  | snoc run' step inside ih =>
    obtain ⟨before, chosen⟩ := consistent_snoc consistent
    exact .snoc (ih before) chosen step inside

private theorem trap_histories (trap : Trap) (ctx : Context) (start : Family)
    (accepted : delayed_evidence.check_trap trap ctx start = ok .Accepted) (policy : Policy) :
    ∀ n, ∃ history : History, history.length ≤ n ∧ Consistent policy history ∧
      (∀ k ≤ history.length, ∃ r < trap.used.val,
        along ctx start (history.take k) = some (trapRowAt trap r)) ∧
      (history.length = n ∨ ∃ claim, policy history = .stop claim) := by
  obtain ⟨positive, _, root, rows⟩ := trap_post trap ctx start accepted
  intro n
  induction n with
  | zero =>
    refine ⟨[], le_refl _, fun i hi => by simp at hi, fun k hk => ?_, Or.inl rfl⟩
    exact ⟨0, positive, by simp [along, root]⟩
  | succ n ih =>
    obtain ⟨history, short, consistent, prefixes, ended⟩ := ih
    have keep : (∃ claim, policy history = .stop claim) → ∃ history' : History,
        history'.length ≤ n + 1 ∧ Consistent policy history' ∧
        (∀ k ≤ history'.length, ∃ r < trap.used.val,
          along ctx start (history'.take k) = some (trapRowAt trap r)) ∧
        (history'.length = n + 1 ∨ ∃ claim, policy history' = .stop claim) :=
      fun stopped => ⟨history, by omega, consistent, prefixes, Or.inr stopped⟩
    rcases ended with exact | stopped
    swap
    · exact keep stopped
    cases chosen : policy history with
    | stop claim => exact keep ⟨claim, chosen⟩
    | act u =>
      obtain ⟨r, hr, here⟩ := prefixes history.length (le_refl _)
      rw [List.take_length] at here
      obtain ⟨_, _, cells⟩ := rows r hr
      obtain ⟨q, d, _, hd, e⟩ := cells u
      refine ⟨history ++ [(u, q)], by simp; omega, fun i hi => ?_, fun k hk => ?_, Or.inl ?_⟩
      · by_cases last : i = history.length
        · subst last; simpa using chosen
        · have small : i < history.length := by simp at hi; omega
          have := consistent i small
          rw [List.take_append_of_le_length (by omega)]
          simpa [List.getElem_append_left small] using this
      · by_cases last : k = history.length + 1
        · subst last
          refine ⟨d, hd, ?_⟩
          rw [show history.length + 1 = (history ++ [(u, q)]).length by simp, List.take_length,
            along_snoc, here, Option.bind_some, e]
        · have small : k ≤ history.length := by simp at hk; omega
          rw [List.take_append_of_le_length small]
          exact prefixes k small
      · simp; omega

/-- **N2** (RQ18 §6, bounded negative soundness). If a trap is accepted for a
    start, then for every horizon `n` and every causal policy there are a law,
    a start state the law's component admits, and an execution of that law
    compatible with the policy that has at most `n` rounds, visits only
    beliefs outside the goal set, and either completes `n` rounds or ends
    where the policy stops with a claim the reached exact belief does not
    establish. The law may depend on the policy and the horizon; it never
    changes within the execution.

    N3, the unbounded claim that no single policy makes every admitted run
    stop validly, follows from `trap_disjoint` together with RQ14's exact
    fixed-point criterion (a sure finitely terminating experiment exists
    exactly when the start lies in some `W n`), whose proof keeps a
    compactness step; no Lean file holds that criterion, and N3 is not
    claimed here. For the full family and the regime goal a direct counterrun
    exists independently: Disturbed emulates both other laws, so no reachable
    family names Frozen or Assimilation
    (`RegimeFamily.never_named_frozen_or_assimilation`); it is not restated
    as a separate theorem here. -/
theorem trap_bounded_sound (trap : Trap) (ctx : Context) (start : Family)
    (accepted : delayed_evidence.check_trap trap ctx start = ok .Accepted) (n : Nat)
    (policy : Policy) :
    ∃ model origin history state, Contains (part start model) origin ∧
      Exec ctx policy model origin history state ∧ history.length ≤ n ∧
      (∀ k ≤ history.length, ∃ family, along ctx start (history.take k) = some family ∧
        ¬ GoalSet ctx family) ∧
      (history.length = n ∨ ∃ claim family, policy history = .stop claim ∧
        along ctx start history = some family ∧
        ¬ (allowedB ctx.goal claim = true ∧ holdsB claim family = true)) := by
  obtain ⟨_, _, _, rows⟩ := trap_post trap ctx start accepted
  obtain ⟨history, short, consistent, prefixes, ended⟩ :=
    trap_histories trap ctx start accepted policy n
  have outside : ∀ r < trap.used.val, ¬ GoalSet ctx (trapRowAt trap r) := by
    intro r hr
    obtain ⟨full, reach, _⟩ := rows r hr
    exact (reached_goal_set full).mp reach
  obtain ⟨r, hr, here⟩ := prefixes history.length (le_refl _)
  rw [List.take_length] at here
  obtain ⟨full, _, _⟩ := rows r hr
  obtain ⟨model, state, member⟩ := (nonemptyB_iff _).mp full
  obtain ⟨origin, admitted, run⟩ :=
    ((along_exact ctx start model history).1 _ here state).mp member
  refine ⟨model, origin, history, state, admitted, run_exec run consistent, short,
    fun k hk => ?_, ?_⟩
  · obtain ⟨r', hr', e⟩ := prefixes k hk
    exact ⟨_, e, outside r' hr'⟩
  · rcases ended with exact | ⟨claim, stopped⟩
    · exact Or.inl exact
    · exact Or.inr ⟨claim, _, stopped, here, fun both => outside r hr ⟨full, claim, both⟩⟩

/-! ## The five statuses -/

/-- An accepted positive certificate and an accepted trap never share a
    start: the certificate puts it in `W h`, the trap outside every layer.
    `Standing.Conflict` therefore arises only from a caller's inconsistent
    evidence. -/
theorem no_conflict (cert : delayed_evidence.Certificate) (trap : Trap) (ctx : Context)
    (sharing : Sharing) (start : Family) (h : U8)
    (positive : delayed_evidence.check_positive cert ctx sharing start = ok (.Accepted h))
    (trapped : delayed_evidence.check_trap trap ctx start = ok .Accepted) : False := by
  obtain ⟨E, S, H, valid, _⟩ := check_post cert none ctx sharing start h positive
  obtain ⟨used, _, root, _⟩ := trap_post trap ctx start trapped
  have inside := (height_bound valid 0 valid.positive).2.2
  rw [valid.root] at inside
  exact trap_disjoint trap ctx start trapped (H 0) 0 used (by rw [root]; exact inside)

/-- **The status layer** (RQ18 §11), exactly: an empty belief is
    inconsistent whatever evidence is supplied; a belief the goal already
    accepts is named (a regime) or settled (a lean) at height 0; otherwise an
    accepted positive height alone gives winning-unresolved, an accepted trap
    alone trapped, both a conflict, neither budget-stopped. -/
theorem standing_exact (ctx : Context) (family : Family) (positive : Option U8) (trapped : Bool) :
    (delayed_evidence.standing ctx family positive trapped = ok .Inconsistent ↔
      ¬ FamilyNonempty family) ∧
    (∀ model, delayed_evidence.standing ctx family positive trapped = ok (.Named model) ↔
      FamilyNonempty family ∧ reachedB ctx.goal family = some (.Regime model)) ∧
    (∀ lean, delayed_evidence.standing ctx family positive trapped = ok (.Settled lean) ↔
      FamilyNonempty family ∧ reachedB ctx.goal family = some (.Current lean)) ∧
    (∀ height, delayed_evidence.standing ctx family positive trapped =
        ok (.WinningUnresolved height) ↔
      FamilyNonempty family ∧ ¬ GoalSet ctx family ∧ positive = some height ∧ trapped = false) ∧
    (delayed_evidence.standing ctx family positive trapped = ok .Trapped ↔
      FamilyNonempty family ∧ ¬ GoalSet ctx family ∧ positive = none ∧ trapped = true) ∧
    (delayed_evidence.standing ctx family positive trapped = ok .BudgetStopped ↔
      FamilyNonempty family ∧ ¬ GoalSet ctx family ∧ positive = none ∧ trapped = false) ∧
    (delayed_evidence.standing ctx family positive trapped = ok .Conflict ↔
      FamilyNonempty family ∧ ¬ GoalSet ctx family ∧ positive.isSome ∧ trapped = true) := by
  simp only [delayed_evidence.standing, nonempty_value, reached_value, bind_tc_ok]
  by_cases full : nonemptyB family = true
  · have full' := (nonemptyB_iff family).mp full
    have open_iff := reached_goal_set (ctx := ctx) full
    simp only [full, ↓reduceIte, full', not_true_eq_false, true_and]
    cases reach : reachedB ctx.goal family with
    | none =>
      have outside := open_iff.mp reach
      simp only [outside, not_false_eq_true, true_and]
      cases positive <;> cases trapped <;> simp
    | some claim =>
      have inside : GoalSet ctx family := by
        by_contra outside; rw [← open_iff] at outside; rw [reach] at outside; cases outside
      simp only [inside, not_true_eq_false, false_and, iff_false]
      cases claim <;> simp
  · have empty : ¬ FamilyNonempty family := by rw [← nonemptyB_iff]; exact full
    simp only [full, Bool.false_eq_true, ↓reduceIte, empty, not_false_eq_true, false_and]
    simp

/-! ## Evaluation of the tracked fixtures

The fixtures are evaluated by the kernel on the fuel-indexed iterates
(`decide +kernel`, no `native_decide`); `positive_of_N`, `annotated_of_N` and
`check_trap_of_N` transfer each verdict to the extracted checker. -/

open Ethos.Verification.CertificateBundle

/-- The restricted pair start: the mean startup sample, the Disturbed
    component empty (RQ14 §9.1). -/
def pairStart : Family := family 56 56 0

/-- The full-family start: the mean startup sample in every component. -/
def fullStart : Family := family 56 56 56

theorem pair_start_exact (model : Model) (state : AugmentedState) :
    Contains (part pairStart model) state ↔ model ≠ .Disturbed ∧ state.old = .«Μέσον» := by
  obtain ⟨old, current⟩ := state
  cases model <;> cases old <;> cases current <;> (simp only [Contains]; decide)

def regimeContext (row : Triad) (interface : Interface) : Context := ⟨row, interface, .IdentifyRegime⟩

/-- The tracked RQ14 trees, stripped of their beliefs (T0), are accepted for
    the pair start at computed height 3 on every triad row. -/
theorem bundle_rich_accepted (row : Triad) :
    delayed_evidence.check_positive richCertificate (regimeContext row .Rich) .Tree pairStart =
      ok (.Accepted 3#u8) := by
  cases row <;> exact positive_of_N (by decide +kernel)

theorem bundle_coarse_accepted (row : Triad) :
    delayed_evidence.check_positive coarseCertificate (regimeContext row .Coarse) .Tree pairStart =
      ok (.Accepted 3#u8) := by
  cases row <;> exact positive_of_N (by decide +kernel)

/-- With their beliefs as a T+ table the same trees are accepted, every
    annotation being the computed belief. -/
theorem bundle_annotated_accepted :
    delayed_evidence.check_annotated richCertificate richAnnotations
        (regimeContext .«Ἀλήθεια» .Rich) .Tree pairStart = ok (.Accepted 3#u8) ∧
    delayed_evidence.check_annotated coarseCertificate coarseAnnotations
        (regimeContext .«Ἀλήθεια» .Coarse) .Tree pairStart = ok (.Accepted 3#u8) :=
  ⟨annotated_of_N (by decide +kernel), annotated_of_N (by decide +kernel)⟩

/-- RQ18's two 15-node exact-belief DAGs are accepted in DAG mode at height 3
    on every triad row. -/
theorem dag_rich_accepted (row : Triad) :
    delayed_evidence.check_positive richDag (regimeContext row .Rich) .Dag pairStart =
      ok (.Accepted 3#u8) := by
  cases row <;> exact positive_of_N (by decide +kernel)

theorem dag_coarse_accepted (row : Triad) :
    delayed_evidence.check_positive coarseDag (regimeContext row .Coarse) .Dag pairStart =
      ok (.Accepted 3#u8) := by
  cases row <;> exact positive_of_N (by decide +kernel)

/-- RQ18's full-family traps are accepted for the full start on every triad
    row. -/
theorem trap_rich_accepted (row : Triad) :
    delayed_evidence.check_trap richTrap (regimeContext row .Rich) fullStart = ok .Accepted := by
  cases row <;> exact check_trap_of_N _ _ _ _ (by decide +kernel)

theorem trap_coarse_accepted (row : Triad) :
    delayed_evidence.check_trap coarseTrap (regimeContext row .Coarse) fullStart =
      ok .Accepted := by
  cases row <;> exact check_trap_of_N _ _ _ _ (by decide +kernel)

/-- The reviewer's shared chain: 63 zero-pull nodes, each listing the next at
    the two reports that keep the Frozen singleton (rich slots 7 and 10), then
    a Frozen stop. Its unfolding has `2^63` leaves. -/
def chainLink (next : Nat) : Node :=
  act none (Array.make 18#usize ((List.replicate 7 255#u8) ++ [⟨BitVec.ofNat 8 next⟩] ++
    [255#u8, 255#u8] ++ [⟨BitVec.ofNat 8 next⟩] ++ List.replicate 7 255#u8) (by simp))

def chainNodes : List Node :=
  (List.range 63).map (fun i => chainLink (i + 1)) ++ [stop .Frozen noChildren]

def sharedChain : delayed_evidence.Certificate := certificate chainNodes (by simp [chainNodes])

/-- In DAG mode the chain is one linear check at height 63; in tree mode it is
    rejected for its second parent. -/
theorem shared_chain_verdicts :
    delayed_evidence.check_positive sharedChain (regimeContext .«Ἀλήθεια» .Rich) .Dag
        (family 16 0 0) = ok (.Accepted 63#u8) ∧
    delayed_evidence.check_positive sharedChain (regimeContext .«Ἀλήθεια» .Rich) .Tree
        (family 16 0 0) = ok (.MultipleParents 1#u8) :=
  ⟨positive_of_N (by decide +kernel), positive_of_N (by decide +kernel)⟩

/-- The rich tree's T+ table with node 1 given one extra Frozen state. -/
def richPerturbed : Array Family 64#usize :=
  ⟨richAnnotations.val.set 1 (family 3 1 0), by rw [List.length_set]; exact richAnnotations.property⟩

/-- A rejection carries no negative claim (RQ18 §11), in each mode. Tree mode
    rejects the chain, which DAG mode accepts from the same start; DAG mode
    rejects the RQ18 DAG for asserting Frozen, though it identifies the regime
    from the same start; T+ rejects a perturbed table, though T0 accepts the
    same tree. -/
theorem rejection_is_not_impossibility :
    delayed_evidence.check_positive sharedChain (regimeContext .«Ἀλήθεια» .Rich) .Tree
        (family 16 0 0) = ok (.MultipleParents 1#u8) ∧
    delayed_evidence.check_positive sharedChain (regimeContext .«Ἀλήθεια» .Rich) .Dag
        (family 16 0 0) = ok (.Accepted 63#u8) ∧
    delayed_evidence.check_positive richDag ⟨.«Ἀνδρεία», .Rich, .AssertRegime .Frozen⟩ .Dag
        pairStart = ok (.ClaimNotAllowed 10#u8) ∧
    delayed_evidence.check_positive richDag (regimeContext .«Ἀνδρεία» .Rich) .Dag pairStart =
        ok (.Accepted 3#u8) ∧
    delayed_evidence.check_annotated richCertificate richPerturbed
        (regimeContext .«Ἀλήθεια» .Rich) .Tree pairStart = ok (.AnnotationMismatch 1#u8) ∧
    delayed_evidence.check_positive richCertificate (regimeContext .«Ἀλήθεια» .Rich) .Tree
        pairStart = ok (.Accepted 3#u8) :=
  ⟨shared_chain_verdicts.2, shared_chain_verdicts.1, positive_of_N (by decide +kernel),
    dag_rich_accepted _, annotated_of_N (by decide +kernel), bundle_rich_accepted _⟩

/-- The full start has no accepted trap-free answer for the regime: the
    bundle tree is rejected there (a missing report at the root), and the
    accepted trap puts the full start outside every attractor layer. -/
theorem full_start_trapped (row : Triad) (n : Nat) :
    ¬ W (regimeContext row .Rich) n fullStart ∧ ¬ W (regimeContext row .Coarse) n fullStart := by
  have rich := trap_disjoint richTrap _ _ (trap_rich_accepted row) n 0 (by decide)
  have coarse := trap_disjoint coarseTrap _ _ (trap_coarse_accepted row) n 0 (by decide)
  exact ⟨fun inside => rich (by rw [show trapRowAt richTrap 0 = fullStart by decide]; exact inside),
    fun inside => coarse (by rw [show trapRowAt coarseTrap 0 = fullStart by decide]; exact inside)⟩

/-- Soundness applied to the bundle: every admitted run of either undisturbed
    law from the pair start, through the rich tree, stops within three reports
    at a stop naming that law. -/
theorem bundle_rich_identifies (row : Triad) (model : Model) (origin : AugmentedState)
    (admitted : model ≠ .Disturbed ∧ origin.old = .«Μέσον») (reports : List Report)
    (last : Nat) (final : AugmentedState)
    (run : Follows richCertificate (regimeContext row .Rich) model 0 origin reports last final) :
    reports.length ≤ 3 ∧ ((nodeAt richCertificate last).kind = .Stop →
      ClaimTrue (nodeAt richCertificate last).claim model final) := by
  obtain ⟨short, _, stops, _⟩ :=
    check_positive_sound richCertificate _ .Tree pairStart 3#u8 (bundle_rich_accepted row) model
      origin ((pair_start_exact model origin).mpr admitted) reports last final run
  exact ⟨by simpa using short, fun stop => (stops stop).2⟩


/-- info: 'Ethos.Verification.Certificate.report_index_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_index_bijective

/-- info: 'Ethos.Verification.Certificate.sample_index_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sample_index_bijective

/-- info: 'Ethos.Verification.Certificate.step_in_alphabet' does not depend on any axioms -/
#guard_msgs in
#print axioms step_in_alphabet

/-- info: 'Ethos.Verification.Certificate.claim_holds_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms claim_holds_exact

/-- info: 'Ethos.Verification.Certificate.claim_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms claim_sound

/-- info: 'Ethos.Verification.Certificate.same_family_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_family_value

/-- info: 'Ethos.Verification.Certificate.successor_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms successor_value

/-- info: 'Ethos.Verification.Certificate.check_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_post

/-- info: 'Ethos.Verification.Certificate.scratch_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scratch_exact

/-- info: 'Ethos.Verification.Certificate.along_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along_exact

/-- info: 'Ethos.Verification.Certificate.height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms height_bound

/-- info: 'Ethos.Verification.Certificate.check_positive_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_positive_sound

/-- info: 'Ethos.Verification.Certificate.check_annotated_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_annotated_exact

/-- info: 'Ethos.Verification.Certificate.goal_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goal_binding

/-- info: 'Ethos.Verification.Certificate.lean_certificate_not_regime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lean_certificate_not_regime

/-- info: 'Ethos.Verification.Certificate.reached_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reached_exact

/-- info: 'Ethos.Verification.Certificate.trap_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_post

/-- info: 'Ethos.Verification.Certificate.trap_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_disjoint

/-- info: 'Ethos.Verification.Certificate.trap_bounded_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_bounded_sound

/-- info: 'Ethos.Verification.Certificate.no_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_conflict

/-- info: 'Ethos.Verification.Certificate.standing_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms standing_exact

/-- info: 'Ethos.Verification.Certificate.positive_of_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive_of_N

/-- info: 'Ethos.Verification.Certificate.check_trap_of_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_trap_of_N

/-- info: 'Ethos.Verification.Certificate.pair_start_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pair_start_exact

/-- info: 'Ethos.Verification.Certificate.bundle_rich_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bundle_rich_accepted

/-- info: 'Ethos.Verification.Certificate.bundle_coarse_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bundle_coarse_accepted

/-- info: 'Ethos.Verification.Certificate.bundle_annotated_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bundle_annotated_accepted

/-- info: 'Ethos.Verification.Certificate.dag_rich_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dag_rich_accepted

/-- info: 'Ethos.Verification.Certificate.dag_coarse_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dag_coarse_accepted

/-- info: 'Ethos.Verification.Certificate.trap_rich_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_rich_accepted

/-- info: 'Ethos.Verification.Certificate.trap_coarse_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_coarse_accepted

/-- info: 'Ethos.Verification.Certificate.shared_chain_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shared_chain_verdicts

/-- info: 'Ethos.Verification.Certificate.rejection_is_not_impossibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rejection_is_not_impossibility

/-- info: 'Ethos.Verification.Certificate.full_start_trapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms full_start_trapped

/-- info: 'Ethos.Verification.Certificate.bundle_rich_identifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bundle_rich_identifies

end Ethos.Verification.Certificate
