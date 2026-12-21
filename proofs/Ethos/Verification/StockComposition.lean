import Stock.Funs
import Ethos.Verification.PullAdoption

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.StockComposition

open Ethos.Verification.Correction
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.ResponseReader (Brief Reading Receives read)

abbrev Reason := ethos.«ἦθος».«βούλευσις».«αἰτία».«ΑἰτίαΤοῦἈφίστασθαι»
abbrev Outcome := ethos.«ἦθος».«βούλευσις».«βουλευθέν».«Βουλευθέν»
abbrev Deliberation := ethos.«ἦθος».«βούλευσις».«βούλευμα».«Βούλευμα»
abbrev compose := ethos.«μηχανή».deliberation.«πραγμάτωσις».compose
abbrev realizeReading := ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_reading
abbrev realizeBrief := ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_brief
abbrev withPull := ethos.«ἦθος».«βούλευσις».«βούλευμα».«Βούλευμα».«μετὰ_ἕλξεως»
abbrev leader := ethos.«ἦθος».«βούλευσις».«βούλευμα».«Βούλευμα».impl.«ἡγεμονικόν»
abbrev positions := ethos.«ἦθος».«βούλευσις».«βούλευμα».«Βούλευμα».impl.«φάσματα»
abbrev kairos := ethos.«ἦθος».«βούλευσις».«βούλευμα».«Βούλευμα».impl.«καιρικόν»
abbrev declaredPull := ethos.«ἦθος».«βούλευσις».«βούλευμα».«Βούλευμα».impl.«ἕλξις»

/-- Observations use the actual returned deliberation's four source getters. -/
def Observes (result : Deliberation) (realized : Spectrum) (drawn : Option Pull) : Prop :=
  leader result = ok realized ∧
    (do let entries ← positions result; ok entries.val) = ok [] ∧
    kairos result = ok 0#u16 ∧ declaredPull result = ok drawn

private theorem realization_total (lean : State) (aim : Spectrum) :
    ∃ realized, realize aim lean = ok realized := by
  cases aim <;> cases lean <;> exact ⟨_, rfl⟩

private theorem drag_total (lean : State) (drawn : Option Pull) :
    ∃ dragged, CorrectionAdvice.drag lean drawn = ok dragged := by
  cases drawn with
  | none => exact ⟨lean, rfl⟩
  | some drawn => cases lean <;> cases drawn <;> exact ⟨_, rfl⟩

/-- The plain source composition realizes its one supplied aim and constructs
    the actual deliberation with empty positions, zero kairos, and no pull. -/
theorem compose_observations (lean : State) (aim : Spectrum) :
    ∃ realized result, realize aim lean = ok realized ∧
      compose lean aim = ok result ∧ Observes result realized none := by
  obtain ⟨realized, realizedRun⟩ := realization_total lean aim
  refine ⟨realized, ⟨realized, alloc.vec.Vec.new Spectrum, 0#u16, none⟩,
    realizedRun, ?_, ?_⟩
  · simp only [compose, ethos.«μηχανή».deliberation.«πραγμάτωσις».compose,
      realizedRun, bind_tc_ok]
    rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem selected_composes (lean dragged : State) (aim : Spectrum) (drawn : Pull)
    (dragRun : CorrectionAdvice.drag lean (some drawn) = ok dragged) :
    realizeReading (.«Ἀφέλκειν» drawn) lean aim =
      (do let result ← compose dragged aim
          let marked ← withPull result drawn
          ok (.«Ἐγχειρεῖν» marked)) := by
  cases lean <;> cases drawn <;>
    simp only [CorrectionAdvice.drag, CorrectionAdvice.pullState, CorrectionAdvice.compose,
      ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».«κατάστασις»,
      ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι»,
      bind_tc_ok, Result.ok.injEq] at dragRun <;> subst dragged <;> rfl

/-- Every reading branch has a normal, exact full outcome. The selected branch
    uses the actual source composition and pull setter after the exact drag. -/
theorem realize_reading_exact (reading : Reading) (lean : State) (aim : Spectrum) :
    (∃ outcome, realizeReading reading lean aim = ok outcome) ∧
    (∀ result, realizeReading reading lean aim = ok (.«Ἐγχειρεῖν» result) ↔
      (reading = .«ἌνευΠροτεινομένου» ∧ compose lean aim = ok result) ∨
      ∃ drawn dragged base, reading = .«Ἀφέλκειν» drawn ∧
        CorrectionAdvice.drag lean (some drawn) = ok dragged ∧
        compose dragged aim = ok base ∧ withPull base drawn = ok result) ∧
    (∀ reason, realizeReading reading lean aim = ok (.«Ἀφίστασθαι» reason) ↔
      reading = .«Ἀφίστασθαι» ∧ reason = .«ΤέλοςἈνασκεπτέον») := by
  cases reading with
  | «ἌνευΠροτεινομένου» =>
    obtain ⟨_, result, _, composed, _⟩ := compose_observations lean aim
    simp [realizeReading, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_reading,
      composed, eq_comm]
  | «Ἀφέλκειν» drawn =>
    obtain ⟨dragged, dragRun⟩ := drag_total lean (some drawn)
    obtain ⟨_, result, _, composed, _⟩ := compose_observations dragged aim
    rw [selected_composes lean dragged aim drawn dragRun]
    simp [dragRun, composed, withPull,
      ethos.«ἦθος».«βούλευσις».«βούλευμα».«Βούλευμα».«μετὰ_ἕλξεως», eq_comm]
  | «Ἀφίστασθαι» =>
    simp [realizeReading, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_reading, eq_comm]

/-- The actual selected-reading result retains the supplied aim's realization
    under the dragged lean and exposes exactly the selected pull and defaults. -/
theorem realize_reading_observations (lean : State) (aim : Spectrum) (drawn : Pull) :
    ∃ dragged realized result,
      CorrectionAdvice.drag lean (some drawn) = ok dragged ∧
      realize aim dragged = ok realized ∧
      realizeReading (.«Ἀφέλκειν» drawn) lean aim = ok (.«Ἐγχειρεῖν» result) ∧
      Observes result realized (some drawn) := by
  obtain ⟨dragged, dragRun⟩ := drag_total lean (some drawn)
  obtain ⟨realized, result, realizedRun, composed, observations⟩ :=
    compose_observations dragged aim
  refine ⟨dragged, realized, { result with «ἕλξις» := some drawn }, dragRun, realizedRun, ?_, ?_⟩
  · rw [selected_composes lean dragged aim drawn dragRun]
    simp only [composed, bind_tc_ok]
    rfl
  · exact ⟨observations.1, observations.2.1, observations.2.2.1, rfl⟩

private theorem brief_delegates (brief : Brief) (lean : State) (aim : Spectrum)
    (reading : Reading) (run : read brief aim = ok reading) :
    realizeBrief brief lean aim = realizeReading reading lean aim := by
  simp only [realizeBrief, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_brief,
    run, bind_tc_ok]

/-- The reader and constructor consume the same supplied aim in each complete
    source-call branch, retaining the entire returned deliberation. -/
theorem stock_reader_branches (brief : Brief) (lean : State) (aim : Spectrum) :
    (∀ result, realizeBrief brief lean aim = ok (.«Ἐγχειρεῖν» result) ↔
      (read brief aim = ok .«ἌνευΠροτεινομένου» ∧ compose lean aim = ok result) ∨
      ∃ drawn dragged base, read brief aim = ok (.«Ἀφέλκειν» drawn) ∧
        CorrectionAdvice.drag lean (some drawn) = ok dragged ∧
        compose dragged aim = ok base ∧ withPull base drawn = ok result) ∧
    (∀ reason, realizeBrief brief lean aim = ok (.«Ἀφίστασθαι» reason) ↔
      read brief aim = ok .«Ἀφίστασθαι» ∧ reason = .«ΤέλοςἈνασκεπτέον») := by
  obtain ⟨reading, readRun⟩ := (ResponseReader.reader_exact brief aim).1
  rw [brief_delegates brief lean aim reading readRun]
  simpa only [readRun, Result.ok.injEq] using (realize_reading_exact reading lean aim).2

/-- Exact policy conditions reach the actual complete result directly. No
    admission or ethical-truth premise is smuggled into a freely built brief. -/
theorem brief_realization_exact (brief : Brief) (lean : State) (aim : Spectrum) :
    (∃ outcome, realizeBrief brief lean aim = ok outcome) ∧
    (∀ result, realizeBrief brief lean aim = ok (.«Ἐγχειρεῖν» result) ↔
      ((row aim ≠ ok brief.«ἐρώτημα».«ἀρετή» ∨
        ∀ drawn, ¬ Receives brief.«ἀποκρίσεις».val drawn) ∧ compose lean aim = ok result) ∨
      ∃ drawn dragged base,
        (row aim = ok brief.«ἐρώτημα».«ἀρετή» ∧
          CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok aim ∧
          ∀ observed, Receives brief.«ἀποκρίσεις».val observed ↔ observed = drawn) ∧
        CorrectionAdvice.drag lean (some drawn) = ok dragged ∧
        compose dragged aim = ok base ∧ withPull base drawn = ok result) ∧
    (∀ reason, realizeBrief brief lean aim = ok (.«Ἀφίστασθαι» reason) ↔
      (row aim = ok brief.«ἐρώτημα».«ἀρετή» ∧
        (∃ drawn, Receives brief.«ἀποκρίσεις».val drawn) ∧
        (CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» ≠ ok aim ∨
          (Receives brief.«ἀποκρίσεις».val .«ΠρὸςἜλλειψιν» ∧
           Receives brief.«ἀποκρίσεις».val .«ΠρὸςὙπερβολήν»))) ∧
      reason = .«ΤέλοςἈνασκεπτέον») := by
  obtain ⟨reading, readRun⟩ := (ResponseReader.reader_exact brief aim).1
  refine ⟨?_, ?_⟩
  · rw [brief_delegates brief lean aim reading readRun]
    exact (realize_reading_exact reading lean aim).1
  · simpa only [(ResponseReader.reader_exact brief aim).2.1,
      (ResponseReader.reader_exact brief aim).2.2.1,
      (ResponseReader.reader_exact brief aim).2.2.2] using stock_reader_branches brief lean aim

/-- The actual one-aim source call has exactly one full, normal result. -/
theorem stock_total_unique (brief : Brief) (lean : State) (aim : Spectrum) :
    ∃! outcome, realizeBrief brief lean aim = ok outcome := by
  obtain ⟨outcome, run⟩ := (brief_realization_exact brief lean aim).1
  exact ⟨outcome, run, fun _ other => Result.ok.inj (other.symm.trans run)⟩

private theorem stock_of_reader_equal (left right : Brief) (lean : State) (aim : Spectrum)
    (same : read left aim = read right aim) :
    realizeBrief left lean aim = realizeBrief right lean aim := by
  simp only [realizeBrief, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_brief, same]

/-- At fixed lean and the one supplied aim, equal question row and received
    support preserve the entire actual Result, including all returned fields. -/
theorem stock_extensional (left right : Brief) (lean : State) (aim : Spectrum)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (same : ∀ drawn, Receives left.«ἀποκρίσεις».val drawn ↔
      Receives right.«ἀποκρίσεις».val drawn) :
    realizeBrief left lean aim = realizeBrief right lean aim := by
  exact stock_of_reader_equal left right lean aim
    (ResponseReader.reader_extensional left right aim sameRow same)

/-- Permutation preserves the entire actual source-call Result. -/
theorem stock_permutation (left right : Brief) (lean : State) (aim : Spectrum)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (permutation : left.«ἀποκρίσεις».val.Perm right.«ἀποκρίσεις».val) :
    realizeBrief left lean aim = realizeBrief right lean aim := by
  exact stock_of_reader_equal left right lean aim
    (ResponseReader.reader_permutation left right aim sameRow permutation)

/-- Membership-preserving replay preserves the complete Result. Such a replay
    need not be admitted by the separate constructor's duplicate checks. -/
theorem stock_replay (original replayed : Brief) (lean : State) (aim : Spectrum)
    (sameRow : original.«ἐρώτημα».«ἀρετή» = replayed.«ἐρώτημα».«ἀρετή»)
    (sameMembers : ∀ response, response ∈ original.«ἀποκρίσεις».val ↔
      response ∈ replayed.«ἀποκρίσεις».val) :
    realizeBrief original lean aim = realizeBrief replayed lean aim := by
  exact stock_of_reader_equal original replayed lean aim
    (ResponseReader.reader_replay original replayed aim sameRow sameMembers)

/-- Every actual returned pull was selected by this same-aim reader and is
    admitted by the actual finite kernel stages for an absent caller pull.
    This does not prove the whole effectful actor. -/
theorem stock_selected_admitted (brief : Brief) (lean : State) (aim : Spectrum)
    (result : Deliberation) (drawn : Pull)
    (run : realizeBrief brief lean aim = ok (.«Ἐγχειρεῖν» result))
    (selected : declaredPull result = ok (some drawn)) :
    read brief aim = ok (.«Ἀφέλκειν» drawn) ∧
      PullAdoption.Adopted brief aim drawn ∧
      PullAdoption.StagedAccepts brief none (some drawn) aim (some drawn) := by
  rcases (stock_reader_branches brief lean aim).1 result |>.mp run with
    ⟨_, composed⟩ | ⟨received, dragged, base, receivedRun, _, composed, marked⟩
  · obtain ⟨_, actual, _, actualRun, observations⟩ := compose_observations lean aim
    have sameResult : result = actual := Result.ok.inj (composed.symm.trans actualRun)
    subst actual
    have impossible := observations.2.2.2.symm.trans selected
    cases impossible
  · have sameResult : result = { base with «ἕλξις» := some received } := Result.ok.inj marked.symm
    rw [sameResult] at selected
    have samePull : received = drawn := by
      simpa only [declaredPull,
        ethos.«ἦθος».«βούλευσις».«βούλευμα».«Βούλευμα».impl.«ἕλξις»,
        Result.ok.injEq, Option.some.injEq] using selected
    subst received
    have policy := (ResponseReader.reader_exact brief aim).2.2.1 drawn |>.mp receivedRun
    have received := (policy.2.2 drawn).mpr rfl
    exact ⟨receivedRun,
      (PullAdoption.brief_adoption_iff brief aim drawn).mpr ⟨policy.2.1, received⟩,
      (PullAdoption.staged_provenance brief none (some drawn) aim (some drawn)).mpr
        (Or.inr ⟨drawn, rfl, rfl, rfl, policy.2.1, received⟩)⟩

/-- R-10's conditional cancellation reaches the actual one-aim result: advised
    and current lean agree, and the advice concerns a triad. This establishes
    model coherence rather than contextual rightness. -/
theorem correction_at_fixed_lean (brief : Brief) (actor : CorrectionAdvice.Subject)
    (v : Virtue) (n : Usize) (witness : CorrectionAdvice.Witness) (lean : State)
    (aim : Spectrum) (drawn : Pull) (hasTriad : triad v ≠ ok none)
    (goalRun : CorrectionAdvice.goal ⟨actor, v, n, .«ἘκΠεπραγμένου» witness lean⟩ = ok aim)
    (pullRun : CorrectionAdvice.pull ⟨actor, v, n, .«ἘκΠεπραγμένου» witness lean⟩ = ok (some drawn))
    (selected : read brief aim = ok (.«Ἀφέλκειν» drawn)) :
    ∃ result, realizeBrief brief lean aim = ok (.«Ἐγχειρεῖν» result) ∧
      Observes result aim (some drawn) := by
  obtain ⟨dragged, realized, result, dragRun, realizedRun, readingRun, observations⟩ :=
    realize_reading_observations lean aim drawn
  have meanRun : CorrectionAdvice.mean v = ok aim := goalRun
  have correction := CorrectionAdvice.correction_at_fixed_lean actor v n witness lean hasTriad
  change (do
    let target ← CorrectionAdvice.goal ⟨actor, v, n, .«ἘκΠεπραγμένου» witness lean⟩
    let proposed ← CorrectionAdvice.pull ⟨actor, v, n, .«ἘκΠεπραγμένου» witness lean⟩
    let corrected ← CorrectionAdvice.drag lean proposed
    realize target corrected) = CorrectionAdvice.mean v at correction
  have realizedMean : realize aim dragged = ok aim := by
    simpa only [goalRun, pullRun, dragRun, meanRun, bind_tc_ok] using correction
  have same : realized = aim := Result.ok.inj (realizedRun.symm.trans realizedMean)
  subst realized
  exact ⟨result, (brief_delegates brief lean aim _ selected).trans readingRun, observations⟩

/-- An old excess disclosure proposes deficiency. Applying that still-selected
    pull after the current lean becomes mean yields irony, not the row's mean. -/
theorem stale_tendency_overshoots (brief : Brief) (actor : CorrectionAdvice.Subject)
    (n : Usize) (witness : CorrectionAdvice.Witness)
    (selected : read brief .«Ἀλήθεια» = ok (.«Ἀφέλκειν» .«ΠρὸςἜλλειψιν»)) :
    CorrectionAdvice.goal ⟨actor, .«Ἀλήθεια», n,
      .«ἘκΠεπραγμένου» witness .«Ὑπερβολή»⟩ = ok .«Ἀλήθεια» ∧
    CorrectionAdvice.pull ⟨actor, .«Ἀλήθεια», n,
      .«ἘκΠεπραγμένου» witness .«Ὑπερβολή»⟩ = ok (some .«ΠρὸςἜλλειψιν») ∧
    ∃ result, realizeBrief brief .«Μέσον» .«Ἀλήθεια» = ok (.«Ἐγχειρεῖν» result) ∧
      Observes result .«Εἰρωνεία» (some .«ΠρὸςἜλλειψιν») := by
  refine ⟨rfl, rfl, ?_⟩
  let result : Deliberation := ⟨.«Εἰρωνεία», alloc.vec.Vec.new Spectrum,
    0#u16, some .«ΠρὸςἜλλειψιν»⟩
  refine ⟨result, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [brief_delegates brief .«Μέσον» .«Ἀλήθεια» _ selected]
  rfl

/-- info: 'Ethos.Verification.StockComposition.compose_observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compose_observations

/-- info: 'Ethos.Verification.StockComposition.realize_reading_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realize_reading_exact

/-- info: 'Ethos.Verification.StockComposition.realize_reading_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms realize_reading_observations

/-- info: 'Ethos.Verification.StockComposition.brief_realization_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms brief_realization_exact

/-- info: 'Ethos.Verification.StockComposition.stock_total_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stock_total_unique

/-- info: 'Ethos.Verification.StockComposition.stock_reader_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stock_reader_branches

/-- info: 'Ethos.Verification.StockComposition.stock_extensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stock_extensional

/-- info: 'Ethos.Verification.StockComposition.stock_permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stock_permutation

/-- info: 'Ethos.Verification.StockComposition.stock_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stock_replay

/-- info: 'Ethos.Verification.StockComposition.stock_selected_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stock_selected_admitted

/-- info: 'Ethos.Verification.StockComposition.correction_at_fixed_lean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms correction_at_fixed_lean

/-- info: 'Ethos.Verification.StockComposition.stale_tendency_overshoots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stale_tendency_overshoots

end Ethos.Verification.StockComposition
