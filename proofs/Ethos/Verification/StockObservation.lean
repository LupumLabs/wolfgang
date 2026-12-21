import Ethos.Verification.StockComposition

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.StockObservation

open Ethos.Verification.Correction
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.ResponseReader (Brief Reading Receives read)
open Ethos.Verification.StockComposition

/- These contracts compare supplied briefs. They assert no constructor admission,
   per-row support reachability, ethical warrant, or transition under a new aim. -/

/-- Recover a reading only from the actual undertaking/desisting tag and the
    undertaking's declared pull. This observes results; it evaluates no policy. -/
private def observedReading : Outcome Deliberation Reason → Result Reading
  | .«Ἐγχειρεῖν» result => do
    let drawn ← declaredPull result
    ok (match drawn with
        | none => .«ἌνευΠροτεινομένου»
        | some pull => .«Ἀφέλκειν» pull)
  | .«Ἀφίστασθαι» _ => ok .«Ἀφίστασθαι»

private theorem reading_reflected (reading : Reading) (lean : State) (aim : Spectrum) :
    (do let outcome ← realizeReading reading lean aim; observedReading outcome) = ok reading := by
  cases reading with
  | «ἌνευΠροτεινομένου» =>
    obtain ⟨_, result, _, composed, observations⟩ := compose_observations lean aim
    simp only [realizeReading, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_reading,
      composed, bind_tc_ok, observedReading, observations.2.2.2]
  | «Ἀφέλκειν» drawn =>
    obtain ⟨_, _, result, _, _, run, observations⟩ :=
      realize_reading_observations lean aim drawn
    simp only [run, bind_tc_ok, observedReading, observations.2.2.2]
  | «Ἀφίστασθαι» => rfl

private theorem realization_injective (left right : Reading) (lean : State) (aim : Spectrum)
    (same : realizeReading left lean aim = realizeReading right lean aim) : left = right := by
  have observed := congrArg (fun run => do let outcome ← run; observedReading outcome) same
  simpa only [reading_reflected, Result.ok.injEq] using observed

/-- At fixed lean and aim, equality of the complete actual Result reflects
    exactly equality of the source reader. The tag and declared pull suffice
    even when realization gives two undertakings the same leader. -/
theorem stock_result_iff_reading (left right : Brief) (lean : State) (aim : Spectrum) :
    realizeBrief left lean aim = realizeBrief right lean aim ↔
      read left aim = read right aim := by
  obtain ⟨leftReading, leftRun⟩ := (ResponseReader.reader_exact left aim).1
  obtain ⟨rightReading, rightRun⟩ := (ResponseReader.reader_exact right aim).1
  have leftSource : realizeBrief left lean aim = realizeReading leftReading lean aim := by
    simp only [realizeBrief, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_brief,
      leftRun, bind_tc_ok]
  have rightSource : realizeBrief right lean aim = realizeReading rightReading lean aim := by
    simp only [realizeBrief, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_brief,
      rightRun, bind_tc_ok]
  rw [leftSource, rightSource, leftRun, rightRun]
  simp only [Result.ok.injEq]
  exact ⟨realization_injective leftReading rightReading lean aim,
    congrArg (fun reading => realizeReading reading lean aim)⟩

private theorem canonical_row (virtue : Virtue) (aim : Spectrum)
    (canonical : CorrectionAdvice.mean virtue = ok aim) : row aim = ok virtue := by
  cases virtue <;> cases canonical <;> rfl

private theorem canonical_receipts (brief : Brief) (aim : Spectrum) (reading : Reading)
    (canonical : CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok aim)
    (run : read brief aim = ok reading) (drawn : Pull) :
    Receives brief.«ἀποκρίσεις».val drawn ↔
      reading = .«Ἀφέλκειν» drawn ∨ reading = .«Ἀφίστασθαι» := by
  have sameRow := canonical_row brief.«ἐρώτημα».«ἀρετή» aim canonical
  cases reading with
  | «ἌνευΠροτεινομένου» =>
    have absent := ((ResponseReader.reader_exact brief aim).2.1.mp run).resolve_left
      (fun foreign => foreign sameRow)
    simp [absent drawn]
  | «Ἀφέλκειν» present =>
    have singleton := ((ResponseReader.reader_exact brief aim).2.2.1 present).mp run |>.2.2 drawn
    simpa [eq_comm] using singleton
  | «Ἀφίστασθαι» =>
    have both := ((ResponseReader.reader_exact brief aim).2.2.2.mp run).2.2.resolve_left
      (fun different => different canonical)
    have received : Receives brief.«ἀποκρίσεις».val drawn := by
      cases drawn
      · exact both.1
      · exact both.2
    simp [received]

/-- At the question row's canonical catalogue position, complete Result equality
    is exactly equality of the received two-direction support. The position is
    the triad's mean or justice itself on the dyad; no reachability is assumed. -/
theorem canonical_result_iff_support (left right : Brief) (lean : State) (aim : Spectrum)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (canonical : CorrectionAdvice.mean left.«ἐρώτημα».«ἀρετή» = ok aim) :
    realizeBrief left lean aim = realizeBrief right lean aim ↔
      ∀ drawn, Receives left.«ἀποκρίσεις».val drawn ↔
        Receives right.«ἀποκρίσεις».val drawn := by
  constructor
  · intro same drawn
    have sameReading := (stock_result_iff_reading left right lean aim).mp same
    obtain ⟨reading, leftRun⟩ := (ResponseReader.reader_exact left aim).1
    have rightRun : read right aim = ok reading := sameReading.symm.trans leftRun
    have rightCanonical : CorrectionAdvice.mean right.«ἐρώτημα».«ἀρετή» = ok aim := by
      simpa only [sameRow] using canonical
    exact (canonical_receipts left aim reading canonical leftRun drawn).trans
      (canonical_receipts right aim reading rightCanonical rightRun drawn).symm
  · exact stock_extensional left right lean aim sameRow

private theorem reader_none_iff_empty (brief : Brief) (aim : Spectrum)
    (sameRow : row aim = ok brief.«ἐρώτημα».«ἀρετή») :
    read brief aim = ok .«ἌνευΠροτεινομένου» ↔
      ∀ drawn, ¬ Receives brief.«ἀποκρίσεις».val drawn := by
  simpa only [sameRow, ne_eq, not_true_eq_false, false_or] using
    (ResponseReader.reader_exact brief aim).2.1

private theorem nonempty_desists (brief : Brief) (aim : Spectrum)
    (sameRow : row aim = ok brief.«ἐρώτημα».«ἀρετή»)
    (noncanonical : CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» ≠ ok aim)
    (nonempty : ¬ ∀ drawn, ¬ Receives brief.«ἀποκρίσεις».val drawn) :
    read brief aim = ok .«Ἀφίστασθαι» := by
  classical
  have received : ∃ drawn, Receives brief.«ἀποκρίσεις».val drawn := by
    by_contra absent
    exact nonempty (fun drawn present => absent ⟨drawn, present⟩)
  exact (ResponseReader.reader_exact brief aim).2.2.2.mpr
    ⟨sameRow, received, Or.inl noncanonical⟩

/-- For another position on the common question row, complete Result equality
    remembers exactly emptiness of receipt support: every nonempty support
    yields the same reconsideration, whatever its direction or multiplicity. -/
theorem noncanonical_result_iff_empty (left right : Brief) (lean : State) (aim : Spectrum)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (aimRow : row aim = ok left.«ἐρώτημα».«ἀρετή»)
    (noncanonical : CorrectionAdvice.mean left.«ἐρώτημα».«ἀρετή» ≠ ok aim) :
    realizeBrief left lean aim = realizeBrief right lean aim ↔
      ((∀ drawn, ¬ Receives left.«ἀποκρίσεις».val drawn) ↔
        ∀ drawn, ¬ Receives right.«ἀποκρίσεις».val drawn) := by
  classical
  have rightRow : row aim = ok right.«ἐρώτημα».«ἀρετή» := by simpa only [sameRow] using aimRow
  have rightNoncanonical : CorrectionAdvice.mean right.«ἐρώτημα».«ἀρετή» ≠ ok aim := by
    simpa only [sameRow] using noncanonical
  rw [stock_result_iff_reading left right lean aim]
  constructor
  · intro same
    rw [← reader_none_iff_empty left aim aimRow,
      ← reader_none_iff_empty right aim rightRow, same]
  · intro sameEmpty
    by_cases empty : ∀ drawn, ¬ Receives left.«ἀποκρίσεις».val drawn
    · exact ((reader_none_iff_empty left aim aimRow).mpr empty).trans
        ((reader_none_iff_empty right aim rightRow).mpr (sameEmpty.mp empty)).symm
    · have rightNonempty : ¬ ∀ drawn, ¬ Receives right.«ἀποκρίσεις».val drawn :=
        fun absent => empty (sameEmpty.mpr absent)
      exact (nonempty_desists left aim aimRow noncanonical empty).trans
        (nonempty_desists right aim rightRow rightNoncanonical rightNonempty).symm

/-- A foreign-row aim ignores every received support and yields exactly the
    actual plain composition wrapped as an undertaking. -/
theorem foreign_result_is_plain (brief : Brief) (lean : State) (aim : Spectrum)
    (foreign : row aim ≠ ok brief.«ἐρώτημα».«ἀρετή») :
    realizeBrief brief lean aim =
      (do let result ← compose lean aim; ok (.«Ἐγχειρεῖν» result)) := by
  have noneRun := (ResponseReader.reader_exact brief aim).2.1.mpr (Or.inl foreign)
  simp only [realizeBrief, ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_brief,
    noneRun, bind_tc_ok,
    ethos.«μηχανή».deliberation.«πραγμάτωσις».realize_reading]

/-- Opposite singleton supports give the same refusal at another position on
    their common row, but different full Results at its canonical position.
    This conditional comparison asserts no per-row existence or transition. -/
theorem aim_change_separates_singletons (left right : Brief) (lean : State)
    (canonicalAim otherAim : Spectrum)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (canonical : CorrectionAdvice.mean left.«ἐρώτημα».«ἀρετή» = ok canonicalAim)
    (otherRow : row otherAim = ok left.«ἐρώτημα».«ἀρετή»)
    (different : canonicalAim ≠ otherAim)
    (leftSupport : ∀ drawn, Receives left.«ἀποκρίσεις».val drawn ↔ drawn = .«ΠρὸςἜλλειψιν»)
    (rightSupport : ∀ drawn, Receives right.«ἀποκρίσεις».val drawn ↔ drawn = .«ΠρὸςὙπερβολήν») :
    realizeBrief left lean otherAim = realizeBrief right lean otherAim ∧
      realizeBrief left lean otherAim = ok (.«Ἀφίστασθαι» .«ΤέλοςἈνασκεπτέον») ∧
      realizeBrief left lean canonicalAim ≠ realizeBrief right lean canonicalAim := by
  have noncanonical : CorrectionAdvice.mean left.«ἐρώτημα».«ἀρετή» ≠ ok otherAim := by
    intro other
    exact different (Result.ok.inj (canonical.symm.trans other))
  have leftNonempty : ¬ ∀ drawn, ¬ Receives left.«ἀποκρίσεις».val drawn :=
    fun absent => absent .«ΠρὸςἜλλειψιν» ((leftSupport _).mpr rfl)
  have rightNonempty : ¬ ∀ drawn, ¬ Receives right.«ἀποκρίσεις».val drawn :=
    fun absent => absent .«ΠρὸςὙπερβολήν» ((rightSupport _).mpr rfl)
  refine ⟨(noncanonical_result_iff_empty left right lean otherAim sameRow otherRow noncanonical).mpr
    (iff_of_false leftNonempty rightNonempty), ?_, ?_⟩
  · exact (stock_reader_branches left lean otherAim).2 _ |>.mpr
      ⟨nonempty_desists left otherAim otherRow noncanonical leftNonempty, rfl⟩
  · intro same
    have support := (canonical_result_iff_support left right lean canonicalAim sameRow canonical).mp same
    have wrong := (rightSupport .«ΠρὸςἜλλειψιν»).mp
      ((support .«ΠρὸςἜλλειψιν»).mp ((leftSupport _).mpr rfl))
    cases wrong

/-- info: 'Ethos.Verification.StockObservation.stock_result_iff_reading' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stock_result_iff_reading

/-- info: 'Ethos.Verification.StockObservation.canonical_result_iff_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms canonical_result_iff_support

/-- info: 'Ethos.Verification.StockObservation.noncanonical_result_iff_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms noncanonical_result_iff_empty

/-- info: 'Ethos.Verification.StockObservation.foreign_result_is_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms foreign_result_is_plain

/-- info: 'Ethos.Verification.StockObservation.aim_change_separates_singletons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms aim_change_separates_singletons

end Ethos.Verification.StockObservation
