import Ethos.Verification.CandidateIterator

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Ethos.Verification.PullAdoption

open Ethos.Verification.Correction
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.ResponseReader (Brief Receives)
open Ethos.Verification.CandidateIterator (Cursor Run step)

/- Actual finite source selection and owned candidate lookup. The effectful actor,
   optional borrowed-brief handoff, generic aim conversion and outer error mapping
   remain source-inspected/native-tested integration boundaries. -/

abbrev Selection := ethos.«ἦθος».«ἕξις».«πράττων».«πράττειν».«ἀποδοχή».PullSelection
abbrev selectSource := ethos.«ἦθος».«ἕξις».«πράττων».«πράττειν».«ἀποδοχή».select_pull_source
abbrev adopt := ethos.«ἦθος».«ἕξις».«πράττων».«πράττειν».«ἀποδοχή».adopt_from_candidates
abbrev factory := ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».candidate_cursor
abbrev contains := ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.contains_candidate
abbrev searchLoop := ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.contains_candidate_loop
abbrev Pair := Spectrum × Pull

/-- Relational composition of the actual factory and adopter, not a copied policy. -/
def Adopted (brief : Brief) (aim : Spectrum) (drawn : Pull) : Prop :=
  ∃ cursor, factory brief = ok cursor ∧ adopt aim drawn (some cursor) = ok (.Ok drawn)

/-- Actual classifier tags select either the caller or the checked faculty stage. -/
def StagedAccepts (brief : Brief) (caller faculty : Option Pull)
    (aim : Spectrum) (selected : Option Pull) : Prop :=
  selectSource caller faculty = ok (.Ok (.Keep selected)) ∨
    ∃ drawn, selectSource caller faculty = ok (.Ok (.Check drawn)) ∧
      selected = some drawn ∧ Adopted brief aim drawn

private theorem spectrum_eq (left right : Spectrum) :
    ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».Insts.«CoreCmpPartialEqἨθικὸνΦάσμα».eq left right =
      ok (decide (left = right)) := by
  cases left <;> cases right <;> rfl

private theorem pull_eq (left right : Pull) :
    ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».Insts.«CoreCmpPartialEqἝλξις».eq left right =
      ok (decide (left = right)) := by
  cases left <;> cases right <;>
    simp [ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».Insts.«CoreCmpPartialEqἝλξις».eq,
      ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».read_discriminant]

/-- The actual source classifier is total; two present sources reject the faculty
    value even when their directions agree. No brief or aim is read here. -/
theorem source_exact (caller faculty : Option Pull) :
    (∃ result, selectSource caller faculty = ok result) ∧
    (∀ kept, selectSource caller faculty = ok (.Ok (.Keep kept)) ↔
      faculty = none ∧ kept = caller) ∧
    (∀ drawn, selectSource caller faculty = ok (.Ok (.Check drawn)) ↔
      caller = none ∧ faculty = some drawn) ∧
    (∀ rejected, selectSource caller faculty = ok (.Err rejected) ↔
      caller ≠ none ∧ faculty = some rejected) := by
  cases caller <;> cases faculty <;>
    simp [selectSource,
      ethos.«ἦθος».«ἕξις».«πράττων».«πράττειν».«ἀποδοχή».select_pull_source, eq_comm]

private theorem search_body {before after : Cursor} {yielded : Option Pair}
    (target : Pair) (observed : step before = ok (yielded, after)) :
    ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.contains_candidate_loop.body target before =
      ok (match yielded with
        | none => done false
        | some item => if item = target then done true else cont after) := by
  have observedSource :
      ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.Insts.«CoreIterTraitsIteratorIteratorPairἨθικὸνΦάσμαἝλξις».next before =
        ok (yielded, after) := observed
  cases yielded with
  | none => simp [ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.contains_candidate_loop.body,
      observedSource]
  | some item =>
    obtain ⟨itemAim, itemPull⟩ := item
    obtain ⟨targetAim, targetPull⟩ := target
    by_cases sameAim : itemAim = targetAim <;> by_cases samePull : itemPull = targetPull <;>
      simp [ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.contains_candidate_loop.body,
        observedSource, spectrum_eq, pull_eq, sameAim, samePull, Prod.mk.injEq]

private theorem search_run {cursor final : Cursor} {items : List Pair}
    (run : Run step cursor items final) (target : Pair) :
    searchLoop cursor target ⦃ found => found = decide (target ∈ items) ⦄ := by
  induction run with
  | nil observed =>
    unfold searchLoop ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.contains_candidate_loop
    rw [loop, search_body target observed]
    simp [spec_ok]
  | @cons before after final item items observed remaining ih =>
    unfold searchLoop ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.contains_candidate_loop
    rw [loop, search_body target observed]
    by_cases same : item = target
    · simp [same, spec_ok]
    · simp only [same, ↓reduceIte]
      apply spec_mono ih
      intro found foundExact
      have different : target ≠ item := Ne.symm same
      simpa [List.mem_cons, different] using foundExact

/-- Every modeled owned cursor has an actual terminating next trace. Search returns
    exactly membership in its yielded pairs, without assuming traversal success. -/
theorem cursor_membership (cursor : Cursor) (target : Pair) :
    ∃ items final, Run step cursor items final ∧
      contains cursor target = ok (decide (target ∈ items)) := by
  obtain ⟨_, items, _, run, _⟩ := CandidateIterator.size_hint_bounds cursor
  obtain ⟨found, observed, exactResult⟩ := spec_imp_exists (search_run run target)
  subst found
  exact ⟨items, _, run, observed⟩

/-- The optional owned-cursor stage is total. Success and error preserve the exact
    faculty value; a missing cursor refuses it, with no other error possible. -/
theorem adopter_exact (aim : Spectrum) (faculty : Pull) (candidates : Option Cursor) :
    (∃ result, adopt aim faculty candidates = ok result) ∧
    (∀ chosen, adopt aim faculty candidates = ok (.Ok chosen) ↔
      chosen = faculty ∧ ∃ cursor, candidates = some cursor ∧ contains cursor (aim, faculty) = ok true) ∧
    (∀ rejected, adopt aim faculty candidates = ok (.Err rejected) ↔
      rejected = faculty ∧ ¬ ∃ cursor, candidates = some cursor ∧ contains cursor (aim, faculty) = ok true) := by
  cases candidates with
  | none => simp [adopt,
      ethos.«ἦθος».«ἕξις».«πράττων».«πράττειν».«ἀποδοχή».adopt_from_candidates, eq_comm]
  | some cursor =>
    obtain ⟨items, _, _, searched⟩ := cursor_membership cursor (aim, faculty)
    cases found : decide ((aim, faculty) ∈ items) <;>
      simp [adopt,
        ethos.«ἦθος».«ἕξις».«πράττων».«πράττειν».«ἀποδοχή».adopt_from_candidates,
        searched, found, eq_comm]

private theorem brief_search (brief : Brief) (aim : Spectrum) (drawn : Pull) :
    ∃ cursor found, factory brief = ok cursor ∧ contains cursor (aim, drawn) = ok found ∧
      (found = true ↔ CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok aim ∧
        Receives brief.«ἀποκρίσεις».val drawn) := by
  obtain ⟨mean, cursor, items, final, created, meanRun, run, _, _, membership, _, _, _⟩ :=
    CandidateIterator.constructor_enumeration brief
  obtain ⟨found, observed, foundExact⟩ := spec_imp_exists (search_run run (aim, drawn))
  refine ⟨cursor, found, created, observed, ?_⟩
  calc
    found = true ↔ (aim, drawn) ∈ items := by rw [foundExact]; simp
    _ ↔ aim = mean ∧ Receives brief.«ἀποκρίσεις».val drawn := membership aim drawn
    _ ↔ CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok aim ∧
        Receives brief.«ἀποκρίσεις».val drawn := by
      rw [meanRun]
      simp only [Result.ok.injEq, eq_comm]

/-- Actual factory and source adopter accept exactly the row mean paired with a
    direction received from some actual supplied response. This does not require
    singleton support or assert Rust brief admission or triadic eligibility. -/
theorem brief_adoption_iff (brief : Brief) (aim : Spectrum) (drawn : Pull) :
    Adopted brief aim drawn ↔
      CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok aim ∧
      Receives brief.«ἀποκρίσεις».val drawn := by
  obtain ⟨cursor, found, created, searched, membership⟩ := brief_search brief aim drawn
  constructor
  · rintro ⟨other, otherCreated, accepted⟩
    have equal : other = cursor := Result.ok.inj (otherCreated.symm.trans created)
    subst other
    obtain ⟨_, checked, same, present⟩ := (adopter_exact aim drawn (some cursor)).2.1 drawn |>.mp accepted
    have equalCursor : cursor = checked := Option.some.inj same
    subst checked
    have foundTrue : found = true := Result.ok.inj (searched.symm.trans present)
    exact membership.mp foundTrue
  · intro allowed
    refine ⟨cursor, created, (adopter_exact aim drawn (some cursor)).2.1 drawn |>.mpr ?_⟩
    refine ⟨rfl, cursor, rfl, ?_⟩
    simpa only [membership.mpr allowed] using searched

/-- Relational composition retains caller provenance when the faculty supplies
    nothing. Only a faculty-selected pull requires this brief's actual support. -/
theorem staged_provenance (brief : Brief) (caller faculty : Option Pull)
    (aim : Spectrum) (selected : Option Pull) :
    StagedAccepts brief caller faculty aim selected ↔
      (faculty = none ∧ selected = caller) ∨
      ∃ drawn, caller = none ∧ faculty = some drawn ∧ selected = some drawn ∧
        CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok aim ∧
        Receives brief.«ἀποκρίσεις».val drawn := by
  simp only [StagedAccepts, (source_exact caller faculty).2.1,
    (source_exact caller faculty).2.2.1, brief_adoption_iff, and_assoc]

/-- Equal row and received support preserve the entire composed source result. -/
theorem adoption_extensional (left right : Brief) (aim : Spectrum) (drawn : Pull)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (same : ∀ pull, Receives left.«ἀποκρίσεις».val pull ↔ Receives right.«ἀποκρίσεις».val pull) :
    (do let cursor ← factory left; adopt aim drawn (some cursor)) =
      (do let cursor ← factory right; adopt aim drawn (some cursor)) := by
  have equal : factory left = factory right :=
    CandidateIterator.constructor_extensional left right sameRow same
  rw [equal]

/-- Response order preserves the actual adopter result, not just a support token. -/
theorem adoption_permutation (left right : Brief) (aim : Spectrum) (drawn : Pull)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (permutation : left.«ἀποκρίσεις».val.Perm right.«ἀποκρίσεις».val) :
    (do let cursor ← factory left; adopt aim drawn (some cursor)) =
      (do let cursor ← factory right; adopt aim drawn (some cursor)) := by
  have equal : factory left = factory right :=
    CandidateIterator.constructor_permutation left right sameRow permutation
  rw [equal]

/-- Replay preserving response membership preserves this result; duplicate
    responses need not pass the separate Rust brief constructor. -/
theorem adoption_replay (original replayed : Brief) (aim : Spectrum) (drawn : Pull)
    (sameRow : original.«ἐρώτημα».«ἀρετή» = replayed.«ἐρώτημα».«ἀρετή»)
    (sameMembers : ∀ response, response ∈ original.«ἀποκρίσεις».val ↔
      response ∈ replayed.«ἀποκρίσεις».val) :
    (do let cursor ← factory original; adopt aim drawn (some cursor)) =
      (do let cursor ← factory replayed; adopt aim drawn (some cursor)) := by
  have equal : factory original = factory replayed :=
    CandidateIterator.constructor_replay original replayed sameRow sameMembers
  rw [equal]

/-- At a fixed row/aim/direction, growth of received support preserves membership
    and faculty-stage acceptance. This is not monotonicity of the stock reader. -/
theorem adoption_support_growth (left right : Brief) (aim : Spectrum) (drawn : Pull)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (grows : ∀ pull, Receives left.«ἀποκρίσεις».val pull → Receives right.«ἀποκρίσεις».val pull) :
    Adopted left aim drawn → Adopted right aim drawn := by
  rw [brief_adoption_iff, brief_adoption_iff]
  rintro ⟨meanRun, received⟩
  exact ⟨by simpa only [sameRow] using meanRun, grows drawn received⟩

/-- Both-supported briefs permit either faculty direction at their mean, while
    the actual R-35 stock reader desists. Membership is not a singleton policy. -/
theorem opposed_support_reader_contrast (brief : Brief) (mean : Spectrum)
    (meanRun : CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok mean)
    (low : Receives brief.«ἀποκρίσεις».val .«ΠρὸςἜλλειψιν»)
    (high : Receives brief.«ἀποκρίσεις».val .«ΠρὸςὙπερβολήν») :
    (∀ drawn, Adopted brief mean drawn) ∧
      ResponseReader.read brief mean = ok .«Ἀφίστασθαι» := by
  obtain ⟨actualMean, _, _, actualMeanRun, rowRun, _, _⟩ :=
    CandidateIterator.constructor_state brief
  have equal : actualMean = mean := Result.ok.inj (actualMeanRun.symm.trans meanRun)
  subst actualMean
  constructor
  · intro drawn
    apply (brief_adoption_iff brief mean drawn).mpr
    refine ⟨meanRun, ?_⟩
    cases drawn
    · exact low
    · exact high
  · exact (ResponseReader.reader_exact brief mean).2.2.2.mpr
      ⟨rowRun, ⟨_, low⟩, Or.inr ⟨low, high⟩⟩

/-- info: 'Ethos.Verification.PullAdoption.source_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms source_exact

/-- info: 'Ethos.Verification.PullAdoption.cursor_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cursor_membership

/-- info: 'Ethos.Verification.PullAdoption.adopter_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adopter_exact

/-- info: 'Ethos.Verification.PullAdoption.brief_adoption_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms brief_adoption_iff

/-- info: 'Ethos.Verification.PullAdoption.staged_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staged_provenance

/-- info: 'Ethos.Verification.PullAdoption.adoption_extensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adoption_extensional

/-- info: 'Ethos.Verification.PullAdoption.adoption_permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adoption_permutation

/-- info: 'Ethos.Verification.PullAdoption.adoption_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adoption_replay

/-- info: 'Ethos.Verification.PullAdoption.adoption_support_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adoption_support_growth

/-- info: 'Ethos.Verification.PullAdoption.opposed_support_reader_contrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms opposed_support_reader_contrast

end Ethos.Verification.PullAdoption
