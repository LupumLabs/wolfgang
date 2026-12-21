import Ethos.Verification.AcceptedResponse

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Ethos.Verification.ResponseReader

open Ethos.Verification.Correction
open Ethos.Verification.AcceptedResponse
open Ethos.Verification.AcceptedPulls

abbrev Brief := ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις»
abbrev Reading := ethos.«ἦθος».«βούλευσις».«ἀνάγνωσις».«Ἀνάγνωσις»
abbrev fold := ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«δεχθεῖσαι_ἕλξεις»
abbrev read := ethos.«ἦθος».«βούλευσις».«ἀνάγνωσις».«Φάσεις».«ἀναγινώσκειν»
abbrev sourceLoop := @ethos.«ἦθος».«νουθέτησις».«φάσεις».«δεχθεῖσαι_ἐξ_ἀποκρίσεων_loop»
abbrev sourceCallback := ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«δεχθεῖσαι_ἕλξεις».closure.Insts.«CoreOpsFunctionFnTupleSharedἈπόκρισιςOptionἝλξις»

/-- A supplied response actually returns this accepted direction. This asserts
    neither constructor admission nor the truth or authority of its statement. -/
def Receives (responses : List Response) (drawn : Pull) : Prop :=
  ∃ response ∈ responses, receive response = ok (some drawn)

private theorem receives_membership (left right : List Response)
    (same : ∀ response, response ∈ left ↔ response ∈ right) (drawn : Pull) :
    Receives left drawn ↔ Receives right drawn := by
  simp only [Receives]
  constructor <;> rintro ⟨response, member, accepted⟩
  · exact ⟨response, (same response).mp member, accepted⟩
  · exact ⟨response, (same response).mpr member, accepted⟩

private theorem receives_permutation (left right : List Response)
    (permutation : left.Perm right) (drawn : Pull) :
    Receives left drawn ↔ Receives right drawn :=
  receives_membership left right (fun _ => permutation.mem_iff) drawn

private theorem receives_condition (responses : List Response) (drawn : Pull) :
    Receives responses drawn ↔
      ∃ response ∈ responses,
        response.«μέρος» = .«ΠερὶἝλξεως» ∧
        response.«ἀπόφανσις» = .«Ἀποδέχεσθαι» ∧
        statementPull response.«νουθέτησις».«λεχθέν» = ok (some drawn) := by
  simp only [Receives, received_iff]

private theorem forall_pull (p : Pull → Prop) :
    (∀ drawn, p drawn) ↔ (p .«ΠρὸςἜλλειψιν» ∧ p .«ΠρὸςὙπερβολήν») := by
  constructor
  · intro h; exact ⟨h _, h _⟩
  · rintro ⟨low, high⟩ drawn; cases drawn <;> assumption

private theorem exists_pull (p : Pull → Prop) :
    (∃ drawn, p drawn) ↔ (p .«ΠρὸςἜλλειψιν» ∨ p .«ΠρὸςὙπερβολήν») := by
  constructor
  · rintro ⟨drawn, h⟩; cases drawn
    · exact Or.inl h
    · exact Or.inr h
  · rintro (low | high)
    · exact ⟨_, low⟩
    · exact ⟨_, high⟩

private theorem support_empty (state : Accepted) :
    (∀ drawn, ¬ Supports state drawn) ↔ state = .«Οὐδεμία» := by
  cases state with
  | «Οὐδεμία» => simp [Supports]
  | «Μία» drawn => cases drawn <;> simp [Supports]
  | «Ἀμφότεραι» => simp [forall_pull, Supports]

private theorem support_singleton (state : Accepted) (drawn : Pull) :
    (∀ observed, Supports state observed ↔ observed = drawn) ↔
      state = .«Μία» drawn := by
  cases state with
  | «Οὐδεμία» => cases drawn <;> simp [Supports]
  | «Μία» present => cases present <;> cases drawn <;> simp [Supports]
  | «Ἀμφότεραι» => cases drawn <;> simp [forall_pull, Supports]

private theorem support_nonempty (state : Accepted) :
    (∃ drawn, Supports state drawn) ↔ state ≠ .«Οὐδεμία» := by
  cases state with
  | «Οὐδεμία» => simp [Supports]
  | «Μία» drawn =>
    constructor
    · intro _ equal; cases equal
    · intro _; exact ⟨drawn, rfl⟩
  | «Ἀμφότεραι» => simp [exists_pull, Supports]

private theorem support_both (state : Accepted) :
    (Supports state .«ΠρὸςἜλλειψιν» ∧ Supports state .«ΠρὸςὙπερβολήν») ↔
      state = .«Ἀμφότεραι» := by
  cases state with
  | «Οὐδεμία» => simp [Supports]
  | «Μία» drawn => cases drawn <;> simp [Supports]
  | «Ἀμφότεραι» => simp [Supports]

private def Emits {T : Type} (project : T → Result (Option Pull))
    (entries : List T) (drawn : Pull) : Prop :=
  ∃ entry ∈ entries, project entry = ok (some drawn)

private theorem emits_cons {T : Type} (project : T → Result (Option Pull))
    (entry : T) (entries : List T) (drawn : Pull) :
    Emits project (entry :: entries) drawn ↔
      project entry = ok (some drawn) ∨ Emits project entries drawn := by
  simp [Emits]

private theorem optional_insert_support (state : Accepted) (received : Option Pull) :
    ∃ next,
      (match received with
       | none => ok state
       | some drawn => insert state drawn) = ok next ∧
      ∀ observed, Supports next observed ↔
        received = some observed ∨ Supports state observed := by
  cases received with
  | none => exact ⟨state, rfl, fun _ => by simp⟩
  | some drawn =>
    obtain ⟨next, run, support⟩ := insertion_support state drawn
    exact ⟨next, run, fun observed => by simpa [eq_comm] using support observed⟩

/-- Induction follows the emitted indexed loop. Slice's bound proves the checked
    read and increment safe; callback totality is discharged for the real closure. -/
private theorem loop_support {T F : Type}
    (callback : core.ops.function.Fn F T (Option Pull)) (entries : Slice T) (project : F)
    (total : ∀ entry, ∃ received, callback.call project entry = ok received)
    (state : Accepted) (index : Usize) :
    sourceLoop callback entries project (Slice.len entries) state index ⦃ final =>
      ∀ drawn, Supports final drawn ↔ Supports state drawn ∨
        Emits (callback.call project) (entries.val.drop index.val) drawn ⦄ := by
  unfold sourceLoop ethos.«ἦθος».«νουθέτησις».«φάσεις».«δεχθεῖσαι_ἐξ_ἀποκρίσεων_loop»
  rw [loop]
  simp only
  by_cases remains : index.val < entries.val.length
  · have bound : index < Slice.len entries := by scalar_tac
    obtain ⟨entry, indexed, indexedValue⟩ :=
      spec_imp_exists (Slice.index_usize_spec entries index remains)
    obtain ⟨received, projected⟩ := total entry
    obtain ⟨nextState, inserted, support⟩ := optional_insert_support state received
    have incrementBound : index.val + (1#usize).val ≤ Usize.max := by scalar_tac
    obtain ⟨next, addition, value⟩ := spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) incrementBound)
    have successor : next.val = index.val + 1 := by simpa using value
    have bodyRun :
        ethos.«ἦθος».«νουθέτησις».«φάσεις».«δεχθεῖσαι_ἐξ_ἀποκρίσεων_loop».body
          callback entries project (Slice.len entries) state index =
          ok (cont (nextState, next)) := by
      cases received with
      | none =>
        have equal : state = nextState := by simpa only [Result.ok.injEq] using inserted
        simp only [ethos.«ἦθος».«νουθέτησις».«φάσεις».«δεχθεῖσαι_ἐξ_ἀποκρίσεων_loop».body,
          bound, ↓reduceIte, indexed, projected, bind_tc_ok, addition]
        rw [equal]
      | some drawn =>
        have insertedRun :
            ethos.«ἦθος».«νουθέτησις».«ἕλξεις».«ΔεχθεῖσαιἝλξεις».«προσθεῖναι» state drawn =
              ok nextState := inserted
        simp only [ethos.«ἦθος».«νουθέτησις».«φάσεις».«δεχθεῖσαι_ἐξ_ἀποκρίσεων_loop».body,
          bound, ↓reduceIte, indexed, projected, bind_tc_ok, insertedRun, addition]
    rw [bodyRun]
    change sourceLoop callback entries project (Slice.len entries) nextState next ⦃ final =>
      ∀ drawn, Supports final drawn ↔ Supports state drawn ∨
        Emits (callback.call project) (entries.val.drop index.val) drawn ⦄
    apply spec_mono (loop_support callback entries project total nextState next)
    intro final result drawn
    have exactSupport := result drawn
    rw [support drawn] at exactSupport
    rw [List.drop_eq_getElem_cons remains, ← indexedValue]
    simpa only [emits_cons, projected, Result.ok.injEq, Option.some.injEq,
      successor, or_assoc, or_left_comm, or_comm] using exactSupport
  · have bound : ¬ index < Slice.len entries := by scalar_tac
    simp [ethos.«ἦθος».«νουθέτησις».«φάσεις».«δεχθεῖσαι_ἐξ_ἀποκρίσεων_loop».body,
      bound, spec_ok, Emits,
      List.drop_eq_nil_of_le (by omega : entries.val.length ≤ index.val)]
termination_by entries.val.length - index.val
decreasing_by scalar_tac

/-- The entire production response fold returns normally and contains exactly
    a direction received from some actual response in the supplied finite slice. -/
theorem fold_support (brief : Brief) :
    ∃ state, fold brief = ok state ∧
      ∀ drawn, Supports state drawn ↔ Receives brief.«ἀποκρίσεις».val drawn := by
  have total : ∀ response, ∃ received, sourceCallback.call () response = ok received :=
    fun response => projection_total response
  obtain ⟨state, run, support⟩ := spec_imp_exists
    (loop_support sourceCallback brief.«ἀποκρίσεις» () total .«Οὐδεμία» 0#usize)
  refine ⟨state, run, ?_⟩
  intro drawn
  simpa [Supports, Emits, Receives, sourceCallback,
    ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«δεχθεῖσαι_ἕλξεις».closure.Insts.«CoreOpsFunctionFnTupleSharedἈπόκρισιςOptionἝλξις».call]
    using support drawn

/-- The exact support condition retains the real response's part, declaration,
    and the delivered statement's proposed direction. -/
theorem fold_accepted_iff (brief : Brief) (state : Accepted)
    (run : fold brief = ok state) (drawn : Pull) :
    Supports state drawn ↔
      ∃ response ∈ brief.«ἀποκρίσεις».val,
        response.«μέρος» = .«ΠερὶἝλξεως» ∧
        response.«ἀπόφανσις» = .«Ἀποδέχεσθαι» ∧
        statementPull response.«νουθέτησις».«λεχθέν» = ok (some drawn) := by
  obtain ⟨actual, actualRun, support⟩ := fold_support brief
  have equal : actual = state := Result.ok.inj (actualRun.symm.trans run)
  subst actual
  exact (support drawn).trans (receives_condition _ drawn)

/-- The complete fold depends on accepted-direction support, not response order,
    multiplicity, or metadata that leaves that support unchanged. -/
theorem fold_extensional (left right : Brief)
    (same : ∀ drawn, Receives left.«ἀποκρίσεις».val drawn ↔
      Receives right.«ἀποκρίσεις».val drawn) :
    fold left = fold right := by
  obtain ⟨leftState, leftRun, leftSupport⟩ := fold_support left
  obtain ⟨rightState, rightRun, rightSupport⟩ := fold_support right
  have equal : leftState = rightState := (support_extensional leftState rightState).mp
    (fun drawn => (leftSupport drawn).trans ((same drawn).trans (rightSupport drawn).symm))
  rw [leftRun, rightRun, equal]

private theorem row_total (aim : Spectrum) : ∃ virtue, row aim = ok virtue := by
  cases aim <;> exact ⟨_, rfl⟩

private theorem mean_total (virtue : Virtue) :
    ∃ aim, CorrectionAdvice.mean virtue = ok aim := by
  cases virtue <;> exact ⟨_, rfl⟩

private theorem virtue_ne (left right : Virtue) :
    core.cmp.PartialEq.ne.trait_default
      ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική».Insts.«CoreCmpPartialEqἨθική» left right =
      ok (decide (left ≠ right)) := by
  cases left <;> cases right <;> rfl

private theorem spectrum_eq (left right : Spectrum) :
    ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».Insts.«CoreCmpPartialEqἨθικὸνΦάσμα».eq left right =
      ok (decide (left = right)) := by
  cases left <;> cases right <;> rfl

/-- This relational characterization unfolds the emitted public reader itself;
    it introduces no replacement policy function. -/
private theorem reader_policy (brief : Brief) (aim : Spectrum) (state : Accepted)
    (run : fold brief = ok state) :
    (∃ result, read brief aim = ok result) ∧
    (read brief aim = ok .«ἌνευΠροτεινομένου» ↔
      row aim ≠ ok brief.«ἐρώτημα».«ἀρετή» ∨ state = .«Οὐδεμία») ∧
    (∀ drawn, read brief aim = ok (.«Ἀφέλκειν» drawn) ↔
      row aim = ok brief.«ἐρώτημα».«ἀρετή» ∧
      CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok aim ∧ state = .«Μία» drawn) ∧
    (read brief aim = ok .«Ἀφίστασθαι» ↔
      row aim = ok brief.«ἐρώτημα».«ἀρετή» ∧ state ≠ .«Οὐδεμία» ∧
      (CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» ≠ ok aim ∨ state = .«Ἀμφότεραι»)) := by
  obtain ⟨aimRow, rowRun⟩ := row_total aim
  obtain ⟨meanAim, meanRun⟩ := mean_total brief.«ἐρώτημα».«ἀρετή»
  simp only [read, ethos.«ἦθος».«βούλευσις».«ἀνάγνωσις».«Φάσεις».«ἀναγινώσκειν»,
    ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».impl.«ἐρώτημα»,
    ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».impl.«ἀρετή»,
    rowRun, meanRun, virtue_ne, spectrum_eq, run, bind_tc_ok, Result.ok.injEq]
  by_cases sameRow : brief.«ἐρώτημα».«ἀρετή» = aimRow
  · by_cases sameAim : aim = meanAim
    · cases state <;> simp [sameRow, sameAim, eq_comm]
    · cases state <;> simp [sameRow, sameAim, eq_comm]
  · have reverse : aimRow ≠ brief.«ἐρώτημα».«ἀρετή» := Ne.symm sameRow
    simp [sameRow, reverse]

/-- The actual public reader is total and follows precisely R-35's three branches.
    Selecting a pull is a reader result, not proof of admission, action, or wisdom. -/
theorem reader_exact (brief : Brief) (aim : Spectrum) :
    (∃ result, read brief aim = ok result) ∧
    (read brief aim = ok .«ἌνευΠροτεινομένου» ↔
      row aim ≠ ok brief.«ἐρώτημα».«ἀρετή» ∨
      ∀ drawn, ¬ Receives brief.«ἀποκρίσεις».val drawn) ∧
    (∀ drawn, read brief aim = ok (.«Ἀφέλκειν» drawn) ↔
      row aim = ok brief.«ἐρώτημα».«ἀρετή» ∧
      CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok aim ∧
      ∀ observed, Receives brief.«ἀποκρίσεις».val observed ↔ observed = drawn) ∧
    (read brief aim = ok .«Ἀφίστασθαι» ↔
      row aim = ok brief.«ἐρώτημα».«ἀρετή» ∧
      (∃ drawn, Receives brief.«ἀποκρίσεις».val drawn) ∧
      (CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» ≠ ok aim ∨
        (Receives brief.«ἀποκρίσεις».val .«ΠρὸςἜλλειψιν» ∧
         Receives brief.«ἀποκρίσεις».val .«ΠρὸςὙπερβολήν»))) := by
  obtain ⟨state, run, support⟩ := fold_support brief
  obtain ⟨total, none, singleton, reconsider⟩ := reader_policy brief aim state run
  have empty : state = .«Οὐδεμία» ↔
      ∀ drawn, ¬ Receives brief.«ἀποκρίσεις».val drawn := by
    rw [← support_empty state]
    simp only [support]
  have single : ∀ drawn, state = .«Μία» drawn ↔
      ∀ observed, Receives brief.«ἀποκρίσεις».val observed ↔ observed = drawn := by
    intro drawn
    rw [← support_singleton state drawn]
    simp only [support]
  have nonempty : state ≠ .«Οὐδεμία» ↔
      ∃ drawn, Receives brief.«ἀποκρίσεις».val drawn := by
    rw [← support_nonempty state]
    simp only [support]
  have both : state = .«Ἀμφότεραι» ↔
      (Receives brief.«ἀποκρίσεις».val .«ΠρὸςἜλλειψιν» ∧
       Receives brief.«ἀποκρίσεις».val .«ΠρὸςὙπερβολήν») := by
    rw [← support_both state]
    simp only [support]
  exact ⟨total, by simpa only [empty] using none,
    fun drawn => by simpa only [single] using singleton drawn,
    by simpa only [nonempty, both] using reconsider⟩

/-- Exact source-response evidence for selecting a pull. No abstract support
    token or assumption about an admitted brief replaces actual list membership. -/
theorem reader_accepted_iff (brief : Brief) (aim : Spectrum) (drawn : Pull) :
    read brief aim = ok (.«Ἀφέλκειν» drawn) ↔
      row aim = ok brief.«ἐρώτημα».«ἀρετή» ∧
      CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok aim ∧
      ∀ observed,
        (∃ response ∈ brief.«ἀποκρίσεις».val,
          response.«μέρος» = .«ΠερὶἝλξεως» ∧
          response.«ἀπόφανσις» = .«Ἀποδέχεσθαι» ∧
          statementPull response.«νουθέτησις».«λεχθέν» = ok (some observed)) ↔
        observed = drawn := by
  simpa only [receives_condition] using (reader_exact brief aim).2.2.1 drawn

/-- Equal row context and accepted support imply the same actual reader result. -/
theorem reader_extensional (left right : Brief) (aim : Spectrum)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (same : ∀ drawn, Receives left.«ἀποκρίσεις».val drawn ↔
      Receives right.«ἀποκρίσεις».val drawn) :
    read left aim = read right aim := by
  simp only [read, ethos.«ἦθος».«βούλευσις».«ἀνάγνωσις».«Φάσεις».«ἀναγινώσκειν»,
    ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».impl.«ἐρώτημα»,
    ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».impl.«ἀρετή», bind_tc_ok]
  have foldEqual :
      ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«δεχθεῖσαι_ἕλξεις» left =
      ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«δεχθεῖσαι_ἕλξεις» right :=
    fold_extensional left right same
  rw [sameRow, foldEqual]

/-- Permuting the supplied finite responses preserves the source reader. -/
theorem reader_permutation (left right : Brief) (aim : Spectrum)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (permutation : left.«ἀποκρίσεις».val.Perm right.«ἀποκρίσεις».val) :
    read left aim = read right aim :=
  reader_extensional left right aim sameRow (receives_permutation _ _ permutation)

/-- Replaying responses adds no support. Both slices already carry their finite
    length bounds; this does not assert acceptance by the Rust brief constructor. -/
theorem reader_replay (original replayed : Brief) (aim : Spectrum)
    (sameRow : original.«ἐρώτημα».«ἀρετή» = replayed.«ἐρώτημα».«ἀρετή»)
    (sameMembers : ∀ response, response ∈ original.«ἀποκρίσεις».val ↔
      response ∈ replayed.«ἀποκρίσεις».val) :
    read original aim = read replayed aim :=
  reader_extensional original replayed aim sameRow (receives_membership _ _ sameMembers)

/-- info: 'Ethos.Verification.ResponseReader.fold_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_support

/-- info: 'Ethos.Verification.ResponseReader.fold_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_accepted_iff

/-- info: 'Ethos.Verification.ResponseReader.fold_extensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_extensional

/-- info: 'Ethos.Verification.ResponseReader.reader_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reader_exact

/-- info: 'Ethos.Verification.ResponseReader.reader_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reader_accepted_iff

/-- info: 'Ethos.Verification.ResponseReader.reader_extensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reader_extensional

/-- info: 'Ethos.Verification.ResponseReader.reader_permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reader_permutation

/-- info: 'Ethos.Verification.ResponseReader.reader_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reader_replay

end Ethos.Verification.ResponseReader
