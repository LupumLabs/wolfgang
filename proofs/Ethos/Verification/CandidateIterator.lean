import Ethos.Verification.ResponseReader

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.CandidateIterator

open Ethos.Verification.Correction
open Ethos.Verification.AcceptedPulls
open Ethos.Verification.ResponseReader (Brief Receives)

abbrev Cursor := ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator
abbrev Remainder := ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateRemainder
abbrev construct := ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«προτεινόμενα»
abbrev make := ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.new
abbrev pop := ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateRemainder.pop
abbrev step := ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.Insts.«CoreIterTraitsIteratorIteratorPairἨθικὸνΦάσμαἝλξις».next
abbrev hint := ethos.«ἦθος».«νουθέτησις».«προτεινόμενα».CandidateIterator.Insts.«CoreIterTraitsIteratorIteratorPairἨθικὸνΦάσμαἝλξις».size_hint
abbrev catalogueIndex := ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».catalogue_index

/-- Observations of the actual iterator's next result and returned owned state,
    ending at its first None. Constructor theorems prove this relation holds;
    no successful traversal is assumed. -/
inductive Run {S A : Type} (next : S → Result (Option A × S)) :
    S → List A → S → Prop where
  | nil {before after} (observed : next before = ok (none, after)) :
      Run next before [] after
  | cons {before after final item items}
      (observed : next before = ok (some item, after))
      (remaining : Run next after items final) :
      Run next before (item :: items) final

private theorem run_unique {S A : Type} (next : S → Result (Option A × S))
    {start : S} {leftItems rightItems : List A} {leftEnd rightEnd : S}
    (left : Run next start leftItems leftEnd)
    (right : Run next start rightItems rightEnd) :
    leftItems = rightItems ∧ leftEnd = rightEnd := by
  induction left generalizing rightItems rightEnd with
  | nil observed =>
    cases right with
    | nil other =>
      exact ⟨rfl, (Prod.mk.inj (Result.ok.inj (observed.symm.trans other))).2⟩
    | cons other remaining =>
      have impossible := (Prod.mk.inj (Result.ok.inj (observed.symm.trans other))).1
      cases impossible
  | @cons before after final item items observed remaining ih =>
    cases right with
    | nil other =>
      have impossible := (Prod.mk.inj (Result.ok.inj (observed.symm.trans other))).1
      cases impossible
    | @cons _ otherAfter otherEnd otherItem otherItems otherObserved otherRemaining =>
      have same := Prod.mk.inj (Result.ok.inj (observed.symm.trans otherObserved))
      have itemEqual : item = otherItem := Option.some.inj same.1
      have stateEqual : after = otherAfter := same.2
      subst otherItem
      subst otherAfter
      obtain ⟨itemsEqual, finalEqual⟩ := ih otherRemaining
      exact ⟨congrArg (List.cons item) itemsEqual, finalEqual⟩

private theorem make_state (virtue : Virtue) (accepted : Accepted) :
    ∃ mean, make virtue accepted = ok ⟨mean, .Unread accepted⟩ ∧
      CorrectionAdvice.mean virtue = ok mean ∧ row mean = ok virtue := by
  cases virtue <;> exact ⟨_, rfl, rfl, rfl⟩

/-- The actual next method returns precisely the source pop's item and owned
    remainder, preserving the stored label. No source lifetime is modeled. -/
theorem next_back_state (cursor : Cursor) :
    ∃ drawn remainder, pop cursor.remainder = ok (drawn, remainder) ∧
      step cursor = ok (drawn.map (fun pull => (cursor.«τέλος», pull)),
        ⟨cursor.«τέλος», remainder⟩) := by
  obtain ⟨mean, remainder⟩ := cursor
  cases remainder with
  | Unread accepted => cases accepted <;> exact ⟨_, _, rfl, rfl⟩
  | Last drawn => cases drawn <;> exact ⟨_, _, rfl, rfl⟩
  | Exhausted => exact ⟨_, _, rfl, rfl⟩

/-- Exact observable hints retain the unread empty padding, not just support size. -/
theorem size_hint_exact (mean : Spectrum) (accepted : Accepted) (last : Option Pull) :
    hint ⟨mean, .Unread accepted⟩ = ok (0#usize, some 2#usize) ∧
      hint ⟨mean, .Last last⟩ = ok (0#usize, some 1#usize) ∧
      hint ⟨mean, .Exhausted⟩ = ok (0#usize, some 0#usize) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exhaustion is an absorbing owned state, so repeated next calls stay None. -/
theorem exhausted_fixed (mean : Spectrum) :
    step ⟨mean, .Exhausted⟩ = ok (none, ⟨mean, .Exhausted⟩) := by
  rfl

private theorem unread_run (mean : Spectrum) (accepted : Accepted) :
    ∃ slots, enumerate accepted = ok slots ∧
      Run step ⟨mean, .Unread accepted⟩
        ((slots.val.filterMap id).map (fun pull => (mean, pull)))
        ⟨mean, .Exhausted⟩ := by
  cases accepted with
  | «Οὐδεμία» => exact ⟨_, rfl, .nil rfl⟩
  | «Μία» drawn => exact ⟨_, rfl, .cons rfl (.nil rfl)⟩
  | «Ἀμφότεραι» => exact ⟨_, rfl, .cons rfl (.cons rfl (.nil rfl))⟩

/-- Every modeled owned state terminates, and its exact source hint bounds its
    remaining yields, including the empty padding retained by Last none. -/
theorem size_hint_bounds (cursor : Cursor) :
    ∃ upper items, hint cursor = ok (0#usize, some upper) ∧
      Run step cursor items ⟨cursor.«τέλος», .Exhausted⟩ ∧ items.length ≤ upper.val := by
  obtain ⟨mean, remainder⟩ := cursor
  cases remainder with
  | Unread accepted =>
    obtain ⟨slots, slotsRun, _, _, bound⟩ := enumeration_support accepted
    obtain ⟨observedSlots, observedRun, run⟩ := unread_run mean accepted
    have equal : observedSlots = slots := Result.ok.inj (observedRun.symm.trans slotsRun)
    subst observedSlots
    refine ⟨2#usize, _, rfl, run, ?_⟩
    simpa using bound
  | Last drawn =>
    cases drawn with
    | none => exact ⟨1#usize, [], rfl, .nil rfl, by simp⟩
    | some drawn => exact ⟨1#usize, [(mean, drawn)], rfl, .cons rfl (.nil rfl), by simp⟩
  | Exhausted => exact ⟨0#usize, [], rfl, .nil rfl, by simp⟩

private theorem filter_map_id_membership {T : Type} (values : List (Option T)) (item : T) :
    item ∈ values.filterMap id ↔ some item ∈ values := by
  induction values with
  | nil => simp
  | cons head tail ih => cases head <;> simp_all

private theorem pair_membership (mean label : Spectrum) (drawn : Pull) (pulls : List Pull) :
    (label, drawn) ∈ pulls.map (fun pull => (mean, pull)) ↔
      label = mean ∧ drawn ∈ pulls := by
  simp [List.mem_map, Prod.mk.injEq, eq_comm, and_comm]

/-- The public constructor eagerly folds the actual responses and derives its
    stored mean from the question row. Freely constructed records need not do so. -/
theorem constructor_state (brief : Brief) :
    ∃ mean accepted, construct brief = ok ⟨mean, .Unread accepted⟩ ∧
      CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok mean ∧
      row mean = ok brief.«ἐρώτημα».«ἀρετή» ∧
      ResponseReader.fold brief = ok accepted ∧
      ∀ drawn, Supports accepted drawn ↔ Receives brief.«ἀποκρίσεις».val drawn := by
  obtain ⟨accepted, folded, support⟩ := ResponseReader.fold_support brief
  obtain ⟨mean, made, meanRun, rowRun⟩ := make_state brief.«ἐρώτημα».«ἀρετή» accepted
  refine ⟨mean, accepted, ?_, meanRun, rowRun, folded, support⟩
  have foldRun : ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«δεχθεῖσαι_ἕλξεις» brief =
      ok accepted := folded
  simp only [construct, ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«προτεινόμενα»,
    ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».candidate_cursor,
    ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».impl.«ἀρετή», bind_tc_ok, foldRun]
  exact made

/-- The actual constructor/next transitions enumerate exactly mean/received-pull
    pairs once, in at most two yields, followed by permanent None. Run is proved
    here and unique, never an assumed successful traversal. -/
theorem constructor_enumeration (brief : Brief) :
    ∃ (mean : Spectrum) (cursor : Cursor) (items : List (Spectrum × Pull)) (final : Cursor),
      construct brief = ok cursor ∧
      CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok mean ∧
      Run step cursor items final ∧ final = ⟨mean, .Exhausted⟩ ∧
      step final = ok (none, final) ∧
      (∀ label drawn, (label, drawn) ∈ items ↔
        label = mean ∧ Receives brief.«ἀποκρίσεις».val drawn) ∧
      (items.map Prod.snd).Nodup ∧ items.length ≤ 2 ∧
      (∀ otherItems otherFinal, Run step cursor otherItems otherFinal →
        otherItems = items ∧ otherFinal = final) := by
  obtain ⟨mean, accepted, created, meanRun, _, _, support⟩ := constructor_state brief
  obtain ⟨slots, slotsRun, slotsSupport, noDuplicates, bound⟩ := enumeration_support accepted
  obtain ⟨observedSlots, observedRun, run⟩ := unread_run mean accepted
  have equal : observedSlots = slots := Result.ok.inj (observedRun.symm.trans slotsRun)
  subst observedSlots
  let items := (slots.val.filterMap id).map (fun pull => (mean, pull))
  let final : Cursor := ⟨mean, .Exhausted⟩
  refine ⟨mean, ⟨mean, .Unread accepted⟩, items, final, created, meanRun, run, rfl,
    exhausted_fixed mean, ?_, ?_, ?_, ?_⟩
  · intro label drawn
    rw [show (label, drawn) ∈ items ↔ label = mean ∧ drawn ∈ slots.val.filterMap id from
      pair_membership mean label drawn _]
    rw [filter_map_id_membership, slotsSupport drawn, support drawn]
  · simpa [items, List.map_map, Function.comp_def] using noDuplicates
  · simpa [items] using bound
  · intro otherItems otherFinal otherRun
    obtain ⟨itemsEqual, finalEqual⟩ := run_unique step run otherRun
    exact ⟨itemsEqual.symm, finalEqual.symm⟩

/-- Opposed actual receipts yield excess before deficiency. This is pull order;
    strict effective catalogue-index agreement has the separate triad premise below. -/
theorem opposed_order (brief : Brief)
    (excess : Receives brief.«ἀποκρίσεις».val .«ΠρὸςὙπερβολήν»)
    (deficiency : Receives brief.«ἀποκρίσεις».val .«ΠρὸςἜλλειψιν») :
    ∃ mean, construct brief = ok ⟨mean, .Unread .«Ἀμφότεραι»⟩ ∧
      CorrectionAdvice.mean brief.«ἐρώτημα».«ἀρετή» = ok mean ∧
      Run step ⟨mean, .Unread .«Ἀμφότεραι»⟩
        [(mean, .«ΠρὸςὙπερβολήν»), (mean, .«ΠρὸςἜλλειψιν»)]
        ⟨mean, .Exhausted⟩ := by
  obtain ⟨mean, accepted, created, meanRun, _, _, support⟩ := constructor_state brief
  have equal : accepted = .«Ἀμφότεραι» := (support_extensional accepted .«Ἀμφότεραι»).mp
    (fun drawn => by
      cases drawn <;> simp only [Supports] <;>
        exact ⟨fun _ => True.intro, fun _ => (support _).mpr (by assumption)⟩)
  subst accepted
  exact ⟨mean, created, meanRun, .cons rfl (.cons rfl (.nil rfl))⟩

/-- On an actual triad, the canonical pulls agree with the real effective-aim
    catalogue indices. Justice's dyad is excluded, not supplied a fictional order. -/
theorem catalogue_index_order (virtue : Virtue) (hasTriad : triad virtue ≠ ok none) :
    ∃ mean excess deficiency firstIndex secondIndex,
      CorrectionAdvice.mean virtue = ok mean ∧
      CorrectionAdvice.effective mean (some .«ΠρὸςὙπερβολήν») = ok (some excess) ∧
      CorrectionAdvice.effective mean (some .«ΠρὸςἜλλειψιν») = ok (some deficiency) ∧
      catalogueIndex excess = ok firstIndex ∧ catalogueIndex deficiency = ok secondIndex ∧
      firstIndex.val < secondIndex.val := by
  cases virtue <;>
    first
    | exact (hasTriad rfl).elim
    | exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl,
        by simp only [U8.cast_Usize_val_eq]; decide⟩

/-- Identical question row and actual received support produce the identical
    owned iterator, preserving all subsequent source next/hint observations. -/
theorem constructor_extensional (left right : Brief)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (same : ∀ drawn, Receives left.«ἀποκρίσεις».val drawn ↔
      Receives right.«ἀποκρίσεις».val drawn) :
    construct left = construct right := by
  have foldEqual :
      ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«δεχθεῖσαι_ἕλξεις» left =
      ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«δεχθεῖσαι_ἕλξεις» right :=
    ResponseReader.fold_extensional left right same
  simp only [construct, ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».«προτεινόμενα»,
    ethos.«ἦθος».«νουθέτησις».«φάσεις».«Φάσεις».candidate_cursor,
    ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».impl.«ἀρετή», bind_tc_ok]
  rw [sameRow, foldEqual]

private theorem receives_membership (left right : List AcceptedResponse.Response)
    (same : ∀ response, response ∈ left ↔ response ∈ right) (drawn : Pull) :
    Receives left drawn ↔ Receives right drawn := by
  simp only [Receives]
  constructor <;> rintro ⟨response, member, received⟩
  · exact ⟨response, (same response).mp member, received⟩
  · exact ⟨response, (same response).mpr member, received⟩

/-- Response permutation preserves the entire owned iterator value. -/
theorem constructor_permutation (left right : Brief)
    (sameRow : left.«ἐρώτημα».«ἀρετή» = right.«ἐρώτημα».«ἀρετή»)
    (permutation : left.«ἀποκρίσεις».val.Perm right.«ἀποκρίσεις».val) :
    construct left = construct right :=
  constructor_extensional left right sameRow
    (receives_membership _ _ (fun _ => permutation.mem_iff))

/-- Replay preserving response membership preserves construction, not a claim
    that duplicate responses pass Rust brief admission. -/
theorem constructor_replay (original replayed : Brief)
    (sameRow : original.«ἐρώτημα».«ἀρετή» = replayed.«ἐρώτημα».«ἀρετή»)
    (sameMembers : ∀ response, response ∈ original.«ἀποκρίσεις».val ↔
      response ∈ replayed.«ἀποκρίσεις».val) :
    construct original = construct replayed :=
  constructor_extensional original replayed sameRow (receives_membership _ _ sameMembers)

/-- info: 'Ethos.Verification.CandidateIterator.next_back_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_back_state

/-- info: 'Ethos.Verification.CandidateIterator.size_hint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms size_hint_exact

/-- info: 'Ethos.Verification.CandidateIterator.exhausted_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exhausted_fixed

/-- info: 'Ethos.Verification.CandidateIterator.size_hint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms size_hint_bounds

/-- info: 'Ethos.Verification.CandidateIterator.constructor_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructor_state

/-- info: 'Ethos.Verification.CandidateIterator.constructor_enumeration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constructor_enumeration

/-- info: 'Ethos.Verification.CandidateIterator.opposed_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opposed_order

/-- info: 'Ethos.Verification.CandidateIterator.catalogue_index_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms catalogue_index_order

/-- info: 'Ethos.Verification.CandidateIterator.constructor_extensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constructor_extensional

/-- info: 'Ethos.Verification.CandidateIterator.constructor_permutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constructor_permutation

/-- info: 'Ethos.Verification.CandidateIterator.constructor_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constructor_replay

end Ethos.Verification.CandidateIterator
