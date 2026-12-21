import Ethos.Verification.QuestionCompatibility

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Ethos.Verification.BriefAdmission

open Ethos.Verification.QuestionCompatibility

abbrev Part := ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Μέρος»
abbrev Validation := core.result.Result Unit DomainError
abbrev sourceScan := @ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις»
abbrev sourceScanLoop := @ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop»
abbrev sourceScanBody := @ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body
abbrev sourceCollect := @ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις»
abbrev sourceCollectLoop := @ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις_loop»
abbrev sourceCollectBody := @ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις_loop».body
abbrev sourceIdentity := @ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«ταὐτὸν_κατὰ_λεχθέν»

/-- Function-valued callbacks instantiate the emitted `Fn` dictionaries. -/
abbrev scan {T : Type} (same : T × T → Result Bool) (previous : Slice T) (current : T) :=
  sourceScan (BuiltinFn _ _) previous current same

abbrev collect {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor : I) (validate : T → Result Validation) (same : T × T → Result Bool)
    (part : T → Result Part) :=
  sourceCollect iterator (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _)
    cursor validate same part

abbrev collectLoop {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor : I)
    (validate : T → Result Validation) (same : T × T → Result Bool)
    (part : T → Result Part) (accepted : alloc.vec.Vec T) :=
  sourceCollectLoop iterator (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _)
    cursor validate same part accepted

/-- Extensional admission conditions. Pairwise orientation is earlier to later;
    no symmetry, transitivity, reflexivity, or equality quotient is assumed. -/
def Admitted {T : Type} (validate : T → Result Validation)
    (same : T × T → Result Bool) (entries : List T) : Prop :=
  (∀ entry ∈ entries, validate entry = ok (.Ok ())) ∧
    entries.Pairwise (fun previous current => same (previous, current) = ok false)

/-- Exactly these successful `next` calls, with no request after the last one.
    This is the premise used for refusal before an arbitrary iterator tail. -/
inductive Prefix {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T) :
    I → List T → I → Prop where
  | nil (cursor : I) : Prefix iterator cursor [] cursor
  | cons {cursor next final : I} {entry : T} {rest : List T}
      (run : iterator.next cursor = ok (some entry, next))
      (tail : Prefix iterator next rest final) :
      Prefix iterator cursor (entry :: rest) final

/-- A complete finite sequence of successful `next` calls, including exhaustion.
    It asserts no authentication, lifetime, or physical allocation property. -/
inductive Traverses {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T) :
    I → List T → Prop where
  | nil {cursor next : I} (run : iterator.next cursor = ok (none, next)) :
      Traverses iterator cursor []
  | cons {cursor next : I} {entry : T} {rest : List T}
      (run : iterator.next cursor = ok (some entry, next))
      (tail : Traverses iterator next rest) :
      Traverses iterator cursor (entry :: rest)

/-- Source relevance, before duplicate identity is consulted. -/
def Relevant (question : Question) (response : Response) : Prop :=
  StatementCompatible question response.«νουθέτησις».«λεχθέν» ∧
    response.«νουθέτησις».«στάσις».«ἐρώτημα».«πράξας» = question.«πράξας»

theorem relevance_accepted_iff (question : Question) (response : Response) :
    responseCheck response question = ok (.Ok ()) ↔ Relevant question response :=
  response_accepted_iff response question

/-- A statement refusal precedes the original-subject refusal. Its error carries
    no input index; traversal theorems supply that witness separately. -/
theorem relevance_error_iff (question : Question) (response : Response) (error : DomainError) :
    responseCheck response question = ok (.Err error) ↔
      check question response.«νουθέτησις».«λεχθέν» = ok (.Err error) ∨
        (StatementCompatible question response.«νουθέτησις».«λεχθέν» ∧
          response.«νουθέτησις».«στάσις».«ἐρώτημα».«πράξας» ≠ question.«πράξας» ∧
          error = .«ἈλλότριοςΠράξας») := by
  obtain ⟨result, checked⟩ := statement_total question response.«νουθέτησις».«λεχθέν»
  rw [← statement_accepted_iff, response_factorization, checked, bind_tc_ok]
  cases result with
  | Err failure => simp [eq_comm]
  | Ok value =>
    cases value
    by_cases same : response.«νουθέτησις».«στάσις».«ἐρώτημα».«πράξας» = question.«πράξας»
    · simp [same]
    · simp [same, eq_comm]

noncomputable section
open Classical

abbrev responseSame (statementSame : Statement × Statement → Result Bool)
    (pair : Response × Response) :=
  sourceIdentity (BuiltinFn _ _) pair.1 pair.2 statementSame

private theorem key_eq (previous current : Key) :
    keyEq previous current = ok (decide (previous = current)) := by
  change ok (previous == current) = _
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem part_eq (previous current : Part) :
    ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Μέρος».Insts.«CoreCmpPartialEqΜέρος».eq
      previous current = ok (decide (previous = current)) := by
  cases previous <;> cases current <;> simp [
    ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Μέρος».Insts.«CoreCmpPartialEqΜέρος».eq,
    ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Μέρος».read_discriminant]

/-- The actual identity envelope calls the statement comparator only after the
    speaker check, and checks the part only after a positive statement result. -/
theorem identity_factorization (statementSame : Statement × Statement → Result Bool)
    (previous current : Response) :
    responseSame statementSame (previous, current) =
      (if previous.«νουθέτησις».«νουθετῶν» = current.«νουθέτησις».«νουθετῶν» then do
        let matched ← statementSame (previous.«νουθέτησις».«λεχθέν», current.«νουθέτησις».«λεχθέν»)
        if matched then ok (decide (previous.«μέρος» = current.«μέρος»)) else ok false
       else ok false) := by
  simp only [responseSame, sourceIdentity,
    ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«ταὐτὸν_κατὰ_λεχθέν»,
    ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«νουθετῶν»,
    ethos.«ἦθος».«νουθέτησις».«παράδοσις».«Νουθέτησις».impl.«νουθετῶν»,
    ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«λεχθέν»,
    ethos.«ἦθος».«νουθέτησις».«παράδοσις».«Νουθέτησις».impl.«λεχθέν»,
    ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».impl.«μέρος»,
    key_eq, part_eq, bind_tc_ok, decide_eq_true_eq, BuiltinFn]

/-- Exact same-source key relative to the actual statement comparison; stance,
    grounds, and original considered row are outside this key. -/
theorem identity_true_iff (statementSame : Statement × Statement → Result Bool)
    (previous current : Response) :
    responseSame statementSame (previous, current) = ok true ↔
      previous.«νουθέτησις».«νουθετῶν» = current.«νουθέτησις».«νουθετῶν» ∧
      statementSame (previous.«νουθέτησις».«λεχθέν», current.«νουθέτησις».«λεχθέν») = ok true ∧
      previous.«μέρος» = current.«μέρος» := by
  rw [identity_factorization]
  by_cases speaker : previous.«νουθέτησις».«νουθετῶν» = current.«νουθέτησις».«νουθετῶν»
  · simp only [speaker, if_pos]
    cases run : statementSame (previous.«νουθέτησις».«λεχθέν», current.«νουθέτησις».«λεχθέν») with
    | fail error => simp
    | div => simp
    | ok matched => cases matched <;> simp
  · simp [speaker]

/-- Distinct speakers cannot duplicate each other, without invoking any
    statement comparison or assuming its totality. -/
theorem distinct_speakers (statementSame : Statement × Statement → Result Bool)
    (previous current : Response)
    (different : previous.«νουθέτησις».«νουθετῶν» ≠ current.«νουθέτησις».«νουθετῶν») :
    responseSame statementSame (previous, current) = ok false := by
  simp [identity_factorization, different]

private theorem scan_unroll {T : Type} (same : T × T → Result Bool)
    (previous : Slice T) (current : T) (index : Usize) :
    sourceScanLoop (BuiltinFn _ _) previous current same index =
      (match sourceScanBody (BuiltinFn _ _) previous current same index with
       | ok (done final) => ok final
       | ok (cont next) => sourceScanLoop (BuiltinFn _ _) previous current same next
       | fail error => fail error
       | div => div) := by
  unfold sourceScanLoop ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop»
  rw [loop]
  unfold sourceScanBody
  cases run : ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body
      (BuiltinFn _ _) previous current same index with
  | fail error => rfl
  | div => rfl
  | ok control => cases control <;> rfl

private theorem scan_suffix {T : Type} (same : T × T → Result Bool)
    (previous : Slice T) (current : T)
    (total : ∀ entry ∈ previous.val, ∃ matched, same (entry, current) = ok matched)
    (index : Usize) :
    sourceScanLoop (BuiltinFn _ _) previous current same index =
      ok ((previous.val.drop index.val).any (fun entry => decide (same (entry, current) = ok true))) := by
  rw [scan_unroll]
  by_cases remains : index.val < previous.val.length
  · have bound : index < Slice.len previous := by scalar_tac
    obtain ⟨entry, indexed, value⟩ := spec_imp_exists (Slice.index_usize_spec previous index remains)
    have member : entry ∈ previous.val := by rw [value]; exact List.getElem_mem remains
    obtain ⟨matched, compared⟩ := total entry member
    obtain ⟨next, addition, nextValue⟩ := spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have successor : next.val = index.val + 1 := by simpa using nextValue
    have bodyRun : sourceScanBody (BuiltinFn _ _) previous current same index =
        ok (if matched then done true else cont next) := by
      cases matched <;> simp [sourceScanBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body,
        bound, indexed, compared, BuiltinFn, bind_tc_ok, addition]
    rw [bodyRun]
    rw [List.drop_eq_getElem_cons remains, ← value]
    cases matched with
    | true => simp [compared]
    | false =>
      simpa [compared, successor] using scan_suffix same previous current total next
  · have bound : ¬ index < Slice.len previous := by scalar_tac
    simp [sourceScanBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body,
      bound, List.drop_eq_nil_of_le (by omega : previous.val.length ≤ index.val)]
termination_by previous.val.length - index.val
decreasing_by scalar_tac

/-- Exact prior-to-current scan. The sole callback premise says these actual
    calls terminate normally; it assumes no mathematical equality relation. -/
theorem scan_exact {T : Type} (same : T × T → Result Bool) (previous : Slice T) (current : T)
    (total : ∀ entry ∈ previous.val, ∃ matched, same (entry, current) = ok matched) :
    scan same previous current =
      ok (previous.val.any (fun entry => decide (same (entry, current) = ok true))) := by
  simpa [scan, sourceScan, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις»] using
    scan_suffix same previous current total 0#usize

private theorem scan_false_suffix {T : Type} (same : T × T → Result Bool)
    (previous : Slice T) (current : T) (index : Usize) :
    sourceScanLoop (BuiltinFn _ _) previous current same index = ok false ↔
      ∀ entry ∈ previous.val.drop index.val, same (entry, current) = ok false := by
  rw [scan_unroll]
  by_cases remains : index.val < previous.val.length
  · have bound : index < Slice.len previous := by scalar_tac
    obtain ⟨entry, indexed, value⟩ := spec_imp_exists (Slice.index_usize_spec previous index remains)
    obtain ⟨next, addition, nextValue⟩ := spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have successor : next.val = index.val + 1 := by simpa using nextValue
    rw [List.drop_eq_getElem_cons remains, ← value]
    cases compared : same (entry, current) with
    | fail error =>
      simp [sourceScanBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body,
        bound, indexed, BuiltinFn, compared]
    | div =>
      simp [sourceScanBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body,
        bound, indexed, BuiltinFn, compared]
    | ok matched =>
      cases matched with
      | true =>
        simp [sourceScanBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body,
          bound, indexed, BuiltinFn, compared]
      | false =>
        simpa [sourceScanBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body,
          bound, indexed, BuiltinFn, compared, addition, successor] using
          scan_false_suffix same previous current next
  · have bound : ¬ index < Slice.len previous := by scalar_tac
    simp [sourceScanBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body,
      bound, List.drop_eq_nil_of_le (by omega : previous.val.length ≤ index.val)]
termination_by previous.val.length - index.val
decreasing_by scalar_tac

/-- Normal absence is exactly all actual comparisons returning false. No
    callback-totality premise is needed in either direction. -/
theorem scan_false_iff {T : Type} (same : T × T → Result Bool) (previous : Slice T) (current : T) :
    scan same previous current = ok false ↔ ∀ entry ∈ previous.val, same (entry, current) = ok false := by
  simpa [scan, sourceScan, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις»] using
    scan_false_suffix same previous current 0#usize

theorem scan_true_iff {T : Type} (same : T × T → Result Bool) (previous : Slice T) (current : T)
    (total : ∀ entry ∈ previous.val, ∃ matched, same (entry, current) = ok matched) :
    scan same previous current = ok true ↔ ∃ entry ∈ previous.val, same (entry, current) = ok true := by
  rw [scan_exact same previous current total]
  simp

private theorem scan_hit_suffix {T : Type} (same : T × T → Result Bool)
    (previous : Slice T) (current : T) (before : List T) (witness : T) (after : List T)
    (index : Usize) (suffix : previous.val.drop index.val = before ++ witness :: after)
    (misses : ∀ entry ∈ before, same (entry, current) = ok false)
    (hit : same (witness, current) = ok true) :
    sourceScanLoop (BuiltinFn _ _) previous current same index = ok true := by
  have remains : index.val < previous.val.length := by
    have lengths := congrArg List.length suffix
    simp only [List.length_drop, List.length_append, List.length_cons] at lengths
    omega
  have bound : index < Slice.len previous := by scalar_tac
  obtain ⟨entry, indexed, value⟩ := spec_imp_exists (Slice.index_usize_spec previous index remains)
  rw [List.drop_eq_getElem_cons remains, ← value] at suffix
  cases before with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at suffix
    obtain ⟨rfl, _⟩ := suffix
    rw [scan_unroll]
    simp [sourceScanBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body,
      bound, indexed, BuiltinFn, hit]
  | cons earlier rest =>
    simp only [List.cons_append, List.cons.injEq] at suffix
    obtain ⟨rfl, following⟩ := suffix
    obtain ⟨next, addition, nextValue⟩ := spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have successor : next.val = index.val + 1 := by simpa using nextValue
    have nextSuffix : previous.val.drop next.val = rest ++ witness :: after := by
      simpa [successor] using following
    have miss := misses entry (by simp)
    have bodyRun : sourceScanBody (BuiltinFn _ _) previous current same index = ok (cont next) := by
      simp [sourceScanBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις_loop».body,
        bound, indexed, BuiltinFn, miss, addition]
    rw [scan_unroll, bodyRun]
    exact scan_hit_suffix same previous current rest witness after next nextSuffix
      (fun old member => misses old (by simp [member])) hit
termination_by before.length
decreasing_by simp_all

/-- Only the false comparison prefix and its first true hit are required.
    Comparisons against every later prior entry may fail or diverge. -/
theorem scan_first_match {T : Type} (same : T × T → Result Bool)
    (previous : Slice T) (current : T) (before : List T) (witness : T) (after : List T)
    (order : previous.val = before ++ witness :: after)
    (misses : ∀ entry ∈ before, same (entry, current) = ok false)
    (hit : same (witness, current) = ok true) :
    scan same previous current = ok true := by
  simpa [scan, sourceScan, ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις»] using
    scan_hit_suffix same previous current before witness after 0#usize (by simpa using order) misses hit

private theorem admitted_snoc {T : Type} (validate : T → Result Validation)
    (same : T × T → Result Bool) (entries : List T) (entry : T) :
    Admitted validate same (entries ++ [entry]) ↔
      Admitted validate same entries ∧ validate entry = ok (.Ok ()) ∧
        ∀ previous ∈ entries, same (previous, entry) = ok false := by
  simp only [Admitted, List.mem_append, List.mem_singleton,
    List.pairwise_append, List.pairwise_singleton]
  aesop

private theorem collect_unroll {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor : I) (validate : T → Result Validation) (same : T × T → Result Bool)
    (part : T → Result Part) (accepted : alloc.vec.Vec T) :
    collectLoop iterator cursor validate same part accepted =
      (match sourceCollectBody iterator (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _)
          validate same part cursor accepted with
       | ok (done final) => ok final
       | ok (cont (next, extended)) => collectLoop iterator next validate same part extended
       | fail error => fail error
       | div => div) := by
  unfold collectLoop sourceCollectLoop ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις_loop»
  rw [loop]
  dsimp only
  unfold sourceCollectBody
  cases run : ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις_loop».body
      iterator (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _)
      validate same part cursor accepted with
  | fail error => rfl
  | div => rfl
  | ok control => cases control with
    | done final => rfl
    | cont state => cases state; rfl

/-- Exhaustion calls no validator, comparator, or part projector. -/
theorem exhausted {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor next : I) (validate : T → Result Validation) (same : T × T → Result Bool)
    (part : T → Result Part) (accepted : alloc.vec.Vec T)
    (run : iterator.next cursor = ok (none, next)) :
    collectLoop iterator cursor validate same part accepted = ok (.Ok accepted) := by
  rw [collect_unroll]
  simp [sourceCollectBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις_loop».body,
    run, bind_tc_ok]

/-- A relevance refusal needs no comparison, part, allocation, or iterator-tail
    premise, even when the current response would also duplicate a prior one. -/
theorem relevance_before_duplicate {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor next : I) (entry : T) (validate : T → Result Validation)
    (same : T × T → Result Bool) (part : T → Result Part) (accepted : alloc.vec.Vec T)
    (error : DomainError) (run : iterator.next cursor = ok (some entry, next))
    (refused : validate entry = ok (.Err error)) :
    collectLoop iterator cursor validate same part accepted = ok (.Err error) := by
  rw [collect_unroll]
  simp [sourceCollectBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις_loop».body,
    run, BuiltinFn, refused, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- A duplicate reads this current part and returns exactly the accepted-prefix
    length. It does not push or request a following input. -/
theorem duplicate_payload {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor next : I) (entry : T) (validate : T → Result Validation)
    (same : T × T → Result Bool) (part : T → Result Part) (accepted : alloc.vec.Vec T)
    (currentPart : Part) (run : iterator.next cursor = ok (some entry, next))
    (valid : validate entry = ok (.Ok ()))
    (duplicate : scan same (alloc.vec.Vec.deref accepted) entry = ok true)
    (projected : part entry = ok currentPart) :
    collectLoop iterator cursor validate same part accepted =
      ok (.Err (.«ΔιπλῆἈπόκρισις» (alloc.vec.Vec.len accepted) currentPart)) := by
  rw [collect_unroll]
  change sourceScan (BuiltinFn _ _) (alloc.vec.Vec.deref accepted) entry same = ok true at duplicate
  simp only [sourceScan, BuiltinFn] at duplicate
  simp [sourceCollectBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις_loop».body,
    run, BuiltinFn, valid, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    duplicate, projected]

private theorem append_step {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor next : I) (entry : T) (validate : T → Result Validation)
    (same : T × T → Result Bool) (part : T → Result Part)
    (accepted extended : alloc.vec.Vec T) (run : iterator.next cursor = ok (some entry, next))
    (valid : validate entry = ok (.Ok ()))
    (fresh : scan same (alloc.vec.Vec.deref accepted) entry = ok false)
    (pushed : alloc.vec.Vec.push accepted entry = ok extended) :
    collectLoop iterator cursor validate same part accepted =
      collectLoop iterator next validate same part extended := by
  rw [collect_unroll]
  change sourceScan (BuiltinFn _ _) (alloc.vec.Vec.deref accepted) entry same = ok false at fresh
  simp only [sourceScan, BuiltinFn] at fresh
  simp [sourceCollectBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις_loop».body,
    run, BuiltinFn, valid, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    fresh, pushed]

private theorem builtin_call {A B : Type} (f : A → Result B) (input : A) :
    (BuiltinFn A B).call f input = f input := rfl

private theorem step_success_iff {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor next : I) (entry : T) (validate : T → Result Validation)
    (same : T × T → Result Bool) (part : T → Result Part)
    (accepted result : alloc.vec.Vec T) (run : iterator.next cursor = ok (some entry, next)) :
    collectLoop iterator cursor validate same part accepted = ok (.Ok result) ↔
      validate entry = ok (.Ok ()) ∧ scan same (alloc.vec.Vec.deref accepted) entry = ok false ∧
        ∃ extended, alloc.vec.Vec.push accepted entry = ok extended ∧
          collectLoop iterator next validate same part extended = ok (.Ok result) := by
  rw [collect_unroll]
  simp only [sourceCollectBody, ethos.«ἦθος».«νουθέτησις».«φάσεις».«συλλέγειν_ἀποκρίσεις_loop».body,
    run, bind_tc_ok, builtin_call, scan, sourceScan]
  cases checked : validate entry with
  | fail error => simp [checked]
  | div => simp [checked]
  | ok validation =>
    cases validation with
    | Err error =>
      simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok value =>
      cases value
      simp only [Bind.bind, Aeneas.Std.bind, core.result.Result.Insts.CoreOpsTry.branch]
      cases scanned : ethos.«ἦθος».«νουθέτησις».«φάσεις».«προτέρα_ἀπόκρισις»
          (BuiltinFn _ _) (alloc.vec.Vec.deref accepted) entry same with
      | fail error => simp [checked, scanned]
      | div => simp [checked, scanned]
      | ok matched =>
        cases matched with
        | true => cases projected : part entry <;> simp [checked, scanned, projected]
        | false => cases pushed : alloc.vec.Vec.push accepted entry <;> simp [checked, scanned, pushed]

private theorem push_contents {T : Type} (accepted extended : alloc.vec.Vec T) (entry : T)
    (run : alloc.vec.Vec.push accepted entry = ok extended) :
    extended.val = accepted.val ++ [entry] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · simp only [Result.ok.injEq] at run
    simpa using (congrArg Subtype.val run).symm
  · cases run

private theorem loop_success_sound {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor : I) (entries : List T) (trace : Traverses iterator cursor entries)
    (validate : T → Result Validation) (same : T × T → Result Bool) (part : T → Result Part)
    (accepted result : alloc.vec.Vec T) (prior : Admitted validate same accepted.val)
    (returned : collectLoop iterator cursor validate same part accepted = ok (.Ok result)) :
    result.val = accepted.val ++ entries ∧ Admitted validate same (accepted.val ++ entries) := by
  induction trace generalizing accepted with
  | @nil cursor next run =>
    rw [exhausted iterator cursor next validate same part accepted run] at returned
    have sameResult : accepted = result := core.result.Result.Ok.inj (Result.ok.inj returned)
    cases sameResult
    exact ⟨by simp, by simpa using prior⟩
  | @cons cursor next entry rest run tail ih =>
    obtain ⟨valid, scanned, extended, pushed, continued⟩ :=
      (step_success_iff iterator cursor next entry validate same part accepted result run).mp returned
    have contents := push_contents accepted extended entry pushed
    have fresh := (scan_false_iff same (alloc.vec.Vec.deref accepted) entry).mp scanned
    have extendedGood : Admitted validate same extended.val := by
      rw [contents]
      exact (admitted_snoc validate same accepted.val entry).mpr ⟨prior, valid, fresh⟩
    obtain ⟨sameResult, allAdmitted⟩ := ih extended extendedGood continued
    exact ⟨by simpa [contents, List.append_assoc] using sameResult,
      by simpa [contents, List.append_assoc] using allAdmitted⟩

/-- The exact successfully admitted input prefix is appended in order. No part
    projector or later iterator step is assumed, and no entry is cloned. -/
theorem prefix_continuation {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor final : I) (entries : List T) (trace : Prefix iterator cursor entries final)
    (validate : T → Result Validation) (same : T × T → Result Bool)
    (part : T → Result Part) (accepted : alloc.vec.Vec T)
    (admitted : Admitted validate same (accepted.val ++ entries))
    (capacity : accepted.val.length + entries.length ≤ Usize.max) :
    ∃ extended, extended.val = accepted.val ++ entries ∧
      collectLoop iterator cursor validate same part accepted =
        collectLoop iterator final validate same part extended := by
  induction trace generalizing accepted with
  | nil cursor => exact ⟨accepted, by simp, rfl⟩
  | @cons cursor next final entry rest run tail ih =>
    have valid := admitted.1 entry (by simp)
    have fresh : ∀ previous ∈ accepted.val, same (previous, entry) = ok false := by
      intro previous member
      exact (List.pairwise_append.mp admitted.2).2.2 previous member entry (by simp)
    have scanned : scan same (alloc.vec.Vec.deref accepted) entry = ok false :=
      (scan_false_iff same _ entry).mpr fresh
    obtain ⟨extended, pushed, contents⟩ := spec_imp_exists
      (alloc.vec.Vec.push_spec accepted entry (by simp only [List.length_cons] at capacity; omega))
    have stillAdmitted : Admitted validate same (extended.val ++ rest) := by
      simpa [contents, List.append_assoc] using admitted
    have stillCapacity : extended.val.length + rest.length ≤ Usize.max := by
      rw [contents, List.length_append, List.length_singleton]
      simp only [List.length_cons] at capacity
      omega
    obtain ⟨finished, finalContents, continued⟩ := ih extended stillAdmitted stillCapacity
    refine ⟨finished, ?_, (append_step iterator cursor next entry validate same part
      accepted extended run valid scanned pushed).trans continued⟩
    simpa [contents, List.append_assoc] using finalContents

private theorem traversal_prefix {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor : I) (entries : List T) (trace : Traverses iterator cursor entries) :
    ∃ final next, Prefix iterator cursor entries final ∧ iterator.next final = ok (none, next) := by
  induction trace with
  | @nil cursor next run => exact ⟨cursor, next, .nil cursor, run⟩
  | @cons cursor next entry rest run tail ih =>
    obtain ⟨final, stopped, path, exhausted⟩ := ih
    exact ⟨final, stopped, .cons run path, exhausted⟩

/-- Actual successful collection preserves the entire supplied order and values.
    Capacity bounds the existing Vec model; physical allocation is not proved. -/
theorem successful_exact {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor : I) (entries : List T) (trace : Traverses iterator cursor entries)
    (validate : T → Result Validation) (same : T × T → Result Bool) (part : T → Result Part)
    (admitted : Admitted validate same entries) (capacity : entries.length ≤ Usize.max) :
    ∃ accepted, collect iterator cursor validate same part = ok (.Ok accepted) ∧ accepted.val = entries := by
  obtain ⟨final, next, path, stopped⟩ := traversal_prefix iterator cursor entries trace
  obtain ⟨accepted, contents, continued⟩ := prefix_continuation iterator cursor final entries path
    validate same part (alloc.vec.Vec.new T) (by simpa using admitted) (by simpa using capacity)
  refine ⟨accepted, ?_, by simpa using contents⟩
  change collectLoop iterator cursor validate same part (alloc.vec.Vec.new T) = _
  rw [continued]
  exact exhausted iterator final next validate same part accepted stopped

/-- Necessity uses only a finite normal input trace and the actual successful
    run. In particular, it assumes neither whole-input admission nor total
    comparison, part projection, or successful allocation in advance. -/
theorem successful_only_if {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor : I) (entries : List T) (trace : Traverses iterator cursor entries)
    (validate : T → Result Validation) (same : T × T → Result Bool) (part : T → Result Part)
    (accepted : alloc.vec.Vec T) (returned : collect iterator cursor validate same part = ok (.Ok accepted)) :
    accepted.val = entries ∧ Admitted validate same entries := by
  change collectLoop iterator cursor validate same part (alloc.vec.Vec.new T) = _ at returned
  simpa using loop_success_sound iterator cursor entries trace validate same part
    (alloc.vec.Vec.new T) accepted (by simp [Admitted]) returned

/-- Complete successful admission characterization for finite input. The
    capacity premise is needed only for the converse's Vec pushes. -/
theorem successful_iff {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor : I) (entries : List T) (trace : Traverses iterator cursor entries)
    (validate : T → Result Validation) (same : T × T → Result Bool) (part : T → Result Part)
    (accepted : alloc.vec.Vec T) (capacity : entries.length ≤ Usize.max) :
    collect iterator cursor validate same part = ok (.Ok accepted) ↔
      accepted.val = entries ∧ Admitted validate same entries := by
  constructor
  · exact successful_only_if iterator cursor entries trace validate same part accepted
  · rintro ⟨contents, admitted⟩
    obtain ⟨actual, returned, exactContents⟩ := successful_exact iterator cursor entries trace
      validate same part admitted capacity
    have sameResult : actual = accepted := Subtype.ext (exactContents.trans contents.symm)
    simpa [sameResult] using returned

/-- First relevance refusal at position `before.length`; that position is a
    trace witness, not a field added to the unindexed Rust error variant. -/
theorem first_relevance_error {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor stopped next : I) (before : List T) (entry : T)
    (trace : Prefix iterator cursor before stopped) (run : iterator.next stopped = ok (some entry, next))
    (validate : T → Result Validation) (same : T × T → Result Bool) (part : T → Result Part)
    (admitted : Admitted validate same before) (capacity : before.length ≤ Usize.max)
    (error : DomainError) (refused : validate entry = ok (.Err error)) :
    collect iterator cursor validate same part = ok (.Err error) := by
  obtain ⟨accepted, _, continued⟩ := prefix_continuation iterator cursor stopped before trace
    validate same part (alloc.vec.Vec.new T) (by simpa using admitted) (by simpa using capacity)
  change collectLoop iterator cursor validate same part (alloc.vec.Vec.new T) = _
  rw [continued]
  exact relevance_before_duplicate iterator stopped next entry validate same part accepted error run refused

/-- First duplicate after an admissible prefix: exact original position and
    current part, with no premise about a later input or any other part call. -/
theorem first_duplicate_error {I T : Type} (iterator : core.iter.traits.iterator.Iterator I T)
    (cursor stopped next : I) (before : List T) (entry : T)
    (trace : Prefix iterator cursor before stopped) (run : iterator.next stopped = ok (some entry, next))
    (validate : T → Result Validation) (same : T × T → Result Bool) (part : T → Result Part)
    (admitted : Admitted validate same before) (capacity : before.length ≤ Usize.max)
    (valid : validate entry = ok (.Ok ()))
    (duplicate : scan same (⟨before, capacity⟩ : Slice T) entry = ok true)
    (currentPart : Part) (projected : part entry = ok currentPart)
    (index : Usize) (position : index.val = before.length) :
    collect iterator cursor validate same part = ok (.Err (.«ΔιπλῆἈπόκρισις» index currentPart)) := by
  obtain ⟨accepted, contents, continued⟩ := prefix_continuation iterator cursor stopped before trace
    validate same part (alloc.vec.Vec.new T) (by simpa using admitted) (by simpa using capacity)
  have exactContents : accepted.val = before := by simpa using contents
  have exactSlice : alloc.vec.Vec.deref accepted = (⟨before, capacity⟩ : Slice T) :=
    Subtype.ext exactContents
  have scanned : scan same (alloc.vec.Vec.deref accepted) entry = ok true := by
    rw [exactSlice]
    exact duplicate
  have exactIndex : alloc.vec.Vec.len accepted = index := by
    apply UScalar.eq_of_val_eq
    simpa [exactContents] using position.symm
  change collectLoop iterator cursor validate same part (alloc.vec.Vec.new T) = _
  rw [continued]
  simpa [exactIndex] using duplicate_payload iterator stopped next entry validate same part accepted
    currentPart run valid scanned projected

/-- The statement comparator is only required to return normally when the
    speakers coincide. This is a per-ordered-pair premise, not an Eq instance. -/
theorem identity_false_iff (statementSame : Statement × Statement → Result Bool)
    (previous current : Response)
    (normal : previous.«νουθέτησις».«νουθετῶν» = current.«νουθέτησις».«νουθετῶν» →
      ∃ matched, statementSame (previous.«νουθέτησις».«λεχθέν», current.«νουθέτησις».«λεχθέν») = ok matched) :
    responseSame statementSame (previous, current) = ok false ↔
      ¬ (previous.«νουθέτησις».«νουθετῶν» = current.«νουθέτησις».«νουθετῶν» ∧
        statementSame (previous.«νουθέτησις».«λεχθέν», current.«νουθέτησις».«λεχθέν») = ok true ∧
        previous.«μέρος» = current.«μέρος») := by
  rw [identity_factorization]
  by_cases speaker : previous.«νουθέτησις».«νουθετῶν» = current.«νουθέτησις».«νουθετῶν»
  · obtain ⟨matched, compared⟩ := normal speaker
    cases matched <;> simp [speaker, compared]
  · simp [speaker]

/-- Replacing stance, grounds, or the original considered question cannot
    change the key while these three source-envelope fields are preserved. -/
theorem identity_metadata_irrelevant (statementSame : Statement × Statement → Result Bool)
    (previous left right : Response)
    (speaker : left.«νουθέτησις».«νουθετῶν» = right.«νουθέτησις».«νουθετῶν»)
    (statement : left.«νουθέτησις».«λεχθέν» = right.«νουθέτησις».«λεχθέν»)
    (part : left.«μέρος» = right.«μέρος») :
    responseSame statementSame (previous, left) = responseSame statementSame (previous, right) := by
  simp only [identity_factorization, speaker, statement, part]

abbrev actualPart := ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».impl.«μέρος»

/-- Concrete response composition: actual source relevance, actual identity
    envelope, and actual part getter instantiate the emitted production collector.
    No assumption of successful relevance or part projection is introduced. -/
theorem response_success_iff {I : Type} (iterator : core.iter.traits.iterator.Iterator I Response)
    (cursor : I) (entries : List Response) (trace : Traverses iterator cursor entries)
    (question : Question) (statementSame : Statement × Statement → Result Bool)
    (accepted : alloc.vec.Vec Response) (capacity : entries.length ≤ Usize.max) :
    collect iterator cursor (fun response => responseCheck response question)
      (responseSame statementSame) actualPart = ok (.Ok accepted) ↔
      accepted.val = entries ∧ (∀ response ∈ entries, Relevant question response) ∧
        entries.Pairwise (fun previous current => responseSame statementSame (previous, current) = ok false) := by
  rw [successful_iff iterator cursor entries trace _ _ _ accepted capacity]
  simp only [Admitted, relevance_accepted_iff]

/-- Source identity in field form. Only normality of each same-speaker ordered
    statement comparison is assumed; no reflexivity or equivalence is used. -/
theorem response_source_success_iff {I : Type} (iterator : core.iter.traits.iterator.Iterator I Response)
    (cursor : I) (entries : List Response) (trace : Traverses iterator cursor entries)
    (question : Question) (statementSame : Statement × Statement → Result Bool)
    (normal : entries.Pairwise (fun previous current =>
      previous.«νουθέτησις».«νουθετῶν» = current.«νουθέτησις».«νουθετῶν» →
        ∃ matched, statementSame (previous.«νουθέτησις».«λεχθέν», current.«νουθέτησις».«λεχθέν») = ok matched))
    (accepted : alloc.vec.Vec Response) (capacity : entries.length ≤ Usize.max) :
    collect iterator cursor (fun response => responseCheck response question)
      (responseSame statementSame) actualPart = ok (.Ok accepted) ↔
      accepted.val = entries ∧ (∀ response ∈ entries, Relevant question response) ∧
        entries.Pairwise (fun previous current =>
          ¬ (previous.«νουθέτησις».«νουθετῶν» = current.«νουθέτησις».«νουθετῶν» ∧
            statementSame (previous.«νουθέτησις».«λεχθέν», current.«νουθέτησις».«λεχθέν») = ok true ∧
            previous.«μέρος» = current.«μέρος»)) := by
  rw [response_success_iff iterator cursor entries trace question statementSame accepted capacity]
  have separation :
      entries.Pairwise (fun previous current => responseSame statementSame (previous, current) = ok false) ↔
      entries.Pairwise (fun previous current =>
        ¬ (previous.«νουθέτησις».«νουθετῶν» = current.«νουθέτησις».«νουθετῶν» ∧
          statementSame (previous.«νουθέτησις».«λεχθέν», current.«νουθέτησις».«λεχθέν») = ok true ∧
          previous.«μέρος» = current.«μέρος»)) := by
    constructor
    · intro distinct
      exact (distinct.and normal).imp (fun {previous current} pair =>
        (identity_false_iff statementSame previous current pair.2).mp pair.1)
    · intro distinct
      exact (distinct.and normal).imp (fun {previous current} pair =>
        (identity_false_iff statementSame previous current pair.2).mpr pair.1)
  rw [separation]

/-- The duplicate error's part is the current response's actual getter. The
    callback seam left open is only statement identity, not relevance or part. -/
theorem response_first_duplicate_error {I : Type} (iterator : core.iter.traits.iterator.Iterator I Response)
    (cursor stopped next : I) (before : List Response) (entry : Response)
    (trace : Prefix iterator cursor before stopped) (run : iterator.next stopped = ok (some entry, next))
    (question : Question) (statementSame : Statement × Statement → Result Bool)
    (relevant : ∀ response ∈ before, Relevant question response)
    (separate : before.Pairwise (fun previous current => responseSame statementSame (previous, current) = ok false))
    (capacity : before.length ≤ Usize.max) (currentRelevant : Relevant question entry)
    (duplicate : scan (responseSame statementSame) (⟨before, capacity⟩ : Slice Response) entry = ok true)
    (index : Usize) (position : index.val = before.length) :
    collect iterator cursor (fun response => responseCheck response question)
      (responseSame statementSame) actualPart = ok (.Err (.«ΔιπλῆἈπόκρισις» index entry.«μέρος»)) := by
  exact first_duplicate_error iterator cursor stopped next before entry trace run
    (fun response => responseCheck response question) (responseSame statementSame) actualPart
    ⟨fun response member => (relevance_accepted_iff question response).mpr (relevant response member), separate⟩
    capacity ((relevance_accepted_iff question entry).mpr currentRelevant) duplicate entry.«μέρος» rfl index position

end

/-- info: 'Ethos.Verification.BriefAdmission.relevance_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relevance_accepted_iff

/-- info: 'Ethos.Verification.BriefAdmission.relevance_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relevance_error_iff

/-- info: 'Ethos.Verification.BriefAdmission.identity_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identity_factorization

/-- info: 'Ethos.Verification.BriefAdmission.identity_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identity_true_iff

/-- info: 'Ethos.Verification.BriefAdmission.distinct_speakers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms distinct_speakers

/-- info: 'Ethos.Verification.BriefAdmission.scan_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scan_exact

/-- info: 'Ethos.Verification.BriefAdmission.scan_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scan_false_iff

/-- info: 'Ethos.Verification.BriefAdmission.scan_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scan_true_iff

/-- info: 'Ethos.Verification.BriefAdmission.scan_first_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scan_first_match

/-- info: 'Ethos.Verification.BriefAdmission.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exhausted

/-- info: 'Ethos.Verification.BriefAdmission.relevance_before_duplicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms relevance_before_duplicate

/-- info: 'Ethos.Verification.BriefAdmission.duplicate_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms duplicate_payload

/-- info: 'Ethos.Verification.BriefAdmission.prefix_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_continuation

/-- info: 'Ethos.Verification.BriefAdmission.successful_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms successful_exact

/-- info: 'Ethos.Verification.BriefAdmission.successful_only_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms successful_only_if

/-- info: 'Ethos.Verification.BriefAdmission.successful_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms successful_iff

/-- info: 'Ethos.Verification.BriefAdmission.first_relevance_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_relevance_error

/-- info: 'Ethos.Verification.BriefAdmission.first_duplicate_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_duplicate_error

/-- info: 'Ethos.Verification.BriefAdmission.identity_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identity_false_iff

/-- info: 'Ethos.Verification.BriefAdmission.identity_metadata_irrelevant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms identity_metadata_irrelevant

/-- info: 'Ethos.Verification.BriefAdmission.response_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms response_success_iff

/-- info: 'Ethos.Verification.BriefAdmission.response_source_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms response_source_success_iff

/-- info: 'Ethos.Verification.BriefAdmission.response_first_duplicate_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms response_first_duplicate_error

end Ethos.Verification.BriefAdmission
