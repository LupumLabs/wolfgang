import Correction.Funs

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.QuestionCompatibility

/- Source compatibility of supplied model values. This proves neither complete
   brief admission nor Rust construction, lifetimes, authentication, or ethical truth. -/

abbrev Key := ethos.«ἦθος».«σφραγίς».«κλεῖδες».«δημοσία».«ΔημοσίαΚλείς»
abbrev Virtue := ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική»
abbrev Spectrum := ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα»
abbrev Question := ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα»
abbrev Statement := ethos.«ἦθος».«νουθέτησις».«λεχθέν».«Λεχθέν»
abbrev Response := ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις»
abbrev Advice := ethos.«ἦθος».«παιδεία».«συμβουλή».«Συμβουλή»
abbrev Verdict := ethos.«ἦθος».«κρίσις».«τεκμηριωμένη».«ΤεκμηριωμένηΚρίσις»
abbrev FriendshipVerdict := ethos.«ἦθος».«φιλία».«κρίσις».«τεκμηριωμένη».«ΤεκμηριωμένηΚρίσιςΦιλίας»
abbrev Decree := ethos.«ἦθος».«νόμος».«ψήφισμα».«Ψήφισμα»
abbrev Scope := ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».CompatibilityScope
abbrev DomainError := ethos.«ἦθος».«λάθη».«νουθέτησις».«ΝουθετήσεωςΛάθος»
abbrev project := ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».CompatibilityScope.«ἐκ_λεχθέντος»
abbrev scopeCheck := ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».CompatibilityScope.«ἐλέγχειν»
abbrev check := ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».«ἐλέγχειν»
abbrev responseCheck := ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«ἐλέγχεσθαι»
abbrev row := ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«ἀρετή»
abbrev keyEq := ethos.«ἦθος».«σφραγίς».«κλεῖδες».«δημοσία».«ΔημοσίαΚλείς».Insts.«CoreCmpPartialEqΔημοσίαΚλείς».eq
abbrev virtueEq := ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική».Insts.«CoreCmpPartialEqἨθική».eq

/-- Transparent metadata relations, not an executable replacement validator. -/
def SubjectAllowed : Scope → Key → Prop
  | .Advice actor _, subject | .Individual actor, subject => actor = subject
  | .Friendship first second, subject => first = subject ∨ second = subject
  | .Decree _, _ => True

def StatedRow : Scope → Option Virtue
  | .Advice _ v | .Decree v => some v
  | .Individual _ | .Friendship _ _ => none

/-- These are the supplied source fields, not evidence of their truth or origin. -/
def StatementCompatible (question : Question) : Statement → Prop
  | .«Συμβουλή» advice => advice.«πράξας» = question.«πράξας» ∧
      advice.«ἀρετή» = question.«ἀρετή»
  | .«Κρίσις» verdict => verdict.«κρίσις».«πράξας» = question.«πράξας»
  | .«ΚρίσιςΦιλίας» verdict =>
      verdict.«κρίσις».«κρίσεις».1.«πράξας» = question.«πράξας» ∨
      verdict.«κρίσις».«κρίσεις».2.«πράξας» = question.«πράξας»
  | .«Ψήφισμα» decree => row decree.«πεπραγμένον».«ἡγεμονικόν» = ok question.«ἀρετή»

noncomputable section
open Classical

private theorem key_eq (left right : Key) : keyEq left right = ok (decide (left = right)) := by
  change ok (left == right) = _
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem virtue_eq (left right : Virtue) :
    virtueEq left right = ok (decide (left = right)) := by
  cases left <;> cases right <;> simp [virtueEq,
    ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική».Insts.«CoreCmpPartialEqἨθική».eq,
    ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική».read_discriminant]

private theorem row_total (aim : Spectrum) : ∃ v, row aim = ok v := by
  cases aim <;> exact ⟨_, rfl⟩

/-- All four scope variants come from actual extracted source getters. -/
theorem projection_cases (advice : Advice) (verdict : Verdict)
    (friendship : FriendshipVerdict) (decree : Decree) :
    project (.«Συμβουλή» advice) = ok (.Advice advice.«πράξας» advice.«ἀρετή») ∧
      project (.«Κρίσις» verdict) = ok (.Individual verdict.«κρίσις».«πράξας») ∧
      project (.«ΚρίσιςΦιλίας» friendship) =
        ok (.Friendship friendship.«κρίσις».«κρίσεις».1.«πράξας»
          friendship.«κρίσις».«κρίσεις».2.«πράξας») ∧
      project (.«Ψήφισμα» decree) =
        (do let v ← row decree.«πεπραγμένον».«ἡγεμονικόν»; ok (.Decree v)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact normal result, including actor-first refusal and both row-error fields. -/
theorem scope_exact (scope : Scope) (question : Question) :
    scopeCheck scope question =
      ok (if ¬ SubjectAllowed scope question.«πράξας» then .Err .«ἈλλότριοςΠράξας»
        else match StatedRow scope with
          | none => .Ok ()
          | some v => if v = question.«ἀρετή» then .Ok ()
              else .Err (.«ἈλλοτρίαἈρετή» question.«ἀρετή» v)) := by
  cases scope <;>
    simp [scopeCheck, ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».CompatibilityScope.«ἐλέγχειν»,
      key_eq, SubjectAllowed, StatedRow, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, virtue_eq, bind_tc_ok] <;>
    split_ifs <;> simp_all

private theorem project_total (statement : Statement) : ∃ scope, project statement = ok scope := by
  cases statement with
  | «Συμβουλή» advice => exact ⟨_, rfl⟩
  | «Κρίσις» verdict => exact ⟨_, rfl⟩
  | «ΚρίσιςΦιλίας» verdict => exact ⟨_, rfl⟩
  | «Ψήφισμα» decree =>
    obtain ⟨v, found⟩ := row_total decree.«πεπραγμένον».«ἡγεμονικόν»
    refine ⟨.Decree v, ?_⟩
    change (row decree.«πεπραγμένον».«ἡγεμονικόν» >>= fun actual => ok (.Decree actual : Scope)) = _
    rw [found, bind_tc_ok]

private theorem project_compatible (question : Question) (statement : Statement) (scope : Scope)
    (projected : project statement = ok scope) :
    StatementCompatible question statement ↔ SubjectAllowed scope question.«πράξας» ∧
      ∀ v, StatedRow scope = some v → v = question.«ἀρετή» := by
  cases statement with
  | «Συμβουλή» advice =>
    change ok (.Advice advice.«πράξας» advice.«ἀρετή») = ok scope at projected
    cases projected
    simp [StatementCompatible, SubjectAllowed, StatedRow]
  | «Κρίσις» verdict =>
    change ok (.Individual verdict.«κρίσις».«πράξας») = ok scope at projected
    cases projected
    simp [StatementCompatible, SubjectAllowed, StatedRow]
  | «ΚρίσιςΦιλίας» friendship =>
    change ok (.Friendship friendship.«κρίσις».«κρίσεις».1.«πράξας»
      friendship.«κρίσις».«κρίσεις».2.«πράξας») = ok scope at projected
    cases projected
    simp [StatementCompatible, SubjectAllowed, StatedRow]
  | «Ψήφισμα» decree =>
    obtain ⟨v, found⟩ := row_total decree.«πεπραγμένον».«ἡγεμονικόν»
    change (row decree.«πεπραγμένον».«ἡγεμονικόν» >>= fun actual => ok (.Decree actual : Scope)) = ok scope at projected
    rw [found, bind_tc_ok] at projected
    cases projected
    simp [StatementCompatible, SubjectAllowed, StatedRow, found]

/-- The actual question check returns a domain result for every modeled statement. -/
theorem statement_total (question : Question) (statement : Statement) :
    ∃ result, check question statement = ok result := by
  obtain ⟨scope, projected⟩ := project_total statement
  simp only [check, ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».«ἐλέγχειν»,
    projected, bind_tc_ok]
  exact ⟨_, scope_exact scope question⟩

/-- Acceptance is precisely the explicit subject/row relation for that statement kind. -/
theorem statement_accepted_iff (question : Question) (statement : Statement) :
    check question statement = ok (.Ok ()) ↔ StatementCompatible question statement := by
  obtain ⟨scope, projected⟩ := project_total statement
  rw [project_compatible question statement scope projected]
  simp only [check, ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».«ἐλέγχειν»,
    projected, bind_tc_ok, scope_exact]
  by_cases allowed : SubjectAllowed scope question.«πράξας» <;>
    cases required : StatedRow scope <;> simp [allowed]

/-- Exactly the permitted errors, with original row payload and actor-first precedence. -/
theorem statement_error_iff (question : Question) (statement : Statement) (error : DomainError) :
    check question statement = ok (.Err error) ↔
      ∃ scope, project statement = ok scope ∧
        ((¬ SubjectAllowed scope question.«πράξας» ∧ error = .«ἈλλότριοςΠράξας») ∨
          (SubjectAllowed scope question.«πράξας» ∧ ∃ v, StatedRow scope = some v ∧
            v ≠ question.«ἀρετή» ∧ error = .«ἈλλοτρίαἈρετή» question.«ἀρετή» v)) := by
  constructor
  · intro returned
    obtain ⟨scope, projected⟩ := project_total statement
    refine ⟨scope, projected, ?_⟩
    simp only [check, ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».«ἐλέγχειν»,
      projected, bind_tc_ok, scope_exact] at returned
    by_cases allowed : SubjectAllowed scope question.«πράξας»
    · cases required : StatedRow scope with
      | none => simp [allowed, required] at returned
      | some v =>
        by_cases same : v = question.«ἀρετή»
        · simp [allowed, required, same] at returned
        · have exactError : error = .«ἈλλοτρίαἈρετή» question.«ἀρετή» v := by
            simpa [allowed, required, same, eq_comm] using returned
          exact Or.inr ⟨allowed, v, rfl, same, exactError⟩
    · have exactError : error = .«ἈλλότριοςΠράξας» := by
        simpa [allowed, eq_comm] using returned
      exact Or.inl ⟨allowed, exactError⟩
  · rintro ⟨scope, projected, reason⟩
    simp only [check, ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».«ἐλέγχειν»,
      projected, bind_tc_ok, scope_exact]
    rcases reason with ⟨disallowed, rfl⟩ | ⟨allowed, v, required, wrong, rfl⟩
    · simp [disallowed]
    · simp [allowed, required, wrong]

/-- The production-called helper first checks the statement, then its original subject. -/
theorem response_factorization (response : Response) (question : Question) :
    responseCheck response question =
      (do let result ← check question response.«νουθέτησις».«λεχθέν»
          match result with
          | .Err error => ok (.Err error)
          | .Ok () =>
            ok (if response.«νουθέτησις».«στάσις».«ἐρώτημα».«πράξας» = question.«πράξας»
              then .Ok () else .Err .«ἈλλότριοςΠράξας»)) := by
  obtain ⟨result, checked⟩ := statement_total question response.«νουθέτησις».«λεχθέν»
  have delivered : ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«λεχθέν» response =
      ok response.«νουθέτησις».«λεχθέν» := rfl
  have considered : ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«ἐρώτημα» response =
      ok response.«νουθέτησις».«στάσις».«ἐρώτημα» := rfl
  simp only [responseCheck, ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«ἐλέγχεσθαι»,
    delivered, checked, bind_tc_ok]
  cases result with
  | Err error => rfl
  | Ok value =>
    cases value
    simp only [core.result.Result.Insts.CoreOpsTry.branch, considered, bind_tc_ok,
      ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα».impl.«πράξας», key_eq, decide_eq_true_eq]
    split_ifs <;> rfl

/-- Totality of one response's source check, not of brief admission or duplicate scanning. -/
theorem response_total (response : Response) (question : Question) :
    ∃ result, responseCheck response question = ok result := by
  obtain ⟨result, checked⟩ := statement_total question response.«νουθέτησις».«λεχθέν»
  rw [response_factorization, checked, bind_tc_ok]
  cases result with
  | Err error => exact ⟨_, rfl⟩
  | Ok value => cases value; exact ⟨_, rfl⟩

/-- Both actual statement compatibility and the original subject are necessary and sufficient. -/
theorem response_accepted_iff (response : Response) (question : Question) :
    responseCheck response question = ok (.Ok ()) ↔
      StatementCompatible question response.«νουθέτησις».«λεχθέν» ∧
      response.«νουθέτησις».«στάσις».«ἐρώτημα».«πράξας» = question.«πράξας» := by
  obtain ⟨result, checked⟩ := statement_total question response.«νουθέτησις».«λεχθέν»
  rw [← statement_accepted_iff, response_factorization, checked, bind_tc_ok]
  cases result with
  | Err error => simp
  | Ok value => cases value; simp

/-- A statement error is returned before any original-subject check, even if both fail. -/
theorem response_preserves_statement_error (response : Response) (question : Question)
    (error : DomainError)
    (rejected : check question response.«νουθέτησις».«λεχθέν» = ok (.Err error)) :
    responseCheck response question = ok (.Err error) := by
  rw [response_factorization, rejected, bind_tc_ok]

/-- Original considered rows are intentionally irrelevant; these are modeled records,
    not a claim that arbitrary records pass the Rust response constructors. -/
theorem response_original_row_irrelevant (speaker original : Key) (statement : Statement)
    (first second : Virtue) (question : Question)
    (part : ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Μέρος»)
    (declaration : ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόφανσις»)
    (grounds : ethos.«ἦθος».«νουθέτησις».«λόγος».«Λόγος») :
    responseCheck ⟨⟨speaker, statement, ⟨⟨original, first⟩⟩⟩, part, declaration, grounds⟩ question =
      responseCheck ⟨⟨speaker, statement, ⟨⟨original, second⟩⟩⟩, part, declaration, grounds⟩ question := by
  rw [response_factorization, response_factorization]

end

/-- info: 'Ethos.Verification.QuestionCompatibility.projection_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms projection_cases

/-- info: 'Ethos.Verification.QuestionCompatibility.scope_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scope_exact

/-- info: 'Ethos.Verification.QuestionCompatibility.statement_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms statement_total

/-- info: 'Ethos.Verification.QuestionCompatibility.statement_accepted_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms statement_accepted_iff

/-- info: 'Ethos.Verification.QuestionCompatibility.statement_error_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms statement_error_iff

/-- info: 'Ethos.Verification.QuestionCompatibility.response_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms response_factorization

/-- info: 'Ethos.Verification.QuestionCompatibility.response_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms response_total

/-- info: 'Ethos.Verification.QuestionCompatibility.response_accepted_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms response_accepted_iff

/-- info: 'Ethos.Verification.QuestionCompatibility.response_preserves_statement_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms response_preserves_statement_error

/-- info: 'Ethos.Verification.QuestionCompatibility.response_original_row_irrelevant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms response_original_row_irrelevant

end Ethos.Verification.QuestionCompatibility
