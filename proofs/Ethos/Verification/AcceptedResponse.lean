import Ethos.Verification.CorrectionAdvice
import Ethos.Verification.AcceptedPulls

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.AcceptedResponse

open Ethos.Verification.Correction
open Ethos.Verification.CorrectionAdvice

abbrev Response := ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις»
abbrev Statement := ethos.«ἦθος».«νουθέτησις».«λεχθέν».«Λεχθέν»
abbrev Part := ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Μέρος»
abbrev Declaration := ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόφανσις»
abbrev Question := ethos.«ἦθος».«νουθέτησις».«ἐρώτημα».«Ἐρώτημα»
abbrev Grounds := ethos.«ἦθος».«νουθέτησις».«λόγος».«Λόγος»
abbrev Verdict := ethos.«ἦθος».«κρίσις».«τεκμηριωμένη».«ΤεκμηριωμένηΚρίσις»
abbrev FriendshipVerdict := ethos.«ἦθος».«φιλία».«κρίσις».«τεκμηριωμένη».«ΤεκμηριωμένηΚρίσιςΦιλίας»
abbrev Decree := ethos.«ἦθος».«νόμος».«ψήφισμα».«Ψήφισμα»
abbrev receive := ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«δεχθεῖσα_ἕλξις»
abbrev statementPull := ethos.«ἦθος».«νουθέτησις».«λεχθέν».«Λεχθέν».«ἕλξις»

/- Lean records are freely constructible. These contracts do not establish the
   Rust constructor's admission checks, borrowed lifetimes, or grounds normalization. -/

/-- The extracted reception projection returns normally for every modeled response. -/
theorem projection_total (response : Response) :
    ∃ drawn, receive response = ok drawn := by
  obtain ⟨⟨speaker, statement, considered⟩, part, declaration, grounds⟩ := response
  cases part <;> cases declaration <;> try exact ⟨none, rfl⟩
  cases statement with
  | «Συμβουλή» advice =>
    obtain ⟨actor, v, n, c⟩ := advice
    cases v <;> cases c <;>
      first | exact ⟨_, rfl⟩ | rename_i witness lean; cases lean <;> exact ⟨_, rfl⟩
  | «Κρίσις» _ => exact ⟨none, rfl⟩
  | «ΚρίσιςΦιλίας» _ => exact ⟨none, rfl⟩
  | «Ψήφισμα» _ => exact ⟨none, rfl⟩

/-- A direction is received exactly from acceptance of the pull part and the
    delivered statement's same proposed direction. Acceptance alone is insufficient. -/
theorem received_iff (response : Response) (drawn : Pull) :
    receive response = ok (some drawn) ↔
      response.«μέρος» = .«ΠερὶἝλξεως» ∧
      response.«ἀπόφανσις» = .«Ἀποδέχεσθαι» ∧
      statementPull response.«νουθέτησις».«λεχθέν» = ok (some drawn) := by
  obtain ⟨⟨speaker, statement, considered⟩, part, declaration, grounds⟩ := response
  cases part <;> cases declaration <;> simp [receive,
    ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«δεχθεῖσα_ἕλξις»,
    ethos.«ἦθος».«νουθέτησις».«ἀπόκρισις».«Ἀπόκρισις».«λεχθέν»,
    ethos.«ἦθος».«νουθέτησις».«παράδοσις».«Νουθέτησις».impl.«λεχθέν»]

/-- Neither kind of verdict nor a decree proposes a corrective pull, even in a
    freely constructed Lean response naming the pull part. -/
theorem non_advice_no_pull (speaker : Subject) (question : Question) (grounds : Grounds)
    (part : Part) (declaration : Declaration) (verdict : Verdict)
    (friendship : FriendshipVerdict) (decree : Decree) :
    receive ⟨⟨speaker, .«Κρίσις» verdict, ⟨question⟩⟩, part, declaration, grounds⟩ = ok none ∧
      receive ⟨⟨speaker, .«ΚρίσιςΦιλίας» friendship, ⟨question⟩⟩, part, declaration, grounds⟩ = ok none ∧
      receive ⟨⟨speaker, .«Ψήφισμα» decree, ⟨question⟩⟩, part, declaration, grounds⟩ = ok none := by
  cases part <;> cases declaration <;> exact ⟨rfl, rfl, rfl⟩

/-- With statement, part, and declaration fixed, reception does not inspect the
    speaker, considered question, or grounds. This is no identity or validity claim. -/
theorem reception_independent_of_metadata (left right : Subject) (first second : Question)
    (leftGrounds rightGrounds : Grounds) (statement : Statement) (part : Part)
    (declaration : Declaration) :
    receive ⟨⟨left, statement, ⟨first⟩⟩, part, declaration, leftGrounds⟩ =
      receive ⟨⟨right, statement, ⟨second⟩⟩, part, declaration, rightGrounds⟩ := by
  cases part <;> cases declaration <;> rfl

/-- Receiving the extracted triad advice's pull preserves its contrary direction.
    A mean lean supplies no pull and is compared using the existing mean convention. -/
theorem advised_contrary (speaker actor : Subject) (question : Question) (grounds : Grounds)
    (v : Virtue) (n : Usize) (witness : Witness) (lean : State)
    (hasTriad : triad v ≠ ok none) :
    (do let advice ← make actor v n (.«ἘκΠεπραγμένου» witness lean)
        let drawn ← receive ⟨⟨speaker, .«Συμβουλή» advice, ⟨question⟩⟩,
          .«ΠερὶἝλξεως», .«Ἀποδέχεσθαι», grounds⟩
        pullOrMean drawn) = contrary lean := by
  exact (pull_is_contrary actor v n witness lean hasTriad).1

/-- One application of the extracted projection and insertion adds exactly the
    received direction to old support. This does not verify the Rust answer loop. -/
theorem one_step_support (response : Response) (state : AcceptedPulls.Accepted) :
    ∃ next,
      (do let drawn ← receive response
          match drawn with
          | none => ok state
          | some accepted => AcceptedPulls.insert state accepted) = ok next ∧
      ∀ observed, AcceptedPulls.Supports next observed ↔
        receive response = ok (some observed) ∨ AcceptedPulls.Supports state observed := by
  obtain ⟨drawn, hdrawn⟩ := projection_total response
  cases drawn with
  | none =>
    refine ⟨state, ?_, ?_⟩
    · simp [hdrawn]
    · intro observed; simp [hdrawn]
  | some drawn =>
    obtain ⟨next, hnext, hsupport⟩ := AcceptedPulls.insertion_support state drawn
    refine ⟨next, ?_, ?_⟩
    · simp [hdrawn, hnext]
    · intro observed; simpa [hdrawn, eq_comm] using hsupport observed

/-- info: 'Ethos.Verification.AcceptedResponse.projection_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms projection_total

/-- info: 'Ethos.Verification.AcceptedResponse.received_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms received_iff

/-- info: 'Ethos.Verification.AcceptedResponse.non_advice_no_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms non_advice_no_pull

/-- info: 'Ethos.Verification.AcceptedResponse.reception_independent_of_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms reception_independent_of_metadata

/-- info: 'Ethos.Verification.AcceptedResponse.advised_contrary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advised_contrary

/-- info: 'Ethos.Verification.AcceptedResponse.one_step_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_step_support

end Ethos.Verification.AcceptedResponse
