import Ethos.Verification.Correction

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.AcceptedPulls

abbrev Pull := ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις»
abbrev Accepted := ethos.«ἦθος».«νουθέτησις».«ἕλξεις».«ΔεχθεῖσαιἝλξεις»
abbrev insert := ethos.«ἦθος».«νουθέτησις».«ἕλξεις».«ΔεχθεῖσαιἝλξεις».«προσθεῖναι»
abbrev enumerate := ethos.«ἦθος».«νουθέτησις».«ἕλξεις».«ΔεχθεῖσαιἝλξεις».«κατὰ_κατάλογον»

deriving instance DecidableEq for
  ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις»,
  ethos.«ἦθος».«νουθέτησις».«ἕλξεις».«ΔεχθεῖσαιἝλξεις»

/-- Membership records acceptance, not the truth or practical authority of advice. -/
def Supports : Accepted → Pull → Prop
  | .«Οὐδεμία», _ => False
  | .«Μία» present, drawn => drawn = present
  | .«Ἀμφότεραι», _ => True

private theorem forall_pull (p : Pull → Prop) :
    (∀ drawn, p drawn) ↔ (p .«ΠρὸςἜλλειψιν» ∧ p .«ΠρὸςὙπερβολήν») := by
  constructor
  · intro h; exact ⟨h _, h _⟩
  · rintro ⟨hl, hh⟩ drawn; cases drawn <;> assumption

private theorem forall_accepted (p : Accepted → Prop) :
    (∀ state, p state) ↔ (p .«Οὐδεμία» ∧ p (.«Μία» .«ΠρὸςἜλλειψιν») ∧
      p (.«Μία» .«ΠρὸςὙπερβολήν») ∧ p .«Ἀμφότεραι») := by
  constructor
  · intro h; exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨hn, hl, hh, hb⟩ state
    cases state with
    | «Οὐδεμία» => exact hn
    | «Μία» drawn => cases drawn <;> assumption
    | «Ἀμφότεραι» => exact hb

/-- The production insertion returns normally and adds exactly the supplied direction. -/
theorem insertion_support (state : Accepted) (drawn : Pull) :
    ∃ next, insert state drawn = ok next ∧
      ∀ observed, Supports next observed ↔ observed = drawn ∨ Supports state observed := by
  revert state drawn
  simp [forall_accepted, forall_pull, Supports, insert,
    ethos.«ἦθος».«νουθέτησις».«ἕλξεις».«ΔεχθεῖσαιἝλξεις».«προσθεῖναι»,
    ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».Insts.«CoreCmpPartialEqἝλξις».eq,
    ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».read_discriminant]

/-- Repeated acceptance contributes no additional state. -/
theorem insertion_idempotent (state : Accepted) (drawn : Pull) :
    (do let next ← insert state drawn; insert next drawn) = insert state drawn := by
  revert state drawn
  simp [forall_accepted, forall_pull, insert,
    ethos.«ἦθος».«νουθέτησις».«ἕλξεις».«ΔεχθεῖσαιἝλξεις».«προσθεῖναι»,
    ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».Insts.«CoreCmpPartialEqἝλξις».eq,
    ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».read_discriminant]

/-- Reception order does not change the accepted-direction set. -/
theorem insertion_commutes (state : Accepted) (first second : Pull) :
    (do let next ← insert state first; insert next second) =
      (do let next ← insert state second; insert next first) := by
  revert state first second
  simp [forall_accepted, forall_pull, insert,
    ethos.«ἦθος».«νουθέτησις».«ἕλξεις».«ΔεχθεῖσαιἝλξεις».«προσθεῖναι»,
    ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».Insts.«CoreCmpPartialEqἝλξις».eq,
    ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».read_discriminant]

/-- The representation distinguishes precisely the four possible supports. -/
theorem support_extensional (left right : Accepted) :
    (∀ drawn, Supports left drawn ↔ Supports right drawn) ↔ left = right := by
  revert left right
  simp [forall_accepted, forall_pull, Supports]

/-- Enumeration preserves support exactly, without duplicates, in at most two entries. -/
theorem enumeration_support (state : Accepted) :
    ∃ slots, enumerate state = ok slots ∧
      (∀ drawn, some drawn ∈ slots.val ↔ Supports state drawn) ∧
      (slots.val.filterMap id).Nodup ∧ (slots.val.filterMap id).length ≤ 2 := by
  cases state with
  | «Οὐδεμία» =>
    refine ⟨_, rfl, ?_, by decide, by decide⟩
    intro drawn; cases drawn <;> simp [Supports, Array.make]
  | «Μία» present =>
    cases present <;> refine ⟨_, rfl, ?_, by decide, by decide⟩ <;>
      intro drawn <;> cases drawn <;> simp [Supports, Array.make]
  | «Ἀμφότεραι» =>
    refine ⟨_, rfl, ?_, by decide, by decide⟩
    intro drawn; cases drawn <;> simp [Supports, Array.make]

/-- Opposed directions remain distinct and enumerate excess before deficiency. -/
theorem opposed_enumeration :
    enumerate .«Ἀμφότεραι» = ok (Array.make 2#usize
      [some .«ΠρὸςὙπερβολήν», some .«ΠρὸςἜλλειψιν»]) := by
  rfl

/-- info: 'Ethos.Verification.AcceptedPulls.insertion_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insertion_support

/-- info: 'Ethos.Verification.AcceptedPulls.insertion_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insertion_idempotent

/-- info: 'Ethos.Verification.AcceptedPulls.insertion_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insertion_commutes

/-- info: 'Ethos.Verification.AcceptedPulls.support_extensional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms support_extensional

/-- info: 'Ethos.Verification.AcceptedPulls.enumeration_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enumeration_support

/-- info: 'Ethos.Verification.AcceptedPulls.opposed_enumeration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opposed_enumeration

end Ethos.Verification.AcceptedPulls
