import Ethos.Verification.Correction

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.DeclaredAim

open Ethos.Verification.Correction

/- The actual finite compatibility gate and immutable projections. Generic sealed
   conversion, name parsing, erasure, builder effects and wire admission are not
   extracted here. Freely constructible Lean carriers need an explicit gate premise. -/

abbrev Pull := ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις»
abbrev Carrier := ethos.«ἦθος».«πρᾶξις».«δεδηλωμένον».DeclaredAim
abbrev permits := ethos.«ἦθος».«πρᾶξις».«δεδηλωμένον».permits_pull
abbrev eligible := ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».«ἁρμόζει»
abbrev state := ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«κατάστασις»
abbrev aimOf {T : Type} : Carrier T → Result T :=
  ethos.«ἦθος».«πρᾶξις».«δεδηλωμένον».DeclaredAim.impl.aim
abbrev pullOf {T : Type} : Carrier T → Result (Option Pull) :=
  ethos.«ἦθος».«πρᾶξις».«δεδηλωμένον».DeclaredAim.impl.pull

/-- A catalogue mean in a row with an actual triad, not practical or ethical rightness. -/
def TriadicMean (aim : Spectrum) : Prop :=
  ∃ v t, row aim = ok v ∧ triad v = ok (some t) ∧ state aim = ok .«Μέσον»

/-- Compatibility of supplied metadata; absence of a pull requires no known aim. -/
def Compatible (aim : Option Spectrum) (pull : Option Pull) : Prop :=
  pull = none ∨ ∃ known, aim = some known ∧ TriadicMean known

/-- The source eligibility test requires both a mean position and a triadic row. -/
theorem eligibility_iff (aim : Spectrum) : eligible aim = ok true ↔ TriadicMean aim := by
  cases aim <;>
    simp [eligible, ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».«ἁρμόζει»,
      TriadicMean, row, triad, state,
      ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«ἀρετή»,
      ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική».«τριάς»,
      ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«κατάστασις»,
      core.option.Option.is_some, bind_tc_ok]

/-- Every supplied finite request returns a Boolean rather than failing or diverging. -/
theorem permits_total (aim : Option Spectrum) (pull : Option Pull) :
    ∃ allowed, permits aim pull = ok allowed := by
  cases pull with
  | none => exact ⟨true, rfl⟩
  | some drawn =>
    cases aim with
    | none => exact ⟨false, rfl⟩
    | some known => cases known <;> exact ⟨_, rfl⟩

/-- Exact acceptance criterion of the compatibility gate used by both constructors. -/
theorem permits_iff (aim : Option Spectrum) (pull : Option Pull) :
    permits aim pull = ok true ↔ Compatible aim pull := by
  cases pull with
  | none => simp [permits, ethos.«ἦθος».«πρᾶξις».«δεδηλωμένον».permits_pull, Compatible]
  | some drawn =>
    cases aim with
    | none => simp [permits, ethos.«ἦθος».«πρᾶξις».«δεδηλωμένον».permits_pull, Compatible]
    | some known => simpa [permits,
        ethos.«ἦθος».«πρᾶξις».«δεδηλωμένον».permits_pull, Compatible] using eligibility_iff known

/-- Rejection is exactly incompatibility; missing observed aims are not mean evidence. -/
theorem rejection_iff (aim : Option Spectrum) (pull : Option Pull) :
    permits aim pull = ok false ↔ ¬ Compatible aim pull := by
  obtain ⟨allowed, result⟩ := permits_total aim pull
  rw [← permits_iff, result]
  cases allowed <;> simp

/-- Unknown aims without pulls remain allowed; a supplied pull requires a known aim. -/
theorem unknown_and_no_pull (aim : Option Spectrum) (drawn : Pull) :
    permits aim none = ok true ∧ permits none none = ok true ∧
      permits none (some drawn) = ok false := by
  exact ⟨rfl, rfl, rfl⟩

/-- Immutable actual getters preserve every stored value, with no bound on T. -/
theorem carrier_observations {T : Type} (carrier : Carrier T) :
    aimOf carrier = ok carrier.aim ∧ pullOf carrier = ok carrier.pull := by
  exact ⟨rfl, rfl⟩

/-- A permitted carrier with a pull has a triadic mean aim. The premise is explicit
    because the extracted record itself is freely constructible. -/
theorem permitted_carrier_pull (carrier : Carrier Spectrum) (drawn : Pull)
    (allowed : permits (some carrier.aim) carrier.pull = ok true)
    (hasPull : pullOf carrier = ok (some drawn)) : TriadicMean carrier.aim := by
  have pull_eq : carrier.pull = some drawn := by exact Result.ok.inj hasPull
  have compatible := (permits_iff _ _).mp allowed
  simp [Compatible, pull_eq] at compatible
  exact compatible

/-- Neither justice position is eligible for a corrective pull. -/
theorem justice_rejects_pull (drawn : Pull) :
    permits (some .«Δικαιοσύνη») (some drawn) = ok false ∧
      permits (some .«Ἀδικία») (some drawn) = ok false := by
  exact ⟨rfl, rfl⟩

/-- info: 'Ethos.Verification.DeclaredAim.eligibility_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms eligibility_iff

/-- info: 'Ethos.Verification.DeclaredAim.permits_total' does not depend on any axioms -/
#guard_msgs in
#print axioms permits_total

/-- info: 'Ethos.Verification.DeclaredAim.permits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permits_iff

/-- info: 'Ethos.Verification.DeclaredAim.rejection_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rejection_iff

/-- info: 'Ethos.Verification.DeclaredAim.unknown_and_no_pull' does not depend on any axioms -/
#guard_msgs in
#print axioms unknown_and_no_pull

/-- info: 'Ethos.Verification.DeclaredAim.carrier_observations' does not depend on any axioms -/
#guard_msgs in
#print axioms carrier_observations

/-- info: 'Ethos.Verification.DeclaredAim.permitted_carrier_pull' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms permitted_carrier_pull

/-- info: 'Ethos.Verification.DeclaredAim.justice_rejects_pull' does not depend on any axioms -/
#guard_msgs in
#print axioms justice_rejects_pull

end Ethos.Verification.DeclaredAim
