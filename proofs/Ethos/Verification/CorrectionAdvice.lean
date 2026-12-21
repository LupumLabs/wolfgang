import Ethos.Verification.CorrectionWindow

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.CorrectionAdvice

open Ethos.Verification.Correction

abbrev Advice := ethos.«ἦθος».«παιδεία».«συμβουλή».«Συμβουλή»
abbrev Cause := ethos.«ἦθος».«παιδεία».«συμβουλή».«ΑἰτίαΣυμβουλῆς»
abbrev Witness := ethos.«ἦθος».«κοινωνία».«πεπραγμένον».«βεβαίωσις».«ΒεβαιωμένονΠεπραγμένον»
abbrev Subject := ethos.«ἦθος».«σφραγίς».«κλεῖδες».«δημοσία».«ΔημοσίαΚλείς»
abbrev Pull := ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις»
abbrev make := ethos.«ἦθος».«παιδεία».«συμβουλή».«Συμβουλή».«νέα»
abbrev subject := ethos.«ἦθος».«παιδεία».«συμβουλή».«Συμβουλή».impl.«πράξας»
abbrev virtue := ethos.«ἦθος».«παιδεία».«συμβουλή».«Συμβουλή».impl.«ἀρετή»
abbrev memory := ethos.«ἦθος».«παιδεία».«συμβουλή».«Συμβουλή».impl.«μνήμη»
abbrev cause := ethos.«ἦθος».«παιδεία».«συμβουλή».«Συμβουλή».impl.«αἰτία»
abbrev goal := ethos.«ἦθος».«παιδεία».«συμβουλή».«Συμβουλή».«τέλος»
abbrev pull := ethos.«ἦθος».«παιδεία».«συμβουλή».«Συμβουλή».«ἕλξις»
abbrev pullState := ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις».«κατάστασις»
abbrev compose := ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«συντιθέναι»
abbrev contrary := ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις».«ἐναντία»
abbrev effective := ethos.«ἦθος».«παιδεία».«ἀποκάλυψις».«σκοπὸς_μεθ_ἕλξεως»
abbrev mean := ethos.«ἦθος».«φάσμα».«κατάλογος».«Ἠθική».Insts.«EthosἦθοςφάσμαφαντάσματαΕἰςἨθικὸνΦάσμα».«εἰς_ἠθικὸν_φάσμα»

/-- The agent kernel's drag of the projected lean by an optional pull. The kernel
    itself is not extracted; this composes the extracted state projection and sum. -/
def drag (lean : State) : Option Pull → Result State
  | none => ok lean
  | some drawn => do
    let state ← pullState drawn
    compose lean state

/-- An absent pull read as the mean, for comparison with the lean's contrary. -/
def pullOrMean : Option Pull → Result State
  | none => ok .«Μέσον»
  | some drawn => pullState drawn

/-- Retention of the supplied model values; witness authenticity is outside this root. -/
theorem constructor_observations (actor : Subject) (v : Virtue) (n : Usize) (c : Cause) :
    ∃ advice, make actor v n c = ok advice ∧ subject advice = ok actor ∧
      virtue advice = ok v ∧ memory advice = ok n ∧ cause advice = ok c := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- The proposed end is always the row's mean, whatever the cause (R-31). -/
theorem goal_is_mean (advice : Advice) : goal advice = mean advice.«ἀρετή» := by
  rfl

/-- Every proposed end returns normally in its stated catalogue row. -/
theorem goal_total_row (advice : Advice) :
    ∃ proposed, goal advice = ok proposed ∧ row proposed = ok advice.«ἀρετή» := by
  obtain ⟨actor, v, n, c⟩ := advice
  cases v <;> exact ⟨_, rfl, rfl⟩

/-- In a triad, a disclosed lean yields exactly its contrary as the pull, and no pull
    for a mean lean. A pull's state is never the mean. -/
theorem pull_is_contrary (actor : Subject) (v : Virtue) (n : Usize) (witness : Witness)
    (lean : State) (hasTriad : triad v ≠ ok none) :
    (do let drawn ← pull ⟨actor, v, n, .«ἘκΠεπραγμένου» witness lean⟩
        pullOrMean drawn) = contrary lean ∧
      ∀ drawn : Pull, pullState drawn ≠ ok .«Μέσον» := by
  refine ⟨?_, fun drawn => by cases drawn <;> decide⟩
  cases v <;> cases lean <;> first | rfl | exact (hasTriad rfl).elim

/-- No disclosure, or a row without a triad, proposes no pull. -/
theorem no_pull_without_disclosure (actor : Subject) (v : Virtue) (n : Usize) (c : Cause) :
    pull ⟨actor, v, n, .«ἌδηλοςῬοπή»⟩ = ok none ∧
      pull ⟨actor, v, n, .«ἌνευΤριάδος»⟩ = ok none ∧
      pull ⟨actor, .«Δικαιοσύνη», n, c⟩ = ok none := by
  refine ⟨?_, ?_, ?_⟩
  · cases v <;> rfl
  · cases v <;> rfl
  · rfl

/-- End and pull inspect the row and disclosed lean, not the witness or metadata. -/
theorem advice_independent_of_metadata (a b : Subject) (v : Virtue) (m n : Usize)
    (left right : Witness) (lean : State) :
    goal ⟨a, v, m, .«ἘκΠεπραγμένου» left lean⟩ =
        goal ⟨b, v, n, .«ἘκΠεπραγμένου» right lean⟩ ∧
      pull ⟨a, v, m, .«ἘκΠεπραγμένου» left lean⟩ =
        pull ⟨b, v, n, .«ἘκΠεπραγμένου» right lean⟩ := by
  constructor <;> cases v <;> cases lean <;> rfl

/-- Conditional cancellation in R-10's model: the mean end, realized under the same lean
    dragged by the advised pull, returns the row's mean. -/
theorem correction_at_fixed_lean (actor : Subject) (v : Virtue) (n : Usize)
    (witness : Witness) (lean : State) (hasTriad : triad v ≠ ok none) :
    (do let advice ← make actor v n (.«ἘκΠεπραγμένου» witness lean)
        let target ← goal advice
        let drawn ← pull advice
        let dragged ← drag lean drawn
        realize target dragged) = mean v := by
  cases v <;> cases lean <;> first | rfl | exact (hasTriad rfl).elim

/-- A successful selection can feed the constructor; its upstream adapter is not extracted. -/
theorem selected_correction {I : Type}
    (iterator : CorrectionWindow.Iterator I Witness) (cursor : I)
    (actor : Subject) (v : Virtue) (n : Usize) (witness : Witness) (lean : State)
    (selected : CorrectionWindow.select iterator cursor n v = ok (some (witness, lean)))
    (hasTriad : triad v ≠ ok none) :
    (do let found ← CorrectionWindow.select iterator cursor n v
        match found with
        | none => mean v
        | some (deed, tendency) =>
          let advice ← make actor v n (.«ἘκΠεπραγμένου» deed tendency)
          let target ← goal advice
          let drawn ← pull advice
          let dragged ← drag lean drawn
          realize target dragged) = mean v := by
  rw [selected]
  exact correction_at_fixed_lean actor v n witness lean hasTriad

/-- Unknown evidence and the justice dyad both admit nonmean results after mean advice. -/
theorem fallback_is_not_correction (actor : Subject) (n : Usize) :
    (do let advice := (⟨actor, .«Ἀλήθεια», n, .«ἌδηλοςῬοπή»⟩ : Advice)
        let target ← goal advice
        let drawn ← pull advice
        let dragged ← drag .«Ὑπερβολή» drawn
        realize target dragged) = ok .«Ἀλαζονεία» ∧
    (do let advice := (⟨actor, .«Δικαιοσύνη», n, .«ἌνευΤριάδος»⟩ : Advice)
        let target ← goal advice
        let drawn ← pull advice
        let dragged ← drag .«Ὑπερβολή» drawn
        realize target dragged) = ok .«Ἀδικία» := by
  exact ⟨rfl, rfl⟩

/-- Keeping an old pull after its tendency disappears can overshoot. -/
theorem stale_tendency_overshoots (actor : Subject) (n : Usize) (witness : Witness) :
    (do let advice := (⟨actor, .«Ἀλήθεια», n, .«ἘκΠεπραγμένου» witness .«Ὑπερβολή»⟩ : Advice)
        let target ← goal advice
        let drawn ← pull advice
        let dragged ← drag .«Μέσον» drawn
        realize target dragged) = ok .«Εἰρωνεία» := by
  rfl

/-- The adviser's effective aim: an end without a pull is itself; a triad's mean with a
    pull is the position the old contrary aim named, so disclosure reads both alike. -/
theorem effective_aim_is_contrary (v : Virtue) (drawn : Pull) (aim : Spectrum)
    (hasTriad : triad v ≠ ok none) :
    effective aim none = ok (some aim) ∧
      (do let target ← mean v
          effective target (some drawn)) =
        (do let target ← mean v
            let state ← pullState drawn
            let old ← realize target state
            ok (some old)) := by
  refine ⟨rfl, ?_⟩
  cases v <;> cases drawn <;> first | rfl | exact (hasTriad rfl).elim

/-- info: 'Ethos.Verification.CorrectionAdvice.constructor_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constructor_observations

/-- info: 'Ethos.Verification.CorrectionAdvice.goal_is_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goal_is_mean

/-- info: 'Ethos.Verification.CorrectionAdvice.goal_total_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goal_total_row

/-- info: 'Ethos.Verification.CorrectionAdvice.pull_is_contrary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pull_is_contrary

/-- info: 'Ethos.Verification.CorrectionAdvice.no_pull_without_disclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms no_pull_without_disclosure

/-- info: 'Ethos.Verification.CorrectionAdvice.advice_independent_of_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms advice_independent_of_metadata

/-- info: 'Ethos.Verification.CorrectionAdvice.correction_at_fixed_lean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms correction_at_fixed_lean

/-- info: 'Ethos.Verification.CorrectionAdvice.selected_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selected_correction

/-- info: 'Ethos.Verification.CorrectionAdvice.fallback_is_not_correction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fallback_is_not_correction

/-- info: 'Ethos.Verification.CorrectionAdvice.stale_tendency_overshoots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stale_tendency_overshoots

/-- info: 'Ethos.Verification.CorrectionAdvice.effective_aim_is_contrary' does not depend on any axioms -/
#guard_msgs in
#print axioms effective_aim_is_contrary

end Ethos.Verification.CorrectionAdvice
