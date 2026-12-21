import Ethos.Verification.CorrectionAdvice
import Ethos.Verification.DeclaredAim

open Aeneas Aeneas.Std Result

/-!
# The limits of the composition law

RQ16 §9 states five propositions about the stipulated law `aim ⊕ (lean ⊕ pull)`
with a mean aim, a projected lean and an applied pull. Propositions 1 to 4 are
proved here over the extracted bodies of `συντιθέναι`, `ἐναντία`, `Ἕλξις::κατάστασις`,
`πραγματοῦσθαι_κατὰ_ἦθος`, `ἀποκαλύπτειν` and `permits_pull` in the Correction lane.

The kernel (`πυρήν.rs`) is not extracted. Its order, project the lean, compose it with the
caller's pull, realize the aim under the composed lean, is `CorrectionAdvice.drag` followed
by `realize`, written below as `realizeAfter`. The Stock lane's selected reading
(`StockComposition.realize_reading_observations`) realizes the same `realize aim dragged`
with `dragged` the same `drag lean (some drawn)`, so both paths share this law.

Proposition 5, origin independence, is not a theorem: no extracted composition, neither
`συντιθέναι`, `drag`, `realize` nor the Stock `realize_reading`, takes an origin argument,
so an identical direction supplied by the caller or by any future faculty yields the same
result by type. Habituation (`ἐθίζειν`) is not extracted; its Rust signature reads only
the realized leader and means. Neither is a claim about inward agency (RQ16 §9, §10.1).
-/

namespace Ethos.Verification.CompositionLaw

open Ethos.Verification.Correction
open Ethos.Verification.CorrectionAdvice (Pull drag pullState compose contrary mean)
open Ethos.Verification.DeclaredAim (permits permits_iff)

/-- The kernel order: realize the aim under the projected lean dragged by the pull. -/
def realizeAfter (aim : Spectrum) (lean : State) (drawn : Option Pull) : Result Spectrum := do
  let dragged ← drag lean drawn
  realize aim dragged

/-- The row's mean aim realized under the dragged lean. -/
def atMean (v : Virtue) (lean : State) (drawn : Option Pull) : Result Spectrum := do
  let target ← mean v
  realizeAfter target lean drawn

/-- The row's position named by a state, read off the mean (a triad's
    `κατὰ_κατάστασιν`). -/
def position (v : Virtue) (state : State) : Result Spectrum := do
  let target ← mean v
  realize target state

/-- The extreme a pull draws toward in the row. -/
def extreme (v : Virtue) (drawn : Pull) : Result Spectrum := do
  let state ← pullState drawn
  position v state

/-- The extreme opposite the pull's own. -/
def opposite (v : Virtue) (drawn : Pull) : Result Spectrum := do
  let state ← pullState drawn
  let other ← contrary state
  position v other

/-- The projection contrary to the pull. -/
def counter (drawn : Pull) : Result State := do
  let state ← pullState drawn
  contrary state

/-- Proposition 1, countercorrection. Every applied pull contrary to the actual
    projection realizes the row's mean. `correction_at_fixed_lean` is the instance in
    which the pull is the adviser's (`pull_is_contrary`) and the projection is the one
    disclosed; here the projection is any lean contrary to the pull, whatever its source.
    The raw law needs no triad premise; on the justice dyad no pull is admitted
    (`aims_differ`, `DeclaredAim.justice_rejects_pull`). -/
theorem countercorrection (v : Virtue) (drawn : Pull) (lean : State)
    (contra : counter drawn = ok lean) :
    atMean v lean (some drawn) = mean v := by
  cases v <;> cases drawn <;> cases lean <;>
    first | rfl | exact absurd contra (by decide)

/-- Proposition 2, range. After an applied pull the mean aim realizes the mean or the
    pull's own extreme. -/
theorem range_after_pull (v : Virtue) (drawn : Pull) (lean : State)
    (hasTriad : triad v ≠ ok none) :
    atMean v lean (some drawn) = mean v ∨ atMean v lean (some drawn) = extreme v drawn := by
  cases v <;> cases drawn <;> cases lean <;>
    first | exact (hasTriad rfl).elim | exact Or.inl rfl | exact Or.inr rfl

/-- Proposition 2, the excluded result: never the extreme opposite the pull. -/
theorem never_opposite_extreme (v : Virtue) (drawn : Pull) (lean : State)
    (hasTriad : triad v ≠ ok none) :
    atMean v lean (some drawn) ≠ opposite v drawn := by
  cases v <;> cases drawn <;> cases lean <;>
    first | exact (hasTriad rfl).elim | decide

/-- Proposition 3, the unpulled fiber: the mean aim realizes the position named by the
    lean, and only that lean. -/
theorem unpulled_fiber (v : Virtue) (lean state : State) (hasTriad : triad v ≠ ok none) :
    atMean v lean none = position v state ↔ lean = state := by
  cases v <;> cases lean <;> cases state <;>
    first | exact (hasTriad rfl).elim | decide

/-- Proposition 3, the corrected fiber: a pulled mean result fixes the lean as the
    pull's contrary. -/
theorem corrected_fiber (v : Virtue) (drawn : Pull) (lean : State)
    (hasTriad : triad v ≠ ok none) :
    atMean v lean (some drawn) = mean v ↔ counter drawn = ok lean := by
  cases v <;> cases drawn <;> cases lean <;>
    first | exact (hasTriad rfl).elim | decide

/-- Proposition 3, the two-valued fiber: a pulled result at the pull's extreme leaves the
    lean at the mean or the pull's own direction. -/
theorem saturated_fiber (v : Virtue) (drawn : Pull) (lean : State)
    (hasTriad : triad v ≠ ok none) :
    atMean v lean (some drawn) = extreme v drawn ↔
      lean = .«Μέσον» ∨ pullState drawn = ok lean := by
  cases v <;> cases drawn <;> cases lean <;>
    first | exact (hasTriad rfl).elim | decide

/-- Proposition 3, the empty fiber: no lean pairs a pull with the opposite extreme. -/
theorem impossible_pairs (v : Virtue) (drawn : Pull) (hasTriad : triad v ≠ ok none) :
    ¬ ∃ lean, atMean v lean (some drawn) = opposite v drawn :=
  fun ⟨lean, h⟩ => never_opposite_extreme v drawn lean hasTriad h

/-- Proposition 3 as the adviser reads it. With the mean aim unpulled and the effective aim
    (`effective_aim_is_contrary`: the pull's extreme) pulled, `ἀποκαλύπτειν` returns the
    lean on the singleton fibers (unpulled deed; pulled deed with mean result) and nothing
    on the saturated fiber. These are instances of `disclosure_iff_unique` and
    `no_disclosure_iff`; `saturated_fiber_abstains` derives the latter case from them. -/
theorem disclosure_on_singleton_fibers (v : Virtue) (hasTriad : triad v ≠ ok none) :
    (∀ lean, (do let target ← mean v
                 let realized ← atMean v lean none
                 disclose target realized v) = ok (some lean)) ∧
    (∀ drawn lean, (do let aim ← extreme v drawn
                       let realized ← atMean v lean (some drawn)
                       disclose aim realized v) =
        if counter drawn = ok lean then ok (some lean) else ok none) := by
  refine ⟨fun lean => ?_, fun drawn lean => ?_⟩
  · cases v <;> cases lean <;> first | rfl | exact (hasTriad rfl).elim
  · cases v <;> cases drawn <;> cases lean <;>
      first | exact (hasTriad rfl).elim | decide

/-- The saturated fiber is two-valued under the admissible domain, so the inverse abstains
    by `no_disclosure_iff`. -/
theorem saturated_fiber_abstains (v : Virtue) (drawn : Pull) (aim : Spectrum)
    (hasTriad : triad v ≠ ok none) (isExtreme : extreme v drawn = ok aim) :
    ¬ ∃! lean, Admissible v lean ∧ realize aim lean = ok aim := by
  cases v <;> cases drawn <;>
    first | exact (hasTriad rfl).elim |
      (cases isExtreme; exact (no_disclosure_iff _ _ _ rfl).mp rfl)

/-- Proposition 4, operational equivalence: the mean aim with a pull realizes what the
    pull's extreme realizes unpulled, by commutativity. -/
theorem operational_equivalence (v : Virtue) (drawn : Pull) (lean : State)
    (hasTriad : triad v ≠ ok none) :
    atMean v lean (some drawn) =
      (do let aim ← extreme v drawn
          realizeAfter aim lean none) := by
  cases v <;> cases drawn <;> cases lean <;> first | rfl | exact (hasTriad rfl).elim

/-- Proposition 4, the declared aims differ: the mean and the pull's extreme are distinct,
    and the gate admits a pull on the mean and refuses every pull on the extreme. -/
theorem aims_differ (v : Virtue) (drawn : Pull) (hasTriad : triad v ≠ ok none) :
    mean v ≠ extreme v drawn ∧
      (do let target ← mean v
          permits (some target) (some drawn)) = ok true ∧
      ∀ other : Pull, (do let aim ← extreme v drawn
                          permits (some aim) (some other)) = ok false := by
  refine ⟨?_, ?_, fun other => ?_⟩
  · cases v <;> cases drawn <;> first | exact (hasTriad rfl).elim | decide
  · cases v <;> cases drawn <;> first | rfl | exact (hasTriad rfl).elim
  · cases v <;> cases drawn <;> cases other <;> rfl

/-- Right-associated three-fold composition, the kernel's `aim ⊕ (lean ⊕ pull)`. -/
def right (a b c : State) : Result State := do
  let inner ← compose b c
  compose a inner

/-- Left-associated three-fold composition, `(aim ⊕ lean) ⊕ pull`. -/
def left (a b c : State) : Result State := do
  let inner ← compose a b
  compose inner c

/-- The saturating sum is not associative: aim `Ἔλλειψις`, lean `Ἔλλειψις`, pull
    `Ὑπερβολή` gives `Ἔλλειψις` in the kernel's bracketing and the mean the other way. -/
theorem not_associative :
    right .«Ἔλλειψις» .«Ἔλλειψις» .«Ὑπερβολή» = ok .«Ἔλλειψις» ∧
      left .«Ἔλλειψις» .«Ἔλλειψις» .«Ὑπερβολή» = ok .«Μέσον» := by
  exact ⟨rfl, rfl⟩

/-- Exactly four of the 27 triples bracket differently (`algebra_results.json`). -/
theorem nonassociative_triples (a b c : State) :
    right a b c ≠ left a b c ↔
      (a, b, c) = (.«Ἔλλειψις», .«Ἔλλειψις», .«Ὑπερβολή») ∨
      (a, b, c) = (.«Ἔλλειψις», .«Ὑπερβολή», .«Ὑπερβολή») ∨
      (a, b, c) = (.«Ὑπερβολή», .«Ἔλλειψις», .«Ἔλλειψις») ∨
      (a, b, c) = (.«Ὑπερβολή», .«Ὑπερβολή», .«Ἔλλειψις») := by
  cases a <;> cases b <;> cases c <;> decide

/-- With the mean as the aim the bracketing is immaterial. -/
theorem mean_aim_brackets_alike (lean drawn : State) :
    right .«Μέσον» lean drawn = left .«Μέσον» lean drawn := by
  cases lean <;> cases drawn <;> rfl

/-- Every admitted pulled deed aims at its row's mean (`permits_iff`), so the bracketing
    matters only outside admission. -/
theorem admitted_pulled_deeds_aim_at_mean (aim : Spectrum) (drawn : Pull)
    (allowed : permits (some aim) (some drawn) = ok true) :
    ∃ v, row aim = ok v ∧ triad v ≠ ok none ∧ mean v = ok aim := by
  have compatible := (permits_iff _ _).mp allowed
  obtain ⟨known, same, triadicMean⟩ :=
    compatible.resolve_left (fun h => by cases h)
  cases same
  obtain ⟨v, t, hrow, htriad, hstate⟩ := triadicMean
  refine ⟨v, hrow, (by rw [htriad]; intro h; cases h), ?_⟩
  cases aim <;>
    simp only [row, ethos.«ἦθος».«φάσμα».«κατάλογος».«ἨθικὸνΦάσμα».«ἀρετή»,
      Result.ok.injEq] at hrow <;>
    subst hrow <;> first | rfl | exact absurd hstate (by decide)

/-- info: 'Ethos.Verification.CompositionLaw.countercorrection' does not depend on any axioms -/
#guard_msgs in
#print axioms countercorrection

/-- info: 'Ethos.Verification.CompositionLaw.range_after_pull' does not depend on any axioms -/
#guard_msgs in
#print axioms range_after_pull

/-- info: 'Ethos.Verification.CompositionLaw.never_opposite_extreme' does not depend on any axioms -/
#guard_msgs in
#print axioms never_opposite_extreme

/-- info: 'Ethos.Verification.CompositionLaw.unpulled_fiber' does not depend on any axioms -/
#guard_msgs in
#print axioms unpulled_fiber

/-- info: 'Ethos.Verification.CompositionLaw.corrected_fiber' does not depend on any axioms -/
#guard_msgs in
#print axioms corrected_fiber

/-- info: 'Ethos.Verification.CompositionLaw.saturated_fiber' does not depend on any axioms -/
#guard_msgs in
#print axioms saturated_fiber

/-- info: 'Ethos.Verification.CompositionLaw.impossible_pairs' does not depend on any axioms -/
#guard_msgs in
#print axioms impossible_pairs

/-- info: 'Ethos.Verification.CompositionLaw.disclosure_on_singleton_fibers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disclosure_on_singleton_fibers

/-- info: 'Ethos.Verification.CompositionLaw.saturated_fiber_abstains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms saturated_fiber_abstains

/-- info: 'Ethos.Verification.CompositionLaw.operational_equivalence' does not depend on any axioms -/
#guard_msgs in
#print axioms operational_equivalence

/-- info: 'Ethos.Verification.CompositionLaw.aims_differ' does not depend on any axioms -/
#guard_msgs in
#print axioms aims_differ

/-- info: 'Ethos.Verification.CompositionLaw.not_associative' does not depend on any axioms -/
#guard_msgs in
#print axioms not_associative

/-- info: 'Ethos.Verification.CompositionLaw.nonassociative_triples' does not depend on any axioms -/
#guard_msgs in
#print axioms nonassociative_triples

/-- info: 'Ethos.Verification.CompositionLaw.mean_aim_brackets_alike' does not depend on any axioms -/
#guard_msgs in
#print axioms mean_aim_brackets_alike

/-- info: 'Ethos.Verification.CompositionLaw.admitted_pulled_deeds_aim_at_mean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms admitted_pulled_deeds_aim_at_mean

end Ethos.Verification.CompositionLaw
