import Readings.Funs

/-!
# Additivity under order-preserving scene deletions

Poetics 8 asks whether moving or removing a part disturbs the whole
(Ποιητ. 8 1451a30-35). Here the scene order is fixed, every deletion is
assumed meaningful, and one integer observation is supplied for each result.
The arithmetic tests whether the observation admits constant contributions
from individual scenes.
-/

namespace Ethos.Verification.SceneDeletion

/-- The booleans select an order-preserving subsequence of a fixed scene list. -/
def Cube : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

def Weights : Nat → Type
  | 0 => Unit
  | n + 1 => Int × Weights n

def selectedWeight : (n : Nat) → Weights n → Cube n → Int
  | 0, _, _ => 0
  | n + 1, (w, weights), (keep, rest) =>
      (if keep then w else 0) + selectedWeight n weights rest

def Represents (n : Nat) (read : Cube n → Int) (base : Int) (weights : Weights n) : Prop :=
  ∀ x, read x = base + selectedWeight n weights x

def Additive (n : Nat) (read : Cube n → Int) : Prop :=
  ∃ (base : Int) (weights : Weights n), Represents n read base weights

def Adjacent : (n : Nat) → Cube n → Cube n → Prop
  | 0, _, _ => False
  | n + 1, (b, x), (c, y) => (b ≠ c ∧ x = y) ∨ (b = c ∧ Adjacent n x y)

/-- A two-coordinate square stays on one face or crosses between the faces. -/
def ZeroSquares : (n : Nat) → (Cube n → Int) → Prop
  | 0, _ => True
  | n + 1, read =>
      ZeroSquares n (fun x => read (false, x)) ∧
      ZeroSquares n (fun x => read (true, x)) ∧
      ∀ x y, Adjacent n x y →
        read (true, x) - read (false, x) = read (true, y) - read (false, y)

def empty : (n : Nat) → Cube n
  | 0 => ()
  | n + 1 => (false, empty n)

private theorem const_of_adjacent {α : Type} :
    ∀ (n : Nat) (f : Cube n → α),
      (∀ x y, Adjacent n x y → f x = f y) → ∀ x y, f x = f y := by
  intro n
  induction n with
  | zero =>
    rintro f _ ⟨⟩ ⟨⟩
    rfl
  | succ n ih =>
    rintro f h ⟨b, x⟩ ⟨c, y⟩
    have tail := ih (fun a => f (b, a))
      (fun a d ha => h (b, a) (b, d) (Or.inr ⟨rfl, ha⟩)) x y
    have head : f (b, y) = f (c, y) := by
      by_cases same : b = c
      · rw [same]
      · exact h (b, y) (c, y) (Or.inl ⟨same, rfl⟩)
    exact tail.trans head

theorem additive_iff_zero_squares (n : Nat) (read : Cube n → Int) :
    Additive n read ↔ ZeroSquares n read := by
  induction n with
  | zero =>
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨read (), (), fun ⟨⟩ => by simp [selectedWeight]⟩
  | succ n ih =>
    constructor
    · rintro ⟨base, ⟨first, rest⟩, spec⟩
      have low (x : Cube n) : read (false, x) = base + selectedWeight n rest x := by
        simpa [selectedWeight] using spec (false, x)
      have high (x : Cube n) : read (true, x) = base + first + selectedWeight n rest x := by
        have hx : read (true, x) = base + (first + selectedWeight n rest x) := by
          simpa [selectedWeight] using spec (true, x)
        omega
      change ZeroSquares n _ ∧ ZeroSquares n _ ∧ _
      refine ⟨(ih _).1 ⟨base, rest, low⟩, (ih _).1 ⟨base + first, rest, high⟩, ?_⟩
      intro x y _
      rw [high x, low x, high y, low y]
      omega
    · intro squares
      obtain ⟨low, _, between⟩ := squares
      obtain ⟨base, rest, spec⟩ := (ih _).2 low
      let delta (x : Cube n) : Int := read (true, x) - read (false, x)
      have step := const_of_adjacent n delta between
      refine ⟨base, (delta (empty n), rest), ?_⟩
      rintro ⟨b, x⟩
      have hx := spec x
      cases b
      · simpa [selectedWeight] using hx
      · have same : read (true, x) - read (false, x) = delta (empty n) :=
          step x (empty n)
        simp only [selectedWeight, if_true]
        change read (false, x) = base + selectedWeight n rest x at hx
        omega

/-- Each successive contribution is its singleton reading minus the empty reading. -/
def canonicalWeights : (n : Nat) → (Cube n → Int) → Weights n
  | 0, _ => ()
  | n + 1, read =>
    (read (true, empty n) - read (false, empty n), canonicalWeights n (fun x => read (false, x)))

def singleton : (n : Nat) → Fin n → Cube n
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases (true, empty n) (fun j => (false, singleton n j)) i

def weightAt : (n : Nat) → Weights n → Fin n → Int
  | 0, _, i => Fin.elim0 i
  | n + 1, (w, ws), i => Fin.cases w (fun j => weightAt n ws j) i

theorem canonical_weight_at (n : Nat) (read : Cube n → Int) (i : Fin n) :
    weightAt n (canonicalWeights n read) i = read (singleton n i) - read (empty n) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun x => read (false, x)) j

private theorem selected_empty (n : Nat) (ws : Weights n) :
    selectedWeight n ws (empty n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rcases ws with ⟨w, ws⟩; simp [empty, selectedWeight, ih]

/-- Every representation has the same baseline and the same ordered tuple
of coefficients, including for the empty list of scenes. -/
theorem coefficients_forced (n : Nat) (read : Cube n → Int) (base : Int) (ws : Weights n)
    (h : Represents n read base ws) :
    base = read (empty n) ∧ ws = canonicalWeights n read := by
  constructor
  · simpa only [selected_empty, Int.add_zero] using (h (empty n)).symm
  · induction n with
    | zero => cases ws; rfl
    | succ n ih =>
      rcases ws with ⟨w, ws⟩
      have low : Represents n (fun x => read (false, x)) base ws := by
        intro x; simpa [selectedWeight] using h (false, x)
      have off := h (false, empty n)
      have on := h (true, empty n)
      simp [selectedWeight, selected_empty] at off on
      have hw : w = read (true, empty n) - read (false, empty n) := by omega
      exact Prod.ext hw (ih (fun x => read (false, x)) ws low)

theorem additive_iff_reconstructed (n : Nat) (read : Cube n → Int) :
    Additive n read ↔ Represents n read (read (empty n)) (canonicalWeights n read) := by
  constructor
  · rintro ⟨base, ws, h⟩
    obtain ⟨hb, hw⟩ := coefficients_forced n read base ws h
    simpa only [← hb, ← hw] using h
  · intro h; exact ⟨_, _, h⟩

def disclosed : Cube 2 → Int
  | (a, b, ()) => if a || b then 1 else 0

theorem redundant_disclosures_are_not_additive : ¬ Additive 2 disclosed := by
  intro additive
  have square : 1 - (0 : Int) = 1 - 1 :=
    ((additive_iff_zero_squares 2 disclosed).1 additive).2.2
      (false, ()) (true, ()) (Or.inl ⟨by decide, rfl⟩)
  omega

/-! ## The three-scene extracted checker -/

open Aeneas Aeneas.Std Result readings

def observation (t : SceneDeletionTable) : Cube 3 → Int
  | (false, false, false, ()) => t.empty.val
  | (true, false, false, ()) => t.first.val
  | (false, true, false, ()) => t.second.val
  | (false, false, true, ()) => t.third.val
  | (true, true, false, ()) => t.first_second.val
  | (true, false, true, ()) => t.first_third.val
  | (false, true, true, ()) => t.second_third.val
  | (true, true, true, ()) => t.all.val

private structure SquareRows where
  neither : I16
  one : I16
  other : I16
  both : I16

private def rows (t : SceneDeletionTable) : DeletionSquare → SquareRows
  | .FirstSecondWithoutThird => ⟨t.empty, t.first, t.second, t.first_second⟩
  | .FirstSecondWithThird => ⟨t.third, t.first_third, t.second_third, t.all⟩
  | .FirstThirdWithoutSecond => ⟨t.empty, t.first, t.third, t.first_third⟩
  | .FirstThirdWithSecond => ⟨t.second, t.first_second, t.second_third, t.all⟩
  | .SecondThirdWithoutFirst => ⟨t.empty, t.second, t.third, t.second_third⟩
  | .SecondThirdWithFirst => ⟨t.first, t.first_second, t.first_third, t.all⟩

def Balanced (t : SceneDeletionTable) (s : DeletionSquare) : Prop :=
  (rows t s).neither.val + (rows t s).both.val = (rows t s).one.val + (rows t s).other.val

private instance (t : SceneDeletionTable) (s : DeletionSquare) : Decidable (Balanced t s) :=
  by unfold Balanced; infer_instance

def squareOrder : List DeletionSquare :=
  [.FirstSecondWithoutThird, .FirstSecondWithThird, .FirstThirdWithoutSecond,
   .FirstThirdWithSecond, .SecondThirdWithoutFirst, .SecondThirdWithFirst]

def firstViolation? (t : SceneDeletionTable) : Option DeletionSquare :=
  squareOrder.find? (fun s => decide (¬ Balanced t s))

def FirstViolation (t : SceneDeletionTable) (s : DeletionSquare) : Prop :=
  ¬ Balanced t s ∧ ∃ before after, squareOrder = before ++ s :: after ∧ ∀ r ∈ before, Balanced t r

theorem firstViolation_some_iff (t : SceneDeletionTable) (s : DeletionSquare) :
    firstViolation? t = some s ↔ FirstViolation t s := by
  simp [firstViolation?, FirstViolation, List.find?_eq_some_iff_append]

private theorem all_squares_listed (s : DeletionSquare) : s ∈ squareOrder := by
  cases s <;> simp [squareOrder]

/-- The six named cube faces cover both values of the third coordinate for
each pair of toggled scenes. -/
theorem table_additive_iff_balanced (t : SceneDeletionTable) :
    Additive 3 (observation t) ↔ ∀ s, Balanced t s := by
  rw [additive_iff_reconstructed]
  constructor
  · intro h s
    have ab := h (true, true, false, ())
    have ac := h (true, false, true, ())
    have bc := h (false, true, true, ())
    have abc := h (true, true, true, ())
    simp [observation, empty, canonicalWeights, selectedWeight] at ab ac bc abc
    cases s <;> simp only [Balanced, rows] <;> omega
  · intro h x
    have ab := h .FirstSecondWithoutThird
    have ac := h .FirstThirdWithoutSecond
    have bc := h .SecondThirdWithoutFirst
    have abc := h .FirstSecondWithThird
    simp only [Balanced, rows] at ab ac bc abc
    rcases x with ⟨a, b, c, ⟨⟩⟩
    cases a <;> cases b <;> cases c <;> simp [observation, empty, canonicalWeights, selectedWeight] <;> omega

theorem firstViolation_none_iff_additive (t : SceneDeletionTable) :
    firstViolation? t = none ↔ Additive 3 (observation t) := by
  rw [table_additive_iff_balanced]
  simp only [firstViolation?, List.find?_eq_none, decide_eq_true_eq, not_not]
  exact ⟨fun h s => h s (all_squares_listed s), fun h s _ => h s⟩

def payloadWeights (c : SceneContributions) : Weights 3 := (c.first.val, c.second.val, c.third.val, ())

def CanonicalPayload (t : SceneDeletionTable) (c : SceneContributions) : Prop :=
  c.baseline.val = t.empty.val ∧ c.first.val = t.first.val - t.empty.val ∧
  c.second.val = t.second.val - t.empty.val ∧ c.third.val = t.third.val - t.empty.val

private theorem canonical_payload_represents {t : SceneDeletionTable} {c : SceneContributions}
    (canonical : CanonicalPayload t c) (h : Additive 3 (observation t)) :
    Represents 3 (observation t) c.baseline.val (payloadWeights c) := by
  obtain ⟨hb, ha, hs, ht⟩ := canonical
  have ebase : c.baseline.val = observation t (empty 3) := hb
  have eweights : payloadWeights c = canonicalWeights 3 (observation t) := by
    simp [payloadWeights, canonicalWeights, empty, observation, ha, hs, ht]
  rw [ebase, eweights]
  exact (additive_iff_reconstructed ..).1 h

private theorem widen (x : I16) : (x.cast .I32).val = x.val := by simp

private theorem bounds (x : I16) : -32768 ≤ x.val ∧ x.val ≤ 32767 := by
  scalar_tac

private theorem widenedAdd (x y : I16) :
    ∃ z : I32, x.cast .I32 + y.cast .I32 = ok z ∧ z.val = x.val + y.val := by
  have hx := bounds x
  have hy := bounds y
  have hmin : I32.min ≤ (x.cast .I32).val + (y.cast .I32).val := by
    rw [widen, widen]
    simp only [I32.min, I32.numBits, IScalarTy.numBits]
    omega
  have hmax : (x.cast .I32).val + (y.cast .I32).val ≤ I32.max := by
    rw [widen, widen]
    simp only [I32.max, I32.numBits, IScalarTy.numBits]
    omega
  simpa only [widen] using WP.spec_imp_exists (I32.add_spec hmin hmax)

private theorem widenedSub (x y : I16) :
    ∃ z : I32, x.cast .I32 - y.cast .I32 = ok z ∧ z.val = x.val - y.val := by
  have hx := bounds x
  have hy := bounds y
  have hmin : I32.min ≤ (x.cast .I32).val - (y.cast .I32).val := by
    rw [widen, widen]
    simp only [I32.min, I32.numBits, IScalarTy.numBits]
    omega
  have hmax : (x.cast .I32).val - (y.cast .I32).val ≤ I32.max := by
    rw [widen, widen]
    simp only [I32.max, I32.numBits, IScalarTy.numBits]
    omega
  simpa only [widen] using WP.spec_imp_exists (I32.sub_spec hmin hmax)

theorem deletion_square_balanced_exact (neither one other both : I16) :
    deletion_square_balanced neither one other both =
      ok (decide (neither.val + both.val = one.val + other.val)) := by
  obtain ⟨left, hl, vl⟩ := widenedAdd neither both
  obtain ⟨right, hr, vr⟩ := widenedAdd one other
  simp only [deletion_square_balanced, lift, bind_tc_ok, hl, hr, IScalar.eq_equiv, vl, vr]

private theorem check_square (t : SceneDeletionTable) (s : DeletionSquare) :
    deletion_square_balanced (rows t s).neither (rows t s).one (rows t s).other (rows t s).both =
      ok (decide (Balanced t s)) :=
  deletion_square_balanced_exact ..

/-- The extracted call always succeeds. Its negative result is the earliest
violated named square in the supplied order; its positive data are canonical. -/
theorem fit_scene_contributions_exact (t : SceneDeletionTable) :
    ∃ c, CanonicalPayload t c ∧ fit_scene_contributions t =
      ok (match firstViolation? t with
          | none => .Fits c
          | some s => .NonAdditive s) := by
  obtain ⟨a, ra, va⟩ := widenedSub t.first t.empty
  obtain ⟨b, rb, vb⟩ := widenedSub t.second t.empty
  obtain ⟨c, rc, vc⟩ := widenedSub t.third t.empty
  refine ⟨⟨t.empty.cast .I32, a, b, c⟩, ⟨widen _, va, vb, vc⟩, ?_⟩
  have c₁ := check_square t .FirstSecondWithoutThird
  have c₂ := check_square t .FirstSecondWithThird
  have c₃ := check_square t .FirstThirdWithoutSecond
  have c₄ := check_square t .FirstThirdWithSecond
  have c₅ := check_square t .SecondThirdWithoutFirst
  have c₆ := check_square t .SecondThirdWithFirst
  simp only [rows] at c₁ c₂ c₃ c₄ c₅ c₆
  simp only [fit_scene_contributions, c₁, c₂, c₃, c₄, c₅, c₆, lift, ra, rb, rc, bind_tc_ok,
    firstViolation?, squareOrder, List.find?_cons, List.find?_nil, decide_eq_true_eq]
  by_cases h₁ : Balanced t .FirstSecondWithoutThird <;> simp [h₁]
  by_cases h₂ : Balanced t .FirstSecondWithThird <;> simp [h₂]
  by_cases h₃ : Balanced t .FirstThirdWithoutSecond <;> simp [h₃]
  by_cases h₄ : Balanced t .FirstThirdWithSecond <;> simp [h₄]
  by_cases h₅ : Balanced t .SecondThirdWithoutFirst <;> simp [h₅]
  by_cases h₆ : Balanced t .SecondThirdWithFirst <;> simp [h₆]

theorem returned_fit_iff_additive (t : SceneDeletionTable) :
    (∃ c, fit_scene_contributions t = ok (.Fits c)) ↔ Additive 3 (observation t) := by
  obtain ⟨c, _, run⟩ := fit_scene_contributions_exact t
  rw [run, ← firstViolation_none_iff_additive]
  cases firstViolation? t <;> simp

theorem returned_nonadditive_iff (t : SceneDeletionTable) (s : DeletionSquare) :
    fit_scene_contributions t = ok (.NonAdditive s) ↔ FirstViolation t s := by
  obtain ⟨c, _, run⟩ := fit_scene_contributions_exact t
  rw [run, ← firstViolation_some_iff]
  cases firstViolation? t <;> simp

theorem returned_payload_reconstructs {t : SceneDeletionTable} {c : SceneContributions}
    (run : fit_scene_contributions t = ok (.Fits c)) :
    CanonicalPayload t c ∧ Represents 3 (observation t) c.baseline.val (payloadWeights c) := by
  obtain ⟨d, canonical, actual⟩ := fit_scene_contributions_exact t
  have ha := (returned_fit_iff_additive t).1 ⟨c, run⟩
  have noFailure := (firstViolation_none_iff_additive t).2 ha
  rw [noFailure] at actual
  have eq := SceneDeletionFit.Fits.inj (Result.ok.inj (actual.symm.trans run))
  subst d
  exact ⟨canonical, canonical_payload_represents canonical ha⟩

/-- Each returned negative certificate identifies a nonzero square and
rules out every assignment of constant individual scene contributions. -/
theorem returned_square_refutes {t : SceneDeletionTable} {s : DeletionSquare}
    (run : fit_scene_contributions t = ok (.NonAdditive s)) :
    ¬ Balanced t s ∧ ¬ Additive 3 (observation t) := by
  have violated := ((returned_nonadditive_iff t s).1 run).1
  exact ⟨violated, fun fit => violated ((table_additive_iff_balanced t).1 fit s)⟩

private theorem parallel_faces (t : SceneDeletionTable)
    (low : Balanced t .FirstSecondWithoutThird) (high : Balanced t .FirstSecondWithThird) :
    (Balanced t .FirstThirdWithoutSecond ↔ Balanced t .FirstThirdWithSecond) ∧
    (Balanced t .SecondThirdWithoutFirst ↔ Balanced t .SecondThirdWithFirst) := by
  simp only [Balanced, rows] at low high ⊢
  constructor <;> constructor <;> intro h <;> omega

/-- The difference between opposite face imbalances is the same third-order
difference for each pair. Once the first pair balances on both faces, only
one face from each other pair needs to be checked. -/
theorem table_additive_iff_four_faces (t : SceneDeletionTable) :
    Additive 3 (observation t) ↔ Balanced t .FirstSecondWithoutThird ∧
      Balanced t .FirstSecondWithThird ∧ Balanced t .FirstThirdWithoutSecond ∧
      Balanced t .SecondThirdWithoutFirst := by
  rw [table_additive_iff_balanced]
  constructor
  · intro h; exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨h₁, h₂, h₃, h₅⟩ s
    obtain ⟨ac, bc⟩ := parallel_faces t h₁ h₂
    cases s <;> first | assumption | exact ac.1 h₃ | exact bc.1 h₅

theorem two_upper_faces_never_first (t : SceneDeletionTable) :
    fit_scene_contributions t ≠ ok (.NonAdditive .FirstThirdWithSecond) ∧
    fit_scene_contributions t ≠ ok (.NonAdditive .SecondThirdWithFirst) := by
  simp only [ne_eq, returned_nonadditive_iff, ← firstViolation_some_iff, firstViolation?,
    squareOrder, List.find?_cons, List.find?_nil]
  by_cases h₁ : Balanced t .FirstSecondWithoutThird <;> simp [h₁]
  by_cases h₂ : Balanced t .FirstSecondWithThird <;> simp [h₂]
  obtain ⟨ac, bc⟩ := parallel_faces t h₁ h₂
  by_cases h₃ : Balanced t .FirstThirdWithoutSecond <;> simp [h₃]
  simp [ac.1 h₃]
  by_cases h₅ : Balanced t .SecondThirdWithoutFirst <;> simp [h₅]
  simp [bc.1 h₅]

private def interactionTable (ab ac bc abc : I16) : SceneDeletionTable :=
  ⟨0#i16, 0#i16, 0#i16, 0#i16, ab, ac, bc, abc⟩

/-- Exactly four tags can be the first failure. The two other faces can be
imbalanced too, but a preceding face will already have failed. -/
theorem reachable_first_iff (s : DeletionSquare) :
    (∃ t, fit_scene_contributions t = ok (.NonAdditive s)) ↔
      s ≠ .FirstThirdWithSecond ∧ s ≠ .SecondThirdWithFirst := by
  constructor
  · rintro ⟨t, run⟩
    constructor <;> rintro rfl
    · exact (two_upper_faces_never_first t).1 run
    · exact (two_upper_faces_never_first t).2 run
  · rintro ⟨h₄, h₆⟩
    simp only [returned_nonadditive_iff, ← firstViolation_some_iff]
    cases s with
    | FirstSecondWithoutThird => exact ⟨interactionTable 1#i16 0#i16 0#i16 0#i16, rfl⟩
    | FirstSecondWithThird => exact ⟨interactionTable 0#i16 0#i16 0#i16 1#i16, rfl⟩
    | FirstThirdWithoutSecond => exact ⟨interactionTable 0#i16 1#i16 0#i16 1#i16, rfl⟩
    | FirstThirdWithSecond => exact (h₄ rfl).elim
    | SecondThirdWithoutFirst => exact ⟨interactionTable 0#i16 0#i16 1#i16 1#i16, rfl⟩
    | SecondThirdWithFirst => exact (h₆ rfl).elim

/-- info: 'Ethos.Verification.SceneDeletion.additive_iff_zero_squares' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms additive_iff_zero_squares

/-- info: 'Ethos.Verification.SceneDeletion.canonical_weight_at' depends on axioms: [propext] -/
#guard_msgs in
#print axioms canonical_weight_at

/-- info: 'Ethos.Verification.SceneDeletion.coefficients_forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms coefficients_forced

/-- info: 'Ethos.Verification.SceneDeletion.additive_iff_reconstructed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms additive_iff_reconstructed

/-- info: 'Ethos.Verification.SceneDeletion.redundant_disclosures_are_not_additive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms redundant_disclosures_are_not_additive

/-- info: 'Ethos.Verification.SceneDeletion.firstViolation_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms firstViolation_some_iff

/-- info: 'Ethos.Verification.SceneDeletion.table_additive_iff_balanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms table_additive_iff_balanced

/-- info: 'Ethos.Verification.SceneDeletion.firstViolation_none_iff_additive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms firstViolation_none_iff_additive

/-- info: 'Ethos.Verification.SceneDeletion.deletion_square_balanced_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms deletion_square_balanced_exact

/-- info: 'Ethos.Verification.SceneDeletion.fit_scene_contributions_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fit_scene_contributions_exact

/-- info: 'Ethos.Verification.SceneDeletion.returned_fit_iff_additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_fit_iff_additive

/-- info: 'Ethos.Verification.SceneDeletion.returned_nonadditive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_nonadditive_iff

/-- info: 'Ethos.Verification.SceneDeletion.returned_payload_reconstructs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms returned_payload_reconstructs

/-- info: 'Ethos.Verification.SceneDeletion.returned_square_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_square_refutes

/-- info: 'Ethos.Verification.SceneDeletion.table_additive_iff_four_faces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms table_additive_iff_four_faces

/-- info: 'Ethos.Verification.SceneDeletion.two_upper_faces_never_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms two_upper_faces_never_first

/-- info: 'Ethos.Verification.SceneDeletion.reachable_first_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reachable_first_iff

end Ethos.Verification.SceneDeletion
