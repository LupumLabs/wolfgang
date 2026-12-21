import Mathlib.Data.Fintype.BigOperators

/-!
In the strength and temperance examples, the activity changes a capacity exercised
in later performances (Β.2 1104a25-35). This finite experiment takes its answers
and changes of state from supplied tables. A leaf must name the original state.
-/

set_option autoImplicit false

namespace Ethos.Verification.AdaptiveIdentification

variable {Origin State Probe : Type*}

/-- A finite plan chooses its next probe from the answer just observed. -/
inductive Tree (Origin Probe : Type*) where
  | name (original : Origin)
  | ask (probe : Probe) (child : Bool → Tree Origin Probe)

def Tree.depth : Tree Origin Probe → Nat
  | .name _ => 0
  | .ask _ child => max (child false).depth (child true).depth + 1

def run (output : Probe → State → Bool) (step : Probe → State → State) :
    Tree Origin Probe → State → Origin
  | .name guess, _ => guess
  | .ask p child, s => run output step (child (output p s)) (step p s)

/-- Each possible original label has a single current state. -/
abbrev Belief (Origin State : Type*) := Origin → Option State

def branch (output : Probe → State → Bool) (step : Probe → State → State)
    (b : Belief Origin State) (p : Probe) (bit : Bool) : Belief Origin State :=
  fun i => (b i).bind fun s => if output p s = bit then some (step p s) else none

def Possible (b : Belief Origin State) : Prop := ∃ i s, b i = some s

def AtMostOne (b : Belief Origin State) : Prop :=
  ∀ i s j u, b i = some s → b j = some u → i = j

def Identifies (output : Probe → State → Bool) (step : Probe → State → State)
    (t : Tree Origin Probe) (b : Belief Origin State) : Prop :=
  ∀ i s, b i = some s → run output step t s = i

def WinningStep (output : Probe → State → Bool) (step : Probe → State → State)
    (previous : Belief Origin State → Prop) (b : Belief Origin State) : Prop :=
  AtMostOne b ∨ ∃ p, ∀ bit, Possible (branch output step b p bit) →
    previous (branch output step b p bit)

def WinningAt (output : Probe → State → Bool) (step : Probe → State → State) :
    Nat → Belief Origin State → Prop
  | 0 => AtMostOne
  | n + 1 => WinningStep output step (WinningAt output step n)

def Winning (output : Probe → State → Bool) (step : Probe → State → State)
    (b : Belief Origin State) : Prop := ∃ n, WinningAt output step n b

section Beliefs

variable (output : Probe → State → Bool) (step : Probe → State → State)

private theorem branch_some_iff (b : Belief Origin State) (i : Origin) (p : Probe)
    (bit : Bool) (u : State) :
    branch output step b p bit i = some u ↔
      ∃ s, b i = some s ∧ output p s = bit ∧ step p s = u := by
  cases h : b i with
  | none => simp [branch, h]
  | some s => by_cases hbit : output p s = bit <;> simp [branch, h, hbit]

private theorem identifies_ask_iff (p : Probe) (child : Bool → Tree Origin Probe)
    (b : Belief Origin State) :
    Identifies output step (.ask p child) b ↔
      ∀ bit, Identifies output step (child bit) (branch output step b p bit) := by
  constructor
  · intro h bit i u hu
    obtain ⟨s, hs, rfl, rfl⟩ := (branch_some_iff output step b i p bit u).mp hu
    exact h i s hs
  · intro h i s hs
    exact h (output p s) i (step p s)
      ((branch_some_iff output step b i p _ _).mpr ⟨s, hs, rfl, rfl⟩)

private theorem leaf_iff [Nonempty Origin] (b : Belief Origin State) :
    AtMostOne b ↔ ∃ i : Origin, Identifies output step (.name i) b := by
  classical
  constructor
  · intro h
    by_cases active : Possible b
    · obtain ⟨i, s, hs⟩ := active
      exact ⟨i, fun j u hu => h i s j u hs hu⟩
    · exact ⟨Classical.arbitrary Origin, fun i s hs => (active ⟨i, s, hs⟩).elim⟩
  · rintro ⟨g, h⟩ i s j u hs hu
    exact (h i s hs).symm.trans (h j u hu)

private theorem depth_ask_iff (p : Probe) (child : Bool → Tree Origin Probe) (n : Nat) :
    (Tree.ask p child).depth ≤ n + 1 ↔ ∀ bit, (child bit).depth ≤ n := by
  simp only [Tree.depth, Nat.add_le_add_iff_right, max_le_iff, Bool.forall_bool]

/-- Exact search at a specified worst-case depth, including unreachable answer branches. -/
theorem winning_at_iff [Nonempty Origin] (n : Nat) (b : Belief Origin State) :
    WinningAt output step n b ↔
      ∃ t : Tree Origin Probe, t.depth ≤ n ∧ Identifies output step t b := by
  induction n generalizing b with
  | zero =>
    constructor
    · intro h
      obtain ⟨i, hi⟩ := (leaf_iff output step b).mp h
      exact ⟨.name i, Nat.le_refl 0, hi⟩
    · rintro ⟨t, ht, hi⟩
      cases t with
      | name i => exact (leaf_iff output step b).mpr ⟨i, hi⟩
      | ask p child => simp [Tree.depth] at ht
  | succ n ih =>
    constructor
    · rintro (leaf | ⟨p, next⟩)
      · obtain ⟨i, hi⟩ := (leaf_iff output step b).mp leaf
        exact ⟨.name i, Nat.zero_le _, hi⟩
      · classical
        have children (bit : Bool) : ∃ t : Tree Origin Probe, t.depth ≤ n ∧
            Identifies output step t (branch output step b p bit) := by
          by_cases h : Possible (branch output step b p bit)
          · exact (ih _).mp (next bit h)
          · exact ⟨.name (Classical.arbitrary Origin), Nat.zero_le _,
              fun i s hs => (h ⟨i, s, hs⟩).elim⟩
        choose child height correct using children
        exact ⟨.ask p child, (depth_ask_iff p child n).mpr height,
          (identifies_ask_iff output step p child b).mpr correct⟩
    · rintro ⟨t, ht, hi⟩
      cases t with
      | name i => exact Or.inl ((leaf_iff output step b).mpr ⟨i, hi⟩)
      | ask p child =>
        exact Or.inr ⟨p, fun bit _ => (ih _).mpr ⟨child bit,
          (depth_ask_iff p child n).mp ht bit, (identifies_ask_iff output step p child b).mp hi bit⟩⟩

theorem winning_iff [Nonempty Origin] (b : Belief Origin State) :
    Winning output step b ↔ ∃ t : Tree Origin Probe, Identifies output step t b := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨t, _, ht⟩ := (winning_at_iff output step n b).mp h
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.depth, (winning_at_iff output step t.depth b).mpr ⟨t, le_rfl, ht⟩⟩

private theorem step_mono {P Q : Belief Origin State → Prop} (le : ∀ b, P b → Q b)
    (b : Belief Origin State) : WinningStep output step P b → WinningStep output step Q b := by
  rintro (h | ⟨p, h⟩)
  · exact Or.inl h
  · exact Or.inr ⟨p, fun bit active => le _ (h bit active)⟩

private theorem winning_mono (n : Nat) :
    ∀ b : Belief Origin State, WinningAt output step n b → WinningAt output step (n + 1) b := by
  induction n with
  | zero => exact fun _ h => Or.inl h
  | succ n ih => exact step_mono output step ih

/-- Admission is closed under a winning first test. Both possible answers have finite subtrees. -/
theorem winning_fixed [Nonempty Origin] (b : Belief Origin State) :
    WinningStep output step (Winning output step) b ↔ Winning output step b := by
  classical
  constructor
  · rintro (leaf | ⟨p, next⟩)
    · exact ⟨0, leaf⟩
    · have children (bit : Bool) : ∃ t : Tree Origin Probe,
          Identifies output step t (branch output step b p bit) := by
        by_cases active : Possible (branch output step b p bit)
        · exact (winning_iff output step _).mp (next bit active)
        · exact ⟨.name (Classical.arbitrary Origin), fun i s hs => (active ⟨i, s, hs⟩).elim⟩
      choose child correct using children
      exact (winning_iff output step b).mpr
        ⟨.ask p child, (identifies_ask_iff output step p child b).mpr correct⟩
  · rintro ⟨n, h⟩
    cases n with
    | zero => exact Or.inl h
    | succ n => exact step_mono output step (fun _ h => ⟨n, h⟩) b h

theorem winning_least (closed : Belief Origin State → Prop)
    (keep : ∀ b, WinningStep output step closed b → closed b) (b : Belief Origin State) :
    Winning output step b → closed b := by
  rintro ⟨n, h⟩
  induction n generalizing b with
  | zero => exact keep b (Or.inl h)
  | succ n ih => exact keep b (step_mono output step ih b h)

/-- Once two different original labels have the same current state, every continuation agrees. -/
theorem merger_obstruction (b : Belief Origin State) {i j : Origin} {s : State}
    (different : i ≠ j) (left : b i = some s) (right : b j = some s) (t : Tree Origin Probe) :
    ¬ Identifies output step t b := by
  intro h
  exact different ((h i s left).symm.trans (h j s right))

theorem same_branch_merger (b : Belief Origin State) {i j : Origin} {s u : State} (p : Probe)
    (different : i ≠ j) (left : b i = some s) (right : b j = some u)
    (sameAnswer : output p s = output p u) (sameNext : step p s = step p u)
    (child : Bool → Tree Origin Probe) : ¬ Identifies output step (.ask p child) b := by
  intro h
  have hleft := h i s left
  have hright := h j u right
  simp only [run, sameAnswer, sameNext] at hleft
  exact different (hleft.symm.trans hright)

end Beliefs


/-- At most one strict enlargement per element of the finite universe. Equality
at one round persists because the update is deterministic. -/
private theorem finite_plateau {α : Type*} [Fintype α] (stage : Nat → Finset α)
    (grows : ∀ n, stage n ⊆ stage (n + 1))
    (stays : ∀ n, stage n = stage (n + 1) → stage (n + 1) = stage (n + 2)) :
    stage (Fintype.card α) = stage (Fintype.card α + 1) := by
  have strict (n : Nat) (h : stage n ≠ stage (n + 1)) :
      (stage n).card < (stage (n + 1)).card :=
    Nat.lt_of_not_ge (fun ge => h (Finset.eq_of_subset_of_card_le (grows n) ge))
  have rank (n : Nat) : stage n ≠ stage (n + 1) → n < (stage (n + 1)).card := by
    induction n with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _) (strict 0 h)
    | succ n ih =>
      intro h
      have prev := ih (fun eq => h (stays n eq))
      exact lt_of_le_of_lt prev (strict (n + 1) h)
  by_contra h
  exact (Nat.not_lt_of_ge (Finset.card_le_univ _)) (rank _ h)

/-- There are (|State|+1)^|Origin| partial maps. Their monotone iteration
has reached its least fixed point by that many rounds, for any supplied probes. -/
theorem winning_finite_bound [Fintype Origin] [Fintype State]
    (output : Probe → State → Bool) (step : Probe → State → State) (b : Belief Origin State) :
    Winning output step b ↔
      WinningAt output step ((Fintype.card State + 1) ^ Fintype.card Origin) b := by
  classical
  let stage (n : Nat) : Finset (Belief Origin State) := Finset.univ.filter (WinningAt output step n)
  have mem (n : Nat) (belief : Belief Origin State) :
      belief ∈ stage n ↔ WinningAt output step n belief := by simp [stage]
  have incl {n m : Nat} (le : stage n ⊆ stage m) (belief : Belief Origin State) :
      WinningAt output step n belief → WinningAt output step m belief :=
    fun h => (mem _ _).mp (le ((mem _ _).mpr h))
  have grows (n : Nat) : stage n ⊆ stage (n + 1) :=
    fun _ h => (mem _ _).mpr (winning_mono output step _ _ ((mem _ _).mp h))
  have stays (n : Nat) (eq : stage n = stage (n + 1)) : stage (n + 1) = stage (n + 2) := by
    apply Finset.Subset.antisymm (grows _)
    exact fun b h => (mem _ _).mpr (step_mono output step (incl eq.symm.subset) b ((mem _ _).mp h))
  have plateau := finite_plateau stage grows stays
  have complete := winning_least output step _ (incl plateau.symm.subset) b
  have size : Fintype.card (Belief Origin State) =
      (Fintype.card State + 1) ^ Fintype.card Origin := by
    simp [Belief, Fintype.card_option]
  rw [← size]
  exact ⟨complete, fun h => ⟨_, h⟩⟩

/-- The original and current states coincide before the first probe. -/
def FullPlan (output : Probe → State → Bool) (step : Probe → State → State) : Prop :=
  ∃ t : Tree State Probe, ∀ x, run output step t x = x

/-- The initial belief pairs every possible state with its own original label. -/
theorem full_plan_iff_winning [Nonempty State] (output : Probe → State → Bool)
    (step : Probe → State → State) :
    FullPlan output step ↔ Winning output step (fun i => some i) := by
  rw [winning_iff]
  constructor
  · rintro ⟨t, correct⟩
    exact ⟨t, fun i s hs => by cases Option.some.inj hs; exact correct _⟩
  · rintro ⟨t, correct⟩
    exact ⟨t, fun i => correct i i rfl⟩

def PairWithin (output : Probe → State → Bool) (step : Probe → State → State) :
    Nat → State → State → Prop
  | 0, _, _ => False
  | n + 1, x, y => ∃ p, output p x ≠ output p y ∨ PairWithin output step n (step p x) (step p y)

section Pairs

variable (output : Probe → State → Bool) (step : Probe → State → State)

/-- The distinct labels can be any two values, even if their current states have collided. -/
theorem pair_within_iff {i j : Origin} (different : i ≠ j) (n : Nat) (x y : State) :
    PairWithin output step n x y ↔ ∃ t : Tree Origin Probe,
      t.depth ≤ n ∧ run output step t x = i ∧ run output step t y = j := by
  induction n generalizing x y with
  | zero =>
    constructor
    · exact False.elim
    · rintro ⟨t, ht, hi, hj⟩
      cases t with
      | name _ => exact different (hi.symm.trans hj)
      | ask p child => simp [Tree.depth] at ht
  | succ n ih =>
    constructor
    · rintro ⟨p, now | later⟩
      · let child (answer : Bool) : Tree Origin Probe := .name (if answer = output p x then i else j)
        exact ⟨.ask p child, (depth_ask_iff p child n).mpr (fun _ => Nat.zero_le _),
          by simp [run, child], by simp [run, child, Ne.symm now]⟩
      · obtain ⟨t, ht, hi, hj⟩ := (ih _ _).mp later
        exact ⟨.ask p (fun _ => t), (depth_ask_iff p _ n).mpr (fun _ => ht), hi, hj⟩
    · rintro ⟨t, ht, hi, hj⟩
      cases t with
      | name _ => exact (different (hi.symm.trans hj)).elim
      | ask p child =>
        refine ⟨p, ?_⟩
        by_cases same : output p x = output p y
        · exact Or.inr ((ih _ _).mpr ⟨child (output p y), (depth_ask_iff p child n).mp ht _,
            by simpa only [run, same] using hi, hj⟩)
        · exact Or.inl same

theorem pair_collided (n : Nat) (x : State) : ¬ PairWithin output step n x x := by
  induction n generalizing x with
  | zero => exact id
  | succ n ih =>
    rintro ⟨p, h | h⟩
    · exact h rfl
    · exact ih _ h

private theorem pair_swap (n : Nat) (x y : State) :
    PairWithin output step n x y → PairWithin output step n y x := by
  induction n generalizing x y with
  | zero => exact id
  | succ n ih =>
    rintro ⟨p, now | later⟩
    · exact ⟨p, Or.inl now.symm⟩
    · exact ⟨p, Or.inr (ih _ _ later)⟩

private theorem pair_step_mono {n m : Nat}
    (le : ∀ x y, PairWithin output step n x y → PairWithin output step m x y)
    (x y : State) : PairWithin output step (n + 1) x y → PairWithin output step (m + 1) x y := by
  rintro ⟨p, now | later⟩
  · exact ⟨p, Or.inl now⟩
  · exact ⟨p, Or.inr (le _ _ later)⟩

private theorem pair_mono (n : Nat) (x y : State) :
    PairWithin output step n x y → PairWithin output step (n + 1) x y := by
  induction n generalizing x y with
  | zero => exact False.elim
  | succ n ih => exact pair_step_mono output step ih x y

end Pairs


section Three

variable (output : Bool → Fin 3 → Bool) (step : Bool → Fin 3 → Fin 3)

/-- A nonconstant binary answer on three states has exactly one unordered pair
in a common answer class. This capacity lemma ranges over the eight answer
signatures of one probe. It has no transition parameter. -/
private theorem unsplit_pair_unique : ∀ (f : Fin 3 → Bool), (∃ x y, f x ≠ f y) →
    ∀ x y a b, x ≠ y → a ≠ b → f x = f y → f a = f b →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by decide

/-- If round two adds a pair, an informative probe already exists. Its only
unsplit pair is the one just added, so every unequal pair now wins. Otherwise
round one was already fixed. -/
private theorem pair_two_closed (x y : Fin 3) :
    PairWithin output step 3 x y → PairWithin output step 2 x y := by
  classical
  by_cases added : ∃ a b, PairWithin output step 2 a b ∧ ¬ PairWithin output step 1 a b
  · obtain ⟨a, b, win, delayed⟩ := added
    have hab : a ≠ b := by rintro rfl; exact pair_collided output step 2 _ win
    have split : ∃ p a' b', output p a' ≠ output p b' := by
      obtain ⟨p, now | ⟨q, thenDiff | impossible⟩⟩ := win
      · exact ⟨p, _, _, now⟩
      · exact ⟨q, _, _, thenDiff⟩
      · exact impossible.elim
    obtain ⟨p, a', b', diff⟩ := split
    have sameAB : output p a = output p b := by
      by_contra unequal
      exact delayed ⟨p, Or.inl unequal⟩
    intro later
    have hxy : x ≠ y := by rintro rfl; exact pair_collided output step 3 _ later
    by_cases now : output p x = output p y
    · rcases unsplit_pair_unique _ ⟨a', b', diff⟩ x y a b hxy hab now sameAB with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact win
      · exact pair_swap output step 2 _ _ win
    · exact ⟨p, Or.inl now⟩
  · exact pair_step_mono output step (fun a b win => by
      by_contra absent
      exact added ⟨a, b, win, absent⟩) x y

theorem pair_round_two_iff (x y : Fin 3) :
    (∃ n, PairWithin output step n x y) ↔ PairWithin output step 2 x y := by
  constructor
  · rintro ⟨n, win⟩
    induction n generalizing x y with
    | zero => exact win.elim
    | succ n ih => exact pair_two_closed output step x y (pair_step_mono output step ih x y win)
  · exact fun h => ⟨2, h⟩

theorem pair_round_two_stable (x y : Fin 3) :
    PairWithin output step 3 x y ↔ PairWithin output step 2 x y :=
  ⟨pair_two_closed output step x y, pair_mono output step 2 x y⟩

def ThreeCriterion : Prop :=
  ∃ p, (∃ x y, output p x ≠ output p y) ∧ ∀ x y, x ≠ y → output p x = output p y →
    PairWithin output step 2 (step p x) (step p y)

private theorem criterion_of_injective (t : Tree (Fin 3) Bool) :
    Function.Injective (run output step t) → ThreeCriterion output step := by
  induction t with
  | name _ =>
    intro inj
    exact ((by decide : (0 : Fin 3) ≠ 1) (@inj 0 1 rfl)).elim
  | ask p child ih =>
    intro inj
    by_cases split : ∃ x y, output p x ≠ output p y
    · refine ⟨p, split, ?_⟩
      intro x y hxy equal
      have distinct : run output step (child (output p y)) (step p x) ≠
          run output step (child (output p y)) (step p y) := by
        intro eq
        apply hxy
        apply inj
        simpa only [run, equal] using eq
      exact (pair_round_two_iff output step _ _).mp ⟨_,
        (pair_within_iff output step distinct _ _ _).mpr ⟨child _, le_rfl, rfl, rfl⟩⟩
    · let bit := output p 0
      have uniform (x : Fin 3) : output p x = bit := by
        by_contra diff
        exact split ⟨x, 0, diff⟩
      have cancel (a b : Fin 3) (eq : run output step (child bit) (step p a) =
          run output step (child bit) (step p b)) : a = b := by
        apply inj
        simpa only [run, uniform] using eq
      have noMerger : Function.Injective (step p) :=
        fun a b eq => cancel a b (congrArg _ eq)
      have onto := Finite.surjective_of_injective noMerger
      apply ih bit
      intro x y eq
      obtain ⟨a, rfl⟩ := onto x
      obtain ⟨b, rfl⟩ := onto y
      exact congrArg _ (cancel a b eq)

private theorem criterion_depth_three (criterion : ThreeCriterion output step) :
    ∃ t : Tree (Fin 3) Bool, t.depth ≤ 3 ∧ ∀ x, run output step t x = x := by
  classical
  obtain ⟨p, split, resolves⟩ := criterion
  have children (bit : Bool) : ∃ t : Tree (Fin 3) Bool, t.depth ≤ 2 ∧
      ∀ x, output p x = bit → run output step t (step p x) = x := by
    by_cases two : ∃ a b, a ≠ b ∧ output p a = bit ∧ output p b = bit
    · obtain ⟨a, b, hab, ha, hb⟩ := two
      have same := ha.trans hb.symm
      obtain ⟨t, ht, hitA, hitB⟩ := (pair_within_iff output step hab 2 _ _).mp
        (resolves a b hab same)
      refine ⟨t, ht, fun x hx => ?_⟩
      by_cases atA : x = a
      · simpa only [atA] using hitA
      · rcases unsplit_pair_unique _ split x a a b atA hab (hx.trans ha.symm) same with
          ⟨eq, _⟩ | ⟨eq, _⟩
        · exact (atA eq).elim
        · simpa only [eq] using hitB
    · by_cases present : ∃ a, output p a = bit
      · obtain ⟨a, ha⟩ := present
        refine ⟨.name a, Nat.zero_le _, fun x hx => ?_⟩
        change a = x
        by_contra different
        exact two ⟨a, x, different, ha, hx⟩
      · exact ⟨.name 0, Nat.zero_le _, fun x hx => (present ⟨x, hx⟩).elim⟩
  choose child heights correct using children
  exact ⟨.ask p child, (depth_ask_iff p child 2).mpr heights, fun x => correct _ _ rfl⟩

/-- A nonsplitting successful step permutes the three possible current states.
Discarding such steps leads to an informative root and its single unresolved pair. -/
theorem three_identifiable_iff : FullPlan output step ↔ ThreeCriterion output step := by
  constructor
  · rintro ⟨t, correct⟩
    exact criterion_of_injective output step t (fun a b h => (correct a).symm.trans (h.trans (correct b)))
  · intro criterion
    obtain ⟨t, _, correct⟩ := criterion_depth_three output step criterion
    exact ⟨t, correct⟩

theorem three_depth_three_iff : FullPlan output step ↔
    ∃ t : Tree (Fin 3) Bool, t.depth ≤ 3 ∧ ∀ x, run output step t x = x := by
  constructor
  · exact fun h => criterion_depth_three output step ((three_identifiable_iff output step).mp h)
  · exact fun ⟨t, _, h⟩ => ⟨t, h⟩

end Three


/-- Each query in this plan is made on a fresh specimen with the same unknown
original, so the transition between observations is the identity. -/
private def askAll (probes : List Probe) (decode : List Bool → State) : Tree State Probe :=
  match probes with
  | [] => .name (decode [])
  | p :: rest => .ask p fun bit => askAll rest (fun bits => decode (bit :: bits))

private theorem run_askAll (output : Probe → State → Bool) (probes : List Probe)
    (decode : List Bool → State) (x : State) :
    run output (fun _ s => s) (askAll probes decode) x =
      decode (probes.map fun p => output p x) := by
  induction probes generalizing decode with
  | nil => rfl
  | cons p rest ih => exact ih _

private theorem finite_separators (output : Probe → State → Bool)
    (finite : Finite Probe ∨ Finite State)
    (separated : ∀ x y, x ≠ y → ∃ p, output p x ≠ output p y) :
    ∃ probes : List Probe, ∀ x y, x ≠ y → ∃ p ∈ probes, output p x ≠ output p y := by
  classical
  rcases finite with h | h
  · letI := Fintype.ofFinite Probe
    refine ⟨Finset.univ.toList, ?_⟩
    intro x y different
    obtain ⟨p, hp⟩ := separated x y different
    exact ⟨p, by simp, hp⟩
  · letI := Fintype.ofFinite State
    let chooseFor (xy : State × State) : List Probe :=
      if h : xy.1 ≠ xy.2 then [(separated _ _ h).choose] else []
    let pairs : List (State × State) := Finset.univ.toList
    refine ⟨pairs.flatMap chooseFor, ?_⟩
    intro x y different
    refine ⟨(separated x y different).choose, List.mem_flatMap.mpr ⟨(x, y), by simp [pairs], ?_⟩,
      (separated x y different).choose_spec⟩
    simp [chooseFor, different]

/-- Fresh specimens identify all originals exactly when some initial answer
separates each distinct pair. Either finite probes or finite originals suffice. -/
theorem fresh_identifiable_iff [Nonempty State] (output : Probe → State → Bool)
    (finite : Finite Probe ∨ Finite State) :
    FullPlan output (fun _ x => x) ↔ ∀ x y, x ≠ y → ∃ p, output p x ≠ output p y := by
  classical
  constructor
  · rintro ⟨t, correct⟩ x y different
    by_contra absent
    have eq (p : Probe) : output p x = output p y := by
      by_contra unequal
      exact absent ⟨p, unequal⟩
    have agree (plan : Tree State Probe) :
        run output (fun _ s => s) plan x = run output (fun _ s => s) plan y := by
      induction plan with
      | name _ => rfl
      | ask p child ih => simpa only [run, eq] using ih (output p y)
    exact different ((correct x).symm.trans ((agree t).trans (correct y)))
  · intro separated
    obtain ⟨probes, detects⟩ := finite_separators output finite separated
    let signature (x : State) := probes.map fun p => output p x
    have injective : Function.Injective signature := by
      intro x y equal
      by_contra different
      obtain ⟨p, hp, split⟩ := detects x y different
      exact split ((List.map_inj_left.mp equal) p hp)
    refine ⟨askAll probes (Function.invFun signature), fun x => ?_⟩
    rw [run_askAll]
    exact Function.leftInverse_invFun injective x

namespace Controls

def answer (p : Bool) (s : Fin 3) : Bool := if p then decide (s = 1) else decide (s = 0)
def erase (_ : Bool) (_ : Fin 3) : Fin 3 := 2
def repair (p : Bool) (s : Fin 3) : Fin 3 := if p = false ∧ s = 1 then 1 else 2

theorem fresh_control : FullPlan answer (fun _ x => x) :=
  (fresh_identifiable_iff answer (Or.inl inferInstance)).mpr (by decide)

theorem erasure_control : ¬ FullPlan answer erase := by
  intro h
  obtain ⟨p, _, pair⟩ := (three_identifiable_iff answer erase).mp h
  cases p with
  | false => exact pair_collided answer erase 2 2 (pair 1 2 (by decide) (by decide))
  | true => exact pair_collided answer erase 2 2 (pair 0 2 (by decide) (by decide))

theorem one_cell_repair : ∀ p s, repair p s ≠ erase p s ↔ p = false ∧ s = 1 := by decide

def repairedPlan : Tree (Fin 3) Bool :=
  .ask false fun
    | true => .name 0
    | false => .ask true fun yes => .name (if yes then 1 else 2)

theorem repaired_control : repairedPlan.depth = 2 ∧ ∀ x, run answer repair repairedPlan x = x := by
  decide

def sharpAnswer (p : Bool) (s : Fin 3) : Bool := !p && decide (s = 1)
def sharpStep (p : Bool) (s : Fin 3) : Fin 3 := if s = 0 then if p then 1 else 2 else 0

/-- Restoring the original before every test leaves 0 and 2 indistinguishable in this table. -/
theorem sharp_fresh_obstruction : ¬ FullPlan sharpAnswer (fun _ x => x) := by
  intro h
  obtain ⟨p, diff⟩ := (fresh_identifiable_iff sharpAnswer (Or.inl inferInstance)).mp h 0 2 (by decide)
  cases p <;> exact diff rfl

def sharpPlan : Tree (Fin 3) Bool :=
  .ask false fun
    | true => .name 1
    | false => .ask true fun _ => .ask false fun yes => .name (if yes then 2 else 0)

/-- This table attains the three-test upper bound. Its second test on the
negative branch prepares the final observation even though its own bit is constant. -/
theorem depth_three_sharp :
    (sharpPlan.depth = 3 ∧ ∀ x, run sharpAnswer sharpStep sharpPlan x = x) ∧
      ¬ ∃ t : Tree (Fin 3) Bool, t.depth ≤ 2 ∧ ∀ x, run sharpAnswer sharpStep t x = x := by
  refine ⟨by decide, ?_⟩
  rintro ⟨t, ht, correct⟩
  cases t with
  | name _ => exact (by decide : (0 : Fin 3) ≠ 1) ((correct 0).symm.trans (correct 1))
  | ask p child =>
    cases p with
    | true => exact (by decide : (1 : Fin 3) ≠ 2) ((correct 1).symm.trans (correct 2))
    | false =>
      have one := (pair_within_iff sharpAnswer sharpStep (by decide : (0 : Fin 3) ≠ 2) 1 2 0).mpr
        ⟨child false, (depth_ask_iff false child 1).mp ht false, correct 0, correct 2⟩
      obtain ⟨q, h | impossible⟩ := one
      · cases q <;> exact h rfl
      · exact impossible

end Controls


/-- info: 'Ethos.Verification.AdaptiveIdentification.winning_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms winning_at_iff

/-- info: 'Ethos.Verification.AdaptiveIdentification.winning_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms winning_iff

/-- info: 'Ethos.Verification.AdaptiveIdentification.winning_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms winning_fixed

/-- info: 'Ethos.Verification.AdaptiveIdentification.winning_least' does not depend on any axioms -/
#guard_msgs in
#print axioms winning_least

/-- info: 'Ethos.Verification.AdaptiveIdentification.merger_obstruction' does not depend on any axioms -/
#guard_msgs in
#print axioms merger_obstruction

/-- info: 'Ethos.Verification.AdaptiveIdentification.same_branch_merger' does not depend on any axioms -/
#guard_msgs in
#print axioms same_branch_merger

/-- info: 'Ethos.Verification.AdaptiveIdentification.winning_finite_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms winning_finite_bound

/-- info: 'Ethos.Verification.AdaptiveIdentification.full_plan_iff_winning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms full_plan_iff_winning

/-- info: 'Ethos.Verification.AdaptiveIdentification.pair_within_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_within_iff

/-- info: 'Ethos.Verification.AdaptiveIdentification.pair_collided' does not depend on any axioms -/
#guard_msgs in
#print axioms pair_collided

/-- info: 'Ethos.Verification.AdaptiveIdentification.pair_round_two_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pair_round_two_iff

/-- info: 'Ethos.Verification.AdaptiveIdentification.pair_round_two_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pair_round_two_stable

/-- info: 'Ethos.Verification.AdaptiveIdentification.three_identifiable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms three_identifiable_iff

/-- info: 'Ethos.Verification.AdaptiveIdentification.three_depth_three_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms three_depth_three_iff

/-- info: 'Ethos.Verification.AdaptiveIdentification.fresh_identifiable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fresh_identifiable_iff

/-- info: 'Ethos.Verification.AdaptiveIdentification.Controls.fresh_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Controls.fresh_control

/-- info: 'Ethos.Verification.AdaptiveIdentification.Controls.erasure_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Controls.erasure_control

/-- info: 'Ethos.Verification.AdaptiveIdentification.Controls.one_cell_repair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Controls.one_cell_repair

/-- info: 'Ethos.Verification.AdaptiveIdentification.Controls.repaired_control' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Controls.repaired_control

/-- info: 'Ethos.Verification.AdaptiveIdentification.Controls.sharp_fresh_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Controls.sharp_fresh_obstruction

/-- info: 'Ethos.Verification.AdaptiveIdentification.Controls.depth_three_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Controls.depth_three_sharp

end Ethos.Verification.AdaptiveIdentification
