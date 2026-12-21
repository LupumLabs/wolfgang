import Readings.Funs
import Mathlib.Computability.DFA

/-!
# Listening delay for two supplied readings

Paired connectives can test a listener's memory (Ῥητ. Γ.5 1407a20-25).
The attachment of Heraclitus' ἀεί is disputed (Ῥητ. Γ.5 1407b14-18).
The model fixes a supplied pair of grammars. The listener sees successive tokens and an explicit end.
Each reading may require its own finishing suffix. A completed word may also
be rejected by both grammars.
-/

namespace Ethos.Verification.ListeningDelay

variable {Token Left Right : Type}

/-- Each reading can finish from the pair's current states, with separate suffixes. -/
def Live (a : DFA Token Left) (b : DFA Token Right) (p : Left × Right) : Prop :=
  (∃ x, x ∈ a.acceptsFrom p.1) ∧ (∃ y, y ∈ b.acceptsFrom p.2)

def Waiting (a : DFA Token Left) (b : DFA Token Right) (word : List Token) : Prop :=
  Live a b ((a.inter b).eval word)

def NoClash (a : DFA Token Left) (b : DFA Token Right) : Prop :=
  ∀ word, ¬ (word ∈ a.accepts ∧ word ∈ b.accepts)

def UniformBound (a : DFA Token Left) (b : DFA Token Right) (bound : Nat) : Prop :=
  ∀ word, Waiting a b word → word.length < bound

def LiveLoop (a : DFA Token Left) (b : DFA Token Right) : Prop :=
  ∃ front loop, loop ≠ [] ∧ Waiting a b front ∧
    (a.inter b).evalFrom ((a.inter b).eval front) loop = (a.inter b).eval front

private theorem eval_pair (a : DFA Token Left) (b : DFA Token Right)
    (p : Left × Right) (word : List Token) :
    (a.inter b).evalFrom p word = (a.evalFrom p.1 word, b.evalFrom p.2 word) := by
  induction word generalizing p with
  | nil => rfl
  | cons token rest ih =>
    simp only [DFA.evalFrom_cons, DFA.inter_step, ih]

/-- An unfinished word remains ambiguous precisely when independent suffixes can finish it. -/
theorem waiting_iff_completions (a : DFA Token Left) (b : DFA Token Right) (word : List Token) :
    Waiting a b word ↔
      (∃ left, word ++ left ∈ a.accepts) ∧ (∃ right, word ++ right ∈ b.accepts) := by
  simp [Waiting, Live, DFA.eval, eval_pair, DFA.mem_accepts, DFA.evalFrom_of_append,
    DFA.mem_acceptsFrom]

theorem waiting_prefix (a : DFA Token Left) (b : DFA Token Right) (front suffix : List Token)
    (wait : Waiting a b (front ++ suffix)) : Waiting a b front := by
  obtain ⟨⟨left, hl⟩, ⟨right, hr⟩⟩ := (waiting_iff_completions a b _).mp wait
  exact (waiting_iff_completions a b _).mpr
    ⟨⟨suffix ++ left, by simpa only [List.append_assoc] using hl⟩,
     ⟨suffix ++ right, by simpa only [List.append_assoc] using hr⟩⟩

theorem bound_iff_at_length (a : DFA Token Left) (b : DFA Token Right) (bound : Nat) :
    UniformBound a b bound ↔ ∀ word, word.length = bound → ¬ Waiting a b word := by
  constructor
  · intro uniform word length wait
    have short := uniform word wait
    omega
  · intro atLength word wait
    by_contra! tooLong
    have waiting := waiting_prefix a b (word.take bound) (word.drop bound)
      (by simpa only [List.take_append_drop] using wait)
    exact atLength (word.take bound) (by simp [Nat.min_eq_left tooLong]) waiting

private theorem read_repeat (m : DFA Token Left) (p : Left) (loop : List Token)
    (roundTrip : m.evalFrom p loop = p) (nonempty : loop ≠ []) (n : Nat) :
    ∃ word, n ≤ word.length ∧ m.evalFrom p word = p := by
  induction n with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨word, length, eq⟩ := ih
    have positive := List.length_pos_iff.mpr nonempty
    exact ⟨word ++ loop, by simp only [List.length_append]; omega,
      by rw [DFA.evalFrom_of_append, eq, roundTrip]⟩

/-- A live loop supports ambiguous prefixes of arbitrarily large length. -/
theorem no_bound_of_live_loop (a : DFA Token Left) (b : DFA Token Right) (bound : Nat)
    (cycle : LiveLoop a b) : ¬ UniformBound a b bound := by
  rintro uniform
  obtain ⟨front, loop, nonempty, wait, roundTrip⟩ := cycle
  obtain ⟨longer, length, eq⟩ := read_repeat _ _ _ roundTrip nonempty bound
  have still : Waiting a b (front ++ longer) := by
    unfold Waiting
    change Live a b ((a.inter b).evalFrom (a.inter b).start (front ++ longer))
    rw [DFA.evalFrom_of_append]
    change Live a b ((a.inter b).evalFrom ((a.inter b).eval front) longer)
    rwa [eq]
  have short := uniform (front ++ longer) still
  simp only [List.length_append] at short
  omega

/-- A sufficiently long ambiguous prefix supplies a reachable loop with two live readings. -/
theorem live_loop_of_long [Fintype Left] [Fintype Right]
    (a : DFA Token Left) (b : DFA Token Right) (word : List Token)
    (long : Fintype.card (Left × Right) ≤ word.length) (wait : Waiting a b word) :
    LiveLoop a b := by
  obtain ⟨p, front, loop, tail, split, _, nonempty, arrive, returns, _⟩ :=
    (a.inter b).evalFrom_split long
      (rfl : (a.inter b).evalFrom (a.inter b).start word = (a.inter b).eval word)
  have initial : Waiting a b front :=
    waiting_prefix a b front (loop ++ tail)
      (by simpa only [← List.append_assoc, ← split] using wait)
  have arrive' : (a.inter b).eval front = p := arrive
  exact ⟨front, loop, nonempty, initial, by rw [arrive']; exact returns⟩

theorem finite_bound_iff [Fintype Left] [Fintype Right]
    (a : DFA Token Left) (b : DFA Token Right) :
    (∃ bound, UniformBound a b bound) ↔ ¬ LiveLoop a b := by
  constructor
  · rintro ⟨bound, uniform⟩ loop
    exact no_bound_of_live_loop a b bound loop uniform
  · intro noLoop
    refine ⟨Fintype.card (Left × Right), fun word wait => ?_⟩
    exact lt_of_not_ge (fun long => noLoop (live_loop_of_long a b word long wait))

/-- An observable end resolves a completed word once the grammars have no common word. -/
def ResolvesWithin (a : DFA Token Left) (b : DFA Token Right) (bound : Nat) : Prop :=
  NoClash a b ∧ UniformBound a b bound

theorem finite_resolution_iff [Fintype Left] [Fintype Right]
    (a : DFA Token Left) (b : DFA Token Right) :
    (∃ bound, ResolvesWithin a b bound) ↔ NoClash a b ∧ ¬ LiveLoop a b := by
  constructor
  · rintro ⟨bound, noClash, uniform⟩
    exact ⟨noClash, (finite_bound_iff a b).mp ⟨bound, uniform⟩⟩
  · rintro ⟨noClash, noLoop⟩
    obtain ⟨bound, uniform⟩ := (finite_bound_iff a b).mpr noLoop
    exact ⟨bound, noClash, uniform⟩

/-- To certify a positive bound as exact, exhibit ambiguity one token earlier. -/
theorem least_bound_iff (a : DFA Token Left) (b : DFA Token Right) (bound : Nat) :
    (UniformBound a b bound ∧ ∀ n < bound, ¬ UniformBound a b n) ↔
      UniformBound a b bound ∧ (bound = 0 ∨ ∃ word, word.length + 1 = bound ∧ Waiting a b word) := by
  classical
  constructor
  · rintro ⟨uniform, minimal⟩
    use uniform
    cases bound with
    | zero => exact .inl rfl
    | succ n =>
      have noBound := minimal n (Nat.lt_succ_self n)
      have atLength : ¬ ∀ word, word.length = n → ¬ Waiting a b word :=
        fun allWords => noBound ((bound_iff_at_length a b n).mpr allWords)
      push Not at atLength
      obtain ⟨word, length, wait⟩ := atLength
      exact .inr ⟨word, by omega, wait⟩
  · rintro ⟨uniform, witness⟩
    refine ⟨uniform, fun n before smaller => ?_⟩
    rcases witness with zero | ⟨word, length, wait⟩
    · omega
    · have short := smaller word wait
      omega

/-- A nonempty suffix language has a witness shorter than the state count. -/
theorem short_word_iff [Fintype Left] (a : DFA Token Left) (state : Left) :
    (∃ word, word ∈ a.acceptsFrom state) ↔
      ∃ word, word.length < Fintype.card Left ∧ word ∈ a.acceptsFrom state := by
  classical
  constructor
  · rintro ⟨word, accepted⟩
    let Length (n : Nat) := ∃ word, word ∈ a.acceptsFrom state ∧ word.length = n
    have inhabited : ∃ n, Length n := ⟨word.length, word, accepted, rfl⟩
    obtain ⟨shortest, hs, hlen⟩ := Nat.find_spec inhabited
    refine ⟨shortest, ?_, hs⟩
    by_contra! tooLong
    obtain ⟨q, front, loop, tail, split, _, nonempty, arrive, _, finish⟩ :=
      a.evalFrom_split tooLong (rfl : a.evalFrom state shortest = a.evalFrom state shortest)
    have shorterAccepted : front ++ tail ∈ a.acceptsFrom state := by
      rw [DFA.mem_acceptsFrom, DFA.evalFrom_of_append, arrive, finish]
      exact hs
    have minimal := Nat.find_min' inhabited
      (show Length (front ++ tail).length from ⟨front ++ tail, shorterAccepted, rfl⟩)
    have positive := List.length_pos_iff.mpr nonempty
    have lengths := congrArg List.length split
    simp only [List.length_append] at lengths minimal
    omega
  · rintro ⟨word, _, accepted⟩
    exact ⟨word, accepted⟩

theorem clash_iff_short_word [Fintype Left] [Fintype Right] (a : DFA Token Left)
    (b : DFA Token Right) :
    ¬ NoClash a b ↔ ∃ word, word.length < Fintype.card (Left × Right) ∧
      word ∈ a.accepts ∧ word ∈ b.accepts := by
  classical
  change (¬ ∀ word, ¬ (word ∈ a.accepts ∧ word ∈ b.accepts)) ↔ _
  push Not
  simp only [← Language.mem_inf, ← DFA.accepts_inter]
  exact short_word_iff (a.inter b) (a.inter b).start

private def parity (accepted : Bool) : DFA Unit Bool where
  start := false
  step state _ := !state
  accept := {state | state = accepted}

/-- Every completed unary run has a unique parity. -/
theorem parity_no_clash : NoClash (parity false) (parity true) := by
  intro word both
  have left : (parity false).eval word = false := both.1
  have right : (parity false).eval word = true := both.2
  rw [left] at right
  contradiction

theorem parity_live_loop : LiveLoop (parity false) (parity true) := by
  refine ⟨[], [(), ()], by simp, ?_, rfl⟩
  exact ⟨⟨[], rfl⟩, ⟨[()], rfl⟩⟩

/-! ## Pair masks for the private binary fixture -/

open Aeneas Aeneas.Std Result readings

abbrev PairState := Bool × Bool

private def position : PairState → Fin 8
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

def pairBit : PairState → U8
  | (false, false) => 1#u8
  | (false, true) => 2#u8
  | (true, false) => 4#u8
  | (true, true) => 8#u8

private abbrev On (m : U8) (i : Fin 8) := m.bv.getLsbD i.val = true

private theorem on_zero (i : Fin 8) : ¬On 0#u8 i := by simp [On]
private theorem on_or (m n : U8) (i : Fin 8) : On (m ||| n) i ↔ On m i ∨ On n i := by simp [On]
private theorem on_and (m n : U8) (i : Fin 8) : On (m &&& n) i ↔ On m i ∧ On n i := by simp [On]

private theorem on_pairBit (p : PairState) (i : Fin 8) : On (pairBit p) i ↔ position p = i := by
  decide +revert

private theorem position_injective : Function.Injective position := by decide

private theorem nonzero_iff (m : U8) : m ≠ 0#u8 ↔ ∃ i, On m i := by
  constructor
  · intro nonzero
    apply Classical.byContradiction
    intro empty
    apply nonzero
    apply (U8.eq_equiv_bv_eq ..).mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have n : ¬On m ⟨i,hi⟩ := fun h => empty ⟨_,h⟩
    simpa [On] using n
  · rintro ⟨i,h⟩ rfl
    exact on_zero i h

private theorem test_pair (m : U8) (p : PairState) :
    (m &&& pairBit p) ≠ 0#u8 ↔ On m (position p) := by
  rw [nonzero_iff]
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨here, eq⟩ := (on_and ..).mp h
    exact (on_pairBit ..).mp eq ▸ here
  · intro h
    exact ⟨_, (on_and ..).mpr ⟨h, (on_pairBit ..).mpr rfl⟩⟩

/-- An exact encoding also requires every unused high bit to be clear. -/
private def Encodes (m : U8) (P : PairState → Prop) : Prop :=
  ∀ i, On m i ↔ ∃ p, position p = i ∧ P p

private theorem enc_at {m : U8} {P : PairState → Prop} (h : Encodes m P) (p : PairState) :
    On m (position p) ↔ P p := by
  constructor
  · intro x
    obtain ⟨q, eq, hq⟩ := (h _).mp x
    exact position_injective eq ▸ hq
  · intro x
    exact (h _).mpr ⟨p,rfl,x⟩

private theorem enc_union {x y : U8} {P Q : PairState → Prop}
    (hx : Encodes x P) (hy : Encodes y Q) : Encodes (x ||| y) (fun p => P p ∨ Q p) := by
  intro i
  rw [on_or, hx, hy]
  constructor
  · rintro (⟨p,e,h⟩|⟨p,e,h⟩)
    · exact ⟨p,e,.inl h⟩
    · exact ⟨p,e,.inr h⟩
  · rintro ⟨p,e,h|h⟩
    · exact .inl ⟨p,e,h⟩
    · exact .inr ⟨p,e,h⟩

private theorem overlap {x y : U8} {P Q : PairState → Prop} (hx : Encodes x P) (hy : Encodes y Q) :
    (x &&& y) ≠ 0#u8 ↔ ∃ p, P p ∧ Q p := by
  rw [nonzero_iff]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨left,right⟩ := (on_and ..).mp h
    obtain ⟨p,rfl,hp⟩ := (hx _).mp left
    exact ⟨p,hp,(enc_at hy p).mp right⟩
  · rintro ⟨p,hp,hq⟩
    exact ⟨_,(on_and ..).mpr ⟨(enc_at hx p).mpr hp, (enc_at hy p).mpr hq⟩⟩

private theorem exists_pair (P : PairState → Prop) :
    (∃ p, P p) ↔ P (false,false) ∨ P (false,true) ∨ P (true,false) ∨ P (true,true) := by
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    cases x <;> cases y <;> tauto
  · rintro (h|h|h|h) <;> exact ⟨_,h⟩

def next (g : ListeningGrammar) : Bool → Bool → Bool
  | false, false => g.zero_from_first
  | false, true => g.one_from_first
  | true, false => g.zero_from_second
  | true, true => g.one_from_second

def accepting (g : ListeningGrammar) : Bool → Bool
  | false => g.first_accepts
  | true => g.second_accepts

def machine (g : ListeningGrammar) : DFA Bool Bool where
  step := next g
  start := false
  accept := {s | accepting g s = true}

private def nextPair (a b : ListeningGrammar) (p : PairState) (t : Bool) : PairState :=
  (next a p.1 t, next b p.2 t)

private def pairLane (a b : ListeningGrammar) (m : U8) (p : PairState) : U8 :=
  if (m &&& pairBit p) != 0#u8 then
    pairBit (nextPair a b p false) ||| pairBit (nextPair a b p true)
  else 0#u8

def image (a b : ListeningGrammar) (m : U8) : U8 :=
  pairLane a b m (false,false) ||| pairLane a b m (false,true) |||
    pairLane a b m (true,false) ||| pairLane a b m (true,true)

private theorem lane_at (a b : ListeningGrammar) (m : U8) (p : PairState) (i : Fin 8) :
    On (pairLane a b m p) i ↔ On m (position p) ∧ ∃ t, position (nextPair a b p t) = i := by
  by_cases seen : (m &&& pairBit p) ≠ 0#u8
  · have h := (test_pair m p).mp seen
    simp [pairLane, seen, on_or, on_pairBit, Bool.exists_bool]
    exact fun _ => h
  · have h : ¬On m (position p) := fun hit => seen ((test_pair m p).mpr hit)
    simp [pairLane, seen, on_zero, h]

private theorem image_at (a b : ListeningGrammar) (m : U8) (i : Fin 8) :
    On (image a b m) i ↔ ∃ p, On m (position p) ∧ ∃ t, position (nextPair a b p t) = i := by
  rw [exists_pair]
  simp only [image, on_or, lane_at, or_assoc]

private def Reach (a b : ListeningGrammar) (n : Nat) (p : PairState) : Prop :=
  ∃ word, word.length = n ∧ ((machine a).inter (machine b)).eval word = p

private theorem reach_succ (a b : ListeningGrammar) (n : Nat) (q : PairState) :
    Reach a b (n+1) q ↔ ∃ p t, Reach a b n p ∧ nextPair a b p t = q := by
  constructor
  · rintro ⟨word,len,endAt⟩
    rcases List.eq_nil_or_concat' word with rfl | ⟨front,t,rfl⟩
    · simp at len
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.add_left_inj] at len
      exact ⟨_,t,⟨front,len,rfl⟩, by simpa only [DFA.eval_append_singleton, DFA.inter_step, machine, nextPair] using endAt⟩
  · rintro ⟨p,t,⟨front,len,rfl⟩,rfl⟩
    exact ⟨front ++ [t], by simp [len], DFA.eval_append_singleton ..⟩

def reachMask (a b : ListeningGrammar) : Nat → U8
  | 0 => 1#u8
  | n+1 => image a b (reachMask a b n)

private theorem reach_encoded (a b : ListeningGrammar) (n : Nat) :
    Encodes (reachMask a b n) (Reach a b n) := by
  induction n with
  | zero =>
    intro i
    change On (pairBit (false,false)) i ↔ _
    rw [on_pairBit]
    constructor
    · intro eq
      exact ⟨(false,false),eq,[],rfl,rfl⟩
    · rintro ⟨p,eq,word,len,rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp len
      exact eq
  | succ n ih =>
    intro i
    rw [reachMask, image_at]
    constructor
    · rintro ⟨p,hp,t,eq⟩
      exact ⟨_,eq,(reach_succ ..).mpr ⟨p,t,(enc_at ih p).mp hp,rfl⟩⟩
    · rintro ⟨q,eq,endAt⟩
      obtain ⟨p,t,hp,rfl⟩ := (reach_succ ..).mp endAt
      exact ⟨p,(enc_at ih p).mpr hp,t,eq⟩

/-- The mask is for a single exact length. Reaching the same state on other lengths is immaterial. -/
theorem reachable_pair_iff (a b : ListeningGrammar) (n : Nat) (p : PairState) :
    (reachMask a b n &&& pairBit p) ≠ 0#u8 ↔
      ∃ word, word.length = n ∧ ((machine a).inter (machine b)).eval word = p :=
  (test_pair ..).trans (enc_at (reach_encoded a b n) p)

private def pick (first second : Bool) : Bool → Bool
  | false => first
  | true => second

def markPairs (lf ls rf rs : Bool) : U8 :=
  (if lf && rf then 1#u8 else 0#u8) ||| (if lf && rs then 2#u8 else 0#u8) |||
    (if ls && rf then 4#u8 else 0#u8) ||| (if ls && rs then 8#u8 else 0#u8)

private theorem marked_encoded (lf ls rf rs : Bool) :
    Encodes (markPairs lf ls rf rs) (fun p => pick lf ls p.1 = true ∧ pick rf rs p.2 = true) := by
  intro i
  decide +revert

/-- A Boolean state machine can complete immediately or reach acceptance with one token. -/
def liveFlag (g : ListeningGrammar) (s : Bool) : Bool :=
  accepting g s || accepting g (next g s false) || accepting g (next g s true)

theorem live_flag_iff_suffix (g : ListeningGrammar) (s : Bool) :
    liveFlag g s = true ↔ ∃ w, w ∈ (machine g).acceptsFrom s := by
  rw [short_word_iff, show Fintype.card Bool = 2 by decide]
  simp only [liveFlag, Bool.or_eq_true]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨[], by decide, h⟩
    · exact ⟨[false], by decide, h⟩
    · exact ⟨[true], by decide, h⟩
  · rintro ⟨w,short,h⟩
    cases w with
    | nil => exact .inl (.inl h)
    | cons t tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
      subst tail
      cases t
      · exact .inl (.inr h)
      · exact .inr h

private def acceptMask (a b : ListeningGrammar) : U8 :=
  markPairs a.first_accepts a.second_accepts b.first_accepts b.second_accepts

private def liveMask (a b : ListeningGrammar) : U8 :=
  markPairs (liveFlag a false) (liveFlag a true) (liveFlag b false) (liveFlag b true)

private theorem accept_encoded (a b : ListeningGrammar) :
    Encodes (acceptMask a b) (fun p => p ∈ ((machine a).inter (machine b)).accept) := by
  intro i
  rw [show On (acceptMask a b) i ↔ _ from marked_encoded _ _ _ _ i]
  apply exists_congr
  rintro ⟨x,y⟩
  cases x <;> cases y <;> rfl

private theorem live_encoded (a b : ListeningGrammar) :
    Encodes (liveMask a b) (Live (machine a) (machine b)) := by
  intro i
  rw [show On (liveMask a b) i ↔ _ from marked_encoded _ _ _ _ i]
  apply exists_congr
  rintro ⟨x,y⟩
  cases x <;> cases y <;> simp only [pick, live_flag_iff_suffix, Live]

private def beforeFour (a b : ListeningGrammar) : U8 :=
  reachMask a b 0 ||| reachMask a b 1 ||| reachMask a b 2 ||| reachMask a b 3

private theorem before_four_encoded (a b : ListeningGrammar) :
    Encodes (beforeFour a b) (fun p => ∃ w, w.length < 4 ∧ ((machine a).inter (machine b)).eval w = p) := by
  intro i
  have enc := enc_union (enc_union (enc_union (reach_encoded a b 0) (reach_encoded a b 1))
    (reach_encoded a b 2)) (reach_encoded a b 3)
  rw [show On (beforeFour a b) i ↔ _ from enc i]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  constructor
  · rintro (((⟨w,n,e⟩|⟨w,n,e⟩)|⟨w,n,e⟩)|⟨w,n,e⟩) <;> exact ⟨w, by omega, e⟩
  · rintro ⟨w,n,e⟩
    have choices : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 := by omega
    rcases choices with h|h|h|h
    · exact .inl (.inl (.inl ⟨w,h,e⟩))
    · exact .inl (.inl (.inr ⟨w,h,e⟩))
    · exact .inl (.inr ⟨w,h,e⟩)
    · exact .inr ⟨w,h,e⟩

private theorem clash_test (a b : ListeningGrammar) :
    (beforeFour a b &&& acceptMask a b) ≠ 0#u8 ↔ ¬NoClash (machine a) (machine b) := by
  rw [overlap (before_four_encoded a b) (accept_encoded a b), clash_iff_short_word,
    show Fintype.card (Bool × Bool) = 4 by decide]
  constructor
  · rintro ⟨p,⟨w,short,rfl⟩,both⟩
    have accepts : w ∈ ((machine a).inter (machine b)).accepts := both
    rw [DFA.accepts_inter, Language.mem_inf] at accepts
    exact ⟨w,short,accepts⟩
  · rintro ⟨w,short,both⟩
    rw [← Language.mem_inf, ← DFA.accepts_inter] at both
    exact ⟨_,⟨w,short,rfl⟩,both⟩

private theorem wait_at_length (a b : ListeningGrammar) (n : Nat) :
    (reachMask a b n &&& liveMask a b) ≠ 0#u8 ↔
      ∃ w, w.length = n ∧ Waiting (machine a) (machine b) w := by
  rw [overlap (reach_encoded a b n) (live_encoded a b)]
  constructor
  · rintro ⟨p,⟨w,sz,rfl⟩,live⟩
    exact ⟨w,sz,live⟩
  · rintro ⟨w,sz,live⟩
    exact ⟨_,⟨w,sz,rfl⟩,live⟩

private theorem stop_iff_bound (a b : ListeningGrammar) (n : Nat) :
    (reachMask a b n &&& liveMask a b) = 0#u8 ↔ UniformBound (machine a) (machine b) n := by
  rw [bound_iff_at_length]
  constructor
  · intro empty word sz live
    exact ((wait_at_length a b n).mpr ⟨word,sz,live⟩) empty
  · intro bound
    apply Classical.byContradiction
    intro ne
    obtain ⟨w,sz,live⟩ := (wait_at_length ..).mp ne
    exact bound w sz live

private theorem no_bound_at_four (a b : ListeningGrammar) :
    ¬UniformBound (machine a) (machine b) 4 ↔ ¬∃ n, UniformBound (machine a) (machine b) n := by
  constructor
  · intro h
    have nonzero := fun empty => h ((stop_iff_bound a b 4).mp empty)
    obtain ⟨word, sz, wait⟩ := (wait_at_length a b 4).mp nonzero
    have long : Fintype.card (Bool × Bool) ≤ word.length := by rw [sz]; decide
    rintro ⟨n, bound⟩
    exact no_bound_of_live_loop _ _ n (live_loop_of_long _ _ word long wait) bound
  · exact fun none bound => none ⟨4,bound⟩

theorem listening_pair_bit_exact (l r : Bool) : listening_pair_bit l r = ok (pairBit (l,r)) := by
  cases l <;> cases r <;> rfl

/-- The image follows both possible tokens from each included state pair. -/
theorem listening_pair_image_exact (a b : ListeningGrammar) (m : U8) :
    listening_pair_image a b m = ok (image a b m) := by
  simp only [listening_pair_image, listening_pair_bit_exact, image, pairLane, nextPair,
    next, lift, bind_tc_ok, show pairBit (false,false) = 1#u8 from rfl,
    show pairBit (false,true) = 2#u8 from rfl, show pairBit (true,false) = 4#u8 from rfl,
    show pairBit (true,true) = 8#u8 from rfl]
  generalize (m &&& 1#u8 != 0#u8) = ff
  generalize (m &&& 2#u8 != 0#u8) = fs
  generalize (m &&& 4#u8 != 0#u8) = sf
  generalize (m &&& 8#u8 != 0#u8) = ss
  cases ff <;> cases fs <;> cases sf <;> cases ss <;> rfl

theorem listening_pair_mask_exact (lf ls rf rs : Bool) :
    listening_pair_mask lf ls rf rs = ok (markPairs lf ls rf rs) := by
  cases lf <;> cases ls <;> cases rf <;> cases rs <;> rfl

theorem listening_live_exact (g : ListeningGrammar) (s : Bool) :
    listening_live g s = ok (liveFlag g s) := by
  obtain ⟨p,q,r,t,l,h⟩ := g
  cases s <;> cases p <;> cases q <;> cases r <;> cases t <;> cases l <;> cases h <;> rfl

def classify (a b : ListeningGrammar) : ListeningAssessment :=
  if (beforeFour a b &&& acceptMask a b) ≠ 0#u8 then .CommonCompletion
  else if (reachMask a b 0 &&& liveMask a b) = 0#u8 then .Bounded 0#u8
  else if (reachMask a b 1 &&& liveMask a b) = 0#u8 then .Bounded 1#u8
  else if (reachMask a b 2 &&& liveMask a b) = 0#u8 then .Bounded 2#u8
  else if (reachMask a b 3 &&& liveMask a b) = 0#u8 then .Bounded 3#u8
  else if (reachMask a b 4 &&& liveMask a b) = 0#u8 then .Bounded 4#u8
  else .Unbounded

/-- All grammar flags are total inputs to the extracted root. -/
theorem assess_listening_delay_exact (a b : ListeningGrammar) :
    assess_listening_delay a b = ok (classify a b) := by
  simp only [assess_listening_delay, listening_pair_image_exact, listening_pair_mask_exact,
    listening_live_exact, lift, bind_tc_ok, classify, beforeFour, reachMask, liveMask,
    acceptMask, bne_iff_ne, apply_ite Result.ok]
  rfl

def LeastBound (a : DFA Token Left) (b : DFA Token Right) (n : Nat) : Prop :=
  UniformBound a b n ∧ ∀ k < n, ¬UniformBound a b k

def Correct (a b : ListeningGrammar) : ListeningAssessment → Prop
  | .CommonCompletion => ¬NoClash (machine a) (machine b)
  | .Unbounded => NoClash (machine a) (machine b) ∧ ¬∃ n, UniformBound (machine a) (machine b) n
  | .Bounded n => NoClash (machine a) (machine b) ∧ LeastBound (machine a) (machine b) n.val

private theorem first_stop (a b : ListeningGrammar) (n : Nat)
    (atN : (reachMask a b n &&& liveMask a b) = 0#u8)
    (prior : n = 0 ∨ (reachMask a b (n-1) &&& liveMask a b) ≠ 0#u8) :
    LeastBound (machine a) (machine b) n := by
  refine ⟨(stop_iff_bound ..).mp atN, ?_⟩
  intro k before small
  rcases prior with zero | previous
  · omega
  · apply previous
    apply (stop_iff_bound ..).mpr
    intro word wait
    have short := small word wait
    omega

private theorem classification_correct (a b : ListeningGrammar) : Correct a b (classify a b) := by
  have clean : ¬(beforeFour a b &&& acceptMask a b) ≠ 0#u8 → NoClash (machine a) (machine b) :=
    fun h => Classical.byContradiction fun clash => h ((clash_test ..).mpr clash)
  unfold classify
  split_ifs with clash z o t h f
  · exact (clash_test ..).mp clash
  · exact ⟨clean clash, first_stop a b 0 z (.inl rfl)⟩
  · exact ⟨clean clash, first_stop a b 1 o (.inr z)⟩
  · exact ⟨clean clash, first_stop a b 2 t (.inr o)⟩
  · exact ⟨clean clash, first_stop a b 3 h (.inr t)⟩
  · exact ⟨clean clash, first_stop a b 4 f (.inr h)⟩
  · exact ⟨clean clash, (no_bound_at_four ..).mp (fun bound => f ((stop_iff_bound ..).mpr bound))⟩

private theorem least_unique {a : DFA Token Left} {b : DFA Token Right} {m n : Nat}
    (hm : LeastBound a b m) (hn : LeastBound a b n) : m = n := by
  rcases lt_trichotomy m n with h|h|h
  · exact (hn.2 m h hm.1).elim
  · exact h
  · exact (hm.2 n h hn.1).elim

private theorem correct_unique (a b : ListeningGrammar) {x y : ListeningAssessment}
    (hx : Correct a b x) (hy : Correct a b y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact (hx hy.1).elim
  · exact (hx hy.1).elim
  · exact (hy hx.1).elim
  · rfl
  · exact (hx.2 ⟨_,hy.2.1⟩).elim
  · exact (hy hx.1).elim
  · exact (hy.2 ⟨_,hx.2.1⟩).elim
  · congr 1
    exact (UScalar.eq_equiv ..).mpr (least_unique hx.2 hy.2)

/-- The result, including its exact byte when bounded, is specified in both directions. -/
theorem assessment_iff (a b : ListeningGrammar) (v : ListeningAssessment) :
    assess_listening_delay a b = ok v ↔ Correct a b v := by
  rw [assess_listening_delay_exact, Result.ok.injEq]
  exact ⟨fun h => h ▸ classification_correct a b,
    fun hv => correct_unique a b (classification_correct a b) hv⟩

theorem common_completion_iff (a b : ListeningGrammar) :
    assess_listening_delay a b = ok .CommonCompletion ↔
      ∃ word, word ∈ (machine a).accepts ∧ word ∈ (machine b).accepts := by
  rw [assessment_iff]
  change (¬∀ word, ¬(_ ∧ _)) ↔ _
  push Not
  rfl

theorem unbounded_iff (a b : ListeningGrammar) :
    assess_listening_delay a b = ok .Unbounded ↔
      NoClash (machine a) (machine b) ∧ LiveLoop (machine a) (machine b) := by
  classical
  rw [assessment_iff]
  change (_ ∧ ¬∃ n, UniformBound _ _ n) ↔ _
  rw [finite_bound_iff, not_not]

theorem bounded_iff_least (a b : ListeningGrammar) (n : U8) :
    assess_listening_delay a b = ok (.Bounded n) ↔
      NoClash (machine a) (machine b) ∧ LeastBound (machine a) (machine b) n.val :=
  assessment_iff a b (.Bounded n)

private def alternating (even odd : Bool) : ListeningGrammar := ⟨true,true,false,false,even,odd⟩

/-- Disjoint parity readings need the end. A shared empty word takes precedence, and
an empty language resolves the initial prefix immediately. -/
theorem binary_controls :
    assess_listening_delay (alternating true false) (alternating false true) = ok .Unbounded ∧
    assess_listening_delay (alternating true false) (alternating true true) = ok .CommonCompletion ∧
    assess_listening_delay (alternating false false) (alternating true false) = ok (.Bounded 0#u8) :=
  ⟨rfl,rfl,rfl⟩

/-- info: 'Ethos.Verification.ListeningDelay.waiting_iff_completions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms waiting_iff_completions

/-- info: 'Ethos.Verification.ListeningDelay.waiting_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms waiting_prefix

/-- info: 'Ethos.Verification.ListeningDelay.bound_iff_at_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bound_iff_at_length

/-- info: 'Ethos.Verification.ListeningDelay.no_bound_of_live_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_bound_of_live_loop

/-- info: 'Ethos.Verification.ListeningDelay.live_loop_of_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live_loop_of_long

/-- info: 'Ethos.Verification.ListeningDelay.finite_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_bound_iff

/-- info: 'Ethos.Verification.ListeningDelay.finite_resolution_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_resolution_iff

/-- info: 'Ethos.Verification.ListeningDelay.least_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms least_bound_iff

/-- info: 'Ethos.Verification.ListeningDelay.short_word_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms short_word_iff

/-- info: 'Ethos.Verification.ListeningDelay.clash_iff_short_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clash_iff_short_word

/-- info: 'Ethos.Verification.ListeningDelay.parity_no_clash' does not depend on any axioms -/
#guard_msgs in
#print axioms parity_no_clash

/-- info: 'Ethos.Verification.ListeningDelay.parity_live_loop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms parity_live_loop

/-- info: 'Ethos.Verification.ListeningDelay.reachable_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reachable_pair_iff

/-- info: 'Ethos.Verification.ListeningDelay.live_flag_iff_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live_flag_iff_suffix

/-- info: 'Ethos.Verification.ListeningDelay.listening_pair_bit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms listening_pair_bit_exact

/-- info: 'Ethos.Verification.ListeningDelay.listening_pair_image_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms listening_pair_image_exact

/-- info: 'Ethos.Verification.ListeningDelay.listening_pair_mask_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms listening_pair_mask_exact

/-- info: 'Ethos.Verification.ListeningDelay.listening_live_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms listening_live_exact

/-- info: 'Ethos.Verification.ListeningDelay.assess_listening_delay_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms assess_listening_delay_exact

/-- info: 'Ethos.Verification.ListeningDelay.assessment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assessment_iff

/-- info: 'Ethos.Verification.ListeningDelay.common_completion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms common_completion_iff

/-- info: 'Ethos.Verification.ListeningDelay.unbounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unbounded_iff

/-- info: 'Ethos.Verification.ListeningDelay.bounded_iff_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bounded_iff_least

/-- info: 'Ethos.Verification.ListeningDelay.binary_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binary_controls

end Ethos.Verification.ListeningDelay
