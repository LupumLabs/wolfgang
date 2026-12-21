import Ethos.Verification.SortitionReplay

/-!
Enumerate all chronological transcripts of one fixed length. The tally is a
count of actual replay outcomes. A probability interpretation additionally
requires independent fair bits conditional on the precommitted draw, ordered
roster, and fixed budget. Reporting those probabilities requires outcome-
independent publication accounting for all attempts, including pending draws.
The combinatorial statements below hold without these external assumptions.
-/
namespace Ethos.Verification.SortitionCounts

open Ethos.Verification.SortitionReplay

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (· ++ [false]) ++ (words n).map (· ++ [true])

theorem words_length (b : Nat) : (words b).length = 2^b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem mem_words (b : Nat) (xs : List Bool) : xs ∈ words b ↔ xs.length = b := by
  induction b generalizing xs with
  | zero => simp [words]
  | succ b ih =>
    constructor
    · intro h
      simp only [words,List.mem_append,List.mem_map] at h
      rcases h with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ <;> simp [(ih p).mp hp]
    · intro h
      rcases List.eq_nil_or_concat xs with rfl | ⟨p,bit,rfl⟩
      · simp at h
      · have hl : p.length = b := by simpa using h
        have hp := (ih p).mpr hl
        simp only [List.concat_eq_append, words, List.mem_append, List.mem_map]
        cases bit with
        | false => exact Or.inl ⟨p,hp,rfl⟩
        | true => exact Or.inr ⟨p,hp,rfl⟩

private theorem nodup_map_bit {l : List (List Bool)} (h : l.Nodup) (b : Bool) :
    (l.map (· ++ [b])).Nodup := by
  change List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  exact h.imp (fun ne eq => ne (List.append_cancel_right eq))

theorem words_nodup (b : Nat) : (words b).Nodup := by
  induction b with
  | zero => decide
  | succ b ih =>
    refine List.nodup_append.mpr ⟨nodup_map_bit ih false,nodup_map_bit ih true,?_⟩
    intro x hx y hy eq
    rcases List.mem_map.mp hx with ⟨p,_,rfl⟩
    rcases List.mem_map.mp hy with ⟨q,_,rfl⟩
    have bad := congrArg List.getLast? eq
    simp at bad

private def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumRange n f + f n

private theorem sum_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem sum_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a+b) f = sumRange a f + sumRange b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    change sumRange (a+b) f + f (a+b) =
      sumRange a f + (sumRange b (fun i => f (a+i)) + f (a+b))
    rw [ih]; omega

private theorem sum_double (n : Nat) (f : Nat → Nat) :
    sumRange (n+n) f = sumRange n (fun i => f (i+i) + f (i+i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show (n+1)+(n+1) = n+n+1+1 by omega]
    simp only [sumRange,ih]
    omega

private theorem sum_twice (n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f i + f i) = sumRange n f + sumRange n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange,ih]; omega

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private def mass (m b : Nat) (f : State → Nat) : Nat :=
  ((words b).map (fun xs => f (replayFrom m (initial m) xs))).sum

private theorem mass_step (m b : Nat) (f : State → Nat) :
    mass m (b+1) f = mass m b (fun s => f (step m s false) + f (step m s true)) := by
  simp only [mass,words,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    replay_append,replayFrom]
  exact (sum_map_add _ _ _).symm

private theorem pending_children (m r : Nat) (f : State → Nat) :
    sumRange r (fun c => f (step m (.pending r c) false) + f (step m (.pending r c) true)) =
      if r+r < m then sumRange (r+r) (fun c => f (.pending (r+r) c))
      else sumRange m (fun i => f (.won i)) +
        sumRange (r+r-m) (fun c => f (.pending (r+r-m) c)) := by
  by_cases h : r+r < m
  · rw [if_pos h, sum_double]
    simp [step,h]
  · rw [if_neg h]
    let g := fun i => if i < m then f (.won i) else f (.pending (r+r-m) (i-m))
    calc
      _ = sumRange (r+r) g := by
        rw [sum_double]; apply sum_congr; intro i _
        by_cases left : i+i < m <;> by_cases right : i+i+1 < m <;> simp [step,h,g,left,right]
      _ = sumRange (m+(r+r-m)) g := by
        congr 1; omega
      _ = sumRange m g + sumRange (r+r-m) (fun j => g (m+j)) := sum_split ..
      _ = _ := by
        congr 1
        · apply sum_congr; intro i hi; simp [g,hi]
        · apply sum_congr; intro i _; simp [g,show ¬m+i < m by omega]

/-- Exact action of the histogram on any observation, using a quotient and
    a remainder whose Euclidean identity is preserved by every expansion. -/
private theorem census {m : Nat} (positive : 0 < m) (b : Nat) :
    ∃ q r, m*q+r = 2^b ∧ r < m ∧ ∀ f : State → Nat, mass m b f =
      q * sumRange m (fun i => f (.won i)) + sumRange r (fun c => f (.pending r c)) := by
  induction b with
  | zero =>
    by_cases singleton : m = 1
    · subst m
      refine ⟨1,0,by decide,by decide,?_⟩
      intro f; simp [mass,words,initial,sumRange]
    · refine ⟨0,1,by simp,by omega,?_⟩
      intro f; simp [mass,words,replayFrom,initial,sumRange,singleton]
  | succ b ih =>
    obtain ⟨q,r,partition,small,counts⟩ := ih
    have next (f : State → Nat) : mass m (b+1) f =
        q * (sumRange m (fun i => f (.won i)) + sumRange m (fun i => f (.won i))) +
        (if r+r < m then sumRange (r+r) (fun c => f (.pending (r+r) c))
         else sumRange m (fun i => f (.won i)) + sumRange (r+r-m) (fun c => f (.pending (r+r-m) c))) := by
      rw [mass_step,counts,pending_children]
      change q * sumRange m (fun i => f (.won i) + f (.won i)) + _ = _
      rw [sum_twice]
    by_cases noAward : r+r < m
    · refine ⟨q+q,r+r,?_,noAward,?_⟩
      · rw [Nat.mul_add,Nat.pow_succ,Nat.mul_two]; omega
      · intro f; rw [next,if_pos noAward,Nat.mul_add,Nat.add_mul]
    · refine ⟨q+q+1,r+r-m,?_,by omega,?_⟩
      · rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.mul_two]; omega
      · intro f; rw [next,if_neg noAward,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega

private theorem mass_exact {m : Nat} (positive : 0 < m) (b : Nat) (f : State → Nat) :
    mass m b f = (2^b/m) * sumRange m (fun i => f (.won i)) +
      sumRange (2^b%m) (fun c => f (.pending (2^b%m) c)) := by
  obtain ⟨q,r,eq,small,h⟩ := census positive b
  obtain ⟨hq,hr⟩ := (Nat.div_mod_unique positive).2
    (show r + m*q = 2^b ∧ r < m from ⟨by omega,small⟩)
  rw [hq,hr]
  exact h f

/-- The actual replay result for every chronological word of the given length. -/
def outcomes (m b : Nat) : List State :=
  (words b).map (replayFrom m (initial m))

/-- A width or a code has no bearing on this observation. -/
def isPending : State → Bool
  | .pending .. => true
  | .won _ => false

private theorem count_sum {α : Type} (xs : List α) (p : α → Bool) :
    xs.countP p = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]

private theorem count_formula {m : Nat} (positive : 0 < m) (b : Nat) (p : State → Bool) :
    (outcomes m b).countP p =
      (2^b/m) * sumRange m (fun i => if p (.won i) then 1 else 0) +
      sumRange (2^b%m) (fun c => if p (.pending (2^b%m) c) then 1 else 0) := by
  rw [count_sum]
  simpa [outcomes,mass,Function.comp_def] using
    mass_exact positive b (fun s => if p s then 1 else 0)

private theorem sum_const_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange,ih]

private theorem sum_const_one (n : Nat) : sumRange n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange,ih]

private theorem sum_index (n i : Nat) :
    sumRange n (fun j => if j = i then 1 else 0) = if i < n then 1 else 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange,ih]
    by_cases he : n = i
    · subst i; simp
    · by_cases hl : i < n
      · simp [he,hl,show i < n+1 by omega]
      · simp [he,hl,show ¬i < n+1 by omega]

/-- Each eligible index wins exactly the quotient; every other index wins
    zero words. A completed prefix is counted for all of its extensions. -/
theorem winner_count {m : Nat} (hm : 0 < m) (b i : Nat) :
    (outcomes m b).count (.won i) = if i < m then 2^b/m else 0 := by
  rw [List.count_eq_countP,count_formula hm]
  simp only [beq_iff_eq,State.won.injEq,reduceCtorEq,if_false,sum_const_zero,sum_index,
    Nat.add_zero]
  split <;> simp

theorem pending_count {m : Nat} (hm : 0 < m) (b : Nat) :
    (outcomes m b).countP isPending = 2^b%m := by
  rw [count_formula hm]
  simp [isPending,sum_const_one,sum_const_zero]

/-- Every surviving code at the residual width occurs once. All other
    width/code pairs occur zero times. -/
theorem pending_code_count {m : Nat} (hm : 0 < m) (b w c : Nat) :
    (outcomes m b).count (.pending w c) = if w = 2^b%m ∧ c < w then 1 else 0 := by
  rw [List.count_eq_countP,count_formula hm]
  by_cases he : w = 2^b%m
  · subst w; simp [sum_const_zero,sum_index]
  · simp [he,Ne.symm he,sum_const_zero]

/-- Roster distinctness identifies a specific checkpoint reader result with its winning index. -/
theorem registered_winner_iff {δ : Type u} {α : Type v}
    (d : Draw δ α) (i : Fin d.roster.length) (xs : List Bool) :
    ((Checkpoint.start d).resume xs).winner? = some d.roster[i] ↔
      replayFrom d.roster.length (initial d.roster.length) xs = .won i.val := by
  change (match replayFrom d.roster.length (initial d.roster.length) xs with
      | .pending .. => none
      | .won j => d.roster[j]?) = some d.roster[i] ↔ _
  cases replayFrom d.roster.length (initial d.roster.length) xs with
  | pending => simp
  | won j =>
    have lookup : d.roster[i.val]? = some d.roster[i] := List.getElem?_eq_getElem i.isLt
    rw [← lookup]
    simp only [State.won.injEq]
    constructor
    · intro h; exact ((List.getElem?_inj i.isLt d.distinct).mp h.symm).symm
    · intro h; rw [h]

/-- The same count for a particular roster member, as exposed by the actual
    checkpoint reader. Distinct roster entries make its index unambiguous. -/
theorem registered_winner_count {δ : Type u} {α : Type v} [DecidableEq α]
    (d : Draw δ α) (b : Nat) (i : Fin d.roster.length) :
    (words b).countP (fun xs => decide
      (((Checkpoint.start d).resume xs).winner? = some d.roster[i])) = 2^b/d.roster.length := by
  have counts := winner_count d.nonempty b i.val
  rw [List.count_eq_countP,outcomes,List.countP_map,if_pos i.isLt] at counts
  rw [← counts]
  apply List.countP_congr
  intro xs _
  simp only [decide_eq_true_eq, Function.comp_apply, beq_iff_eq, registered_winner_iff]

/-- info: 'Ethos.Verification.SortitionCounts.words_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms words_length
/-- info: 'Ethos.Verification.SortitionCounts.mem_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_words
/-- info: 'Ethos.Verification.SortitionCounts.words_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms words_nodup
/-- info: 'Ethos.Verification.SortitionCounts.winner_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms winner_count
/-- info: 'Ethos.Verification.SortitionCounts.pending_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pending_count
/-- info: 'Ethos.Verification.SortitionCounts.pending_code_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pending_code_count
/-- info: 'Ethos.Verification.SortitionCounts.registered_winner_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms registered_winner_iff
/-- info: 'Ethos.Verification.SortitionCounts.registered_winner_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms registered_winner_count

end Ethos.Verification.SortitionCounts
