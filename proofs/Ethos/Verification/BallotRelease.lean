import Readings.Funs
import Mathlib.Tactic.Ring

/-!
Five judges choose between two equally likely states. Conditional on the state,
their private signs are independent, with positive integral weights `p > q` for
a right and a wrong sign. A judge maximizes the posterior weight given the
public ballots and the private sign, following the sign on a tie. The panel
decides by majority. The two schedules release every ballot after the final
vote, or release each ballot before the next vote.
-/

namespace Ethos.Verification.BallotRelease

/-- The two entries of one judge's conditional signal distribution. -/
def signWeight (p q : Nat) (truth sign : Bool) : Nat := if truth = sign then p else q

/-- Sum over all binary private words of a fixed length. Descending a branch
    multiplies by that sign's weight under the same fixed true state. -/
def wordSum (p q : Nat) (truth : Bool) : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n + 1, f =>
    signWeight p q truth false * wordSum p q truth n (fun xs => f (false :: xs)) +
    signWeight p q truth true * wordSum p q truth n (fun xs => f (true :: xs))

theorem total_weight (p q : Nat) (truth : Bool) (n : Nat) :
    wordSum p q truth n (fun _ => 1) = (p + q)^n := by
  induction n with
  | zero => simp [wordSum]
  | succ n ih =>
    rw [wordSum, ih, ← Nat.add_mul, pow_succ]
    cases truth <;> simp [signWeight, Nat.mul_comm, Nat.add_comm]

private theorem wordSum_zero (p q : Nat) (truth : Bool) (n : Nat) :
    wordSum p q truth n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordSum, ih]

/-- On a posterior tie the private sign wins. The common normalizing
    denominator and equal prior factors cancel in each comparison. -/
def posteriorVote (p q : Nat) (publicMass : Bool → Nat) (sign : Bool) : Bool :=
  if sign then decide (publicMass false * q ≤ publicMass true * p)
  else decide (publicMass false * p < publicMass true * q)

/-- The public evidence before the next vote. -/
inductive Evidence where
  | even
  | one (side : Bool)
  | locked (side : Bool)

/-- Candidate replay. The posterior theorem below verifies this ballot choice
    against the total weights of all private words that produce the history. -/
def ballot : Evidence → Bool → Bool
  | .locked side, _ => side
  | _, sign => sign

def advance : Evidence → Bool → Evidence
  | .even, vote => .one vote
  | .one side, vote => if side = vote then .locked side else .even
  | .locked side, _ => .locked side

def after (e : Evidence) : List Bool → Evidence
  | [] => e
  | vote :: vs => after (advance e vote) vs

/-- Chronological public ballots produced from the given private signs. -/
def release (e : Evidence) : List Bool → List Bool
  | [] => []
  | sign :: xs =>
    let vote := ballot e sign
    vote :: release (advance e vote) xs

/-- Pairs of state likelihoods, up to a common positive factor. -/
def evidenceWeight (p q : Nat) (truth : Bool) : Evidence → Nat
  | .even => 1
  | .one side => signWeight p q truth side
  | .locked side => signWeight p q truth side ^ 2

/-- Exact weight of a given public history, summing every compatible private word. -/
def historyWeight (p q : Nat) (truth : Bool) (e : Evidence) (vs : List Bool) : Nat :=
  wordSum p q truth vs.length (fun xs => if release e xs = vs then 1 else 0)

/-- The observer sums the two private branches that could have produced the ballot. -/
private def ballotWeight (p q : Nat) (truth : Bool) (e : Evidence) (vote : Bool) : Nat :=
  (if ballot e false = vote then signWeight p q truth false else 0) +
  (if ballot e true = vote then signWeight p q truth true else 0)

private theorem historyWeight_cons (p q : Nat) (truth : Bool) (e : Evidence)
    (vote : Bool) (vs : List Bool) :
    historyWeight p q truth e (vote :: vs) =
      ballotWeight p q truth e vote * historyWeight p q truth (advance e vote) vs := by
  have branch (s : Bool) :
      wordSum p q truth vs.length (fun xs => if release e (s :: xs) = vote :: vs then 1 else 0) =
        if ballot e s = vote then historyWeight p q truth (advance e vote) vs else 0 := by
    by_cases h : ballot e s = vote
    · simp [release, h, historyWeight]
    · simp [release, h, wordSum_zero]
  unfold historyWeight
  simp only [List.length_cons, wordSum, branch]
  by_cases h₀ : ballot e false = vote <;> by_cases h₁ : ballot e true = vote <;>
    simp [ballotWeight, h₀, h₁, historyWeight, Nat.add_mul]

/-- An opposite pair cancels its evidence, contributing `pq` in either state.
    A compelled ballot sums both private branches, contributing `p+q` in either state. -/
private def stepFactor (p q : Nat) : Evidence → Bool → Nat
  | .even, _ => 1
  | .one side, vote => if side = vote then 1 else p * q
  | .locked side, vote => if side = vote then p + q else 0

def historyFactor (p q : Nat) (e : Evidence) : List Bool → Nat
  | [] => 1
  | vote :: vs => stepFactor p q e vote * historyFactor p q (advance e vote) vs

private theorem step_weight (p q : Nat) (truth : Bool) (e : Evidence) (vote : Bool) :
    evidenceWeight p q truth e * ballotWeight p q truth e vote =
      stepFactor p q e vote * evidenceWeight p q truth (advance e vote) := by
  cases e with
  | even =>
    cases truth <;> cases vote <;>
      simp [ballotWeight, ballot, advance, evidenceWeight, stepFactor, signWeight]
  | one side =>
    cases side <;> cases truth <;> cases vote <;>
      simp [ballotWeight, ballot, advance, evidenceWeight, stepFactor, signWeight, pow_two, Nat.mul_comm]
  | locked side =>
    cases side <;> cases truth <;> cases vote <;>
      simp [ballotWeight, ballot, advance, evidenceWeight, stepFactor, signWeight, Nat.mul_comm, Nat.add_comm]

private theorem factor_from (p q : Nat) (truth : Bool) (e : Evidence) (vs : List Bool) :
    evidenceWeight p q truth e * historyWeight p q truth e vs =
      historyFactor p q e vs * evidenceWeight p q truth (after e vs) := by
  induction vs generalizing e with
  | nil => simp [historyWeight, wordSum, release, after, historyFactor]
  | cons vote vs ih =>
    rw [historyWeight_cons, ← Nat.mul_assoc, step_weight, Nat.mul_assoc, ih, ← Nat.mul_assoc]
    rfl

/-- For any public history, both state likelihoods have the very same factor.
    It vanishes for an impossible history. -/
theorem public_history_likelihood (p q : Nat) (truth : Bool) (vs : List Bool) :
    historyWeight p q truth .even vs =
      historyFactor p q .even vs * evidenceWeight p q truth (after .even vs) := by
  simpa [evidenceWeight] using factor_from p q truth .even vs

private theorem reachable_positive {p q : Nat} (hq : 0 < q) (hp : q < p) (e : Evidence)
    (xs : List Bool) : 0 < historyFactor p q e (release e xs) := by
  induction xs generalizing e with
  | nil => exact Nat.zero_lt_one
  | cons sign xs ih =>
    apply Nat.mul_pos _ (ih _)
    cases e with
    | even => simp [stepFactor]
    | one side => cases side <;> cases sign <;> simp [stepFactor, ballot, hq, Nat.lt_trans hq hp]
    | locked side => simp [stepFactor, ballot]; omega

private theorem posterior_scale (p q k : Nat) (hk : 0 < k) (w : Bool → Nat) (sign : Bool) :
    posteriorVote p q (fun t => k * w t) sign = posteriorVote p q w sign := by
  cases sign <;> simp [posteriorVote, Nat.mul_assoc, hk]

private theorem posterior_evidence {p q : Nat} (hq : 0 < q) (hp : q < p)
    (e : Evidence) (sign : Bool) :
    posteriorVote p q (fun t => evidenceWeight p q t e) sign = ballot e sign := by
  have hp₀ := Nat.lt_trans hq hp
  have square : q*q < p*p := Nat.mul_self_lt_mul_self hp
  have cube : q*q*q < p*p*p :=
    (Nat.mul_lt_mul_of_pos_right square hq).trans (Nat.mul_lt_mul_of_pos_left hp (Nat.mul_pos hp₀ hp₀))
  have mixed : q*q*p < p*p*q := by
    calc q*q*p = (p*q)*q := by ring
         _ < (p*q)*p := Nat.mul_lt_mul_of_pos_left hp (Nat.mul_pos hp₀ hq)
         _ = p*p*q := by ring
  cases e with
  | even => cases sign <;> simp [posteriorVote, evidenceWeight, ballot, hp.le, hp.not_gt]
  | one side =>
    cases side <;> cases sign <;> simp [posteriorVote, evidenceWeight, ballot, signWeight,
      Nat.mul_comm q p, square.le, square.not_gt]
  | locked side =>
    cases side <;> cases sign <;> simp [posteriorVote, evidenceWeight, ballot, signWeight, pow_two,
      cube.le, cube.not_gt, mixed, mixed.not_ge]

/-- Actual public ballots, of any length, elicit exactly the candidate next ballot
    from a judge maximizing the two correctly marginalized posterior weights. -/
theorem ballot_is_posterior {p q : Nat} (hq : 0 < q) (hp : q < p) (priorSigns : List Bool)
    (sign : Bool) :
    let vs := release .even priorSigns
    posteriorVote p q (fun t => historyWeight p q t .even vs) sign = ballot (after .even vs) sign := by
  dsimp only
  simp only [public_history_likelihood, posterior_scale _ _ _ (reachable_positive hq hp _ _)]
  exact posterior_evidence hq hp _ _

/-- With all ballots hidden, every judge faces the initial equal prior weights. -/
theorem sealed_vote {p q : Nat} (hq : 0 < q) (hp : q < p) (sign : Bool) :
    posteriorVote p q (fun _ => 1) sign = sign :=
  posterior_evidence hq hp .even sign

/-- Starting at equal odds, the two opposite private signs are both disclosed
    and contribute the same factor to the likelihood of either state. -/
theorem opposite_pair (p q : Nat) (truth side : Bool) :
    release .even [side, !side] = [side, !side] ∧ after .even [side, !side] = .even ∧
      historyWeight p q truth .even [side, !side] = p*q := by
  rw [public_history_likelihood]
  cases side <;> simp [release, ballot, after, advance, historyFactor, stepFactor, evidenceWeight]

/-- Agreement discloses both private signs and leaves squared odds for their side. -/
theorem agreeing_pair (p q : Nat) (truth side : Bool) :
    release .even [side, side] = [side, side] ∧ after .even [side, side] = .locked side ∧
      historyWeight p q truth .even [side, side] = signWeight p q truth side ^ 2 := by
  rw [public_history_likelihood]
  simp [release, ballot, after, advance, historyFactor, stepFactor, evidenceWeight]

/-- Every remaining private word of a given length yields the identical
    public tail. Its full conditional mass is the same in both states. -/
theorem compelled_ballots (p q : Nat) (truth side : Bool) (xs : List Bool) :
    release (.locked side) xs = List.replicate xs.length side ∧
      historyWeight p q truth (.locked side) (List.replicate xs.length side) = (p+q)^xs.length := by
  have both : ballotWeight p q truth (.locked side) side = p+q := by
    cases truth <;> simp [ballotWeight, ballot, signWeight, Nat.add_comm]
  induction xs with
  | nil => simp [release, historyWeight, wordSum]
  | cons s xs ih =>
    simp [release, ballot, advance, List.replicate_succ, historyWeight_cons, ih.1, ih.2, both,
      pow_succ, Nat.mul_comm]

/-- Strict majority on the two sides. Only odd panels enter the comparison. -/
def majority (votes : List Bool) : Bool := decide (votes.length < 2 * votes.count true)

/-- The first agreeing pair settles the five-vote majority. Two split pairs
    leave the decision to the final private sign. -/
theorem five_verdict (a b c d last : Bool) :
    majority (release .even [a,b,c,d,last]) =
      (if a = b then a else if c = d then c else last) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases last <;> rfl

/-- For sealed ballots, the individual votes are precisely their own private signs. -/
def sealedError (p q : Nat) (truth : Bool) (n : Nat) : Nat :=
  wordSum p q truth n (fun xs => if majority xs = truth then 0 else 1)

/-- All ballots have equal weight in the final public majority, including
    compelled ballots whose publication did not disclose a private sign. -/
def sequentialError (p q : Nat) (truth : Bool) (n : Nat) : Nat :=
  wordSum p q truth n (fun xs => if majority (release .even xs) = truth then 0 else 1)

/-- Zero, one, or two correct private signs give a wrong majority. -/
theorem five_sealed (p q : Nat) (truth : Bool) :
    sealedError p q truth 5 = q^5 + 5*p*q^4 + 10*p^2*q^3 := by
  cases truth <;> simp [sealedError, wordSum, signWeight, majority, List.count] <;> ring

/-- The three terms separate a wrong first pair, a wrong agreeing second pair
    after a split, and a wrong final sign after two splits. -/
theorem five_sequential (p q : Nat) (truth : Bool) :
    sequentialError p q truth 5 = q^2*(p+q)^3 + 2*p*q^3*(p+q) + 4*p^2*q^3 := by
  cases truth <;> simp [sequentialError, wordSum, signWeight, five_verdict] <;> ring

/-- Exact excess error on the common denominator `(p+q)^5` in either true state. -/
theorem five_gap {p q : Nat} (hp : q ≤ p) (truth : Bool) :
    sequentialError p q truth 5 = sealedError p q truth 5 + p^2*q^2*(p-q) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [five_sealed, five_sequential, Nat.add_sub_cancel_left]
  ring

theorem five_strict {p q : Nat} (hq : 0 < q) (hp : q < p) (truth : Bool) :
    sealedError p q truth 5 < sequentialError p q truth 5 := by
  rw [five_gap hp.le]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (pow_pos (hq.trans hp) _) (pow_pos hq _))
    (Nat.sub_pos_of_lt hp))

open Aeneas Aeneas.Std Result readings

private theorem fits_u64 {n : Nat} (h : n < 2^64) : n ≤ U64.max := by
  rw [U64.max, U64.numBits]
  exact Nat.le_pred_of_lt h

private theorem add64 (x y : U64) (h : x.val + y.val < 2^64) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) h) := by
  obtain ⟨z, hz, hv⟩ := WP.spec_imp_exists (U64.add_spec (x := x) (y := y) (fits_u64 h))
  exact hz.trans (congrArg ok (UScalar.eq_of_val_eq (by simpa using hv)))

private theorem mul64 (x y : U64) (h : x.val * y.val < 2^64) :
    x * y = ok (UScalar.ofNatCore (x.val * y.val) h) := by
  obtain ⟨z, hz, hv⟩ := WP.spec_imp_exists (U64.mul_spec (x := x) (y := y) (fits_u64 h))
  exact hz.trans (congrArg ok (UScalar.eq_of_val_eq (by simpa using hv)))

private theorem byte_bound (x : U8) : x.val ≤ 255 := by
  have h := x.hBounds
  change x.val < 256 at h
  omega

/- Each intermediate is a polynomial in the inputs with natural coefficients.
   Bound it by replacing its byte leaves with 255 using monotonicity, then
   evaluate the resulting numerical inequality. -/
local macro "ballotBound" hp:ident hq:ident : tactic => `(tactic|
  (simp only [UScalar.ofNatCore_val_eq, U8.cast_U64_val_eq]
   apply Nat.lt_of_le_of_lt
   all_goals repeat' first
     | exact $hp
     | exact $hq
     | apply Nat.add_le_add
     | apply Nat.mul_le_mul
     | exact Nat.le_refl _
   try decide))

/-- For every admissible pair of bytes the extracted Rust computation returns
    both error masses and their common total, including every overflow check. -/
theorem five_vote_errors_exact (p q : U8) (positive : 0 < q.val) (better : q.val < p.val)
    (truth : Bool) :
    ∃ out, five_vote_errors p q = ok (some out) ∧
      out.sealed.val = sealedError p.val q.val truth 5 ∧
      out.sequential.val = sequentialError p.val q.val truth 5 ∧
      out.total.val = wordSum p.val q.val truth 5 (fun _ => 1) := by
  have hp := byte_bound p
  have hq := byte_bound q
  have nonzero : q ≠ 0#u8 := by rintro rfl; exact Nat.lt_irrefl _ positive
  have descending : ¬p ≤ q := by simpa only [UScalar.le_equiv] using Nat.not_le.mpr better
  rw [five_sealed, five_sequential, total_weight]
  simp (disch := ballotBound hp hq) only [five_vote_errors, if_neg nonzero, if_neg descending,
    lift, bind_tc_ok, add64, mul64, U8.cast_U64_val_eq, UScalar.ofNatCore_val_eq,
    ok.injEq, Option.some.injEq, exists_eq_left']
  exact ⟨by ring, by ring, by ring⟩

theorem five_vote_errors_none_iff (p q : U8) :
    five_vote_errors p q = ok none ↔ q.val = 0 ∨ p.val ≤ q.val := by
  by_cases zero : q = 0#u8
  · subst q
    exact iff_of_true rfl (Or.inl rfl)
  · have nonzero : q.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    by_cases weak : p.val ≤ q.val
    · have guard : p ≤ q := by simpa only [UScalar.le_equiv] using weak
      simp [five_vote_errors, zero, guard, weak]
    · obtain ⟨out, run, _⟩ := five_vote_errors_exact p q (Nat.pos_of_ne_zero nonzero)
        (Nat.lt_of_not_ge weak) false
      simp [run, nonzero, weak]

/-- info: 'Ethos.Verification.BallotRelease.total_weight' depends on axioms: [propext] -/
#guard_msgs in
#print axioms total_weight

/-- info: 'Ethos.Verification.BallotRelease.public_history_likelihood' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms public_history_likelihood

/-- info: 'Ethos.Verification.BallotRelease.ballot_is_posterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ballot_is_posterior

/-- info: 'Ethos.Verification.BallotRelease.sealed_vote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sealed_vote

/-- info: 'Ethos.Verification.BallotRelease.opposite_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms opposite_pair

/-- info: 'Ethos.Verification.BallotRelease.agreeing_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms agreeing_pair

/-- info: 'Ethos.Verification.BallotRelease.compelled_ballots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compelled_ballots

/-- info: 'Ethos.Verification.BallotRelease.five_verdict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms five_verdict

/-- info: 'Ethos.Verification.BallotRelease.five_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_sealed

/-- info: 'Ethos.Verification.BallotRelease.five_sequential' depends on axioms: [propext] -/
#guard_msgs in
#print axioms five_sequential

/-- info: 'Ethos.Verification.BallotRelease.five_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_gap

/-- info: 'Ethos.Verification.BallotRelease.five_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_strict

/-- info: 'Ethos.Verification.BallotRelease.five_vote_errors_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_vote_errors_exact

/-- info: 'Ethos.Verification.BallotRelease.five_vote_errors_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_vote_errors_none_iff

end Ethos.Verification.BallotRelease
