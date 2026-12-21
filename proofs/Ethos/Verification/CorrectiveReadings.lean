import Readings.Funs
import Ethos.Verification.LineCorrection

/-!
The private Rust fixture assesses three byte-sized holdings. Its signed cut
surpluses are represented by comparisons and ordered unsigned differences.
-/

namespace Ethos.Verification.CorrectiveReadings

open Aeneas Aeneas.Std Aeneas.Std.core.convert.num Result readings LineCorrection

def holdings (line : CorrectiveLine) : List Nat :=
  [line.left.val, line.middle.val, line.right.val]

private def direction (left right cutHoldings targetPrefix : Nat) : TransferDirection :=
  if targetPrefix < cutHoldings ∧ right < left then .ToRight
  else if cutHoldings < targetPrefix ∧ left < right then .ToLeft
  else .Blocked

private theorem direction_readback (left right : U8) (cutHoldings targetPrefix : U16) :
    corrective_direction left right cutHoldings targetPrefix =
      ok (direction left.val right.val cutHoldings.val targetPrefix.val) := by
  simp [corrective_direction, direction, GT.gt, UScalar.lt_equiv]
  split_ifs <;> rfl

private theorem distance_readback (cutHoldings targetPrefix : U16) :
    ∃ result, corrective_distance cutHoldings targetPrefix = ok result ∧
      result.val = Int.natAbs ((cutHoldings.val : Int) - targetPrefix.val) := by
  by_cases before : cutHoldings.val < targetPrefix.val
  · obtain ⟨amount, run, value, _⟩ := WP.spec_imp_exists (U16.sub_spec (Nat.le_of_lt before))
    exact ⟨amount, by simpa only [corrective_distance, UScalar.lt_equiv, if_pos before] using run,
      by omega⟩
  · obtain ⟨amount, run, value, _⟩ := WP.spec_imp_exists (U16.sub_spec (Nat.le_of_not_gt before))
    exact ⟨amount, by simpa only [corrective_distance, UScalar.lt_equiv, if_neg before] using run,
      by omega⟩

private theorem byte_bound (byte : U8) : byte.val ≤ 255 := by
  have h := byte.hBounds
  change byte.val < 256 at h
  omega

private theorem add_readback (a b : U16) (bound : a.val + b.val ≤ 65535) :
    ∃ result, a + b = ok result ∧ result.val = a.val + b.val :=
  WP.spec_imp_exists (U16.add_spec (by simpa [U16.max, U16.numBits] using bound))

private theorem mul_readback (a b : U16) (bound : a.val * b.val ≤ 65535) :
    ∃ result, a * b = ok result ∧ result.val = a.val * b.val :=
  WP.spec_imp_exists (U16.mul_spec (by simpa [U16.max, U16.numBits] using bound))

private def total (line : CorrectiveLine) : Nat := line.left.val + line.middle.val + line.right.val

private def mean (line : CorrectiveLine) : Nat := total line / 3

private def ReadsAssessment (line : CorrectiveLine) : Option CorrectiveAssessment → Prop
  | none => 3 * mean line ≠ total line
  | some assessed =>
      3 * mean line = total line ∧
      assessed.minimum_transfers.val =
        Int.natAbs ((line.left.val : Int) - mean line) +
          Int.natAbs ((line.left.val : Int) + line.middle.val - 2 * mean line) ∧
      assessed.left_cut = direction line.left.val line.middle.val line.left.val (mean line) ∧
      assessed.right_cut =
        direction line.middle.val line.right.val (line.left.val + line.middle.val) (2 * mean line)

private theorem assessment_readback (line : CorrectiveLine) :
    ∃ result, assess_correction line = ok result ∧ ReadsAssessment line result := by
  let left := FromU16U8.from line.left
  let middle := FromU16U8.from line.middle
  let right := FromU16U8.from line.right
  have valLeft : left.val = line.left.val := FromU16U8.from_val_eq _
  have valMiddle : middle.val = line.middle.val := FromU16U8.from_val_eq _
  have valRight : right.val = line.right.val := FromU16U8.from_val_eq _
  have leftBound := byte_bound line.left
  have middleBound := byte_bound line.middle
  have rightBound := byte_bound line.right
  obtain ⟨rightPrefix, runPrefix, valPrefix⟩ := add_readback left middle (by omega)
  obtain ⟨sum, runSum, valSum⟩ := add_readback rightPrefix right (by omega)
  obtain ⟨target, runTarget, valTarget⟩ := UScalar.div_spec sum (by decide : (3#u16).val ≠ 0)
  change target.val = sum.val / 3 at valTarget
  have checked : U16.checked_div sum 3#u16 = some target := by
    change Option.ofResult (sum / (3#u16)) = some target
    rw [runTarget]
    rfl
  dsimp only [left, middle] at runPrefix
  dsimp only [right] at runSum
  have sumValue : sum.val = total line := by simp [total, valSum, valPrefix, valLeft, valMiddle, valRight]
  have targetValue : target.val = mean line := by simp [mean, valTarget, sumValue]
  have targetBound : target.val ≤ 255 := by omega
  obtain ⟨restored, runRestored, valRestored⟩ := mul_readback 3#u16 target (by
    change 3 * target.val ≤ 65535
    omega)
  change restored.val = 3 * target.val at valRestored
  by_cases integral : restored = sum
  · obtain ⟨secondTarget, runSecondTarget, valSecondTarget⟩ := mul_readback 2#u16 target (by
      change 2 * target.val ≤ 65535
      omega)
    change secondTarget.val = 2 * target.val at valSecondTarget
    obtain ⟨firstDistance, runFirstDistance, valFirstDistance⟩ := distance_readback left target
    obtain ⟨secondDistance, runSecondDistance, valSecondDistance⟩ :=
      distance_readback rightPrefix secondTarget
    obtain ⟨minimum, runMinimum, valMinimum⟩ := add_readback firstDistance secondDistance (by omega)
    let first := direction line.left.val line.middle.val left.val target.val
    let second := direction line.middle.val line.right.val rightPrefix.val secondTarget.val
    refine ⟨some ⟨minimum, first, second⟩, ?_, ?_⟩
    · dsimp only [left] at runFirstDistance
      simp [assess_correction, lift, bind_tc_ok, runPrefix, runSum, checked,
        runRestored, integral, runSecondTarget, runFirstDistance, runSecondDistance, runMinimum,
        direction_readback, first, second, left]
    · simp only [ReadsAssessment]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have same := UScalar.val_eq_of_eq integral
        omega
      · simp [valMinimum, valFirstDistance, valSecondDistance, valLeft, valMiddle,
          valPrefix, targetValue, valSecondTarget]
      · simp [first, valLeft, targetValue]
      · simp [second, valPrefix, valLeft, valMiddle, valSecondTarget, targetValue]
  · refine ⟨none, ?_, ?_⟩
    · have unequal : restored.val ≠ sum.val := fun eq => integral (UScalar.eq_of_val_eq eq)
      simp [assess_correction, lift, bind_tc_ok, runPrefix, runSum, checked, runRestored, unequal]
    · intro same
      apply integral
      apply UScalar.eq_of_val_eq
      omega

def RightProgress (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) : Prop :=
  ∃ donor, a = donor + 1 ∧
    Progress m (pre ++ a :: b :: post) (pre ++ donor :: (b + 1) :: post)

def LeftProgress (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) : Prop :=
  ∃ donor, b = donor + 1 ∧
    Progress m (pre ++ a :: b :: post) (pre ++ (a + 1) :: donor :: post)

/-- A reported direction makes a legal move that lowers the cut distance by
one without increasing squared deviation. -/
def FitsDirection (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat)
    (choice : TransferDirection) : Prop :=
  (choice = .ToRight ↔ RightProgress m pre a b post) ∧
  (choice = .ToLeft ↔ LeftProgress m pre a b post)

private theorem right_iff (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) :
    RightProgress m pre a b post ↔
      0 < surplus m (pre ++ a :: b :: post) (pre.length + 1) ∧ b < a := by
  constructor
  · rintro ⟨donor, rfl, step⟩
    exact (right_progress_iff m pre donor b post).mp step
  · rintro ⟨cut, donor⟩
    cases a with
    | zero => omega
    | succ a =>
      exact ⟨a, rfl, (right_progress_iff m pre a b post).mpr ⟨cut, donor⟩⟩

private theorem left_iff (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat) :
    LeftProgress m pre a b post ↔
      surplus m (pre ++ a :: b :: post) (pre.length + 1) < 0 ∧ a < b := by
  constructor
  · rintro ⟨donor, rfl, step⟩
    exact (left_progress_iff m pre a donor post).mp step
  · rintro ⟨cut, donor⟩
    cases b with
    | zero => omega
    | succ b =>
      exact ⟨b, rfl, (left_progress_iff m pre a b post).mpr ⟨cut, donor⟩⟩

private theorem chosen_exact (m : Nat) (pre : List Nat) (a b : Nat) (post : List Nat)
    (cutHoldings targetPrefix : Nat)
    (cut : surplus m (pre ++ a :: b :: post) (pre.length + 1) = (cutHoldings : Int) - targetPrefix) :
    FitsDirection m pre a b post (direction a b cutHoldings targetPrefix) := by
  have pos : (0 : Int) < (cutHoldings : Int) - targetPrefix ↔ targetPrefix < cutHoldings := by omega
  have neg : (cutHoldings : Int) - targetPrefix < 0 ↔ cutHoldings < targetPrefix := by omega
  simp only [FitsDirection, right_iff, left_iff, cut, pos, neg]
  unfold direction
  by_cases hr : targetPrefix < cutHoldings ∧ b < a
  · have hl : ¬ (cutHoldings < targetPrefix ∧ a < b) := by omega
    simp [hr, hl]
  · by_cases hl : cutHoldings < targetPrefix ∧ a < b <;> simp [hr, hl]

/-- The extracted checker rejects exactly the impossible totals. Its other
result gives the shortest weak-energy plan length and both productive cuts. -/
theorem assess_correction_exact (line : CorrectiveLine) :
    ∃ result, assess_correction line = ok result ∧
      match result with
      | none => ¬ ∃ m n, Walk Step n (holdings line) (List.replicate 3 m)
      | some assessed => ∃ m,
          (holdings line).sum = 3 * m ∧
          Walk (WeakStep m) assessed.minimum_transfers.val (holdings line) (List.replicate 3 m) ∧
          (∀ n, Walk Step n (holdings line) (List.replicate 3 m) →
            assessed.minimum_transfers.val ≤ n) ∧
          (∀ next, Progress m (holdings line) next ↔
            WeakStep m (holdings line) next ∧ ∃ n, n + 1 = assessed.minimum_transfers.val ∧
              Walk (WeakStep m) n next (List.replicate 3 m)) ∧
          FitsDirection m [] line.left.val line.middle.val [line.right.val] assessed.left_cut ∧
          FitsDirection m [line.left.val] line.middle.val line.right.val [] assessed.right_cut := by
  obtain ⟨result, runs, reads⟩ := assessment_readback line
  refine ⟨result, runs, ?_⟩
  cases result with
  | none =>
    rintro ⟨m, n, walk⟩
    have total_eq := walk_preserves_sum walk
    simp [holdings] at total_eq
    change 3 * mean line ≠ total line at reads
    apply reads
    unfold mean total
    omega
  | some assessed =>
    rcases reads with ⟨integral, count, first, second⟩
    let m := mean line
    have agree : (holdings line).sum = 3 * m := by
      simpa [holdings, total, m, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using integral.symm
    have cost : distance m (holdings line) = assessed.minimum_transfers.val := by
      rw [holdings, distance_three, count]
    have consistent : (holdings line).sum = (holdings line).length * m := by
      simpa [holdings] using agree
    obtain ⟨best, lower⟩ := exact_minimum m (holdings line) consistent
    rw [cost] at best lower
    refine ⟨m, agree, best, lower, fun next => ?_, ?_, ?_⟩
    · simpa only [cost, show (holdings line).length = 3 by rfl] using
        progress_iff_shortest_continuation (t := next) m consistent
    · rw [first]
      apply chosen_exact
      simp [surplus, m]
    · rw [second]
      apply chosen_exact
      simp [surplus, m, Nat.cast_add, Nat.cast_mul]

example : assess_correction ⟨2#u8, 1#u8, 0#u8⟩ =
    ok (some ⟨2#u16, .ToRight, .ToRight⟩) := rfl

example : assess_correction ⟨1#u8, 0#u8, 0#u8⟩ = ok none := rfl

example : FitsDirection 0 [] 1 0 [0] .ToRight ∧
    ¬ ∃ n, Walk Step n [1, 0, 0] [0, 0, 0] := by
  constructor
  · exact chosen_exact 0 [] 1 0 [0] 1 0 (by decide)
  · rintro ⟨n, walk⟩
    have same := walk_preserves_sum walk
    simp at same

/-- info: 'Ethos.Verification.CorrectiveReadings.assess_correction_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms assess_correction_exact

end Ethos.Verification.CorrectiveReadings
