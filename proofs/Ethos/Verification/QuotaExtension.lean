import Readings.Funs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Extending a quota allocation by one award

V.3 relates distributive justice to a proportion and records disagreement
over the relevant worth (Ε.3 1131a24-31). Positive integer weights, indivisible
awards, floor-to-ceiling quotas and keeping earlier awards are supplied
assumptions. The certificate validates a proposed recipient or obstruction.
-/

namespace Ethos.Verification.QuotaExtension

/-- Quota membership by exact cross multiplication. -/
def ScaledFit (W H w a : Nat) : Prop :=
  H * w < (a + 1) * W ∧ a * W < H * w + W

/-- The current award count is strictly below the floor at the supplied total. -/
def BelowFloor (W H w a : Nat) : Prop := (a + 1) * W ≤ H * w

theorem scaledFit_iff_floor_ceiling {W H w a : Nat} (hw : 0 < W) :
    ScaledFit W H w a ↔ H*w/W ≤ a ∧ a ≤ (H*w + W - 1)/W := by
  have lower : H*w/W ≤ a ↔ H*w < (a+1)*W := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw]
  rw [lower, Nat.le_div_iff_mul_le hw]
  unfold ScaledFit
  omega

theorem belowFloor_iff {W H w a : Nat} (hw : 0 < W) :
    BelowFloor W H w a ↔ a < H*w/W := (Nat.le_div_iff_mul_le hw).symm

variable {ι : Type*} [Fintype ι]

def total (a : ι → Nat) : Nat := ∑ i, a i

def Fits (w a : ι → Nat) : Prop := ∀ i, ScaledFit (total w) (total a) (w i) (a i)

def Short (w a : ι → Nat) (i : ι) : Prop :=
  BelowFloor (total w) (total a + 1) (w i) (a i)

variable [DecidableEq ι]

def increment (a : ι → Nat) (r i : ι) : Nat := a i + if i = r then 1 else 0

theorem total_increment (a : ι → Nat) (r : ι) : total (increment a r) = total a + 1 := by
  simp [total, increment, Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem le_total (w : ι → Nat) (i : ι) : w i ≤ total w :=
  Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- The retained awards plus one unit always have a recipient, even if no
recipient was named in the proposed new allocation. -/
theorem one_more_iff_increment (a b : ι → Nat) :
    ((∀ i, a i ≤ b i) ∧ total b = total a + 1) ↔ ∃ r, b = increment a r := by
  constructor
  · rintro ⟨hle, htotal⟩
    have larger : (∑ i, a i) < ∑ i, b i := (show total a < total b by omega)
    obtain ⟨r, _, hr⟩ := Finset.exists_lt_of_sum_lt larger
    have inc_le (i : ι) : increment a r i ≤ b i := by
      by_cases h : i = r
      · subst i; simpa [increment] using hr
      · simpa [increment, h] using hle i
    refine ⟨r, funext fun i => ?_⟩
    by_contra ne
    have smaller := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => inc_le i)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (inc_le i) (Ne.symm ne)⟩
    change total (increment a r) < total b at smaller
    rw [total_increment, htotal] at smaller
    exact (lt_irrefl _ smaller)
  · rintro ⟨r, rfl⟩
    exact ⟨fun i => Nat.le_add_right _ _, total_increment a r⟩

/-- A selected recipient needs room for the award, and every shortage must
belong to that recipient. Current quota membership bounds the one-step fall. -/
theorem increment_fits_iff (w a : ι → Nat) (current : Fits w a) (r : ι) :
    Fits w (increment a r) ↔
      (∀ i, Short w a i → i = r) ∧ a r * total w < (total a + 1) * w r := by
  constructor
  · intro fits
    constructor
    · intro i hi
      by_contra ne
      have hf := (fits i).1
      rw [total_increment] at hf
      simp [increment, ne] at hf
      exact (not_lt_of_ge hi) hf
    · have hf := (fits r).2
      rw [total_increment] at hf
      simpa [increment, Nat.add_mul] using hf
  · rintro ⟨uniqueShort, room⟩ i
    obtain ⟨lo, up⟩ := current i
    have share := le_total w i
    by_cases h : i = r
    · subst i
      rw [total_increment, show increment a r r = a r + 1 by simp [increment]]
      unfold ScaledFit
      simp only [Nat.add_mul, Nat.one_mul] at lo up room ⊢
      constructor <;> omega
    · have adequate : ¬ Short w a i := fun hs => h (uniqueShort i hs)
      unfold Short BelowFloor at adequate
      simp only [total_increment, increment, if_neg h, Nat.add_zero, ScaledFit, Nat.add_mul,
        Nat.one_mul] at *
      constructor <;> omega

omit [DecidableEq ι] in
/-- Conservation gives some recipient room for one unit at the new total. -/
private theorem exists_room (w a : ι → Nat) (hW : 0 < total w) :
    ∃ r, a r * total w < (total a + 1) * w r := by
  have grows : (∑ i, a i * total w) < ∑ i, (total a + 1) * w i := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change total a * total w < (total a + 1) * total w
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨r, _, hr⟩ := Finset.exists_lt_of_sum_lt grows
  exact ⟨r, hr⟩

theorem increment_exists_iff [Nonempty ι] (w a : ι → Nat)
    (positive : ∀ i, 0 < w i) (current : Fits w a) :
    (∃ r, Fits w (increment a r)) ↔ ¬ ∃ i j, i ≠ j ∧ Short w a i ∧ Short w a j := by
  have hW : 0 < total w := (positive (Classical.arbitrary ι)).trans_le (le_total _ _)
  constructor
  · rintro ⟨r, good⟩ ⟨i, j, ne, hi, hj⟩
    have uniqueShort := ((increment_fits_iff w a current r).1 good).1
    exact ne ((uniqueShort i hi).trans (uniqueShort j hj).symm)
  · intro noPair
    by_cases hs : ∃ i, Short w a i
    · obtain ⟨r, hr⟩ := hs
      refine ⟨r, (increment_fits_iff w a current r).2 ⟨?_, ?_⟩⟩
      · intro i hi
        by_contra ne
        exact noPair ⟨i, r, ne, hi, hr⟩
      · unfold Short BelowFloor at hr
        rw [Nat.add_mul, Nat.one_mul] at hr
        omega
    · obtain ⟨r, room⟩ := exists_room w a hW
      exact ⟨r, (increment_fits_iff w a current r).2
        ⟨fun i hi => False.elim (hs ⟨i, hi⟩), room⟩⟩

/-- Exact extension criterion for preserving all earlier awards on a
nonempty finite roster with fixed positive weights. -/
theorem extension_iff_no_short_pair [Nonempty ι] (w a : ι → Nat)
    (positive : ∀ i, 0 < w i) (current : Fits w a) :
    (∃ b, (∀ i, a i ≤ b i) ∧ total b = total a + 1 ∧ Fits w b) ↔
      ¬ ∃ i j, i ≠ j ∧ Short w a i ∧ Short w a j := by
  rw [← increment_exists_iff w a positive current]
  constructor
  · rintro ⟨b, keep, ht, good⟩
    obtain ⟨r, rfl⟩ := (one_more_iff_increment a b).1 ⟨keep, ht⟩
    exact ⟨r, good⟩
  · rintro ⟨r, good⟩
    obtain ⟨keep, ht⟩ := (one_more_iff_increment a (increment a r)).2 ⟨r, rfl⟩
    exact ⟨_, keep, ht, good⟩

/-! ## The four-recipient extracted certificate checks -/

open Aeneas Aeneas.Std Result readings

deriving instance DecidableEq for readings.QuotaRecipient

instance : Fintype QuotaRecipient where
  elems := {.First, .Second, .Third, .Fourth}
  complete r := by cases r <;> simp

instance : Nonempty QuotaRecipient := ⟨.First⟩

def shareAt (q : QuotaAllocation) : QuotaRecipient → QuotaShare
  | .First => q.first
  | .Second => q.second
  | .Third => q.third
  | .Fourth => q.fourth

def weights (q : QuotaAllocation) (i : QuotaRecipient) : Nat := (shareAt q i).weight.val
def awards (q : QuotaAllocation) (i : QuotaRecipient) : Nat := (shareAt q i).awards.val

private instance (W H w a : Nat) : Decidable (ScaledFit W H w a) := by
  unfold ScaledFit; infer_instance

private instance (W H w a : Nat) : Decidable (BelowFloor W H w a) := by
  unfold BelowFloor; infer_instance

private instance (q : QuotaAllocation) (r : QuotaRecipient) :
    Decidable (Short (weights q) (awards q) r) := by unfold Short; infer_instance

def ValidAwards (q : QuotaAllocation) (a : QuotaRecipient → Nat) : Prop :=
  ∀ i, 0 < weights q i ∧ ScaledFit (total (weights q)) (total a) (weights q i) (a i)

private instance (q : QuotaAllocation) (a : QuotaRecipient → Nat) : Decidable (ValidAwards q a) :=
  by unfold ValidAwards; infer_instance

private theorem validAwards_iff (q : QuotaAllocation) (a : QuotaRecipient → Nat) :
    ValidAwards q a ↔ (∀ i, 0 < weights q i) ∧ Fits (weights q) a :=
  ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨hp, hf⟩ i => ⟨hp i, hf i⟩⟩

theorem quota_share_exact (q : QuotaAllocation) (r : QuotaRecipient) :
    quota_share q r = ok (shareAt q r) := by cases r <;> rfl

theorem quota_same_recipient_exact (l r : QuotaRecipient) :
    quota_same_recipient l r = ok (decide (l = r)) := by cases l <;> cases r <;> rfl

private theorem fourForall (p : QuotaRecipient → Prop) :
    (∀ i, p i) ↔ p .First ∧ p .Second ∧ p .Third ∧ p .Fourth :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨h₁, h₂, h₃, h₄⟩ i => by cases i <;> assumption⟩

private theorem fourChecks (p : QuotaRecipient → Prop) [DecidablePred p] :
    (if p .First then
      (if p .Second then (if p .Third then ok (decide (p .Fourth)) else ok false) else ok false)
    else ok false) = ok (decide (∀ i, p i)) := by
  by_cases h₁ : p .First <;> by_cases h₂ : p .Second <;> by_cases h₃ : p .Third <;>
    simp [fourForall, h₁, h₂, h₃]

private theorem quota_u16_bound (a : U16) : a.val ≤ 65535 := by
  have h := a.hBounds
  change a.val < 65536 at h
  omega

private theorem quota_u32_bound (a : U32) : a.val ≤ 4294967295 := by
  have h := a.hBounds
  change a.val < 4294967296 at h
  omega

private theorem quota_add32 (x y : U32) (h : x.val + y.val ≤ 4294967295) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  WP.spec_imp_exists (U32.add_spec (by simpa [U32.max, U32.numBits] using h))

private theorem quota_add64 (x y : U64) (h : x.val + y.val ≤ 18446744073709551615) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  WP.spec_imp_exists (U64.add_spec (by simpa [U64.max, U64.numBits] using h))

private theorem quota_mul64 (x y : U64)
    (hx : x.val ≤ 4294967295) (hy : y.val ≤ 4294967295) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  WP.spec_imp_exists (U64.mul_spec ((Nat.mul_le_mul hx hy).trans (by norm_num [U64.max, U64.numBits])))

private theorem quota_add_four (a b c d : U16) :
    ∃ ab abc abcd : U32,
      UScalar.cast .U32 a + UScalar.cast .U32 b = ok ab ∧
      ab + UScalar.cast .U32 c = ok abc ∧
      abc + UScalar.cast .U32 d = ok abcd ∧
      abcd.val = a.val + b.val + c.val + d.val := by
  have ha := quota_u16_bound a
  have hb := quota_u16_bound b
  have hc := quota_u16_bound c
  have hd := quota_u16_bound d
  obtain ⟨ab, runAB, valAB⟩ := quota_add32 (UScalar.cast .U32 a) (UScalar.cast .U32 b) (by
    simp only [U16.cast_U32_val_eq]; omega)
  obtain ⟨abc, runABC, valABC⟩ := quota_add32 ab (UScalar.cast .U32 c) (by
    simp only [valAB, U16.cast_U32_val_eq]; omega)
  obtain ⟨abcd, runABCD, valABCD⟩ := quota_add32 abc (UScalar.cast .U32 d) (by
    simp only [valABC, valAB, U16.cast_U32_val_eq]; omega)
  exact ⟨ab, abc, abcd, runAB, runABC, runABCD, by
    simp only [valABCD, valABC, valAB, U16.cast_U32_val_eq]⟩

theorem quota_totals_exact (a : QuotaAllocation) (next : Bool) :
    ∃ t, quota_totals a next = ok t ∧
      t.weight.val = a.first.weight.val + a.second.weight.val + a.third.weight.val +
        a.fourth.weight.val ∧
      t.awards.val = a.first.awards.val + a.second.awards.val + a.third.awards.val +
        a.fourth.awards.val + next.toNat := by
  obtain ⟨w12, w123, w1234, runW12, runW123, runW1234, weights⟩ :=
    quota_add_four a.first.weight a.second.weight a.third.weight a.fourth.weight
  obtain ⟨a12, a123, a1234, runA12, runA123, runA1234, awards⟩ :=
    quota_add_four a.first.awards a.second.awards a.third.awards a.fourth.awards
  let inc : U32 := if next then 1#u32 else 0#u32
  have runInc : (if next then ok 1#u32 else ok 0#u32) = ok inc := by
    cases next <;> rfl
  have valInc : inc.val = next.toNat := by cases next <;> rfl
  have boundInc : next.toNat ≤ 1 := by cases next <;> decide
  have ha := quota_u16_bound a.first.awards
  have hb := quota_u16_bound a.second.awards
  have hc := quota_u16_bound a.third.awards
  have hd := quota_u16_bound a.fourth.awards
  obtain ⟨house, runHouse, valHouse⟩ := quota_add32 a1234 inc (by
    rw [awards, valInc]; omega)
  refine ⟨⟨w1234, house⟩, ?_, weights, ?_⟩
  · simp only [quota_totals, runInc, lift, bind_tc_ok, runW12, runW123, runW1234,
      runA12, runA123, runA1234, runHouse]
  · exact valHouse.trans (by rw [awards, valInc])

theorem quota_share_fits_exact (s : QuotaShare) (t : QuotaTotals) (receives : Bool) :
    quota_share_fits s t receives =
      ok (decide (0 < s.weight.val ∧
        ScaledFit t.weight.val t.awards.val s.weight.val (s.awards.val + receives.toNat))) := by
  unfold ScaledFit
  let inc : U64 := if receives then 1#u64 else 0#u64
  have runInc : (if receives then ok 1#u64 else ok 0#u64) = ok inc := by
    cases receives <;> rfl
  have valInc : inc.val = receives.toNat := by cases receives <;> rfl
  have boundInc : receives.toNat ≤ 1 := by cases receives <;> decide
  have hsAward := quota_u16_bound s.awards
  have hsWeight := quota_u16_bound s.weight
  have htAward := quota_u32_bound t.awards
  have htWeight := quota_u32_bound t.weight
  obtain ⟨award, runAward, valAward⟩ := quota_add64 (UScalar.cast .U64 s.awards) inc (by
    simp only [U16.cast_U64_val_eq, valInc]; omega)
  rw [U16.cast_U64_val_eq, valInc] at valAward
  obtain ⟨n, runN, valN⟩ := quota_mul64 (UScalar.cast .U64 t.awards) (UScalar.cast .U64 s.weight)
    (by rw [U32.cast_U64_val_eq]; exact htAward)
    (by rw [U16.cast_U64_val_eq]; omega)
  rw [U32.cast_U64_val_eq, U16.cast_U64_val_eq] at valN
  obtain ⟨nextAward, runNextAward, valNextAward⟩ := quota_add64 award 1#u64 (by
    change award.val + 1 ≤ _
    omega)
  change nextAward.val = award.val + 1 at valNextAward
  obtain ⟨lower, runLower, valLower⟩ := quota_mul64 nextAward (UScalar.cast .U64 t.weight)
    (by omega) (by rw [U32.cast_U64_val_eq]; exact htWeight)
  obtain ⟨upper, runUpper, valUpper⟩ := quota_mul64 award (UScalar.cast .U64 t.weight)
    (by omega) (by rw [U32.cast_U64_val_eq]; exact htWeight)
  have nBound : n.val ≤ 4294967295 * 65535 := by
    rw [valN]
    exact Nat.mul_le_mul htAward hsWeight
  obtain ⟨cap, runCap, valCap⟩ := quota_add64 n (UScalar.cast .U64 t.weight) (by
    rw [U32.cast_U64_val_eq]; omega)
  simp only [quota_share_fits, runInc, lift, bind_tc_ok, runAward, runN, runNextAward,
    runLower, runUpper, runCap, GT.gt, UScalar.lt_equiv, valLower, valUpper, valCap, valN,
    valNextAward, valAward, U32.cast_U64_val_eq]
  by_cases pos : 0 < s.weight.val <;> by_cases lo :
      t.awards.val * s.weight.val < (s.awards.val + receives.toNat + 1) * t.weight.val <;>
    simp [pos, lo]

theorem quota_short_exact (s : QuotaShare) (t : QuotaTotals) :
    quota_short s t =
      ok (decide (BelowFloor t.weight.val t.awards.val s.weight.val s.awards.val)) := by
  unfold BelowFloor
  have hsAward := quota_u16_bound s.awards
  have hsWeight := quota_u16_bound s.weight
  have htAward := quota_u32_bound t.awards
  have htWeight := quota_u32_bound t.weight
  obtain ⟨n, runN, valN⟩ := quota_mul64 (UScalar.cast .U64 t.awards) (UScalar.cast .U64 s.weight)
    (by rw [U32.cast_U64_val_eq]; exact htAward)
    (by rw [U16.cast_U64_val_eq]; omega)
  obtain ⟨nextAward, runNextAward, valNextAward⟩ :=
    quota_add64 (UScalar.cast .U64 s.awards) 1#u64 (by
      change (UScalar.cast .U64 s.awards).val + 1 ≤ _
      rw [U16.cast_U64_val_eq]
      omega)
  change nextAward.val = (UScalar.cast .U64 s.awards).val + 1 at valNextAward
  rw [U16.cast_U64_val_eq] at valNextAward
  obtain ⟨lower, runLower, valLower⟩ := quota_mul64 nextAward (UScalar.cast .U64 t.weight)
    (by omega) (by rw [U32.cast_U64_val_eq]; exact htWeight)
  simp only [quota_short, lift, bind_tc_ok, runN, runNextAward, runLower, GE.ge, UScalar.le_equiv,
    valLower, valN, valNextAward, U16.cast_U64_val_eq, U32.cast_U64_val_eq]
  exact congrArg ok (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]))

private theorem total_four (x : QuotaRecipient → Nat) :
    total x = x .First + x .Second + x .Third + x .Fourth := by
  change ({.First, .Second, .Third, .Fourth} : Finset QuotaRecipient).sum x = _
  simp [Nat.add_assoc]

private theorem model_totals (q : QuotaAllocation) (b : Bool) : ∃ t, quota_totals q b = ok t ∧
    t.weight.val = total (weights q) ∧ t.awards.val = total (awards q) + (if b then 1 else 0) := by
  obtain ⟨t, ht, hw, ha⟩ := quota_totals_exact q b
  refine ⟨t, ht, ?_, ?_⟩
  · simpa only [total_four, weights, shareAt] using hw
  · cases b <;> simpa [total_four, awards, shareAt] using ha

theorem quota_valid_exact (q : QuotaAllocation) :
    quota_valid q = ok (decide (ValidAwards q (awards q))) := by
  obtain ⟨t, ht, hw, ha⟩ := model_totals q false
  simp at ha
  let p (i : QuotaRecipient) := 0 < weights q i ∧
    ScaledFit (total (weights q)) (total (awards q)) (weights q i) (awards q i)
  have cell (i : QuotaRecipient) : quota_share_fits (shareAt q i) t false = ok (decide (p i)) := by
    rw [quota_share_fits_exact, hw, ha]
    simp [p, weights, awards]
  have ⟨c₁, c₂, c₃, c₄⟩ := (fourForall _).1 cell
  simp only [shareAt] at c₁ c₂ c₃ c₄
  simp only [quota_valid, ht, bind_tc_ok, c₁, c₂, c₃, c₄, decide_eq_true_eq]
  exact fourChecks p

theorem quota_increment_valid_exact (q : QuotaAllocation) (r : QuotaRecipient) :
    quota_increment_valid q r = ok (decide
      (ValidAwards q (awards q) ∧ ValidAwards q (increment (awards q) r))) := by
  by_cases old : ValidAwards q (awards q)
  · obtain ⟨t, ht, hw, ha⟩ := model_totals q true
    simp at ha
    let a := increment (awards q) r
    let p (i : QuotaRecipient) := 0 < weights q i ∧
      ScaledFit (total (weights q)) (total a) (weights q i) (a i)
    have cell (i : QuotaRecipient) : quota_share_fits (shareAt q i) t (decide (r = i)) =
        ok (decide (p i)) := by
      rw [quota_share_fits_exact, hw, ha]
      by_cases e : r = i
      · subst i
        simp [p, a, total_increment, increment, weights, awards]
      · simp [p, a, total_increment, increment, weights, awards, e, Ne.symm e]
    have ⟨c₁, c₂, c₃, c₄⟩ := (fourForall _).1 cell
    simp only [shareAt] at c₁ c₂ c₃ c₄
    simp only [quota_increment_valid, quota_valid_exact, bind_tc_ok, if_true, ht,
      quota_same_recipient_exact, c₁, c₂, c₃, c₄, decide_eq_true_eq, true_and, old]
    exact fourChecks p
  · simp [quota_increment_valid, quota_valid_exact, bind_tc_ok, old]

theorem quota_obstruction_valid_exact (q : QuotaAllocation) (l r : QuotaRecipient) :
    quota_obstruction_valid q l r = ok (decide (ValidAwards q (awards q) ∧ l ≠ r ∧
      Short (weights q) (awards q) l ∧ Short (weights q) (awards q) r)) := by
  by_cases old : ValidAwards q (awards q)
  · by_cases same : l = r
    · simp [quota_obstruction_valid, quota_valid_exact, quota_same_recipient_exact,
        bind_tc_ok, old, same]
    · obtain ⟨t, ht, hw, ha⟩ := model_totals q true
      simp at ha
      have shortage (i : QuotaRecipient) : quota_short (shareAt q i) t =
          ok (decide (Short (weights q) (awards q) i)) := by
        rw [quota_short_exact, hw, ha]
        rfl
      by_cases sl : Short (weights q) (awards q) l <;>
        simp [quota_obstruction_valid, quota_valid_exact, quota_same_recipient_exact,
          bind_tc_ok, quota_share_exact, ht, shortage, old, same, sl]
  · simp [quota_obstruction_valid, quota_valid_exact, bind_tc_ok, old]

/-- A certificate names exactly the single recipient of a quota-preserving
extension, allowing every representable input award count to be widened. -/
theorem extension_iff_accepted_increment (q : QuotaAllocation) (current : quota_valid q = ok true) :
    (∃ b, (∀ i, awards q i ≤ b i) ∧ total b = total (awards q) + 1 ∧ Fits (weights q) b) ↔
    ∃ r, quota_increment_valid q r = ok true := by
  have hv : ValidAwards q (awards q) := by simpa [quota_valid_exact] using current
  have ⟨hp, hfitNow⟩ := (validAwards_iff ..).1 hv
  rw [extension_iff_no_short_pair _ _ hp hfitNow, ← increment_exists_iff _ _ hp hfitNow]
  simp [quota_increment_valid_exact, hv, validAwards_iff, hp]

/-- For a valid snapshot, the two extracted certificate forms are mutually
exclusive and complete. An invalid snapshot is rejected by both checks. -/
theorem accepted_increment_iff_no_obstruction (q : QuotaAllocation)
    (current : quota_valid q = ok true) :
    (∃ r, quota_increment_valid q r = ok true) ↔
    ¬ ∃ l r, quota_obstruction_valid q l r = ok true := by
  have hv : ValidAwards q (awards q) := by simpa [quota_valid_exact] using current
  have ⟨hp, hfitNow⟩ := (validAwards_iff ..).1 hv
  rw [← extension_iff_accepted_increment _ current,
    extension_iff_no_short_pair _ _ hp hfitNow]
  simp [quota_obstruction_valid_exact, hv]

/-- info: 'Ethos.Verification.QuotaExtension.scaledFit_iff_floor_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms scaledFit_iff_floor_ceiling

/-- info: 'Ethos.Verification.QuotaExtension.belowFloor_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms belowFloor_iff

/-- info: 'Ethos.Verification.QuotaExtension.total_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms total_increment

/-- info: 'Ethos.Verification.QuotaExtension.one_more_iff_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_more_iff_increment

/-- info: 'Ethos.Verification.QuotaExtension.increment_fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms increment_fits_iff

/-- info: 'Ethos.Verification.QuotaExtension.increment_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms increment_exists_iff

/-- info: 'Ethos.Verification.QuotaExtension.extension_iff_no_short_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extension_iff_no_short_pair

/-- info: 'Ethos.Verification.QuotaExtension.quota_share_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms quota_share_exact

/-- info: 'Ethos.Verification.QuotaExtension.quota_same_recipient_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms quota_same_recipient_exact

/-- info: 'Ethos.Verification.QuotaExtension.quota_totals_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quota_totals_exact

/-- info: 'Ethos.Verification.QuotaExtension.quota_share_fits_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quota_share_fits_exact

/-- info: 'Ethos.Verification.QuotaExtension.quota_short_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quota_short_exact

/-- info: 'Ethos.Verification.QuotaExtension.quota_valid_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quota_valid_exact

/-- info: 'Ethos.Verification.QuotaExtension.quota_increment_valid_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quota_increment_valid_exact

/-- info: 'Ethos.Verification.QuotaExtension.quota_obstruction_valid_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quota_obstruction_valid_exact

/-- info: 'Ethos.Verification.QuotaExtension.extension_iff_accepted_increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms extension_iff_accepted_increment

/-- info: 'Ethos.Verification.QuotaExtension.accepted_increment_iff_no_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms accepted_increment_iff_no_obstruction

end Ethos.Verification.QuotaExtension
