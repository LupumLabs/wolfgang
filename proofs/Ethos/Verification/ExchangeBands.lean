import Readings.Funs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

/-!
The Ethics qualifies the commensurability of unlike goods by need (Ε.5 1133b18-21)
and compares the house and the bed through a common monetary unit (Ε.5 1133b20-25).
The supplied bands concern goods under one convention and at one time.
The middle good is measured in first-good units, which fixes the first at one.
-/

namespace Ethos.Verification.ExchangeBands

structure Band where
  lower : ℚ
  upper : ℚ

def Band.Valid (band : Band) : Prop :=
  0 < band.lower ∧ band.lower ≤ band.upper

def Band.Admits (band : Band) (ratio : ℚ) : Prop :=
  band.lower ≤ ratio ∧ ratio ≤ band.upper

def Band.via (first second : Band) : Band :=
  ⟨first.lower * second.lower, first.upper * second.upper⟩

def Band.intersect (first second : Band) : Band :=
  ⟨max first.lower second.lower, min first.upper second.upper⟩

def admitsDirect (direct : Option Band) (ratio : ℚ) : Prop :=
  match direct with
  | none => True
  | some band => band.Admits ratio

/-- A first-good unit and the proposed last-good ratio leave one middle value to find. -/
def Attainable (first second : Band) (direct : Option Band) (ratio : ℚ) : Prop :=
  ∃ middle : ℚ, 0 < middle ∧ first.Admits middle ∧ second.Admits (ratio / middle) ∧
    admitsDirect direct ratio

theorem via_valid {first second : Band} (hf : first.Valid) (hs : second.Valid) :
    (first.via second).Valid :=
  ⟨mul_pos hf.1 hs.1, mul_le_mul hf.2 hs.2 hs.1.le (hf.1.le.trans hf.2)⟩

/-- The lower and upper products are both attained and every rational ratio between them is attained. -/
theorem via_exact {first second : Band} (hf : first.Valid) (hs : second.Valid) (ratio : ℚ) :
    (∃ middle : ℚ, 0 < middle ∧ first.Admits middle ∧ second.Admits (ratio / middle)) ↔
      (first.via second).Admits ratio := by
  constructor
  · rintro ⟨middle, hm, ⟨hfl, hfu⟩, ⟨hsl, hsu⟩⟩
    exact ⟨calc
      first.lower * second.lower ≤ middle * second.lower :=
        mul_le_mul_of_nonneg_right hfl hs.1.le
      _ = second.lower * middle := mul_comm _ _
      _ ≤ ratio := (le_div_iff₀ hm).mp hsl,
      calc
      ratio ≤ second.upper * middle := (div_le_iff₀ hm).mp hsu
      _ = middle * second.upper := mul_comm _ _
      _ ≤ first.upper * second.upper := mul_le_mul_of_nonneg_right hfu (hs.1.le.trans hs.2)⟩
  · rintro ⟨hl, hu⟩
    have hsu : 0 < second.upper := hs.1.trans_le hs.2
    have hr : 0 < ratio := (mul_pos hf.1 hs.1).trans_le hl
    let middle := max first.lower (ratio / second.upper)
    have hm : 0 < middle := hf.1.trans_le (le_max_left ..)
    have hmid : middle ≤ ratio / second.lower :=
      max_le ((le_div_iff₀ hs.1).mpr hl) (div_le_div_of_nonneg_left hr.le hs.1 hs.2)
    exact ⟨middle, hm,
      ⟨le_max_left .., max_le hf.2 ((div_le_iff₀ hsu).mpr hu)⟩,
      ⟨(le_div_iff₀ hm).mpr (by simpa [mul_comm] using (le_div_iff₀ hs.1).mp hmid),
       (div_le_iff₀ hm).mpr (by
        simpa [mul_comm] using (div_le_iff₀ hsu).mp
          (le_max_right first.lower (ratio / second.upper)))⟩⟩

def projected (first second : Band) (direct : Option Band) : Band :=
  match direct with
  | none => first.via second
  | some band => (first.via second).intersect band

/-- A third quote adds its own bounds to the exact range obtained through the middle good. -/
theorem projection_exact {first second : Band} (hf : first.Valid) (hs : second.Valid)
    (direct : Option Band) (ratio : ℚ) :
    Attainable first second direct ratio ↔ (projected first second direct).Admits ratio := by
  have h : Attainable first second direct ratio ↔
      (first.via second).Admits ratio ∧ admitsDirect direct ratio := by
    constructor
    · rintro ⟨middle, hm, hfirst, hsecond, hdirect⟩
      exact ⟨(via_exact hf hs ratio).mp ⟨middle, hm, hfirst, hsecond⟩, hdirect⟩
    · rintro ⟨hpath, hdirect⟩
      obtain ⟨middle, hm, hfirst, hsecond⟩ := (via_exact hf hs ratio).mpr hpath
      exact ⟨middle, hm, hfirst, hsecond, hdirect⟩
  rw [h]
  cases direct with
  | none => simp [projected, admitsDirect]
  | some band =>
    simp only [projected, admitsDirect, Band.intersect, Band.Admits, max_le_iff, le_min_iff]
    exact ⟨fun ⟨⟨fl, fu⟩, dl, du⟩ => ⟨⟨fl, dl⟩, fu, du⟩,
      fun ⟨⟨fl, dl⟩, fu, du⟩ => ⟨⟨fl, fu⟩, dl, du⟩⟩

/-- The two ways positive bands can be disjoint provide the complete compatibility test. -/
theorem compatible_iff {first second direct : Band}
    (hf : first.Valid) (hs : second.Valid) (hd : direct.Valid) :
    (∃ ratio, Attainable first second (some direct) ratio) ↔
      (first.via second).lower ≤ direct.upper ∧ direct.lower ≤ (first.via second).upper := by
  simp only [projection_exact hf hs (some direct), projected, Band.intersect, Band.Admits]
  have hp := via_valid hf hs
  constructor
  · rintro ⟨r, hl, hu⟩
    exact ⟨((le_max_left ..).trans hl).trans (hu.trans (min_le_right ..)),
      ((le_max_right ..).trans hl).trans (hu.trans (min_le_left ..))⟩
  · rintro ⟨hl, hu⟩
    exact ⟨_, le_rfl, le_min (max_le hp.2 hu) (max_le hl hd.2)⟩


open Aeneas Aeneas.Std Aeneas.Std.core.convert.num Result readings

private theorem u16_value_bound (x : U16) : x.val ≤ 65535 := by
  have h := x.hBounds
  change x.val < 65536 at h
  omega

private theorem u8_value_bound (x : U8) : x.val ≤ 255 := by
  have h := x.hBounds
  change x.val < 256 at h
  omega

private theorem cross_fits (a b : U16) : a.val * b.val < 2^32 :=
  (Nat.mul_le_mul (u16_value_bound a) (u16_value_bound b)).trans_lt (by decide)

private theorem scaled_cross (a b : U16) :
    FromU32U16.from a * FromU32U16.from b =
      ok (UScalar.ofNatCore (a.val * b.val) (ty := .U32) (cross_fits a b)) := by
  have bound : (FromU32U16.from a).val * (FromU32U16.from b).val ≤ U32.max := by
    simp only [FromU32U16.from_val_eq, U32.max, U32.numBits]
    exact Nat.le_pred_of_lt (cross_fits a b)
  obtain ⟨value, run, actual⟩ := WP.spec_imp_exists (U32.mul_spec bound)
  refine run.trans (congrArg ok (UScalar.eq_of_val_eq ?_))
  simpa only [UScalar.ofNatCore_val_eq, FromU32U16.from_val_eq] using actual

/-- Every cross product of the stored endpoints fits in the extracted arithmetic. -/
theorem ratio_comparison (left right : ExchangeRatio) :
    exchange_ratio_le left right = ok (decide
      (left.numerator.val * right.denominator.val ≤ right.numerator.val * left.denominator.val)) := by
  simp only [exchange_ratio_le, lift, bind_tc_ok, scaled_cross, UScalar.le_equiv,
    UScalar.ofNatCore_val_eq]

def ratioValue (r : ExchangeRatio) : ℚ :=
  r.numerator.val / (r.denominator.val : ℚ)

def rangeBand (range : ExchangeRange) : Band :=
  ⟨ratioValue range.lower, ratioValue range.upper⟩

private theorem ratio_le_iff (a b : ExchangeRatio) (ha : 0 < a.denominator.val)
    (hb : 0 < b.denominator.val) :
    ratioValue a ≤ ratioValue b ↔
      a.numerator.val * b.denominator.val ≤ b.numerator.val * a.denominator.val := by
  have hqa : (0 : ℚ) < a.denominator.val := by exact_mod_cast ha
  have hqb : (0 : ℚ) < b.denominator.val := by exact_mod_cast hb
  rw [ratioValue, ratioValue, div_le_div_iff₀ hqa hqb, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]

private theorem compares (a b : ExchangeRatio) (ha : 0 < a.denominator.val)
    (hb : 0 < b.denominator.val) :
    exchange_ratio_le a b = ok (decide (ratioValue a ≤ ratioValue b)) := by
  simp only [ratio_comparison, ratio_le_iff a b ha hb]

def widenedQuote (q : ExchangeQuote) : ExchangeRange :=
  ⟨⟨FromU16U8.from q.lower_num, FromU16U8.from q.lower_den⟩,
   ⟨FromU16U8.from q.upper_num, FromU16U8.from q.upper_den⟩⟩

def QuoteValid (q : ExchangeQuote) : Prop :=
  q.lower_num ≠ 0#u8 ∧ q.lower_den ≠ 0#u8 ∧ q.upper_num ≠ 0#u8 ∧ q.upper_den ≠ 0#u8 ∧
    q.lower_num.val * q.upper_den.val ≤ q.upper_num.val * q.lower_den.val

private instance (q : ExchangeQuote) : Decidable (QuoteValid q) := by
  unfold QuoteValid
  infer_instance

/-- Quote validation rejects exactly zero fields and reversed endpoints. -/
theorem quote_readback (q : ExchangeQuote) :
    read_exchange_quote q = ok (if QuoteValid q then some (widenedQuote q) else none) := by
  by_cases a : q.lower_num = 0#u8
  · simp [read_exchange_quote, a, QuoteValid]
  by_cases b : q.lower_den = 0#u8
  · simp [read_exchange_quote, a, b, QuoteValid]
  by_cases c : q.upper_num = 0#u8
  · simp [read_exchange_quote, a, b, c, QuoteValid]
  by_cases d : q.upper_den = 0#u8
  · simp [read_exchange_quote, a, b, c, d, QuoteValid]
  by_cases ordered : q.lower_num.val * q.upper_den.val ≤ q.upper_num.val * q.lower_den.val <;>
    simp [read_exchange_quote, a, b, c, d, QuoteValid, ratio_comparison, ordered,
      FromU16U8.from_val_eq, widenedQuote, lift, bind_tc_ok]

private theorem u8_positive {x : U8} (h : x ≠ 0#u8) : 0 < x.val :=
  Nat.pos_of_ne_zero (fun zero => h (UScalar.eq_of_val_eq zero))

private def DenominatorsPositive (range : ExchangeRange) : Prop :=
  0 < range.lower.denominator.val ∧ 0 < range.upper.denominator.val

private theorem quote_denominators (q : ExchangeQuote) (hq : QuoteValid q) :
    DenominatorsPositive (widenedQuote q) :=
  ⟨by simpa only [widenedQuote, FromU16U8.from_val_eq] using u8_positive hq.2.1,
   by simpa only [widenedQuote, FromU16U8.from_val_eq] using u8_positive hq.2.2.2.1⟩

private theorem quote_band (q : ExchangeQuote) (hq : QuoteValid q) :
    (rangeBand (widenedQuote q)).Valid := by
  have hl : (0 : ℚ) < (widenedQuote q).lower.numerator.val := by
    rw [show (widenedQuote q).lower.numerator.val = q.lower_num.val from FromU16U8.from_val_eq _]
    exact_mod_cast u8_positive hq.1
  have hd := quote_denominators q hq
  have hd' : (0 : ℚ) < (widenedQuote q).lower.denominator.val := by exact_mod_cast hd.1
  exact ⟨div_pos hl hd', (ratio_le_iff _ _ hd.1 hd.2).mpr
    (by simpa only [widenedQuote, FromU16U8.from_val_eq] using hq.2.2.2.2)⟩

private theorem byte_product_fits (a b : U8) : a.val * b.val < 2^16 :=
  (Nat.mul_le_mul (u8_value_bound a) (u8_value_bound b)).trans_lt (by decide)

private def byte_product (a b : U8) : U16 :=
  UScalar.ofNatCore (a.val * b.val) (byte_product_fits a b)

private theorem widened_product (a b : U8) :
    FromU16U8.from a * FromU16U8.from b = ok (byte_product a b) := by
  have bound : (FromU16U8.from a).val * (FromU16U8.from b).val ≤ U16.max := by
    simp only [FromU16U8.from_val_eq, U16.max, U16.numBits]
    exact Nat.le_pred_of_lt (byte_product_fits a b)
  obtain ⟨value, run, actual⟩ := WP.spec_imp_exists (U16.mul_spec bound)
  refine run.trans (congrArg ok (UScalar.eq_of_val_eq ?_))
  simpa only [byte_product, UScalar.ofNatCore_val_eq, FromU16U8.from_val_eq] using actual

private def pathRange (a b : ExchangeQuote) : ExchangeRange :=
  ⟨⟨byte_product a.lower_num b.lower_num, byte_product a.lower_den b.lower_den⟩,
   ⟨byte_product a.upper_num b.upper_num, byte_product a.upper_den b.upper_den⟩⟩

private theorem path_denominators (a b : ExchangeQuote) (ha : QuoteValid a) (hb : QuoteValid b) :
    DenominatorsPositive (pathRange a b) :=
  ⟨Nat.mul_pos (u8_positive ha.2.1) (u8_positive hb.2.1),
   Nat.mul_pos (u8_positive ha.2.2.2.1) (u8_positive hb.2.2.2.1)⟩

private theorem path_band (a b : ExchangeQuote) :
    rangeBand (pathRange a b) = (rangeBand (widenedQuote a)).via (rangeBand (widenedQuote b)) := by
  simp only [rangeBand, pathRange, Band.via, ratioValue, byte_product, UScalar.ofNatCore_val_eq,
    Nat.cast_mul, widenedQuote, FromU16U8.from_val_eq, div_mul_div_comm]

def AssessmentFor (path : Band) (direct : Option Band) : ExchangeAssessment → Prop
  | .Invalid _ => False
  | .DirectBelowPath => ∃ band, direct = some band ∧ band.upper < path.lower
  | .DirectAbovePath => ∃ band, direct = some band ∧ path.upper < band.lower
  | .Attainable range => (rangeBand range).Valid ∧
    rangeBand range = (match direct with
      | none => path
      | some band => path.intersect band)

private theorem intersect_exact (path direct : ExchangeRange)
    (pathD : DenominatorsPositive path) (directD : DenominatorsPositive direct)
    (pathV : (rangeBand path).Valid) (directV : (rangeBand direct).Valid) :
    ∃ result, intersect_exchange_ranges path direct = ok result ∧
      AssessmentFor (rangeBand path) (some (rangeBand direct)) result := by
  have compare₁ := compares path.lower direct.upper pathD.1 directD.2
  have compare₂ := compares direct.lower path.upper directD.1 pathD.2
  have compare₃ := compares path.lower direct.lower pathD.1 directD.1
  have compare₄ := compares direct.upper path.upper directD.2 pathD.2
  by_cases first : ratioValue path.lower ≤ ratioValue direct.upper
  · by_cases second : ratioValue direct.lower ≤ ratioValue path.upper
    · let lower :=
        if ratioValue path.lower ≤ ratioValue direct.lower then direct.lower else path.lower
      let upper :=
        if ratioValue direct.upper ≤ ratioValue path.upper then direct.upper else path.upper
      let both : ExchangeRange := ⟨lower, upper⟩
      have choseLower : ratioValue lower = max (rangeBand path).lower (rangeBand direct).lower := by
        dsimp [lower, rangeBand]
        split
        · exact (max_eq_right (by assumption)).symm
        · exact (max_eq_left (le_of_not_ge (by assumption))).symm
      have choseUpper : ratioValue upper = min (rangeBand path).upper (rangeBand direct).upper := by
        dsimp [upper, rangeBand]
        split
        · exact (min_eq_right (by assumption)).symm
        · exact (min_eq_left (le_of_not_ge (by assumption))).symm
      have published : rangeBand both = (rangeBand path).intersect (rangeBand direct) := by
        change Band.mk (ratioValue lower) (ratioValue upper) = _
        rw [choseLower, choseUpper, Band.intersect]
      refine ⟨.Attainable both, ?_, ?_⟩
      · by_cases l : ratioValue path.lower ≤ ratioValue direct.lower <;>
          by_cases u : ratioValue direct.upper ≤ ratioValue path.upper <;>
          simp [intersect_exchange_ranges, compare₁, compare₂, compare₃, compare₄, first, second,
            l, u, both, lower, upper]
      · refine ⟨?_, published⟩
        rw [published]
        exact ⟨pathV.1.trans_le (le_max_left ..),
          le_min (max_le pathV.2 second) (max_le first directV.2)⟩
    · refine ⟨.DirectAbovePath, ?_, _, rfl, lt_of_not_ge second⟩
      simp [intersect_exchange_ranges, compare₁, compare₂, first, second]
  · refine ⟨.DirectBelowPath, ?_, _, rfl, lt_of_not_ge first⟩
    simp [intersect_exchange_ranges, compare₁, first]

theorem invalid_first (first second : ExchangeQuote) (direct : Option ExchangeQuote)
    (bad : ¬QuoteValid first) :
    assess_exchange first second direct = ok (.Invalid .FirstSecond) := by
  simp [assess_exchange, quote_readback, bad]

theorem invalid_second (first second : ExchangeQuote) (direct : Option ExchangeQuote)
    (good : QuoteValid first) (bad : ¬QuoteValid second) :
    assess_exchange first second direct = ok (.Invalid .SecondThird) := by
  simp [assess_exchange, quote_readback, good, bad]

theorem invalid_direct (first second direct : ExchangeQuote)
    (hf : QuoteValid first) (hs : QuoteValid second) (bad : ¬QuoteValid direct) :
    assess_exchange first second (some direct) = ok (.Invalid .FirstThird) := by
  simp [assess_exchange, quote_readback, hf, hs, bad, widenedQuote, widened_product]

/-- The extracted classification covers the two directions of a gap or returns
the exact intersection, with widened products that cannot overflow. -/
theorem assessment_exact (first second : ExchangeQuote) (direct : Option ExchangeQuote)
    (hf : QuoteValid first) (hs : QuoteValid second)
    (hd : ∀ q, direct = some q → QuoteValid q) :
    ∃ result, assess_exchange first second direct = ok result ∧
      AssessmentFor ((rangeBand (widenedQuote first)).via (rangeBand (widenedQuote second)))
        (direct.map (rangeBand ∘ widenedQuote)) result := by
  have pathV : (rangeBand (pathRange first second)).Valid := by
    rw [path_band]
    exact via_valid (quote_band first hf) (quote_band second hs)
  cases direct with
  | none =>
    refine ⟨.Attainable (pathRange first second), ?_, pathV, path_band ..⟩
    simp [assess_exchange, quote_readback, hf, hs, widenedQuote, widened_product, pathRange]
  | some q =>
    have good := hd q rfl
    obtain ⟨result, run, correct⟩ :=
      intersect_exact (pathRange first second) (widenedQuote q)
        (path_denominators first second hf hs) (quote_denominators q good)
        pathV (quote_band q good)
    refine ⟨result, ?_, ?_⟩
    · simp only [assess_exchange, quote_readback, if_pos hf, if_pos hs, if_pos good, bind_tc_ok,
        widenedQuote, widened_product]
      exact run
    · simpa only [path_band, Option.map_some, Function.comp_apply] using correct

/-- Every value in a returned interval has a rational middle-value witness,
and every attainable value lies in that interval. -/
theorem returned_range_exact (first second : ExchangeQuote) (direct : Option ExchangeQuote)
    (hf : QuoteValid first) (hs : QuoteValid second)
    (hd : ∀ q, direct = some q → QuoteValid q)
    (range : ExchangeRange) (run : assess_exchange first second direct = ok (.Attainable range))
    (ratio : ℚ) :
    (rangeBand range).Admits ratio ↔
      Attainable (rangeBand (widenedQuote first)) (rangeBand (widenedQuote second))
        (direct.map (rangeBand ∘ widenedQuote)) ratio := by
  obtain ⟨result, eval, correct⟩ := assessment_exact first second direct hf hs hd
  have eq := Result.ok.inj (eval.symm.trans run)
  subst result
  rw [correct.2]
  exact (projection_exact (quote_band first hf) (quote_band second hs) _ _).symm


set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.via_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms via_valid

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.via_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms via_exact

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.projection_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms projection_exact

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.compatible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_iff

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.ratio_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ratio_comparison

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.quote_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quote_readback

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.invalid_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms invalid_first

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.invalid_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms invalid_second

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.invalid_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms invalid_direct

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.assessment_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assessment_exact

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeBands.returned_range_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_range_exact

end Ethos.Verification.ExchangeBands
