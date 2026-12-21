import Observer.Funs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Aeneas Aeneas.Std Result

/-!
# The exact observer of a hidden habituated state (RQ21 §4.1, §5.1, §5.6)

The private `observer` test target restates the production recurrence
`ἓν_ἔργον` over exact rationals: a `Ratio` is a pair of `i128`, every
operation checked, every result reduced by a Euclidean `gcd` whose exactness is
checked at run time, so the proofs never rely on the `gcd` itself. The
theorems are about the extracted bodies, against a model over `ℚ`:

* `step_exact`, `fold_exact`: the rational step and fold, when they return,
  are the recurrence over `ℚ` (`stepQ`, `foldQ`);
* `replay_exact`, `compatible_exact`, `estimate_exact` (O1): replay is the
  model replay; a candidate is marked exactly when its replay reproduces the
  recorded outcomes; the current estimate is the image of the marked
  candidates; `compatible_antitone`: a longer record marks a subset;
* `j3_witness`: the one-act noninterference failure;
* `common_rate_contraction` (D0): under a common rate schedule and common
  targets the lean gap is the initial gap times ∏(1 − r_j);
* `d1_cycle_closed`, `d1_gap` (D1): both starts return to themselves after the
  two-act word, for every number of cycles, 1600/8217 apart in lean and 1 in
  firmness;
* `d2_cycle_closed`, `d2_suffix_gap`, `d2_no_deadline` (D2): A, B and L
  return to themselves after the five-act word; after any m cycles and the
  six-act suffix both finals are compatible and more than 4/5 apart, so no
  estimate is within 2/5 of both; the proof iterates the closed cycle;
* `d1_fold_closed`, `d2_fold_closed`: the closures through the extracted fold
  of the extracted data.
* `fold_firmness`, `fold_lean_bound`, `fold_lean_strict` (RQ28): along any
  word firmness never falls and never exceeds 1, the lean stays in [−1, 1],
  and strictly inside when every rate is below 1 (`defaults_lean_strict`);
* `mean_success_step`, `pulled_success` (RQ28): a mean aim with the contrary
  pull from an extreme projection realizes the mean, is unlike, and at unlike
  weight 0 contracts the lean by (1 − r) with firmness unchanged;
* `pulled_from_extreme`, `pulled_at_floor` (RQ28): at the defaults three such
  successes bring the full extreme inside the dead zone at firmness 0, and 46
  at firmness 1, where the rate is the floor 1/50 (`mean_run_firm`).
* `residual_spec`, `residual_bound` (RQ33): the residual count K, a bounded
  search over n = 0 to 46, finds its witness on the whole domain, so K ≤ 46
  along any word;
* `countdown`, `cure_run`, `cure_replay` (RQ33, Theorem C1): a pulled success
  from K = n + 1 leaves K = n, keeps the side while n > 0 and enters the mean at
  n = 0; an uninterrupted run of K of them cures in exactly K acts;
  `hidden_gap_cycle`: one hidden like act per gap voids the run, on the
  firmness-one face; `nonprogress_witness` (RQ38, R14) is its counterpart
  reachable from zero below firmness one;
* `disturbed_envelope`, `imposed_outside` (RQ33): every admitted act's next
  projection is a Disturbed successor of its realized position, and an imposed
  excess at (−1, 1) is not; `zero_count_not_assimilation`,
  `unit_count_not_frozen`: neither phase law is K;
* `one_step_sound`, `c1_table_agrees` (RQ33, Theorem S1): the 93-state plant C₁
  covers every weight-one step of the domain, and its full-act column is the
  shipped table.
* `rank_abstraction_sound`, `production_one_step_sound`, `production_fold_sound`,
  `correction_word_singleton`, `production_correction_run` (RQ35): for any map
  and any rank satisfying the row hypotheses `RankPlant`, the abstraction by the
  rank is sound into C₁ and the correction fold is the singleton countdown;
  `residual_rank_plant`, `residual_abstraction`: K is an instance;
  `early_entry_trace`, `late_entry_trace`: K along the report's two
  discrepancy traces.
* `compatible_set_exact` (RQ24, Theorem CS): an `Event` is `Published` or
  `Unpublished`, the record is `eraseQ`, the published subsequence; a pair is in
  `compatibleQ` exactly when it ends an admitted history that keeps at most `k`
  hidden acts in each gap and erases to the record; `observe_record_exact` is
  the same for the extracted `observe_record`, `compatible_public` and
  `public_set_is_replay` the fully public case, which is O1;
* `disclosure_pre_act`, `r0_unpulled`, `r0_pulled`, `r1_unpulled_preserves`,
  `r2_pulled_enclosure`, `r2_both_reachable` (R0, R1, R2): a disclosure is the
  pre-act projection; the unpulled mean act keeps it after the act, the pulled
  success does not;
* `g1_one_gap`, `g1_bound`, `g1_sharp` (G1): one hidden act from a known pair
  widens the post-observation lean by at most 2r(1 − r) ≤ 0.4488, attained;
* `a1_excess`, `a1_deficiency`, `a1_two_hidden` (A1): an unpulled mean
  disclosure of an extreme survives one hidden act by more than 47/12500, and
  two hidden acts defeat it;
* `failure_a`, `failure_b`, `failure_c`, `accumulation`: the fixed adviser
  (`adviseP`, `advise_exact`) fails on complete records twice and after one
  hidden act once; eight public acts leave leans 0.8135 apart.
* `live_set_exact`, `gapped_live_prefix` (RQ38, R1 at the live boundary): the
  live estimate `liveSetQ`, the boundary set widened once, is exactly the set of
  endpoints of the prefix-closed `GappedLive k` histories producing the record,
  conditional on that language; `live_estimate_exact` for the extracted body;
* `belief_inclusion` (R11): the abstraction of the exact set, boundary and live,
  lies in C₁'s belief under the same gap language; an inclusion only;
* `r12_robust_pull` (R12), `advise_current_exact`, `advise_current_sound`: a
  record-based pull realizes the mean on every candidate of a nonempty set
  exactly when its projection is a singleton, then only the contrary pull; the
  extracted adviser certifies only then and keeps abstention, an empty estimate
  and a resource cap apart; `a1_live_certificate` (R13): under the cap of one a
  fresh unpulled extreme disclosure holds on the whole live estimate;
* `nonprogress_witness` (R14): an infinite legal execution from zero, one hidden
  like act between successive public corrections, never entering the mean.
* the unrestricted envelope (RQ41) is the sibling module `ObserverEnvelope`: the
  effective event, the five-state projection table, the firmness floor, its
  soundness for every hidden word, its exactness at the defaults, and the live
  abstention.

The witnesses are evaluated by `decide +kernel` over `ℚ` (Lean core `Rat`);
the whole file checks in about a minute and a half. Every claim is about the rational
model, not the production f16 storage; the RQ35 theorems are parametric in the
production map and rank, and no floating-point semantics is modeled in Lean.
-/

namespace Ethos.Verification.Observer

open observer (Ratio Position Direction Weight Pair Act Curve Command Word Replay)

deriving instance DecidableEq for observer.Position, observer.Direction, observer.Weight

theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {v : β} :
    (m >>= k) = ok v ↔ ∃ x, m = ok x ∧ k x = ok v := by
  cases m <;> simp

/-! ## Values -/

/-- The rational a `Ratio` denotes; a zero denominator denotes 0 and is never
produced by the checked operations. -/
def val (q : Ratio) : ℚ := (q.num.val : ℚ) / (q.den.val : ℚ)

theorem mul_some {x y z : I128} (h : I128.checked_mul x y = some z) : z.val = x.val * y.val := by
  have s := I128.checked_mul_bv_spec x y
  simp only [I128.checked_mul] at h
  rw [h] at s; exact s.2.2.1

theorem add_some {x y z : I128} (h : I128.checked_add x y = some z) : z.val = x.val + y.val := by
  have s := I128.checked_add_bv_spec x y
  simp only [I128.checked_add] at h
  rw [h] at s; exact s.2.2.1

theorem sub_some {x y z : I128} (h : I128.checked_sub x y = some z) : z.val = x.val - y.val := by
  have s := I128.checked_sub_bv_spec x y
  simp only [I128.checked_sub] at h
  rw [h] at s; exact s.2.2.1

theorem normalize_val {num den : I128} {q : Ratio} (h : observer.normalize num den = ok (some q)) :
    0 < den.val ∧ val q = (num.val : ℚ) / den.val := by
  unfold observer.normalize at h
  split at h
  · simp at h
  rename_i positive
  obtain ⟨o, -, h⟩ := bind_eq_ok.mp h
  split at h
  · simp at h
  obtain ⟨c, -, h⟩ := bind_eq_ok.mp h
  split at h
  · simp at h
  simp only [lift, bind_tc_ok] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i n _ d _ n' hn
  split at h
  · simp at h
  rename_i en
  split at h
  · simp at h
  rename_i d' hd
  split at h
  · simp at h
  rename_i ed
  simp only [Result.ok.injEq, Option.some.injEq] at h
  subst h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at en ed
  have hn' := mul_some hn
  have hd' := mul_some hd
  rw [en] at hn'; rw [ed] at hd'
  have pos : 0 < den.val := by
    have := (IScalar.le_equiv den 0#i128).not.mp positive
    simpa using this
  refine ⟨pos, ?_⟩
  have c0 : (c.val : ℚ) ≠ 0 := by
    intro e
    have : c.val = 0 := by exact_mod_cast e
    rw [this, mul_zero] at hd'; omega
  simp only [val]
  rw [hn', hd']
  push_cast
  rw [mul_div_mul_right _ _ c0]

theorem den_ne {a b c : I128} (h : I128.checked_mul a b = some c) (pos : 0 < c.val) :
    (a.val : ℚ) ≠ 0 ∧ (b.val : ℚ) ≠ 0 := by
  have e := mul_some h
  constructor
  · intro z; have : a.val = 0 := by exact_mod_cast z
    rw [this, zero_mul] at e; omega
  · intro z; have : b.val = 0 := by exact_mod_cast z
    rw [this, mul_zero] at e; omega

theorem add_val {a b c : Ratio} (h : observer.add a b = ok (some c)) : val c = val a + val b := by
  unfold observer.add at h
  simp only [lift, bind_tc_ok] at h
  split at h; · simp at h
  rename_i x hx
  split at h; · simp at h
  rename_i y hy
  split at h; · simp at h
  rename_i n hn
  split at h; · simp at h
  rename_i d hd
  obtain ⟨pos, e⟩ := normalize_val h
  obtain ⟨da, db⟩ := den_ne hd pos
  rw [e, add_some hn, mul_some hx, mul_some hy, mul_some hd]
  simp only [val]; push_cast
  field_simp

theorem sub_val {a b c : Ratio} (h : observer.sub a b = ok (some c)) : val c = val a - val b := by
  unfold observer.sub at h
  simp only [lift, bind_tc_ok] at h
  split at h; · simp at h
  rename_i x hx
  split at h; · simp at h
  rename_i y hy
  split at h; · simp at h
  rename_i n hn
  split at h; · simp at h
  rename_i d hd
  obtain ⟨pos, e⟩ := normalize_val h
  obtain ⟨da, db⟩ := den_ne hd pos
  rw [e, sub_some hn, mul_some hx, mul_some hy, mul_some hd]
  simp only [val]; push_cast
  field_simp

theorem mul_val {a b c : Ratio} (h : observer.mul a b = ok (some c)) : val c = val a * val b := by
  unfold observer.mul at h
  simp only [lift, bind_tc_ok] at h
  split at h; · simp at h
  rename_i n hn
  split at h; · simp at h
  rename_i d hd
  obtain ⟨pos, e⟩ := normalize_val h
  obtain ⟨da, db⟩ := den_ne hd pos
  rw [e, mul_some hn, mul_some hd]
  simp only [val]; push_cast
  field_simp

theorem less_val {a b : Ratio} {t : Bool} (h : observer.less a b = ok (some t)) :
    t = decide (val a < val b) := by
  unfold observer.less at h
  simp only [lift, bind_tc_ok] at h
  split at h; · simp at h
  rename_i pa
  split at h; · simp at h
  rename_i pb
  split at h; · simp at h
  rename_i x hx
  split at h; · simp at h
  rename_i y hy
  simp only [Result.ok.injEq, Option.some.injEq] at h
  subst h
  have pa' : (0 : ℚ) < a.den.val := by
    have := (IScalar.le_equiv a.den 0#i128).not.mp pa; exact_mod_cast (by simpa using this)
  have pb' : (0 : ℚ) < b.den.val := by
    have := (IScalar.le_equiv b.den 0#i128).not.mp pb; exact_mod_cast (by simpa using this)
  apply Bool.eq_iff_iff.mpr
  simp only [val, decide_eq_true_eq, IScalar.lt_equiv, mul_some hx, mul_some hy]
  rw [div_lt_div_iff₀ pa' pb']
  constructor
  · intro l; exact_mod_cast l
  · intro l; exact_mod_cast l

theorem integer_eq (k : I128) : observer.integer k = ok ⟨k, 1#i128⟩ := rfl

theorem val_integer (k : I128) : val ⟨k, 1#i128⟩ = k.val := by simp [val]

theorem one_val : ((1#i128 : I128).val : ℚ) = 1 := by simp

/-! ## The model over ℚ (RQ21 §2.1) -/

def clampQ (x : ℚ) : ℚ := if x < 0 then 0 else if 1 < x then 1 else x

theorem clamp01_val {x y : Ratio} (h : observer.clamp01 x = ok (some y)) : val y = clampQ (val x) := by
  unfold observer.clamp01 at h
  simp only [integer_eq, bind_tc_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  rcases o with _ | b
  · simp at h
  have eb := less_val ho
  simp only [val_integer] at eb
  cases b
  · have n0 : ¬ val x < 0 := by simpa using eb.symm
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | c
    · simp at h
    have ec := less_val ho
    simp only [val_integer] at ec
    cases c
    · have : ¬ 1 < val x := by simpa using ec.symm
      simp only [Bool.false_eq_true, if_false, Result.ok.injEq, Option.some.injEq] at h
      subst h; simp [clampQ, n0, this]
    · have : 1 < val x := by simpa using ec.symm
      simp only [if_true, Result.ok.injEq, Option.some.injEq] at h
      subst h; simp [clampQ, n0, this, val_integer]
  · have : val x < 0 := by simpa using eb.symm
    simp only [if_true, Result.ok.injEq, Option.some.injEq] at h
    subst h; simp [clampQ, this, val_integer]

def projectQ (zone lean : ℚ) : Position :=
  if zone < lean then .Excess else if lean < -zone then .Deficiency else .Mean

theorem project_val {lean zone : Ratio} {p : Position}
    (h : observer.project lean zone = ok (some p)) : p = projectQ (val zone) (val lean) := by
  unfold observer.project at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  rcases o with _ | b
  · simp at h
  have eb := less_val ho
  cases b
  · have n0 : ¬ val zone < val lean := by simpa using eb.symm
    simp only [Bool.false_eq_true, if_false, integer_eq, bind_tc_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | z
    · simp at h
    have ez := sub_val ho
    rw [val_integer] at ez
    simp only at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | c
    · simp at h
    have ec := less_val ho
    rw [ez] at ec
    cases c
    · have : ¬ val lean < -val zone := by simpa using ec.symm
      simp only [Bool.false_eq_true, if_false, Result.ok.injEq, Option.some.injEq] at h
      subst h; simp [projectQ, n0, this]
    · have : val lean < -val zone := by simpa using ec.symm
      simp only [if_true, Result.ok.injEq, Option.some.injEq] at h
      subst h; simp [projectQ, n0, this]
  · have : val zone < val lean := by simpa using eb.symm
    simp only [if_true, Result.ok.injEq, Option.some.injEq] at h
    subst h; simp [projectQ, this]

/-! ## Leaves: the realization (§4.2) and the recurrence (§2.1) -/

def composeP : Position → Position → Position
  | .Mean, right => right
  | .Excess, .Deficiency => .Mean
  | .Excess, _ => .Excess
  | .Deficiency, .Excess => .Mean
  | .Deficiency, _ => .Deficiency

def pulledP : Option Direction → Position
  | none => .Mean
  | some .Lower => .Deficiency
  | some .Raise => .Excess

/-- y = sat(a + sat(ℓ + u)); a pull on an extreme aim is refused. -/
def realizeP (aim : Position) (pull : Option Direction) (lean : Position) : Option Position :=
  match aim, pull with
  | .Mean, _ => some (composeP .Mean (composeP lean (pulledP pull)))
  | _, none => some (composeP aim (composeP lean .Mean))
  | _, some _ => none

theorem realize_eq (aim : Position) (pull : Option Direction) (lean : Position) :
    observer.realize aim pull lean = ok (realizeP aim pull lean) := by
  cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;> cases lean <;> rfl

theorem same_position_eq (a b : Position) : observer.same_position a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

structure PairQ where
  lean : ℚ
  firmness : ℚ
deriving DecidableEq

structure CurveQ where
  base : ℚ
  floor : ℚ
  gain : ℚ
  unlike : ℚ
  primary : ℚ
  support : ℚ
  zone : ℚ

def valP (p : Pair) : PairQ := ⟨val p.lean, val p.firmness⟩

def valC (c : Curve) : CurveQ :=
  ⟨val c.base, val c.floor, val c.firmness_gain, val c.unlike, val c.primary, val c.support,
    val c.dead_zone⟩

def targetQ : Position → ℚ
  | .Deficiency => -1
  | .Mean => 0
  | .Excess => 1

def weightQ (c : CurveQ) : Weight → ℚ
  | .Leading => c.primary
  | .Support => c.support

/-- clamp(((β − φ)(1 − f) + φ)·w, 0, 1). -/
def rateQ (c : CurveQ) (f : ℚ) (w : Weight) : ℚ :=
  clampQ (((c.base - c.floor) * (1 - f) + c.floor) * weightQ c w)

/-- clamp(γ·w·(like ? 1 : ω), 0, 1). -/
def gainQ (c : CurveQ) (w : Weight) (like : Bool) : ℚ :=
  clampQ (c.gain * weightQ c w * (if like then 1 else c.unlike))

/-- The production recurrence `ἓν_ἔργον` over ℚ: likeness from the pre-act
projection, the rate from the pre-act firmness. -/
def stepQ (c : CurveQ) (p : PairQ) (a : Act) : PairQ :=
  let r := rateQ c p.firmness a.weight
  let g := gainQ c a.weight (decide (projectQ c.zone p.lean = a.realized))
  ⟨p.lean + r * (targetQ a.realized - p.lean), p.firmness + g * (1 - p.firmness)⟩

def foldQ (c : CurveQ) : PairQ → List Act → PairQ
  | p, [] => p
  | p, a :: rest => foldQ c (stepQ c p a) rest

theorem foldQ_append (c : CurveQ) (p : PairQ) (u v : List Act) :
    foldQ c p (u ++ v) = foldQ c (foldQ c p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a rest ih => exact ih _

theorem target_val (p : Position) : ∃ t, observer.target p = ok t ∧ val t = targetQ p := by
  cases p <;> exact ⟨_, rfl, by simp [val, targetQ]⟩

theorem weight_eq (c : Curve) (w : Weight) :
    ∃ v, observer.weight_value c w = ok v ∧ val v = weightQ (valC c) w := by
  cases w <;> exact ⟨_, rfl, rfl⟩

theorem rate_val {c : Curve} {f r : Ratio} {w : Weight}
    (h : observer.rate c f w = ok (some r)) : val r = rateQ (valC c) (val f) w := by
  unfold observer.rate at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  rcases o with _ | span; · simp at h
  simp only [integer_eq, bind_tc_ok] at h
  obtain ⟨o, ho1, h⟩ := bind_eq_ok.mp h
  rcases o with _ | residual; · simp at h
  simp only at h
  obtain ⟨o, ho2, h⟩ := bind_eq_ok.mp h
  rcases o with _ | scaled; · simp at h
  simp only at h
  obtain ⟨o, ho3, h⟩ := bind_eq_ok.mp h
  rcases o with _ | raw; · simp at h
  simp only at h
  obtain ⟨v, hv, ev⟩ := weight_eq c w
  rw [hv, bind_tc_ok] at h
  obtain ⟨o, ho4, h⟩ := bind_eq_ok.mp h
  rcases o with _ | scaled'; · simp at h
  simp only at h
  rw [clamp01_val h, mul_val ho4, add_val ho3, mul_val ho2, sub_val ho, sub_val ho1, ev,
    val_integer]
  rfl

theorem share_val (c : Curve) (like : Bool) :
    ∃ v, observer.share c like = ok v ∧ val v = if like then 1 else val c.unlike := by
  cases like
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, by simp [val]⟩

theorem gain_val {c : Curve} {g : Ratio} {w : Weight} {like : Bool}
    (h : observer.gain c w like = ok (some g)) : val g = gainQ (valC c) w like := by
  unfold observer.gain at h
  obtain ⟨v, hv, ev⟩ := weight_eq c w
  rw [hv, bind_tc_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  rcases o with _ | scaled; · simp at h
  simp only at h
  obtain ⟨u, hu, eu⟩ := share_val c like
  rw [hu, bind_tc_ok] at h
  obtain ⟨o, ho1, h⟩ := bind_eq_ok.mp h
  rcases o with _ | scaled'; · simp at h
  simp only at h
  rw [clamp01_val h, mul_val ho1, mul_val ho, ev, eu]
  rfl

theorem toward_val {v s g r : Ratio} (h : observer.toward v s g = ok (some r)) :
    val r = (1 - val s) * val v + val s * val g := by
  unfold observer.toward at h
  simp only [integer_eq, bind_tc_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  rcases o with _ | keep; · simp at h
  simp only at h
  obtain ⟨o, ho1, h⟩ := bind_eq_ok.mp h
  rcases o with _ | kept; · simp at h
  simp only at h
  obtain ⟨o, ho2, h⟩ := bind_eq_ok.mp h
  rcases o with _ | moved; · simp at h
  simp only at h
  rw [add_val h, mul_val ho1, mul_val ho2, sub_val ho, val_integer]
  simp

/-- The extracted step, when it returns, is the recurrence over ℚ. -/
theorem step_exact {c : Curve} {p q : Pair} {a : Act} (h : observer.step c p a = ok (some q)) :
    valP q = stepQ (valC c) (valP p) a := by
  unfold observer.step at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  rcases o with _ | r; · simp at h
  simp only at h
  obtain ⟨o, ho1, h⟩ := bind_eq_ok.mp h
  rcases o with _ | seen; · simp at h
  simp only [same_position_eq, bind_tc_ok] at h
  obtain ⟨o, ho2, h⟩ := bind_eq_ok.mp h
  rcases o with _ | g; · simp at h
  simp only at h
  obtain ⟨t, ht, et⟩ := target_val a.realized
  rw [ht, bind_tc_ok] at h
  obtain ⟨o, ho3, h⟩ := bind_eq_ok.mp h
  rcases o with _ | lean; · simp at h
  simp only [integer_eq, bind_tc_ok] at h
  obtain ⟨o, ho4, h⟩ := bind_eq_ok.mp h
  rcases o with _ | firmness; · simp at h
  simp only [Result.ok.injEq, Option.some.injEq] at h
  subst h
  have er := rate_val ho
  have eseen := project_val ho1
  subst eseen
  have eg : val g = gainQ (valC c) a.weight
      (decide (projectQ (valC c).zone (valP p).lean = a.realized)) := gain_val ho2
  have el := toward_val ho3
  have ef := toward_val ho4
  simp only [valP, stepQ, PairQ.mk.injEq]
  rw [el, ef, er, eg, et, val_integer, one_val]
  constructor
  · ring
  · rw [show ∀ x y : ℚ, (1 - x) * y + x * 1 = y + x * (1 - y) from fun x y => by ring]
    rfl

/-! ## Arrays and indices -/

theorem alen {α : Type} {n : Usize} (a : Array α n) : a.val.length = n.val := a.property

theorem index_cast {α : Type} {n : Usize} (a : Array α n) (x : U8) (h : x.val < a.val.length) :
    Array.index_usize a (UScalar.cast .Usize x) = ok (a.val[x.val]'h) := by
  simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem h]

theorem update_cast {α : Type} {n : Usize} (a : Array α n) (x : U8) (v : α)
    (h : x.val < a.val.length) :
    Array.update a (UScalar.cast .Usize x) v =
      ok ⟨a.val.set x.val v, by rw [List.length_set]; exact a.property⟩ := by
  simp [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem h]

theorem u8_ge (a b : U8) : a >= b ↔ b.val ≤ a.val := by simp [GE.ge, UScalar.le_equiv]

theorem u8_succ (x : U8) (h : x.val < 255) : ∃ y, x + 1#u8 = ok y ∧ y.val = x.val + 1 := by
  have sum := UScalar.add_equiv x 1#u8
  split at sum <;> simp_all
  omega

theorem drop_take_nil {α : Type} (l : List α) {k i : Nat} (h : min k l.length ≤ i) :
    (l.take k).drop i = [] := by
  apply List.drop_eq_nil_of_le; simpa using h

theorem drop_take_cons {α : Type} (l : List α) {k i : Nat} (hk : i < k) (hl : i < l.length) :
    (l.take k).drop i = l[i] :: (l.take k).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

/-! ## The fold (§2.1) -/

theorem fold_from_exact (c : Curve) (w : Word) :
    ∀ n (i : U8) (p q : Pair), i.val + n = 11 → observer.fold_from c p w i = ok (some q) →
      valP q = foldQ (valC c) (valP p) ((w.acts.val.take w.len.val).drop i.val) := by
  have hl : w.acts.val.length = 11 := alen w.acts
  intro n
  induction n with
  | zero =>
    intro i p q sum h
    rw [observer.fold_from] at h
    rw [drop_take_nil _ (by omega)]
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; rfl
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; rfl
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i p q sum h
    rw [observer.fold_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      rw [drop_take_nil _ (by omega)]; rfl
    rename_i go
    have hgo : i.val < w.len.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast w.acts i (by omega)] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | next; · simp at h
    simp only at h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [hj, bind_tc_ok] at h
    rw [drop_take_cons _ hgo (by omega), foldQ, ← step_exact ho, ih j next q (by omega) h, hv]

/-- The extracted fold, when it returns, is the recurrence folded over ℚ. -/
theorem fold_exact {c : Curve} {p q : Pair} {w : Word} (h : observer.fold c p w = ok (some q)) :
    valP q = foldQ (valC c) (valP p) (w.acts.val.take w.len.val) := by
  have := fold_from_exact c w 11 0#u8 p q (by simp) h
  simpa using this

/-! ## The exact observer by replay (O1, §4.1) -/

/-- Replay of a command word from one candidate initial pair, the candidate's
dimension leading every act: the realized positions and the final pair, or
`none` when a pull is refused. -/
def replayQ (c : CurveQ) : PairQ → List Command → Option (List Position × PairQ)
  | p, [] => some ([], p)
  | p, cmd :: rest =>
    match realizeP cmd.aim cmd.pull (projectQ c.zone p.lean) with
    | none => none
    | some y =>
      match replayQ c (stepQ c p ⟨cmd.aim, cmd.pull, y, .Leading⟩) rest with
      | none => none
      | some (ys, q) => some (y :: ys, q)

theorem take_set_self {α : Type} (l : List α) (i : Nat) (y : α) : (l.set i y).take i = l.take i := by
  rw [List.take_set, List.set_eq_of_length_le (by simp)]

theorem replay_from_exact (c : Curve) (cmds : Array Command 11#usize) (len : U8) :
    ∀ n (i : U8) (st : Pair) (outs : Array Position 11#usize) (run : Replay), i.val + n = 11 →
      observer.replay_from c st cmds len i outs = ok (some run) →
      replayQ (valC c) (valP st) ((cmds.val.take len.val).drop i.val) =
          some ((run.outcomes.val.take len.val).drop i.val, valP run.last) ∧
        run.outcomes.val.take i.val = outs.val.take i.val := by
  have hc : cmds.val.length = 11 := alen cmds
  intro n
  induction n with
  | zero =>
    intro i st outs run sum h
    have ho : outs.val.length = 11 := alen outs
    rw [observer.replay_from] at h
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      rw [drop_take_nil _ (by omega), drop_take_nil _ (by dsimp only; omega)]; exact ⟨rfl, rfl⟩
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      rw [drop_take_nil _ (by omega), drop_take_nil _ (by dsimp only; omega)]; exact ⟨rfl, rfl⟩
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i st outs run sum h
    have ho : outs.val.length = 11 := alen outs
    rw [observer.replay_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      rw [drop_take_nil _ (by omega), drop_take_nil _ (by dsimp only; omega)]; exact ⟨rfl, rfl⟩
    rename_i go
    have hgo : i.val < len.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast cmds i (by omega)] at h
    obtain ⟨o, hp, h⟩ := bind_eq_ok.mp h
    rcases o with _ | seen; · simp at h
    simp only [realize_eq, bind_tc_ok] at h
    cases hy : realizeP (cmds.val[i.val]'(by omega)).aim (cmds.val[i.val]'(by omega)).pull seen with
    | none => rw [hy] at h; simp at h
    | some y =>
      rw [hy] at h
      simp only at h
      obtain ⟨o, hs, h⟩ := bind_eq_ok.mp h
      rcases o with _ | next; · simp at h
      simp only [update_cast outs i y (by omega), bind_tc_ok] at h
      obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
      rw [hj, bind_tc_ok] at h
      obtain ⟨e1, e2⟩ := ih j next _ run (by omega) h
      rw [hv] at e1 e2
      have ro : run.outcomes.val.length = 11 := alen run.outcomes
      have hry : run.outcomes.val[i.val]? = some y := by
        have := congrArg (fun l => l[i.val]?) e2
        simp only [List.getElem?_take, show i.val < i.val + 1 by omega, if_true,
          List.getElem?_set_self (show i.val < outs.val.length by omega)] at this
        exact this
      have hry' : run.outcomes.val[i.val]'(by omega) = y := by
        rw [List.getElem?_eq_getElem (by omega)] at hry; simpa using hry
      refine ⟨?_, ?_⟩
      · rw [drop_take_cons _ hgo (by omega), drop_take_cons _ hgo (by omega), replayQ]
        have eseen := project_val hp
        subst eseen
        rw [show projectQ (valC c).zone (valP st).lean = projectQ (val c.dead_zone) (val st.lean)
          from rfl, hy]
        dsimp only
        rw [← step_exact hs, e1, hry']
      · have := congrArg (fun l => l.take i.val) e2
        simp only [List.take_take, show min i.val (i.val + 1) = i.val by omega] at this
        rw [this, take_set_self]

/-- O1: the extracted replay, when it returns, is the model replay of the
first `len` commands. -/
theorem replay_exact {c : Curve} {init : Pair} {cmds : Array Command 11#usize} {len : U8}
    {run : Replay} (h : observer.replay c init cmds len = ok (some run)) :
    replayQ (valC c) (valP init) (cmds.val.take len.val) =
      some (run.outcomes.val.take len.val, valP run.last) := by
  have := (replay_from_exact c cmds len 11 0#u8 init _ run (by simp) h).1
  simpa using this

theorem agrees_from_exact (produced recorded : Array Position 11#usize) (len : U8) :
    ∀ n (i : U8), i.val + n = 11 →
      observer.agrees produced recorded len i =
        ok (decide ((produced.val.take len.val).drop i.val = (recorded.val.take len.val).drop i.val)) := by
  have hp : produced.val.length = 11 := alen produced
  have hr : recorded.val.length = 11 := alen recorded
  intro n
  induction n with
  | zero =>
    intro i sum
    rw [observer.agrees, drop_take_nil _ (by omega), drop_take_nil (recorded.val) (by omega)]
    split
    · rfl
    split
    · rfl
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i sum
    rw [observer.agrees]
    split
    · rename_i stop
      have := (u8_ge _ _).mp stop
      rw [drop_take_nil _ (by omega), drop_take_nil (recorded.val) (by omega)]; rfl
    rename_i go
    have hgo : i.val < len.val := by have := mt (u8_ge _ _).mpr go; omega
    split
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast produced i (by omega), index_cast recorded i (by omega),
      same_position_eq]
    rw [drop_take_cons _ hgo (by omega), drop_take_cons (recorded.val) hgo (by omega)]
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    by_cases e : produced.val[i.val]'(by omega) = recorded.val[i.val]'(by omega)
    · simp only [e, decide_true, if_true, hj, bind_tc_ok, ih j (by omega), hv, List.cons.injEq,
        true_and]
    · simp [e]

theorem matches_exact {c : Curve} {cand : Pair} {cmds : Array Command 11#usize}
    {outs : Array Position 11#usize} {len : U8} {b : Bool}
    (h : observer.matches_history c cand cmds outs len = ok (some b)) :
    b = true ↔ ∃ last, replayQ (valC c) (valP cand) (cmds.val.take len.val) =
      some (outs.val.take len.val, last) := by
  unfold observer.matches_history at h
  obtain ⟨o, hr, h⟩ := bind_eq_ok.mp h
  rcases o with _ | run; · simp at h
  simp only [agrees_from_exact _ _ _ 11 0#u8 (by simp), bind_tc_ok, Result.ok.injEq,
    Option.some.injEq] at h
  subst h
  rw [replay_exact hr]
  simp

instance : Inhabited Pair := ⟨⟨⟨0#i128, 1#i128⟩, ⟨0#i128, 1#i128⟩⟩⟩

/-- An array read as a function on indices. -/
def cell {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (k : Nat) : α := a.val.getD k default

theorem cell_set {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i k : Nat) (v : α)
    (h : i < a.val.length) (p) :
    cell (⟨a.val.set i v, p⟩ : Array α n) k = if k = i then v else cell a k := by
  simp only [cell, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : k = i
  · subst e
    have h' : k < n.val := by rw [← alen a]; exact h
    simp [h']
  · simp [Ne.symm e, e]

theorem cell_index {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (k : Nat)
    (h : k < a.val.length) : a.val[k] = cell a k := by
  simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Postcondition of the marking loop: entries below `i` are kept, every
entry from `i` is the per-candidate verdict. -/
theorem compatible_from_exact (c : Curve) (cand : Array Pair 33#usize)
    (cmds : Array Command 11#usize) (outs : Array Position 11#usize) (len : U8) :
    ∀ n (i : U8) (marks result : Array Bool 33#usize), i.val + n = 33 →
      observer.compatible_from c cand cmds outs len i marks = ok (some result) →
      (∀ k < i.val, cell result k = cell marks k) ∧
      (∀ k, i.val ≤ k → k < 33 →
        observer.matches_history c (cell cand k) cmds outs len = ok (some (cell result k))) := by
  have hc : cand.val.length = 33 := alen cand
  intro n
  induction n with
  | zero =>
    intro i marks result sum h
    rw [observer.compatible_from] at h
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨fun _ _ => rfl, fun k _ _ => by omega⟩
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i marks result sum h
    have hm : marks.val.length = 33 := alen marks
    rw [observer.compatible_from] at h
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast cand i (by omega)] at h
    obtain ⟨o, hmatch, h⟩ := bind_eq_ok.mp h
    rcases o with _ | b; · simp at h
    simp only [update_cast marks i b (by omega), bind_tc_ok] at h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [hj, bind_tc_ok] at h
    obtain ⟨below, above⟩ := ih j _ result (by omega) h
    rw [hv] at below above
    refine ⟨fun k hk => ?_, fun k lo hi => ?_⟩
    · rw [below k (by omega), cell_set _ _ _ _ (by omega), if_neg (by omega)]
    · by_cases e : k = i.val
      · subst e
        rw [below i.val (by omega), cell_set _ _ _ _ (by omega), if_pos rfl,
          ← cell_index cand i.val (by omega)]
        exact hmatch
      · exact above k (by omega) hi

/-- O1, the exact observer: an initial candidate is marked compatible exactly
when its replay reproduces the recorded outcomes. -/
theorem compatible_exact {c : Curve} {cand : Array Pair 33#usize} {cmds : Array Command 11#usize}
    {outs : Array Position 11#usize} {len : U8} {marks : Array Bool 33#usize}
    (h : observer.compatible c cand cmds outs len = ok (some marks)) (k : Nat) (hk : k < 33) :
    cell marks k = true ↔ ∃ last, replayQ (valC c) (valP (cell cand k)) (cmds.val.take len.val) =
      some (outs.val.take len.val, last) :=
  matches_exact ((compatible_from_exact c cand cmds outs len 33 0#u8 _ marks (by simp) h).2 k
    (by simp) hk)

theorem replayQ_take (c : CurveQ) :
    ∀ (l : List Command) (p : PairQ) (ys : List Position) (q : PairQ) (m : Nat),
      replayQ c p l = some (ys, q) → ∃ q', replayQ c p (l.take m) = some (ys.take m, q') := by
  intro l
  induction l with
  | nil => intro p ys q m h; simp only [replayQ, Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨rfl, rfl⟩ := h; exact ⟨p, by simp [replayQ]⟩
  | cons cmd rest ih =>
    intro p ys q m h
    cases m with
    | zero => exact ⟨p, by simp [replayQ]⟩
    | succ m =>
      simp only [replayQ] at h
      split at h; · simp at h
      rename_i y hy
      split at h; · simp at h
      rename_i ys' q' hrest
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨q'', e⟩ := ih _ _ _ m hrest
      exact ⟨q'', by simp only [List.take_succ_cons, replayQ, hy, e]⟩

/-- Appending observations can only remove candidates (§4.1): a record that
extends another on its first `len` acts marks a subset. -/
theorem compatible_antitone {c : Curve} {cand : Array Pair 33#usize}
    {cmds cmds' : Array Command 11#usize} {outs outs' : Array Position 11#usize} {len len' : U8}
    {marks marks' : Array Bool 33#usize} (hle : len.val ≤ len'.val)
    (hc : cmds'.val.take len.val = cmds.val.take len.val)
    (ho : outs'.val.take len.val = outs.val.take len.val)
    (h : observer.compatible c cand cmds outs len = ok (some marks))
    (h' : observer.compatible c cand cmds' outs' len' = ok (some marks')) (k : Nat) (hk : k < 33) :
    cell marks' k = true → cell marks k = true := by
  intro m'
  obtain ⟨last, e⟩ := (compatible_exact h' k hk).mp m'
  obtain ⟨q, e'⟩ := replayQ_take _ _ _ _ _ len.val e
  simp only [List.take_take, show min len.val len'.val = len.val by omega, hc, ho] at e'
  exact (compatible_exact h k hk).mpr ⟨q, e'⟩

instance : Inhabited (Option Pair) := ⟨none⟩

theorem estimate_from_exact (c : Curve) (cand : Array Pair 33#usize) (marks : Array Bool 33#usize)
    (cmds : Array Command 11#usize) (len : U8) :
    ∀ n (i : U8) (image result : Array (Option Pair) 33#usize), i.val + n = 33 →
      observer.estimate_from c cand marks cmds len i image = ok (some result) →
      (∀ k < i.val, cell result k = cell image k) ∧
      (∀ k, i.val ≤ k → k < 33 →
        (cell result k).map valP = if cell marks k then
          ((replayQ (valC c) (valP (cell cand k)) (cmds.val.take len.val)).map Prod.snd)
        else cell image k |>.map valP) := by
  have hc : cand.val.length = 33 := alen cand
  have hmk : marks.val.length = 33 := alen marks
  intro n
  induction n with
  | zero =>
    intro i image result sum h
    rw [observer.estimate_from] at h
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨fun _ _ => rfl, fun k _ _ => by omega⟩
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i image result sum h
    have him : image.val.length = 33 := alen image
    rw [observer.estimate_from] at h
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast marks i (by omega)] at h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    split at h
    · rename_i marked
      simp only [index_cast cand i (by omega), bind_tc_ok] at h
      obtain ⟨o, hr, h⟩ := bind_eq_ok.mp h
      rcases o with _ | run; · simp at h
      simp only [update_cast image i (some run.last) (by omega), bind_tc_ok, hj] at h
      obtain ⟨below, above⟩ := ih j _ result (by omega) h
      rw [hv] at below above
      refine ⟨fun k hk => ?_, fun k lo hi => ?_⟩
      · rw [below k (by omega), cell_set _ _ _ _ (by omega), if_neg (by omega)]
      · by_cases e : k = i.val
        · subst e
          rw [below i.val (by omega), cell_set _ _ _ _ (by omega), if_pos rfl,
            ← cell_index marks i.val (by omega), marked, if_pos rfl,
            ← cell_index cand i.val (by omega), replay_exact hr]
          rfl
        · rw [above k (by omega) hi, cell_set _ _ _ _ (by omega), if_neg e]
    · rename_i unmarked
      rw [hj, bind_tc_ok] at h
      obtain ⟨below, above⟩ := ih j _ result (by omega) h
      rw [hv] at below above
      refine ⟨fun k hk => below k (by omega), fun k lo hi => ?_⟩
      by_cases e : k = i.val
      · subst e
        have : cell marks i.val = false := by
          rw [← cell_index marks i.val (by omega)]; simpa using unmarked
        rw [below i.val (by omega), this, if_neg (by simp)]
      · exact above k (by omega) hi

/-- The current estimate is the image of the compatible candidates under
replay (O1); an unmarked candidate contributes nothing. -/
theorem estimate_exact {c : Curve} {cand : Array Pair 33#usize} {marks : Array Bool 33#usize}
    {cmds : Array Command 11#usize} {len : U8} {image : Array (Option Pair) 33#usize}
    (h : observer.current_estimate c cand marks cmds len = ok (some image)) (k : Nat)
    (hk : k < 33) :
    (cell image k).map valP = if cell marks k then
      (replayQ (valC c) (valP (cell cand k)) (cmds.val.take len.val)).map Prod.snd else none := by
  have := (estimate_from_exact c cand marks cmds len 33 0#u8 _ image (by simp) h).2 k (by simp) hk
  rw [this]
  split
  · rfl
  · simp only [cell, Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

/-! ## The defaults and the witnesses as data -/

/-- The production curve: base 0.34, floor 0.02, gain 0.30, unlike 0, primary 1,
support 1/2, dead zone 0.40. -/
def defaultsQ : CurveQ := ⟨17/50, 1/50, 3/10, 0, 1, 1/2, 2/5⟩

theorem defaults_val : ∃ c, observer.defaults = ok c ∧ valC c = defaultsQ := by
  refine ⟨_, rfl, ?_⟩
  simp [valC, val, defaultsQ]

theorem update_lit {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (h : i.val < n.val) :
    Array.update a i v = ok ⟨a.val.set i.val v, by rw [List.length_set]; exact a.property⟩ := by
  have h' : i.val < a.val.length := by rw [alen]; exact h
  simp [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem h']

def unpulledQ (aim : Position) (w : Weight) : Act := ⟨aim, none, aim, w⟩

def d1A : PairQ := ⟨-17/83, 0⟩
def d1B : PairQ := ⟨-1/99, 1⟩
def d1Word : List Act := [unpulledQ .Excess .Leading, unpulledQ .Deficiency .Leading]

def d2A : PairQ := ⟨-18747021/356527021, 0⟩
def d2B : PairQ := ⟨-94079501/490099501, 1⟩
def d2L : PairQ := ⟨-5519751/30024751, 1⟩
def d2Aims : List Position := [.Deficiency, .Deficiency, .Excess, .Deficiency, .Excess]
def d2Word : List Act := d2Aims.map (unpulledQ · .Support)
def d2Lead : List Act := d2Aims.map (unpulledQ · .Leading)
def d2Plus : Act := unpulledQ .Excess .Leading
def d2Suffix : List Act := [d2Plus, d2Plus, d2Plus, d2Plus, d2Plus, d2Plus]

theorem d1_data :
    (∃ s, observer.d1_starts = ok s ∧ s.val.map valP = [d1A, d1B]) ∧
    (∃ w, observer.d1_word = ok w ∧ w.acts.val.take w.len.val = d1Word) := by
  constructor
  · refine ⟨_, rfl, ?_⟩
    simp [valP, val, d1A, d1B, Array.make]
  · simp only [observer.d1_word, observer.pad, observer.unpulled, bind_tc_ok, Array.repeat]
    repeat (rw [update_lit _ _ _ (by simp), bind_tc_ok])
    exact ⟨_, rfl, by simp [d1Word, unpulledQ, List.replicate]⟩

theorem d2_starts_val : ∃ s, observer.d2_starts = ok s ∧ s.val.map valP = [d2A, d2B, d2L] := by
  refine ⟨_, rfl, ?_⟩
  simp only [Array.make, List.map_cons, List.map_nil, valP, val, d2A, d2B, d2L, List.cons.injEq,
    PairQ.mk.injEq]
  norm_num

theorem d2_word_val : ∃ w, observer.d2_word = ok w ∧ w.acts.val.take w.len.val = d2Word := by
  simp only [observer.d2_word, observer.d2_cycle, observer.pad, observer.unpulled, bind_tc_ok,
    Array.repeat]
  repeat (rw [update_lit _ _ _ (by simp), bind_tc_ok])
  exact ⟨_, rfl, by simp [d2Word, d2Aims, unpulledQ, List.replicate]⟩

theorem d2_lead_val : ∃ w, observer.d2_lead = ok w ∧ w.acts.val.take w.len.val = d2Lead := by
  simp only [observer.d2_lead, observer.d2_cycle, observer.pad, observer.unpulled, bind_tc_ok,
    Array.repeat]
  repeat (rw [update_lit _ _ _ (by simp), bind_tc_ok])
  exact ⟨_, rfl, by simp [d2Lead, d2Aims, unpulledQ, List.replicate]⟩


set_option maxHeartbeats 1000000 in
theorem d2_suffix_val : ∃ w, observer.d2_suffix = ok w ∧ w.acts.val.take w.len.val = d2Suffix := by
  simp only [observer.d2_suffix, observer.pad, observer.unpulled, bind_tc_ok, Array.repeat]
  repeat (rw [update_lit _ _ _ (by simp), bind_tc_ok])
  exact ⟨_, rfl, by simp [d2Suffix, d2Plus, unpulledQ, List.replicate]⟩

/-! ## J3: end-to-end noninterference fails in one act (§3.4) -/

def meanCommand : Command := ⟨.Mean, none⟩

/-- Equal firmness, leans −0.8 and +0.8, one unpulled mean aim: the realized
positions differ, so the public record depends on the hidden lean. -/
theorem j3_witness :
    replayQ defaultsQ ⟨-4/5, 1/2⟩ [meanCommand] = some ([.Deficiency], ⟨-209/250, 13/20⟩) ∧
    replayQ defaultsQ ⟨4/5, 1/2⟩ [meanCommand] = some ([.Excess], ⟨209/250, 13/20⟩) := by
  decide +kernel

/-! ## D0: contraction under a common rate schedule (§5.1) -/

def leanStep (r s lean : ℚ) : ℚ := lean + r * (s - lean)

def leanRun : List (ℚ × ℚ) → ℚ → ℚ
  | [], lean => lean
  | (r, s) :: rest, lean => leanRun rest (leanStep r s lean)

theorem step_lean (c : CurveQ) (p : PairQ) (a : Act) :
    (stepQ c p a).lean = leanStep (rateQ c p.firmness a.weight) (targetQ a.realized) p.lean := rfl

/-- D0: under equal rate schedules and equal public targets the lean gap is the
initial gap times ∏(1 − r_j). -/
theorem common_rate_contraction (schedule : List (ℚ × ℚ)) (lean lean' : ℚ) :
    leanRun schedule lean - leanRun schedule lean' =
      (lean - lean') * (schedule.map fun x => 1 - x.1).prod := by
  induction schedule generalizing lean lean' with
  | nil => simp [leanRun]
  | cons x rest ih =>
    obtain ⟨r, s⟩ := x
    simp only [leanRun, List.map_cons, List.prod_cons]
    rw [ih]
    simp only [leanStep]
    ring

/-! ## Repetition of a closed cycle -/

def cycle {α : Type} (n : Nat) (w : List α) : List α := (List.replicate n w).flatten

theorem cycle_succ {α : Type} (n : Nat) (w : List α) : cycle (n + 1) w = w ++ cycle n w := by
  simp [cycle, List.replicate_succ]

theorem cycle_length {α : Type} (n : Nat) (w : List α) : (cycle n w).length = n * w.length := by
  induction n with
  | zero => simp [cycle]
  | succ n ih => rw [cycle_succ, List.length_append, ih]; ring

theorem foldQ_cycle (c : CurveQ) (p : PairQ) (w : List Act) (h : foldQ c p w = p) :
    ∀ n, foldQ c p (cycle n w) = p := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [cycle_succ, foldQ_append, h, ih]

theorem replayQ_append (c : CurveQ) (p : PairQ) (u v : List Command) :
    replayQ c p (u ++ v) = (replayQ c p u).bind fun r =>
      (replayQ c r.2 v).map fun r' => (r.1 ++ r'.1, r'.2) := by
  induction u generalizing p with
  | nil => simp [replayQ]
  | cons cmd rest ih =>
    simp only [List.cons_append, replayQ]
    cases realizeP cmd.aim cmd.pull (projectQ c.zone p.lean) with
    | none => rfl
    | some y =>
      simp only [ih]
      cases replayQ c (stepQ c p ⟨cmd.aim, cmd.pull, y, .Leading⟩) rest with
      | none => rfl
      | some r =>
        simp only [Option.bind_some]
        cases replayQ c r.2 v <;> rfl

theorem replayQ_cycle (c : CurveQ) (p : PairQ) (w : List Command) (ys : List Position)
    (h : replayQ c p w = some (ys, p)) : ∀ n, replayQ c p (cycle n w) = some (cycle n ys, p) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [cycle_succ, replayQ_append, h]; simp [ih, cycle_succ]

/-! ## D1: indistinguishable states need not converge (§5.6.1) -/

def d1Commands : List Command := [⟨.Excess, none⟩, ⟨.Deficiency, none⟩]

/-- Both D1 starts return exactly to themselves after the two-act word. -/
theorem d1_cycle_closed :
    foldQ defaultsQ d1A d1Word = d1A ∧ foldQ defaultsQ d1B d1Word = d1B ∧
    replayQ defaultsQ d1A d1Commands = some ([.Excess, .Deficiency], d1A) ∧
    replayQ defaultsQ d1B d1Commands = some ([.Excess, .Deficiency], d1B) := by
  decide +kernel

/-- D1: for every number of cycles both starts reproduce the same record and
sit at their starts, separated in lean by 1600/8217 and in firmness by 1. -/
theorem d1_gap (n : Nat) :
    foldQ defaultsQ d1A (cycle n d1Word) = d1A ∧ foldQ defaultsQ d1B (cycle n d1Word) = d1B ∧
    replayQ defaultsQ d1A (cycle n d1Commands) = some (cycle n [.Excess, .Deficiency], d1A) ∧
    replayQ defaultsQ d1B (cycle n d1Commands) = some (cycle n [.Excess, .Deficiency], d1B) ∧
    d1B.lean - d1A.lean = 1600 / 8217 ∧ d1B.firmness - d1A.firmness = 1 := by
  obtain ⟨fa, fb, ra, rb⟩ := d1_cycle_closed
  exact ⟨foldQ_cycle _ _ _ fa n, foldQ_cycle _ _ _ fb n, replayQ_cycle _ _ _ _ ra n,
    replayQ_cycle _ _ _ _ rb n, by norm_num [d1A, d1B], by norm_num [d1A, d1B]⟩

/-! ## D2: no uniform deadline for minimax error at most the dead zone (§5.6.2) -/

/-- Which dimension leads an act of the two-dimension record. -/
inductive Lead where
  | leader
  | target
deriving DecidableEq

/-- The two-dimension record: when L leads, it realizes the position and the
target co-engages at weight 1/2 toward it; when the target leads, it alone
realizes and updates at weight 1. -/
def jointQ (c : CurveQ) : PairQ × PairQ → List (Lead × Command) →
    Option (List Position × (PairQ × PairQ))
  | s, [] => some ([], s)
  | (t, l), (.leader, cmd) :: rest =>
    match realizeP cmd.aim cmd.pull (projectQ c.zone l.lean) with
    | none => none
    | some y =>
      (jointQ c (stepQ c t ⟨cmd.aim, cmd.pull, y, .Support⟩,
        stepQ c l ⟨cmd.aim, cmd.pull, y, .Leading⟩) rest).map fun r => (y :: r.1, r.2)
  | (t, l), (.target, cmd) :: rest =>
    match realizeP cmd.aim cmd.pull (projectQ c.zone t.lean) with
    | none => none
    | some y =>
      (jointQ c (stepQ c t ⟨cmd.aim, cmd.pull, y, .Leading⟩, l) rest).map fun r => (y :: r.1, r.2)

theorem jointQ_append (c : CurveQ) (s : PairQ × PairQ) (u v : List (Lead × Command)) :
    jointQ c s (u ++ v) = (jointQ c s u).bind fun r =>
      (jointQ c r.2 v).map fun r' => (r.1 ++ r'.1, r'.2) := by
  induction u generalizing s with
  | nil => simp [jointQ]
  | cons x rest ih =>
    obtain ⟨t, l⟩ := s
    obtain ⟨lead, cmd⟩ := x
    cases lead
    · simp only [List.cons_append, jointQ]
      cases realizeP cmd.aim cmd.pull (projectQ c.zone l.lean) with
      | none => rfl
      | some y =>
        simp only [ih]
        cases jointQ c _ rest with
        | none => rfl
        | some r => simp only [Option.bind_some, Option.map_some]; cases jointQ c r.2 v <;> rfl
    · simp only [List.cons_append, jointQ]
      cases realizeP cmd.aim cmd.pull (projectQ c.zone t.lean) with
      | none => rfl
      | some y =>
        simp only [ih]
        cases jointQ c _ rest with
        | none => rfl
        | some r => simp only [Option.bind_some, Option.map_some]; cases jointQ c r.2 v <;> rfl

theorem jointQ_cycle (c : CurveQ) (s : PairQ × PairQ) (w : List (Lead × Command))
    (ys : List Position) (h : jointQ c s w = some (ys, s)) :
    ∀ n, jointQ c s (cycle n w) = some (cycle n ys, s) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [cycle_succ, jointQ_append, h]; simp [ih, cycle_succ]

def d2Cycle : List (Lead × Command) := d2Aims.map fun a => (.leader, ⟨a, none⟩)

def d2Tail : List (Lead × Command) := List.replicate 6 (.target, ⟨.Excess, none⟩)

/-- A, B and L each return exactly to themselves after the five-act word, on
their own and inside the two-dimension record with L leading. -/
theorem d2_cycle_closed :
    foldQ defaultsQ d2A d2Word = d2A ∧ foldQ defaultsQ d2B d2Word = d2B ∧
    foldQ defaultsQ d2L d2Lead = d2L ∧
    jointQ defaultsQ (d2A, d2L) d2Cycle = some (d2Aims, (d2A, d2L)) ∧
    jointQ defaultsQ (d2B, d2L) d2Cycle = some (d2Aims, (d2B, d2L)) := by
  decide +kernel

def d2FinalA : PairQ := ⟨36388621696493009921357 / 43521364868164062500000, 7599 / 10000⟩
def d2FinalB : PairQ := ⟨-213992320175276701 / 3828902351562500000, 1⟩

/-- The six-act suffix with the target leading: the same six positive outcomes,
finals separated by exactly 0.89199807... > 4/5, A's firmness 0.7599. -/
theorem d2_suffix_gap :
    jointQ defaultsQ (d2A, d2L) d2Tail = some (List.replicate 6 .Excess, (d2FinalA, d2L)) ∧
    jointQ defaultsQ (d2B, d2L) d2Tail = some (List.replicate 6 .Excess, (d2FinalB, d2L)) ∧
    d2FinalA.lean - d2FinalB.lean =
      9513069889865823806677539666741 / 10664899602363068908691406250000 ∧
    4 / 5 < d2FinalA.lean - d2FinalB.lean ∧ d2FinalA.firmness = 7599 / 10000 := by
  decide +kernel

/-- No estimate is within 2/5 of both of two leans more than 4/5 apart. -/
theorem minimax (a b v : ℚ) (h : 4 / 5 < a - b) : 2 / 5 < |v - a| ∨ 2 / 5 < |v - b| := by
  by_contra hn
  simp only [not_or, not_lt] at hn
  obtain ⟨h1, h2⟩ := hn
  have := abs_le.mp h1
  have := abs_le.mp h2
  linarith

/-- D2: for every m there is a public record of 5m + 6 acts, every one engaging
the target, from which A and B are both compatible and end more than 4/5
apart; the proof iterates the closed cycle, it does not enumerate m. -/
theorem d2_no_deadline (m : Nat) :
    ∃ record : List (Lead × Command), record.length = 5 * m + 6 ∧
      ∃ ys finalA finalB, jointQ defaultsQ (d2A, d2L) record = some (ys, finalA) ∧
        jointQ defaultsQ (d2B, d2L) record = some (ys, finalB) ∧
        4 / 5 < finalA.1.lean - finalB.1.lean ∧
        ∀ v : ℚ, 2 / 5 < |v - finalA.1.lean| ∨ 2 / 5 < |v - finalB.1.lean| := by
  obtain ⟨-, -, -, ca, cb⟩ := d2_cycle_closed
  obtain ⟨ta, tb, -, gap, -⟩ := d2_suffix_gap
  refine ⟨cycle m d2Cycle ++ d2Tail, ?_, cycle m d2Aims ++ List.replicate 6 .Excess,
    (d2FinalA, d2L), (d2FinalB, d2L), ?_, ?_, gap, fun v => minimax _ _ v gap⟩
  · rw [List.length_append, cycle_length]; simp [d2Cycle, d2Aims, d2Tail]; ring
  · rw [jointQ_append, jointQ_cycle _ _ _ _ ca m]; simp [ta]
  · rw [jointQ_append, jointQ_cycle _ _ _ _ cb m]; simp [tb]

/-! ## The cycle closures over the extracted fold -/

theorem cell_map {n : Usize} (a : Array Pair n) (k : Nat) (hk : k < a.val.length) :
    valP (cell a k) = (a.val.map valP)[k]'(by simpa using hk) := by
  rw [← cell_index a k hk]; simp

/-- The extracted fold of the extracted D1 word from either extracted D1 start,
when it returns, returns that start. -/
theorem d1_fold_closed {c : Curve} {s : Array Pair 2#usize} {w : Word} {q : Pair}
    (hc : observer.defaults = ok c) (hs : observer.d1_starts = ok s) (hw : observer.d1_word = ok w)
    (k : Nat) (hk : k < 2) (h : observer.fold c (cell s k) w = ok (some q)) :
    valP q = valP (cell s k) := by
  obtain ⟨c', hc', ec⟩ := defaults_val
  obtain ⟨⟨s', hs', es⟩, ⟨w', hw', ew⟩⟩ := d1_data
  rw [hc] at hc'; rw [hs] at hs'; rw [hw] at hw'
  simp only [Result.ok.injEq] at hc' hs' hw'
  subst hc' hs' hw'
  have hl : s.val.length = 2 := alen s
  rw [fold_exact h, ec, ew, cell_map s k (by omega)]
  simp only [es]
  obtain ⟨ca, cb, -, -⟩ := d1_cycle_closed
  rcases k with _ | _ | k
  · exact ca
  · exact cb
  · omega

/-- The same for D2: A and B under the support word, L under the leading word. -/
theorem d2_fold_closed {c : Curve} {s : Array Pair 3#usize} {w l : Word} {q : Pair}
    (hc : observer.defaults = ok c) (hs : observer.d2_starts = ok s) (hw : observer.d2_word = ok w)
    (hl : observer.d2_lead = ok l) (k : Nat) (hk : k < 3)
    (h : observer.fold c (cell s k) (if k = 2 then l else w) = ok (some q)) :
    valP q = valP (cell s k) := by
  obtain ⟨c', hc', ec⟩ := defaults_val
  obtain ⟨s', hs', es⟩ := d2_starts_val
  obtain ⟨w', hw', ew⟩ := d2_word_val
  obtain ⟨l', hl', el⟩ := d2_lead_val
  rw [hc] at hc'; rw [hs] at hs'; rw [hw] at hw'; rw [hl] at hl'
  simp only [Result.ok.injEq] at hc' hs' hw' hl'
  subst hc' hs' hw' hl'
  have hlen : s.val.length = 3 := alen s
  rw [fold_exact h, ec, cell_map s k (by omega)]
  simp only [es]
  obtain ⟨ca, cb, cl, -, -⟩ := d2_cycle_closed
  rcases k with _ | _ | _ | k
  · simpa [ew] using ca
  · simpa [ew] using cb
  · simpa [el] using cl
  · omega

/-! ## RQ28: the bounded pair and the pulled success

Three statements about the ℚ model of the step, none through a new extraction
root. Both the rate and the gain are clamped to [0, 1] inside `rateQ` and
`gainQ`, so the bounds below need no hypothesis on the knobs of the curve;
the lean itself is never clamped, and its bound is a consequence of the
convex step toward a target in {−1, 0, 1}. -/

theorem clampQ_mem (x : ℚ) : 0 ≤ clampQ x ∧ clampQ x ≤ 1 := by
  unfold clampQ
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · constructor <;> linarith

theorem targetQ_mem (s : Position) : -1 ≤ targetQ s ∧ targetQ s ≤ 1 := by
  cases s <;> norm_num [targetQ]

/-- One step never lowers firmness and never lifts it above 1, for every curve
and every firmness at most 1: σ' = σ + g(1 − σ) with the gain g clamped to
[0, 1]. -/
theorem step_firmness (c : CurveQ) (p : PairQ) (a : Act) (h1 : p.firmness ≤ 1) :
    p.firmness ≤ (stepQ c p a).firmness ∧ (stepQ c p a).firmness ≤ 1 := by
  obtain ⟨g0, g1⟩ := clampQ_mem
    (c.gain * weightQ c a.weight * (if decide (projectQ c.zone p.lean = a.realized) then 1
      else c.unlike))
  simp only [stepQ, gainQ]
  constructor <;> nlinarith

/-- Firmness is monotone along any word and never exceeds 1, so from [0, 1] it
stays in [0, 1]. -/
theorem fold_firmness (c : CurveQ) (w : List Act) (p : PairQ) (h1 : p.firmness ≤ 1) :
    p.firmness ≤ (foldQ c p w).firmness ∧ (foldQ c p w).firmness ≤ 1 := by
  induction w generalizing p with
  | nil => exact ⟨le_refl _, h1⟩
  | cons a rest ih =>
    obtain ⟨m, b⟩ := step_firmness c p a h1
    obtain ⟨m', b'⟩ := ih (stepQ c p a) b
    exact ⟨le_trans m m', b'⟩

/-- One step keeps the lean in [−1, 1]: λ' = (1 − r)λ + r·s with r in [0, 1] and
s in {−1, 0, 1}. -/
theorem step_lean_bound (c : CurveQ) (p : PairQ) (a : Act) (h : |p.lean| ≤ 1) :
    |(stepQ c p a).lean| ≤ 1 := by
  obtain ⟨r0, r1⟩ := clampQ_mem
    (((c.base - c.floor) * (1 - p.firmness) + c.floor) * weightQ c a.weight)
  obtain ⟨s0, s1⟩ := targetQ_mem a.realized
  obtain ⟨l0, l1⟩ := abs_le.mp h
  simp only [stepQ, rateQ]
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Strictly inside stays strictly inside when the rate of the act is below 1. -/
theorem step_lean_strict (c : CurveQ) (p : PairQ) (a : Act) (h : |p.lean| < 1)
    (hr : rateQ c p.firmness a.weight < 1) : |(stepQ c p a).lean| < 1 := by
  obtain ⟨r0, -⟩ := clampQ_mem
    (((c.base - c.floor) * (1 - p.firmness) + c.floor) * weightQ c a.weight)
  obtain ⟨s0, s1⟩ := targetQ_mem a.realized
  obtain ⟨l0, l1⟩ := abs_lt.mp h
  simp only [rateQ] at hr
  simp only [stepQ, rateQ]
  apply abs_lt.mpr
  constructor <;> nlinarith

/-- The lean stays in [−1, 1] along any word. -/
theorem fold_lean_bound (c : CurveQ) (w : List Act) (p : PairQ) (h : |p.lean| ≤ 1) :
    |(foldQ c p w).lean| ≤ 1 := by
  induction w generalizing p with
  | nil => exact h
  | cons a rest ih => exact ih _ (step_lean_bound c p a h)

/-- Strictly inside along any word, when the curve's rate is below 1 at every
firmness in [0, 1] and both weights, and the firmness starts in [0, 1]. -/
theorem fold_lean_strict (c : CurveQ)
    (hr : ∀ f w, 0 ≤ f → f ≤ 1 → rateQ c f w < 1) (w : List Act) (p : PairQ)
    (h0 : 0 ≤ p.firmness) (h1 : p.firmness ≤ 1) (h : |p.lean| < 1) :
    |(foldQ c p w).lean| < 1 := by
  induction w generalizing p with
  | nil => exact h
  | cons a rest ih =>
    obtain ⟨m, b⟩ := step_firmness c p a h1
    exact ih _ (by linarith) b (step_lean_strict c p a h (hr _ _ h0 h1))

/-- At the defaults and a firmness in [0, 1] the rate lies between the floor
1/50 times the weight and the base 17/50. -/
theorem defaults_rate (f : ℚ) (w : Weight) (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    1 / 50 * weightQ defaultsQ w ≤ rateQ defaultsQ f w ∧ rateQ defaultsQ f w ≤ 17 / 50 := by
  have e : rateQ defaultsQ f w = (8 / 25 * (1 - f) + 1 / 50) * weightQ defaultsQ w := by
    have hw : 0 ≤ weightQ defaultsQ w ∧ weightQ defaultsQ w ≤ 1 := by
      cases w <;> norm_num [weightQ, defaultsQ]
    simp only [rateQ, clampQ, defaultsQ] at hw ⊢
    rw [if_neg (by nlinarith), if_neg (by nlinarith)]
    ring
  rw [e]
  cases w <;> simp only [weightQ, defaultsQ] <;> constructor <;> nlinarith

/-- At the defaults the lean stays strictly inside (−1, 1) along any word from
a strictly inside lean and a firmness in [0, 1]. -/
theorem defaults_lean_strict (w : List Act) (p : PairQ) (h0 : 0 ≤ p.firmness)
    (h1 : p.firmness ≤ 1) (h : |p.lean| < 1) : |(foldQ defaultsQ p w).lean| < 1 :=
  fold_lean_strict defaultsQ
    (fun f w f0 f1 => by have := (defaults_rate f w f0 f1).2; linarith) w p h0 h1 h

/-- An act that realizes the mean while the pre-act projection is extreme is
unlike: at unlike weight 0 the lean contracts by (1 − r) toward the mean and the
firmness is unchanged. -/
theorem mean_success_step (c : CurveQ) (p : PairQ) (a : Act) (hu : c.unlike = 0)
    (hm : a.realized = .Mean) (hx : projectQ c.zone p.lean ≠ .Mean) :
    (stepQ c p a).lean = (1 - rateQ c p.firmness a.weight) * p.lean ∧
      (stepQ c p a).firmness = p.firmness := by
  have hd : decide (projectQ c.zone p.lean = .Mean) = false := decide_eq_false hx
  simp only [stepQ, gainQ, hm, hd, hu, targetQ, Bool.false_eq_true, if_false, mul_zero]
  constructor
  · ring
  · simp [clampQ]

/-- The pull contrary to an extreme projected lean; none on the mean. -/
def contraryP : Position → Option Direction
  | .Excess => some .Lower
  | .Deficiency => some .Raise
  | .Mean => none

/-- A mean aim with the pull contrary to an extreme projected lean realizes
the mean. -/
theorem contrary_realizes (l : Position) (h : l ≠ .Mean) :
    realizeP .Mean (contraryP l) l = some .Mean := by
  cases l <;> simp_all [realizeP, composeP, pulledP, contraryP]

/-- The pulled success: from an extreme projection, the mean aim with the
contrary pull realizes the mean, and the step it records contracts the lean by
(1 − r) with firmness unchanged, at unlike weight 0. -/
theorem pulled_success (c : CurveQ) (p : PairQ) (w : Weight) (hu : c.unlike = 0)
    (hx : projectQ c.zone p.lean ≠ .Mean) :
    realizeP .Mean (contraryP (projectQ c.zone p.lean)) (projectQ c.zone p.lean) = some .Mean ∧
      stepQ c p ⟨.Mean, contraryP (projectQ c.zone p.lean), .Mean, w⟩ =
        ⟨(1 - rateQ c p.firmness w) * p.lean, p.firmness⟩ := by
  obtain ⟨l, f⟩ := mean_success_step c p ⟨.Mean, contraryP (projectQ c.zone p.lean), .Mean, w⟩
    hu rfl hx
  refine ⟨contrary_realizes _ hx, ?_⟩
  cases e : stepQ c p ⟨.Mean, contraryP (projectQ c.zone p.lean), .Mean, w⟩
  rw [e] at l f
  simp only at l f
  rw [l, f]

/-- At firmness 1 a run of n acts realizing the mean leaves the lean at
(1 − r)^n times its start and the firmness at 1, whatever their likeness. -/
theorem mean_run_firm (c : CurveQ) (a : Act) (hm : a.realized = .Mean) (n : Nat) (lean : ℚ) :
    foldQ c ⟨lean, 1⟩ (List.replicate n a) = ⟨(1 - rateQ c 1 a.weight) ^ n * lean, 1⟩ := by
  induction n generalizing lean with
  | zero => simp [foldQ]
  | succ n ih =>
    rw [List.replicate_succ, foldQ]
    have e : stepQ c ⟨lean, 1⟩ a = ⟨(1 - rateQ c 1 a.weight) * lean, 1⟩ := by
      simp only [stepQ, hm, targetQ]
      congr 1 <;> ring
    rw [e, ih]
    congr 1
    ring

def pulledCommand : Command := ⟨.Mean, some .Lower⟩
def pulledAct : Act := ⟨.Mean, some .Lower, .Mean, .Leading⟩

/-- From the full extreme at firmness 0 the rate is 17/50: two pulled successes
leave 0.4356, outside the dead zone, three leave 0.287496, inside; firmness
stays 0 and every act realizes the mean. -/
theorem pulled_from_extreme :
    replayQ defaultsQ ⟨1, 0⟩ (List.replicate 2 pulledCommand) =
        some (List.replicate 2 .Mean, ⟨1089 / 2500, 0⟩) ∧
      replayQ defaultsQ ⟨1, 0⟩ (List.replicate 3 pulledCommand) =
        some (List.replicate 3 .Mean, ⟨287496 / 1000000, 0⟩) ∧
      foldQ defaultsQ ⟨1, 0⟩ (List.replicate 3 pulledAct) = ⟨287496 / 1000000, 0⟩ ∧
      projectQ defaultsQ.zone (1089 / 2500) = .Excess ∧
      projectQ defaultsQ.zone (287496 / 1000000) = .Mean := by
  decide +kernel

/-- At firmness 1 the rate is the floor 1/50: 45 pulled successes from the
full extreme leave the lean above the dead zone and the 46th brings it inside,
(49/50)^45 > 2/5 ≥ (49/50)^46; all 46 realize the mean. -/
theorem pulled_at_floor :
    rateQ defaultsQ 1 .Leading = 1 / 50 ∧
      (foldQ defaultsQ ⟨1, 1⟩ (List.replicate 45 pulledAct)).lean = (49 / 50) ^ 45 ∧
      (foldQ defaultsQ ⟨1, 1⟩ (List.replicate 46 pulledAct)).lean = (49 / 50) ^ 46 ∧
      2 / 5 < ((49 : ℚ) / 50) ^ 45 ∧ ((49 : ℚ) / 50) ^ 46 ≤ 2 / 5 ∧
      replayQ defaultsQ ⟨1, 1⟩ (List.replicate 46 pulledCommand) =
        some (List.replicate 46 .Mean, ⟨(49 / 50) ^ 46, 1⟩) := by
  have hr : rateQ defaultsQ 1 .Leading = 1 / 50 := by
    norm_num [rateQ, clampQ, defaultsQ, weightQ]
  refine ⟨hr, ?_, ?_, by norm_num, by norm_num, by decide +kernel⟩
  · rw [mean_run_firm _ _ rfl, show pulledAct.weight = .Leading from rfl, hr]; norm_num
  · rw [mean_run_firm _ _ rfl, show pulledAct.weight = .Leading from rfl, hr]; norm_num

/-! ## RQ33: the exact countdown and the Disturbed envelope

At the defaults and the leading weight a pulled success multiplies the lean by
`keepQ σ = (33 + 16σ)/50` and keeps the firmness. The residual count
`residual` is the least n with |λ|·keepQ(σ)^n ≤ 2/5, found by a bounded search
that tests n = 0 to 46; on the domain the test at 46 always passes
(`residual_spec`), so the fuel is never exhausted. Every statement is about the
rational model; the production f16 storage is not covered. -/

/-- The domain of the recurrence: lean in [−1, 1], firmness in [0, 1]. Every
step keeps it (`step_domain`). -/
structure Domain (p : PairQ) : Prop where
  lean : |p.lean| ≤ 1
  floor : 0 ≤ p.firmness
  ceiling : p.firmness ≤ 1

theorem step_domain (c : CurveQ) (p : PairQ) (a : Act) (h : Domain p) :
    Domain (stepQ c p a) :=
  have firm := step_firmness c p a h.ceiling
  ⟨step_lean_bound c p a h.lean, le_trans h.floor firm.1, firm.2⟩

private theorem zone_defaults : defaultsQ.zone = 2 / 5 := rfl

private theorem project_mean_iff (z l : ℚ) : projectQ z l = .Mean ↔ |l| ≤ z := by
  rw [abs_le]
  unfold projectQ
  split_ifs with h1 h2
  · exact ⟨(fun e => by cases e), fun ⟨_, b⟩ => by linarith⟩
  · exact ⟨(fun e => by cases e), fun ⟨a, _⟩ => by linarith⟩
  · exact ⟨fun _ => ⟨not_lt.mp h2, not_lt.mp h1⟩, fun _ => rfl⟩

private theorem project_excess_iff (z l : ℚ) : projectQ z l = .Excess ↔ z < l := by
  unfold projectQ
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨(fun e => by cases e), fun e => absurd e h1⟩
  · exact ⟨(fun e => by cases e), fun e => absurd e h1⟩

private theorem project_deficiency_iff (z l : ℚ) (hz : 0 ≤ z) :
    projectQ z l = .Deficiency ↔ l < -z := by
  unfold projectQ
  split_ifs with h1 h2
  · exact ⟨(fun e => by cases e), fun e => by linarith⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨(fun e => by cases e), fun e => absurd e h2⟩

/-! ### The residual count -/

/-- The factor by which a pulled success at the leading weight scales the lean. -/
def keepQ (f : ℚ) : ℚ := 1 - rateQ defaultsQ f .Leading

private theorem rate_leading (f : ℚ) (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    rateQ defaultsQ f .Leading = (17 - 16 * f) / 50 := by
  show clampQ (((17 / 50 - 1 / 50) * (1 - f) + 1 / 50) * 1) = _
  rw [show ((17 / 50 - 1 / 50 : ℚ) * (1 - f) + 1 / 50) * 1 = (17 - 16 * f) / 50 by ring]
  unfold clampQ
  rw [if_neg (by linarith), if_neg (by linarith)]

/-- From the lower half of `defaults_rate` at the leading weight (rate at least
1/50) and its upper half (at most 17/50). -/
theorem keep_bounds (f : ℚ) (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    33 / 50 ≤ keepQ f ∧ keepQ f ≤ 49 / 50 := by
  have r := defaults_rate f .Leading h0 h1
  rw [show weightQ defaultsQ .Leading = 1 from rfl, mul_one] at r
  unfold keepQ
  constructor <;> linarith [r.1, r.2]

private theorem keep_mono {f f' : ℚ} (h0 : 0 ≤ f) (h : f ≤ f') (h1 : f' ≤ 1) : keepQ f ≤ keepQ f' := by
  unfold keepQ
  rw [rate_leading f h0 (by linarith), rate_leading f' (by linarith) h1]
  linarith

/-- Whether n pulled successes at the state's firmness bring its lean into the
dead zone. -/
def within (p : PairQ) (n : Nat) : Bool := decide (|p.lean| * keepQ p.firmness ^ n ≤ 2 / 5)

/-- The first index from `i` at which `t` holds, testing `fuel` indices, and
`i + fuel` when none does. -/
def scan (t : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 => if t i then i else scan t (i + 1) fuel

/-- The residual count K (RQ33 §4): the least n among 0 to 46 with `within p n`,
and 47 when none, which never happens on the domain (`residual_spec`). -/
def residual (p : PairQ) : Nat := scan (within p) 0 47

private theorem scan_least (t : Nat → Bool) (n : Nat) :
    ∀ fuel i, i ≤ n → n < i + fuel → t n = true → (∀ m, i ≤ m → m < n → t m = false) →
      scan t i fuel = n := by
  intro fuel
  induction fuel with
  | zero => intro i lo hi; omega
  | succ fuel ih =>
    intro i lo hi hn low
    simp only [scan]
    by_cases ti : t i = true
    · rw [if_pos ti]
      by_contra ne
      rw [low i le_rfl (by omega)] at ti
      exact Bool.false_ne_true ti
    · rw [if_neg ti]
      have : i ≠ n := fun e => ti (e ▸ hn)
      exact ih (i + 1) (by omega) (by omega) hn (fun m lo' hi' => low m (by omega) hi')

/-- The count is the least passing index whenever one exists below 47; this
needs no domain. -/
theorem residual_eq (p : PairQ) (n : Nat) (hn : n ≤ 46) (ht : within p n = true)
    (low : ∀ m < n, within p m = false) : residual p = n :=
  scan_least _ n 47 0 (Nat.zero_le _) (by omega) ht (fun m _ h => low m h)

private theorem within_mono (p : PairQ) (h : Domain p) {m n : Nat} (hmn : m ≤ n)
    (hm : within p m = true) : within p n = true := by
  obtain ⟨k0, k1⟩ := keep_bounds _ h.floor h.ceiling
  simp only [within, decide_eq_true_eq] at hm ⊢
  have : keepQ p.firmness ^ n ≤ keepQ p.firmness ^ m :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hmn
  have := mul_le_mul_of_nonneg_left this (abs_nonneg p.lean)
  linarith

/-- K ≤ 46 on the whole domain: the rate is at least 1/50, so the factor is at
most 49/50, and (49/50)^46 ≤ 2/5 (`pulled_at_floor`) with |λ| ≤ 1. -/
theorem within_floor (p : PairQ) (h : Domain p) : within p 46 = true := by
  obtain ⟨k0, k1⟩ := keep_bounds _ h.floor h.ceiling
  have floor := pulled_at_floor.2.2.2.2.1
  have pw : keepQ p.firmness ^ 46 ≤ (49 / 50) ^ 46 := pow_le_pow_left₀ (by linarith) k1 46
  have : |p.lean| * keepQ p.firmness ^ 46 ≤ 1 * (49 / 50) ^ 46 :=
    mul_le_mul h.lean pw (pow_nonneg (by linarith) _) zero_le_one
  simp only [within, decide_eq_true_eq]
  linarith

/-- On the domain the search finds its witness within the fuel: K ≤ 46, the test
passes at K and fails below it. -/
theorem residual_spec (p : PairQ) (h : Domain p) :
    residual p ≤ 46 ∧ within p (residual p) = true ∧ ∀ m < residual p, within p m = false := by
  have ex : ∃ n, within p n = true := ⟨46, within_floor p h⟩
  have le : Nat.find ex ≤ 46 := Nat.find_min' ex (within_floor p h)
  have e : residual p = Nat.find ex :=
    residual_eq p _ le (Nat.find_spec ex) (fun m hm => by simpa using Nat.find_min ex hm)
  rw [e]
  exact ⟨le, Nat.find_spec ex, fun m hm => by simpa using Nat.find_min ex hm⟩

theorem fold_domain (c : CurveQ) (w : List Act) (p : PairQ) (h : Domain p) :
    Domain (foldQ c p w) :=
  have firm := fold_firmness c w p h.ceiling
  ⟨fold_lean_bound c w p h.lean, le_trans h.floor firm.1, firm.2⟩

/-- K ≤ 46 at every point of every word from the domain, under any curve and
either weight; a bound, not progress: like acts may raise the count. -/
theorem residual_bound (c : CurveQ) (w : List Act) (p : PairQ) (h : Domain p) :
    residual (foldQ c p w) ≤ 46 :=
  (residual_spec _ (fold_domain c w p h)).1

private theorem residual_le (p : PairQ) (h : Domain p) {n : Nat} (hn : within p n = true) :
    residual p ≤ n := by
  by_contra lt
  rw [(residual_spec p h).2.2 n (by omega)] at hn
  exact Bool.false_ne_true hn

private theorem lt_residual (p : PairQ) (h : Domain p) {n : Nat} (hn : within p n = false) :
    n < residual p := by
  by_contra le
  rw [within_mono p h (by omega) (residual_spec p h).2.1] at hn
  exact absurd hn (by decide)

private theorem within_zero (p : PairQ) : within p 0 = true ↔ projectQ defaultsQ.zone p.lean = .Mean := by
  simp [within, project_mean_iff, zone_defaults]

/-- K = 0 exactly on the mean projection. -/
theorem residual_zero_iff (p : PairQ) (h : Domain p) :
    residual p = 0 ↔ projectQ defaultsQ.zone p.lean = .Mean := by
  rw [← within_zero]
  constructor
  · intro e; have := (residual_spec p h).2.1; rwa [e] at this
  · intro w; exact residual_eq p 0 (by omega) w (fun m hm => absurd hm (by omega))

/-! ### Theorem C1: the countdown -/

/-- The pulled success at the defaults and the leading weight, as `pulled_success`
records it; on the mean the contrary pull is none. -/
def pulledStep (p : PairQ) : PairQ :=
  stepQ defaultsQ p ⟨.Mean, contraryP (projectQ defaultsQ.zone p.lean), .Mean, .Leading⟩

private theorem within_scaled (p : PairQ) (h : Domain p) (n : Nat) :
    within ⟨keepQ p.firmness * p.lean, p.firmness⟩ n = within p (n + 1) := by
  obtain ⟨k0, -⟩ := keep_bounds _ h.floor h.ceiling
  simp only [within]
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ keepQ p.firmness), pow_succ]
  congr 1
  apply propext
  constructor <;> intro x <;> linarith [x, show keepQ p.firmness * |p.lean| * keepQ p.firmness ^ n =
    |p.lean| * (keepQ p.firmness ^ n * keepQ p.firmness) by ring]

/-- A positive factor at most 1 that leaves the lean outside the dead zone keeps
its projection. -/
private theorem project_scale (z a l : ℚ) (hz : 0 ≤ z) (ha0 : 0 < a) (ha1 : a ≤ 1) (hl : z < |a * l|) :
    projectQ z (a * l) = projectQ z l := by
  rcases le_or_gt 0 l with s | s
  · have n : 0 ≤ a * l := mul_nonneg ha0.le s
    rw [abs_of_nonneg n] at hl
    rw [(project_excess_iff z _).mpr hl, (project_excess_iff z _).mpr (by nlinarith)]
  · have n : a * l < 0 := mul_neg_of_pos_of_neg ha0 s
    rw [abs_of_neg n] at hl
    rw [(project_deficiency_iff z _ hz).mpr (by linarith),
      (project_deficiency_iff z _ hz).mpr (by nlinarith)]

/-- Theorem C1: from a state with K = n + 1 the pulled success realizes the mean,
scales the lean by `keepQ` at unchanged firmness, and leaves K = n; the side is
kept while n > 0 and the mean is entered at n = 0. -/
theorem countdown (p : PairQ) (h : Domain p) (n : Nat) (hk : residual p = n + 1) :
    realizeP .Mean (contraryP (projectQ defaultsQ.zone p.lean)) (projectQ defaultsQ.zone p.lean) =
        some .Mean ∧
      pulledStep p = ⟨keepQ p.firmness * p.lean, p.firmness⟩ ∧
      residual (pulledStep p) = n ∧
      projectQ defaultsQ.zone (pulledStep p).lean =
        if n = 0 then .Mean else projectQ defaultsQ.zone p.lean := by
  have hx : projectQ defaultsQ.zone p.lean ≠ .Mean := fun e => by
    rw [(residual_zero_iff p h).mpr e] at hk; omega
  obtain ⟨real, step⟩ := pulled_success defaultsQ p .Leading rfl hx
  have step' : pulledStep p = ⟨keepQ p.firmness * p.lean, p.firmness⟩ := step
  obtain ⟨le, pass, low⟩ := residual_spec p h
  obtain ⟨k0, k1⟩ := keep_bounds _ h.floor h.ceiling
  refine ⟨real, step', ?_, ?_⟩
  · rw [step']
    apply residual_eq _ n (by omega)
    · rw [within_scaled p h, ← hk]; exact pass
    · intro m hm; rw [within_scaled p h]; exact low _ (by omega)
  · rw [step']
    split_ifs with n0
    · subst n0
      have := within_scaled p h 0
      rw [← hk, pass] at this
      exact (within_zero _).mp this
    · have w := within_scaled p h 0
      rw [low 1 (by omega)] at w
      have out : ¬ |keepQ p.firmness * p.lean| ≤ 2 / 5 := by simpa [within] using w
      exact project_scale _ _ _ (by rw [zone_defaults]; norm_num) (by linarith) (by linarith)
        (by rw [zone_defaults]; exact lt_of_not_ge out)

private theorem iterate_domain (p : PairQ) (h : Domain p) (j : Nat) : Domain (pulledStep^[j] p) := by
  induction j generalizing p with
  | zero => exact h
  | succ j ih => exact ih _ (step_domain _ _ _ h)

/-- The run corollary of C1: along an uninterrupted run of pulled successes the
j-th leaves K − j, keeps the side before the K-th, and the K-th enters the mean.
Any act inside the run that is not a pulled success voids this
(`hidden_gap_cycle`; reachably from zero, `nonprogress_witness`). -/
theorem cure_run (p : PairQ) (h : Domain p) :
    ∀ j ≤ residual p, residual (pulledStep^[j] p) = residual p - j ∧
      projectQ defaultsQ.zone (pulledStep^[j] p).lean =
        if j = residual p then .Mean else projectQ defaultsQ.zone p.lean := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨rfl, ?_⟩
    split_ifs with e
    · exact (residual_zero_iff p h).mp e.symm
    · rfl
  | succ j ih =>
    intro hj
    obtain ⟨cnt, side⟩ := ih (by omega)
    have hs := iterate_domain p h j
    obtain ⟨-, -, cnt', side'⟩ := countdown _ hs (residual p - j - 1) (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [cnt']; omega, ?_⟩
    rw [side']
    split_ifs with a b b
    · rfl
    · omega
    · omega
    · rw [side, if_neg (by omega)]

/-- The run as a public record: from an extreme state, K mean aims with the pull
contrary to its side all realize the mean, and the replay ends where the run of
pulled successes ends, inside the dead zone (`cure_run`). -/
theorem cure_replay (p : PairQ) (h : Domain p) :
    replayQ defaultsQ p (List.replicate (residual p)
        ⟨.Mean, contraryP (projectQ defaultsQ.zone p.lean)⟩) =
      some (List.replicate (residual p) .Mean, pulledStep^[residual p] p) := by
  suffices run : ∀ j (s : PairQ), Domain s → projectQ defaultsQ.zone s.lean ≠ .Mean →
      j ≤ residual s →
      replayQ defaultsQ s (List.replicate j ⟨.Mean, contraryP (projectQ defaultsQ.zone s.lean)⟩) =
        some (List.replicate j .Mean, pulledStep^[j] s) by
    by_cases m : projectQ defaultsQ.zone p.lean = .Mean
    · rw [(residual_zero_iff p h).mpr m]; rfl
    · exact run _ p h m le_rfl
  intro j
  induction j with
  | zero => intro s _ _ _; rfl
  | succ j ih =>
    intro s hs hx hj
    obtain ⟨real, -, cnt, side⟩ := countdown s hs (residual s - 1) (by omega)
    rw [List.replicate_succ]
    simp only [replayQ]
    rw [real]
    simp only
    rw [show stepQ defaultsQ s ⟨.Mean, contraryP (projectQ defaultsQ.zone s.lean), .Mean, .Leading⟩ =
      pulledStep s from rfl]
    cases j with
    | zero => rfl
    | succ j =>
      rw [if_neg (by omega)] at side
      have e := ih (pulledStep s) (step_domain _ _ _ hs) (by rw [side]; exact hx) (by omega)
      rw [side] at e
      rw [e]
      rfl

/-- The 50/99 cycle at firmness 1 (RQ33 §8.2): a public pulled success takes 50/99
to 49/99 and one hidden unpulled excess aim, a like act, returns it, so the
count cycles 12, 11, 12 and the run never cures. The face is unreachable from
zero; `nonprogress_witness` (R14) is the reachable counterpart below firmness one. -/
theorem hidden_gap_cycle :
    replayQ defaultsQ ⟨50 / 99, 1⟩ [pulledCommand, ⟨.Excess, none⟩] =
        some ([.Mean, .Excess], ⟨50 / 99, 1⟩) ∧
      pulledStep ⟨50 / 99, 1⟩ = ⟨49 / 99, 1⟩ ∧
      residual ⟨50 / 99, 1⟩ = 12 ∧ residual ⟨49 / 99, 1⟩ = 11 := by
  decide +kernel

/-! ### The phase reading refuted (RQ33 §3.2) -/

/-- K = 0 is not Assimilation: at (0, 1) the pull +1 realizes the excess, yet the
lean moves only to 1/50, still mean, with K still 0. -/
theorem zero_count_not_assimilation :
    residual ⟨0, 1⟩ = 0 ∧ realizeP .Mean (some .Raise) .Mean = some .Excess ∧
      stepQ defaultsQ ⟨0, 1⟩ ⟨.Mean, some .Raise, .Excess, .Leading⟩ = ⟨1 / 50, 1⟩ ∧
      projectQ defaultsQ.zone (1 / 50) = .Mean ∧ residual ⟨1 / 50, 1⟩ = 0 := by
  decide +kernel

/-- K > 0 is not Frozen: at (1/2, 0) the count is 1 and one pulled success crosses
into the mean at 33/100. -/
theorem unit_count_not_frozen :
    residual ⟨1 / 2, 0⟩ = 1 ∧ projectQ defaultsQ.zone (1 / 2) = .Excess ∧
      replayQ defaultsQ ⟨1 / 2, 0⟩ [pulledCommand] = some ([.Mean], ⟨33 / 100, 0⟩) ∧
      projectQ defaultsQ.zone (33 / 100) = .Mean ∧ residual ⟨33 / 100, 0⟩ = 0 := by
  decide +kernel

/-! ### The Disturbed envelope (RQ33 §3.1) -/

/-- Disturbed's successor relation, the saturated sum of the realized position
with some disturbance, as `Evolves .Disturbed` states it over
`CorrectionAdvice.compose`. -/
def DisturbedP (realized next : Position) : Prop := ∃ d, composeP realized d = next

private theorem realize_excess_side {aim : Position} {pull : Option Direction} {l : Position}
    (h : realizeP aim pull l = some .Excess) : l ≠ .Deficiency := by
  rintro rfl
  revert h
  cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;> decide

private theorem realize_deficiency_side {aim : Position} {pull : Option Direction} {l : Position}
    (h : realizeP aim pull l = some .Deficiency) : l ≠ .Excess := by
  rintro rfl
  revert h
  cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;> decide

/-- The envelope: for every command the realization admits, over any curve with a
nonnegative dead zone and at either weight, the next projection is a Disturbed
successor of the realized position. The rate is clamped to [0, 1] inside
`rateQ`, so no premise on it is needed; legality is (`imposed_outside`). -/
theorem disturbed_envelope (c : CurveQ) (hz : 0 ≤ c.zone) (p : PairQ) (cmd : Command)
    (w : Weight) {y : Position}
    (hy : realizeP cmd.aim cmd.pull (projectQ c.zone p.lean) = some y) :
    DisturbedP y (projectQ c.zone (stepQ c p ⟨cmd.aim, cmd.pull, y, w⟩).lean) := by
  obtain ⟨r0, r1⟩ := clampQ_mem
    (((c.base - c.floor) * (1 - p.firmness) + c.floor) * weightQ c w)
  have lean : (stepQ c p ⟨cmd.aim, cmd.pull, y, w⟩).lean =
      p.lean + rateQ c p.firmness w * (targetQ y - p.lean) := rfl
  cases y with
  | Mean => exact ⟨_, rfl⟩
  | Excess =>
    have side := realize_excess_side hy
    have lo : -c.zone ≤ p.lean := by
      by_contra n; exact side ((project_deficiency_iff _ _ hz).mpr (lt_of_not_ge n))
    have next : projectQ c.zone (stepQ c p ⟨cmd.aim, cmd.pull, .Excess, w⟩).lean ≠ .Deficiency := by
      intro e
      rw [project_deficiency_iff _ _ hz, lean] at e
      simp only [targetQ, rateQ] at e
      nlinarith [mul_nonneg (sub_nonneg.2 r1) (show 0 ≤ p.lean + c.zone by linarith)]
    revert next
    cases projectQ c.zone (stepQ c p ⟨cmd.aim, cmd.pull, .Excess, w⟩).lean
    · intro n; exact absurd rfl n
    · intro _; exact ⟨.Deficiency, rfl⟩
    · intro _; exact ⟨.Mean, rfl⟩
  | Deficiency =>
    have side := realize_deficiency_side hy
    have hi : p.lean ≤ c.zone := by
      by_contra n; exact side ((project_excess_iff _ _).mpr (lt_of_not_ge n))
    have next : projectQ c.zone (stepQ c p ⟨cmd.aim, cmd.pull, .Deficiency, w⟩).lean ≠ .Excess := by
      intro e
      rw [project_excess_iff, lean] at e
      simp only [targetQ, rateQ] at e
      nlinarith [mul_nonneg (sub_nonneg.2 r1) (show 0 ≤ c.zone - p.lean by linarith)]
    revert next
    cases projectQ c.zone (stepQ c p ⟨cmd.aim, cmd.pull, .Deficiency, w⟩).lean
    · intro _; exact ⟨.Mean, rfl⟩
    · intro _; exact ⟨.Excess, rfl⟩
    · intro n; exact absurd rfl n

/-- Why the envelope is about admitted acts (RQ33 §3.1): the excess imposed at
(−1, 1) and weight one leaves the lean at −24/25, a deficiency, which no
disturbance of the excess reaches; and no command realizes the excess from a
deficient projection. -/
theorem imposed_outside :
    stepQ defaultsQ ⟨-1, 1⟩ ⟨.Excess, none, .Excess, .Leading⟩ = ⟨-24 / 25, 1⟩ ∧
      projectQ defaultsQ.zone (-24 / 25) = .Deficiency ∧ ¬ DisturbedP .Excess .Deficiency ∧
      ∀ aim pull, realizeP aim pull .Deficiency ≠ some .Excess := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rintro ⟨d, e⟩; cases d <;> cases e
  · intro aim pull; cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;> decide

/-! ### The 93-state plant C₁ and Theorem S1 (RQ33 §7.1, §7.3)

The plant's states are the mean and (side, k) for k from 1 to 46; its full-act
column is `admits`. One-step soundness (`one_step_sound`) is over imposed
realized positions at weight one, the report's stronger form; the half-act
column is not stated here. The count is verification state only: it never
enters command selection. -/

private theorem mean_iff (l : ℚ) : projectQ defaultsQ.zone l = .Mean ↔ |l| ≤ 2 / 5 :=
  project_mean_iff _ l

private theorem excess_iff (l : ℚ) : projectQ defaultsQ.zone l = .Excess ↔ 2 / 5 < l :=
  project_excess_iff _ l

private theorem deficiency_iff (l : ℚ) : projectQ defaultsQ.zone l = .Deficiency ↔ l < -(2 / 5) :=
  project_deficiency_iff _ l (by rw [zone_defaults]; norm_num)

/-- The side of an extreme cell. -/
inductive Side where
  | excess
  | deficiency
deriving DecidableEq

def Side.position : Side → Position
  | .excess => .Excess
  | .deficiency => .Deficiency

/-- A state of C₁: the mean, or a side with residual count `rest + 1`, so every
count lies in 1 to 46 by construction. -/
inductive Cell where
  | mean
  | extreme (side : Side) (rest : Fin 46)
deriving DecidableEq

def Cell.count : Cell → Nat
  | .mean => 0
  | .extreme _ rest => rest.val + 1

def Cell.position : Cell → Position
  | .mean => .Mean
  | .extreme side _ => side.position

/-- The report's index (§7.4): the mean 0, the excess count k at k, the deficiency
count k at 46 + k. At most 92, so the sentinel 255 is never a cell. -/
def Cell.index : Cell → Nat
  | .mean => 0
  | .extreme .excess rest => rest.val + 1
  | .extreme .deficiency rest => rest.val + 47

/-- The full-act column of C₁ on (projection, count) pairs: from the mean a mean
target stays and a target e reaches the mean or e at count at most 2; from
(e, k) the mean target gives count k − 1 on side e or the mean, the like target
keeps e at count at least k, and the opposite target gives a count below k on
side e or the mean. The from-mean cap 2 is the unbanded one (§16.3). -/
def admitsCore (src : Position) (k : Nat) (s next : Position) (j : Nat) : Bool :=
  if src = .Mean then
    if s = .Mean then decide (next = .Mean)
    else decide ((next = .Mean ∨ next = s) ∧ j ≤ 2)
  else if s = .Mean then decide (j + 1 = k ∧ (next = .Mean ∨ next = src))
  else if s = src then decide (next = src ∧ k ≤ j)
  else decide (j < k ∧ (next = .Mean ∨ next = src))

def admits (src : Cell) (s : Position) (next : Cell) : Bool :=
  admitsCore src.position src.count s next.position next.count

def sideOf (l : ℚ) : Side := if 0 < l then .excess else .deficiency

/-- The abstraction α(p) = (projection, K), canonical at the mean; the `min` is
inert on the domain (`abstract_count`). -/
def abstractQ (p : PairQ) : Cell :=
  if residual p = 0 then .mean else .extreme (sideOf p.lean) ⟨min (residual p - 1) 45, by omega⟩

theorem abstract_count (p : PairQ) (h : Domain p) : (abstractQ p).count = residual p := by
  unfold abstractQ
  split_ifs with z
  · exact z.symm
  · have := (residual_spec p h).1
    show min (residual p - 1) 45 + 1 = residual p
    omega

theorem abstract_position (p : PairQ) (h : Domain p) :
    (abstractQ p).position = projectQ defaultsQ.zone p.lean := by
  unfold abstractQ
  split_ifs with z
  · exact ((residual_zero_iff p h).mp z).symm
  · have hx : projectQ defaultsQ.zone p.lean ≠ .Mean := fun e => z ((residual_zero_iff p h).mpr e)
    show (sideOf p.lean).position = _
    rw [zone_defaults] at hx ⊢
    unfold sideOf projectQ at *
    split_ifs at hx ⊢ <;> first | rfl | (exfalso; linarith) | exact absurd rfl hx

private theorem unlike_firmness (p : PairQ) (a : Act) (hne : projectQ defaultsQ.zone p.lean ≠ a.realized) :
    (stepQ defaultsQ p a).firmness = p.firmness := by
  have hd : decide (projectQ defaultsQ.zone p.lean = a.realized) = false := decide_eq_false hne
  simp only [stepQ, gainQ, hd, Bool.false_eq_true, if_false]
  simp [defaultsQ, clampQ]

/-- A like act: a larger lean at a larger firmness keeps at least the count. -/
private theorem count_mono (p q : PairQ) (hp : Domain p) (hq : Domain q) (hl : |p.lean| ≤ |q.lean|)
    (hf : p.firmness ≤ q.firmness) : residual p ≤ residual q := by
  rcases Nat.eq_zero_or_pos (residual p) with z | pos
  · omega
  · have below := (residual_spec p hp).2.2 (residual p - 1) (by omega)
    have : within q (residual p - 1) = false := by
      simp only [within, decide_eq_false_iff_not, not_le] at below ⊢
      obtain ⟨k0, -⟩ := keep_bounds _ hp.floor hp.ceiling
      have pw := pow_le_pow_left₀ (by linarith) (keep_mono hp.floor hf hq.ceiling) (residual p - 1)
      have := mul_le_mul hl pw (pow_nonneg (by linarith) _) (abs_nonneg _)
      linarith
    have := lt_residual q hq this
    omega

/-- An act that contracts the lean at least as a pulled success does, at
unchanged firmness, lowers a positive count. -/
private theorem count_shrink (p q : PairQ) (hp : Domain p) (hq : Domain q) (hf : q.firmness = p.firmness)
    (hl : |q.lean| ≤ keepQ p.firmness * |p.lean|) (pos : 0 < residual p) :
    residual q < residual p := by
  obtain ⟨-, pass, -⟩ := residual_spec p hp
  obtain ⟨k0, -⟩ := keep_bounds _ hp.floor hp.ceiling
  have : within q (residual p - 1) = true := by
    simp only [within, decide_eq_true_eq, hf] at pass ⊢
    have e : keepQ p.firmness ^ residual p =
        keepQ p.firmness * keepQ p.firmness ^ (residual p - 1) := by
      rw [← pow_succ']; congr 1; omega
    calc |q.lean| * keepQ p.firmness ^ (residual p - 1)
        ≤ keepQ p.firmness * |p.lean| * keepQ p.firmness ^ (residual p - 1) :=
          mul_le_mul_of_nonneg_right hl (pow_nonneg (by linarith) _)
      _ = |p.lean| * keepQ p.firmness ^ residual p := by rw [e]; ring
      _ ≤ 2 / 5 := pass
  have := residual_le q hq this
  omega

/-- From the mean: a lean at most 2/5·a + (1 − a) has count at most 2, since
(2/5·a + 1 − a)·a² ≤ 2/5 for a in [0, 1]. -/
private theorem count_le_two (q : PairQ) (hq : Domain q)
    (hl : |q.lean| ≤ 2 / 5 * keepQ q.firmness + (1 - keepQ q.firmness)) : residual q ≤ 2 := by
  apply residual_le q hq
  obtain ⟨k0, k1⟩ := keep_bounds _ hq.floor hq.ceiling
  simp only [within, decide_eq_true_eq]
  have poly : (2 / 5 * keepQ q.firmness + (1 - keepQ q.firmness)) * keepQ q.firmness ^ 2 ≤ 2 / 5 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - keepQ q.firmness by linarith)
      (show 0 ≤ 2 / 5 + 2 / 5 * keepQ q.firmness - 3 / 5 * keepQ q.firmness ^ 2 by nlinarith)]
  calc |q.lean| * keepQ q.firmness ^ 2
      ≤ (2 / 5 * keepQ q.firmness + (1 - keepQ q.firmness)) * keepQ q.firmness ^ 2 :=
        mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ 2 / 5 := poly

/-- Theorem S1 at weight one: for every pair of the domain and every act of the
leading weight, whatever its realized position, the abstraction of the next pair
is a C₁ successor of the abstraction of this one. -/
theorem one_step_sound (p : PairQ) (h : Domain p) (a : Act) (hw : a.weight = .Leading) :
    admits (abstractQ p) a.realized (abstractQ (stepQ defaultsQ p a)) = true := by
  obtain ⟨aim, pull, s, w⟩ := a
  simp only at hw
  subst hw
  have hq := step_domain defaultsQ p ⟨aim, pull, s, .Leading⟩ h
  obtain ⟨k0, k1⟩ := keep_bounds _ h.floor h.ceiling
  obtain ⟨l0, l1⟩ := abs_le.mp h.lean
  have lean : (stepQ defaultsQ p ⟨aim, pull, s, .Leading⟩).lean =
      p.lean + (1 - keepQ p.firmness) * (targetQ s - p.lean) := by
    show p.lean + rateQ defaultsQ p.firmness .Leading * _ = _
    unfold keepQ; ring
  have firm := step_firmness defaultsQ p ⟨aim, pull, s, .Leading⟩ h.ceiling
  have pulled : pulledStep p = stepQ defaultsQ p ⟨aim, pull, .Mean, .Leading⟩ := rfl
  unfold admits
  rw [abstract_position p h, abstract_position _ hq, abstract_count p h, abstract_count _ hq]
  rcases hpp : projectQ defaultsQ.zone p.lean with _ | _ | _ <;> cases s
  · -- deficiency, like
    have lt := (deficiency_iff _).mp hpp
    simp only [targetQ] at lean
    have next : (stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).lean ≤ p.lean := by
      rw [lean]; nlinarith
    have pos := (deficiency_iff
      (stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).lean).mpr (by linarith)
    have cnt := count_mono p _ h hq
      (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith) firm.1
    simp [admitsCore, pos, cnt]
  · -- deficiency, mean target
    have z : residual p ≠ 0 := fun e => by rw [(residual_zero_iff p h).mp e] at hpp; cases hpp
    obtain ⟨-, -, cnt, side⟩ := countdown p h (residual p - 1) (by omega)
    rw [pulled] at cnt side
    rw [hpp] at side
    split_ifs at side with e
    · simp [admitsCore, side, cnt]; omega
    · simp [admitsCore, side, cnt]; omega
  · -- deficiency, opposite
    have lt := (deficiency_iff _).mp hpp
    simp only [targetQ] at lean
    have hf := unlike_firmness p ⟨aim, pull, .Excess, .Leading⟩ (by rw [hpp]; exact fun e => by cases e)
    have z : residual p ≠ 0 := fun e => by rw [(residual_zero_iff p h).mp e] at hpp; cases hpp
    have bound : |(stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).lean| ≤
        keepQ p.firmness * |p.lean| := by
      rw [lean, abs_of_neg (show p.lean < 0 by linarith), abs_le]
      constructor <;> nlinarith [mul_nonneg (show 0 ≤ keepQ p.firmness by linarith)
        (show 0 ≤ -p.lean - 2 / 5 by linarith)]
    have side : projectQ defaultsQ.zone (stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).lean ≠
        .Excess := by
      rw [Ne, excess_iff, lean]; nlinarith
    have cnt := count_shrink p _ h hq hf bound (by omega)
    revert side
    cases projectQ defaultsQ.zone (stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).lean <;>
      intro side <;> simp_all [admitsCore]
  · -- mean, deficiency target
    have m := (mean_iff _).mp hpp
    obtain ⟨m0, m1⟩ := abs_le.mp m
    simp only [targetQ] at lean
    have hf := unlike_firmness p ⟨aim, pull, .Deficiency, .Leading⟩ (by rw [hpp]; exact fun e => by cases e)
    have bound : |(stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).lean| ≤
        2 / 5 * keepQ (stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).firmness +
          (1 - keepQ (stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).firmness) := by
      rw [hf, lean, abs_le]; constructor <;> nlinarith
    have side : projectQ defaultsQ.zone (stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).lean ≠
        .Excess := by
      rw [Ne, excess_iff, lean]; nlinarith
    have cnt := count_le_two _ hq bound
    revert side
    cases projectQ defaultsQ.zone (stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).lean <;>
      intro side <;> simp_all [admitsCore]
  · -- mean, mean target
    have m := (mean_iff _).mp hpp
    simp only [targetQ] at lean
    have next := (mean_iff
        (stepQ defaultsQ p ⟨aim, pull, .Mean, .Leading⟩).lean).mpr (by
      rw [lean, show p.lean + (1 - keepQ p.firmness) * (0 - p.lean) = keepQ p.firmness * p.lean by ring,
        abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ keepQ p.firmness)]
      nlinarith [abs_nonneg p.lean])
    simp [admitsCore, next]
  · -- mean, excess target
    have m := (mean_iff _).mp hpp
    obtain ⟨m0, m1⟩ := abs_le.mp m
    simp only [targetQ] at lean
    have hf := unlike_firmness p ⟨aim, pull, .Excess, .Leading⟩ (by rw [hpp]; exact fun e => by cases e)
    have bound : |(stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).lean| ≤
        2 / 5 * keepQ (stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).firmness +
          (1 - keepQ (stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).firmness) := by
      rw [hf, lean, abs_le]; constructor <;> nlinarith
    have side : projectQ defaultsQ.zone (stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).lean ≠
        .Deficiency := by
      rw [Ne, deficiency_iff, lean]; nlinarith
    have cnt := count_le_two _ hq bound
    revert side
    cases projectQ defaultsQ.zone (stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).lean <;>
      intro side <;> simp_all [admitsCore]
  · -- excess, opposite
    have gt := (excess_iff _).mp hpp
    simp only [targetQ] at lean
    have hf := unlike_firmness p ⟨aim, pull, .Deficiency, .Leading⟩ (by rw [hpp]; exact fun e => by cases e)
    have z : residual p ≠ 0 := fun e => by rw [(residual_zero_iff p h).mp e] at hpp; cases hpp
    have bound : |(stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).lean| ≤
        keepQ p.firmness * |p.lean| := by
      rw [lean, abs_of_pos (show 0 < p.lean by linarith), abs_le]
      constructor <;> nlinarith [mul_nonneg (show 0 ≤ keepQ p.firmness by linarith)
        (show 0 ≤ p.lean - 2 / 5 by linarith)]
    have side : projectQ defaultsQ.zone (stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).lean ≠
        .Deficiency := by
      rw [Ne, deficiency_iff, lean]; nlinarith
    have cnt := count_shrink p _ h hq hf bound (by omega)
    revert side
    cases projectQ defaultsQ.zone (stepQ defaultsQ p ⟨aim, pull, .Deficiency, .Leading⟩).lean <;>
      intro side <;> simp_all [admitsCore]
  · -- excess, mean target
    have z : residual p ≠ 0 := fun e => by rw [(residual_zero_iff p h).mp e] at hpp; cases hpp
    obtain ⟨-, -, cnt, side⟩ := countdown p h (residual p - 1) (by omega)
    rw [pulled] at cnt side
    rw [hpp] at side
    split_ifs at side with e
    · simp [admitsCore, side, cnt]; omega
    · simp [admitsCore, side, cnt]; omega
  · -- excess, like
    have gt := (excess_iff _).mp hpp
    simp only [targetQ] at lean
    have next : p.lean ≤ (stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).lean := by
      rw [lean]; nlinarith
    have pos := (excess_iff
      (stepQ defaultsQ p ⟨aim, pull, .Excess, .Leading⟩).lean).mpr (by linarith)
    have cnt := count_mono p _ h hq
      (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith) firm.1
    simp [admitsCore, pos, cnt]

/-! ### The cross-check against the shipped table

`c1Rows` is generated from the full-act rows of the report's
`data/C1_transitions.json` (279 of its 558; the half-act rows are not compared),
in sixteens. -/

/-- A row of the shipped table: a cell index, a realized position, and the indices
of its successors in increasing order. -/
structure Row where
  index : Nat
  realized : Position
  successors : List Nat

/-- The 93 cells in index order. -/
def allCells : List Cell :=
  .mean :: ((List.finRange 46).map (.extreme .excess) ++ (List.finRange 46).map (.extreme .deficiency))

def successorIndices (src : Cell) (s : Position) : List Nat :=
  (allCells.filter (admits src s)).map Cell.index

def rowAgrees (r : Row) : Bool :=
  match allCells.find? (·.index == r.index) with
  | some src => successorIndices src r.realized == r.successors
  | none => false

def c1Rows0 : List Row := [
  ⟨0, .Deficiency, [0, 47, 48]⟩,
  ⟨0, .Mean, [0]⟩,
  ⟨0, .Excess, [0, 1, 2]⟩,
  ⟨1, .Deficiency, [0]⟩,
  ⟨1, .Mean, [0]⟩,
  ⟨1, .Excess, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
    45, 46]⟩,
  ⟨2, .Deficiency, [0, 1]⟩,
  ⟨2, .Mean, [1]⟩,
  ⟨2, .Excess, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
    45, 46]⟩,
  ⟨3, .Deficiency, [0, 1, 2]⟩,
  ⟨3, .Mean, [2]⟩,
  ⟨3, .Excess, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
    46]⟩,
  ⟨4, .Deficiency, [0, 1, 2, 3]⟩,
  ⟨4, .Mean, [3]⟩,
  ⟨4, .Excess, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨5, .Deficiency, [0, 1, 2, 3, 4]⟩]

def c1Rows1 : List Row := [
  ⟨5, .Mean, [4]⟩,
  ⟨5, .Excess, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨6, .Deficiency, [0, 1, 2, 3, 4, 5]⟩,
  ⟨6, .Mean, [5]⟩,
  ⟨6, .Excess, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨7, .Deficiency, [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨7, .Mean, [6]⟩,
  ⟨7, .Excess, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨8, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨8, .Mean, [7]⟩,
  ⟨8, .Excess, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨9, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
  ⟨9, .Mean, [8]⟩,
  ⟨9, .Excess, [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
    29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨10, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
  ⟨10, .Mean, [9]⟩]

def c1Rows2 : List Row := [
  ⟨10, .Excess, [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
    29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨11, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
  ⟨11, .Mean, [10]⟩,
  ⟨11, .Excess, [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨12, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨12, .Mean, [11]⟩,
  ⟨12, .Excess, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
    31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨13, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨13, .Mean, [12]⟩,
  ⟨13, .Excess, [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨14, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
  ⟨14, .Mean, [13]⟩,
  ⟨14, .Excess, [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
    33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨15, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
  ⟨15, .Mean, [14]⟩,
  ⟨15, .Excess, [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
    34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩]

def c1Rows3 : List Row := [
  ⟨16, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
  ⟨16, .Mean, [15]⟩,
  ⟨16, .Excess, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨17, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
  ⟨17, .Mean, [16]⟩,
  ⟨17, .Excess, [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
    36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨18, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
  ⟨18, .Mean, [17]⟩,
  ⟨18, .Excess, [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
    37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨19, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
  ⟨19, .Mean, [18]⟩,
  ⟨19, .Excess, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
    38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨20, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
  ⟨20, .Mean, [19]⟩,
  ⟨20, .Excess, [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨21, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20]⟩]

def c1Rows4 : List Row := [
  ⟨21, .Mean, [20]⟩,
  ⟨21, .Excess, [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
    40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨22, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21]⟩,
  ⟨22, .Mean, [21]⟩,
  ⟨22, .Excess, [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
    41, 42, 43, 44, 45, 46]⟩,
  ⟨23, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22]⟩,
  ⟨23, .Mean, [22]⟩,
  ⟨23, .Excess, [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46]⟩,
  ⟨24, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23]⟩,
  ⟨24, .Mean, [23]⟩,
  ⟨24, .Excess, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
    43, 44, 45, 46]⟩,
  ⟨25, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24]⟩,
  ⟨25, .Mean, [24]⟩,
  ⟨25, .Excess, [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
    44, 45, 46]⟩,
  ⟨26, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25]⟩,
  ⟨26, .Mean, [25]⟩]

def c1Rows5 : List Row := [
  ⟨26, .Excess, [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
    45, 46]⟩,
  ⟨27, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26]⟩,
  ⟨27, .Mean, [26]⟩,
  ⟨27, .Excess, [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
    46]⟩,
  ⟨28, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27]⟩,
  ⟨28, .Mean, [27]⟩,
  ⟨28, .Excess, [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨29, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28]⟩,
  ⟨29, .Mean, [28]⟩,
  ⟨29, .Excess, [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨30, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
  ⟨30, .Mean, [29]⟩,
  ⟨30, .Excess, [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨31, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
  ⟨31, .Mean, [30]⟩,
  ⟨31, .Excess, [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩]

def c1Rows6 : List Row := [
  ⟨32, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
  ⟨32, .Mean, [31]⟩,
  ⟨32, .Excess, [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨33, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]⟩,
  ⟨33, .Mean, [32]⟩,
  ⟨33, .Excess, [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨34, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩,
  ⟨34, .Mean, [33]⟩,
  ⟨34, .Excess, [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨35, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
  ⟨35, .Mean, [34]⟩,
  ⟨35, .Excess, [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨36, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
  ⟨36, .Mean, [35]⟩,
  ⟨36, .Excess, [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨37, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩]

def c1Rows7 : List Row := [
  ⟨37, .Mean, [36]⟩,
  ⟨37, .Excess, [37, 38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨38, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]⟩,
  ⟨38, .Mean, [37]⟩,
  ⟨38, .Excess, [38, 39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨39, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]⟩,
  ⟨39, .Mean, [38]⟩,
  ⟨39, .Excess, [39, 40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨40, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
  ⟨40, .Mean, [39]⟩,
  ⟨40, .Excess, [40, 41, 42, 43, 44, 45, 46]⟩,
  ⟨41, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
  ⟨41, .Mean, [40]⟩,
  ⟨41, .Excess, [41, 42, 43, 44, 45, 46]⟩,
  ⟨42, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]⟩,
  ⟨42, .Mean, [41]⟩]

def c1Rows8 : List Row := [
  ⟨42, .Excess, [42, 43, 44, 45, 46]⟩,
  ⟨43, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]⟩,
  ⟨43, .Mean, [42]⟩,
  ⟨43, .Excess, [43, 44, 45, 46]⟩,
  ⟨44, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
    43]⟩,
  ⟨44, .Mean, [43]⟩,
  ⟨44, .Excess, [44, 45, 46]⟩,
  ⟨45, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
    43, 44]⟩,
  ⟨45, .Mean, [44]⟩,
  ⟨45, .Excess, [45, 46]⟩,
  ⟨46, .Deficiency, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
    43, 44, 45]⟩,
  ⟨46, .Mean, [45]⟩,
  ⟨46, .Excess, [46]⟩,
  ⟨47, .Deficiency, [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86,
    87, 88, 89, 90, 91, 92]⟩,
  ⟨47, .Mean, [0]⟩,
  ⟨47, .Excess, [0]⟩]

def c1Rows9 : List Row := [
  ⟨48, .Deficiency, [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65,
    66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
    88, 89, 90, 91, 92]⟩,
  ⟨48, .Mean, [47]⟩,
  ⟨48, .Excess, [0, 47]⟩,
  ⟨49, .Deficiency, [49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66,
    67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
    89, 90, 91, 92]⟩,
  ⟨49, .Mean, [48]⟩,
  ⟨49, .Excess, [0, 47, 48]⟩,
  ⟨50, .Deficiency, [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67,
    68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
    90, 91, 92]⟩,
  ⟨50, .Mean, [49]⟩,
  ⟨50, .Excess, [0, 47, 48, 49]⟩,
  ⟨51, .Deficiency, [51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68,
    69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90,
    91, 92]⟩,
  ⟨51, .Mean, [50]⟩,
  ⟨51, .Excess, [0, 47, 48, 49, 50]⟩,
  ⟨52, .Deficiency, [52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
    70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91,
    92]⟩,
  ⟨52, .Mean, [51]⟩,
  ⟨52, .Excess, [0, 47, 48, 49, 50, 51]⟩,
  ⟨53, .Deficiency, [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70,
    71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩]

def c1Rows10 : List Row := [
  ⟨53, .Mean, [52]⟩,
  ⟨53, .Excess, [0, 47, 48, 49, 50, 51, 52]⟩,
  ⟨54, .Deficiency, [54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
    72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨54, .Mean, [53]⟩,
  ⟨54, .Excess, [0, 47, 48, 49, 50, 51, 52, 53]⟩,
  ⟨55, .Deficiency, [55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
    73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨55, .Mean, [54]⟩,
  ⟨55, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54]⟩,
  ⟨56, .Deficiency, [56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73,
    74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨56, .Mean, [55]⟩,
  ⟨56, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55]⟩,
  ⟨57, .Deficiency, [57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
    75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨57, .Mean, [56]⟩,
  ⟨57, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]⟩,
  ⟨58, .Deficiency, [58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75,
    76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨58, .Mean, [57]⟩]

def c1Rows11 : List Row := [
  ⟨58, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57]⟩,
  ⟨59, .Deficiency, [59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76,
    77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨59, .Mean, [58]⟩,
  ⟨59, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58]⟩,
  ⟨60, .Deficiency, [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77,
    78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨60, .Mean, [59]⟩,
  ⟨60, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
  ⟨61, .Deficiency, [61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78,
    79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨61, .Mean, [60]⟩,
  ⟨61, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]⟩,
  ⟨62, .Deficiency, [62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
    80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨62, .Mean, [61]⟩,
  ⟨62, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]⟩,
  ⟨63, .Deficiency, [63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
    81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨63, .Mean, [62]⟩,
  ⟨63, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]⟩]

def c1Rows12 : List Row := [
  ⟨64, .Deficiency, [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81,
    82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨64, .Mean, [63]⟩,
  ⟨64, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]⟩,
  ⟨65, .Deficiency, [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82,
    83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨65, .Mean, [64]⟩,
  ⟨65, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
  ⟨66, .Deficiency, [66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83,
    84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨66, .Mean, [65]⟩,
  ⟨66, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65]⟩,
  ⟨67, .Deficiency, [67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84,
    85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨67, .Mean, [66]⟩,
  ⟨67, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66]⟩,
  ⟨68, .Deficiency, [68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
    86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨68, .Mean, [67]⟩,
  ⟨68, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67]⟩,
  ⟨69, .Deficiency, [69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86,
    87, 88, 89, 90, 91, 92]⟩]

def c1Rows13 : List Row := [
  ⟨69, .Mean, [68]⟩,
  ⟨69, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68]⟩,
  ⟨70, .Deficiency, [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
    88, 89, 90, 91, 92]⟩,
  ⟨70, .Mean, [69]⟩,
  ⟨70, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69]⟩,
  ⟨71, .Deficiency, [71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
    89, 90, 91, 92]⟩,
  ⟨71, .Mean, [70]⟩,
  ⟨71, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70]⟩,
  ⟨72, .Deficiency, [72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
    90, 91, 92]⟩,
  ⟨72, .Mean, [71]⟩,
  ⟨72, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71]⟩,
  ⟨73, .Deficiency, [73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90,
    91, 92]⟩,
  ⟨73, .Mean, [72]⟩,
  ⟨73, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72]⟩,
  ⟨74, .Deficiency, [74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91,
    92]⟩,
  ⟨74, .Mean, [73]⟩]

def c1Rows14 : List Row := [
  ⟨74, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73]⟩,
  ⟨75, .Deficiency, [75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨75, .Mean, [74]⟩,
  ⟨75, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74]⟩,
  ⟨76, .Deficiency, [76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨76, .Mean, [75]⟩,
  ⟨76, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75]⟩,
  ⟨77, .Deficiency, [77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨77, .Mean, [76]⟩,
  ⟨77, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]⟩,
  ⟨78, .Deficiency, [78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨78, .Mean, [77]⟩,
  ⟨78, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]⟩,
  ⟨79, .Deficiency, [79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨79, .Mean, [78]⟩,
  ⟨79, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]⟩]

def c1Rows15 : List Row := [
  ⟨80, .Deficiency, [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨80, .Mean, [79]⟩,
  ⟨80, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]⟩,
  ⟨81, .Deficiency, [81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨81, .Mean, [80]⟩,
  ⟨81, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]⟩,
  ⟨82, .Deficiency, [82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨82, .Mean, [81]⟩,
  ⟨82, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81]⟩,
  ⟨83, .Deficiency, [83, 84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨83, .Mean, [82]⟩,
  ⟨83, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82]⟩,
  ⟨84, .Deficiency, [84, 85, 86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨84, .Mean, [83]⟩,
  ⟨84, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83]⟩,
  ⟨85, .Deficiency, [85, 86, 87, 88, 89, 90, 91, 92]⟩]

def c1Rows16 : List Row := [
  ⟨85, .Mean, [84]⟩,
  ⟨85, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84]⟩,
  ⟨86, .Deficiency, [86, 87, 88, 89, 90, 91, 92]⟩,
  ⟨86, .Mean, [85]⟩,
  ⟨86, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85]⟩,
  ⟨87, .Deficiency, [87, 88, 89, 90, 91, 92]⟩,
  ⟨87, .Mean, [86]⟩,
  ⟨87, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86]⟩,
  ⟨88, .Deficiency, [88, 89, 90, 91, 92]⟩,
  ⟨88, .Mean, [87]⟩,
  ⟨88, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86,
    87]⟩,
  ⟨89, .Deficiency, [89, 90, 91, 92]⟩,
  ⟨89, .Mean, [88]⟩,
  ⟨89, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86,
    87, 88]⟩,
  ⟨90, .Deficiency, [90, 91, 92]⟩,
  ⟨90, .Mean, [89]⟩]

def c1Rows17 : List Row := [
  ⟨90, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86,
    87, 88, 89]⟩,
  ⟨91, .Deficiency, [91, 92]⟩,
  ⟨91, .Mean, [90]⟩,
  ⟨91, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86,
    87, 88, 89, 90]⟩,
  ⟨92, .Deficiency, [92]⟩,
  ⟨92, .Mean, [91]⟩,
  ⟨92, .Excess, [0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86,
    87, 88, 89, 90, 91]⟩]

/-- The 279 full-act rows of `C1_transitions.json`, in its order. -/
def c1Rows : List Row :=
  c1Rows0 ++ c1Rows1 ++ c1Rows2 ++ c1Rows3 ++ c1Rows4 ++ c1Rows5 ++ c1Rows6 ++ c1Rows7 ++
    c1Rows8 ++ c1Rows9 ++ c1Rows10 ++ c1Rows11 ++ c1Rows12 ++ c1Rows13 ++ c1Rows14 ++
    c1Rows15 ++ c1Rows16 ++ c1Rows17

/-- `admits` is the shipped full-act table: the cells enumerate the indices 0 to 92,
the rows cover every cell and realized position once, and every row's successors
are exactly the admitted cells. -/
theorem c1_table_agrees :
    allCells.map Cell.index = List.range 93 ∧
      c1Rows.map (fun r => (r.index, r.realized)) =
        (List.range 93).flatMap (fun i => [(i, .Deficiency), (i, .Mean), (i, .Excess)]) ∧
      c1Rows.all rowAgrees = true := by
  decide +kernel

/-! ### RQ35: the plant under any rank that satisfies the row hypotheses

The production plant (RQ35 §4.2) is C₁'s graph read with another count: T, the
production correction hitting time, in place of K. No floating-point semantics
is modeled in Lean, so the production map and T are parameters. `RankPlant`
states the report's row hypotheses for a map `step` (the deed by its realized
position) and a rank; under them the abstraction by the rank is sound into
`admits` (`production_one_step_sound`, `production_fold_sound`) and the
correction fold is the singleton countdown (`correction_word_singleton`,
`production_correction_run`). `admits` is unchanged, so `c1_table_agrees` is
reused as is: the computed plant is the same graph (`proofs/rq35_fixtures.py`
decodes the report's `plant_computed_w1.bin` to `c1Rows`).

The production correction hitting time T is established by exhaustive native
evaluation of the shipped kernel on aarch64 (fused binary32 multiply-add,
binary16 round-to-nearest-even; the `ἐθισμός` countdown harness) and agrees
with the report's certificate on all 22,027,674 pairs per weight. Of the row
hypotheses only the correction row and the bounds are established for
production, by that evaluation; the like, opposite and from-mean rows rest on
the report's order lemmas and are unproved for production. The rational
results stand: `residual_rank_plant` is the K instance, so the hypotheses are
not vacuous, and `residual_abstraction` is `abstractQ`. -/

/-- The report's row hypotheses (§4.2) for a map from a state and a realized
position and a rank, on a domain the map keeps: rank 0 on the mean and 1 to 46
outside it; a mean target keeps the mean and lowers an extreme rank by exactly
one, keeping the side or entering the mean; a sign target from the mean reaches
the mean or that side at rank at most 2; a like target keeps the side and does
not lower the rank; an opposite target reaches the mean or the same side below
the rank. -/
structure RankPlant {σ : Type} (dom : σ → Prop) (pos : σ → Position) (rank : σ → Nat)
    (step : σ → Position → σ) : Prop where
  closed : ∀ x s, dom x → dom (step x s)
  mean_zero : ∀ x, dom x → pos x = .Mean → rank x = 0
  extreme_bound : ∀ x, dom x → pos x ≠ .Mean → 1 ≤ rank x ∧ rank x ≤ 46
  correction : ∀ x, dom x → pos x ≠ .Mean →
    rank (step x .Mean) + 1 = rank x ∧ (pos (step x .Mean) = .Mean ∨ pos (step x .Mean) = pos x)
  absorbing : ∀ x, dom x → pos x = .Mean → pos (step x .Mean) = .Mean
  departure : ∀ x s, dom x → pos x = .Mean → s ≠ .Mean →
    (pos (step x s) = .Mean ∨ pos (step x s) = s) ∧ rank (step x s) ≤ 2
  like : ∀ x, dom x → pos x ≠ .Mean →
    pos (step x (pos x)) = pos x ∧ rank x ≤ rank (step x (pos x))
  opposite : ∀ x s, dom x → pos x ≠ .Mean → s ≠ .Mean → s ≠ pos x →
    rank (step x s) < rank x ∧ (pos (step x s) = .Mean ∨ pos (step x s) = pos x)

/-- The abstraction by a rank (α_T of §4.2): the mean, or the projection's side
with count `rank`; the `min` is inert under `RankPlant`. -/
def abstractBy {σ : Type} (pos : σ → Position) (rank : σ → Nat) (x : σ) : Cell :=
  match pos x with
  | .Mean => .mean
  | .Excess => .extreme .excess ⟨min (rank x - 1) 45, by omega⟩
  | .Deficiency => .extreme .deficiency ⟨min (rank x - 1) 45, by omega⟩

private theorem abstract_by_position {σ : Type} (pos : σ → Position) (rank : σ → Nat) (x : σ) :
    (abstractBy pos rank x).position = pos x := by
  unfold abstractBy
  cases pos x <;> rfl

private theorem abstract_by_count {σ : Type} {dom : σ → Prop} {pos : σ → Position}
    {rank : σ → Nat} {step : σ → Position → σ} (H : RankPlant dom pos rank step) {x : σ}
    (hx : dom x) : (abstractBy pos rank x).count = rank x := by
  unfold abstractBy
  cases h : pos x
  · have := (H.extreme_bound x hx (by rw [h]; exact fun e => by cases e)).2
    have := (H.extreme_bound x hx (by rw [h]; exact fun e => by cases e)).1
    show min (rank x - 1) 45 + 1 = rank x
    omega
  · exact (H.mean_zero x hx h).symm
  · have := (H.extreme_bound x hx (by rw [h]; exact fun e => by cases e)).2
    have := (H.extreme_bound x hx (by rw [h]; exact fun e => by cases e)).1
    show min (rank x - 1) 45 + 1 = rank x
    omega

/-- `production_one_step_sound` (RQ35 §8.6), conditional on the row hypotheses:
every step's abstraction is a C₁ successor of the abstraction of its source. -/
theorem production_one_step_sound {σ : Type} {dom : σ → Prop} {pos : σ → Position}
    {rank : σ → Nat} {step : σ → Position → σ} (H : RankPlant dom pos rank step) (x : σ)
    (s : Position) (hx : dom x) :
    admits (abstractBy pos rank x) s (abstractBy pos rank (step x s)) = true := by
  have hy := H.closed x s hx
  unfold admits
  rw [abstract_by_position, abstract_by_position, abstract_by_count H hx, abstract_by_count H hy]
  unfold admitsCore
  by_cases m : pos x = .Mean
  · rw [if_pos m]
    by_cases sm : s = .Mean
    · subst sm
      rw [if_pos rfl]
      exact decide_eq_true (H.absorbing x hx m)
    · rw [if_neg sm]
      obtain ⟨p, r⟩ := H.departure x s hx m sm
      exact decide_eq_true ⟨p, r⟩
  · rw [if_neg m]
    by_cases sm : s = .Mean
    · subst sm
      rw [if_pos rfl]
      exact decide_eq_true (H.correction x hx m)
    · rw [if_neg sm]
      by_cases l : s = pos x
      · subst l
        rw [if_pos rfl]
        exact decide_eq_true (H.like x hx m)
      · rw [if_neg l]
        exact decide_eq_true (H.opposite x s hx m sm l)

/-- The relational image of a set of cells under one realized position, as the
sublist of `allCells` it admits, so every set has one list. -/
def postCells (cs : List Cell) (s : Position) : List Cell :=
  allCells.filter (fun d => cs.any (fun c => admits c s d))

/-- The relational fold of C₁ along a word of realized positions. -/
def relFold (cs : List Cell) (w : List Position) : List Cell :=
  w.foldl postCells cs

theorem mem_allCells (c : Cell) : c ∈ allCells := by
  rcases c with _ | ⟨_ | _, r⟩ <;> simp [allCells]

/-- `production_fold_sound` (RQ35 §8.6), conditional on the row hypotheses: the
abstraction of any word's end lies in the relational fold from the start's. -/
theorem production_fold_sound {σ : Type} {dom : σ → Prop} {pos : σ → Position}
    {rank : σ → Nat} {step : σ → Position → σ} (H : RankPlant dom pos rank step)
    (w : List Position) (x : σ) (hx : dom x) :
    abstractBy pos rank (w.foldl step x) ∈ relFold [abstractBy pos rank x] w := by
  suffices run : ∀ (w : List Position) (cs : List Cell) (x : σ), dom x →
      abstractBy pos rank x ∈ cs → abstractBy pos rank (w.foldl step x) ∈ relFold cs w from
    run w _ x hx (List.mem_singleton_self _)
  intro w
  induction w with
  | nil => intro cs x _ hc; exact hc
  | cons s w ih =>
    intro cs x hx hc
    apply ih _ _ (H.closed x s hx)
    exact List.mem_filter.mpr ⟨mem_allCells _,
      List.any_eq_true.mpr ⟨_, hc, production_one_step_sound H x s hx⟩⟩

/-- The cell n corrections leave: the mean stays, (e, k) goes to (e, k − n) or
the mean once n ≥ k. -/
def Cell.countdown : Cell → Nat → Cell
  | .mean, _ => .mean
  | .extreme side rest, n => if rest.val < n then .mean else .extreme side ⟨rest.val - n, by omega⟩

private theorem correction_table :
    allCells.all (fun c => postCells [c] .Mean == [c.countdown 1]) = true := by
  decide +kernel

private theorem countdown_zero (c : Cell) : c.countdown 0 = c := by
  rcases c with _ | ⟨side, rest⟩
  · rfl
  · simp only [Cell.countdown, Nat.not_lt_zero, if_false, Nat.sub_zero]

private theorem countdown_succ (c : Cell) (n : Nat) :
    (c.countdown 1).countdown n = c.countdown (n + 1) := by
  rcases c with _ | ⟨side, rest⟩
  · rfl
  · by_cases h0 : rest.val < 1
    · simp only [Cell.countdown, if_pos h0, if_pos (show rest.val < n + 1 by omega)]
    · simp only [Cell.countdown, if_neg h0]
      by_cases h1 : rest.val - 1 < n
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
        simp only [Cell.extreme.injEq, true_and]
        exact Fin.ext (by simp only; omega)

/-- `correction_word_singleton` (RQ35 §8.6): the relational fold of C₁ along n
mean targets from one cell is the single countdown cell. A property of the
plant alone, with no hypothesis. -/
theorem correction_word_singleton (c : Cell) (n : Nat) :
    relFold [c] (List.replicate n .Mean) = [c.countdown n] := by
  induction n generalizing c with
  | zero => rw [countdown_zero]; rfl
  | succ n ih =>
    have one := beq_iff_eq.mp (List.all_eq_true.mp correction_table c (mem_allCells c))
    show relFold (postCells [c] .Mean) (List.replicate n .Mean) = _
    rw [one, ih, countdown_succ]

/-- Along an uninterrupted correction word the abstraction is exactly the
countdown, conditional on the row hypotheses (only its correction row and bounds
are used through the singleton fold). -/
theorem production_correction_run {σ : Type} {dom : σ → Prop} {pos : σ → Position}
    {rank : σ → Nat} {step : σ → Position → σ} (H : RankPlant dom pos rank step) (x : σ)
    (hx : dom x) (n : Nat) :
    abstractBy pos rank ((List.replicate n .Mean).foldl step x) =
      (abstractBy pos rank x).countdown n := by
  have := production_fold_sound H (List.replicate n .Mean) x hx
  rwa [correction_word_singleton, List.mem_singleton] at this

/-- RQ35's plant theorem for any rank satisfying the recurrence and the row
hypotheses: the abstraction by the rank is sound into `admits` step by step and
along every word, and the correction fold is the singleton countdown. -/
theorem rank_abstraction_sound {σ : Type} {dom : σ → Prop} {pos : σ → Position}
    {rank : σ → Nat} {step : σ → Position → σ} (H : RankPlant dom pos rank step) :
    (∀ x s, dom x → admits (abstractBy pos rank x) s (abstractBy pos rank (step x s)) = true) ∧
      (∀ x w, dom x →
        abstractBy pos rank (w.foldl step x) ∈ relFold [abstractBy pos rank x] w) ∧
      (∀ x n, dom x → abstractBy pos rank ((List.replicate n .Mean).foldl step x) =
        (abstractBy pos rank x).countdown n) :=
  ⟨fun x s hx => production_one_step_sound H x s hx,
    fun x w hx => production_fold_sound H w x hx,
    fun x n hx => production_correction_run H x hx n⟩

/-- The rational leading act realizing a position; `stepQ` reads only the
realized position and the weight. -/
def leadingStep (p : PairQ) (s : Position) : PairQ :=
  stepQ defaultsQ p ⟨.Mean, none, s, .Leading⟩

private theorem residual_core (p : PairQ) (h : Domain p) (s : Position) :
    admitsCore (projectQ defaultsQ.zone p.lean) (residual p) s
      (projectQ defaultsQ.zone (leadingStep p s).lean) (residual (leadingStep p s)) = true := by
  have hq := step_domain defaultsQ p ⟨.Mean, none, s, .Leading⟩ h
  have := one_step_sound p h ⟨.Mean, none, s, .Leading⟩ rfl
  unfold admits at this
  rwa [abstract_position p h, abstract_position _ hq, abstract_count p h,
    abstract_count _ hq] at this

/-- The rational count K satisfies the row hypotheses (by `one_step_sound`), so
`RankPlant` is not vacuous and the rational plant is its K instance. -/
theorem residual_rank_plant :
    RankPlant Domain (fun p => projectQ defaultsQ.zone p.lean) residual leadingStep where
  closed p s h := step_domain defaultsQ p _ h
  mean_zero p h m := (residual_zero_iff p h).mpr m
  extreme_bound p h m :=
    ⟨Nat.pos_of_ne_zero fun z => m ((residual_zero_iff p h).mp z), (residual_spec p h).1⟩
  correction p h m := by
    have c := residual_core p h .Mean
    unfold admitsCore at c
    rw [if_neg m, if_pos rfl] at c
    exact of_decide_eq_true c
  absorbing p h m := by
    have c := residual_core p h .Mean
    unfold admitsCore at c
    rw [if_pos m, if_pos rfl] at c
    exact of_decide_eq_true c
  departure p s h m sm := by
    have c := residual_core p h s
    unfold admitsCore at c
    rw [if_pos m, if_neg sm] at c
    exact of_decide_eq_true c
  like p h m := by
    have c := residual_core p h (projectQ defaultsQ.zone p.lean)
    unfold admitsCore at c
    rw [if_neg m, if_neg m, if_pos rfl] at c
    exact of_decide_eq_true c
  opposite p s h m sm l := by
    have c := residual_core p h s
    unfold admitsCore at c
    rw [if_neg m, if_neg sm, if_neg l] at c
    exact of_decide_eq_true c

private theorem cell_ext (c d : Cell) (hp : c.position = d.position) (hc : c.count = d.count) :
    c = d := by
  rcases c with _ | ⟨_ | _, r⟩ <;> rcases d with _ | ⟨_ | _, r'⟩ <;>
    simp_all [Cell.position, Cell.count, Side.position] <;> exact Fin.ext (by omega)

/-- On the domain the abstraction by K is `abstractQ`: `one_step_sound` is the
K instance of `production_one_step_sound`. -/
theorem residual_abstraction (p : PairQ) (h : Domain p) :
    abstractBy (fun q => projectQ defaultsQ.zone q.lean) residual p = abstractQ p :=
  cell_ext _ _ (by rw [abstract_by_position, abstract_position p h])
    (by rw [abstract_by_count residual_rank_plant h, abstract_count p h])

/-- Early entry (RQ35 §6.4): the stored trace 1881/2048, 1241/2048, 819/2048 at
firmness 0 has rational counts K = 3, 1, 0, a decrement of two then one; the
countdown harness's production T there is 2, 1, 0 (`early_entry`), so T < K
at the start. Lean cannot bind the trace to production: the stored leans are
data here and production successors only by native evaluation. -/
theorem early_entry_trace :
    residual ⟨1881 / 2048, 0⟩ = 3 ∧ residual ⟨1241 / 2048, 0⟩ = 1 ∧
      residual ⟨819 / 2048, 0⟩ = 0 := by
  decide +kernel

/-- Late entry (RQ35 §6.4): the stored trace 1879/2048, 1241/2048, 1639/4096,
541/2048 at firmness 157/262144 has K = 2, 2, 1, 0, a decrement of zero first;
the harness's production T there is 3, 2, 1, 0 (`late_entry`), so T > K at the
start. Lean cannot bind the trace to production; the leans are data here. -/
theorem late_entry_trace :
    residual ⟨1879 / 2048, 157 / 262144⟩ = 2 ∧ residual ⟨1241 / 2048, 157 / 262144⟩ = 2 ∧
      residual ⟨1639 / 4096, 157 / 262144⟩ = 1 ∧ residual ⟨541 / 2048, 157 / 262144⟩ = 0 := by
  decide +kernel

open observer (Event History Candidates)
/-! ## RQ24: unpublished acts, the erased record and the compatible set -/

/-- The act an event carries, whatever its visibility. -/
def actOf : Event → Act
  | .Published a => a
  | .Unpublished a => a

/-- The erasure: the published subsequence, with no blank where a hidden act was. -/
def eraseQ : List Event → List Act
  | [] => []
  | .Published a :: rest => a :: eraseQ rest
  | .Unpublished _ :: rest => eraseQ rest

theorem erase_append (u v : List Event) : eraseQ (u ++ v) = eraseQ u ++ eraseQ v := by
  induction u with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [eraseQ, ih]

theorem erase_unpublished (w : List Act) : eraseQ (w.map Event.Unpublished) = [] := by
  induction w with
  | nil => rfl
  | cons a rest ih => simpa [eraseQ] using ih

theorem erase_published (w : List Act) : eraseQ (w.map Event.Published) = w := by
  induction w with
  | nil => rfl
  | cons a rest ih => simpa [eraseQ] using ih

theorem erase_length (u : List Event) : (eraseQ u).length ≤ u.length := by
  induction u with
  | nil => exact le_refl _
  | cons e rest ih => cases e <;> simp [eraseQ] <;> omega

/-- An act is admitted at a pre-act pair when it leads and its realized position
is the realization of its aim and pull from the pre-act projection. -/
def admittedQ (c : CurveQ) (p : PairQ) (a : Act) : Bool :=
  decide (a.weight = .Leading) &&
    decide (realizeP a.aim a.pull (projectQ c.zone p.lean) = some a.realized)

/-- The true run: every event habituates, published or not; `none` on an act
not admitted. -/
def liveQ (c : CurveQ) : PairQ → List Event → Option PairQ
  | p, [] => some p
  | p, e :: rest => if admittedQ c p (actOf e) then liveQ c (stepQ c p (actOf e)) rest else none

theorem liveQ_append (c : CurveQ) (p : PairQ) (u v : List Event) :
    liveQ c p (u ++ v) = (liveQ c p u).bind fun q => liveQ c q v := by
  induction u generalizing p with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, liveQ]
    split
    · exact ih _
    · rfl

/-- A hidden position is enabled when some admissible command realizes it:
from an extreme never the opposite extreme (RQ24 §2). -/
def enabledP : Position → Position → Bool
  | .Deficiency, .Excess => false
  | .Excess, .Deficiency => false
  | _, _ => true

theorem enabled_iff (l s : Position) :
    enabledP l s = true ↔ ∃ aim pull, realizeP aim pull l = some s := by
  constructor
  · intro h
    cases l <;> cases s <;> simp [enabledP] at h <;>
      first
        | exact ⟨.Deficiency, none, rfl⟩
        | exact ⟨.Mean, none, rfl⟩
        | exact ⟨.Excess, none, rfl⟩
  · rintro ⟨aim, pull, h⟩
    cases l <;> cases s <;> cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;>
      simp_all [realizeP, composeP, pulledP, enabledP]

theorem stepQ_congr (c : CurveQ) (p : PairQ) {a b : Act} (hr : a.realized = b.realized)
    (hw : a.weight = b.weight) : stepQ c p a = stepQ c p b := by
  simp [stepQ, hr, hw]

/-- The successors of one pair under every enabled hidden leading act. -/
def hiddenQ (c : CurveQ) (p : PairQ) : List PairQ :=
  [Position.Deficiency, .Mean, .Excess].flatMap fun s =>
    if enabledP (projectQ c.zone p.lean) s then [stepQ c p (unpulledQ s .Leading)] else []

theorem hidden_mem (c : CurveQ) (p q : PairQ) :
    q ∈ hiddenQ c p ↔ ∃ a : Act, admittedQ c p a = true ∧ stepQ c p a = q := by
  simp only [hiddenQ, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨s, -, hs⟩
    split at hs
    · rename_i en
      obtain ⟨aim, pull, hr⟩ := (enabled_iff _ _).mp en
      simp only [List.mem_singleton] at hs
      refine ⟨⟨aim, pull, s, .Leading⟩, ?_, ?_⟩
      · simp [admittedQ, hr]
      · rw [hs]; exact stepQ_congr c p rfl rfl
    · simp at hs
  · rintro ⟨a, ha, rfl⟩
    simp only [admittedQ, Bool.and_eq_true, decide_eq_true_eq] at ha
    have en : enabledP (projectQ c.zone p.lean) a.realized = true :=
      (enabled_iff _ _).mpr ⟨a.aim, a.pull, ha.2⟩
    refine ⟨a.realized, by cases a.realized <;> simp, ?_⟩
    rw [if_pos en, List.mem_singleton]
    exact stepQ_congr c p rfl ha.1

/-- H applied to a set. -/
def hiddenStepQ (c : CurveQ) (C : List PairQ) : List PairQ := C.flatMap (hiddenQ c)

/-- U≤k(C): the pairs reached from C by zero to k hidden leading acts. -/
def widenQ (c : CurveQ) (k : Nat) (C : List PairQ) : List PairQ :=
  (List.range (k + 1)).flatMap fun j => (hiddenStepQ c)^[j] C

theorem iterate_mem (c : CurveQ) (j : Nat) :
    ∀ (C : List PairQ) (q : PairQ), q ∈ (hiddenStepQ c)^[j] C ↔
      ∃ p ∈ C, ∃ h : List Act, h.length = j ∧ liveQ c p (h.map Event.Unpublished) = some q := by
  induction j with
  | zero =>
    intro C q
    simp only [Function.iterate_zero, id_eq, List.length_eq_zero_iff]
    constructor
    · intro hq; exact ⟨q, hq, [], rfl, rfl⟩
    · rintro ⟨p, hp, h, rfl, e⟩
      simp only [List.map_nil, liveQ, Option.some.injEq] at e
      exact e ▸ hp
  | succ j ih =>
    intro C q
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨m, hm, h, hl, e⟩
      obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨a, ha, rfl⟩ := (hidden_mem c p m).mp hm
      refine ⟨p, hp, a :: h, by simp [hl], ?_⟩
      simp only [List.map_cons, liveQ, actOf, ha, if_true]
      exact e
    · rintro ⟨p, hp, h, hl, e⟩
      cases h with
      | nil => simp at hl
      | cons a h =>
        simp only [List.map_cons, liveQ, actOf] at e
        split at e
        · rename_i ha
          refine ⟨stepQ c p a, List.mem_flatMap.mpr ⟨p, hp, (hidden_mem c p _).mpr ⟨a, ha, rfl⟩⟩,
            h, by simpa using hl, e⟩
        · simp at e

theorem widen_mem (c : CurveQ) (k : Nat) (C : List PairQ) (q : PairQ) :
    q ∈ widenQ c k C ↔
      ∃ p ∈ C, ∃ h : List Act, h.length ≤ k ∧ liveQ c p (h.map Event.Unpublished) = some q := by
  simp only [widenQ, List.mem_flatMap, List.mem_range, iterate_mem]
  constructor
  · rintro ⟨j, hj, p, hp, h, hl, e⟩
    exact ⟨p, hp, h, by omega, e⟩
  · rintro ⟨p, hp, h, hl, e⟩
    exact ⟨h.length, by omega, p, hp, h, rfl, e⟩

/-- One observation (Theorem CS): propagate through the admitted hidden words,
filter by the act's pre-state fiber, then habituate through the act. -/
def observeQ (c : CurveQ) (k : Nat) (C : List PairQ) (a : Act) : List PairQ :=
  ((widenQ c k C).filter fun m => admittedQ c m a).map fun m => stepQ c m a

/-- The compatible set at the cut after the last public act, at most `k` hidden
acts in each gap before a public act. -/
def compatibleQ (c : CurveQ) (k : Nat) : List PairQ → List Act → List PairQ
  | C, [] => C
  | C, a :: rest => compatibleQ c k (observeQ c k C a) rest

theorem observe_mem (c : CurveQ) (k : Nat) (C : List PairQ) (a : Act) (q : PairQ) :
    q ∈ observeQ c k C a ↔ ∃ m ∈ widenQ c k C, admittedQ c m a = true ∧ stepQ c m a = q := by
  simp [observeQ, List.mem_map, List.mem_filter, and_assoc]

/-- A history in blocks: each block a hidden word, then one public act. -/
def assemble : List (List Act × Act) → List Event
  | [] => []
  | (h, a) :: rest => h.map Event.Unpublished ++ Event.Published a :: assemble rest

theorem erase_assemble (bs : List (List Act × Act)) : eraseQ (assemble bs) = bs.map Prod.snd := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨h, a⟩ := b
    simp [assemble, erase_append, erase_unpublished, eraseQ, ih]

/-- The gap language of a per-gap bound `k`, cut after a public act: every gap,
the leading one included, holds at most `k` hidden acts. -/
def Gapped (k : Nat) (tr : List Event) : Prop :=
  ∃ bs : List (List Act × Act), (∀ b ∈ bs, b.1.length ≤ k) ∧ assemble bs = tr

theorem compatible_blocks (c : CurveQ) (k : Nat) :
    ∀ (rec : List Act) (C : List PairQ) (q : PairQ), q ∈ compatibleQ c k C rec ↔
      ∃ p ∈ C, ∃ bs : List (List Act × Act), (∀ b ∈ bs, b.1.length ≤ k) ∧
        bs.map Prod.snd = rec ∧ liveQ c p (assemble bs) = some q := by
  intro rec
  induction rec with
  | nil =>
    intro C q
    simp only [compatibleQ, List.map_eq_nil_iff]
    constructor
    · intro hq; exact ⟨q, hq, [], by simp, rfl, rfl⟩
    · rintro ⟨p, hp, bs, -, rfl, e⟩
      simp only [assemble, liveQ, Option.some.injEq] at e
      exact e ▸ hp
  | cons a rest ih =>
    intro C q
    simp only [compatibleQ]
    rw [ih]
    constructor
    · rintro ⟨p', hp', bs, hb, hm, e⟩
      obtain ⟨m, hm', ha, rfl⟩ := (observe_mem c k C a p').mp hp'
      obtain ⟨p, hp, h, hl, eh⟩ := (widen_mem c k C m).mp hm'
      refine ⟨p, hp, (h, a) :: bs, ?_, by simp [hm], ?_⟩
      · intro b hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hl
        · exact hb b hb'
      · simp only [assemble, liveQ_append, eh, Option.bind_some, liveQ, actOf, ha, if_true]
        exact e
    · rintro ⟨p, hp, bs, hb, hm, e⟩
      cases bs with
      | nil => simp at hm
      | cons b bs =>
        obtain ⟨h, a'⟩ := b
        simp only [List.map_cons, List.cons.injEq] at hm
        obtain ⟨rfl, hm⟩ := hm
        simp only [assemble, liveQ_append] at e
        cases eh : liveQ c p (h.map Event.Unpublished) with
        | none => rw [eh] at e; simp at e
        | some m =>
          rw [eh, Option.bind_some] at e
          simp only [liveQ, actOf] at e
          split at e
          · rename_i ha
            refine ⟨stepQ c m a', (observe_mem c k C a' _).mpr
              ⟨m, (widen_mem c k C m).mpr ⟨p, hp, h, hb (h, a') (by simp), eh⟩, ha, rfl⟩,
              bs, fun b hb' => hb b (List.mem_cons_of_mem _ hb'), hm, e⟩
          · simp at e

/-- Theorem CS: at every finite public prefix, a pair is in the compatible set
exactly when it is the endpoint of an admitted history from a member of the
initial set that obeys the gap language and erases to the prefix. Soundness is
the leftward direction, completeness the rightward. -/
theorem compatible_set_exact (c : CurveQ) (k : Nat) (C : List PairQ) (rec : List Act)
    (q : PairQ) :
    q ∈ compatibleQ c k C rec ↔
      ∃ p ∈ C, ∃ tr, Gapped k tr ∧ eraseQ tr = rec ∧ liveQ c p tr = some q := by
  rw [compatible_blocks]
  constructor
  · rintro ⟨p, hp, bs, hb, hm, e⟩
    exact ⟨p, hp, assemble bs, ⟨bs, hb, rfl⟩, by rw [erase_assemble, hm], e⟩
  · rintro ⟨p, hp, tr, ⟨bs, hb, rfl⟩, hm, e⟩
    exact ⟨p, hp, bs, hb, by rw [← erase_assemble, hm], e⟩

/-- The live gap language of a per-gap bound `k` (RQ38 §2.2): blocks of at most
`k` hidden acts, each closed by a public act, then a trailing live gap of at most
`k` hidden acts. The initial gap is the first block's, or the trailing gap when
no act is public. Unlike `Gapped`, which admits only traces ending at a public
act, it is prefix-closed (`gapped_live_prefix`). -/
def GappedLive (k : Nat) (tr : List Event) : Prop :=
  ∃ bs : List (List Act × Act), ∃ tail : List Act, (∀ b ∈ bs, b.1.length ≤ k) ∧
    tail.length ≤ k ∧ assemble bs ++ tail.map Event.Unpublished = tr

theorem gapped_live_of_gapped {k : Nat} {tr : List Event} (h : Gapped k tr) : GappedLive k tr := by
  obtain ⟨bs, hb, rfl⟩ := h
  exact ⟨bs, [], hb, by simp, by simp⟩

private theorem gapped_live_prefix_core (k : Nat) :
    ∀ (bs : List (List Act × Act)) (tail : List Act) (u v : List Event),
      (∀ b ∈ bs, b.1.length ≤ k) → tail.length ≤ k →
      assemble bs ++ tail.map Event.Unpublished = u ++ v → GappedLive k u := by
  intro bs
  induction bs with
  | nil =>
    intro tail u v _ ht e
    simp only [assemble, List.nil_append] at e
    have hp : u <+: tail.map Event.Unpublished := ⟨v, e.symm⟩
    refine ⟨[], tail.take u.length, by simp, by rw [List.length_take]; omega, ?_⟩
    rw [assemble, List.nil_append, List.map_take]
    exact (List.prefix_iff_eq_take.mp hp).symm
  | cons b bs ih =>
    obtain ⟨h, a⟩ := b
    intro tail u v hb ht e
    have hh : h.length ≤ k := hb (h, a) List.mem_cons_self
    simp only [assemble, List.append_assoc, List.cons_append] at e
    rcases List.append_eq_append_iff.mp e with ⟨a', rfl, hr⟩ | ⟨c', hc, -⟩
    · cases a' with
      | nil => exact ⟨[], h, by simp, hh, by simp [assemble]⟩
      | cons x a' =>
        simp only [List.cons_append, List.cons.injEq] at hr
        obtain ⟨rfl, hr⟩ := hr
        obtain ⟨bs', tail', hb', ht', e'⟩ :=
          ih tail a' v (fun b' m => hb b' (List.mem_cons_of_mem _ m)) ht hr
        refine ⟨(h, a) :: bs', tail', ?_, ht', ?_⟩
        · intro b' m
          rcases List.mem_cons.mp m with rfl | m
          · exact hh
          · exact hb' b' m
        · simp [assemble, e']
    · have hp : u <+: h.map Event.Unpublished := ⟨c', hc.symm⟩
      refine ⟨[], h.take u.length, by simp, by rw [List.length_take]; omega, ?_⟩
      rw [assemble, List.nil_append, List.map_take]
      exact (List.prefix_iff_eq_take.mp hp).symm

/-- `GappedLive k` is prefix-closed: every prefix of an admitted history is
admitted, so a live query between publications is inside the language. -/
theorem gapped_live_prefix {k : Nat} {u v : List Event} (h : GappedLive k (u ++ v)) :
    GappedLive k u := by
  obtain ⟨bs, tail, hb, ht, e⟩ := h
  exact gapped_live_prefix_core k bs tail u v hb ht e

/-- The live estimate (RQ38 §2.2): the boundary estimate after the last public
act, widened once by the admitted current gap. It is never widened again: a
second `widenQ` would admit up to 2k hidden acts in the trailing gap. -/
def liveSetQ (c : CurveQ) (k : Nat) (C : List PairQ) (rec : List Act) : List PairQ :=
  widenQ c k (compatibleQ c k C rec)

/-- `live_set_exact` (RQ38 Theorem R1 at the live boundary): a pair is in the live
estimate exactly when it ends an admitted history from a member of the initial
set that obeys `GappedLive k` and erases to the record. Exactness is conditional
on the declared language: a history outside it can share the record and end
outside the set, and a nonempty estimate is not evidence that the language was
obeyed. -/
theorem live_set_exact (c : CurveQ) (k : Nat) (C : List PairQ) (rec : List Act) (q : PairQ) :
    q ∈ liveSetQ c k C rec ↔
      ∃ p ∈ C, ∃ tr, GappedLive k tr ∧ eraseQ tr = rec ∧ liveQ c p tr = some q := by
  unfold liveSetQ
  rw [widen_mem]
  constructor
  · rintro ⟨m, hm, h, hl, e⟩
    obtain ⟨p, hp, bs, hb, hrec, em⟩ := (compatible_blocks c k rec C m).mp hm
    refine ⟨p, hp, assemble bs ++ h.map Event.Unpublished, ⟨bs, h, hb, hl, rfl⟩, ?_, ?_⟩
    · rw [erase_append, erase_assemble, erase_unpublished, List.append_nil, hrec]
    · rw [liveQ_append, em, Option.bind_some, e]
  · rintro ⟨p, hp, tr, ⟨bs, h, hb, hl, rfl⟩, hrec, e⟩
    rw [liveQ_append] at e
    rw [erase_append, erase_assemble, erase_unpublished, List.append_nil] at hrec
    cases em : liveQ c p (assemble bs) with
    | none => rw [em] at e; simp at e
    | some m =>
      rw [em, Option.bind_some] at e
      exact ⟨m, (compatible_blocks c k rec C m).mpr ⟨p, hp, bs, hb, hrec, em⟩, h, hl, e⟩

theorem compatible_append (c : CurveQ) (k : Nat) :
    ∀ (u v : List Act) (C : List PairQ),
      compatibleQ c k C (u ++ v) = compatibleQ c k (compatibleQ c k C u) v := by
  intro u
  induction u with
  | nil => intro v C; rfl
  | cons a u ih => intro v C; exact ih v _

theorem assemble_public (bs : List (List Act × Act)) (hb : ∀ b ∈ bs, b.1.length ≤ 0) :
    assemble bs = (bs.map Prod.snd).map Event.Published := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨h, a⟩ := b
    have : h = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (hb (h, a) (by simp)))
    subst this
    simp [assemble, ih fun b hb' => hb b (List.mem_cons_of_mem _ hb')]

/-- The fully public case: with no hidden act admitted, the compatible set is
the image of the initial set under the public run. -/
theorem compatible_public (c : CurveQ) (C : List PairQ) (rec : List Act) (q : PairQ) :
    q ∈ compatibleQ c 0 C rec ↔ ∃ p ∈ C, liveQ c p (rec.map Event.Published) = some q := by
  rw [compatible_blocks]
  constructor
  · rintro ⟨p, hp, bs, hb, rfl, e⟩
    exact ⟨p, hp, by rw [← assemble_public bs hb]; exact e⟩
  · rintro ⟨p, hp, e⟩
    refine ⟨p, hp, rec.map fun a => ([], a), by simp, by simp, ?_⟩
    rw [assemble_public _ (by simp)]
    simpa using e

/-- A public word read from commands and their realized positions, at the
leading weight. -/
def publicActs : List Command → List Position → List Act
  | cmd :: cs, y :: ys => ⟨cmd.aim, cmd.pull, y, .Leading⟩ :: publicActs cs ys
  | _, _ => []

theorem replay_live (c : CurveQ) :
    ∀ (cmds : List Command) (p : PairQ) (ys : List Position) (q : PairQ),
      replayQ c p cmds = some (ys, q) ↔
        ys.length = cmds.length ∧ liveQ c p ((publicActs cmds ys).map Event.Published) = some q := by
  intro cmds
  induction cmds with
  | nil =>
    intro p ys q
    cases ys <;> simp [replayQ, publicActs, liveQ, eq_comm]
  | cons cmd rest ih =>
    intro p ys q
    cases ys with
    | nil =>
      simp only [replayQ, publicActs, List.length_nil, List.length_cons]
      constructor
      · intro h; split at h <;> [simp at h; (split at h <;> simp at h)]
      · rintro ⟨h, -⟩; omega
    | cons y ys =>
      simp only [replayQ, publicActs, List.map_cons, liveQ, actOf, admittedQ, decide_true,
        Bool.true_and, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · intro h
        split at h; · simp at h
        rename_i y' hy
        split at h; · simp at h
        rename_i ys' q' hr
        simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨hl, e⟩ := (ih _ _ _).mp hr
        exact ⟨hl, by simp [hy, e]⟩
      · rintro ⟨hl, e⟩
        split at e
        · rename_i hy
          have hy' : realizeP cmd.aim cmd.pull (projectQ c.zone p.lean) = some y := by
            simpa using hy
          rw [hy']
          simp only
          rw [((ih _ _ _).mpr ⟨hl, e⟩)]
        · simp at e

/-- O1 recovered: with no hidden act, the compatible set from one initial pair
over a public word of commands and outcomes holds exactly the replay's endpoint. -/
theorem public_set_is_replay (c : CurveQ) (p : PairQ) (cmds : List Command)
    (ys : List Position) (hl : ys.length = cmds.length) (q : PairQ) :
    q ∈ compatibleQ c 0 [p] (publicActs cmds ys) ↔ replayQ c p cmds = some (ys, q) := by
  rw [compatible_public, replay_live]
  simp [hl]

/-! ## RQ24: the fixed adviser, restated -/

/-- The active aim `τέλος ⊕ ἕλξις`: a pull on an extreme aim gives none. -/
def intendedP (a : Act) : Option Position :=
  match a.pull, a.aim with
  | none, aim => some aim
  | some d, .Mean => some (pulledP (some d))
  | some _, _ => none

def contraryPos : Position → Position
  | .Deficiency => .Excess
  | .Mean => .Mean
  | .Excess => .Deficiency

/-- `ἀποκαλύπτειν`: a mean aim discloses its realized position, an extreme aim
realizing the mean the contrary extreme, anything else nothing. -/
def discloseP (a : Act) : Option Position :=
  match intendedP a with
  | none => none
  | some .Mean => some a.realized
  | some e => if a.realized = .Mean then some (contraryPos e) else none

/-- The first disclosure among the newest `n` acts, newest first; every act
scanned spends the window. -/
def disclosureP : Nat → List Act → Option Position
  | 0, _ => none
  | _, [] => none
  | n + 1, a :: rest =>
    match discloseP a with
    | some x => some x
    | none => disclosureP n rest

def pullAgainst : Option Position → Option Direction
  | some .Excess => some .Lower
  | some .Deficiency => some .Raise
  | _ => none

/-- The fixed adviser (R-14): window three, the first disclosure, the mean aim
with the contrary pull. It never reads the present lean. -/
def adviseP (record : List Act) : Command :=
  ⟨.Mean, pullAgainst (disclosureP 3 record.reverse)⟩

/-- R0, as the adviser reads it: whatever an admitted act discloses is its
pre-act projection, whatever hidden acts came before. The realization table
alone; no input is reconstructed. -/
theorem disclosure_pre_act (l : Position) (a : Act) (e : Position)
    (hr : realizeP a.aim a.pull l = some a.realized) (hd : discloseP a = some e) : l = e := by
  obtain ⟨aim, pull, y, w⟩ := a
  cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;> cases y <;> cases l <;> cases e <;>
    simp_all [realizeP, composeP, pulledP, discloseP, intendedP, contraryPos]

/-- R0, the unpulled form: an unpulled mean act realizes exactly its pre-act
projection. -/
theorem r0_unpulled (l e : Position) : realizeP .Mean none l = some e ↔ l = e := by
  cases l <;> cases e <;> simp [realizeP, composeP, pulledP]

/-- The side a pull is contrary to. -/
def pullSide : Direction → Position
  | .Lower => .Excess
  | .Raise => .Deficiency

/-- R0, the pulled form: a mean act pulled u realizes the mean exactly when the
pre-act projection is −u. -/
theorem r0_pulled (l : Position) (u : Direction) :
    realizeP .Mean (some u) l = some .Mean ↔ l = pullSide u := by
  cases l <;> cases u <;> simp [realizeP, composeP, pulledP, pullSide]

/-- R1: an unpulled mean act realizing e leaves the post-act projection e, at
either weight. -/
theorem r1_unpulled_preserves (p : PairQ) (h : Domain p) (e : Position) (w : Weight)
    (he : projectQ defaultsQ.zone p.lean = e) :
    projectQ defaultsQ.zone (stepQ defaultsQ p ⟨.Mean, none, e, w⟩).lean = e := by
  obtain ⟨r0, r1⟩ := clampQ_mem (((defaultsQ.base - defaultsQ.floor) * (1 - p.firmness) +
    defaultsQ.floor) * weightQ defaultsQ w)
  obtain ⟨l0, l1⟩ := abs_le.mp h.lean
  have hs : (stepQ defaultsQ p ⟨.Mean, none, e, w⟩).lean =
      p.lean + rateQ defaultsQ p.firmness w * (targetQ e - p.lean) := rfl
  rw [hs]
  simp only [rateQ] at *
  cases e
  · have hl := (project_deficiency_iff _ _ (by norm_num [zone_defaults])).mp he
    rw [zone_defaults] at hl
    apply (project_deficiency_iff _ _ (by norm_num [zone_defaults])).mpr
    rw [zone_defaults]; simp only [targetQ]; nlinarith
  · have hl := (project_mean_iff _ _).mp he
    rw [zone_defaults] at hl
    obtain ⟨m0, m1⟩ := abs_le.mp hl
    apply (project_mean_iff _ _).mpr
    rw [zone_defaults]; simp only [targetQ]
    apply abs_le.mpr; constructor <;> nlinarith
  · have hl := (project_excess_iff _ _).mp he
    rw [zone_defaults] at hl
    apply (project_excess_iff _ _).mpr
    rw [zone_defaults]; simp only [targetQ]; nlinarith

/-- The sign of the side a pull is contrary to. -/
def pullSign : Direction → ℚ
  | .Lower => 1
  | .Raise => -1

/-- R2: a mean act pulled u that realizes the mean keeps the firmness and leaves
the lean on the side −u, strictly beyond 0.264 and at most 0.98 in magnitude, so
its post-act projection is not fixed (`r2_both_reachable`). -/
theorem r2_pulled_enclosure (p : PairQ) (h : Domain p) (u : Direction)
    (hp : projectQ defaultsQ.zone p.lean = pullSide u) :
    (stepQ defaultsQ p ⟨.Mean, some u, .Mean, .Leading⟩).firmness = p.firmness ∧
      33 / 125 < pullSign u * (stepQ defaultsQ p ⟨.Mean, some u, .Mean, .Leading⟩).lean ∧
      pullSign u * (stepQ defaultsQ p ⟨.Mean, some u, .Mean, .Leading⟩).lean ≤ 49 / 50 := by
  have hx : projectQ defaultsQ.zone p.lean ≠ .Mean := by rw [hp]; cases u <;> simp [pullSide]
  obtain ⟨el, ef⟩ := mean_success_step defaultsQ p ⟨.Mean, some u, .Mean, .Leading⟩ rfl rfl hx
  obtain ⟨rl, rh⟩ := defaults_rate p.firmness .Leading h.floor h.ceiling
  simp only [weightQ, defaultsQ, mul_one] at rl rh
  have rl' : 1 / 50 ≤ rateQ defaultsQ p.firmness .Leading := by simpa [defaultsQ] using rl
  have rh' : rateQ defaultsQ p.firmness .Leading ≤ 17 / 50 := by simpa [defaultsQ] using rh
  obtain ⟨l0, l1⟩ := abs_le.mp h.lean
  refine ⟨ef, ?_, ?_⟩ <;> rw [el] <;> cases u
  · have hl := (project_excess_iff _ _).mp hp; rw [zone_defaults] at hl; simp only [pullSign]; nlinarith
  · have hl := (project_deficiency_iff _ _ (by norm_num [zone_defaults])).mp hp
    rw [zone_defaults] at hl; simp only [pullSign]; nlinarith
  · have hl := (project_excess_iff _ _).mp hp; rw [zone_defaults] at hl; simp only [pullSign]; nlinarith
  · have hl := (project_deficiency_iff _ _ (by norm_num [zone_defaults])).mp hp
    rw [zone_defaults] at hl; simp only [pullSign]; nlinarith

/-! ## RQ24: one isolated gap (G1) and the extreme allowance (A1) -/

/-- At the defaults and the leading weight the step in closed form: the rate
(17 − 16σ)/50, the gain 3/10 on a like act and 0 on an unlike one. -/
theorem step_leading (p : PairQ) (h0 : 0 ≤ p.firmness) (h1 : p.firmness ≤ 1) (a : Act)
    (hw : a.weight = .Leading) :
    (stepQ defaultsQ p a).lean =
        p.lean + (17 - 16 * p.firmness) / 50 * (targetQ a.realized - p.lean) ∧
      (stepQ defaultsQ p a).firmness = if projectQ (2 / 5) p.lean = a.realized then
        p.firmness + 3 / 10 * (1 - p.firmness) else p.firmness := by
  constructor
  · show p.lean + rateQ defaultsQ p.firmness a.weight * _ = _
    rw [hw, rate_leading _ h0 h1]
  · show p.firmness + gainQ defaultsQ a.weight
      (decide (projectQ defaultsQ.zone p.lean = a.realized)) * (1 - p.firmness) = _
    rw [hw, zone_defaults]
    by_cases hl : projectQ (2 / 5) p.lean = a.realized
    · simp only [hl, decide_true, if_true, gainQ, weightQ, defaultsQ, clampQ]; norm_num
    · simp only [hl, decide_false, if_false, gainQ, weightQ, defaultsQ, clampQ]; norm_num

private theorem admitted_enabled {c : CurveQ} {z : PairQ} {a : Act} (h : admittedQ c z a = true) :
    a.weight = .Leading ∧ enabledP (projectQ c.zone z.lean) a.realized = true := by
  simp only [admittedQ, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, (enabled_iff _ _).mpr ⟨a.aim, a.pull, h.2⟩⟩

/-- A pair reached from p by zero or one hidden leading act, in closed form. -/
theorem gap_one_mem (p z : PairQ) (h : Domain p) (hz : z ∈ widenQ defaultsQ 1 [p]) :
    z = p ∨ ∃ s, enabledP (projectQ (2 / 5) p.lean) s = true ∧
      z = ⟨p.lean + (17 - 16 * p.firmness) / 50 * (targetQ s - p.lean),
        if projectQ (2 / 5) p.lean = s then p.firmness + 3 / 10 * (1 - p.firmness)
        else p.firmness⟩ := by
  obtain ⟨p', hp', w, hw, e⟩ := (widen_mem _ _ _ _).mp hz
  rw [List.mem_singleton] at hp'; subst hp'
  match w, hw with
  | [], _ => left; simpa [liveQ] using e.symm
  | [a], _ =>
    right
    simp only [List.map_cons, List.map_nil, liveQ, actOf] at e
    split at e
    · rename_i ha
      obtain ⟨hw', en⟩ := admitted_enabled ha
      simp only [Option.some.injEq] at e
      refine ⟨a.realized, by rw [← zone_defaults]; exact en, ?_⟩
      obtain ⟨el, ef⟩ := step_leading p' h.floor h.ceiling a hw'
      rw [← e]
      cases hq : stepQ defaultsQ p' a
      rw [hq] at el ef
      simp only at el ef
      rw [el, ef]
    · simp at e

private theorem gap_one_domain (p z : PairQ) (h : Domain p) (hz : z ∈ widenQ defaultsQ 1 [p]) :
    0 ≤ z.firmness ∧ z.firmness ≤ 1 := by
  have f0 := h.floor; have f1 := h.ceiling
  rcases gap_one_mem _ z h hz with rfl | ⟨s, -, rfl⟩
  · exact ⟨f0, f1⟩
  · dsimp only; split <;> constructor <;> nlinarith

set_option maxHeartbeats 2000000 in
/-- G1: from an exactly known pair, zero or one hidden leading act, then one
public leading act and its habituation: any two compatible post-observation
leans lie within 2r(1 − r) of each other, r the rate at the known pair. -/
theorem g1_one_gap (p : PairQ) (h : Domain p) (x y : PairQ) (hx : x ∈ widenQ defaultsQ 1 [p])
    (hy : y ∈ widenQ defaultsQ 1 [p]) (a : Act) (ax : admittedQ defaultsQ x a = true)
    (ay : admittedQ defaultsQ y a = true) :
    |(stepQ defaultsQ x a).lean - (stepQ defaultsQ y a).lean| ≤
      2 * rateQ defaultsQ p.firmness .Leading * (1 - rateQ defaultsQ p.firmness .Leading) := by
  have f0 := h.floor; have f1 := h.ceiling
  obtain ⟨l0, l1⟩ := abs_le.mp h.lean
  rw [rate_leading _ f0 f1]
  have hw : a.weight = .Leading := (admitted_enabled ax).1
  suffices key : ∃ lo hi : ℚ,
      hi - lo ≤ 2 * ((17 - 16 * p.firmness) / 50) * (1 - (17 - 16 * p.firmness) / 50) ∧
      ∀ z ∈ widenQ defaultsQ 1 [p], admittedQ defaultsQ z a = true →
        lo ≤ (stepQ defaultsQ z a).lean ∧ (stepQ defaultsQ z a).lean ≤ hi by
    obtain ⟨lo, hi, hwid, hz⟩ := key
    obtain ⟨a1, a2⟩ := hz x hx ax
    obtain ⟨b1, b2⟩ := hz y hy ay
    rw [abs_le]; constructor <;> linarith
  -- Post-act lean of a candidate, and what its admission says.
  have post : ∀ z ∈ widenQ defaultsQ 1 [p], admittedQ defaultsQ z a = true →
      (stepQ defaultsQ z a).lean =
        z.lean + (17 - 16 * z.firmness) / 50 * (targetQ a.realized - z.lean) ∧
      enabledP (projectQ (2 / 5) z.lean) a.realized = true := by
    intro z hz az
    obtain ⟨zf0, zf1⟩ := gap_one_domain p z h hz
    exact ⟨(step_leading z zf0 zf1 a hw).1, by rw [← zone_defaults]; exact (admitted_enabled az).2⟩
  obtain ⟨l, f⟩ := p
  dsimp only at f0 f1 l0 l1 post ⊢
  have r0 : 1 / 50 ≤ ((17 - 16 * f) / 50) := by linarith
  have r1 : ((17 - 16 * f) / 50) ≤ 17 / 50 := by linarith
  have fm : 0 ≤ f * (1 - f) := mul_nonneg f0 (by linarith)
  by_cases hE : 2 / 5 < l
  · have pE : projectQ (2 / 5) l = .Excess := (project_excess_iff _ _).mpr hE
    cases hy' : a.realized
    · -- only the hidden mean candidate can realize −1
      refine ⟨l + ((17 - 16 * f) / 50) * (0 - l) + ((17 - 16 * f) / 50) * (-1 - (l + ((17 - 16 * f) / 50) * (0 - l))),
        l + ((17 - 16 * f) / 50) * (0 - l) + ((17 - 16 * f) / 50) * (-1 - (l + ((17 - 16 * f) / 50) * (0 - l))), by nlinarith, ?_⟩
      intro z hz az
      obtain ⟨ep, en⟩ := post z hz az
      rw [ep, hy']
      rw [hy'] at en
      rcases gap_one_mem _ z h hz with rfl | ⟨s, hs, rfl⟩
      · rw [pE] at en; simp [enabledP] at en
      · rw [pE] at hs
        cases s
        · simp [enabledP] at hs
        · simp only [pE, reduceCtorEq, if_false, targetQ]; constructor <;> nlinarith
        · exfalso
          simp only [targetQ] at en
          rw [(project_excess_iff _ _).mpr (by nlinarith)] at en
          simp [enabledP] at en
    all_goals
      refine ⟨l + ((17 - 16 * f) / 50) * (0 - l) + ((17 - 16 * f) / 50) * (targetQ a.realized - (l + ((17 - 16 * f) / 50) * (0 - l))),
        l + ((17 - 16 * f) / 50) * (1 - l) + (17 - 16 * (f + 3 / 10 * (1 - f))) / 50 * (targetQ a.realized - (l + ((17 - 16 * f) / 50) * (1 - l))), ?_, ?_⟩
      · rw [hy']; simp only [targetQ]; nlinarith [mul_nonneg (sub_nonneg.mpr l1)
          (sub_nonneg.mpr r0), mul_nonneg (sub_nonneg.mpr r0) (sub_nonneg.mpr r1)]
      intro z hz az
      obtain ⟨ep, en⟩ := post z hz az
      rw [ep, hy']
      rcases gap_one_mem _ z h hz with rfl | ⟨s, hs, rfl⟩
      · simp only [targetQ]
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr l1) (sub_nonneg.mpr r0),
          mul_nonneg (sub_nonneg.mpr hE.le) (sub_nonneg.mpr r0)]
      · rw [pE] at hs
        cases s
        · simp [enabledP] at hs
        · simp only [pE, reduceCtorEq, if_false, targetQ]; constructor <;> nlinarith
        · simp only [pE, if_true, targetQ]
          constructor <;> nlinarith
  by_cases hD : l < -(2 / 5)
  · have pD : projectQ (2 / 5) l = .Deficiency :=
      (project_deficiency_iff _ _ (by norm_num)).mpr hD
    cases hy' : a.realized
    rotate_left 2
    · refine ⟨l + ((17 - 16 * f) / 50) * (0 - l) + ((17 - 16 * f) / 50) * (1 - (l + ((17 - 16 * f) / 50) * (0 - l))),
        l + ((17 - 16 * f) / 50) * (0 - l) + ((17 - 16 * f) / 50) * (1 - (l + ((17 - 16 * f) / 50) * (0 - l))), by nlinarith, ?_⟩
      intro z hz az
      obtain ⟨ep, en⟩ := post z hz az
      rw [ep, hy']
      rw [hy'] at en
      rcases gap_one_mem _ z h hz with rfl | ⟨s, hs, rfl⟩
      · rw [pD] at en; simp [enabledP] at en
      · rw [pD] at hs
        cases s
        · exfalso
          simp only [targetQ] at en
          rw [(project_deficiency_iff _ _ (by norm_num)).mpr (by nlinarith)] at en
          simp [enabledP] at en
        · simp only [pD, reduceCtorEq, if_false, targetQ]; constructor <;> nlinarith
        · simp [enabledP] at hs
    all_goals
      refine ⟨l + ((17 - 16 * f) / 50) * (-1 - l) + (17 - 16 * (f + 3 / 10 * (1 - f))) / 50 * (targetQ a.realized - (l + ((17 - 16 * f) / 50) * (-1 - l))),
        l + ((17 - 16 * f) / 50) * (0 - l) + ((17 - 16 * f) / 50) * (targetQ a.realized - (l + ((17 - 16 * f) / 50) * (0 - l))), ?_, ?_⟩
      · rw [hy']; simp only [targetQ]; nlinarith [mul_nonneg (sub_nonneg.mpr l0)
          (sub_nonneg.mpr r0), mul_nonneg (sub_nonneg.mpr r0) (sub_nonneg.mpr r1)]
      intro z hz az
      obtain ⟨ep, en⟩ := post z hz az
      rw [ep, hy']
      rcases gap_one_mem _ z h hz with rfl | ⟨s, hs, rfl⟩
      · simp only [targetQ]
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr l0) (sub_nonneg.mpr r0),
          mul_nonneg (neg_nonneg.mpr (by linarith : l + 2 / 5 ≤ 0)) (sub_nonneg.mpr r0)]
      · rw [pD] at hs
        cases s
        · simp only [pD, if_true, targetQ]
          constructor <;> nlinarith
        · simp only [pD, reduceCtorEq, if_false, targetQ]; constructor <;> nlinarith
        · simp [enabledP] at hs
  · -- the neutral cell: every candidate within tr of t²l + ((17 - 16 * f) / 50)·y
    have hM : |l| ≤ 2 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨m0, m1⟩ := abs_le.mp hM
    have pM : projectQ (2 / 5) l = .Mean := (project_mean_iff _ _).mpr hM
    have g0 : 0 ≤ 1 - f := by linarith
    have t0 : 0 ≤ 1 - (17 - 16 * f) / 50 := by linarith
    have hA : 0 ≤ (1 - f) * (1 - (17 - 16 * f) / 50) * (2 / 5 - l) :=
      mul_nonneg (mul_nonneg g0 t0) (by linarith)
    have hB : 0 ≤ (1 - f) * (1 - (17 - 16 * f) / 50) * (l + 2 / 5) :=
      mul_nonneg (mul_nonneg g0 t0) (by linarith)
    have hC : 0 ≤ (1 - f) * ((17 - 16 * f) / 50) := mul_nonneg g0 (by linarith)
    have hD : 0 ≤ (1 - (17 - 16 * f) / 50 - 33 / 50) * ((17 - 16 * f) / 50) :=
      mul_nonneg (by linarith) (by linarith)
    have hF : 0 ≤ (1 - (17 - 16 * f) / 50) * ((17 - 16 * f) / 50) * (1 - l) :=
      mul_nonneg (mul_nonneg t0 (by linarith)) (by linarith)
    have hG : 0 ≤ (1 - (17 - 16 * f) / 50) * ((17 - 16 * f) / 50) * (1 + l) :=
      mul_nonneg (mul_nonneg t0 (by linarith)) (by linarith)
    cases hy' : a.realized <;>
    refine ⟨(1 - ((17 - 16 * f) / 50)) * ((1 - ((17 - 16 * f) / 50)) * l) -
        (1 - ((17 - 16 * f) / 50)) * ((17 - 16 * f) / 50) + ((17 - 16 * f) / 50) * targetQ a.realized,
      (1 - ((17 - 16 * f) / 50)) * ((1 - ((17 - 16 * f) / 50)) * l) +
        (1 - ((17 - 16 * f) / 50)) * ((17 - 16 * f) / 50) + ((17 - 16 * f) / 50) * targetQ a.realized,
      by nlinarith, ?_⟩ <;>
    intro z hz az <;>
    obtain ⟨ep, -⟩ := post z hz az <;>
    rw [ep, hy'] <;>
    rcases gap_one_mem _ z h hz with rfl | ⟨s, -, rfl⟩ <;>
    (try cases s) <;>
    simp only [pM, reduceCtorEq, if_false, if_true, targetQ] <;>
    constructor <;> nlinarith

/-- G1's bound at the defaults: 2r(1 − r) is at most 0.4488, its value at the
base rate 17/50. -/
theorem g1_bound (f : ℚ) (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    2 * rateQ defaultsQ f .Leading * (1 - rateQ defaultsQ f .Leading) ≤ 561 / 1250 := by
  rw [rate_leading f h0 h1]; nlinarith

/-- At the defaults any weight's rate lies in [0, (17 − 16σ)/50]. -/
private theorem rate_within (f : ℚ) (w : Weight) (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    0 ≤ rateQ defaultsQ f w ∧ rateQ defaultsQ f w ≤ (17 - 16 * f) / 50 := by
  obtain ⟨-, rh⟩ := defaults_rate f w h0 h1
  cases w
  · rw [rate_leading f h0 h1]; constructor <;> linarith
  · have e : rateQ defaultsQ f .Support = (17 - 16 * f) / 100 := by
      show clampQ (((17 / 50 - 1 / 50) * (1 - f) + 1 / 50) * (1 / 2)) = _
      unfold clampQ
      rw [if_neg (by nlinarith), if_neg (by nlinarith)]
      ring
    rw [e]; constructor <;> linarith

/-- A1: an unpulled mean leading act that discloses the excess keeps it through
any one further act of either weight, by more than 47/12500, whatever the
earlier history and firmness: after the hidden act the lean exceeds
G(r) = (2/5 + 3r/5)(497/500 − 7r/10) ≥ G(1/50) = 5047/12500. The contrary pull
then still realizes the mean. -/
theorem a1_excess (p : PairQ) (h : Domain p) (hp : projectQ defaultsQ.zone p.lean = .Excess)
    (a : Act) (en : enabledP (projectQ defaultsQ.zone
      (stepQ defaultsQ p ⟨.Mean, none, .Excess, .Leading⟩).lean) a.realized = true) :
    2 / 5 + 47 / 12500 < (stepQ defaultsQ (stepQ defaultsQ p ⟨.Mean, none, .Excess, .Leading⟩) a).lean ∧
      realizeP .Mean (some .Lower) (projectQ defaultsQ.zone
        (stepQ defaultsQ (stepQ defaultsQ p ⟨.Mean, none, .Excess, .Leading⟩) a).lean) = some .Mean := by
  have f0 := h.floor; have f1 := h.ceiling
  obtain ⟨l0, l1⟩ := abs_le.mp h.lean
  have qE := r1_unpulled_preserves p h .Excess .Leading hp
  have hl : 2 / 5 < p.lean := by rw [← zone_defaults]; exact (project_excess_iff _ _).mp hp
  obtain ⟨el, ef⟩ := step_leading p f0 f1 ⟨.Mean, none, .Excess, .Leading⟩ rfl
  rw [zone_defaults] at hp
  simp only [hp, if_true, targetQ] at el ef
  have key : 2 / 5 + 47 / 12500 <
      (stepQ defaultsQ (stepQ defaultsQ p ⟨.Mean, none, .Excess, .Leading⟩) a).lean := by
    cases hq : stepQ defaultsQ p ⟨.Mean, none, .Excess, .Leading⟩ with
    | mk ql qf =>
      rw [hq] at el ef qE en
      simp only at el ef qE en
      rw [qE] at en
      obtain ⟨w0, w1⟩ := rate_within qf a.weight (by rw [ef]; nlinarith) (by rw [ef]; nlinarith)
      have hs : (stepQ defaultsQ ⟨ql, qf⟩ a).lean =
          ql + rateQ defaultsQ qf a.weight * (targetQ a.realized - ql) := rfl
      rw [hs]
      set r := (17 - 16 * p.firmness) / 50 with hr
      have r0 : 1 / 50 ≤ r := by rw [hr]; linarith
      have r1 : r ≤ 17 / 50 := by rw [hr]; linarith
      have hq' : 2 / 5 + 3 * r / 5 < ql := by rw [el]; nlinarith
      have hrs : (17 - 16 * qf) / 50 = 7 / 10 * r + 3 / 500 := by rw [ef, hr]; ring
      rw [hrs] at w1
      have ql1 : ql ≤ 1 := by rw [el]; nlinarith
      have g : 5047 / 12500 ≤ (2 / 5 + 3 * r / 5) * (497 / 500 - 7 * r / 10) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr r0) (by linarith : (0 : ℚ) ≤ 77 / 250 - 21 * r / 50)]
      cases hy : a.realized
      · rw [hy] at en; simp [enabledP] at en
      · simp only [targetQ]
        have m : (1 - (7 / 10 * r + 3 / 500)) * ql ≤ ql + rateQ defaultsQ qf a.weight * (0 - ql) := by
          nlinarith
        have m' : (1 - (7 / 10 * r + 3 / 500)) * (2 / 5 + 3 * r / 5) <
            (1 - (7 / 10 * r + 3 / 500)) * ql :=
          mul_lt_mul_of_pos_left hq' (by linarith)
        nlinarith
      · simp only [targetQ]; nlinarith
  refine ⟨key, ?_⟩
  rw [(project_excess_iff _ _).mpr (by rw [zone_defaults]; linarith)]
  rfl

/-- A1 on the deficient side, by the same factorization. -/
theorem a1_deficiency (p : PairQ) (h : Domain p)
    (hp : projectQ defaultsQ.zone p.lean = .Deficiency) (a : Act)
    (en : enabledP (projectQ defaultsQ.zone
      (stepQ defaultsQ p ⟨.Mean, none, .Deficiency, .Leading⟩).lean) a.realized = true) :
    (stepQ defaultsQ (stepQ defaultsQ p ⟨.Mean, none, .Deficiency, .Leading⟩) a).lean <
        -(2 / 5 + 47 / 12500) ∧
      realizeP .Mean (some .Raise) (projectQ defaultsQ.zone
        (stepQ defaultsQ (stepQ defaultsQ p ⟨.Mean, none, .Deficiency, .Leading⟩) a).lean) =
          some .Mean := by
  have f0 := h.floor; have f1 := h.ceiling
  obtain ⟨l0, l1⟩ := abs_le.mp h.lean
  have qD := r1_unpulled_preserves p h .Deficiency .Leading hp
  have hl : p.lean < -(2 / 5) := by
    rw [← zone_defaults]; exact (project_deficiency_iff _ _ (by norm_num [zone_defaults])).mp hp
  obtain ⟨el, ef⟩ := step_leading p f0 f1 ⟨.Mean, none, .Deficiency, .Leading⟩ rfl
  rw [zone_defaults] at hp
  simp only [hp, if_true, targetQ] at el ef
  have key : (stepQ defaultsQ (stepQ defaultsQ p ⟨.Mean, none, .Deficiency, .Leading⟩) a).lean <
      -(2 / 5 + 47 / 12500) := by
    cases hq : stepQ defaultsQ p ⟨.Mean, none, .Deficiency, .Leading⟩ with
    | mk ql qf =>
      rw [hq] at el ef qD en
      simp only at el ef qD en
      rw [qD] at en
      obtain ⟨w0, w1⟩ := rate_within qf a.weight (by rw [ef]; nlinarith) (by rw [ef]; nlinarith)
      have hs : (stepQ defaultsQ ⟨ql, qf⟩ a).lean =
          ql + rateQ defaultsQ qf a.weight * (targetQ a.realized - ql) := rfl
      rw [hs]
      set r := (17 - 16 * p.firmness) / 50 with hr
      have r0 : 1 / 50 ≤ r := by rw [hr]; linarith
      have r1 : r ≤ 17 / 50 := by rw [hr]; linarith
      have hq' : ql < -(2 / 5 + 3 * r / 5) := by rw [el]; nlinarith
      have hrs : (17 - 16 * qf) / 50 = 7 / 10 * r + 3 / 500 := by rw [ef, hr]; ring
      rw [hrs] at w1
      have ql1 : -1 ≤ ql := by rw [el]; nlinarith
      have g : 5047 / 12500 ≤ (2 / 5 + 3 * r / 5) * (497 / 500 - 7 * r / 10) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr r0) (by linarith : (0 : ℚ) ≤ 77 / 250 - 21 * r / 50)]
      cases hy : a.realized
      · simp only [targetQ]; nlinarith
      · simp only [targetQ]
        have m : ql + rateQ defaultsQ qf a.weight * (0 - ql) ≤ (1 - (7 / 10 * r + 3 / 500)) * ql := by
          nlinarith
        have m' : (1 - (7 / 10 * r + 3 / 500)) * ql <
            (1 - (7 / 10 * r + 3 / 500)) * (-(2 / 5 + 3 * r / 5)) :=
          mul_lt_mul_of_pos_left hq' (by linarith)
        nlinarith
      · rw [hy] at en; simp [enabledP] at en
  refine ⟨key, ?_⟩
  rw [(project_deficiency_iff _ _ (by norm_num [zone_defaults])).mpr (by rw [zone_defaults]; linarith)]
  rfl

/-! ## RQ24: the fixtures, by kernel evaluation -/

deriving instance DecidableEq for observer.Act, observer.Command

def zeroQ : PairQ := ⟨0, 0⟩
def plusAct : Act := ⟨.Excess, none, .Excess, .Leading⟩
def minusAct : Act := ⟨.Deficiency, none, .Deficiency, .Leading⟩
def meanAct (y : Position) : Act := ⟨.Mean, none, y, .Leading⟩
def lowerAct : Act := ⟨.Mean, some .Lower, .Mean, .Leading⟩
/-- A negative extreme aim realizing the mean, from an excess. -/
def checkedAct : Act := ⟨.Deficiency, none, .Mean, .Leading⟩

/-- Failure A, every act public: from zero two unpulled +1 aims leave
(0.5644, 0); a mean aim pulled −1 realizes the mean, discloses +1, and leaves
the only compatible state (0.372504, 0), inside the dead zone; the adviser pulls
−1 again and the next mean aim realizes −1. The disclosure is spent by the
habituation of the act that made it. -/
theorem failure_a :
    liveQ defaultsQ zeroQ [.Published plusAct, .Published plusAct] = some ⟨1411 / 2500, 0⟩ ∧
      projectQ defaultsQ.zone (1411 / 2500) = .Excess ∧
      compatibleQ defaultsQ 0 [zeroQ] [plusAct, plusAct, lowerAct] = [⟨46563 / 125000, 0⟩] ∧
      projectQ defaultsQ.zone (46563 / 125000) = .Mean ∧
      discloseP lowerAct = some .Excess ∧
      adviseP [plusAct, plusAct, lowerAct] = ⟨.Mean, some .Lower⟩ ∧
      realizeP .Mean (some .Lower) .Mean = some .Deficiency := by
  decide +kernel

/-- Failure B, every act public: an unpulled mean act at zero, then two +1
aims, leave the only compatible state (0.428464, 0.3), projection +1; the
extreme deeds disclose nothing, the window reaches the stale neutral
disclosure, the adviser pulls nothing, and the next mean aim realizes +1. -/
theorem failure_b :
    compatibleQ defaultsQ 0 [zeroQ] [meanAct .Mean, plusAct, plusAct] =
        [⟨26779 / 62500, 3 / 10⟩] ∧
      projectQ defaultsQ.zone (26779 / 62500) = .Excess ∧
      discloseP plusAct = none ∧ discloseP (meanAct .Mean) = some .Mean ∧
      adviseP [meanAct .Mean, plusAct, plusAct] = ⟨.Mean, none⟩ ∧
      realizeP .Mean none .Excess = some .Excess := by
  decide +kernel

/-- Failure C: +1 then an unpulled mean act realizing the mean leave
(0.2244, 0.3), a valid neutral reset that is the newest act; one unpublished
+1 reaches (0.4136464, 0.3), in the live set after one trailing hidden act; the
record is unchanged, the adviser pulls nothing, and the advised mean realizes +1. -/
theorem failure_c :
    liveQ defaultsQ zeroQ [.Published plusAct, .Published (meanAct .Mean)] =
        some ⟨561 / 2500, 3 / 10⟩ ∧
      projectQ defaultsQ.zone (561 / 2500) = .Mean ∧
      liveQ defaultsQ zeroQ [.Published plusAct, .Published (meanAct .Mean), .Unpublished plusAct] =
        some ⟨258529 / 625000, 3 / 10⟩ ∧
      eraseQ [.Published plusAct, .Published (meanAct .Mean), .Unpublished plusAct] =
        [plusAct, meanAct .Mean] ∧
      (⟨258529 / 625000, 3 / 10⟩ : PairQ) ∈
        widenQ defaultsQ 1 (compatibleQ defaultsQ 1 [zeroQ] [plusAct, meanAct .Mean]) ∧
      projectQ defaultsQ.zone (258529 / 625000) = .Excess ∧
      adviseP [plusAct, meanAct .Mean] = ⟨.Mean, none⟩ ∧
      realizeP .Mean none .Excess = some .Excess := by
  decide +kernel

/-- A1 is sharp: public mean, +1, +1, then a mean act realizing +1 leave
(0.567918784, 0.51); two unpublished −1 aims, each realizing the mean, end at
0.38485484362838016, neutral; the record is the public four, the adviser pulls
−1, and the mean aim so pulled realizes −1. -/
theorem a1_two_hidden :
    liveQ defaultsQ zeroQ [.Published (meanAct .Mean), .Published plusAct, .Published plusAct,
        .Published (meanAct .Excess)] = some ⟨8873731 / 15625000, 51 / 100⟩ ∧
      liveQ defaultsQ zeroQ [.Published (meanAct .Mean), .Published plusAct, .Published plusAct,
        .Published (meanAct .Excess), .Unpublished checkedAct, .Unpublished checkedAct] =
        some ⟨9395870205771 / 24414062500000, 51 / 100⟩ ∧
      projectQ defaultsQ.zone (9395870205771 / 24414062500000) = .Mean ∧
      adviseP [meanAct .Mean, plusAct, plusAct, meanAct .Excess] = ⟨.Mean, some .Lower⟩ ∧
      realizeP .Mean (some .Lower) .Mean = some .Deficiency := by
  decide +kernel

/-- G1 is sharp: after a public +1 from zero, (0.34, 0), a hidden +1 or −1 then
a public +1 end at 0.712504 and 0.263704, both compatible with the record, 0.4488
= 2(17/50)(33/50) apart, projections +1 and 0. -/
theorem g1_sharp :
    liveQ defaultsQ zeroQ [.Published plusAct, .Unpublished plusAct, .Published plusAct] =
        some ⟨89063 / 125000, 3 / 10⟩ ∧
      liveQ defaultsQ zeroQ [.Published plusAct, .Unpublished minusAct, .Published plusAct] =
        some ⟨32963 / 125000, 0⟩ ∧
      (89063 / 125000 : ℚ) - 32963 / 125000 = 2 * (17 / 50) * (1 - 17 / 50) ∧
      (⟨89063 / 125000, 3 / 10⟩ : PairQ) ∈ compatibleQ defaultsQ 1 [zeroQ] [plusAct, plusAct] ∧
      (⟨32963 / 125000, 0⟩ : PairQ) ∈ compatibleQ defaultsQ 1 [zeroQ] [plusAct, plusAct] ∧
      projectQ defaultsQ.zone (89063 / 125000) = .Excess ∧
      projectQ defaultsQ.zone (32963 / 125000) = .Mean := by
  decide +kernel

/-- R2's two branches are reachable from zero with every act public: the pulled
success after two +1 aims ends neutral (Failure A), after three it ends at
0.53865 on the excess side. -/
theorem r2_both_reachable :
    liveQ defaultsQ zeroQ [.Published plusAct, .Published plusAct, .Published lowerAct] =
        some ⟨46563 / 125000, 0⟩ ∧
      projectQ defaultsQ.zone (46563 / 125000) = .Mean ∧
      liveQ defaultsQ zeroQ [.Published plusAct, .Published plusAct, .Published plusAct,
        .Published lowerAct] = some ⟨16832907 / 31250000, 3 / 10⟩ ∧
      projectQ defaultsQ.zone (16832907 / 31250000) = .Excess := by
  decide +kernel

def accumulationA : List Event :=
  [.Published plusAct, .Published minusAct, .Published plusAct, .Published minusAct,
    .Unpublished plusAct, .Published plusAct, .Unpublished (meanAct .Excess), .Published plusAct,
    .Unpublished (meanAct .Excess), .Published plusAct, .Unpublished (meanAct .Excess),
    .Published plusAct]

def accumulationB : List Event :=
  [.Published plusAct, .Unpublished (meanAct .Mean), .Published minusAct,
    .Unpublished (meanAct .Mean), .Published plusAct, .Unpublished (meanAct .Mean),
    .Published minusAct, .Unpublished minusAct, .Published plusAct, .Unpublished minusAct,
    .Published plusAct, .Unpublished minusAct, .Published plusAct, .Unpublished minusAct,
    .Published plusAct]

/-- Accumulation: eight public extreme acts, at most one hidden act per gap, two
histories with the same record end more than the full dead zone 0.8 apart
(0.8135), projections +1 and 0. -/
theorem accumulation :
    eraseQ accumulationA = eraseQ accumulationB ∧ (eraseQ accumulationA).length = 8 ∧
      liveQ defaultsQ zeroQ accumulationA = some
        ⟨197471508154779101584383044791 / 232830643653869628906250000000, 882351 / 1000000⟩ ∧
      liveQ defaultsQ zeroQ accumulationB = some
        ⟨123046188949204811602889099344904326515015893539 /
          3552713678800500929355621337890625000000000000000, 657 / 1000⟩ ∧
      (4 / 5 : ℚ) < 197471508154779101584383044791 / 232830643653869628906250000000 -
        123046188949204811602889099344904326515015893539 /
          3552713678800500929355621337890625000000000000000 ∧
      projectQ defaultsQ.zone (197471508154779101584383044791 / 232830643653869628906250000000) =
        .Excess ∧
      projectQ defaultsQ.zone (123046188949204811602889099344904326515015893539 /
          3552713678800500929355621337890625000000000000000) = .Mean := by
  decide +kernel

/-! ## RQ38: the belief lift, the adviser's condition and the nonprogress witness

The live estimate is `liveSetQ`, exact under `GappedLive k` (`live_set_exact`).
`belief_inclusion` (R11) lifts it into C₁: the abstraction of the exact set,
boundary and live, lies in the plant's belief under the same gap language, an
inclusion and nothing more. `r12_robust_pull` (R12) is the adviser's exact
condition, `a1_live_certificate` (R13) the set-level extreme disclosure under
the cap of one, and `nonprogress_witness` (R14) the reachable perpetual
nonprogress beside `hidden_gap_cycle`. -/

theorem liveQ_domain (c : CurveQ) :
    ∀ (tr : List Event) (p q : PairQ), Domain p → liveQ c p tr = some q → Domain q := by
  intro tr
  induction tr with
  | nil => intro p q h e; simp only [liveQ, Option.some.injEq] at e; exact e ▸ h
  | cons ev rest ih =>
    intro p q h e
    simp only [liveQ] at e
    split at e
    · exact ih _ _ (step_domain c p _ h) e
    · simp at e

theorem widen_domain (c : CurveQ) (k : Nat) (C : List PairQ) (hd : ∀ p ∈ C, Domain p)
    (q : PairQ) (hq : q ∈ widenQ c k C) : Domain q := by
  obtain ⟨p, hp, w, -, e⟩ := (widen_mem c k C q).mp hq
  exact liveQ_domain c _ p q (hd p hp) e

theorem compatible_domain (c : CurveQ) (k : Nat) (C : List PairQ) (hd : ∀ p ∈ C, Domain p)
    (rec : List Act) (q : PairQ) (hq : q ∈ compatibleQ c k C rec) : Domain q := by
  obtain ⟨p, hp, tr, -, -, e⟩ := (compatible_set_exact c k C rec q).mp hq
  exact liveQ_domain c tr p q (hd p hp) e

/-! ### R11: the belief lift into C₁ -/

/-- The hidden successors of a belief over C₁: every cell `admits` from a member
under a realized position enabled at the member's projection. -/
def hiddenCells (cs : List Cell) : List Cell :=
  allCells.filter fun d => cs.any fun c =>
    [Position.Deficiency, .Mean, .Excess].any fun s => enabledP c.position s && admits c s d

/-- The abstract U≤k: zero to `k` rounds of `hiddenCells`. -/
def widenCells (k : Nat) (cs : List Cell) : List Cell :=
  (List.range (k + 1)).flatMap fun j => hiddenCells^[j] cs

/-- The pre-act fiber on a cell: the act leads and its aim and pull realize its
position from the cell's projection. -/
def admittedCell (c : Cell) (a : Act) : Bool :=
  decide (a.weight = .Leading) && decide (realizeP a.aim a.pull c.position = some a.realized)

/-- One abstract observation, in the concrete order: hidden closure, fiber, then
`postCells`. -/
def observeCells (k : Nat) (cs : List Cell) (a : Act) : List Cell :=
  postCells ((widenCells k cs).filter fun c => admittedCell c a) a.realized

/-- The plant's belief at the cut after the last public act, under the per-gap
bound `k`. -/
def beliefQ (k : Nat) : List Cell → List Act → List Cell
  | cs, [] => cs
  | cs, a :: rest => beliefQ k (observeCells k cs a) rest

private theorem hidden_cell_step (p : PairQ) (h : Domain p) (a : Act)
    (ha : admittedQ defaultsQ p a = true) (cs : List Cell) (hc : abstractQ p ∈ cs) :
    abstractQ (stepQ defaultsQ p a) ∈ hiddenCells cs := by
  obtain ⟨hw, en⟩ := admitted_enabled ha
  refine List.mem_filter.mpr ⟨mem_allCells _, List.any_eq_true.mpr ⟨_, hc, ?_⟩⟩
  refine List.any_eq_true.mpr ⟨a.realized, by cases a.realized <;> simp, ?_⟩
  simp [abstract_position p h, en, one_step_sound p h a hw]

private theorem hidden_cells_run :
    ∀ (w : List Act) (cs : List Cell) (p q : PairQ), Domain p → abstractQ p ∈ cs →
      liveQ defaultsQ p (w.map Event.Unpublished) = some q →
        abstractQ q ∈ hiddenCells^[w.length] cs := by
  intro w
  induction w with
  | nil =>
    intro cs p q _ hc e
    simp only [List.map_nil, liveQ, Option.some.injEq] at e
    subst e; exact hc
  | cons a w ih =>
    intro cs p q h hc e
    simp only [List.map_cons, liveQ, actOf] at e
    split at e
    · rename_i ha
      rw [List.length_cons, Function.iterate_succ_apply]
      exact ih _ _ _ (step_domain _ _ _ h) (hidden_cell_step p h a ha cs hc) e
    · simp at e

private theorem widen_cells_sound (k : Nat) (C : List PairQ) (cs : List Cell)
    (hd : ∀ p ∈ C, Domain p) (hc : ∀ p ∈ C, abstractQ p ∈ cs) (q : PairQ)
    (hq : q ∈ widenQ defaultsQ k C) : abstractQ q ∈ widenCells k cs := by
  obtain ⟨p, hp, w, hl, e⟩ := (widen_mem _ _ _ _).mp hq
  exact List.mem_flatMap.mpr ⟨w.length, List.mem_range.mpr (by omega),
    hidden_cells_run w cs p q (hd p hp) (hc p hp) e⟩

private theorem observe_cells_sound (k : Nat) (C : List PairQ) (cs : List Cell)
    (hd : ∀ p ∈ C, Domain p) (hc : ∀ p ∈ C, abstractQ p ∈ cs) (a : Act) (q : PairQ)
    (hq : q ∈ observeQ defaultsQ k C a) : Domain q ∧ abstractQ q ∈ observeCells k cs a := by
  obtain ⟨m, hm, ha, rfl⟩ := (observe_mem _ _ _ _ _).mp hq
  have dm := widen_domain _ k C hd m hm
  have cm := widen_cells_sound k C cs hd hc m hm
  simp only [admittedQ, Bool.and_eq_true, decide_eq_true_eq] at ha
  refine ⟨step_domain _ _ _ dm, List.mem_filter.mpr ⟨mem_allCells _,
    List.any_eq_true.mpr ⟨abstractQ m, ?_, one_step_sound m dm a ha.1⟩⟩⟩
  refine List.mem_filter.mpr ⟨cm, ?_⟩
  simp [admittedCell, abstract_position m dm, ha.1, ha.2]

private theorem belief_boundary (k : Nat) :
    ∀ (rec : List Act) (C : List PairQ) (cs : List Cell), (∀ p ∈ C, Domain p) →
      (∀ p ∈ C, abstractQ p ∈ cs) →
      ∀ q ∈ compatibleQ defaultsQ k C rec, abstractQ q ∈ beliefQ k cs rec := by
  intro rec
  induction rec with
  | nil => intro C cs _ hc q hq; exact hc q hq
  | cons a rest ih =>
    intro C cs hd hc q hq
    simp only [compatibleQ] at hq
    exact ih (observeQ defaultsQ k C a) (observeCells k cs a)
      (fun p hp => (observe_cells_sound k C cs hd hc a p hp).1)
      (fun p hp => (observe_cells_sound k C cs hd hc a p hp).2) q hq

/-- `belief_inclusion` (RQ38 Theorem R11): from an initial set in the domain whose
abstraction the initial belief covers, run under the same gap language, the
abstraction of every member of the exact compatible set lies in the plant's
belief, at the boundary and after the live closure. An inclusion only: one-step
coverage gives neither equality nor an exact quotient, so several cells in the
belief are "not certified by this abstraction", not a proof that the exact
projection is multiple-valued. -/
theorem belief_inclusion (k : Nat) (C : List PairQ) (cs : List Cell)
    (hd : ∀ p ∈ C, Domain p) (hc : ∀ p ∈ C, abstractQ p ∈ cs) (rec : List Act) :
    (∀ q ∈ compatibleQ defaultsQ k C rec, abstractQ q ∈ beliefQ k cs rec) ∧
      ∀ q ∈ liveSetQ defaultsQ k C rec, abstractQ q ∈ widenCells k (beliefQ k cs rec) :=
  ⟨belief_boundary k rec C cs hd hc, fun q hq =>
    widen_cells_sound k _ _ (compatible_domain _ k C hd rec)
      (belief_boundary k rec C cs hd hc) q hq⟩

/-! ### R12: the adviser's exact condition -/

private theorem realize_mean_iff (u : Option Direction) (l : Position) :
    realizeP .Mean u l = some .Mean ↔ u = contraryP l := by
  cases l <;> rcases u with _ | ⟨_ | _⟩ <;> simp [realizeP, composeP, pulledP, contraryP]

private theorem contrary_inj {a b : Position} (h : contraryP a = contraryP b) : a = b := by
  cases a <;> cases b <;> simp_all [contraryP]

/-- `r12_robust_pull` (RQ38 Theorem R12): for a nonempty set of candidates, the
set immediately before the next mean-aimed act, a deterministic record-based
pull makes that act realize the mean on every candidate exactly when the
candidates share one projection; then the unique such pull is the contrary of
that projection. An empty set is inconsistency, not a vacuous success. -/
theorem r12_robust_pull (c : CurveQ) (S : List PairQ) (rec : List Act) (hne : S ≠ []) :
    ((∃ f : List Act → Option Direction,
        ∀ q ∈ S, realizeP .Mean (f rec) (projectQ c.zone q.lean) = some .Mean) ↔
      ∃ e, ∀ q ∈ S, projectQ c.zone q.lean = e) ∧
    ∀ e, (∀ q ∈ S, projectQ c.zone q.lean = e) → ∀ f : List Act → Option Direction,
      ((∀ q ∈ S, realizeP .Mean (f rec) (projectQ c.zone q.lean) = some .Mean) ↔
        f rec = contraryP e) := by
  obtain ⟨q₀, h₀⟩ := List.exists_mem_of_ne_nil S hne
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨f, hf⟩
    refine ⟨projectQ c.zone q₀.lean, fun q hq => contrary_inj ?_⟩
    rw [← (realize_mean_iff _ _).mp (hf q hq), ← (realize_mean_iff _ _).mp (hf q₀ h₀)]
  · rintro ⟨e, he⟩
    exact ⟨fun _ => contraryP e, fun q hq => by rw [he q hq]; exact (realize_mean_iff _ _).mpr rfl⟩
  · intro e he f
    constructor
    · intro hf; rw [(realize_mean_iff _ _).mp (hf q₀ h₀), he q₀ h₀]
    · intro hf q hq; rw [he q hq, hf]; exact (realize_mean_iff _ _).mpr rfl

/-- `a1_live_certificate` (RQ38 Theorem R13, set-level): under the cap of one,
from an initial set in the domain, after a latest public, leading-weight,
unpulled mean act that discloses an extreme projection e, every state in the live
estimate keeps e, so the contrary pull realizes the mean on all of them. A claim
over the live estimate, the boundary set widened once, not pointwise. A mean
disclosure is not covered (`failure_c`), nor a gap of two (`a1_two_hidden`). -/
theorem a1_live_certificate (C : List PairQ) (hd : ∀ p ∈ C, Domain p) (rec : List Act)
    (e : Position) (he : e ≠ .Mean) :
    ∀ q ∈ liveSetQ defaultsQ 1 C (rec ++ [⟨.Mean, none, e, .Leading⟩]),
      projectQ defaultsQ.zone q.lean = e ∧
        realizeP .Mean (contraryP e) (projectQ defaultsQ.zone q.lean) = some .Mean := by
  intro q hq
  suffices hp : projectQ defaultsQ.zone q.lean = e from
    ⟨hp, by rw [hp]; exact contrary_realizes e he⟩
  unfold liveSetQ at hq
  rw [compatible_append] at hq
  obtain ⟨m', hm', w, hl, e'⟩ := (widen_mem _ _ _ _).mp hq
  simp only [compatibleQ] at hm'
  obtain ⟨m, hm, ha, rfl⟩ := (observe_mem _ _ _ _ _).mp hm'
  have dm : Domain m := widen_domain _ 1 _ (compatible_domain _ 1 C hd rec) m hm
  have pm : projectQ defaultsQ.zone m.lean = e := by
    simp only [admittedQ, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact (r0_unpulled _ _).mp ha.2
  match w, hl with
  | [], _ =>
    simp only [List.map_nil, liveQ, Option.some.injEq] at e'
    subst e'
    exact r1_unpulled_preserves m dm e .Leading pm
  | [b], _ =>
    simp only [List.map_cons, List.map_nil, liveQ, actOf] at e'
    split at e'
    · rename_i hb
      simp only [Option.some.injEq] at e'
      subst e'
      obtain ⟨-, en⟩ := admitted_enabled hb
      cases e with
      | Mean => exact absurd rfl he
      | Excess =>
        have := (a1_excess m dm pm b en).1
        exact (project_excess_iff _ _).mpr (by rw [zone_defaults]; linarith)
      | Deficiency =>
        have := (a1_deficiency m dm pm b en).1
        exact (project_deficiency_iff _ _ (by rw [zone_defaults]; norm_num)).mpr
          (by rw [zone_defaults]; linarith)
    · simp at e'

/-! ### R14: reachable perpetual nonprogress at the cap of one -/

/-- R14's seed: three public +1 aims from zero, one public pulled correction,
one hidden +1. -/
def npSeed : List Event :=
  [.Published plusAct, .Published plusAct, .Published plusAct, .Published lowerAct,
    .Unpublished plusAct]

/-- One R14 cycle: a public pulled correction, then one hidden like act. -/
def npCycle : List Event := [.Published lowerAct, .Unpublished plusAct]

/-- The execution after n cycles. -/
def npTrace (n : Nat) : List Event := npSeed ++ cycle n npCycle

/-- The invariant before each public correction. -/
def NpInv (p : PairQ) : Prop :=
  1 / 2 ≤ p.lean ∧ p.lean ≤ 1 ∧ 51 / 100 ≤ p.firmness ∧ p.firmness < 1

private theorem np_cycle_step (p : PairQ) (h : NpInv p) :
    ∃ m q, liveQ defaultsQ p [.Published lowerAct] = some m ∧
      projectQ defaultsQ.zone m.lean = .Excess ∧ 1029 / 2500 ≤ m.lean ∧ m.firmness < 1 ∧
      liveQ defaultsQ p npCycle = some q ∧ NpInv q := by
  obtain ⟨l1, l2, f1, f2⟩ := h
  have pe : projectQ (2 / 5) p.lean = .Excess := (project_excess_iff _ _).mpr (by linarith)
  have a1 : admittedQ defaultsQ p lowerAct = true := by
    unfold admittedQ; rw [zone_defaults, pe]; decide
  obtain ⟨el, ef⟩ := step_leading p (by linarith) (by linarith) lowerAct rfl
  rw [pe, if_neg (by decide)] at ef
  generalize hm : stepQ defaultsQ p lowerAct = m at el ef
  have ml : m.lean = p.lean * (33 + 16 * p.firmness) / 50 := by
    rw [el]; simp only [lowerAct, targetQ]; ring
  have mlo : 1029 / 2500 ≤ m.lean := by
    rw [ml]; nlinarith [mul_nonneg (sub_nonneg.mpr f1) (sub_nonneg.mpr l1)]
  have mhi : m.lean ≤ 1 := by rw [ml]; nlinarith
  have me : projectQ (2 / 5) m.lean = .Excess := (project_excess_iff _ _).mpr (by linarith)
  have a2 : admittedQ defaultsQ m plusAct = true := by
    unfold admittedQ; rw [zone_defaults, me]; decide
  obtain ⟨el2, ef2⟩ := step_leading m (by rw [ef]; linarith) (by rw [ef]; linarith) plusAct rfl
  rw [me, if_pos (by decide), ef] at ef2
  rw [ef] at el2
  generalize hq : stepQ defaultsQ m plusAct = q at el2 ef2
  refine ⟨m, q, ?_, by rw [zone_defaults]; exact me, mlo, by rw [ef]; exact f2, ?_, ?_⟩
  · simp only [liveQ, actOf, a1, if_true, hm]
  · simp only [npCycle, liveQ, actOf, a1, if_true, hm, a2, hq]
  · have ql : q.lean = 1 - (33 + 16 * p.firmness) / 50 +
        p.lean * ((33 + 16 * p.firmness) / 50) ^ 2 := by
      rw [el2, ml]; simp only [plusAct, targetQ]; ring
    have a0 : 0 ≤ (33 + 16 * p.firmness) / 50 := by linarith
    have a1' : (33 + 16 * p.firmness) / 50 ≤ 1 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ql]
      nlinarith [mul_nonneg (sub_nonneg.mpr l1) (sq_nonneg ((33 + 16 * p.firmness) / 50)),
        sq_nonneg (1 - (33 + 16 * p.firmness) / 50)]
    · rw [ql]
      nlinarith [mul_nonneg (sub_nonneg.mpr l2) (sq_nonneg ((33 + 16 * p.firmness) / 50)),
        mul_nonneg a0 (sub_nonneg.mpr a1')]
    · rw [ef2]; nlinarith
    · rw [ef2]; nlinarith

private theorem np_cycles :
    ∀ (n : Nat) (p : PairQ), NpInv p →
      ∃ q, liveQ defaultsQ p (cycle n npCycle) = some q ∧ NpInv q := by
  intro n
  induction n with
  | zero => intro p h; exact ⟨p, rfl, h⟩
  | succ n ih =>
    intro p h
    obtain ⟨-, q, -, -, -, -, e, hq⟩ := np_cycle_step p h
    obtain ⟨r, er, hr⟩ := ih q hq
    exact ⟨r, by rw [cycle_succ, liveQ_append, e, Option.bind_some, er], hr⟩

private theorem cycle_succ_right {α : Type} (n : Nat) (w : List α) :
    cycle (n + 1) w = cycle n w ++ w := by
  induction n with
  | zero => simp [cycle]
  | succ n ih => simp [cycle, List.replicate_succ']

private theorem cycle_shift {α : Type} (x y : α) (n : Nat) :
    cycle n [x, y] ++ [x] = x :: cycle n [y, x] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cycle_succ, cycle_succ]
    simp only [List.cons_append, List.nil_append, ih]

private theorem assemble_append (u v : List (List Act × Act)) :
    assemble (u ++ v) = assemble u ++ assemble v := by
  induction u with
  | nil => rfl
  | cons b u ih => obtain ⟨h, a⟩ := b; simp [assemble, ih]

private theorem assemble_cycle (n : Nat) :
    assemble (List.replicate n ([plusAct], lowerAct)) =
      cycle n [Event.Unpublished plusAct, .Published lowerAct] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, cycle_succ, ← ih]; rfl

private theorem np_seed :
    liveQ defaultsQ zeroQ [.Published plusAct, .Published plusAct, .Published plusAct] =
        some ⟨89063 / 125000, 3 / 10⟩ ∧
      liveQ defaultsQ zeroQ [.Published plusAct, .Published plusAct, .Published plusAct,
        .Published lowerAct] = some ⟨16832907 / 31250000, 3 / 10⟩ ∧
      liveQ defaultsQ zeroQ npSeed = some ⟨5087669423 / 7812500000, 51 / 100⟩ ∧
      projectQ defaultsQ.zone (89063 / 125000) = .Excess ∧
      projectQ defaultsQ.zone (16832907 / 31250000) = .Excess := by
  decide +kernel

/-- `nonprogress_witness` (RQ38 Theorem R14), the reachable counterpart of
`hidden_gap_cycle`: from zero, three public +1 aims reach (89063/125000, 3/10),
one public correction leaves 16832907/31250000, one hidden like +1 gives
(5087669423/7812500000, 51/100). Thereafter, under the invariant `NpInv` (lean at
least 1/2, firmness at least 51/100 and below 1), every public correction is
admitted, realizes the mean and leaves a lean of at least 1029/2500, above 2/5,
and the hidden like act restores the invariant. So every n gives a legal history
under the cap of one, each a prefix of the next, with one hidden like act
between successive public corrections and no entry into the mean after the
third act, every state below firmness one. `cure_run` assumes an uninterrupted
run of pulled successes; this execution breaks it at every other act, and a
one-step realization guarantee is no eventual-progress theorem. -/
theorem nonprogress_witness :
    liveQ defaultsQ zeroQ [.Published plusAct, .Published plusAct, .Published plusAct] =
        some ⟨89063 / 125000, 3 / 10⟩ ∧
      liveQ defaultsQ zeroQ [.Published plusAct, .Published plusAct, .Published plusAct,
        .Published lowerAct] = some ⟨16832907 / 31250000, 3 / 10⟩ ∧
      liveQ defaultsQ zeroQ npSeed = some ⟨5087669423 / 7812500000, 51 / 100⟩ ∧
      projectQ defaultsQ.zone (89063 / 125000) = .Excess ∧
      projectQ defaultsQ.zone (16832907 / 31250000) = .Excess ∧
      ∀ n, GappedLive 1 (npTrace n) ∧ npTrace (n + 1) = npTrace n ++ npCycle ∧
        (∃ q, liveQ defaultsQ zeroQ (npTrace n) = some q ∧ NpInv q ∧
          projectQ defaultsQ.zone q.lean = .Excess) ∧
        ∃ m, liveQ defaultsQ zeroQ (npTrace n ++ [.Published lowerAct]) = some m ∧
          1029 / 2500 ≤ m.lean ∧ projectQ defaultsQ.zone m.lean = .Excess ∧ m.firmness < 1 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := np_seed
  refine ⟨s1, s2, s3, s4, s5, fun n => ⟨?_, ?_, ?_⟩⟩
  · refine ⟨[([], plusAct), ([], plusAct), ([], plusAct), ([], lowerAct)] ++
      List.replicate n ([plusAct], lowerAct), [plusAct], ?_, by simp, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · simp at hb; rcases hb with rfl | rfl <;> simp
      · rw [(List.mem_replicate.mp hb).2]; simp
    · rw [assemble_append, assemble_cycle]
      simp only [npTrace, npSeed, npCycle, assemble, List.map_nil, List.nil_append,
        List.map_cons, List.cons_append]
      rw [cycle_shift]
  · rw [npTrace, npTrace, cycle_succ_right, List.append_assoc]
  · have inv0 : NpInv ⟨5087669423 / 7812500000, 51 / 100⟩ := by norm_num [NpInv]
    obtain ⟨q, eq, hq⟩ := np_cycles n _ inv0
    have tq : liveQ defaultsQ zeroQ (npTrace n) = some q := by
      rw [npTrace, liveQ_append, s3, Option.bind_some, eq]
    refine ⟨⟨q, tq, hq, (project_excess_iff _ _).mpr (by rw [zone_defaults]; linarith [hq.1])⟩, ?_⟩
    obtain ⟨m, -, em, pe, lo, fm, -, -⟩ := np_cycle_step q hq
    exact ⟨m, by rw [liveQ_append, tq, Option.bind_some, em], lo, pe, fm⟩

/-! ## RQ24: the extracted bodies are the model -/

theorem u8_pred (x : U8) (h : 0 < x.val) : ∃ y, x - 1#u8 = ok y ∧ y.val = x.val - 1 := by
  have d := UScalar.sub_equiv x 1#u8
  split at d <;> simp_all

theorem u8_eq_zero (x : U8) : x = 0#u8 ↔ x.val = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h; exact UScalar.eq_of_val_eq (by simpa using h)

theorem act_of_eq (e : Event) : observer.act_of e = ok (actOf e) := by cases e <;> rfl

theorem take_set_succ {α : Type} (l : List α) (i : Nat) (v : α) (h : i < l.length) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  rw [List.take_add_one, List.getElem?_set_self h, take_set_self]
  rfl

theorem erase_from_exact (hs : History) :
    ∀ n (i : U8) (rec w : Word), i.val + n = 11 → rec.len.val ≤ i.val →
      observer.erase_from hs i rec = ok w →
      w.acts.val.take w.len.val =
        rec.acts.val.take rec.len.val ++ eraseQ ((hs.events.val.take hs.len.val).drop i.val) := by
  have he : hs.events.val.length = 11 := alen hs.events
  intro n
  induction n with
  | zero =>
    intro i rec w sum hl h
    rw [observer.erase_from] at h
    rw [drop_take_nil _ (by omega)]
    split at h
    · simp only [Result.ok.injEq] at h; subst h; simp [eraseQ]
    split at h
    · simp only [Result.ok.injEq] at h; subst h; simp [eraseQ]
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i rec w sum hl h
    rw [observer.erase_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      simp only [Result.ok.injEq] at h; subst h
      rw [drop_take_nil _ (by omega)]; simp [eraseQ]
    rename_i go
    have hgo : i.val < hs.len.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast hs.events i (by omega)] at h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [drop_take_cons _ hgo (by omega)]
    have ra : rec.acts.val.length = 11 := alen rec.acts
    cases hev : hs.events.val[i.val]'(by omega) with
    | Published a =>
      rw [hev] at h
      simp only at h
      have lt : rec.len < 11#u8 := by
        simp only [UScalar.lt_equiv]; simp; omega
      simp only [lt, if_true, update_cast rec.acts rec.len a (by omega), bind_tc_ok] at h
      obtain ⟨k, hk, hkv⟩ := u8_succ rec.len (by omega)
      rw [hk, bind_tc_ok, hj, bind_tc_ok] at h
      have := ih j ⟨⟨rec.acts.val.set rec.len.val a, by rw [List.length_set]; exact rec.acts.property⟩, k⟩
        w (by omega) (by simp; omega) h
      rw [this, hv]
      simp only [hkv]
      rw [take_set_succ rec.acts.val rec.len.val a (by omega)]
      simp [eraseQ]
    | Unpublished a =>
      rw [hev] at h
      simp only [hj, bind_tc_ok] at h
      rw [ih j rec w (by omega) (by omega) h, hv]
      rfl

/-- The extracted erasure is the published subsequence of the history. -/
theorem erase_exact {hs : History} {w : Word} (h : observer.erase hs = ok w) :
    w.acts.val.take w.len.val = eraseQ (hs.events.val.take hs.len.val) := by
  simp only [observer.erase, observer.pad, observer.unpulled, bind_tc_ok] at h
  have := erase_from_exact hs 11 0#u8 _ w (by simp) (by simp) h
  simpa using this

theorem admitted_exact {c : Curve} {p : Pair} {a : Act} {b : Bool}
    (h : observer.admitted c p a = ok (some b)) : b = admittedQ (valC c) (valP p) a := by
  unfold observer.admitted at h
  obtain ⟨aim, pull, y, w⟩ := a
  cases w
  · simp only at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | seen; · simp at h
    have eseen := project_val ho
    simp only [realize_eq, bind_tc_ok] at h
    have e2 : projectQ (valC c).zone (valP p).lean = seen := eseen.symm
    cases hr : realizeP aim pull seen with
    | none =>
      rw [hr] at h; simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      simp [admittedQ, e2, hr]
    | some r =>
      rw [hr] at h
      simp only [same_position_eq, bind_tc_ok, Result.ok.injEq, Option.some.injEq] at h
      subst h
      simp [admittedQ, e2, hr]
  · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
    simp [admittedQ]

theorem live_from_exact (c : Curve) (hs : History) :
    ∀ n (i : U8) (p q : Pair), i.val + n = 11 → observer.live_from c p hs i = ok (some q) →
      liveQ (valC c) (valP p) ((hs.events.val.take hs.len.val).drop i.val) = some (valP q) := by
  have he : hs.events.val.length = 11 := alen hs.events
  intro n
  induction n with
  | zero =>
    intro i p q sum h
    rw [observer.live_from] at h
    rw [drop_take_nil _ (by omega)]
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; rfl
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; rfl
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i p q sum h
    rw [observer.live_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      rw [drop_take_nil _ (by omega)]; rfl
    rename_i go
    have hgo : i.val < hs.len.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast hs.events i (by omega), act_of_eq] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | b; · simp at h
    have eb := admitted_exact ho
    cases b
    · simp at h
    simp only [if_true] at h
    obtain ⟨o, hs', h⟩ := bind_eq_ok.mp h
    rcases o with _ | next; · simp at h
    simp only at h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [hj, bind_tc_ok] at h
    rw [drop_take_cons _ hgo (by omega), liveQ, ← eb, if_pos rfl, ← step_exact hs',
      ← ih j next q (by omega) h, hv]

/-- The extracted true run is the model run: every event habituates. -/
theorem live_exact {c : Curve} {p q : Pair} {hs : History}
    (h : observer.live c p hs = ok (some q)) :
    liveQ (valC c) (valP p) (hs.events.val.take hs.len.val) = some (valP q) := by
  simpa using live_from_exact c hs 11 0#u8 p q (by simp) h

/-- The members of a candidate set: its first `used` slots. -/
def members (s : Candidates) : List Pair := s.pairs.val.take s.used.val

/-- The candidate set as rational pairs. -/
def image (s : Candidates) : List PairQ := (members s).map valP

theorem same_ratio_true {a b : Ratio} (h : observer.same_ratio a b = ok true) : a = b := by
  obtain ⟨an, ad⟩ := a
  obtain ⟨bn, bd⟩ := b
  unfold observer.same_ratio at h
  split at h
  · simp at h
  · rename_i e
    simp only [Result.ok.injEq, decide_eq_true_eq] at h
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at e
    subst e h; rfl

theorem same_pair_true {a b : Pair} (h : observer.same_pair a b = ok true) : a = b := by
  unfold observer.same_pair at h
  obtain ⟨b1, h1, h⟩ := bind_eq_ok.mp h
  cases b1
  · simp at h
  · simp only [if_true] at h
    have e1 := same_ratio_true h1
    have e2 := same_ratio_true h
    cases a; cases b; simp_all

theorem contains_from_true (s : Candidates) (p : Pair) :
    ∀ n (i : U8), i.val + n = 64 → observer.contains_from s p i = ok true → p ∈ members s := by
  have hl : s.pairs.val.length = 64 := alen s.pairs
  intro n
  induction n with
  | zero =>
    intro i sum h
    rw [observer.contains_from] at h
    split at h; · simp at h
    split at h; · simp at h
    rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i sum h
    rw [observer.contains_from] at h
    split at h; · simp at h
    rename_i go
    have hgo : i.val < s.used.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast s.pairs i (by omega)] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    cases b
    · simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
      rw [hj, bind_tc_ok] at h
      exact ih j (by omega) h
    · rw [← same_pair_true hb]
      exact List.mem_iff_getElem.mpr ⟨i.val, by simp [members]; omega, by simp [members]⟩

theorem insert_spec {s s' : Candidates} {p : Pair} (h : observer.insert s p = ok (some s')) :
    ∀ q, q ∈ image s' ↔ q ∈ image s ∨ q = valP p := by
  have hl : s.pairs.val.length = 64 := alen s.pairs
  unfold observer.insert at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  cases b
  · simp only [Bool.false_eq_true, if_false] at h
    split at h; · simp at h
    rename_i room
    have hu : s.used.val < 64 := by have := mt (u8_ge _ _).mpr room; simp at this; omega
    simp only [lift, bind_tc_ok, update_cast s.pairs s.used p (by omega)] at h
    obtain ⟨k, hk, hkv⟩ := u8_succ s.used (by omega)
    rw [hk, bind_tc_ok] at h
    simp only [Result.ok.injEq, Option.some.injEq] at h
    subst h
    intro q
    simp [image, members, hkv, take_set_succ _ _ _ (show s.used.val < s.pairs.val.length by omega)]
  · simp only [if_true, Result.ok.injEq, Option.some.injEq] at h
    subst h
    have := contains_from_true s p 64 0#u8 (by simp) hb
    intro q
    constructor
    · exact Or.inl
    · rintro (hq | rfl)
      · exact hq
      · exact List.mem_map_of_mem this

theorem empty_eq : ∃ e, observer.empty = ok e ∧ image e = [] := ⟨_, rfl, by simp [image, members]⟩

theorem enabled_eq (l s : Position) : observer.enabled l s = ok (enabledP l s) := by
  cases l <;> cases s <;> rfl

theorem hidden_successor_spec {c : Curve} {next out : Candidates} {p : Pair} {seen s : Position}
    (h : observer.hidden_successor c next p seen s = ok (some out)) :
    ∀ q, q ∈ image out ↔ q ∈ image next ∨
      (enabledP seen s = true ∧ q = stepQ (valC c) (valP p) (unpulledQ s .Leading)) := by
  unfold observer.hidden_successor at h
  rw [enabled_eq, bind_tc_ok] at h
  cases he : enabledP seen s
  · rw [he] at h
    simp only [Bool.false_eq_true, if_false, Result.ok.injEq, Option.some.injEq] at h
    subst h; simp
  · rw [he] at h
    simp only [if_true, show observer.unpulled s Weight.Leading = ok (unpulledQ s .Leading)
      from rfl, bind_tc_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | moved; · simp at h
    simp only at h
    intro q
    rw [insert_spec h, step_exact ho]
    simp

theorem hidden_mem_split (c : CurveQ) (p q : PairQ) :
    q ∈ hiddenQ c p ↔
      (enabledP (projectQ c.zone p.lean) .Deficiency = true ∧
          q = stepQ c p (unpulledQ .Deficiency .Leading)) ∨
        (enabledP (projectQ c.zone p.lean) .Mean = true ∧
          q = stepQ c p (unpulledQ .Mean .Leading)) ∨
        (enabledP (projectQ c.zone p.lean) .Excess = true ∧
          q = stepQ c p (unpulledQ .Excess .Leading)) := by
  cases h1 : enabledP (projectQ c.zone p.lean) .Deficiency <;>
    cases h2 : enabledP (projectQ c.zone p.lean) .Mean <;>
    cases h3 : enabledP (projectQ c.zone p.lean) .Excess <;>
    simp [hiddenQ, h1, h2, h3]

theorem hidden_from_spec (c : Curve) (fr : Candidates) :
    ∀ n (i : U8) (next out : Candidates), i.val + n = 64 →
      observer.hidden_from c fr i next = ok (some out) →
      ∀ q, q ∈ image out ↔ q ∈ image next ∨
        q ∈ (((members fr).drop i.val).map valP).flatMap (hiddenQ (valC c)) := by
  have hl : fr.pairs.val.length = 64 := alen fr.pairs
  intro n
  induction n with
  | zero =>
    intro i next out sum h
    rw [observer.hidden_from] at h
    have hd : (members fr).drop i.val = [] := drop_take_nil _ (by omega)
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i next out sum h
    rw [observer.hidden_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      have hd : (members fr).drop i.val = [] := drop_take_nil _ (by simp; omega)
      simp [hd]
    rename_i go
    have hgo : i.val < fr.used.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast fr.pairs i (by omega)] at h
    obtain ⟨o, hp, h⟩ := bind_eq_ok.mp h
    rcases o with _ | seen; · simp at h
    have es := project_val hp
    simp only at h
    obtain ⟨o, h1, h⟩ := bind_eq_ok.mp h
    rcases o with _ | v1; · simp at h
    simp only at h
    obtain ⟨o, h2, h⟩ := bind_eq_ok.mp h
    rcases o with _ | v2; · simp at h
    simp only at h
    obtain ⟨o, h3, h⟩ := bind_eq_ok.mp h
    rcases o with _ | v3; · simp at h
    simp only at h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [hj, bind_tc_ok] at h
    have rest := ih j v3 out (by omega) h
    rw [hv] at rest
    have hd : (members fr).drop i.val = fr.pairs.val[i.val] :: (members fr).drop (i.val + 1) :=
      drop_take_cons _ hgo (by omega)
    intro q
    rw [rest, hidden_successor_spec h3, hidden_successor_spec h2, hidden_successor_spec h1, hd,
      List.map_cons, List.flatMap_cons, List.mem_append, hidden_mem_split]
    have : projectQ (valC c).zone (valP fr.pairs.val[i.val]).lean = seen := es.symm
    rw [this]
    tauto

theorem merge_from_spec (from0 : Candidates) :
    ∀ n (i : U8) (into out : Candidates), i.val + n = 64 →
      observer.merge_from into from0 i = ok (some out) →
      ∀ q, q ∈ image out ↔ q ∈ image into ∨ q ∈ ((members from0).drop i.val).map valP := by
  have hl : from0.pairs.val.length = 64 := alen from0.pairs
  intro n
  induction n with
  | zero =>
    intro i into out sum h
    rw [observer.merge_from] at h
    have hd : (members from0).drop i.val = [] := drop_take_nil _ (by omega)
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i into out sum h
    rw [observer.merge_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      have hd : (members from0).drop i.val = [] := drop_take_nil _ (by simp; omega)
      simp [hd]
    rename_i go
    have hgo : i.val < from0.used.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast from0.pairs i (by omega)] at h
    obtain ⟨o, hi, h⟩ := bind_eq_ok.mp h
    rcases o with _ | merged; · simp at h
    simp only at h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [hj, bind_tc_ok] at h
    have rest := ih j merged out (by omega) h
    rw [hv] at rest
    have hd : (members from0).drop i.val =
        from0.pairs.val[i.val] :: (members from0).drop (i.val + 1) :=
      drop_take_cons _ hgo (by omega)
    intro q
    rw [rest, insert_spec hi, hd, List.map_cons, List.mem_cons]
    tauto

theorem iterate_congr (c : CurveQ) (j : Nat) {A B : List PairQ} (e : ∀ q, q ∈ A ↔ q ∈ B) :
    ∀ q, q ∈ (hiddenStepQ c)^[j] A ↔ q ∈ (hiddenStepQ c)^[j] B := by
  intro q
  rw [iterate_mem, iterate_mem]
  simp only [e]

theorem widen_from_spec (c : Curve) :
    ∀ m (k : U8) (reached fr out : Candidates), k.val = m →
      observer.widen_from c reached fr k = ok (some out) →
      ∀ q, q ∈ image out ↔ q ∈ image reached ∨
        ∃ j, 1 ≤ j ∧ j ≤ m ∧ q ∈ (hiddenStepQ (valC c))^[j] (image fr) := by
  intro m
  induction m with
  | zero =>
    intro k reached fr out hk h
    rw [observer.widen_from, if_pos ((u8_eq_zero k).mpr hk)] at h
    simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
    intro q; constructor
    · exact Or.inl
    · rintro (hq | ⟨j, h1, h2, -⟩); exact hq; omega
  | succ m ih =>
    intro k reached fr out hk h
    rw [observer.widen_from, if_neg (fun e => by rw [(u8_eq_zero k).mp e] at hk; omega)] at h
    obtain ⟨e0, he0, ie0⟩ := empty_eq
    rw [he0, bind_tc_ok] at h
    obtain ⟨o, hh, h⟩ := bind_eq_ok.mp h
    rcases o with _ | next; · simp at h
    simp only at h
    obtain ⟨o, hm, h⟩ := bind_eq_ok.mp h
    rcases o with _ | merged; · simp at h
    simp only at h
    obtain ⟨k', hk', hkv⟩ := u8_pred k (by omega)
    rw [hk', bind_tc_ok] at h
    have rest := ih k' merged next out (by omega) h
    have hn := hidden_from_spec c fr 64 0#u8 e0 next (by simp) hh
    have hmg := merge_from_spec next 64 0#u8 reached merged (by simp) hm
    simp only [ie0, List.not_mem_nil, false_or, show (0#u8 : U8).val = 0 from rfl,
      List.drop_zero] at hn hmg
    have hn' : ∀ q, q ∈ image next ↔ q ∈ hiddenStepQ (valC c) (image fr) := by
      intro q; rw [hn]; rfl
    intro q
    rw [rest, hmg]
    constructor
    · rintro ((hq | hq) | ⟨j, h1, h2, hq⟩)
      · exact Or.inl hq
      · exact Or.inr ⟨1, le_refl _, by omega, by rw [Function.iterate_one, ← hn']; exact hq⟩
      · refine Or.inr ⟨j + 1, by omega, by omega, ?_⟩
        rw [Function.iterate_succ_apply]
        exact (iterate_congr _ j hn' q).mp hq
    · rintro (hq | ⟨j, h1, h2, hq⟩)
      · exact Or.inl (Or.inl hq)
      · rcases Nat.lt_or_ge j 2 with lt | ge
        · have : j = 1 := by omega
          subst this
          rw [Function.iterate_one, ← hn'] at hq
          exact Or.inl (Or.inr hq)
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          rw [Function.iterate_succ_apply] at hq
          exact Or.inr ⟨i, by omega, by omega, (iterate_congr _ i hn' q).mpr hq⟩

/-- The extracted U≤k is the model's: the pairs reached by zero to `bound` hidden
leading acts. -/
theorem widen_exact {c : Curve} {set out : Candidates} {k : U8}
    (h : observer.widen c set k = ok (some out)) :
    ∀ q, q ∈ image out ↔ q ∈ widenQ (valC c) k.val (image set) := by
  intro q
  rw [show observer.widen c set k = observer.widen_from c set set k from rfl] at h
  rw [widen_from_spec c k.val k set set out rfl h]
  simp only [widenQ, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (hq | ⟨j, -, h2, hq⟩)
    · exact ⟨0, by omega, hq⟩
    · exact ⟨j, by omega, hq⟩
  · rintro ⟨j, h2, hq⟩
    rcases Nat.eq_zero_or_pos j with rfl | pos
    · exact Or.inl hq
    · exact Or.inr ⟨j, pos, by omega, hq⟩

theorem observe_from_spec (c : Curve) (w : Candidates) (a : Act) :
    ∀ n (i : U8) (acc out : Candidates), i.val + n = 64 →
      observer.observe_from c w a i acc = ok (some out) →
      ∀ q, q ∈ image out ↔ q ∈ image acc ∨
        ∃ m ∈ ((members w).drop i.val).map valP,
          admittedQ (valC c) m a = true ∧ stepQ (valC c) m a = q := by
  have hl : w.pairs.val.length = 64 := alen w.pairs
  intro n
  induction n with
  | zero =>
    intro i acc out sum h
    rw [observer.observe_from] at h
    have hd : (members w).drop i.val = [] := drop_take_nil _ (by omega)
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i acc out sum h
    rw [observer.observe_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      have hd : (members w).drop i.val = [] := drop_take_nil _ (by simp; omega)
      simp [hd]
    rename_i go
    have hgo : i.val < w.used.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast w.pairs i (by omega)] at h
    have hd : (members w).drop i.val = w.pairs.val[i.val] :: (members w).drop (i.val + 1) :=
      drop_take_cons _ hgo (by omega)
    obtain ⟨o, ha, h⟩ := bind_eq_ok.mp h
    rcases o with _ | b; · simp at h
    have eb := admitted_exact ha
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    cases b
    · simp only [Bool.false_eq_true, if_false, hj, bind_tc_ok] at h
      have rest := ih j acc out (by omega) h
      rw [hv] at rest
      intro q
      rw [rest, hd, List.map_cons]
      have : admittedQ (valC c) (valP w.pairs.val[i.val]) a = false := eb.symm
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, this,
        Bool.false_eq_true, false_and, false_or]
    · simp only [if_true] at h
      obtain ⟨o, hs, h⟩ := bind_eq_ok.mp h
      rcases o with _ | next; · simp at h
      simp only at h
      obtain ⟨o, hi, h⟩ := bind_eq_ok.mp h
      rcases o with _ | acc'; · simp at h
      simp only [hj, bind_tc_ok] at h
      have rest := ih j acc' out (by omega) h
      rw [hv] at rest
      intro q
      rw [rest, insert_spec hi, hd, List.map_cons, step_exact hs]
      have : admittedQ (valC c) (valP w.pairs.val[i.val]) a = true := eb.symm
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, this, true_and]
      constructor
      · rintro ((hq | hq) | hq)
        · exact Or.inl hq
        · exact Or.inr (Or.inl hq.symm)
        · exact Or.inr (Or.inr hq)
      · rintro (hq | hq | hq)
        · exact Or.inl (Or.inl hq)
        · exact Or.inl (Or.inr hq.symm)
        · exact Or.inr hq

/-- One extracted observation is the model's C' = T(U≤k(C) ∩ F). -/
theorem observe_exact {c : Curve} {set out : Candidates} {a : Act} {k : U8}
    (h : observer.observe c set a k = ok (some out)) :
    ∀ q, q ∈ image out ↔ q ∈ observeQ (valC c) k.val (image set) a := by
  unfold observer.observe at h
  obtain ⟨o, hw, h⟩ := bind_eq_ok.mp h
  rcases o with _ | widened; · simp at h
  simp only at h
  obtain ⟨e0, he0, ie0⟩ := empty_eq
  rw [he0, bind_tc_ok] at h
  have := observe_from_spec c widened a 64 0#u8 e0 out (by simp) h
  intro q
  rw [this, ie0, observe_mem]
  simp only [List.not_mem_nil, false_or, show (0#u8 : U8).val = 0 from rfl, List.drop_zero]
  constructor
  · rintro ⟨m, hm, ha, rfl⟩
    exact ⟨m, (widen_exact hw m).mp (by simpa [image] using hm), ha, rfl⟩
  · rintro ⟨m, hm, ha, rfl⟩
    exact ⟨m, by simpa [image] using (widen_exact hw m).mpr hm, ha, rfl⟩

theorem compatible_congr (c : CurveQ) (k : Nat) {A B : List PairQ} (e : ∀ q, q ∈ A ↔ q ∈ B)
    (rec : List Act) : ∀ q, q ∈ compatibleQ c k A rec ↔ q ∈ compatibleQ c k B rec := by
  intro q
  rw [compatible_set_exact, compatible_set_exact]
  simp only [e]

theorem observe_record_from_spec (c : Curve) (rec : Word) (k : U8) :
    ∀ n (i : U8) (set out : Candidates), i.val + n = 11 →
      observer.observe_record_from c set rec k i = ok (some out) →
      ∀ q, q ∈ image out ↔
        q ∈ compatibleQ (valC c) k.val (image set) ((rec.acts.val.take rec.len.val).drop i.val) := by
  have hl : rec.acts.val.length = 11 := alen rec.acts
  intro n
  induction n with
  | zero =>
    intro i set out sum h
    rw [observer.observe_record_from] at h
    rw [drop_take_nil _ (by omega)]
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [compatibleQ]
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [compatibleQ]
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i set out sum h
    rw [observer.observe_record_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      rw [drop_take_nil _ (by omega)]; simp [compatibleQ]
    rename_i go
    have hgo : i.val < rec.len.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast rec.acts i (by omega)] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | next; · simp at h
    simp only at h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [hj, bind_tc_ok] at h
    have rest := ih j next out (by omega) h
    rw [hv] at rest
    intro q
    rw [rest, drop_take_cons _ hgo (by omega), compatibleQ]
    exact compatible_congr _ _ (observe_exact ho) _ q

/-- Theorem CS for the extracted observer: when it returns, its members are
exactly the endpoints of the admitted histories from the initial members that
keep at most `bound` hidden acts in every gap and erase to the record. -/
theorem observe_record_exact {c : Curve} {set out : Candidates} {rec : Word} {k : U8}
    (h : observer.observe_record c set rec k = ok (some out)) (q : PairQ) :
    q ∈ image out ↔ ∃ p ∈ image set, ∃ tr, Gapped k.val tr ∧
      eraseQ tr = rec.acts.val.take rec.len.val ∧ liveQ (valC c) p tr = some q := by
  have := observe_record_from_spec c rec k 11 0#u8 set out (by simp) h q
  rw [this, show (0#u8 : U8).val = 0 from rfl, List.drop_zero, compatible_set_exact]

theorem disclose_eq (a : Act) : observer.disclose a = ok (discloseP a) := by
  obtain ⟨aim, pull, y, w⟩ := a
  cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;> cases y <;> rfl

theorem disclosure_from_exact (w : Word) :
    ∀ m (e n : U8), e.val = m → m ≤ 11 →
      observer.disclosure_from w n e = ok (disclosureP n.val (w.acts.val.take m).reverse) := by
  have hl : w.acts.val.length = 11 := alen w.acts
  intro m
  induction m with
  | zero =>
    intro e n he _
    rw [observer.disclosure_from]
    by_cases hn : n = 0#u8
    · rw [if_pos hn, (u8_eq_zero n).mp hn]; rfl
    · rw [if_neg hn, if_pos ((u8_eq_zero e).mpr he)]
      obtain ⟨n', hn'⟩ : ∃ n', n.val = n' + 1 := ⟨n.val - 1, by
        have := (u8_eq_zero n).not.mp hn; omega⟩
      rw [hn']; rfl
  | succ m ih =>
    intro e n he hm
    rw [observer.disclosure_from]
    by_cases hn : n = 0#u8
    · rw [if_pos hn, (u8_eq_zero n).mp hn]; rfl
    rw [if_neg hn, if_neg (fun z => by rw [(u8_eq_zero e).mp z] at he; omega)]
    have gt : ¬ e > 11#u8 := by simp [UScalar.lt_equiv]; omega
    rw [if_neg gt]
    obtain ⟨e', he', hev⟩ := u8_pred e (by omega)
    rw [he', bind_tc_ok]
    simp only [lift, bind_tc_ok, index_cast w.acts e' (by omega), disclose_eq]
    obtain ⟨n', hn'⟩ : ∃ n', n.val = n' + 1 := ⟨n.val - 1, by
      have := (u8_eq_zero n).not.mp hn; omega⟩
    rw [hn', List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.reverse_append, List.reverse_singleton, List.singleton_append, disclosureP]
    have hi : e'.val = m := by omega
    simp only [hi]
    cases hd : discloseP w.acts.val[m]
    · simp only
      obtain ⟨n'', hn'', hnv⟩ := u8_pred n (by omega)
      rw [hn'', bind_tc_ok, ih e' n'' hi (by omega), hnv, hn']
      rfl
    · rfl

/-- The extracted adviser is the restated one over the record's first `len` acts. -/
theorem advise_exact (w : Word) : observer.advise w = ok (adviseP (w.acts.val.take w.len.val)) := by
  have hl : w.acts.val.length = 11 := alen w.acts
  unfold observer.advise
  by_cases big : w.len > 11#u8
  · rw [if_pos big, bind_tc_ok, disclosure_from_exact w 11 11#u8 3#u8 rfl (le_refl _)]
    have hb : 11 < w.len.val := by simpa [UScalar.lt_equiv] using big
    rw [show w.acts.val.take 11 = w.acts.val.take w.len.val by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]]
    simp only [adviseP, show ((3#u8 : U8).val) = 3 from rfl, bind_tc_ok]
    cases disclosureP 3 (w.acts.val.take w.len.val).reverse with
    | none => rfl
    | some x => cases x <;> rfl
  · rw [if_neg big, bind_tc_ok, disclosure_from_exact w w.len.val w.len 3#u8 rfl
      (by simp [UScalar.lt_equiv] at big; omega)]
    simp only [adviseP, show ((3#u8 : U8).val) = 3 from rfl, bind_tc_ok]
    cases disclosureP 3 (w.acts.val.take w.len.val).reverse with
    | none => rfl
    | some x => cases x <;> rfl

/-! ## RQ38: the extracted live estimate and adviser are the model -/

open observer (Projections Counsel)

/-- The extracted live estimate is `liveSetQ`, so its members are exactly the
endpoints of the `GappedLive` histories producing the record: exact under that
declared language only, and a nonempty result is not evidence that the language
was obeyed. -/
theorem live_estimate_exact {c : Curve} {set out : Candidates} {rec : Word} {k : U8}
    (h : observer.live_estimate c set rec k = ok (some out)) (q : PairQ) :
    q ∈ image out ↔ ∃ p ∈ image set, ∃ tr, GappedLive k.val tr ∧
      eraseQ tr = rec.acts.val.take rec.len.val ∧ liveQ (valC c) p tr = some q := by
  unfold observer.live_estimate at h
  obtain ⟨o, hb, h⟩ := bind_eq_ok.mp h
  rcases o with _ | boundary; · simp at h
  simp only at h
  have hbq := observe_record_from_spec c rec k 11 0#u8 set boundary (by simp) hb
  simp only [show (0#u8 : U8).val = 0 from rfl, List.drop_zero] at hbq
  rw [widen_exact h q, ← live_set_exact, liveSetQ, widen_mem, widen_mem]
  simp only [hbq]

/-- Whether a position is marked. -/
def flag (s : Projections) : Position → Bool
  | .Deficiency => s.deficiency
  | .Mean => s.mean
  | .Excess => s.excess

theorem projections_from_spec (c : Curve) (set : Candidates) :
    ∀ n (i : U8) (seen out : Projections), i.val + n = 64 →
      observer.projections_from c set i seen = ok (some out) →
      ∀ e, flag out e = true ↔ flag seen e = true ∨
        ∃ q ∈ ((members set).drop i.val).map valP, projectQ (valC c).zone q.lean = e := by
  have hl : set.pairs.val.length = 64 := alen set.pairs
  intro n
  induction n with
  | zero =>
    intro i seen out sum h
    rw [observer.projections_from] at h
    have hd : (members set).drop i.val = [] := drop_take_nil _ (by omega)
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i seen out sum h
    rw [observer.projections_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
      have hd : (members set).drop i.val = [] := drop_take_nil _ (by simp; omega)
      simp [hd]
    rename_i go
    have hgo : i.val < set.used.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast set.pairs i (by omega)] at h
    obtain ⟨o, hp, h⟩ := bind_eq_ok.mp h
    rcases o with _ | pos; · simp at h
    simp only at h
    have ep := project_val hp
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    have hd : (members set).drop i.val =
        set.pairs.val[i.val] :: (members set).drop (i.val + 1) :=
      drop_take_cons _ hgo (by omega)
    intro e
    cases pos <;> simp only [bind_tc_ok, hj] at h <;> rw [ih j _ out (by omega) h e, hv, hd] <;>
      cases e <;> simp [flag, valP, valC, ← ep]

theorem projections_exact {c : Curve} {set : Candidates} {out : Projections}
    (h : observer.projections c set = ok (some out)) (e : Position) :
    flag out e = true ↔ ∃ q ∈ image set, projectQ (valC c).zone q.lean = e := by
  have := projections_from_spec c set 64 0#u8 _ out (by simp) h e
  rw [this]
  cases e <;> simp [flag, image]

/-- The marked position, when exactly one is marked. -/
def singletonP (s : Projections) : Option Position :=
  match s.deficiency, s.mean, s.excess with
  | true, false, false => some .Deficiency
  | false, true, false => some .Mean
  | false, false, true => some .Excess
  | _, _, _ => none

theorem singleton_eq (s : Projections) : observer.singleton s = ok (singletonP s) := by
  obtain ⟨d, m, x⟩ := s
  cases d <;> cases m <;> cases x <;> rfl

theorem against_eq (p : Position) : observer.against p = ok (contraryP p) := by
  cases p <;> rfl

private theorem singleton_some {s : Projections} {e : Position} (h : singletonP s = some e) :
    flag s e = true ∧ ∀ e', flag s e' = true → e' = e := by
  obtain ⟨d, m, x⟩ := s
  cases d <;> cases m <;> cases x <;> simp [singletonP] at h <;> subst h <;>
    refine ⟨rfl, fun e' he' => ?_⟩ <;> cases e' <;> simp_all [flag]

private theorem singleton_none {s : Projections} {e : Position} (h : singletonP s = none)
    (he : flag s e = true) : ∃ e', e' ≠ e ∧ flag s e' = true := by
  obtain ⟨d, m, x⟩ := s
  cases d <;> cases m <;> cases x <;> cases e <;>
    first
      | (simp [singletonP] at h; done)
      | (simp [flag] at he; done)
      | exact ⟨.Deficiency, by decide, rfl⟩
      | exact ⟨.Mean, by decide, rfl⟩
      | exact ⟨.Excess, by decide, rfl⟩

/-- The live estimate of an extracted record, as rational pairs. -/
def wordLive (c : Curve) (set : Candidates) (rec : Word) (k : U8) : List PairQ :=
  liveSetQ (valC c) k.val (image set) (rec.acts.val.take rec.len.val)

/-- What each status of `Counsel` asserts of the live estimate `L`. -/
def counselHolds (L : List PairQ) (zone : ℚ) : Counsel → Prop
  | .Certified cmd => (∃ q, q ∈ L) ∧
      ∃ e, (∀ q ∈ L, projectQ zone q.lean = e) ∧ cmd = ⟨.Mean, contraryP e⟩
  | .Abstain => ∃ q₁ ∈ L, ∃ q₂ ∈ L, projectQ zone q₁.lean ≠ projectQ zone q₂.lean
  | .EmptyEstimate => ∀ q, q ∉ L
  | .CapReached => True

/-- The extracted model-aware adviser keeps four statuses apart: a certified pull
only on a nonempty singleton projection of the live estimate, and then the mean
aim with the contrary pull; abstention on two projections; an empty estimate
reported as such; and a resource cap that asserts nothing. -/
theorem advise_current_exact {c : Curve} {set : Candidates} {rec : Word} {k : U8}
    {out : Counsel} (h : observer.advise_current c set rec k = ok out) :
    counselHolds (wordLive c set rec k) (valC c).zone out := by
  unfold observer.advise_current at h
  obtain ⟨o, hl, h⟩ := bind_eq_ok.mp h
  rcases o with _ | cur
  · simp only [Result.ok.injEq] at h; subst h; trivial
  simp only at h
  have hL : ∀ q, q ∈ image cur ↔ q ∈ wordLive c set rec k := by
    intro q; rw [live_estimate_exact hl, wordLive, live_set_exact]
  split at h
  · rename_i z
    simp only [Result.ok.injEq] at h; subst h
    intro q hq
    have hq' := (hL q).mpr hq
    have z' : cur.used.val = 0 := by rw [z]; rfl
    simp [image, members, z'] at hq'
  rename_i nz
  obtain ⟨o, hp, h⟩ := bind_eq_ok.mp h
  rcases o with _ | seen
  · simp only [Result.ok.injEq] at h; subst h; trivial
  simp only at h
  rw [singleton_eq, bind_tc_ok] at h
  have hf := projections_exact hp
  obtain ⟨q₀, h₀⟩ : ∃ q, q ∈ image cur := by
    have hu : 0 < cur.used.val := by
      rcases Nat.eq_zero_or_pos cur.used.val with z | z
      · exact absurd (UScalar.eq_of_val_eq (by simpa using z)) nz
      · exact z
    refine ⟨valP (cur.pairs.val[0]'(by rw [alen]; simp)), ?_⟩
    simp only [image, members]
    exact List.mem_map_of_mem (List.mem_iff_getElem.mpr
      ⟨0, by simp; omega, by simp⟩)
  cases hs : singletonP seen with
  | none =>
    rw [hs] at h
    simp only [Result.ok.injEq] at h; subst h
    have f₀ := (hf _).mpr ⟨q₀, h₀, rfl⟩
    obtain ⟨e', ne, fe⟩ := singleton_none hs f₀
    obtain ⟨q₁, h₁, p₁⟩ := (hf e').mp fe
    exact ⟨q₁, (hL q₁).mp h₁, q₀, (hL q₀).mp h₀, by rw [p₁]; exact ne⟩
  | some e =>
    rw [hs] at h
    simp only [against_eq, bind_tc_ok, Result.ok.injEq] at h; subst h
    obtain ⟨-, huniq⟩ := singleton_some hs
    refine ⟨⟨q₀, (hL q₀).mp h₀⟩, e, fun q hq => huniq _ ((hf _).mpr ⟨q, (hL q).mpr hq, rfl⟩), rfl⟩

/-- R12 for the extracted adviser: a certified pull realizes the mean on every
member of the live estimate and is the only record-based pull that does; on
abstention no record-based pull does. Both conditional on the declared language. -/
theorem advise_current_sound {c : Curve} {set : Candidates} {rec : Word} {k : U8}
    {out : Counsel} (h : observer.advise_current c set rec k = ok out) :
    (∀ cmd, out = .Certified cmd →
      (∀ q ∈ wordLive c set rec k,
        realizeP cmd.aim cmd.pull (projectQ (valC c).zone q.lean) = some .Mean) ∧
      ∀ f : List Act → Option Direction,
        ((∀ q ∈ wordLive c set rec k, realizeP .Mean (f (rec.acts.val.take rec.len.val))
          (projectQ (valC c).zone q.lean) = some .Mean) ↔
            f (rec.acts.val.take rec.len.val) = cmd.pull)) ∧
    (out = .Abstain → ¬ ∃ f : List Act → Option Direction,
      ∀ q ∈ wordLive c set rec k, realizeP .Mean (f (rec.acts.val.take rec.len.val))
        (projectQ (valC c).zone q.lean) = some .Mean) := by
  have spec := advise_current_exact h
  refine ⟨fun cmd e => ?_, fun e => ?_⟩
  · subst e
    obtain ⟨⟨q₀, h₀⟩, p, hp, rfl⟩ := spec
    have hne : wordLive c set rec k ≠ [] := List.ne_nil_of_mem h₀
    obtain ⟨-, uniq⟩ := r12_robust_pull (valC c) _ (rec.acts.val.take rec.len.val) hne
    refine ⟨fun q hq => ?_, uniq p hp⟩
    exact (uniq p hp (fun _ => contraryP p)).mpr rfl q hq
  · subst e
    obtain ⟨q₁, h₁, q₂, h₂, ne⟩ := spec
    have hne : wordLive c set rec k ≠ [] := List.ne_nil_of_mem h₁
    rintro hf
    obtain ⟨p, hp⟩ := ((r12_robust_pull (valC c) _ (rec.acts.val.take rec.len.val) hne).1).mp hf
    exact ne (by rw [hp q₁ h₁, hp q₂ h₂])

/-! ## Axiom footprints -/

/-- info: 'Ethos.Verification.Observer.normalize_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalize_val
/-- info: 'Ethos.Verification.Observer.add_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_val
/-- info: 'Ethos.Verification.Observer.sub_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sub_val
/-- info: 'Ethos.Verification.Observer.mul_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_val
/-- info: 'Ethos.Verification.Observer.less_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms less_val
/-- info: 'Ethos.Verification.Observer.clamp01_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clamp01_val
/-- info: 'Ethos.Verification.Observer.project_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms project_val
/-- info: 'Ethos.Verification.Observer.realize_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms realize_eq
/-- info: 'Ethos.Verification.Observer.step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_exact
/-- info: 'Ethos.Verification.Observer.fold_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_exact
/-- info: 'Ethos.Verification.Observer.replay_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_exact
/-- info: 'Ethos.Verification.Observer.matches_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matches_exact
/-- info: 'Ethos.Verification.Observer.compatible_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_exact
/-- info: 'Ethos.Verification.Observer.compatible_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_antitone
/-- info: 'Ethos.Verification.Observer.estimate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms estimate_exact
/-- info: 'Ethos.Verification.Observer.defaults_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defaults_val
/-- info: 'Ethos.Verification.Observer.d1_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d1_data
/-- info: 'Ethos.Verification.Observer.d2_starts_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d2_starts_val
/-- info: 'Ethos.Verification.Observer.d2_word_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d2_word_val
/-- info: 'Ethos.Verification.Observer.d2_lead_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d2_lead_val
/-- info: 'Ethos.Verification.Observer.d2_suffix_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d2_suffix_val
/-- info: 'Ethos.Verification.Observer.j3_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms j3_witness
/-- info: 'Ethos.Verification.Observer.common_rate_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms common_rate_contraction
/-- info: 'Ethos.Verification.Observer.d1_cycle_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d1_cycle_closed
/-- info: 'Ethos.Verification.Observer.d1_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d1_gap
/-- info: 'Ethos.Verification.Observer.d2_cycle_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d2_cycle_closed
/-- info: 'Ethos.Verification.Observer.d2_suffix_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d2_suffix_gap
/-- info: 'Ethos.Verification.Observer.minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimax
/-- info: 'Ethos.Verification.Observer.d2_no_deadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d2_no_deadline
/-- info: 'Ethos.Verification.Observer.d1_fold_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d1_fold_closed
/-- info: 'Ethos.Verification.Observer.d2_fold_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms d2_fold_closed

/-- info: 'Ethos.Verification.Observer.clampQ_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clampQ_mem
/-- info: 'Ethos.Verification.Observer.targetQ_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms targetQ_mem
/-- info: 'Ethos.Verification.Observer.step_firmness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_firmness
/-- info: 'Ethos.Verification.Observer.fold_firmness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_firmness
/-- info: 'Ethos.Verification.Observer.step_lean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_lean_bound
/-- info: 'Ethos.Verification.Observer.step_lean_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_lean_strict
/-- info: 'Ethos.Verification.Observer.fold_lean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_lean_bound
/-- info: 'Ethos.Verification.Observer.fold_lean_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_lean_strict
/-- info: 'Ethos.Verification.Observer.defaults_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defaults_rate
/-- info: 'Ethos.Verification.Observer.defaults_lean_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defaults_lean_strict
/-- info: 'Ethos.Verification.Observer.mean_success_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mean_success_step
/-- info: 'Ethos.Verification.Observer.contrary_realizes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms contrary_realizes
/-- info: 'Ethos.Verification.Observer.pulled_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pulled_success
/-- info: 'Ethos.Verification.Observer.mean_run_firm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mean_run_firm
/-- info: 'Ethos.Verification.Observer.pulled_from_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pulled_from_extreme
/-- info: 'Ethos.Verification.Observer.pulled_at_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pulled_at_floor


/-- info: 'Ethos.Verification.Observer.abstract_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abstract_count
/-- info: 'Ethos.Verification.Observer.abstract_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abstract_position
/-- info: 'Ethos.Verification.Observer.one_step_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_step_sound
/-- info: 'Ethos.Verification.Observer.step_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_domain
/-- info: 'Ethos.Verification.Observer.keep_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keep_bounds
/-- info: 'Ethos.Verification.Observer.residual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_eq
/-- info: 'Ethos.Verification.Observer.within_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms within_floor
/-- info: 'Ethos.Verification.Observer.residual_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_spec
/-- info: 'Ethos.Verification.Observer.fold_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_domain
/-- info: 'Ethos.Verification.Observer.residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_bound
/-- info: 'Ethos.Verification.Observer.residual_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_zero_iff
/-- info: 'Ethos.Verification.Observer.countdown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countdown
/-- info: 'Ethos.Verification.Observer.cure_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cure_run
/-- info: 'Ethos.Verification.Observer.cure_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cure_replay
/-- info: 'Ethos.Verification.Observer.hidden_gap_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hidden_gap_cycle
/-- info: 'Ethos.Verification.Observer.zero_count_not_assimilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_count_not_assimilation
/-- info: 'Ethos.Verification.Observer.unit_count_not_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unit_count_not_frozen
/-- info: 'Ethos.Verification.Observer.disturbed_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disturbed_envelope
/-- info: 'Ethos.Verification.Observer.imposed_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms imposed_outside
/-- info: 'Ethos.Verification.Observer.c1_table_agrees' does not depend on any axioms -/
#guard_msgs in
#print axioms c1_table_agrees
/-- info: 'Ethos.Verification.Observer.production_one_step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms production_one_step_sound
/-- info: 'Ethos.Verification.Observer.mem_allCells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mem_allCells
/-- info: 'Ethos.Verification.Observer.production_fold_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms production_fold_sound
/-- info: 'Ethos.Verification.Observer.correction_word_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms correction_word_singleton
/-- info: 'Ethos.Verification.Observer.production_correction_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms production_correction_run
/-- info: 'Ethos.Verification.Observer.rank_abstraction_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rank_abstraction_sound
/-- info: 'Ethos.Verification.Observer.residual_rank_plant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_rank_plant
/-- info: 'Ethos.Verification.Observer.residual_abstraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residual_abstraction
/-- info: 'Ethos.Verification.Observer.early_entry_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms early_entry_trace
/-- info: 'Ethos.Verification.Observer.late_entry_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms late_entry_trace

/-- info: 'Ethos.Verification.Observer.erase_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_append
/-- info: 'Ethos.Verification.Observer.erase_unpublished' does not depend on any axioms -/
#guard_msgs in
#print axioms erase_unpublished
/-- info: 'Ethos.Verification.Observer.erase_published' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_published
/-- info: 'Ethos.Verification.Observer.erase_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erase_length
/-- info: 'Ethos.Verification.Observer.liveQ_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms liveQ_append
/-- info: 'Ethos.Verification.Observer.enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms enabled_iff
/-- info: 'Ethos.Verification.Observer.stepQ_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepQ_congr
/-- info: 'Ethos.Verification.Observer.hidden_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hidden_mem
/-- info: 'Ethos.Verification.Observer.iterate_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iterate_mem
/-- info: 'Ethos.Verification.Observer.widen_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widen_mem
/-- info: 'Ethos.Verification.Observer.observe_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms observe_mem
/-- info: 'Ethos.Verification.Observer.erase_assemble' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_assemble
/-- info: 'Ethos.Verification.Observer.compatible_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_blocks
/-- info: 'Ethos.Verification.Observer.compatible_set_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_set_exact
/-- info: 'Ethos.Verification.Observer.assemble_public' depends on axioms: [propext] -/
#guard_msgs in
#print axioms assemble_public
/-- info: 'Ethos.Verification.Observer.compatible_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_public
/-- info: 'Ethos.Verification.Observer.replay_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_live
/-- info: 'Ethos.Verification.Observer.public_set_is_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_set_is_replay
/-- info: 'Ethos.Verification.Observer.disclosure_pre_act' depends on axioms: [propext] -/
#guard_msgs in
#print axioms disclosure_pre_act
/-- info: 'Ethos.Verification.Observer.r0_unpulled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms r0_unpulled
/-- info: 'Ethos.Verification.Observer.r0_pulled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms r0_pulled
/-- info: 'Ethos.Verification.Observer.r1_unpulled_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r1_unpulled_preserves
/-- info: 'Ethos.Verification.Observer.r2_pulled_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r2_pulled_enclosure
/-- info: 'Ethos.Verification.Observer.step_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_leading
/-- info: 'Ethos.Verification.Observer.gap_one_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gap_one_mem
/-- info: 'Ethos.Verification.Observer.g1_one_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g1_one_gap
/-- info: 'Ethos.Verification.Observer.g1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g1_bound
/-- info: 'Ethos.Verification.Observer.a1_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms a1_excess
/-- info: 'Ethos.Verification.Observer.a1_deficiency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms a1_deficiency
/-- info: 'Ethos.Verification.Observer.failure_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms failure_a
/-- info: 'Ethos.Verification.Observer.failure_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms failure_b
/-- info: 'Ethos.Verification.Observer.failure_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms failure_c
/-- info: 'Ethos.Verification.Observer.a1_two_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms a1_two_hidden
/-- info: 'Ethos.Verification.Observer.g1_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g1_sharp
/-- info: 'Ethos.Verification.Observer.r2_both_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r2_both_reachable
/-- info: 'Ethos.Verification.Observer.accumulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accumulation
/-- info: 'Ethos.Verification.Observer.u8_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u8_pred
/-- info: 'Ethos.Verification.Observer.u8_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u8_eq_zero
/-- info: 'Ethos.Verification.Observer.act_of_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms act_of_eq
/-- info: 'Ethos.Verification.Observer.take_set_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms take_set_succ
/-- info: 'Ethos.Verification.Observer.erase_from_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erase_from_exact
/-- info: 'Ethos.Verification.Observer.erase_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erase_exact
/-- info: 'Ethos.Verification.Observer.admitted_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitted_exact
/-- info: 'Ethos.Verification.Observer.live_from_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live_from_exact
/-- info: 'Ethos.Verification.Observer.live_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live_exact
/-- info: 'Ethos.Verification.Observer.same_ratio_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_ratio_true
/-- info: 'Ethos.Verification.Observer.same_pair_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_pair_true
/-- info: 'Ethos.Verification.Observer.contains_from_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contains_from_true
/-- info: 'Ethos.Verification.Observer.insert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insert_spec
/-- info: 'Ethos.Verification.Observer.empty_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_eq
/-- info: 'Ethos.Verification.Observer.enabled_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms enabled_eq
/-- info: 'Ethos.Verification.Observer.hidden_successor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hidden_successor_spec
/-- info: 'Ethos.Verification.Observer.hidden_mem_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hidden_mem_split
/-- info: 'Ethos.Verification.Observer.hidden_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hidden_from_spec
/-- info: 'Ethos.Verification.Observer.merge_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms merge_from_spec
/-- info: 'Ethos.Verification.Observer.iterate_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iterate_congr
/-- info: 'Ethos.Verification.Observer.widen_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widen_from_spec
/-- info: 'Ethos.Verification.Observer.widen_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widen_exact
/-- info: 'Ethos.Verification.Observer.observe_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms observe_from_spec
/-- info: 'Ethos.Verification.Observer.observe_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms observe_exact
/-- info: 'Ethos.Verification.Observer.compatible_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_congr
/-- info: 'Ethos.Verification.Observer.observe_record_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms observe_record_from_spec
/-- info: 'Ethos.Verification.Observer.observe_record_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms observe_record_exact
/-- info: 'Ethos.Verification.Observer.disclose_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms disclose_eq
/-- info: 'Ethos.Verification.Observer.disclosure_from_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disclosure_from_exact
/-- info: 'Ethos.Verification.Observer.advise_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advise_exact

/-- info: 'Ethos.Verification.Observer.gapped_live_of_gapped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms gapped_live_of_gapped
/-- info: 'Ethos.Verification.Observer.gapped_live_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gapped_live_prefix
/-- info: 'Ethos.Verification.Observer.live_set_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live_set_exact
/-- info: 'Ethos.Verification.Observer.compatible_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_append
/-- info: 'Ethos.Verification.Observer.liveQ_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms liveQ_domain
/-- info: 'Ethos.Verification.Observer.widen_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widen_domain
/-- info: 'Ethos.Verification.Observer.compatible_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_domain
/-- info: 'Ethos.Verification.Observer.belief_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms belief_inclusion
/-- info: 'Ethos.Verification.Observer.r12_robust_pull' depends on axioms: [propext] -/
#guard_msgs in
#print axioms r12_robust_pull
/-- info: 'Ethos.Verification.Observer.a1_live_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms a1_live_certificate
/-- info: 'Ethos.Verification.Observer.nonprogress_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonprogress_witness
/-- info: 'Ethos.Verification.Observer.live_estimate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live_estimate_exact
/-- info: 'Ethos.Verification.Observer.projections_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms projections_from_spec
/-- info: 'Ethos.Verification.Observer.projections_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms projections_exact
/-- info: 'Ethos.Verification.Observer.singleton_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms singleton_eq
/-- info: 'Ethos.Verification.Observer.against_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms against_eq
/-- info: 'Ethos.Verification.Observer.advise_current_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advise_current_exact
/-- info: 'Ethos.Verification.Observer.advise_current_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advise_current_sound

end Ethos.Verification.Observer
