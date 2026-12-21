import Ethos.Verification.Observer

open Aeneas Aeneas.Std Result

/-!
# The unrestricted envelope beside the conditional set (RQ41)

The observer lane's exact set is exact only under a declared gap language
(`compatible_set_exact`, `live_set_exact`). This module adds the second output
of RQ41 §2.4, S_U, which contains every endpoint of every admitted history with
any number of hidden acts in any gap, and is computed from the record alone:

* `category_exact`, `category_fiber`: the extracted `category` is the model
  `categoryQ`, seven effective events; a leading act is admitted at a pre-act
  projection exactly when its category is some and the projection is one of the
  category's `preCells`;
* `unrestricted_exact`: the extracted `unrestricted` is the Moore fold
  `boundaryP` of the table `afterP` from the initial projections, its live
  projection `liveP`, its like count `likesQ` and its firmness floor `floorQ`;
* `unrestricted_sound`, `firmness_floor_sound`, `conditional_within_unrestricted`:
  every endpoint of every admitted history from a domain initial set has its
  projection in the envelope, boundary and live, and its firmness at least the
  floor; so the conditional exact sets lie inside it; `unrestricted_last`: the
  endpoint after a public act is in that act's row whatever hidden word preceded;
* `navigate_mean`, `navigate_extreme`, `reach_cell`, `like_then_correct`,
  `cell_witness` (at the defaults): at most 46 hidden corrections reach the mean,
  42 like extreme aims an extreme ((49/50)^42 < 3/7 by `decide +kernel`), so 88
  reach any cell, and 134 then attain every cell of a row;
* `unrestricted_feasible`, `boundary_occupied`, `unrestricted_complete`,
  `unrestricted_boundary_exact`, `unrestricted_live_full`, `unrestricted_live_exact`:
  every valid word is the erasure of an admitted history; the boundary envelope is
  exactly the unrestricted boundary projection, and the live one is full, by at
  most 88 trailing hidden acts, whenever the boundary is occupied;
* `unrestricted_live_abstains` (with `r12_robust_pull`): no record-based pull
  realizes the mean on every unrestricted live endpoint.

Soundness holds for every curve with a nonnegative dead zone; exactness is at
the defaults and the leading weight. Every claim is about the rational model.

An envelope is not evidence of a hidden count, a kind restriction or any other
unobserved property, and a multiple-valued envelope projection is not proof that
the exact projection is multiple-valued.
-/

namespace Ethos.Verification.Observer

open observer (Ratio Position Direction Weight Pair Act Curve Word Event Candidates Projections
  Category Envelope)

deriving instance DecidableEq for observer.Category

/-! ## The effective event -/

/-- The effective event: d the sign of an extreme aim, else the pull; a zero
shift discloses the realized position, d with realized d is a shift, d with
realized mean a correction; none on a support weight, a pull on an extreme aim,
or a realized position no pre-act projection yields. -/
def categoryQ (a : Act) : Option Category :=
  match a.weight, intendedP a with
  | .Support, _ => none
  | .Leading, none => none
  | .Leading, some .Mean => some (.Disclosed a.realized)
  | .Leading, some .Excess =>
    match a.realized with
    | .Deficiency => none
    | .Mean => some (.Corrected .Raise)
    | .Excess => some (.Shifted .Raise)
  | .Leading, some .Deficiency =>
    match a.realized with
    | .Deficiency => some (.Shifted .Lower)
    | .Mean => some (.Corrected .Lower)
    | .Excess => none

theorem category_exact (a : Act) : observer.category a = ok (categoryQ a) := by
  obtain ⟨aim, pull, y, w⟩ := a
  cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;> cases y <;> cases w <;> rfl

/-- The pre-act projections at which an act of the category is admitted. -/
def preCells : Category → List Position
  | .Disclosed s => [s]
  | .Corrected .Raise => [.Deficiency]
  | .Corrected .Lower => [.Excess]
  | .Shifted .Raise => [.Mean, .Excess]
  | .Shifted .Lower => [.Deficiency, .Mean]

/-- `category_fiber`: a leading act is realized from a pre-act projection `l`
exactly when its category is some and `l` is among the category's pre-cells. -/
theorem category_fiber (a : Act) (l : Position) :
    (a.weight = .Leading ∧ realizeP a.aim a.pull l = some a.realized) ↔
      ∃ k, categoryQ a = some k ∧ l ∈ preCells k := by
  obtain ⟨aim, pull, y, w⟩ := a
  cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;> cases y <;> cases w <;> cases l <;>
    simp [categoryQ, intendedP, preCells, realizeP, composeP, pulledP]

theorem pre_cells_ne (k : Category) : preCells k ≠ [] := by
  rcases k with _ | (_ | _) | (_ | _) <;> simp [preCells]

/-- The admitted acts of the lane are those of some category, at one of its
pre-cells. -/
theorem admitted_category (c : CurveQ) (p : PairQ) (a : Act) :
    admittedQ c p a = true ↔ ∃ k, categoryQ a = some k ∧ projectQ c.zone p.lean ∈ preCells k := by
  rw [← category_fiber]
  simp [admittedQ]

/-! ## The table and the Moore fold -/

/-- The table (RQ41 §5.1): the boundary projection after an act of the category,
whatever hidden word preceded it. -/
def afterP : Category → Projections
  | .Disclosed .Deficiency => ⟨true, false, false⟩
  | .Disclosed .Mean => ⟨false, true, false⟩
  | .Disclosed .Excess => ⟨false, false, true⟩
  | .Corrected .Raise => ⟨true, true, false⟩
  | .Corrected .Lower => ⟨false, true, true⟩
  | .Shifted .Raise => ⟨false, true, true⟩
  | .Shifted .Lower => ⟨true, true, false⟩

theorem unrestricted_after_exact (k : Category) : observer.unrestricted_after k = ok (afterP k) := by
  rcases k with (_ | _ | _) | (_ | _) | (_ | _) <;> rfl

def occupiedP (s : Projections) : Bool := s.deficiency || s.mean || s.excess

def unmarkedP : Projections := ⟨false, false, false⟩

def fullP : Projections := ⟨true, true, true⟩

/-- The Moore transition: an empty state stays empty, an invalid event empties. -/
def stepEv (s : Projections) : Option Category → Projections
  | some k => if occupiedP s then afterP k else unmarkedP
  | none => unmarkedP

/-- The boundary projection after a record. -/
def boundaryP (s : Projections) (rec : List Act) : Projections :=
  rec.foldl (fun t a => stepEv t (categoryQ a)) s

/-- At a live query every position, once the boundary is occupied. -/
def liveOf (s : Projections) : Projections := if occupiedP s then fullP else unmarkedP

def liveP (s : Projections) (rec : List Act) : Projections := liveOf (boundaryP s rec)

/-- A zero-shift event, a forced like. -/
def disclosedQ (a : Act) : Bool :=
  match categoryQ a with
  | some (.Disclosed _) => true
  | _ => false

def likesQ (rec : List Act) : Nat := rec.countP disclosedQ

/-- The initial projections of a set. -/
def initialP (zone : ℚ) (C : List PairQ) : Projections :=
  ⟨C.any fun q => decide (projectQ zone q.lean = .Deficiency),
    C.any fun q => decide (projectQ zone q.lean = .Mean),
    C.any fun q => decide (projectQ zone q.lean = .Excess)⟩

theorem flag_initial (zone : ℚ) (C : List PairQ) (e : Position) :
    flag (initialP zone C) e = true ↔ ∃ q ∈ C, projectQ zone q.lean = e := by
  cases e <;> simp [flag, initialP]

/-- The least initial firmness, from 1. -/
def leastQ (C : List PairQ) : ℚ := C.foldl (fun m q => min m q.firmness) 1

/-- What a forced like keeps of the unfirmness: 1 − γ at the leading weight. -/
def likeKeep (c : CurveQ) : ℚ := 1 - gainQ c .Leading true

/-- The firmness floor 1 − κ^likes·(1 − σ₀). -/
def floorQ (c : CurveQ) (C : List PairQ) (rec : List Act) : ℚ :=
  1 - likeKeep c ^ likesQ rec * (1 - leastQ C)

theorem defaults_like_keep : likeKeep defaultsQ = 7 / 10 := by
  norm_num [likeKeep, gainQ, weightQ, defaultsQ, clampQ]

/-! ## The extracted bodies are the model -/

theorem occupied_eq (s : Projections) : observer.occupied s = ok (occupiedP s) := by
  obtain ⟨d, m, x⟩ := s
  cases d <;> cases m <;> cases x <;> rfl

theorem unrestricted_step_eq (s : Projections) (ev : Option Category) :
    observer.unrestricted_step s ev = ok (stepEv s ev) := by
  unfold observer.unrestricted_step
  rw [occupied_eq, bind_tc_ok]
  rcases ev with _ | k
  · cases occupiedP s <;> rfl
  · cases h : occupiedP s
    · simp [stepEv, h]; rfl
    · simp [stepEv, h, unrestricted_after_exact]

theorem unrestricted_live_eq (s : Projections) :
    observer.unrestricted_live s = ok (liveOf s) := by
  unfold observer.unrestricted_live
  rw [occupied_eq, bind_tc_ok]
  cases h : occupiedP s <;> simp [liveOf, h] <;> rfl

theorem u8_add_one {x y : U8} (h : x + 1#u8 = ok y) : y.val = x.val + 1 := by
  have sum := UScalar.add_equiv x 1#u8
  rw [h] at sum
  simp at sum
  omega

theorem least_firmness_from_spec (set : Candidates) :
    ∀ n (i : U8) (least out : Ratio), i.val + n = 64 →
      observer.least_firmness_from set i least = ok (some out) →
      val out = (((members set).drop i.val).map valP).foldl (fun m q => min m q.firmness)
        (val least) := by
  have hl : set.pairs.val.length = 64 := alen set.pairs
  intro n
  induction n with
  | zero =>
    intro i least out sum h
    rw [observer.least_firmness_from] at h
    have hd : (members set).drop i.val = [] := drop_take_nil _ (by omega)
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    split at h
    · simp only [Result.ok.injEq, Option.some.injEq] at h; subst h; simp [hd]
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i least out sum h
    rw [observer.least_firmness_from] at h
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
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | b; · simp at h
    have eb := less_val ho
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    have hd : (members set).drop i.val =
        set.pairs.val[i.val] :: (members set).drop (i.val + 1) :=
      drop_take_cons _ hgo (by omega)
    rw [hd, List.map_cons, List.foldl_cons]
    cases b
    · simp only [Bool.false_eq_true, if_false, hj, bind_tc_ok] at h
      rw [ih j _ out (by omega) h, hv]
      congr 1
      have : ¬ val (set.pairs.val[i.val]).firmness < val least := by simpa using eb.symm
      simp only [valP]
      rw [min_eq_left (not_lt.mp this)]
    · simp only [if_true, hj, bind_tc_ok] at h
      rw [ih j _ out (by omega) h, hv]
      congr 1
      have : val (set.pairs.val[i.val]).firmness < val least := by simpa using eb.symm
      simp only [valP]
      rw [min_eq_right this.le]

theorem unrestricted_from_spec (rec : Word) :
    ∀ n (i : U8) (last : Projections) (likes : U8) (u keep : Ratio) (out : Envelope),
      i.val + n = 11 →
      observer.unrestricted_from rec i last likes u keep = ok (some out) →
      out.boundary = boundaryP last ((rec.acts.val.take rec.len.val).drop i.val) ∧
        out.live = liveOf out.boundary ∧
        out.likes.val = likes.val + likesQ ((rec.acts.val.take rec.len.val).drop i.val) ∧
        val out.firmness_floor =
          1 - val keep ^ likesQ ((rec.acts.val.take rec.len.val).drop i.val) * val u := by
  have hl : rec.acts.val.length = 11 := alen rec.acts
  have finish : ∀ (last : Projections) (likes : U8) (u : Ratio) (out : Envelope),
      (do
        let r ← observer.integer 1#i128
        let o ← observer.sub r u
        match o with
        | none => ok none
        | some value =>
          let p ← observer.unrestricted_live last
          ok (some { boundary := last, live := p, likes, firmness_floor := value }) :
          Result (Option Envelope)) = ok (some out) →
      out.boundary = last ∧ out.live = liveOf out.boundary ∧ out.likes = likes ∧
        val out.firmness_floor = 1 - val u := by
    intro last likes u out h
    simp only [integer_eq, bind_tc_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rcases o with _ | v; · simp at h
    simp only [unrestricted_live_eq, bind_tc_ok, Result.ok.injEq, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [sub_val ho, val_integer, one_val]
  intro n
  induction n with
  | zero =>
    intro i last likes u keep out sum h
    rw [observer.unrestricted_from] at h
    rw [drop_take_nil _ (by omega)]
    simp only [boundaryP, likesQ, List.foldl_nil, List.countP_nil, add_zero, pow_zero, one_mul]
    split at h
    · obtain ⟨b, l, k, f⟩ := finish _ _ _ _ h; exact ⟨b, l, by rw [k], f⟩
    split at h
    · obtain ⟨b, l, k, f⟩ := finish _ _ _ _ h; exact ⟨b, l, by rw [k], f⟩
    · rename_i c2; exact absurd ((u8_ge _ _).mpr (by simp; omega)) c2
  | succ n ih =>
    intro i last likes u keep out sum h
    rw [observer.unrestricted_from] at h
    split at h
    · rename_i stop
      have := (u8_ge _ _).mp stop
      rw [drop_take_nil _ (by omega)]
      simp only [boundaryP, likesQ, List.foldl_nil, List.countP_nil, add_zero, pow_zero, one_mul]
      obtain ⟨b, l, k, f⟩ := finish _ _ _ _ h; exact ⟨b, l, by rw [k], f⟩
    rename_i go
    have hgo : i.val < rec.len.val := by have := mt (u8_ge _ _).mpr go; omega
    split at h
    · rename_i c2; have := (u8_ge _ _).mp c2; simp at this; omega
    simp only [lift, bind_tc_ok, index_cast rec.acts i (by omega), category_exact,
      unrestricted_step_eq] at h
    rw [drop_take_cons _ hgo (by omega)]
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    simp only [boundaryP, likesQ, List.foldl_cons, List.countP_cons] at ih ⊢
    have skip : disclosedQ (rec.acts.val[i.val]) = false →
        observer.unrestricted_from rec j (stepEv last (categoryQ (rec.acts.val[i.val]))) likes u keep =
          ok (some out) →
        out.boundary = List.foldl (fun t a => stepEv t (categoryQ a))
            (stepEv last (categoryQ (rec.acts.val[i.val]))) ((rec.acts.val.take rec.len.val).drop
              (i.val + 1)) ∧
          out.live = liveOf out.boundary ∧
          out.likes.val = likes.val + (List.countP disclosedQ ((rec.acts.val.take rec.len.val).drop
              (i.val + 1)) + if disclosedQ (rec.acts.val[i.val]) = true then 1 else 0) ∧
          val out.firmness_floor = 1 - val keep ^ (List.countP disclosedQ
              ((rec.acts.val.take rec.len.val).drop (i.val + 1)) +
                if disclosedQ (rec.acts.val[i.val]) = true then 1 else 0) * val u := by
      intro hd h
      obtain ⟨b, l, k, f⟩ := ih j _ likes u keep out (by omega) h
      rw [hv] at b k f
      exact ⟨b, l, by rw [k, hd]; simp, by rw [f, hd]; simp⟩
    cases hc : categoryQ (rec.acts.val[i.val]) with
    | none =>
      rw [hc] at h skip
      simp only [bind_tc_ok, Bool.false_eq_true, if_false, hj] at h
      exact skip (by simp [disclosedQ, hc]) h
    | some kc =>
      rw [hc] at h skip
      cases kc with
      | Corrected d =>
        simp only [bind_tc_ok, Bool.false_eq_true, if_false, hj] at h
        exact skip (by simp [disclosedQ, hc]) h
      | Shifted d =>
        simp only [bind_tc_ok, Bool.false_eq_true, if_false, hj] at h
        exact skip (by simp [disclosedQ, hc]) h
      | Disclosed s =>
        have hd : disclosedQ (rec.acts.val[i.val]) = true := by simp [disclosedQ, hc]
        simp only [bind_tc_ok, if_true] at h
        obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
        rcases o with _ | v; · simp at h
        simp only [hj, bind_tc_ok] at h
        cases hk : likes + 1#u8 with
        | fail e => rw [hk] at h; simp at h
        | div => rw [hk] at h; simp at h
        | ok k =>
          rw [hk, bind_tc_ok] at h
          obtain ⟨b, l, kk, f⟩ := ih j _ k v keep out (by omega) h
          rw [hv] at b kk f
          refine ⟨b, l, by rw [kk, u8_add_one hk, hd]; simp; omega, ?_⟩
          rw [f, mul_val ho, hd]
          simp only [if_true]
          ring

/-- `unrestricted_exact`: the extracted envelope, when it returns, is the Moore
fold of the table from the initial projections, its live projection, the count of
forced likes, and the floor 1 − κ^likes·(1 − σ₀), with σ₀ the least initial
firmness from 1. -/
theorem unrestricted_exact {c : Curve} {set : Candidates} {rec : Word} {out : Envelope}
    (h : observer.unrestricted c set rec = ok (some out)) :
    out.boundary = boundaryP (initialP (valC c).zone (image set))
        (rec.acts.val.take rec.len.val) ∧
      out.live = liveP (initialP (valC c).zone (image set)) (rec.acts.val.take rec.len.val) ∧
      out.likes.val = likesQ (rec.acts.val.take rec.len.val) ∧
      val out.firmness_floor = floorQ (valC c) (image set) (rec.acts.val.take rec.len.val) := by
  unfold observer.unrestricted at h
  obtain ⟨o, hp, h⟩ := bind_eq_ok.mp h
  rcases o with _ | seen; · simp at h
  simp only [integer_eq, bind_tc_ok] at h
  obtain ⟨o, hm, h⟩ := bind_eq_ok.mp h
  rcases o with _ | least; · simp at h
  simp only at h
  obtain ⟨o, hu, h⟩ := bind_eq_ok.mp h
  rcases o with _ | u; · simp at h
  simp only at h
  obtain ⟨o, hg, h⟩ := bind_eq_ok.mp h
  rcases o with _ | g; · simp at h
  simp only at h
  obtain ⟨o, hk, h⟩ := bind_eq_ok.mp h
  rcases o with _ | keep; · simp at h
  simp only at h
  obtain ⟨b, l, k, f⟩ := unrestricted_from_spec rec 11 0#u8 seen 0#u8 u keep out (by simp) h
  have hs : seen = initialP (valC c).zone (image set) := by
    have e := projections_exact hp
    obtain ⟨d, m, x⟩ := seen
    simp only [initialP, Projections.mk.injEq]
    refine ⟨Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_⟩
    · exact (e .Deficiency).trans (flag_initial _ _ _).symm
    · exact (e .Mean).trans (flag_initial _ _ _).symm
    · exact (e .Excess).trans (flag_initial _ _ _).symm
  simp only [List.drop_zero, show (0#u8 : U8).val = 0 from rfl, zero_add] at b k f
  refine ⟨by rw [b, hs], by rw [l, b, hs]; rfl, k, ?_⟩
  rw [f, sub_val hk, sub_val hu, gain_val hg, val_integer, one_val,
    least_firmness_from_spec set 64 0#u8 _ least (by simp) hm]
  simp only [floorQ, likeKeep, leastQ, image, List.drop_zero, show (0#u8 : U8).val = 0 from rfl,
    val_integer, one_val]

/-! ## Soundness: S_U contains every unrestricted endpoint -/

private theorem pr_excess {z l : ℚ} (h : z < l) : projectQ z l = .Excess := by
  simp [projectQ, h]

private theorem pr_deficiency {z l : ℚ} (hz : 0 ≤ z) (h : l < -z) : projectQ z l = .Deficiency := by
  have : ¬ z < l := by linarith
  simp [projectQ, this, h]

private theorem pr_mean {z l : ℚ} (h1 : l ≤ z) (h2 : -z ≤ l) : projectQ z l = .Mean := by
  have a : ¬ z < l := by linarith
  have b : ¬ l < -z := by linarith
  simp [projectQ, a, b]

private theorem pr_not_excess {z l : ℚ} (h : l ≤ z) : projectQ z l ≠ .Excess := by
  have a : ¬ z < l := by linarith
  unfold projectQ; rw [if_neg a]; split_ifs <;> simp

private theorem pr_not_deficiency {z l : ℚ} (h : -z ≤ l) :
    projectQ z l ≠ .Deficiency := by
  have b : ¬ l < -z := by linarith
  unfold projectQ; rw [if_neg b]; split_ifs <;> simp

private theorem of_excess {z l : ℚ} (h : projectQ z l = .Excess) : z < l := by
  unfold projectQ at h; split_ifs at h with a; exact a

private theorem of_deficiency {z l : ℚ} (h : projectQ z l = .Deficiency) : l < -z := by
  unfold projectQ at h; split_ifs at h with a b; exact b

private theorem of_mean {z l : ℚ} (h : projectQ z l = .Mean) : l ≤ z ∧ -z ≤ l := by
  unfold projectQ at h; split_ifs at h with a b; exact ⟨not_lt.mp a, not_lt.mp b⟩

theorem realized_of_category {a : Act} {k : Category} (hk : categoryQ a = some k) :
    a.realized = match k with
      | .Disclosed s => s
      | .Corrected _ => .Mean
      | .Shifted .Raise => .Excess
      | .Shifted .Lower => .Deficiency := by
  obtain ⟨aim, pull, y, w⟩ := a
  cases aim <;> rcases pull with _ | ⟨_ | _⟩ <;> cases y <;> cases w <;>
    simp [categoryQ, intendedP, pulledP] at hk <;> subst hk <;> rfl

theorem occupied_of_flag {s : Projections} {e : Position} (h : flag s e = true) :
    occupiedP s = true := by
  obtain ⟨d, m, x⟩ := s
  cases e <;> simp_all [flag, occupiedP]

private theorem flag_upper {e : Position} (h : e ≠ .Deficiency) : flag ⟨false, true, true⟩ e = true := by
  cases e <;> simp_all [flag]

private theorem flag_lower {e : Position} (h : e ≠ .Excess) : flag ⟨true, true, false⟩ e = true := by
  cases e <;> simp_all [flag]

theorem flag_full (e : Position) : flag fullP e = true := by cases e <;> rfl

/-- One admitted act from the domain lands in its category's row of the table,
for every curve with a nonnegative dead zone and whatever preceded it. -/
theorem post_cell (c : CurveQ) (hz : 0 ≤ c.zone) (p : PairQ) (hd : Domain p) (a : Act)
    (ha : admittedQ c p a = true) :
    ∃ k, categoryQ a = some k ∧ flag (afterP k) (projectQ c.zone (stepQ c p a).lean) = true := by
  obtain ⟨k, hk, hpre⟩ := (admitted_category c p a).mp ha
  refine ⟨k, hk, ?_⟩
  have hy := realized_of_category hk
  obtain ⟨r0, r1⟩ := clampQ_mem
    (((c.base - c.floor) * (1 - p.firmness) + c.floor) * weightQ c a.weight)
  obtain ⟨l0, l1⟩ := abs_le.mp hd.lean
  have hs : (stepQ c p a).lean = p.lean + rateQ c p.firmness a.weight * (targetQ a.realized - p.lean) :=
    rfl
  simp only [rateQ] at hs
  set r := clampQ (((c.base - c.floor) * (1 - p.firmness) + c.floor) * weightQ c a.weight)
  rcases k with (_ | _ | _) | (_ | _) | (_ | _) <;>
    simp only [preCells, List.mem_cons, List.not_mem_nil, or_false] at hpre <;>
    simp only at hy <;> rw [hy] at hs <;> simp only [targetQ] at hs
  · rw [pr_deficiency hz (by have := of_deficiency hpre; rw [hs]; nlinarith)]; rfl
  · obtain ⟨m1, m2⟩ := of_mean hpre
    rw [pr_mean (by rw [hs]; nlinarith) (by rw [hs]; nlinarith)]; rfl
  · rw [pr_excess (by have := of_excess hpre; rw [hs]; nlinarith)]; rfl
  · have := of_excess hpre
    have ne := pr_not_deficiency (z := c.zone) (l := (stepQ c p a).lean) (by rw [hs]; nlinarith)
    exact flag_upper ne
  · have := of_deficiency hpre
    have ne := pr_not_excess (z := c.zone) (l := (stepQ c p a).lean) (by rw [hs]; nlinarith)
    exact flag_lower ne
  · have hi : p.lean ≤ c.zone := by
      rcases hpre with e | e
      · have := of_deficiency e; linarith
      · exact (of_mean e).1
    have ne := pr_not_excess (z := c.zone) (l := (stepQ c p a).lean) (by rw [hs]; nlinarith)
    exact flag_lower ne
  · have lo : -c.zone ≤ p.lean := by
      rcases hpre with e | e
      · exact (of_mean e).2
      · have := of_excess e; linarith
    have ne := pr_not_deficiency (z := c.zone) (l := (stepQ c p a).lean) (by rw [hs]; nlinarith)
    exact flag_upper ne

/-- A history at a cut: empty, or ending at a public act. -/
def AtCut (tr : List Event) : Prop := tr = [] ∨ ∃ pre a, tr = pre ++ [Event.Published a]

private theorem not_cut_unpublished (tr : List Event) (a : Act) :
    ¬ AtCut (tr ++ [Event.Unpublished a]) := by
  rintro (e | ⟨pre, b, e⟩)
  · simp at e
  · have := congrArg List.getLast? e
    simp at this

private theorem live_snoc {c : CurveQ} {p q : PairQ} {tr : List Event} {e : Event}
    (h : liveQ c p (tr ++ [e]) = some q) :
    ∃ m, liveQ c p tr = some m ∧ admittedQ c m (actOf e) = true ∧ q = stepQ c m (actOf e) := by
  rw [liveQ_append] at h
  cases hm : liveQ c p tr with
  | none => rw [hm] at h; simp at h
  | some m =>
    rw [hm, Option.bind_some] at h
    simp only [liveQ] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      exact ⟨m, rfl, ha, h.symm⟩
    · simp at h

private theorem boundary_snoc (s : Projections) (rec : List Act) (a : Act) :
    boundaryP s (rec ++ [a]) = stepEv (boundaryP s rec) (categoryQ a) := by
  simp [boundaryP, List.foldl_append]

/-- `unrestricted_last`: whatever hidden word precedes it, an admitted history
from the domain that ends at a public act has its endpoint in that act's row. -/
theorem unrestricted_last (c : CurveQ) (hz : 0 ≤ c.zone) (p : PairQ) (hd : Domain p)
    (pre : List Event) (a : Act) (q : PairQ)
    (h : liveQ c p (pre ++ [Event.Published a]) = some q) :
    ∃ k, categoryQ a = some k ∧ flag (afterP k) (projectQ c.zone q.lean) = true := by
  obtain ⟨m, hm, ha, rfl⟩ := live_snoc h
  exact post_cell c hz m (liveQ_domain c pre p m hd hm) a ha

private theorem sound_core (c : CurveQ) (hz : 0 ≤ c.zone) (C : List PairQ) (p : PairQ)
    (hp : p ∈ C) (hd : Domain p) :
    ∀ tr q, liveQ c p tr = some q →
      occupiedP (boundaryP (initialP c.zone C) (eraseQ tr)) = true ∧
        (AtCut tr → flag (boundaryP (initialP c.zone C) (eraseQ tr)) (projectQ c.zone q.lean) = true) := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil =>
    intro q h
    simp only [liveQ, Option.some.injEq] at h
    subst h
    have f : flag (boundaryP (initialP c.zone C) (eraseQ [])) (projectQ c.zone p.lean) = true :=
      (flag_initial _ _ _).mpr ⟨p, hp, rfl⟩
    exact ⟨occupied_of_flag f, fun _ => f⟩
  | append_singleton tr e ih =>
    intro q h
    obtain ⟨m, hm, ha, rfl⟩ := live_snoc h
    obtain ⟨occ, -⟩ := ih m hm
    cases e with
    | Published a =>
      obtain ⟨k, hk, f⟩ := post_cell c hz m (liveQ_domain c tr p m hd hm) a ha
      have e : boundaryP (initialP c.zone C) (eraseQ (tr ++ [Event.Published a])) = afterP k := by
        rw [erase_append]
        simp only [eraseQ]
        rw [boundary_snoc, hk]
        simp [stepEv, occ]
      rw [e]
      exact ⟨occupied_of_flag f, fun _ => f⟩
    | Unpublished a =>
      have e : eraseQ (tr ++ [Event.Unpublished a]) = eraseQ tr := by
        rw [erase_append]; simp [eraseQ]
      rw [e]
      exact ⟨occ, fun cut => absurd cut (not_cut_unpublished tr a)⟩

/-- `unrestricted_sound` (RQ41, S_U contains C_U): from a domain initial set, every
admitted history with any hidden words in any gaps ends inside the envelope of
its erasure: at a cut in the boundary projection, everywhere in the live one. -/
theorem unrestricted_sound (c : CurveQ) (hz : 0 ≤ c.zone) (C : List PairQ)
    (hd : ∀ p ∈ C, Domain p) (p : PairQ) (hp : p ∈ C) (tr : List Event) (q : PairQ)
    (h : liveQ c p tr = some q) :
    flag (liveP (initialP c.zone C) (eraseQ tr)) (projectQ c.zone q.lean) = true ∧
      (AtCut tr →
        flag (boundaryP (initialP c.zone C) (eraseQ tr)) (projectQ c.zone q.lean) = true) := by
  obtain ⟨occ, cut⟩ := sound_core c hz C p hp (hd p hp) tr q h
  refine ⟨?_, cut⟩
  simp only [liveP, liveOf, occ, if_true]
  exact flag_full _

/-! ### The firmness floor -/

theorem like_keep_mem (c : CurveQ) : 0 ≤ likeKeep c ∧ likeKeep c ≤ 1 := by
  obtain ⟨g0, g1⟩ := clampQ_mem (c.gain * weightQ c .Leading * (if true then 1 else c.unlike))
  unfold likeKeep gainQ
  constructor <;> linarith

/-- One admitted act: a zero-shift event multiplies the unfirmness by κ = 1 − γ,
and no act increases it. -/
theorem firmness_step (c : CurveQ) (p : PairQ) (hd : Domain p) (a : Act)
    (ha : admittedQ c p a = true) :
    (disclosedQ a = true → 1 - (stepQ c p a).firmness = likeKeep c * (1 - p.firmness)) ∧
      1 - (stepQ c p a).firmness ≤ 1 - p.firmness := by
  refine ⟨fun hdis => ?_, by linarith [(step_firmness c p a hd.ceiling).1]⟩
  obtain ⟨k, hk, hpre⟩ := (admitted_category c p a).mp ha
  rcases k with s | d | d <;> simp [disclosedQ, hk] at hdis
  have hy := realized_of_category hk
  simp only [preCells, List.mem_singleton] at hpre
  simp only at hy
  have hw : a.weight = .Leading := by
    simp only [admittedQ, Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1
  have like : decide (projectQ c.zone p.lean = a.realized) = true := by simp [hpre, hy]
  simp only [stepQ, like, hw, likeKeep]
  ring

/-- `firmness_floor_sound` (RQ41 §5.4): along any admitted history from the domain,
1 − σ is at most κ^likes·(1 − σ₀), where likes counts the public zero-shift
events of the erasure. -/
theorem firmness_floor_sound (c : CurveQ) :
    ∀ (tr : List Event) (p q : PairQ), Domain p → liveQ c p tr = some q →
      1 - q.firmness ≤ likeKeep c ^ likesQ (eraseQ tr) * (1 - p.firmness) := by
  obtain ⟨k0, k1⟩ := like_keep_mem c
  intro tr
  induction tr with
  | nil =>
    intro p q _ h
    simp only [liveQ, Option.some.injEq] at h
    subst h; simp [eraseQ, likesQ]
  | cons e rest ih =>
    intro p q hd h
    simp only [liveQ] at h
    split at h
    · rename_i ha
      have hd' := step_domain c p (actOf e) hd
      have b := ih _ q hd' h
      obtain ⟨like, mono⟩ := firmness_step c p hd (actOf e) ha
      have hu : 0 ≤ 1 - p.firmness := by linarith [hd.ceiling]
      have pw : 0 ≤ likeKeep c ^ likesQ (eraseQ rest) := pow_nonneg k0 _
      cases e with
      | Published a =>
        simp only [actOf] at like mono b
        simp only [eraseQ, likesQ, List.countP_cons] at b ⊢
        cases hdis : disclosedQ a
        · simp only [Bool.false_eq_true, if_false, add_zero]
          exact le_trans b (mul_le_mul_of_nonneg_left mono pw)
        · simp only [if_true, pow_succ]
          rw [like hdis] at b
          linarith
      | Unpublished a =>
        simp only [actOf] at like mono b
        simp only [eraseQ] at b ⊢
        exact le_trans b (mul_le_mul_of_nonneg_left mono pw)
    · simp at h

private theorem least_le (C : List PairQ) :
    ∀ m, C.foldl (fun m q => min m q.firmness) m ≤ m ∧
      ∀ q ∈ C, C.foldl (fun m q => min m q.firmness) m ≤ q.firmness := by
  induction C with
  | nil => intro m; simp
  | cons x rest ih =>
    intro m
    obtain ⟨a, b⟩ := ih (min m x.firmness)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨le_trans a (min_le_left _ _), ?_⟩
    rintro q (rfl | hq)
    · exact le_trans a (min_le_right _ _)
    · exact b q hq

/-- The floor holds at every endpoint of every admitted history from the set. -/
theorem floor_sound (c : CurveQ) (C : List PairQ) (hd : ∀ p ∈ C, Domain p) (p : PairQ)
    (hp : p ∈ C) (tr : List Event) (q : PairQ) (h : liveQ c p tr = some q) :
    floorQ c C (eraseQ tr) ≤ q.firmness := by
  have b := firmness_floor_sound c tr p q (hd p hp) h
  have l := (least_le C 1).2 p hp
  have pw : 0 ≤ likeKeep c ^ likesQ (eraseQ tr) := pow_nonneg (like_keep_mem c).1 _
  have : likeKeep c ^ likesQ (eraseQ tr) * (1 - p.firmness) ≤
      likeKeep c ^ likesQ (eraseQ tr) * (1 - leastQ C) :=
    mul_le_mul_of_nonneg_left (by unfold leastQ; linarith) pw
  unfold floorQ
  linarith

/-! ### The conditional sets lie inside the envelope -/

private theorem assemble_cut (bs : List (List Act × Act)) : AtCut (assemble bs) := by
  induction bs with
  | nil => exact Or.inl rfl
  | cons b rest ih =>
    obtain ⟨h, a⟩ := b
    right
    rcases ih with e | ⟨pre, x, e⟩
    · exact ⟨h.map Event.Unpublished, a, by simp [assemble, e]⟩
    · exact ⟨h.map Event.Unpublished ++ Event.Published a :: pre, x, by simp [assemble, e]⟩

/-- `conditional_within_unrestricted`: every member of the conditional exact sets,
boundary (`compatibleQ`) and live (`liveSetQ`), at any gap bound, lies in the
envelope: its projection is marked and its firmness is at least the floor. -/
theorem conditional_within_unrestricted (c : CurveQ) (hz : 0 ≤ c.zone) (k : Nat)
    (C : List PairQ) (hd : ∀ p ∈ C, Domain p) (rec : List Act) :
    (∀ q ∈ compatibleQ c k C rec,
      flag (boundaryP (initialP c.zone C) rec) (projectQ c.zone q.lean) = true ∧
        floorQ c C rec ≤ q.firmness) ∧
    ∀ q ∈ liveSetQ c k C rec,
      flag (liveP (initialP c.zone C) rec) (projectQ c.zone q.lean) = true ∧
        floorQ c C rec ≤ q.firmness := by
  constructor
  · intro q hq
    obtain ⟨p, hp, tr, ⟨bs, -, rfl⟩, hrec, e⟩ := (compatible_set_exact c k C rec q).mp hq
    subst hrec
    exact ⟨(unrestricted_sound c hz C hd p hp _ q e).2 (assemble_cut bs),
      floor_sound c C hd p hp _ q e⟩
  · intro q hq
    obtain ⟨p, hp, tr, -, hrec, e⟩ := (live_set_exact c k C rec q).mp hq
    subst hrec
    exact ⟨(unrestricted_sound c hz C hd p hp tr q e).1, floor_sound c C hd p hp tr q e⟩

/-! ## Exactness at the defaults: every cell of the table is attained

Reachability witnesses over unrestricted hidden words, at the defaults and the
leading weight: from any domain point at most 46 corrections reach the mean
(`navigate_mean`, from `cure_run`), at most 42 like extreme aims then reach an
extreme ((49/50)^42 < 3/7, `navigate_extreme`), so at most 88 hidden acts reach
any cell (`reach_cell`); a like act then a correction stays extreme by A1's margin
(`like_then_correct`). -/

private theorem zone_d : defaultsQ.zone = 2 / 5 := rfl

private theorem live_cat {c : CurveQ} {p m q : PairQ} {u v : List Event}
    (e1 : liveQ c p u = some m) (e2 : liveQ c m v = some q) : liveQ c p (u ++ v) = some q := by
  rw [liveQ_append, e1, Option.bind_some, e2]

private theorem live_public {c : CurveQ} {m : PairQ} {a : Act} (ha : admittedQ c m a = true) :
    liveQ c m [Event.Published a] = some (stepQ c m a) := by
  simp [liveQ, actOf, ha]

theorem weight_of_category {a : Act} {k : Category} (hk : categoryQ a = some k) :
    a.weight = .Leading := by
  obtain ⟨aim, pull, y, w⟩ := a
  cases w
  · rfl
  · simp [categoryQ] at hk

private theorem leading_rate (f : ℚ) (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    1 / 50 ≤ rateQ defaultsQ f .Leading ∧ rateQ defaultsQ f .Leading ≤ 17 / 50 := by
  have r := defaults_rate f .Leading h0 h1
  rw [show weightQ defaultsQ .Leading = 1 from rfl, mul_one] at r
  exact r

/-- The correction at the current projection: the mean aim with the contrary pull,
admitted everywhere; its step is `pulledStep`. -/
def corrAct (p : PairQ) : Act := ⟨.Mean, contraryP (projectQ defaultsQ.zone p.lean), .Mean, .Leading⟩

private theorem corr_admitted (p : PairQ) : admittedQ defaultsQ p (corrAct p) = true := by
  unfold admittedQ corrAct
  generalize projectQ defaultsQ.zone p.lean = l
  cases l <;> rfl

/-- A hidden walk choosing each act from the current state. -/
def walk (f : PairQ → Act) : Nat → PairQ → List Act
  | 0, _ => []
  | n + 1, p => f p :: walk f n (stepQ defaultsQ p (f p))

private theorem walk_live (f : PairQ → Act) (hf : ∀ p, admittedQ defaultsQ p (f p) = true) :
    ∀ n p, liveQ defaultsQ p ((walk f n p).map Event.Unpublished) =
        some ((fun p => stepQ defaultsQ p (f p))^[n] p) ∧ (walk f n p).length = n := by
  intro n
  induction n with
  | zero => intro p; simp [walk, liveQ]
  | succ n ih =>
    intro p
    obtain ⟨a, b⟩ := ih (stepQ defaultsQ p (f p))
    refine ⟨?_, by simp [walk, b]⟩
    simp only [walk, List.map_cons, liveQ, actOf, hf, if_true, Function.iterate_succ_apply]
    exact a

private theorem corr_walk (n : Nat) (p : PairQ) :
    liveQ defaultsQ p ((walk corrAct n p).map Event.Unpublished) = some (pulledStep^[n] p) ∧
      (walk corrAct n p).length = n :=
  walk_live corrAct corr_admitted n p

private theorem pulled_lean (p : PairQ) :
    (pulledStep p).lean = (1 - rateQ defaultsQ p.firmness .Leading) * p.lean := by
  simp only [pulledStep, stepQ, targetQ]; ring

private theorem pulled_iterate_domain (p : PairQ) (h : Domain p) :
    ∀ j, Domain (pulledStep^[j] p) := by
  intro j
  induction j generalizing p with
  | zero => exact h
  | succ j ih => exact ih _ (step_domain _ _ _ h)

private theorem pulled_sign (p : PairQ) (h : Domain p) :
    ∀ j, (p.lean ≤ 0 → (pulledStep^[j] p).lean ≤ 0) ∧ (0 ≤ p.lean → 0 ≤ (pulledStep^[j] p).lean) := by
  intro j
  induction j generalizing p with
  | zero => exact ⟨id, id⟩
  | succ j ih =>
    obtain ⟨r0, r1⟩ := leading_rate p.firmness h.floor h.ceiling
    have e := pulled_lean p
    obtain ⟨a, b⟩ := ih (pulledStep p) (step_domain _ _ _ h)
    simp only [Function.iterate_succ_apply]
    exact ⟨fun l => a (by rw [e]; nlinarith), fun l => b (by rw [e]; nlinarith)⟩

/-- `navigate_mean`: at most 46 hidden corrections bring any domain point to the
mean, keeping the sign of the lean (`cure_run`). -/
theorem navigate_mean (p : PairQ) (h : Domain p) :
    ∃ hs : List Act, hs.length ≤ 46 ∧ ∃ q, liveQ defaultsQ p (hs.map Event.Unpublished) = some q ∧
      Domain q ∧ projectQ defaultsQ.zone q.lean = .Mean ∧
      (p.lean ≤ 0 → q.lean ≤ 0) ∧ (0 ≤ p.lean → 0 ≤ q.lean) := by
  obtain ⟨e, l⟩ := corr_walk (residual p) p
  refine ⟨_, by rw [l]; exact (residual_spec p h).1, _, e, pulled_iterate_domain p h _, ?_,
    (pulled_sign p h _).1, (pulled_sign p h _).2⟩
  have := ((cure_run p h) (residual p) le_rfl).2
  rwa [if_pos rfl] at this

def plusQ : Act := ⟨.Excess, none, .Excess, .Leading⟩
def minusQ : Act := ⟨.Deficiency, none, .Deficiency, .Leading⟩

theorem extreme_power : ((49 : ℚ) / 50) ^ 42 < 3 / 7 ∧ 2 / 5 < 1 - 7 / 5 * ((49 : ℚ) / 50) ^ 42 := by
  decide +kernel

private theorem plus_run : ∀ n (p : PairQ), Domain p → -(2 / 5) ≤ p.lean →
    ∃ q, liveQ defaultsQ p ((List.replicate n plusQ).map Event.Unpublished) = some q ∧
      Domain q ∧ p.lean ≤ q.lean ∧ 1 - q.lean ≤ (49 / 50) ^ n * (1 - p.lean) := by
  intro n
  induction n with
  | zero => intro p h _; exact ⟨p, rfl, h, le_rfl, by simp⟩
  | succ n ih =>
    intro p h lo
    have ha : admittedQ defaultsQ p plusQ = true := by
      have ne := pr_not_deficiency (z := defaultsQ.zone) (l := p.lean) (by rw [zone_d]; exact lo)
      unfold admittedQ plusQ
      revert ne
      generalize projectQ defaultsQ.zone p.lean = l
      cases l <;> simp [realizeP, composeP]
    obtain ⟨r0, r1⟩ := leading_rate p.firmness h.floor h.ceiling
    obtain ⟨l0, l1⟩ := abs_le.mp h.lean
    have hs : (stepQ defaultsQ p plusQ).lean =
        p.lean + rateQ defaultsQ p.firmness .Leading * (1 - p.lean) := rfl
    have up : p.lean ≤ (stepQ defaultsQ p plusQ).lean := by rw [hs]; nlinarith
    obtain ⟨q, e, hq, m, b⟩ := ih (stepQ defaultsQ p plusQ) (step_domain _ _ _ h) (by linarith)
    refine ⟨q, ?_, hq, le_trans up m, ?_⟩
    · simp only [List.replicate_succ, List.map_cons, liveQ, actOf, ha, if_true]; exact e
    · have : 1 - (stepQ defaultsQ p plusQ).lean ≤ 49 / 50 * (1 - p.lean) := by rw [hs]; nlinarith
      have pw : (0 : ℚ) ≤ (49 / 50) ^ n := by positivity
      calc 1 - q.lean ≤ (49 / 50) ^ n * (1 - (stepQ defaultsQ p plusQ).lean) := b
        _ ≤ (49 / 50) ^ n * (49 / 50 * (1 - p.lean)) := mul_le_mul_of_nonneg_left this pw
        _ = (49 / 50) ^ (n + 1) * (1 - p.lean) := by ring

private theorem minus_run : ∀ n (p : PairQ), Domain p → p.lean ≤ 2 / 5 →
    ∃ q, liveQ defaultsQ p ((List.replicate n minusQ).map Event.Unpublished) = some q ∧
      Domain q ∧ q.lean ≤ p.lean ∧ 1 + q.lean ≤ (49 / 50) ^ n * (1 + p.lean) := by
  intro n
  induction n with
  | zero => intro p h _; exact ⟨p, rfl, h, le_rfl, by simp⟩
  | succ n ih =>
    intro p h hi
    have ha : admittedQ defaultsQ p minusQ = true := by
      have ne := pr_not_excess (z := defaultsQ.zone) (l := p.lean) (by rw [zone_d]; exact hi)
      unfold admittedQ minusQ
      revert ne
      generalize projectQ defaultsQ.zone p.lean = l
      cases l <;> simp [realizeP, composeP]
    obtain ⟨r0, r1⟩ := leading_rate p.firmness h.floor h.ceiling
    obtain ⟨l0, l1⟩ := abs_le.mp h.lean
    have hs : (stepQ defaultsQ p minusQ).lean =
        p.lean + rateQ defaultsQ p.firmness .Leading * (-1 - p.lean) := rfl
    have dn : (stepQ defaultsQ p minusQ).lean ≤ p.lean := by rw [hs]; nlinarith
    obtain ⟨q, e, hq, m, b⟩ := ih (stepQ defaultsQ p minusQ) (step_domain _ _ _ h) (by linarith)
    refine ⟨q, ?_, hq, le_trans m dn, ?_⟩
    · simp only [List.replicate_succ, List.map_cons, liveQ, actOf, ha, if_true]; exact e
    · have : 1 + (stepQ defaultsQ p minusQ).lean ≤ 49 / 50 * (1 + p.lean) := by rw [hs]; nlinarith
      have pw : (0 : ℚ) ≤ (49 / 50) ^ n := by positivity
      calc 1 + q.lean ≤ (49 / 50) ^ n * (1 + (stepQ defaultsQ p minusQ).lean) := b
        _ ≤ (49 / 50) ^ n * (49 / 50 * (1 + p.lean)) := mul_le_mul_of_nonneg_left this pw
        _ = (49 / 50) ^ (n + 1) * (1 + p.lean) := by ring

/-- `navigate_extreme`: from a domain point outside the opposite extreme, 42 like
extreme aims reach that extreme, since (49/50)^42·(7/5) < 3/5. -/
theorem navigate_extreme (p : PairQ) (h : Domain p) :
    (-(2 / 5) ≤ p.lean → ∃ q, liveQ defaultsQ p ((List.replicate 42 plusQ).map Event.Unpublished) =
        some q ∧ Domain q ∧ projectQ defaultsQ.zone q.lean = .Excess) ∧
      (p.lean ≤ 2 / 5 → ∃ q, liveQ defaultsQ p ((List.replicate 42 minusQ).map Event.Unpublished) =
        some q ∧ Domain q ∧ projectQ defaultsQ.zone q.lean = .Deficiency) := by
  obtain ⟨k1, -⟩ := extreme_power
  obtain ⟨l0, l1⟩ := abs_le.mp h.lean
  have pw : (0 : ℚ) ≤ (49 / 50) ^ 42 := by positivity
  constructor
  · intro lo
    obtain ⟨q, e, hq, -, b⟩ := plus_run 42 p h lo
    refine ⟨q, e, hq, pr_excess ?_⟩
    rw [zone_d]
    have : (49 / 50 : ℚ) ^ 42 * (1 - p.lean) ≤ (49 / 50) ^ 42 * (7 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith) pw
    nlinarith
  · intro hi
    obtain ⟨q, e, hq, -, b⟩ := minus_run 42 p h hi
    refine ⟨q, e, hq, pr_deficiency (by rw [zone_d]; norm_num) ?_⟩
    rw [zone_d]
    have : (49 / 50 : ℚ) ^ 42 * (1 + p.lean) ≤ (49 / 50) ^ 42 * (7 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith) pw
    nlinarith

/-- `reach_cell`: at most 88 hidden acts take any domain point to any cell; to an
extreme from the opposite side the walk crosses the mean on its own side. -/
theorem reach_cell (p : PairQ) (h : Domain p) (e : Position) :
    ∃ hs : List Act, hs.length ≤ 88 ∧ ∃ q, liveQ defaultsQ p (hs.map Event.Unpublished) = some q ∧
      Domain q ∧ projectQ defaultsQ.zone q.lean = e := by
  obtain ⟨hm, lm, m, em, dm, pm, -, -⟩ := navigate_mean p h
  obtain ⟨m1, m2⟩ := of_mean pm
  rw [zone_d] at m1 m2
  cases e with
  | Mean => exact ⟨hm, by omega, m, em, dm, pm⟩
  | Excess =>
    by_cases lo : -(2 / 5) ≤ p.lean
    · obtain ⟨q, e, dq, pq⟩ := (navigate_extreme p h).1 lo
      exact ⟨_, by simp, q, e, dq, pq⟩
    · obtain ⟨q, e, dq, pq⟩ := (navigate_extreme m dm).1 (by linarith)
      refine ⟨hm ++ List.replicate 42 plusQ, by simp; omega, q, ?_, dq, pq⟩
      rw [List.map_append]; exact live_cat em e
  | Deficiency =>
    by_cases hi : p.lean ≤ 2 / 5
    · obtain ⟨q, e, dq, pq⟩ := (navigate_extreme p h).2 hi
      exact ⟨_, by simp, q, e, dq, pq⟩
    · obtain ⟨q, e, dq, pq⟩ := (navigate_extreme m dm).2 (by linarith)
      refine ⟨hm ++ List.replicate 42 minusQ, by simp; omega, q, ?_, dq, pq⟩
      rw [List.map_append]; exact live_cat em e

private theorem flag_single {s e : Position} (h : flag (afterP (.Disclosed s)) e = true) : e = s := by
  cases s <;> cases e <;> simp_all [afterP, flag]

/-- `like_then_correct` (A1's margin): from an extreme, one hidden like act and then
any act realizing the mean leave the lean beyond the dead zone by more than
47/12500, so the correction row's extreme cell is attained. -/
theorem like_then_correct (p : PairQ) (h : Domain p) (a : Act) (hm : a.realized = .Mean) :
    (projectQ defaultsQ.zone p.lean = .Excess →
      2 / 5 + 47 / 12500 < (stepQ defaultsQ (stepQ defaultsQ p ⟨.Mean, none, .Excess, .Leading⟩) a).lean) ∧
    (projectQ defaultsQ.zone p.lean = .Deficiency →
      (stepQ defaultsQ (stepQ defaultsQ p ⟨.Mean, none, .Deficiency, .Leading⟩) a).lean <
        -(2 / 5 + 47 / 12500)) := by
  have en : ∀ l, enabledP l a.realized = true := by intro l; rw [hm]; cases l <;> rfl
  exact ⟨fun hp => (a1_excess p h hp a (en _)).1, fun hp => (a1_deficiency p h hp a (en _)).1⟩

/-- Every cell of an act's row is attained from any domain point by at most 134
hidden acts and then the act (RQ41 §5.2). -/
theorem cell_witness (m : PairQ) (hd : Domain m) (a : Act) (k : Category)
    (hk : categoryQ a = some k) (e : Position) (he : flag (afterP k) e = true) :
    ∃ hs : List Act, hs.length ≤ 134 ∧ ∃ q,
      liveQ defaultsQ m (hs.map Event.Unpublished ++ [Event.Published a]) = some q ∧
        projectQ defaultsQ.zone q.lean = e := by
  have hw := weight_of_category hk
  have hy := realized_of_category hk
  have adm : ∀ x : PairQ, projectQ defaultsQ.zone x.lean ∈ preCells k →
      admittedQ defaultsQ x a = true := fun x hx => (admitted_category _ _ _).mpr ⟨k, hk, hx⟩
  have fin : ∀ (hs : List Act) (x : PairQ), liveQ defaultsQ m (hs.map Event.Unpublished) = some x →
      projectQ defaultsQ.zone x.lean ∈ preCells k →
      liveQ defaultsQ m (hs.map Event.Unpublished ++ [Event.Published a]) =
        some (stepQ defaultsQ x a) := fun hs x ex hx => live_cat ex (live_public (adm x hx))
  have lean_of : ∀ x : PairQ, (stepQ defaultsQ x a).lean =
      x.lean + rateQ defaultsQ x.firmness .Leading * (targetQ a.realized - x.lean) := by
    intro x; simp only [stepQ, hw]
  have hz : (0 : ℚ) ≤ defaultsQ.zone := by rw [zone_d]; norm_num
  -- a correction from an extreme x1 at count n + 1 left at count one, then the act
  have to_mean : ∀ (hs : List Act) (x1 : PairQ), hs.length ≤ 88 →
      liveQ defaultsQ m (hs.map Event.Unpublished) = some x1 → Domain x1 →
      projectQ defaultsQ.zone x1.lean ∈ preCells k → projectQ defaultsQ.zone x1.lean ≠ .Mean →
      a.realized = .Mean →
      ∃ hs : List Act, hs.length ≤ 134 ∧ ∃ q,
        liveQ defaultsQ m (hs.map Event.Unpublished ++ [Event.Published a]) = some q ∧
          projectQ defaultsQ.zone q.lean = .Mean := by
    intro hs x1 hl ex1 dx1 pre1 ne1 hr
    have rpos : residual x1 ≠ 0 := fun z => ne1 ((residual_zero_iff x1 dx1).mp z)
    have rle := (residual_spec x1 dx1).1
    obtain ⟨ew, lw⟩ := corr_walk (residual x1 - 1) x1
    obtain ⟨-, side⟩ := cure_run x1 dx1 (residual x1 - 1) (by omega)
    rw [if_neg (by omega)] at side
    obtain ⟨-, last⟩ := cure_run x1 dx1 (residual x1) le_rfl
    rw [if_pos rfl] at last
    refine ⟨hs ++ walk corrAct (residual x1 - 1) x1, by simp [lw]; omega, _,
      fin _ _ (by rw [List.map_append]; exact live_cat ex1 ew) (by rw [side]; exact pre1), ?_⟩
    have cong : stepQ defaultsQ (pulledStep^[residual x1 - 1] x1) a =
        pulledStep (pulledStep^[residual x1 - 1] x1) :=
      stepQ_congr defaultsQ _ (by rw [hr]) (by rw [hw])
    rw [cong, ← Function.iterate_succ_apply' pulledStep,
      show (residual x1 - 1).succ = residual x1 by omega]
    exact last
  rcases k with s | d | d
  · -- the zero shift: a singleton row
    have es := flag_single he
    subst es
    obtain ⟨hs, hl, x, ex, dx, px⟩ := reach_cell m hd e
    have pre : projectQ defaultsQ.zone x.lean ∈ preCells (.Disclosed e) := by simp [preCells, px]
    obtain ⟨k', hk', f⟩ := post_cell defaultsQ hz x dx a (adm x pre)
    rw [hk] at hk'; cases hk'
    exact ⟨hs, by omega, _, fin hs x ex pre, flag_single f⟩
  · simp only at hy
    cases d with
    | Lower =>
      -- from the excess to the mean: the row {0, +1}
      cases e with
      | Deficiency => simp [afterP, flag] at he
      | Mean =>
        obtain ⟨hs, hl, x, ex, dx, px⟩ := reach_cell m hd .Excess
        exact to_mean hs x hl ex dx (by simp [preCells, px]) (by rw [px]; simp) hy
      | Excess =>
        obtain ⟨hs, hl, x, ex, dx, px⟩ := reach_cell m hd .Excess
        have hb : admittedQ defaultsQ x ⟨.Mean, none, .Excess, .Leading⟩ = true := by
          unfold admittedQ; rw [px]; rfl
        have p2 := r1_unpulled_preserves x dx .Excess .Leading px
        refine ⟨hs ++ [⟨.Mean, none, .Excess, .Leading⟩], by simp; omega, _,
          fin _ (stepQ defaultsQ x ⟨.Mean, none, .Excess, .Leading⟩)
            (by rw [List.map_append]; exact live_cat ex (by simp [liveQ, actOf, hb]))
            (by rw [p2]; simp [preCells]), ?_⟩
        exact pr_excess (by rw [zone_d]; linarith [(like_then_correct x dx a hy).1 px])
    | Raise =>
      cases e with
      | Excess => simp [afterP, flag] at he
      | Mean =>
        obtain ⟨hs, hl, x, ex, dx, px⟩ := reach_cell m hd .Deficiency
        exact to_mean hs x hl ex dx (by simp [preCells, px]) (by rw [px]; simp) hy
      | Deficiency =>
        obtain ⟨hs, hl, x, ex, dx, px⟩ := reach_cell m hd .Deficiency
        have hb : admittedQ defaultsQ x ⟨.Mean, none, .Deficiency, .Leading⟩ = true := by
          unfold admittedQ; rw [px]; rfl
        have p2 := r1_unpulled_preserves x dx .Deficiency .Leading px
        refine ⟨hs ++ [⟨.Mean, none, .Deficiency, .Leading⟩], by simp; omega, _,
          fin _ (stepQ defaultsQ x ⟨.Mean, none, .Deficiency, .Leading⟩)
            (by rw [List.map_append]; exact live_cat ex (by simp [liveQ, actOf, hb]))
            (by rw [p2]; simp [preCells]), ?_⟩
        exact pr_deficiency hz (by rw [zone_d]; linarith [(like_then_correct x dx a hy).2 px])
  · cases d with
    | Lower =>
      simp only at hy
      cases e with
      | Excess => simp [afterP, flag] at he
      | Deficiency =>
        obtain ⟨hs, hl, x, ex, dx, px⟩ := reach_cell m hd .Deficiency
        obtain ⟨r0, r1⟩ := leading_rate x.firmness dx.floor dx.ceiling
        obtain ⟨l0, l1⟩ := abs_le.mp dx.lean
        have lo := of_deficiency px
        refine ⟨hs, by omega, _, fin hs x ex (by simp [preCells, px]),
          pr_deficiency hz ?_⟩
        rw [lean_of, hy]; simp only [targetQ]; nlinarith
      | Mean =>
        obtain ⟨hs, hl, x, ex, dx, px⟩ := reach_cell m hd .Excess
        obtain ⟨hm, lm, y, ey, dy, py, -, pos⟩ := navigate_mean x dx
        have hx := of_excess px
        rw [zone_d] at hx
        have y0 := pos (by linarith)
        obtain ⟨y1, -⟩ := of_mean py
        rw [zone_d] at y1
        obtain ⟨r0, r1⟩ := leading_rate y.firmness dy.floor dy.ceiling
        refine ⟨hs ++ hm, by simp; omega, _,
          fin _ y (by rw [List.map_append]; exact live_cat ex ey) (by simp [preCells, py]),
          pr_mean (by rw [lean_of, hy, zone_d]; simp only [targetQ]; nlinarith)
            (by rw [lean_of, hy, zone_d]; simp only [targetQ]; nlinarith)⟩
    | Raise =>
      simp only at hy
      cases e with
      | Deficiency => simp [afterP, flag] at he
      | Excess =>
        obtain ⟨hs, hl, x, ex, dx, px⟩ := reach_cell m hd .Excess
        obtain ⟨r0, r1⟩ := leading_rate x.firmness dx.floor dx.ceiling
        obtain ⟨l0, l1⟩ := abs_le.mp dx.lean
        have lo := of_excess px
        refine ⟨hs, by omega, _, fin hs x ex (by simp [preCells, px]), pr_excess ?_⟩
        rw [lean_of, hy]; simp only [targetQ]; nlinarith
      | Mean =>
        obtain ⟨hs, hl, x, ex, dx, px⟩ := reach_cell m hd .Deficiency
        obtain ⟨hm, lm, y, ey, dy, py, neg, -⟩ := navigate_mean x dx
        have hx := of_deficiency px
        rw [zone_d] at hx
        have y0 := neg (by linarith)
        obtain ⟨-, y1⟩ := of_mean py
        rw [zone_d] at y1
        obtain ⟨r0, r1⟩ := leading_rate y.firmness dy.floor dy.ceiling
        refine ⟨hs ++ hm, by simp; omega, _,
          fin _ y (by rw [List.map_append]; exact live_cat ex ey) (by simp [preCells, py]),
          pr_mean (by rw [lean_of, hy, zone_d]; simp only [targetQ]; nlinarith)
            (by rw [lean_of, hy, zone_d]; simp only [targetQ]; nlinarith)⟩

/-- `unrestricted_feasible`: every word of valid categories is the erasure of an
admitted history at a cut from any domain point. -/
theorem unrestricted_feasible :
    ∀ (rec : List Act) (p : PairQ), Domain p → (∀ a ∈ rec, categoryQ a ≠ none) →
      ∃ tr, AtCut tr ∧ eraseQ tr = rec ∧ ∃ q, liveQ defaultsQ p tr = some q ∧ Domain q := by
  intro rec
  induction rec with
  | nil => intro p h _; exact ⟨[], Or.inl rfl, rfl, p, rfl, h⟩
  | cons a rest ih =>
    intro p h valid
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (valid a List.mem_cons_self)
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (pre_cells_ne k)
    obtain ⟨hs, -, x, ex, dx, px⟩ := reach_cell p h l
    have ha : admittedQ defaultsQ x a = true := (admitted_category _ _ _).mpr ⟨k, hk, px ▸ hl⟩
    obtain ⟨tr, cut, er, q, eq, dq⟩ :=
      ih (stepQ defaultsQ x a) (step_domain _ _ _ dx) (fun b hb => valid b (List.mem_cons_of_mem _ hb))
    refine ⟨hs.map Event.Unpublished ++ Event.Published a :: tr, ?_, ?_, q, ?_, dq⟩
    · right
      rcases cut with rfl | ⟨pre, b, rfl⟩
      · exact ⟨hs.map Event.Unpublished, a, rfl⟩
      · exact ⟨hs.map Event.Unpublished ++ Event.Published a :: pre, b, by simp⟩
    · rw [erase_append, erase_unpublished]; simp [eraseQ, er]
    · exact live_cat ex (by simp only [liveQ, actOf, ha, if_true]; exact eq)

private theorem boundary_unmarked : ∀ rec, boundaryP unmarkedP rec = unmarkedP := by
  intro rec
  induction rec with
  | nil => rfl
  | cons a rest ih =>
    simp only [boundaryP, List.foldl_cons] at ih ⊢
    have : stepEv unmarkedP (categoryQ a) = unmarkedP := by
      cases categoryQ a <;> rfl
    rw [this]; exact ih

private theorem after_occupied (k : Category) : occupiedP (afterP k) = true := by
  rcases k with (_ | _ | _) | (_ | _) | (_ | _) <;> rfl

/-- The boundary is occupied exactly when the initial set is and every event is
valid; an invalid event is the absorbing empty sink. -/
theorem boundary_occupied :
    ∀ (rec : List Act) (s : Projections),
      occupiedP (boundaryP s rec) = true ↔ occupiedP s = true ∧ ∀ a ∈ rec, categoryQ a ≠ none := by
  intro rec
  induction rec with
  | nil => intro s; simp [boundaryP]
  | cons a rest ih =>
    intro s
    have e : boundaryP s (a :: rest) = boundaryP (stepEv s (categoryQ a)) rest := rfl
    rw [e]
    cases hc : categoryQ a with
    | none =>
      simp only [stepEv, boundary_unmarked]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨-, v⟩; exact absurd hc (v a List.mem_cons_self)
    | some k =>
      by_cases occ : occupiedP s = true
      · simp only [stepEv, occ, if_true]
        rw [ih]
        constructor
        · rintro ⟨-, v⟩
          refine ⟨trivial, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · rw [hc]; simp
          · exact v b hb
        · rintro ⟨-, v⟩; exact ⟨after_occupied k, fun b hb => v b (List.mem_cons_of_mem _ hb)⟩
      · simp only [stepEv, occ, Bool.false_eq_true, if_false, boundary_unmarked]
        constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨o, -⟩; exact o.elim

/-- The boundary projection of the unrestricted language at the defaults. -/
def UBoundary (C : List PairQ) (rec : List Act) (e : Position) : Prop :=
  ∃ p ∈ C, ∃ tr, AtCut tr ∧ eraseQ tr = rec ∧ ∃ q, liveQ defaultsQ p tr = some q ∧
    projectQ defaultsQ.zone q.lean = e

/-- The live projection of the unrestricted language at the defaults. -/
def ULive (C : List PairQ) (rec : List Act) (e : Position) : Prop :=
  ∃ p ∈ C, ∃ tr, eraseQ tr = rec ∧ ∃ q, liveQ defaultsQ p tr = some q ∧
    projectQ defaultsQ.zone q.lean = e

/-- `unrestricted_complete`: every cell the envelope marks at the boundary is the
endpoint of some admitted history at a cut erasing to the record, at most 134
hidden acts in the last gap and 88 in the others. -/
theorem unrestricted_complete (C : List PairQ) (hd : ∀ p ∈ C, Domain p) (rec : List Act)
    (e : Position) (he : flag (boundaryP (initialP defaultsQ.zone C) rec) e = true) :
    UBoundary C rec e := by
  induction rec using List.reverseRecOn with
  | nil =>
    obtain ⟨p, hp, pe⟩ := (flag_initial _ _ _).mp he
    exact ⟨p, hp, [], Or.inl rfl, rfl, p, rfl, pe⟩
  | append_singleton r a _ =>
    rw [boundary_snoc] at he
    have occ : occupiedP (boundaryP (initialP defaultsQ.zone C) r) = true := by
      cases hc : categoryQ a with
      | none => rw [hc] at he; cases e <;> simp [stepEv, unmarkedP, flag] at he
      | some k =>
        rw [hc] at he
        by_contra n
        simp only [stepEv, Bool.not_eq_true] at n he
        rw [n] at he
        cases e <;> simp [unmarkedP, flag] at he
    obtain ⟨k, hk⟩ : ∃ k, categoryQ a = some k := by
      cases hc : categoryQ a with
      | none => rw [hc] at he; cases e <;> simp [stepEv, unmarkedP, flag] at he
      | some k => exact ⟨k, rfl⟩
    rw [hk] at he
    simp only [stepEv, occ, if_true] at he
    obtain ⟨o0, valid⟩ := (boundary_occupied r _).mp occ
    obtain ⟨p, hp⟩ : ∃ p, p ∈ C := by
      cases C with
      | nil => simp [initialP, occupiedP] at o0
      | cons x _ => exact ⟨x, List.mem_cons_self⟩
    obtain ⟨tr, -, er, m, em, dm⟩ := unrestricted_feasible r p (hd p hp) valid
    obtain ⟨hs, -, q, eq, pq⟩ := cell_witness m dm a k hk e he
    refine ⟨p, hp, tr ++ (hs.map Event.Unpublished ++ [Event.Published a]), Or.inr ⟨tr ++ hs.map Event.Unpublished, a, by simp⟩,
      ?_, q, live_cat em eq, pq⟩
    rw [erase_append, erase_append, erase_unpublished, er]; simp [eraseQ]

/-- The boundary envelope at the defaults is exact: a cell is marked exactly when
some unrestricted history at a cut ends in it. -/
theorem unrestricted_boundary_exact (C : List PairQ) (hd : ∀ p ∈ C, Domain p) (rec : List Act)
    (e : Position) :
    flag (boundaryP (initialP defaultsQ.zone C) rec) e = true ↔ UBoundary C rec e := by
  refine ⟨unrestricted_complete C hd rec e, ?_⟩
  rintro ⟨p, hp, tr, cut, rfl, q, eq, rfl⟩
  exact (unrestricted_sound defaultsQ (by rw [zone_d]; norm_num) C hd p hp tr q eq).2 cut

/-- `unrestricted_live_full`: after any admitted history from the domain, at most
88 trailing hidden acts reach each cell; the erasure is unchanged. -/
theorem unrestricted_live_full (p : PairQ) (hd : Domain p) (tr : List Event) (m : PairQ)
    (hm : liveQ defaultsQ p tr = some m) (e : Position) :
    ∃ tail : List Act, tail.length ≤ 88 ∧ eraseQ (tr ++ tail.map Event.Unpublished) = eraseQ tr ∧
      ∃ q, liveQ defaultsQ p (tr ++ tail.map Event.Unpublished) = some q ∧
        projectQ defaultsQ.zone q.lean = e := by
  obtain ⟨hs, hl, q, eq, -, pq⟩ := reach_cell m (liveQ_domain _ tr p m hd hm) e
  exact ⟨hs, hl, by rw [erase_append, erase_unpublished, List.append_nil], q, live_cat hm eq, pq⟩

/-- The live envelope at the defaults is exact: full when the boundary is occupied,
empty otherwise. -/
theorem unrestricted_live_exact (C : List PairQ) (hd : ∀ p ∈ C, Domain p) (rec : List Act)
    (e : Position) :
    flag (liveP (initialP defaultsQ.zone C) rec) e = true ↔ ULive C rec e := by
  constructor
  · intro he
    have occ : occupiedP (boundaryP (initialP defaultsQ.zone C) rec) = true := by
      by_contra n
      simp only [liveP, liveOf, Bool.not_eq_true] at n he
      rw [n] at he
      cases e <;> simp [unmarkedP, flag] at he
    obtain ⟨e', fe'⟩ : ∃ e', flag (boundaryP (initialP defaultsQ.zone C) rec) e' = true := by
      revert occ
      generalize boundaryP (initialP defaultsQ.zone C) rec = b
      obtain ⟨d, mm, x⟩ := b
      intro occ
      cases d
      · cases mm
        · cases x
          · simp [occupiedP] at occ
          · exact ⟨.Excess, rfl⟩
        · exact ⟨.Mean, rfl⟩
      · exact ⟨.Deficiency, rfl⟩
    obtain ⟨p, hp, tr, -, rfl, m, em, -⟩ := unrestricted_complete C hd rec e' fe'
    obtain ⟨tail, -, er, q, eq, pq⟩ := unrestricted_live_full p (hd p hp) tr m em e
    exact ⟨p, hp, _, er, q, eq, pq⟩
  · rintro ⟨p, hp, tr, rfl, q, eq, rfl⟩
    exact (unrestricted_sound defaultsQ (by rw [zone_d]; norm_num) C hd p hp tr q eq).1

/-- `unrestricted_live_abstains` (with `r12_robust_pull`): under unrestricted gaps,
whenever the record is consistent with a domain initial set, no record-based pull
realizes the mean on every live endpoint; unconditional advice of this kind must
abstain. -/
theorem unrestricted_live_abstains (C : List PairQ) (hd : ∀ p ∈ C, Domain p) (rec : List Act)
    (hocc : occupiedP (boundaryP (initialP defaultsQ.zone C) rec) = true) :
    ¬ ∃ f : List Act → Option Direction, ∀ p ∈ C, ∀ tr, eraseQ tr = rec → ∀ q,
      liveQ defaultsQ p tr = some q →
        realizeP .Mean (f rec) (projectQ defaultsQ.zone q.lean) = some .Mean := by
  have full : ∀ e, ULive C rec e := fun e => (unrestricted_live_exact C hd rec e).mp (by
    simp only [liveP, liveOf, hocc, if_true]; exact flag_full e)
  obtain ⟨pD, hpD, tD, eD, qD, lD, prD⟩ := full .Deficiency
  obtain ⟨pE, hpE, tE, eE, qE, lE, prE⟩ := full .Excess
  rintro ⟨f, hf⟩
  have robust := (r12_robust_pull defaultsQ [qD, qE] rec (by simp)).1.mp
    ⟨f, fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hf pD hpD tD eD q lD
      · rw [List.mem_singleton.mp hq]; exact hf pE hpE tE eE qE lE⟩
  obtain ⟨e, he⟩ := robust
  have a := he qD (by simp)
  have b := he qE (by simp)
  rw [prD] at a; rw [prE] at b
  rw [← a] at b
  cases b

/-! ## Axiom footprints -/

/-- info: 'Ethos.Verification.Observer.category_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms category_exact
/-- info: 'Ethos.Verification.Observer.category_fiber' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms category_fiber
/-- info: 'Ethos.Verification.Observer.pre_cells_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pre_cells_ne
/-- info: 'Ethos.Verification.Observer.admitted_category' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms admitted_category
/-- info: 'Ethos.Verification.Observer.unrestricted_after_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms unrestricted_after_exact
/-- info: 'Ethos.Verification.Observer.flag_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flag_initial
/-- info: 'Ethos.Verification.Observer.defaults_like_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defaults_like_keep
/-- info: 'Ethos.Verification.Observer.occupied_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms occupied_eq
/-- info: 'Ethos.Verification.Observer.unrestricted_step_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unrestricted_step_eq
/-- info: 'Ethos.Verification.Observer.unrestricted_live_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unrestricted_live_eq
/-- info: 'Ethos.Verification.Observer.u8_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u8_add_one
/-- info: 'Ethos.Verification.Observer.least_firmness_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms least_firmness_from_spec
/-- info: 'Ethos.Verification.Observer.unrestricted_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_from_spec
/-- info: 'Ethos.Verification.Observer.unrestricted_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_exact
/-- info: 'Ethos.Verification.Observer.realized_of_category' depends on axioms: [propext] -/
#guard_msgs in
#print axioms realized_of_category
/-- info: 'Ethos.Verification.Observer.occupied_of_flag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms occupied_of_flag
/-- info: 'Ethos.Verification.Observer.flag_full' does not depend on any axioms -/
#guard_msgs in
#print axioms flag_full
/-- info: 'Ethos.Verification.Observer.post_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms post_cell
/-- info: 'Ethos.Verification.Observer.unrestricted_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_last
/-- info: 'Ethos.Verification.Observer.unrestricted_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_sound
/-- info: 'Ethos.Verification.Observer.like_keep_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms like_keep_mem
/-- info: 'Ethos.Verification.Observer.firmness_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firmness_step
/-- info: 'Ethos.Verification.Observer.firmness_floor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firmness_floor_sound
/-- info: 'Ethos.Verification.Observer.floor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms floor_sound
/-- info: 'Ethos.Verification.Observer.conditional_within_unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conditional_within_unrestricted
/-- info: 'Ethos.Verification.Observer.weight_of_category' depends on axioms: [propext] -/
#guard_msgs in
#print axioms weight_of_category
/-- info: 'Ethos.Verification.Observer.navigate_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms navigate_mean
/-- info: 'Ethos.Verification.Observer.extreme_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extreme_power
/-- info: 'Ethos.Verification.Observer.navigate_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms navigate_extreme
/-- info: 'Ethos.Verification.Observer.reach_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_cell
/-- info: 'Ethos.Verification.Observer.like_then_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms like_then_correct
/-- info: 'Ethos.Verification.Observer.cell_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cell_witness
/-- info: 'Ethos.Verification.Observer.unrestricted_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_feasible
/-- info: 'Ethos.Verification.Observer.boundary_occupied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms boundary_occupied
/-- info: 'Ethos.Verification.Observer.unrestricted_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_complete
/-- info: 'Ethos.Verification.Observer.unrestricted_boundary_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_boundary_exact
/-- info: 'Ethos.Verification.Observer.unrestricted_live_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_live_full
/-- info: 'Ethos.Verification.Observer.unrestricted_live_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_live_exact
/-- info: 'Ethos.Verification.Observer.unrestricted_live_abstains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unrestricted_live_abstains

end Ethos.Verification.Observer
