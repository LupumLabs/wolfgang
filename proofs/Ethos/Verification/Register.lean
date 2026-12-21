import Register.Funs
import Ethos.Verification.TableClosure

open Aeneas Aeneas.Std Result

/-!
# The decree register's pure core (R-8, R-16, R-28)

The private `register` test target restates `Ψήφισμα::κρατεῖ`, the
`Νομοθεσία::τιθέναι` fold and the `κρίνειν_ὁμόνοιαν` concord over fixed
arrays: a `Decree` is ten `u8` codes, a register 64 slots keyed by matter, a
log sixteen decrees with a used prefix. The `binding` module of the test target
checks the codes against production decrees; no theorem here crosses that
boundary.

* Read-back: `prevails_eq` (strict lexicographic on the eight keys weight,
  stamp, seal, wise, many, catalogue, rule, witnesses; `matter` and `leading`
  unread), `same_eq`, `enact_eq`, `prevailing_eq`, `fold_eq` (`List.foldl`
  over the used prefix), `accord_eq`, `concord_eq`, `agree_eq`. `rank` reads
  the keys as one base-256 number (`prevails_rank`), so the order facts are
  facts about `Nat`.
* Order: `prevails_irrefl`, `prevails_asymm`, `prevails_trans`,
  `prevails_total` (different keys); under `Sealed` (one seal, one matter and
  one `leading`, the production signature's guarantee) `rank_inj`,
  `prevails_antisymm` and `prevails_sealed_total` (strict and total on any
  two decrees, so on those of one matter): the residual closes the order.
* Enactment: `enact_other_slots`, `enact_idem` (same register, same report),
  `enact_comm` under `Sealed`, `enact_reports` (the report is true exactly when
  the decree now prevails).
* Fold: `prevailing_fold_max` (under `Sealed`, the prevailing decree is the one
  of its matter no other prevails over), `prevailing_fold_none`, `fold_dup`
  (equal sets of decrees, so any duplication) and `fold_perm`.
* Concord: `concord_partition` (each present matter in exactly one table, an
  absent one in none), `concord_symm`, `agree_iff` (exact non-empty register
  equality), `fold_agree`.
* Kernel witnesses (`decide +kernel`), each with an `_extracted` transfer:
  `empty_disagree`, `later_lighter_loses` (R-8's lex posterior does not
  displace weight), `tie_falls_to_catalogue` (then rule, then witnesses),
  `same_leading_differ` (R-16 provenance) and `unsealed_order_dependent`
  (equal keys, two `leading`s: the fold depends on arrival order).
-/

namespace Ethos.Verification.Register

open register Ethos.Verification.TableClosure

/-! ## Machine words -/

theorem u8_ge (a b : U8) : a >= b ↔ b.val ≤ a.val := by simp [GE.ge, UScalar.le_equiv]

theorem u8_eq (a b : U8) : a = b ↔ a.val = b.val := UScalar.eq_equiv a b

theorem u8_bound (a : U8) : a.val < 256 := by
  have := a.hBounds; simpa [UScalarTy.numBits] using this

theorem u8_succ (x : U8) (h : x.val < 255) : ∃ y, x + 1#u8 = ok y ∧ y.val = x.val + 1 := by
  have sum := UScalar.add_equiv x 1#u8
  split at sum <;> simp_all
  omega

theorem u8_gt_dec (a b : U8) : decide (a > b) = decide (b.val < a.val) := by
  simp [GT.gt, UScalar.lt_equiv]

theorem u8_bne (a b : U8) : (a != b) = !decide (a.val = b.val) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.val ≠ b.val := fun e => h ((u8_eq a b).mpr e)
    simp [h, this]

theorem index_cast {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (x : U8)
    (h : x.val < n.val) : Array.index_usize a (UScalar.cast .Usize x) = ok (cell a x.val) := by
  have hl : x.val < a.val.length := by rw [len]; exact h
  simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl, cell,
    List.getD_eq_getElem?_getD]

theorem update_cast {α : Type} [Inhabited α] (a : Array α 64#usize) (x : U8) (v : α)
    (h : x.val < 64) :
    Array.update a (UScalar.cast .Usize x) v =
      ok (tab (fun k => if k = x.val then v else cell a k)) := by
  have hl : x.val < a.val.length := by rw [len64]; exact h
  simp only [Array.update, Array.getElem?_Usize_eq, U8.cast_Usize_val_eq,
    List.getElem?_eq_getElem hl, Result.ok.injEq]
  apply array_ext
  intro k hk
  simp only [show (64#usize).val = 64 from rfl] at hk
  rw [cell_tab _ hk]
  simp only [cell, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : k = x.val
  · subst e; simp [h]
  · simp [e, Ne.symm e]


/-! ## The order on the eight keys -/

/-- The keys `prevails` reads, in its order; `matter` and `leading` are not among them. -/
def keyOf (d : Decree) : List Nat :=
  [d.weight.val, d.stamp.val, d.«seal».val, d.wise.val, d.many.val, d.catalogue.val, d.rule.val,
    d.witnesses.val]

/-- Strict lexicographic `>` on equal-length key lists. -/
def lexGt : List Nat → List Nat → Bool
  | x :: xs, y :: ys => if x = y then lexGt xs ys else decide (y < x)
  | _, _ => false

/-- `prevails` is the strict lexicographic order on the eight keys. -/
theorem prevails_eq (a b : Decree) : prevails a b = ok (lexGt (keyOf a) (keyOf b)) := by
  simp only [prevails, keyOf, lexGt, u8_bne, u8_gt_dec]
  by_cases h1 : a.weight.val = b.weight.val <;> simp only [h1, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]
  by_cases h2 : a.stamp.val = b.stamp.val <;> simp only [h2, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]
  by_cases h3 : a.«seal».val = b.«seal».val <;> simp only [h3, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]
  by_cases h4 : a.wise.val = b.wise.val <;> simp only [h4, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]
  by_cases h5 : a.many.val = b.many.val <;> simp only [h5, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]
  by_cases h6 : a.catalogue.val = b.catalogue.val <;> simp only [h6, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]
  by_cases h7 : a.rule.val = b.rule.val <;> simp only [h7, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]
  by_cases h8 : a.witnesses.val = b.witnesses.val <;> simp [h8]

/-- The eight keys as one number, base 256; most significant first. -/
def rank (d : Decree) : Nat :=
  ((((((d.weight.val * 256 + d.stamp.val) * 256 + d.«seal».val) * 256 + d.wise.val) * 256
    + d.many.val) * 256 + d.catalogue.val) * 256 + d.rule.val) * 256 + d.witnesses.val

theorem lexGt_rank (a b : Decree) : lexGt (keyOf a) (keyOf b) = decide (rank b < rank a) := by
  have := u8_bound a.weight; have := u8_bound b.weight
  have := u8_bound a.stamp; have := u8_bound b.stamp
  have := u8_bound a.«seal»; have := u8_bound b.«seal»
  have := u8_bound a.wise; have := u8_bound b.wise
  have := u8_bound a.many; have := u8_bound b.many
  have := u8_bound a.catalogue; have := u8_bound b.catalogue
  have := u8_bound a.rule; have := u8_bound b.rule
  have := u8_bound a.witnesses; have := u8_bound b.witnesses
  simp only [keyOf, lexGt, rank]
  split_ifs <;> simp only [decide_eq_decide, Bool.false_eq, decide_eq_false_iff_not] <;> omega

theorem prevails_rank (a b : Decree) : prevails a b = ok (decide (rank b < rank a)) := by
  rw [prevails_eq, lexGt_rank]

theorem rank_eq_iff (a b : Decree) : rank a = rank b ↔ keyOf a = keyOf b := by
  have := u8_bound a.weight; have := u8_bound b.weight
  have := u8_bound a.stamp; have := u8_bound b.stamp
  have := u8_bound a.«seal»; have := u8_bound b.«seal»
  have := u8_bound a.wise; have := u8_bound b.wise
  have := u8_bound a.many; have := u8_bound b.many
  have := u8_bound a.catalogue; have := u8_bound b.catalogue
  have := u8_bound a.rule; have := u8_bound b.rule
  have := u8_bound a.witnesses; have := u8_bound b.witnesses
  simp only [rank, keyOf, List.cons.injEq, and_true]
  omega


deriving instance DecidableEq for register.Decree
deriving instance Inhabited for register.Decree

theorem same_eq (a b : Decree) : same a b = ok (decide (a = b)) := by
  cases a; cases b
  simp only [same, Decree.mk.injEq]
  split_ifs <;> simp_all

/-! ## The order -/

theorem prevails_irrefl (a : Decree) : prevails a a = ok false := by
  rw [prevails_rank]; simp

theorem prevails_asymm {a b : Decree} (h : prevails a b = ok true) : prevails b a = ok false := by
  rw [prevails_rank] at h ⊢; simp at h ⊢; omega

theorem prevails_trans {a b c : Decree} (h1 : prevails a b = ok true) (h2 : prevails b c = ok true) :
    prevails a c = ok true := by
  rw [prevails_rank] at h1 h2 ⊢; simp at h1 h2 ⊢; omega

/-- Different keys: one prevails. -/
theorem prevails_total {a b : Decree} (h : keyOf a ≠ keyOf b) :
    prevails a b = ok true ∨ prevails b a = ok true := by
  have := mt (rank_eq_iff a b).mp h
  rw [prevails_rank, prevails_rank]; simp; omega

/-- The production invariant: one seal, one deed, so one matter and one `leading`. -/
def Sealed (a b : Decree) : Prop := a.«seal» = b.«seal» → a.matter = b.matter ∧ a.leading = b.leading

def SealedList (l : List Decree) : Prop := ∀ a ∈ l, ∀ b ∈ l, Sealed a b

/-- Under `Sealed`, equal keys are the same decree: the residual closes the order. -/
theorem rank_inj {a b : Decree} (s : Sealed a b) (h : rank a = rank b) : a = b := by
  have k := (rank_eq_iff a b).mp h
  simp only [keyOf, List.cons.injEq, and_true] at k
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := k
  obtain ⟨m, l⟩ := s ((u8_eq _ _).mpr k3)
  cases a; cases b
  simp only [Decree.mk.injEq] at m l ⊢
  exact ⟨m, l, (u8_eq _ _).mpr k1, (u8_eq _ _).mpr k2, (u8_eq _ _).mpr k3, (u8_eq _ _).mpr k4,
    (u8_eq _ _).mpr k5, (u8_eq _ _).mpr k6, (u8_eq _ _).mpr k7, (u8_eq _ _).mpr k8⟩

theorem prevails_antisymm {a b : Decree} (s : Sealed a b) (h1 : prevails a b = ok false)
    (h2 : prevails b a = ok false) : a = b := by
  rw [prevails_rank] at h1 h2; simp at h1 h2
  exact rank_inj s (by omega)

/-- Under `Sealed`, a strict total order on any two decrees; the order on the decrees of
    one matter is the specialization the register uses. -/
theorem prevails_sealed_total {a b : Decree} (s : Sealed a b) (h : a ≠ b) : prevails a b = ok true ∨ prevails b a = ok true := by
  have := mt (rank_inj s) h
  rw [prevails_rank, prevails_rank]; simp; omega

/-! ## The register as slots -/

def view (r : enactment.Register) (k : Nat) : Option Decree := cell r.decrees k

theorem reg_ext {r s : enactment.Register} (h : ∀ k < 64, view r k = view s k) : r = s := by
  cases r; cases s
  congr 1
  exact array_ext (fun k hk => h k (by simpa using hk))

def emptyR : enactment.Register := ⟨tab (fun _ => none)⟩

theorem empty_eq : enactment.empty = ok emptyR := by
  simp only [enactment.empty, emptyR, repeat_tab]

theorem view_empty {k : Nat} (h : k < 64) : view emptyR k = none := cell_tab _ h

/-- Keep the standing decree unless the new one outranks it. -/
def choose : Option Decree → Decree → Option Decree
  | none, d => some d
  | some h, d => if rank h < rank d then some d else some h

def put (r : enactment.Register) (m : Nat) (v : Option Decree) : enactment.Register :=
  ⟨tab (fun k => if k = m then v else view r k)⟩

theorem view_put (r : enactment.Register) (m : Nat) (v : Option Decree) {k : Nat} (h : k < 64) :
    view (put r m v) k = if k = m then v else view r k := cell_tab _ h

/-- The model of `enact`. -/
def enactR (r : enactment.Register) (d : Decree) : enactment.Register × Bool :=
  if d.matter.val < 64 then
    match view r d.matter.val with
    | none => (put r d.matter.val (some d), true)
    | some h => if rank h < rank d then (put r d.matter.val (some d), true) else (r, decide (h = d))
  else (r, false)

theorem enact_eq (r : enactment.Register) (d : Decree) : enactment.enact r d = ok (enactR r d) := by
  unfold enactment.enact enactR
  by_cases hm : d.matter.val < 64
  · rw [if_neg (by rw [u8_ge]; simp; omega), if_pos hm]
    simp only [lift, bind_tc_ok, index_cast r.decrees d.matter (by simpa using hm)]
    rcases hv : view r d.matter.val with _ | h
    · simp only [view] at hv
      simp only [hv, update_cast _ _ _ hm, bind_tc_ok, put, view]
    · simp only [view] at hv
      simp only [hv, prevails_rank, bind_tc_ok, update_cast _ _ _ hm, same_eq]
      by_cases g : rank h < rank d
      · simp [g, put, view]
      · simp [g]
  · rw [if_pos (by rw [u8_ge]; simp; omega), if_neg hm]

theorem prevailing_eq (r : enactment.Register) (m : U8) :
    enactment.prevailing r m = ok (if m.val < 64 then view r m.val else none) := by
  unfold enactment.prevailing
  by_cases hm : m.val < 64
  · rw [if_neg (by rw [u8_ge]; simp; omega), if_pos hm]
    simp only [lift, bind_tc_ok, index_cast r.decrees m (by simpa using hm), view]
  · rw [if_pos (by rw [u8_ge]; simp; omega), if_neg hm]

/-- One matter's slot under one enactment. -/
def stepK (k : Nat) (o : Option Decree) (d : Decree) : Option Decree :=
  if d.matter.val = k then choose o d else o

theorem view_enact (r : enactment.Register) (d : Decree) {k : Nat} (hk : k < 64) :
    view (enactR r d).1 k = stepK k (view r k) d := by
  unfold enactR stepK
  by_cases hm : d.matter.val < 64
  · rw [if_pos hm]
    by_cases e : d.matter.val = k
    · subst e
      rcases hv : view r d.matter.val with _ | h
      · simp [view_put _ _ _ hk, choose]
      · by_cases g : rank h < rank d
        · simp [g, view_put _ _ _ hk, choose]
        · simp [g, choose, hv]
    · rcases hv : view r d.matter.val with _ | h
      · simp [view_put _ _ _ hk, Ne.symm e, e]
      · by_cases g : rank h < rank d
        · simp [g, view_put _ _ _ hk, Ne.symm e, e]
        · simp [g, e]
  · rw [if_neg hm]
    simp; intro e; omega


/-! ## Enactment -/

/-- An enactment touches only its own matter. -/
theorem enact_other_slots {r r' : enactment.Register} {d : Decree} {b : Bool} {m : U8}
    (e : enactment.enact r d = ok (r', b)) (h : m ≠ d.matter) :
    enactment.prevailing r' m = enactment.prevailing r m := by
  rw [enact_eq, Result.ok.injEq] at e
  have hr : r' = (enactR r d).1 := by rw [e]
  rw [prevailing_eq, prevailing_eq, hr]
  by_cases hm : m.val < 64
  · have hv : m.val ≠ d.matter.val := fun v => h ((u8_eq _ _).mpr v)
    simp only [hm, if_true, view_enact r d hm, stepK, Ne.symm hv, if_false]
  · simp [hm]

theorem choose_self (o : Option Decree) (d : Decree) : choose (choose o d) d = choose o d := by
  cases o with
  | none => simp [choose]
  | some h => by_cases g : rank h < rank d <;> simp [choose, g]

/-- Enacting twice is enacting once, with the same report. -/
theorem enact_idem {r r' : enactment.Register} {d : Decree} {b : Bool}
    (e : enactment.enact r d = ok (r', b)) : enactment.enact r' d = ok (r', b) := by
  rw [enact_eq, Result.ok.injEq] at e ⊢
  obtain ⟨rfl, rfl⟩ : r' = (enactR r d).1 ∧ b = (enactR r d).2 := by rw [e]; exact ⟨rfl, rfl⟩
  unfold enactR
  by_cases hm : d.matter.val < 64
  · simp only [hm, if_true]
    rcases hv : view r d.matter.val with _ | h
    · simp [view_put _ _ _ hm]
    · by_cases g : rank h < rank d
      · simp [g, view_put _ _ _ hm]
      · simp [g, hv]
  · simp [hm]

theorem choose_comm {o : Option Decree} {a b : Decree} (s : Sealed a b) :
    choose (choose o a) b = choose (choose o b) a := by
  have ab := rank_inj s
  cases o with
  | none =>
    simp only [choose]
    by_cases g1 : rank a < rank b <;> by_cases g2 : rank b < rank a <;> simp [g1, g2] <;>
      first | exact ab (by omega) | exact (ab (by omega)).symm
  | some h =>
    simp only [choose]
    by_cases g1 : rank h < rank a <;> by_cases g2 : rank h < rank b <;>
      by_cases g3 : rank a < rank b <;> by_cases g4 : rank b < rank a <;>
      simp [g1, g2, g3, g4] <;>
      first | omega | exact ab (by omega)

/-- Under `Sealed`, two enactments commute. -/
theorem enact_comm (r : enactment.Register) {a b : Decree} (s : Sealed a b) :
    (enactment.enact r a >>= fun p => enactment.enact p.1 b >>= fun q => ok q.1) =
      (enactment.enact r b >>= fun p => enactment.enact p.1 a >>= fun q => ok q.1) := by
  simp only [enact_eq, bind_tc_ok, Result.ok.injEq]
  apply reg_ext
  intro k hk
  simp only [view_enact _ _ hk, stepK]
  by_cases ea : a.matter.val = k <;> by_cases eb : b.matter.val = k <;>
    simp only [ea, eb, if_true, if_false]
  exact choose_comm s

/-- The report is true exactly when the decree now prevails on its matter. -/
theorem enact_reports {r r' : enactment.Register} {d : Decree} {b : Bool}
    (e : enactment.enact r d = ok (r', b)) :
    b = true ↔ enactment.prevailing r' d.matter = ok (some d) := by
  rw [enact_eq, Result.ok.injEq] at e
  rw [prevailing_eq]
  unfold enactR at e
  by_cases hm : d.matter.val < 64
  · simp only [hm, if_true] at e ⊢
    rcases hv : view r d.matter.val with _ | h
    · rw [hv] at e; simp only [Prod.mk.injEq] at e
      rw [← e.1, ← e.2]; simp [view_put _ _ _ hm]
    · rw [hv] at e
      by_cases g : rank h < rank d
      · simp only [g, if_true, Prod.mk.injEq] at e
        rw [← e.1, ← e.2]; simp [view_put _ _ _ hm]
      · simp only [g, if_false, Prod.mk.injEq] at e
        rw [← e.1, ← e.2, hv]; simp [eq_comm]
  · simp only [hm, if_false, Prod.mk.injEq] at e ⊢
    rw [← e.2]; simp


/-! ## The fold -/

/-- The used prefix of the log, in arrival order. -/
def logOf (log : Decrees) : List Decree := log.decrees.val.take log.used.val

def stepR (r : enactment.Register) (d : Decree) : enactment.Register := (enactR r d).1

/-- The model of `fold`: successive enactment from the empty register. -/
def foldR (l : List Decree) : enactment.Register := l.foldl stepR emptyR

theorem logOf_length (log : Decrees) : (logOf log).length ≤ 16 := by
  simp only [logOf, List.length_take, len log.decrees]; exact Nat.min_le_right _ _

theorem fold_from_eq (log : Decrees) : ∀ n (i : U8), i.val + n = 16 → ∀ r,
    fold_from r log i = ok (((logOf log).drop i.val).foldl stepR r) := by
  intro n
  induction n with
  | zero =>
    intro i h r
    rw [fold_from, if_pos (by rw [u8_ge]; simp; omega),
      List.drop_eq_nil_of_le (by have := logOf_length log; omega)]
    rfl
  | succ n ih =>
    intro i h r
    rw [fold_from, if_neg (by rw [u8_ge]; simp; omega)]
    by_cases hu : log.used.val ≤ i.val
    · rw [if_pos (by rw [u8_ge]; exact hu), List.drop_eq_nil_of_le]
      · rfl
      · simp only [logOf, List.length_take]; omega
    · rw [if_neg (by rw [u8_ge]; exact hu)]
      obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
      have hl : i.val < (logOf log).length := by
        simp only [logOf, List.length_take, len log.decrees]; simp; omega
      rw [List.drop_eq_getElem_cons hl]
      simp only [lift, bind_tc_ok, index_cast log.decrees i (by simp; omega), enact_eq, hj,
        ih j (by omega)]
      have hc : cell log.decrees i.val = (logOf log)[i.val] := by
        simp [logOf, cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (show i.val < log.decrees.val.length by rw [len]; simp; omega)]
      rw [hc, jv]
      rfl

theorem fold_eq (log : Decrees) : fold log = ok (foldR (logOf log)) := by
  rw [fold, empty_eq]
  simp only [bind_tc_ok]
  rw [fold_from_eq log 16 0#u8 (by simp) emptyR]
  rfl

theorem view_foldl {k : Nat} (hk : k < 64) : ∀ (l : List Decree) r,
    view (l.foldl stepR r) k = l.foldl (stepK k) (view r k) := by
  intro l
  induction l with
  | nil => intro r; rfl
  | cons d l ih => intro r; simp only [List.foldl_cons]; rw [ih, stepR, view_enact _ _ hk]

theorem view_fold {k : Nat} (hk : k < 64) (l : List Decree) :
    view (foldR l) k = l.foldl (stepK k) none := by
  rw [foldR, view_foldl hk, view_empty hk]

theorem stepK_none (k : Nat) (o : Option Decree) (d : Decree) :
    stepK k o d = none ↔ o = none ∧ d.matter.val ≠ k := by
  unfold stepK
  by_cases e : d.matter.val = k
  · cases o with
    | none => simp [e, choose]
    | some h => by_cases g : rank h < rank d <;> simp [e, choose, g]
  · simp [e]

theorem stepK_cases {k : Nat} {o : Option Decree} {d x : Decree} (h : stepK k o d = some x) :
    o = some x ∨ (x = d ∧ d.matter.val = k) := by
  unfold stepK at h
  by_cases e : d.matter.val = k
  · rw [if_pos e] at h
    cases o with
    | none => simp [choose] at h; exact Or.inr ⟨h.symm, e⟩
    | some y =>
      by_cases g : rank y < rank d
      · simp [choose, g] at h; exact Or.inr ⟨h.symm, e⟩
      · simp [choose, g] at h; exact Or.inl (by rw [h])
  · rw [if_neg e] at h; exact Or.inl h

theorem stepK_held {k : Nat} {o : Option Decree} {h : Decree} (d : Decree) (ho : o = some h) :
    ∃ y, stepK k o d = some y ∧ rank h ≤ rank y := by
  subst ho
  unfold stepK
  by_cases e : d.matter.val = k
  · by_cases g : rank h < rank d
    · exact ⟨d, by simp [e, choose, g], by omega⟩
    · exact ⟨h, by simp [e, choose, g], by omega⟩
  · exact ⟨h, by simp [e], by omega⟩

theorem stepK_new {k : Nat} (o : Option Decree) {d : Decree} (e : d.matter.val = k) :
    ∃ y, stepK k o d = some y ∧ rank d ≤ rank y := by
  unfold stepK
  cases o with
  | none => exact ⟨d, by simp [e, choose], by omega⟩
  | some h =>
    by_cases g : rank h < rank d
    · exact ⟨d, by simp [e, choose, g], by omega⟩
    · exact ⟨h, by simp [e, choose, g], by omega⟩

theorem foldK_none (k : Nat) : ∀ (l : List Decree) (o : Option Decree),
    l.foldl (stepK k) o = none ↔ o = none ∧ ∀ d ∈ l, d.matter.val ≠ k := by
  intro l
  induction l with
  | nil => intro o; simp
  | cons d l ih =>
    intro o
    simp only [List.foldl_cons, ih, stepK_none, List.mem_cons, forall_eq_or_imp]
    tauto

theorem foldK_some (k : Nat) : ∀ (l : List Decree) (o : Option Decree) (x : Decree),
    l.foldl (stepK k) o = some x →
      (o = some x ∨ (x ∈ l ∧ x.matter.val = k)) ∧ (∀ h, o = some h → rank h ≤ rank x) ∧
        ∀ e ∈ l, e.matter.val = k → rank e ≤ rank x := by
  intro l
  induction l with
  | nil =>
    intro o x h
    simp only [List.foldl_nil] at h
    subst h
    refine ⟨Or.inl rfl, fun h e => ?_, by simp⟩
    simp only [Option.some.injEq] at e; subst e; exact Nat.le_refl _
  | cons d l ih =>
    intro o x h
    simp only [List.foldl_cons] at h
    obtain ⟨A, C, D⟩ := ih _ x h
    refine ⟨?_, ?_, ?_⟩
    · rcases A with A | ⟨m, k'⟩
      · rcases stepK_cases A with A | ⟨rfl, e⟩
        · exact Or.inl A
        · exact Or.inr ⟨List.mem_cons_self .., e⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ m, k'⟩
    · intro h' ho
      obtain ⟨y, hy, le⟩ := stepK_held d ho
      exact Nat.le_trans le (C y hy)
    · intro e me ek
      rcases List.mem_cons.mp me with rfl | me
      · obtain ⟨y, hy, le⟩ := stepK_new o ek
        exact Nat.le_trans le (C y hy)
      · exact D e me ek

/-- The slot holds the decree no other of its matter outranks; under `Sealed`, the only one. -/
theorem slot_max {l : List Decree} {k : Nat} (hs : SealedList l) (d : Decree) :
    l.foldl (stepK k) none = some d ↔
      d ∈ l ∧ d.matter.val = k ∧ ∀ e ∈ l, e.matter.val = k → ¬ rank d < rank e := by
  constructor
  · intro h
    obtain ⟨A, _, D⟩ := foldK_some k l none d h
    rcases A with A | ⟨m, e⟩
    · simp at A
    · exact ⟨m, e, fun e' me ek => Nat.not_lt.mpr (D e' me ek)⟩
  · rintro ⟨m, e, top⟩
    rcases hx : l.foldl (stepK k) none with _ | x
    · exact absurd e (((foldK_none k l none).mp hx).2 d m)
    · obtain ⟨A, _, D⟩ := foldK_some k l none x hx
      rcases A with A | ⟨mx, ex⟩
      · simp at A
      · have le := D d m e
        have nlt := top x mx ex
        exact congrArg some (rank_inj (hs x mx d m) (by omega))

theorem slot_none (l : List Decree) (k : Nat) :
    l.foldl (stepK k) none = none ↔ ∀ e ∈ l, e.matter.val ≠ k := by
  rw [foldK_none]; simp

theorem sealed_of_mem {l l' : List Decree} (hs : SealedList l) (hm : ∀ d, d ∈ l ↔ d ∈ l') :
    SealedList l' := fun a ma b mb => hs a ((hm a).mpr ma) b ((hm b).mpr mb)

/-- Under `Sealed`, the register depends on the set of decrees only. -/
theorem foldR_dup {l l' : List Decree} (hs : SealedList l) (hm : ∀ d, d ∈ l ↔ d ∈ l') :
    foldR l = foldR l' := by
  have hs' := sealed_of_mem hs hm
  apply reg_ext
  intro k hk
  rw [view_fold hk, view_fold hk]
  rcases h : l.foldl (stepK k) none with _ | x
  · symm
    rw [slot_none] at h ⊢
    exact fun e me => h e ((hm e).mpr me)
  · symm
    obtain ⟨m, e, top⟩ := (slot_max hs x).mp h
    exact (slot_max hs' x).mpr ⟨(hm x).mp m, e, fun e' me ek => top e' ((hm e').mpr me) ek⟩

/-- Equal sets of decrees, up to order and duplication, give equal registers. -/
theorem fold_dup {log log' : Decrees} (hs : SealedList (logOf log))
    (hm : ∀ d, d ∈ logOf log ↔ d ∈ logOf log') : fold log = fold log' := by
  rw [fold_eq, fold_eq, foldR_dup hs hm]

theorem fold_perm {log log' : Decrees} (hp : (logOf log).Perm (logOf log'))
    (hs : SealedList (logOf log)) : fold log = fold log' :=
  fold_dup hs (fun _ => hp.mem_iff)

theorem u8_ne_val {a b : U8} : a ≠ b ↔ a.val ≠ b.val := not_congr (u8_eq a b)

/-- The prevailing decree is the one no decree of its matter in the log prevails over. -/
theorem prevailing_fold_max (log : Decrees) {m : U8} (hm : m.val < 64)
    (hs : SealedList (logOf log)) (d : Decree) :
    (fold log >>= fun r => enactment.prevailing r m) = ok (some d) ↔
      d ∈ logOf log ∧ d.matter = m ∧
        ∀ e ∈ logOf log, e.matter = m → prevails e d = ok false := by
  rw [fold_eq, bind_tc_ok, prevailing_eq, if_pos hm, view_fold hm, Result.ok.injEq, slot_max hs]
  simp only [prevails_rank, Result.ok.injEq, decide_eq_false_iff_not, u8_eq]

theorem prevailing_fold_none (log : Decrees) {m : U8} (hm : m.val < 64) :
    (fold log >>= fun r => enactment.prevailing r m) = ok none ↔
      ∀ e ∈ logOf log, e.matter ≠ m := by
  rw [fold_eq, bind_tc_ok, prevailing_eq, if_pos hm, view_fold hm, Result.ok.injEq, slot_none]
  simp only [u8_ne_val]


/-! ## Concord (R-16) -/

deriving instance DecidableEq for register.Accord

/-- The model of `accord`: equal decrees are common, the same `leading` under another
    seal is not. -/
def accordM (r s : enactment.Register) (k : Nat) : Accord :=
  match view r k, view s k with
  | none, none => .Absent
  | none, some _ => .OnlySecond
  | some _, none => .OnlyFirst
  | some x, some y => if x = y then .Common else .Differ

theorem accord_eq (r s : enactment.Register) {m : U8} (hm : m.val < 64) :
    accord r s m = ok (accordM r s m.val) := by
  simp only [accord, prevailing_eq, hm, if_true, bind_tc_ok, accordM]
  rcases view r m.val with _ | x <;> rcases view s m.val with _ | y <;>
    simp only [same_eq, bind_tc_ok]
  split_ifs <;> simp_all

def classTab (r s : enactment.Register) (c : Accord) : Table :=
  tab (fun k => decide (accordM r s k = c))

/-- The model of `concord`: one table per class; `Absent` has none. -/
def concordM (r s : enactment.Register) : Concord :=
  ⟨classTab r s .Common, classTab r s .OnlyFirst, classTab r s .OnlySecond, classTab r s .Differ⟩

/-- The table `t` with the matters from `i` on that fall in class `c` marked. -/
def markT (r s : enactment.Register) (i : Nat) (t : Table) (c : Accord) : Table :=
  tab (fun k => cell t k || (decide (i ≤ k) && decide (accordM r s k = c)))

def markFrom (r s : enactment.Register) (i : Nat) (out : Concord) : Concord :=
  ⟨markT r s i out.common .Common, markT r s i out.only_first .OnlyFirst,
    markT r s i out.only_second .OnlySecond, markT r s i out.differ .Differ⟩

theorem mark_upd (r s : enactment.Register) {i : Nat} (t : Table) {c : Accord}
    (hp : accordM r s i = c) :
    markT r s (i + 1) (tab (fun k => if k = i then true else cell t k)) c = markT r s i t c := by
  apply tab_ext
  intro k hk
  rw [cell_tab _ hk]
  by_cases e : k = i
  · subst e; simp [hp]
  · simp only [e, if_false]
    have : decide (i + 1 ≤ k) = decide (i ≤ k) := by
      apply decide_eq_decide.mpr; omega
    rw [this]

theorem mark_keep (r s : enactment.Register) {i : Nat} (t : Table) {c : Accord}
    (hp : accordM r s i ≠ c) : markT r s (i + 1) t c = markT r s i t c := by
  apply tab_ext
  intro k hk
  by_cases e : k = i
  · subst e; simp [hp]
  · have : decide (i + 1 ≤ k) = decide (i ≤ k) := by
      apply decide_eq_decide.mpr; omega
    rw [this]

theorem mark_top (r s : enactment.Register) (t : Table) (c : Accord) : markT r s 64 t c = t := by
  conv_rhs => rw [← tab_cell t]
  apply tab_ext
  intro k hk
  simp only [Bool.or_eq_left_iff_imp, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem concord_from_eq (r s : enactment.Register) : ∀ n (i : U8), i.val + n = 64 → ∀ out,
    concord_from r s i out = ok (markFrom r s i.val out) := by
  intro n
  induction n with
  | zero =>
    intro i h out
    rw [concord_from, if_pos (by rw [u8_ge]; simp; omega)]
    simp only [markFrom, show i.val = 64 by omega, mark_top]
  | succ n ih =>
    intro i h out
    rw [concord_from, if_neg (by rw [u8_ge]; simp; omega)]
    obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
    have hi : i.val < 64 := by omega
    rw [accord_eq r s hi]
    simp only [bind_tc_ok]
    rcases hc : accordM r s i.val <;>
      simp only [lift, bind_tc_ok, update_cast _ _ _ hi, hj, ih j (by omega), jv, markFrom,
        Result.ok.injEq, Concord.mk.injEq] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | exact mark_upd r s _ hc | exact mark_keep r s _ (by rw [hc]; decide)

theorem concord_eq (r s : enactment.Register) : concord r s = ok (concordM r s) := by
  rw [concord, repeat_false, concord_from_eq r s 64 0#u8 (by simp)]
  simp only [markFrom, concordM, Result.ok.injEq]
  have e : ∀ c, markT r s (0#u8).val emptyTable c = classTab r s c := by
    intro c
    apply tab_ext
    intro k hk
    simp [emptyTable, cell_tab _ hk]
  simp only [e]

/-- Some matter of the table is marked. -/
def anyB (t : Table) : Bool := (List.range' 0 64).any (fun k => cell t k)

theorem any_from_eq (t : Table) : ∀ n (i : U8), i.val + n = 64 →
    any_from t i = ok ((List.range' i.val n).any (fun k => cell t k)) := by
  intro n
  induction n with
  | zero =>
    intro i h
    rw [any_from, if_pos (by rw [u8_ge]; simp; omega)]
    rfl
  | succ n ih =>
    intro i h
    rw [any_from, if_neg (by rw [u8_ge]; simp; omega)]
    obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
    simp only [lift, bind_tc_ok, index_cast t i (by simp; omega), List.range'_succ, List.any_cons]
    by_cases c : cell t i.val = true
    · rw [if_pos c]; simp [c]
    · rw [if_neg c]
      simp only [hj, bind_tc_ok, ih j (by omega), jv]
      simp [c]

theorem anyB_iff (t : Table) : anyB t = true ↔ ∃ k, k < 64 ∧ cell t k = true := by
  simp [anyB, List.any_eq_true, List.mem_range']

/-- The model of `agree`. -/
def agreeB (c : Concord) : Bool :=
  anyB c.common && !anyB c.only_first && !anyB c.only_second && !anyB c.differ

theorem any_zero (t : Table) : any_from t 0#u8 = ok (anyB t) :=
  any_from_eq t 64 0#u8 (by simp)

theorem agree_eq (c : Concord) : agree c = ok (agreeB c) := by
  rw [agree]
  simp only [any_zero, bind_tc_ok, agreeB]
  cases anyB c.common <;> cases anyB c.only_first <;> cases anyB c.only_second <;>
    cases anyB c.differ <;> rfl

theorem classTab_any (r s : enactment.Register) (c : Accord) :
    anyB (classTab r s c) = true ↔ ∃ k, k < 64 ∧ accordM r s k = c := by
  rw [anyB_iff]
  constructor
  · rintro ⟨k, hk, e⟩; rw [classTab, cell_tab _ hk] at e; exact ⟨k, hk, by simpa using e⟩
  · rintro ⟨k, hk, e⟩; exact ⟨k, hk, by rw [classTab, cell_tab _ hk]; simpa using e⟩

/-- `accordM` on two slot values. -/
def accordO : Option Decree → Option Decree → Accord
  | none, none => .Absent
  | none, some _ => .OnlySecond
  | some _, none => .OnlyFirst
  | some x, some y => if x = y then .Common else .Differ

theorem accordM_O (r s : enactment.Register) (k : Nat) :
    accordM r s k = accordO (view r k) (view s k) := by
  simp only [accordM]; generalize view r k = a; generalize view s k = b
  cases a <;> cases b <;> rfl

/-- Each present matter falls in exactly one of the four tables; an absent one in none. -/
theorem concord_partition (r s : enactment.Register) {k : Nat} (hk : k < 64) :
    ∃ c, concord r s = ok c ∧
      (cell c.common k).toNat + (cell c.only_first k).toNat + (cell c.only_second k).toNat
        + (cell c.differ k).toNat = if view r k = none ∧ view s k = none then 0 else 1 := by
  refine ⟨_, concord_eq r s, ?_⟩
  simp only [concordM, classTab, cell_tab _ hk, accordM_O]
  generalize view r k = a; generalize view s k = b
  cases a <;> cases b <;> simp [accordO]
  rename_i x y
  by_cases e : x = y <;> simp [e]

theorem accordO_symm (a b : Option Decree) :
    accordO b a = match accordO a b with
      | .OnlyFirst => .OnlySecond
      | .OnlySecond => .OnlyFirst
      | c => c := by
  cases a <;> cases b <;> simp [accordO]
  rename_i x y
  by_cases e : x = y
  · subst e; simp
  · simp [e, Ne.symm e]

/-- Swapping the registers swaps the one-sided tables and keeps the others. -/
theorem concord_symm (r s : enactment.Register) :
    ∃ c, concord r s = ok c ∧ concord s r = ok ⟨c.common, c.only_second, c.only_first, c.differ⟩ := by
  refine ⟨_, concord_eq r s, ?_⟩
  rw [concord_eq]
  simp only [concordM, classTab, Result.ok.injEq, Concord.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply tab_ext <;> intro k _ <;> rw [accordM_O, accordM_O, accordO_symm] <;>
    rcases accordO (view r k) (view s k) <;> rfl

theorem view_ne_empty {r : enactment.Register} : r ≠ emptyR ↔ ∃ k, k < 64 ∧ view r k ≠ none := by
  constructor
  · intro h
    by_contra c
    simp only [not_exists, not_and, not_not] at c
    exact h (reg_ext (fun k hk => by rw [c k hk, view_empty hk]))
  · rintro ⟨k, hk, e⟩ rfl
    exact e (view_empty hk)

theorem accordO_eq {a b : Option Decree} (f : accordO a b ≠ .OnlyFirst)
    (g : accordO a b ≠ .OnlySecond) (d : accordO a b ≠ .Differ) : a = b := by
  cases a <;> cases b <;> simp [accordO] at f g d ⊢
  exact d

theorem accordO_common {a b : Option Decree} (c : accordO a b = .Common) : a ≠ none := by
  cases a <;> cases b <;> simp [accordO] at c ⊢

theorem accordO_self (a : Option Decree) : accordO a a = .Absent ∨ accordO a a = .Common := by
  cases a <;> simp [accordO]

theorem accordO_self_some {a : Option Decree} (h : a ≠ none) : accordO a a = .Common := by
  cases a <;> simp_all [accordO]

/-- Concord is exact non-empty register equality (R-16). -/
theorem agree_iff (r s : enactment.Register) :
    (concord r s >>= agree) = ok true ↔ r = s ∧ r ≠ emptyR := by
  rw [concord_eq, bind_tc_ok, agree_eq, Result.ok.injEq]
  simp only [agreeB, concordM, Bool.and_eq_true, Bool.not_eq_true', classTab_any,
    view_ne_empty, accordM_O]
  simp only [← Bool.not_eq_true, classTab_any, accordM_O, not_exists, not_and]
  constructor
  · rintro ⟨⟨⟨⟨k, hk, c⟩, f⟩, g⟩, d⟩
    exact ⟨reg_ext (fun j hj => accordO_eq (f j hj) (g j hj) (d j hj)), k, hk, accordO_common c⟩
  · rintro ⟨rfl, k, hk, e⟩
    refine ⟨⟨⟨⟨k, hk, accordO_self_some e⟩, ?_⟩, ?_⟩, ?_⟩
    all_goals intro j _ c; rcases accordO_self (view r j) with x | x <;> rw [x] at c <;> cases c

/-- Equal sets of decrees, at least one of them on a matter below 64, concord. -/
theorem fold_agree {a b : Decrees} (hs : SealedList (logOf a))
    (hm : ∀ d, d ∈ logOf a ↔ d ∈ logOf b) (ne : ∃ d ∈ logOf a, d.matter.val < 64) :
    (fold a >>= fun r => fold b >>= fun s => concord r s >>= agree) = ok true := by
  rw [fold_eq, fold_eq, bind_tc_ok, bind_tc_ok, ← foldR_dup hs hm, agree_iff]
  refine ⟨rfl, view_ne_empty.mpr ?_⟩
  obtain ⟨d, md, hd⟩ := ne
  refine ⟨d.matter.val, hd, ?_⟩
  rw [view_fold hd]
  intro h
  exact ((slot_none _ _).mp h) d md rfl


/-! ## Kernel witnesses

Each statement is decided by the kernel over the model and carried to the extracted
functions by the read-backs. `Decree` fields, in order: matter, leading, weight, stamp,
seal, wise, many, catalogue, rule, witnesses. -/

deriving instance DecidableEq for register.enactment.Register

/-- A log of one decree. -/
def log1 (a : Decree) : Decrees := ⟨⟨List.replicate 16 a, by simp⟩, 1#u8⟩

/-- A log of two decrees, in this order. -/
def log2 (a b : Decree) : Decrees := ⟨⟨[a, b] ++ List.replicate 14 a, by simp⟩, 2#u8⟩

theorem logOf_log1 (a : Decree) : logOf (log1 a) = [a] := by
  simp [logOf, log1]

theorem logOf_log2 (a b : Decree) : logOf (log2 a b) = [a, b] := by
  simp [logOf, log2]

theorem prevailing_zero (r : enactment.Register) :
    enactment.prevailing r 0#u8 = ok (view r 0) := by
  rw [prevailing_eq]; rfl

/-- Two empty registers supply no positive evidence (R-16). -/
theorem empty_disagree : agreeB (concordM emptyR emptyR) = false := by
  decide +kernel

theorem empty_disagree_extracted :
    (enactment.empty >>= fun e => concord e e >>= agree) = ok false := by
  rw [empty_eq, bind_tc_ok, concord_eq, bind_tc_ok, agree_eq, empty_disagree]

/-- R-8: the earlier, heavier decree. -/
def heavier : Decree := ⟨0#u8, 0#u8, 2#u8, 0#u8, 0#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩

/-- A later, lighter decree on the same matter. -/
def lighterLater : Decree := ⟨0#u8, 1#u8, 1#u8, 1#u8, 1#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8⟩

/-- R-8: a later lighter decree does not displace a standing heavier one, in either order. -/
theorem later_lighter_loses :
    decide (rank lighterLater < rank heavier) = true ∧
    decide (rank heavier < rank lighterLater) = false ∧
    view (foldR [heavier, lighterLater]) 0 = some heavier ∧
    view (foldR [lighterLater, heavier]) 0 = some heavier := by
  decide +kernel

theorem later_lighter_loses_extracted :
    prevails heavier lighterLater = ok true ∧ prevails lighterLater heavier = ok false ∧
    (fold (log2 heavier lighterLater) >>= fun r => enactment.prevailing r 0#u8) = ok (some heavier) ∧
    (fold (log2 lighterLater heavier) >>= fun r => enactment.prevailing r 0#u8) =
      ok (some heavier) := by
  obtain ⟨a, b, c, d⟩ := later_lighter_loses
  rw [prevails_rank, prevails_rank, a, b, fold_eq, fold_eq, logOf_log2, logOf_log2, bind_tc_ok,
    bind_tc_ok, prevailing_zero, prevailing_zero, c, d]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Equal on weight, stamp, seal and counts; the catalogue decides against rule and witnesses. -/
def byCatalogue : Decree := ⟨0#u8, 0#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 0#u8, 0#u8⟩
def underCatalogue : Decree := ⟨0#u8, 0#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 0#u8, 5#u8, 5#u8⟩
/-- Equal catalogue; the rule decides against witnesses. -/
def byRule : Decree := ⟨0#u8, 0#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 0#u8, 1#u8, 0#u8⟩
def underRule : Decree := ⟨0#u8, 0#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 0#u8, 0#u8, 5#u8⟩
/-- Equal rule; the witnesses decide. -/
def byWitnesses : Decree := ⟨0#u8, 0#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 0#u8, 0#u8, 1#u8⟩
def underWitnesses : Decree := ⟨0#u8, 0#u8, 1#u8, 1#u8, 1#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8⟩

/-- R-28: a tie on weight, stamp, seal and counts falls to the catalogue, then the rule,
    then the witnesses. -/
theorem tie_falls_to_catalogue :
    decide (rank underCatalogue < rank byCatalogue) = true ∧
    decide (rank byCatalogue < rank underCatalogue) = false ∧
    decide (rank underRule < rank byRule) = true ∧
    decide (rank byRule < rank underRule) = false ∧
    decide (rank underWitnesses < rank byWitnesses) = true ∧
    decide (rank byWitnesses < rank underWitnesses) = false := by
  decide +kernel

theorem tie_falls_to_catalogue_extracted :
    prevails byCatalogue underCatalogue = ok true ∧ prevails underCatalogue byCatalogue = ok false ∧
    prevails byRule underRule = ok true ∧ prevails underRule byRule = ok false ∧
    prevails byWitnesses underWitnesses = ok true ∧
    prevails underWitnesses byWitnesses = ok false := by
  obtain ⟨a, b, c, d, e, f⟩ := tie_falls_to_catalogue
  simp only [prevails_rank, a, b, c, d, e, f, and_self]

/-- One `leading` under two seals: two different decrees. -/
def leadingFirst : Decree := ⟨0#u8, 3#u8, 1#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩
def leadingSecond : Decree := ⟨0#u8, 3#u8, 1#u8, 0#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩

/-- R-16 provenance: the same `leading` under different seals is a conflict. -/
theorem same_leading_differ :
    accordM (foldR [leadingFirst]) (foldR [leadingSecond]) 0 = .Differ ∧
    agreeB (concordM (foldR [leadingFirst]) (foldR [leadingSecond])) = false := by
  decide +kernel

theorem same_leading_differ_extracted :
    (fold (log1 leadingFirst) >>= fun r => fold (log1 leadingSecond) >>= fun s =>
      accord r s 0#u8) = ok .Differ ∧
    (fold (log1 leadingFirst) >>= fun r => fold (log1 leadingSecond) >>= fun s =>
      concord r s >>= agree) = ok false := by
  obtain ⟨a, b⟩ := same_leading_differ
  simp only [fold_eq, logOf_log1, bind_tc_ok, concord_eq, agree_eq, b,
    accord_eq _ _ (show (0#u8).val < 64 by decide)]
  exact ⟨by rw [← a]; rfl, trivial⟩

/-- Equal keys, one seal, two `leading`s: the production invariant broken. -/
def unsealedFirst : Decree := ⟨0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩
def unsealedSecond : Decree := ⟨0#u8, 1#u8, 1#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩

/-- Without `Sealed` the register depends on arrival order: the first arrival stays. -/
theorem unsealed_order_dependent :
    keyOf unsealedFirst = keyOf unsealedSecond ∧ ¬ Sealed unsealedFirst unsealedSecond ∧
    foldR [unsealedFirst, unsealedSecond] ≠ foldR [unsealedSecond, unsealedFirst] := by
  unfold Sealed
  decide +kernel

theorem unsealed_order_dependent_extracted :
    fold (log2 unsealedFirst unsealedSecond) ≠ fold (log2 unsealedSecond unsealedFirst) := by
  rw [fold_eq, fold_eq, logOf_log2, logOf_log2]
  intro e
  exact unsealed_order_dependent.2.2 (Result.ok.inj e)


/-! ## Axiom footprints -/

/-- info: 'Ethos.Verification.Register.u8_ge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u8_ge

/-- info: 'Ethos.Verification.Register.u8_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u8_eq

/-- info: 'Ethos.Verification.Register.u8_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u8_bound

/-- info: 'Ethos.Verification.Register.u8_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u8_succ

/-- info: 'Ethos.Verification.Register.u8_gt_dec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u8_gt_dec

/-- info: 'Ethos.Verification.Register.u8_bne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u8_bne

/-- info: 'Ethos.Verification.Register.index_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms index_cast

/-- info: 'Ethos.Verification.Register.update_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms update_cast

/-- info: 'Ethos.Verification.Register.prevails_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms prevails_eq

/-- info: 'Ethos.Verification.Register.lexGt_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lexGt_rank

/-- info: 'Ethos.Verification.Register.prevails_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevails_rank

/-- info: 'Ethos.Verification.Register.rank_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_eq_iff

/-- info: 'Ethos.Verification.Register.same_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_eq

/-- info: 'Ethos.Verification.Register.prevails_irrefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevails_irrefl

/-- info: 'Ethos.Verification.Register.prevails_asymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevails_asymm

/-- info: 'Ethos.Verification.Register.prevails_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevails_trans

/-- info: 'Ethos.Verification.Register.prevails_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevails_total

/-- info: 'Ethos.Verification.Register.rank_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_inj

/-- info: 'Ethos.Verification.Register.prevails_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevails_antisymm

/-- info: 'Ethos.Verification.Register.prevails_sealed_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevails_sealed_total

/-- info: 'Ethos.Verification.Register.reg_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reg_ext

/-- info: 'Ethos.Verification.Register.empty_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_eq

/-- info: 'Ethos.Verification.Register.view_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_empty

/-- info: 'Ethos.Verification.Register.view_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_put

/-- info: 'Ethos.Verification.Register.enact_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enact_eq

/-- info: 'Ethos.Verification.Register.prevailing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevailing_eq

/-- info: 'Ethos.Verification.Register.view_enact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_enact

/-- info: 'Ethos.Verification.Register.enact_other_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enact_other_slots

/-- info: 'Ethos.Verification.Register.choose_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms choose_self

/-- info: 'Ethos.Verification.Register.enact_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enact_idem

/-- info: 'Ethos.Verification.Register.choose_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms choose_comm

/-- info: 'Ethos.Verification.Register.enact_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enact_comm

/-- info: 'Ethos.Verification.Register.enact_reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enact_reports

/-- info: 'Ethos.Verification.Register.logOf_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logOf_length

/-- info: 'Ethos.Verification.Register.fold_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_from_eq

/-- info: 'Ethos.Verification.Register.fold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_eq

/-- info: 'Ethos.Verification.Register.view_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_foldl

/-- info: 'Ethos.Verification.Register.view_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_fold

/-- info: 'Ethos.Verification.Register.stepK_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms stepK_none

/-- info: 'Ethos.Verification.Register.stepK_cases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms stepK_cases

/-- info: 'Ethos.Verification.Register.stepK_held' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stepK_held

/-- info: 'Ethos.Verification.Register.stepK_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stepK_new

/-- info: 'Ethos.Verification.Register.foldK_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms foldK_none

/-- info: 'Ethos.Verification.Register.foldK_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms foldK_some

/-- info: 'Ethos.Verification.Register.slot_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slot_max

/-- info: 'Ethos.Verification.Register.slot_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms slot_none

/-- info: 'Ethos.Verification.Register.sealed_of_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms sealed_of_mem

/-- info: 'Ethos.Verification.Register.foldR_dup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms foldR_dup

/-- info: 'Ethos.Verification.Register.fold_dup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_dup

/-- info: 'Ethos.Verification.Register.fold_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_perm

/-- info: 'Ethos.Verification.Register.u8_ne_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u8_ne_val

/-- info: 'Ethos.Verification.Register.prevailing_fold_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevailing_fold_max

/-- info: 'Ethos.Verification.Register.prevailing_fold_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevailing_fold_none

/-- info: 'Ethos.Verification.Register.accord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accord_eq

/-- info: 'Ethos.Verification.Register.mark_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mark_upd

/-- info: 'Ethos.Verification.Register.mark_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mark_keep

/-- info: 'Ethos.Verification.Register.mark_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mark_top

/-- info: 'Ethos.Verification.Register.concord_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concord_from_eq

/-- info: 'Ethos.Verification.Register.concord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concord_eq

/-- info: 'Ethos.Verification.Register.any_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms any_from_eq

/-- info: 'Ethos.Verification.Register.anyB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms anyB_iff

/-- info: 'Ethos.Verification.Register.any_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms any_zero

/-- info: 'Ethos.Verification.Register.agree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms agree_eq

/-- info: 'Ethos.Verification.Register.classTab_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classTab_any

/-- info: 'Ethos.Verification.Register.accordM_O' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accordM_O

/-- info: 'Ethos.Verification.Register.concord_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concord_partition

/-- info: 'Ethos.Verification.Register.accordO_symm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms accordO_symm

/-- info: 'Ethos.Verification.Register.concord_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concord_symm

/-- info: 'Ethos.Verification.Register.view_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_ne_empty

/-- info: 'Ethos.Verification.Register.accordO_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms accordO_eq

/-- info: 'Ethos.Verification.Register.accordO_common' depends on axioms: [propext] -/
#guard_msgs in
#print axioms accordO_common

/-- info: 'Ethos.Verification.Register.accordO_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms accordO_self

/-- info: 'Ethos.Verification.Register.accordO_self_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms accordO_self_some

/-- info: 'Ethos.Verification.Register.agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms agree_iff

/-- info: 'Ethos.Verification.Register.fold_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_agree

/-- info: 'Ethos.Verification.Register.logOf_log1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logOf_log1

/-- info: 'Ethos.Verification.Register.logOf_log2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logOf_log2

/-- info: 'Ethos.Verification.Register.prevailing_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prevailing_zero

/-- info: 'Ethos.Verification.Register.empty_disagree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_disagree

/-- info: 'Ethos.Verification.Register.empty_disagree_extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_disagree_extracted

/-- info: 'Ethos.Verification.Register.later_lighter_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms later_lighter_loses

/-- info: 'Ethos.Verification.Register.later_lighter_loses_extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms later_lighter_loses_extracted

/-- info: 'Ethos.Verification.Register.tie_falls_to_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tie_falls_to_catalogue

/-- info: 'Ethos.Verification.Register.tie_falls_to_catalogue_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tie_falls_to_catalogue_extracted

/-- info: 'Ethos.Verification.Register.same_leading_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_leading_differ

/-- info: 'Ethos.Verification.Register.same_leading_differ_extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_leading_differ_extracted

/-- info: 'Ethos.Verification.Register.unsealed_order_dependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unsealed_order_dependent

/-- info: 'Ethos.Verification.Register.unsealed_order_dependent_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unsealed_order_dependent_extracted

end Ethos.Verification.Register
