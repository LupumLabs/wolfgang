import Dokesis.Funs
import Ethos.Verification.TableClosure

open Aeneas Aeneas.Std Result

/-!
# The Topics disjunction replayed against the ratification rule (RQ47 §8.8, §12 (6))

The private `dokesis` test target puts the production rule's shape beside
Top. I.1's three alternatives on one fixed roster of 64 slots, so P-21 (4) and
(10)(iii) have a table of facts before any rule changes. A slot is a party
with one `Seat` (`Absent`, `Wise`, `Ordinary`), so deduplicating parties holds
by construction; a table marks the endorsing slots. No public type and no
production outcome is touched.

Each extracted function equals a model over the slots: `cnt p n i` counts
`[i, i + n)`, `endorsersN r t m` the present endorsing slots of a sort, and
`weighted_eq`, `all_eq`, `most_eq`, `reputable_eq`, `dokesis_eq`,
`nonopposed_eq` and `compare_eq` read each body back (`tally_from_eq` and
`opposed_from_eq` the two loops).

* `weighted_spec`: at `ἀριστοτελικός` (3, 1, 6, 1), `weighted` is
  `6 ≤ 3·wise + ordinary ∧ 1 ≤ wise`, the shape the Count lane's
  `verdict_exact` states of production (weight at least the threshold, wise at
  least the floor); the two lanes are not linked by a theorem.
* `weighted_mono` (any `u8` coefficients), `all_mono`, `most_mono`,
  `reputable_mono` (every `WiseArm`, each `Designated` mask) and
  `dokesis_mono`: for a fixed roster, `Le t t'` carries a pass from `t` to
  `t'`. By the counts, not by enumeration.
* Kernel witnesses (`decide +kernel`) on the report's roster scaled to 64
  (six wise, fifty-eight ordinary), each with an `_extracted` transfer:
  `report_two_wise_weighted_only` (two wise pass `weighted`, fail `most`,
  `MostWise` and `AllWise`), `report_majority_dokesis_only` (thirty-three
  ordinary pass `most`, fail `weighted`), and `report_nonopposed_unreadable`
  (one roster and endorsement table, two dissent tables, opposite
  `nonopposed`), whose transfer states that no function of the roster and the
  endorsement table alone is `nonopposed`.

"Most" is the lane's declared reading of τοῖς πλείστοις: strictly more than
half of the present slots. `Designated` requires every designated wise slot,
and at least one. I.10's non-opposition reads a `Dissent` table that
production does not keep (P-12), a declared limit, not a guess.
-/

namespace Ethos.Verification.Dokesis

open dokesis Ethos.Verification.TableClosure

/-! ## Machine words -/

theorem u8_ge (a b : U8) : a >= b ↔ b.val ≤ a.val := by simp [GE.ge, UScalar.le_equiv]

theorem u8_succ (x : U8) (h : x.val < 255) : ∃ y, x + 1#u8 = ok y ∧ y.val = x.val + 1 := by
  have sum := UScalar.add_equiv x 1#u8
  split at sum <;> simp_all
  omega

theorem u32_add (x y : U32) (h : x.val + y.val < 2 ^ 32) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have sum := UScalar.add_equiv x y
  split at sum <;> simp_all

theorem u32_mul (x y : U32) (h : x.val * y.val < 2 ^ 32) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val := by
  have product := UScalar.mul_equiv x y
  split at product
  · rename_i z e; exact ⟨z, e, product.2.1⟩
  · simp [U32.max, U32.numBits] at product; omega
  · exact product.elim

theorem index_cast {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (x : U8)
    (h : x.val < n.val) : Array.index_usize a (UScalar.cast .Usize x) = ok (cell a x.val) := by
  have hl : x.val < a.val.length := by rw [len]; exact h
  simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl, cell,
    List.getD_eq_getElem?_getD]


instance : Inhabited Seat := ⟨.Absent⟩

/-! ## The model -/

def countsB : Seat → Among → Bool
  | .Absent, _ => false
  | .Wise, .Present => true
  | .Ordinary, .Present => true
  | .Wise, .Wise => true
  | .Ordinary, .Wise => false
  | .Wise, .Ordinary => false
  | .Ordinary, .Ordinary => true

theorem counts_eq (s : Seat) (m : Among) : counts s m = ok (countsB s m) := by
  cases m <;> cases s <;> rfl

/-- The number of `k` in `[i, i + n)` with `p k`. -/
def cnt (p : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => cnt p n (i + 1) + (if p i then 1 else 0)

theorem cnt_le (p : Nat → Bool) : ∀ n i, cnt p n i ≤ n := by
  intro n
  induction n with
  | zero => intro i; simp [cnt]
  | succ n ih => intro i; have := ih (i + 1); simp only [cnt]; split <;> omega

theorem cnt_mono {p q : Nat → Bool} : ∀ n i, (∀ k, i ≤ k → k < i + n → p k = true → q k = true) →
    cnt p n i ≤ cnt q n i := by
  intro n
  induction n with
  | zero => intro i _; simp [cnt]
  | succ n ih =>
    intro i h
    have rest := ih (i + 1) (fun k l u e => h k (by omega) (by omega) e)
    have here := h i (by omega) (by omega)
    simp only [cnt]
    cases hp : p i <;> cases hq : q i <;> simp_all; omega

/-- Slot `k` counts for `m` and is marked in both tables. -/
def hit (r : seating.Roster) (a b : Table) (m : Among) (k : Nat) : Bool :=
  countsB (cell r.seats k) m && cell a k && cell b k

def tallyN (r : seating.Roster) (a b : Table) (m : Among) : Nat := cnt (hit r a b m) 64 0

theorem seat_eq (r : seating.Roster) (i : U8) (h : i.val < 64) :
    seating.seat r i = ok (cell r.seats i.val) := by
  rw [seating.seat, if_neg (by rw [u8_ge]; simp; omega)]
  simp only [lift, bind_tc_ok]
  exact index_cast _ _ (by simpa using h)

theorem tally_from_eq (r : seating.Roster) (a b : Table) (m : Among) :
    ∀ n (i : U8), i.val + n = 64 →
      ∃ v, tally_from r a b m i = ok v ∧ v.val = cnt (hit r a b m) n i.val := by
  intro n
  induction n with
  | zero =>
    intro i h
    rw [tally_from, if_pos (by rw [u8_ge]; simp; omega)]
    exact ⟨0#u32, rfl, rfl⟩
  | succ n ih =>
    intro i h
    obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
    obtain ⟨v, hv, vv⟩ := ih j (by omega)
    have bound := cnt_le (hit r a b m) n j.val
    rw [tally_from, if_neg (by rw [u8_ge]; simp; omega)]
    simp only [hj, bind_tc_ok, hv, seat_eq r i (by omega), counts_eq, lift,
      index_cast a i (by simp; omega), index_cast b i (by simp; omega)]
    simp only [cnt, hit, ← jv, ← vv]
    by_cases hc : countsB (cell r.seats i.val) m = true <;>
      by_cases ha : cell a i.val = true <;> by_cases hb : cell b i.val = true <;>
      simp only [hc, ha, hb, Bool.false_eq_true, if_false, if_true, Bool.and_false,
        Bool.and_true, Nat.add_zero, Result.ok.injEq,
        exists_eq_left']
    all_goals first
      | rfl
      | (obtain ⟨z, hz, zv⟩ := u32_add v 1#u32 (by simp; omega); exact ⟨z, hz, by simp [zv]⟩)

theorem tally_eq (r : seating.Roster) (a b : Table) (m : Among) :
    ∃ v, tally r a b m = ok v ∧ v.val = tallyN r a b m := by
  rw [tally]; exact tally_from_eq r a b m 64 0#u8 (by simp)


theorem cnt_congr {p q : Nat → Bool} (n i : Nat)
    (h : ∀ k, i ≤ k → k < i + n → p k = q k) : cnt p n i = cnt q n i :=
  Nat.le_antisymm (cnt_mono n i (fun k l u e => by rw [← h k l u]; exact e))
    (cnt_mono n i (fun k l u e => by rw [h k l u]; exact e))

theorem u32_ge (a b : U32) : a >= b ↔ b.val ≤ a.val := by simp [GE.ge, UScalar.le_equiv]
theorem u32_gt (a b : U32) : a > b ↔ b.val < a.val := by simp [GT.gt, UScalar.lt_equiv]
theorem u32_eq (a b : U32) : a = b ↔ a.val = b.val := UScalar.eq_equiv a b

/-! ## The arms, read back

`every64` is the full table. `endorsersN r t m` counts the present slots of
sort `m` marked in `t`; `tallyN r t every64 m` is that count. -/

def every64 : Table := tab (fun _ => true)

theorem every_eq : every = ok every64 := by
  simp only [every, every64, repeat_tab]

theorem cell_every {k : Nat} (h : k < 64) : cell every64 k = true := cell_tab _ h

def endorsersN (r : seating.Roster) (t : Table) (m : Among) : Nat :=
  cnt (fun k => countsB (cell r.seats k) m && cell t k) 64 0

theorem tally_every (r : seating.Roster) (t : Table) (m : Among) :
    tallyN r t every64 m = endorsersN r t m :=
  cnt_congr 64 0 (fun k _ u => by simp [hit, cell_every (show k < 64 by omega)])

/-- The production shape over the table, with the coefficients as parameters. -/
def weightedB (r : seating.Roster) (t : Table) (rule : Rule) : Bool :=
  decide (rule.threshold.val ≤ endorsersN r t .Wise * rule.wise_weight.val
      + endorsersN r t .Ordinary * rule.ordinary_weight.val ∧
    rule.min_wise.val ≤ endorsersN r t .Wise)

def allB (r : seating.Roster) (t : Table) : Bool :=
  decide (1 ≤ endorsersN r t .Present ∧ endorsersN r t .Present = endorsersN r every64 .Present)

def mostB (r : seating.Roster) (t : Table) : Bool :=
  decide (endorsersN r every64 .Present < 2 * endorsersN r t .Present)

def reputableB (r : seating.Roster) (t : Table) : WiseArm → Bool
  | .AllWise => decide (1 ≤ endorsersN r t .Wise ∧ endorsersN r t .Wise = endorsersN r every64 .Wise)
  | .MostWise => decide (endorsersN r every64 .Wise < 2 * endorsersN r t .Wise)
  | .Designated mask => decide (1 ≤ tallyN r t mask .Wise ∧ tallyN r t mask .Wise = endorsersN r mask .Wise)

def dokesisB (r : seating.Roster) (t : Table) (arm : WiseArm) : Bool :=
  allB r t || mostB r t || reputableB r t arm

def opposedN (r : seating.Roster) (t : Table) (d : Dissent) : Nat :=
  cnt (fun k => countsB (cell r.seats k) .Ordinary && cell d.marks k && !cell t k) 64 0

def nonopposedB (r : seating.Roster) (t : Table) (d : Dissent) : Bool := decide (opposedN r t d = 0)

def compareB (r : seating.Roster) (t : Table) (rule : Rule) (arm : WiseArm) : Class :=
  if weightedB r t rule = dokesisB r t arm then .Agree
  else if weightedB r t rule then .WeightedOnly else .DokesisOnly

theorem endorsers_le (r : seating.Roster) (t : Table) (m : Among) : endorsersN r t m ≤ 64 :=
  cnt_le _ 64 0

theorem tally_le (r : seating.Roster) (a b : Table) (m : Among) : tallyN r a b m ≤ 64 :=
  cnt_le _ 64 0

theorem tally_e (r : seating.Roster) (t : Table) (m : Among) :
    ∃ v, tally r t every64 m = ok v ∧ v.val = endorsersN r t m := by
  obtain ⟨v, hv, vv⟩ := tally_eq r t every64 m
  exact ⟨v, hv, by rw [vv, tally_every]⟩

theorem weighted_eq (r : seating.Roster) (t : Table) (rule : Rule) :
    weighted r t rule = ok (weightedB r t rule) := by
  obtain ⟨w, hw, wv⟩ := tally_e r t .Wise
  obtain ⟨o, ho, ov⟩ := tally_e r t .Ordinary
  have bw := endorsers_le r t .Wise
  have bo := endorsers_le r t .Ordinary
  have c1 := U8.cast_U32_val_eq rule.wise_weight
  have c2 := U8.cast_U32_val_eq rule.ordinary_weight
  have u1 := rule.wise_weight.hBounds
  have u2 := rule.ordinary_weight.hBounds
  obtain ⟨x, hx, xv⟩ := u32_mul w (UScalar.cast .U32 rule.wise_weight)
    (by rw [wv, c1]; simp [UScalarTy.numBits] at u1; nlinarith)
  obtain ⟨y, hy, yv⟩ := u32_mul o (UScalar.cast .U32 rule.ordinary_weight)
    (by rw [ov, c2]; simp [UScalarTy.numBits] at u2; nlinarith)
  obtain ⟨z, hz, zv⟩ := u32_add x y
    (by rw [xv, yv, wv, ov, c1, c2]; simp [UScalarTy.numBits] at u1 u2; nlinarith)
  rw [weighted, every_eq]
  simp only [bind_tc_ok, hw, ho, lift, hx, hy, hz]
  simp only [weightedB]
  by_cases g : rule.threshold.val ≤ endorsersN r t .Wise * rule.wise_weight.val
      + endorsersN r t .Ordinary * rule.ordinary_weight.val
  · rw [if_pos (by rw [u32_ge, zv, xv, yv, wv, ov, c1, c2, U8.cast_U32_val_eq]; exact g)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, u32_ge, U8.cast_U32_val_eq, wv]
    exact ⟨fun e => ⟨g, e⟩, fun e => e.2⟩
  · rw [if_neg (by rw [u32_ge, zv, xv, yv, wv, ov, c1, c2, U8.cast_U32_val_eq]; exact g)]
    congr 1
    simp [g]


theorem full_e (r : seating.Roster) (m : Among) :
    ∃ v, tally r every64 every64 m = ok v ∧ v.val = endorsersN r every64 m := tally_e r every64 m

theorem twice (e : U32) (h : e.val ≤ 64) : ∃ z, 2#u32 * e = ok z ∧ z.val = 2 * e.val := by
  obtain ⟨z, hz, zv⟩ := u32_mul 2#u32 e (by simp; omega)
  exact ⟨z, hz, by simpa using zv⟩

theorem both_eq (e p : U32) :
    (if e >= 1#u32 then ok (decide (e = p)) else ok false : Result Bool) =
      ok (decide (1 ≤ e.val ∧ e.val = p.val)) := by
  by_cases g : 1 ≤ e.val
  · rw [if_pos (by rw [u32_ge]; simpa using g)]; simp [g, u32_eq]
  · rw [if_neg (by rw [u32_ge]; simpa using g)]; simp [g]

theorem all_eq (r : seating.Roster) (t : Table) : all r t = ok (allB r t) := by
  obtain ⟨p, hp, pv⟩ := full_e r .Present
  obtain ⟨e, he, ev⟩ := tally_e r t .Present
  rw [all, every_eq]
  simp only [bind_tc_ok, hp, he, both_eq, allB, ev, pv]

theorem most_eq (r : seating.Roster) (t : Table) : most r t = ok (mostB r t) := by
  obtain ⟨p, hp, pv⟩ := full_e r .Present
  obtain ⟨e, he, ev⟩ := tally_e r t .Present
  obtain ⟨z, hz, zv⟩ := twice e (by rw [ev]; exact endorsers_le r t .Present)
  rw [most, every_eq]
  simp only [bind_tc_ok, hp, he, hz, mostB, u32_gt, zv, ev, pv]

theorem reputable_eq (r : seating.Roster) (t : Table) (arm : WiseArm) :
    reputable r t arm = ok (reputableB r t arm) := by
  rw [reputable, every_eq]
  simp only [bind_tc_ok]
  cases arm with
  | AllWise =>
    obtain ⟨w, hw, wv⟩ := full_e r .Wise
    obtain ⟨e, he, ev⟩ := tally_e r t .Wise
    simp only [hw, he, bind_tc_ok, both_eq, reputableB, ev, wv]
  | MostWise =>
    obtain ⟨w, hw, wv⟩ := full_e r .Wise
    obtain ⟨e, he, ev⟩ := tally_e r t .Wise
    obtain ⟨z, hz, zv⟩ := twice e (by rw [ev]; exact endorsers_le r t .Wise)
    simp only [hw, he, hz, bind_tc_ok, reputableB, u32_gt, zv, ev, wv]
  | Designated mask =>
    obtain ⟨f, hf, fv⟩ := tally_e r mask .Wise
    obtain ⟨e, he, ev⟩ := tally_eq r t mask .Wise
    simp only [hf, he, bind_tc_ok, both_eq, reputableB, ev, fv]

theorem dokesis_eq (r : seating.Roster) (t : Table) (arm : WiseArm) :
    dokesis r t arm = ok (dokesisB r t arm) := by
  rw [dokesis, all_eq, most_eq, reputable_eq]
  simp only [bind_tc_ok, dokesisB]
  cases allB r t <;> cases mostB r t <;> rfl

theorem opposed_from_eq (r : seating.Roster) (t : Table) (d : Dissent) :
    ∀ n (i : U8), i.val + n = 64 →
      ∃ v, opposed_from r t d i = ok v ∧
        v.val = cnt (fun k => countsB (cell r.seats k) .Ordinary && cell d.marks k && !cell t k)
          n i.val := by
  intro n
  induction n with
  | zero =>
    intro i h
    rw [opposed_from, if_pos (by rw [u8_ge]; simp; omega)]
    exact ⟨0#u32, rfl, rfl⟩
  | succ n ih =>
    intro i h
    obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
    obtain ⟨v, hv, vv⟩ := ih j (by omega)
    have bound := cnt_le (fun k => countsB (cell r.seats k) .Ordinary && cell d.marks k &&
      !cell t k) n j.val
    rw [opposed_from, if_neg (by rw [u8_ge]; simp; omega)]
    simp only [hj, bind_tc_ok, hv, seat_eq r i (by omega), counts_eq, lift,
      index_cast d.marks i (by simp; omega), index_cast t i (by simp; omega)]
    simp only [cnt, ← jv, ← vv]
    by_cases hc : countsB (cell r.seats i.val) .Ordinary = true <;>
      by_cases ha : cell d.marks i.val = true <;> by_cases hb : cell t i.val = true <;>
      simp only [hc, ha, hb, Bool.false_eq_true, if_false, if_true, Bool.and_false,
        Bool.and_true, Bool.not_true, Bool.not_false, Nat.add_zero, Result.ok.injEq,
        exists_eq_left']
    all_goals first
      | rfl
      | (obtain ⟨z, hz, zv⟩ := u32_add v 1#u32 (by simp; omega); exact ⟨z, hz, by simp [zv]⟩)

theorem nonopposed_eq (r : seating.Roster) (t : Table) (d : Dissent) :
    nonopposed r t d = ok (nonopposedB r t d) := by
  obtain ⟨v, hv, vv⟩ := opposed_from_eq r t d 64 0#u8 (by simp)
  rw [nonopposed]
  simp only [hv, bind_tc_ok, nonopposedB, opposedN, Result.ok.injEq, decide_eq_decide, u32_eq, vv]
  simp

theorem compare_eq (r : seating.Roster) (t : Table) (rule : Rule) (arm : WiseArm) :
    dokesis.compare r t rule arm = ok (compareB r t rule arm) := by
  rw [dokesis.compare, weighted_eq, dokesis_eq]
  simp only [bind_tc_ok, compareB]
  cases weightedB r t rule <;> cases dokesisB r t arm <;> rfl


/-! ## Monotone in the table

For a fixed roster, every arm and the weighted rule (at any coefficients)
survive added endorsements. The proofs are by the counts, not enumeration. -/

theorem endorsers_mono (r : seating.Roster) (m : Among) {t t' : Table} (h : Le t t') :
    endorsersN r t m ≤ endorsersN r t' m :=
  cnt_mono 64 0 (fun k _ u e => by
    simp only [Bool.and_eq_true] at e ⊢
    exact ⟨e.1, h k (by omega) e.2⟩)

theorem le_every (t : Table) : Le t every64 := fun _ hk _ => cell_every hk

theorem tally_mono (r : seating.Roster) (mask : Table) (m : Among) {t t' : Table} (h : Le t t') :
    tallyN r t mask m ≤ tallyN r t' mask m :=
  cnt_mono 64 0 (fun k _ u e => by
    simp only [hit, Bool.and_eq_true] at e ⊢
    exact ⟨⟨e.1.1, h k (by omega) e.1.2⟩, e.2⟩)

theorem tally_few (r : seating.Roster) (t mask : Table) (m : Among) :
    tallyN r t mask m ≤ endorsersN r mask m :=
  cnt_mono 64 0 (fun k _ _ e => by
    simp only [hit, Bool.and_eq_true] at e ⊢
    exact ⟨e.1.1, e.2⟩)

theorem weightedB_mono (r : seating.Roster) (rule : Rule) {t t' : Table} (h : Le t t')
    (e : weightedB r t rule = true) : weightedB r t' rule = true := by
  have w := endorsers_mono r .Wise h
  have o := endorsers_mono r .Ordinary h
  simp only [weightedB, decide_eq_true_eq] at e ⊢
  refine ⟨Nat.le_trans e.1 (Nat.add_le_add (Nat.mul_le_mul_right _ w) (Nat.mul_le_mul_right _ o)),
    Nat.le_trans e.2 w⟩

theorem allB_mono (r : seating.Roster) {t t' : Table} (h : Le t t') (e : allB r t = true) :
    allB r t' = true := by
  have up := endorsers_mono r .Present h
  have top := endorsers_mono r .Present (le_every t')
  simp only [allB, decide_eq_true_eq] at e ⊢
  omega

theorem mostB_mono (r : seating.Roster) {t t' : Table} (h : Le t t') (e : mostB r t = true) :
    mostB r t' = true := by
  have up := endorsers_mono r .Present h
  simp only [mostB, decide_eq_true_eq] at e ⊢
  omega

theorem reputableB_mono (r : seating.Roster) (arm : WiseArm) {t t' : Table} (h : Le t t')
    (e : reputableB r t arm = true) : reputableB r t' arm = true := by
  cases arm with
  | AllWise =>
    have up := endorsers_mono r .Wise h
    have top := endorsers_mono r .Wise (le_every t')
    simp only [reputableB, decide_eq_true_eq] at e ⊢
    omega
  | MostWise =>
    have up := endorsers_mono r .Wise h
    simp only [reputableB, decide_eq_true_eq] at e ⊢
    omega
  | Designated mask =>
    have up := tally_mono r mask .Wise h
    have top := tally_few r t' mask .Wise
    simp only [reputableB, decide_eq_true_eq] at e ⊢
    omega

theorem dokesisB_mono (r : seating.Roster) (arm : WiseArm) {t t' : Table} (h : Le t t')
    (e : dokesisB r t arm = true) : dokesisB r t' arm = true := by
  simp only [dokesisB, Bool.or_eq_true] at e ⊢
  rcases e with (e | e) | e
  · exact Or.inl (Or.inl (allB_mono r h e))
  · exact Or.inl (Or.inr (mostB_mono r h e))
  · exact Or.inr (reputableB_mono r arm h e)

theorem weighted_mono (r : seating.Roster) (rule : Rule) {t t' : Table} (h : Le t t')
    (e : weighted r t rule = ok true) : weighted r t' rule = ok true := by
  rw [weighted_eq, Result.ok.injEq] at e ⊢; exact weightedB_mono r rule h e

theorem all_mono (r : seating.Roster) {t t' : Table} (h : Le t t')
    (e : all r t = ok true) : all r t' = ok true := by
  rw [all_eq, Result.ok.injEq] at e ⊢; exact allB_mono r h e

theorem most_mono (r : seating.Roster) {t t' : Table} (h : Le t t')
    (e : most r t = ok true) : most r t' = ok true := by
  rw [most_eq, Result.ok.injEq] at e ⊢; exact mostB_mono r h e

/-- Each sub-arm: `AllWise`, `MostWise` and every `Designated` mask. -/
theorem reputable_mono (r : seating.Roster) (arm : WiseArm) {t t' : Table} (h : Le t t')
    (e : reputable r t arm = ok true) : reputable r t' arm = ok true := by
  rw [reputable_eq, Result.ok.injEq] at e ⊢; exact reputableB_mono r arm h e

theorem dokesis_mono (r : seating.Roster) (arm : WiseArm) {t t' : Table} (h : Le t t')
    (e : dokesis r t arm = ok true) : dokesis r t' arm = ok true := by
  rw [dokesis_eq, Result.ok.injEq] at e ⊢; exact dokesisB_mono r arm h e

/-! ## The production coefficients -/

def productionRule : Rule := ⟨3#u8, 1#u8, 6#u8, 1#u8⟩

theorem production_eq : production = ok productionRule := rfl

/-- At `ἀριστοτελικός` (3, 1, 6, 1): weight `3·wise + ordinary` at least 6 and
    at least one wise endorser, the counts being the present endorsing slots. -/
theorem weighted_spec (r : seating.Roster) (t : Table) :
    weighted r t productionRule =
      ok (decide (6 ≤ 3 * endorsersN r t .Wise + endorsersN r t .Ordinary ∧
        1 ≤ endorsersN r t .Wise)) := by
  rw [weighted_eq]
  simp only [weightedB, productionRule]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a, b⟩; exact ⟨by simp at a; omega, by simpa using b⟩
  · rintro ⟨a, b⟩; exact ⟨by simp; omega, by simpa using b⟩

/-! ## The report's witnesses (RQ47 §8.8), scaled to 64 slots

Six wise slots (0..6) and fifty-eight ordinary ones. -/

deriving instance DecidableEq for dokesis.Class

def reportRoster : seating.Roster := ⟨tab (fun k => if k < 6 then .Wise else .Ordinary)⟩
def twoWise : Table := tab (fun k => decide (k < 2))
def majority : Table := tab (fun k => decide (6 ≤ k ∧ k < 39))

/-- Two wise endorsers pass the weighted rule without being most of the roster
    or of the wise, or all of the wise. -/
theorem report_two_wise_weighted_only :
    weightedB reportRoster twoWise productionRule = true ∧ mostB reportRoster twoWise = false ∧
    reputableB reportRoster twoWise .MostWise = false ∧
    reputableB reportRoster twoWise .AllWise = false ∧
    compareB reportRoster twoWise productionRule .AllWise = .WeightedOnly ∧
    compareB reportRoster twoWise productionRule .MostWise = .WeightedOnly := by
  decide +kernel

theorem report_two_wise_weighted_only_extracted :
    weighted reportRoster twoWise productionRule = ok true ∧ most reportRoster twoWise = ok false ∧
    reputable reportRoster twoWise .MostWise = ok false ∧
    reputable reportRoster twoWise .AllWise = ok false ∧
    dokesis.compare reportRoster twoWise productionRule .AllWise = ok .WeightedOnly ∧
    dokesis.compare reportRoster twoWise productionRule .MostWise = ok .WeightedOnly := by
  obtain ⟨a, b, c, d, e, f⟩ := report_two_wise_weighted_only
  rw [weighted_eq, most_eq, reputable_eq, reputable_eq, compare_eq, compare_eq, a, b, c, d, e, f]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Thirty-three ordinary endorsers are most of the roster and fail the
    weighted rule, which needs a wise endorser. -/
theorem report_majority_dokesis_only :
    mostB reportRoster majority = true ∧
    weightedB reportRoster majority productionRule = false ∧
    compareB reportRoster majority productionRule .AllWise = .DokesisOnly ∧
    compareB reportRoster majority productionRule .MostWise = .DokesisOnly := by
  decide +kernel

theorem report_majority_dokesis_only_extracted :
    most reportRoster majority = ok true ∧
    weighted reportRoster majority productionRule = ok false ∧
    dokesis.compare reportRoster majority productionRule .AllWise = ok .DokesisOnly ∧
    dokesis.compare reportRoster majority productionRule .MostWise = ok .DokesisOnly := by
  obtain ⟨a, b, c, d⟩ := report_majority_dokesis_only
  rw [most_eq, weighted_eq, compare_eq, compare_eq, a, b, c, d]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Top. I.10's condition is not read from endorsements

Production records no dissent (P-12); the lane's `Dissent` is a second table. -/

def silent : Dissent := ⟨emptyTable⟩
def objecting : Dissent := ⟨tab (fun k => decide (k = 10))⟩

/-- One roster and one endorsement table, two dissent tables, opposite results. -/
theorem report_nonopposed_unreadable :
    nonopposedB reportRoster twoWise silent = true ∧
    nonopposedB reportRoster twoWise objecting = false := by
  decide +kernel

/-- So no function of the roster and the endorsement table alone is the
    extracted `nonopposed`. -/
theorem report_nonopposed_unreadable_extracted :
    ¬ ∃ f : seating.Roster → Table → Bool, ∀ r t d, nonopposed r t d = ok (f r t) := by
  rintro ⟨f, hf⟩
  have a := hf reportRoster twoWise silent
  have b := hf reportRoster twoWise objecting
  rw [nonopposed_eq, report_nonopposed_unreadable.1, Result.ok.injEq] at a
  rw [nonopposed_eq, report_nonopposed_unreadable.2, Result.ok.injEq] at b
  rw [← a] at b
  exact Bool.noConfusion b

/-! ## Axiom footprints -/

/-- info: 'Ethos.Verification.Dokesis.u8_ge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u8_ge

/-- info: 'Ethos.Verification.Dokesis.u8_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u8_succ

/-- info: 'Ethos.Verification.Dokesis.u32_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u32_add

/-- info: 'Ethos.Verification.Dokesis.u32_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u32_mul

/-- info: 'Ethos.Verification.Dokesis.index_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms index_cast

/-- info: 'Ethos.Verification.Dokesis.counts_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms counts_eq

/-- info: 'Ethos.Verification.Dokesis.cnt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cnt_le

/-- info: 'Ethos.Verification.Dokesis.cnt_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cnt_mono

/-- info: 'Ethos.Verification.Dokesis.seat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seat_eq

/-- info: 'Ethos.Verification.Dokesis.tally_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_from_eq

/-- info: 'Ethos.Verification.Dokesis.tally_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_eq

/-- info: 'Ethos.Verification.Dokesis.cnt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cnt_congr

/-- info: 'Ethos.Verification.Dokesis.u32_ge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u32_ge

/-- info: 'Ethos.Verification.Dokesis.u32_gt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u32_gt

/-- info: 'Ethos.Verification.Dokesis.u32_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u32_eq

/-- info: 'Ethos.Verification.Dokesis.every_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms every_eq

/-- info: 'Ethos.Verification.Dokesis.cell_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cell_every

/-- info: 'Ethos.Verification.Dokesis.tally_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_every

/-- info: 'Ethos.Verification.Dokesis.endorsers_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endorsers_le

/-- info: 'Ethos.Verification.Dokesis.tally_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_le

/-- info: 'Ethos.Verification.Dokesis.tally_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_e

/-- info: 'Ethos.Verification.Dokesis.weighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weighted_eq

/-- info: 'Ethos.Verification.Dokesis.full_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms full_e

/-- info: 'Ethos.Verification.Dokesis.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twice

/-- info: 'Ethos.Verification.Dokesis.both_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms both_eq

/-- info: 'Ethos.Verification.Dokesis.all_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_eq

/-- info: 'Ethos.Verification.Dokesis.most_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms most_eq

/-- info: 'Ethos.Verification.Dokesis.reputable_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reputable_eq

/-- info: 'Ethos.Verification.Dokesis.dokesis_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dokesis_eq

/-- info: 'Ethos.Verification.Dokesis.opposed_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opposed_from_eq

/-- info: 'Ethos.Verification.Dokesis.nonopposed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonopposed_eq

/-- info: 'Ethos.Verification.Dokesis.compare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compare_eq

/-- info: 'Ethos.Verification.Dokesis.endorsers_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endorsers_mono

/-- info: 'Ethos.Verification.Dokesis.le_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_every

/-- info: 'Ethos.Verification.Dokesis.tally_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_mono

/-- info: 'Ethos.Verification.Dokesis.tally_few' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_few

/-- info: 'Ethos.Verification.Dokesis.weightedB_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weightedB_mono

/-- info: 'Ethos.Verification.Dokesis.allB_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms allB_mono

/-- info: 'Ethos.Verification.Dokesis.mostB_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mostB_mono

/-- info: 'Ethos.Verification.Dokesis.reputableB_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reputableB_mono

/-- info: 'Ethos.Verification.Dokesis.dokesisB_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dokesisB_mono

/-- info: 'Ethos.Verification.Dokesis.weighted_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weighted_mono

/-- info: 'Ethos.Verification.Dokesis.all_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_mono

/-- info: 'Ethos.Verification.Dokesis.most_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms most_mono

/-- info: 'Ethos.Verification.Dokesis.reputable_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reputable_mono

/-- info: 'Ethos.Verification.Dokesis.dokesis_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dokesis_mono

/-- info: 'Ethos.Verification.Dokesis.production_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms production_eq

/-- info: 'Ethos.Verification.Dokesis.weighted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weighted_spec

/-- info: 'Ethos.Verification.Dokesis.report_two_wise_weighted_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_two_wise_weighted_only

/-- info: 'Ethos.Verification.Dokesis.report_two_wise_weighted_only_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_two_wise_weighted_only_extracted

/-- info: 'Ethos.Verification.Dokesis.report_majority_dokesis_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_majority_dokesis_only

/-- info: 'Ethos.Verification.Dokesis.report_majority_dokesis_only_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_majority_dokesis_only_extracted

/-- info: 'Ethos.Verification.Dokesis.report_nonopposed_unreadable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_nonopposed_unreadable

/-- info: 'Ethos.Verification.Dokesis.report_nonopposed_unreadable_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_nonopposed_unreadable_extracted

end Ethos.Verification.Dokesis
