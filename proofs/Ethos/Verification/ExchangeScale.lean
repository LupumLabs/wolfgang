import Mathlib.Data.NNRat.Order
import Mathlib.Algebra.Field.Rat

/-!
# A common measure for supplied exchange comparisons

EN V.5 1133b15-25 treats sufficiently commensurable goods in relation to need
and gives a house and a bed values in one common measure. This private model
asks when supplied positive rational comparisons admit such a measure.
A factor on `u → v` requires `scale u * factor ≤ scale v`. Comparisons are
external inputs. A-1 and R-15 reserve the public response link for provenance.

The maximum-product closure realizes each positive entry by a directed walk.
The indexed checker covers every finite vertex and stops on a diagonal above one.
`prepare` retains the accepted table and ordinary scale. Each anchored query
returns a positive vector for an attainable ratio.
-/
namespace Ethos.Verification.ExchangeScale

variable {V : Type*}

/-- Separate entries may have the same endpoints. -/
structure Bound (V : Type*) where
  src : V
  dst : V
  factor : ℚ≥0
  positive : 0 < factor

/-- A witnessed product, including the empty walk of product one. -/
inductive Walk (bounds : List (Bound V)) : V → V → ℚ≥0 → Prop
  | nil (v) : Walk bounds v v 1
  | edge {e} : e ∈ bounds → Walk bounds e.src e.dst e.factor
  | append {u v w a b} :
      Walk bounds u v a → Walk bounds v w b → Walk bounds u w (a * b)

def Fits (bounds : List (Bound V)) (s : V → ℚ≥0) : Prop :=
  (∀ v, 0 < s v) ∧ ∀ e ∈ bounds, s e.src * e.factor ≤ s e.dst

def Consistent (bounds : List (Bound V)) : Prop :=
  ∀ v q, Walk bounds v v q → q ≤ 1

theorem Walk.positive {bounds : List (Bound V)} {u v q} (w : Walk bounds u v q) : 0 < q := by
  induction w with
  | nil => exact zero_lt_one
  | edge h => exact Bound.positive _
  | append _ _ ih jh => exact mul_pos ih jh

theorem Walk.scale_le {bounds : List (Bound V)} {u v q} (w : Walk bounds u v q)
    {s : V → ℚ≥0} (hs : Fits bounds s) : s u * q ≤ s v := by
  induction w with
  | nil => simp
  | edge h => exact hs.2 _ h
  | append _ _ ih jh => exact (mul_assoc ..).symm.le.trans ((mul_le_mul_of_nonneg_right ih zero_le).trans jh)

theorem fits_consistent {bounds : List (Bound V)} {s} (hs : Fits bounds s) :
    Consistent bounds := by
  intro v q w
  apply (mul_le_mul_iff_right₀ (hs.1 v)).mp
  simpa using w.scale_le hs

abbrev Matrix (V : Type*) := V → V → ℚ≥0

private def direct [DecidableEq V] : List (Bound V) → Matrix V
  | [], i, j => if i = j then 1 else 0
  | e :: es, i, j =>
      if i = e.src ∧ j = e.dst then max e.factor (direct es i j) else direct es i j

private def Supported (bounds : List (Bound V)) (m : Matrix V) : Prop :=
  ∀ i j, m i j = 0 ∨ Walk bounds i j (m i j)

private theorem walk_cons {bounds : List (Bound V)} {u v q} (w : Walk bounds u v q)
    (e : Bound V) : Walk (e :: bounds) u v q := by
  induction w with
  | nil => exact .nil _
  | edge h => exact .edge (List.mem_cons_of_mem _ h)
  | append _ _ ih jh => exact ih.append jh

private theorem direct_supported [DecidableEq V] (bounds : List (Bound V)) : Supported bounds (direct bounds) := by
  induction bounds with
  | nil =>
    intro i j
    by_cases h : i = j
    · subst j
      exact Or.inr (by simpa [direct] using Walk.nil (bounds := []) i)
    · exact Or.inl (by simp [direct, h])
  | cons e es ih =>
    intro i j
    have rest : direct es i j = 0 ∨ Walk (e :: es) i j (direct es i j) :=
      (ih i j).imp_right (fun w => walk_cons w e)
    by_cases h : i = e.src ∧ j = e.dst
    · rw [direct, if_pos h]
      rcases h with ⟨rfl, rfl⟩
      by_cases hle : e.factor ≤ direct es e.src e.dst
      · rwa [max_eq_right hle]
      · rw [max_eq_left (le_of_not_ge hle)]
        exact Or.inr (.edge (List.mem_cons_self ..))
    · simpa [direct, h] using rest

private theorem direct_diag [DecidableEq V] (bounds : List (Bound V)) (v : V) : 1 ≤ direct bounds v v := by
  induction bounds with
  | nil => simp [direct]
  | cons e es ih =>
    unfold direct
    split
    · exact ih.trans (le_max_right ..)
    · exact ih

private theorem direct_edge [DecidableEq V] {bounds : List (Bound V)} {e : Bound V} (h : e ∈ bounds) :
    e.factor ≤ direct bounds e.src e.dst := by
  induction bounds with
  | nil => cases h
  | cons f es ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · simp [direct]
    · unfold direct
      split
      · exact (ih hr).trans (le_max_right ..)
      · exact ih hr

private def pivot (m : Matrix V) (k : V) : Matrix V :=
  fun i j => max (m i j) (m i k * m k j)

private def Triangle (m : Matrix V) (k : V) : Prop :=
  ∀ i j, m i k * m k j ≤ m i j

private theorem pivot_supported {bounds : List (Bound V)} {m} (hs : Supported bounds m) (k : V) :
    Supported bounds (pivot m k) := by
  intro i j
  unfold pivot
  by_cases h : m i k * m k j ≤ m i j
  · rw [max_eq_left h]
    exact hs i j
  · rw [max_eq_right (le_of_not_ge h)]
    rcases hs i k with h₁ | w₁
    · exact Or.inl (by simp [h₁])
    rcases hs k j with h₂ | w₂
    · exact Or.inl (by simp [h₂])
    exact Or.inr (w₁.append w₂)

private theorem supported_diag {bounds : List (Bound V)} (hc : Consistent bounds) {m}
    (hs : Supported bounds m) (k : V) : m k k ≤ 1 := by
  rcases hs k k with h | w
  · simp [h]
  · exact hc k _ w

private theorem triangle_pivot (m : Matrix V) (k : V) (hd : m k k ≤ 1) :
    Triangle (pivot m k) k := by
  intro i j
  change max _ (m i k * m k k) * max _ (m k k * m k j) ≤ max _ _
  rw [max_eq_left (mul_le_of_le_one_right zero_le hd),
      max_eq_left (mul_le_of_le_one_left zero_le hd)]
  exact le_max_right ..

private theorem triangle_preserved {m : Matrix V} {p : V} (ht : Triangle m p)
    (k : V) (hd : m k k ≤ 1) : Triangle (pivot m k) p := by
  intro i j
  unfold pivot
  rw [max_mul_of_nonneg _ _ zero_le, mul_max_of_nonneg _ _ zero_le, mul_max_of_nonneg _ _ zero_le]
  apply max_le (max_le _ _) (max_le _ _)
  · exact (ht i j).trans (le_max_left ..)
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ht i k) zero_le).trans (le_max_right ..)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ht k j) zero_le).trans (le_max_right ..)
  · calc
      m i k * m k p * (m p k * m k j) = m i k * (m k p * m p k) * m k j := by ac_rfl
      _ ≤ m i k * m k k * m k j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ht k k) zero_le) zero_le
      _ ≤ m i k * m k j := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le hd) zero_le
      _ ≤ _ := le_max_right ..

/-- The functional specification for a given pivot schedule. -/
private noncomputable def close : List V → Matrix V → Matrix V
  | [], m => m
  | k :: ks, m => close ks (pivot m k)

private theorem close_supported {bounds : List (Bound V)} (ks : List V) {m : Matrix V}
    (hs : Supported bounds m) : Supported bounds (close ks m) := by
  induction ks generalizing m with
  | nil => exact hs
  | cons k ks ih => exact ih (pivot_supported hs k)

private theorem close_ge (ks : List V) (m : Matrix V) (i j : V) : m i j ≤ close ks m i j := by
  induction ks generalizing m with
  | nil => exact le_rfl
  | cons k ks ih => exact (le_max_left ..).trans (ih (pivot m k))

private theorem close_triangle (ks : List V) (m : Matrix V)
    (diagonal : ∀ i, close ks m i i ≤ 1) (v : V) (hv : v ∈ ks ∨ Triangle m v) :
    Triangle (close ks m) v := by
  induction ks generalizing m with
  | nil =>
    rcases hv with h | h
    · cases h
    · exact h
  | cons k ks ih =>
    apply ih (pivot m k) diagonal
    have hd := (close_ge (k :: ks) m k k).trans (diagonal k)
    rcases hv with h | ht
    · rcases List.mem_cons.mp h with rfl | hv
      · exact Or.inr (triangle_pivot _ _ hd)
      · exact Or.inl hv
    · exact Or.inr (triangle_preserved ht k hd)

/-- Functional specification. On consistent input, a complete schedule gives the largest directed path product.
An absent direction contributes zero and the empty walk contributes one. -/
noncomputable def closure [DecidableEq V] (vertices : List V) (bounds : List (Bound V)) : Matrix V :=
  close vertices (direct bounds)

private theorem closure_supported [DecidableEq V] (vertices : List V) (bounds : List (Bound V)) :
    Supported bounds (closure vertices bounds) := close_supported _ (direct_supported bounds)

private theorem closure_diag_ge [DecidableEq V] (vertices : List V) (bounds : List (Bound V)) (v : V) :
    1 ≤ closure vertices bounds v v := (direct_diag bounds v).trans (close_ge ..)

theorem closure_diag [DecidableEq V] {bounds : List (Bound V)} (hc : Consistent bounds) (vertices : List V)
    (v : V) : closure vertices bounds v v = 1 :=
  le_antisymm (supported_diag hc (closure_supported vertices bounds) _) (closure_diag_ge ..)

private theorem walk_le_of_triangle [DecidableEq V] (vertices : List V) {bounds : List (Bound V)}
    (tri : ∀ v, Triangle (closure vertices bounds) v) {i j t} (h : Walk bounds i j t) :
    t ≤ closure vertices bounds i j := by
  induction h with
  | nil => exact closure_diag_ge ..
  | edge h => exact (direct_edge h).trans (close_ge ..)
  | append _ _ ih jh => exact (mul_le_mul ih jh zero_le zero_le).trans (tri _ _ _)

private theorem closure_triangle [DecidableEq V] {bounds : List (Bound V)} (hc : Consistent bounds)
    (vertices : List V) (covers : ∀ v, v ∈ vertices) (v : V) :
    Triangle (closure vertices bounds) v :=
  close_triangle _ _ (supported_diag hc (closure_supported vertices bounds)) v (.inl (covers v))

private theorem closure_edge [DecidableEq V] (vertices : List V) {bounds : List (Bound V)} {e : Bound V}
    (h : e ∈ bounds) : e.factor ≤ closure vertices bounds e.src e.dst :=
  (direct_edge h).trans (close_ge ..)

theorem Walk.le_closure [DecidableEq V] {bounds : List (Bound V)} (hc : Consistent bounds)
    (vertices : List V) (covers : ∀ v, v ∈ vertices) {u v q} (w : Walk bounds u v q) :
    q ≤ closure vertices bounds u v :=
  walk_le_of_triangle vertices (closure_triangle hc vertices covers) w

/-- A zero entry records the absence of any directed walk between the two vertices. -/
theorem closure_positive_iff [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    {bounds : List (Bound V)} (hc : Consistent bounds) (u v : V) :
    0 < closure vertices bounds u v ↔ ∃ q, Walk bounds u v q := by
  constructor
  · intro h
    rcases closure_supported vertices bounds u v with h0 | w
    · exact False.elim ((ne_of_gt h) h0)
    · exact ⟨_, w⟩
  · rintro ⟨_, w⟩
    exact w.positive.trans_le (w.le_closure hc vertices covers)

private def total (m : Matrix V) : List V → V → ℚ≥0
  | [], _ => 0
  | k :: ks, v => m k v + total m ks v

private theorem total_le (m : Matrix V) (ks : List V) {k : V} (hk : k ∈ ks) (v : V) :
    m k v ≤ total m ks v := by
  induction ks with
  | nil => cases hk
  | cons i ks ih =>
    rcases List.mem_cons.mp hk with rfl | hr
    · exact le_add_of_nonneg_right zero_le
    · exact (ih hr).trans (le_add_of_nonneg_left zero_le)

private def Respects (bounds : List (Bound V)) (s : V → ℚ≥0) : Prop :=
  ∀ e ∈ bounds, s e.src * e.factor ≤ s e.dst

private theorem total_respects (m : Matrix V) (bounds : List (Bound V))
    (hr : ∀ i, Respects bounds (m i)) (ks : List V) : Respects bounds (total m ks) := by
  induction ks with
  | nil => intro e _; simp [total]
  | cons k ks ih =>
    intro e he
    simp only [total, add_mul]
    exact add_le_add (hr k e he) (ih e he)

private theorem closure_respects [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    {bounds : List (Bound V)} (hc : Consistent bounds) (i : V) :
    Respects bounds (closure vertices bounds i) := by
  intro e he
  exact (mul_le_mul_of_nonneg_left (closure_edge vertices he) zero_le).trans (closure_triangle hc vertices covers _ i _)

/-- Specification of the ordinary scale on a complete roster with consistent bounds. -/
noncomputable def scale [DecidableEq V] (vertices : List V) (bounds : List (Bound V)) : V → ℚ≥0 :=
  total (closure vertices bounds) vertices

theorem scale_fits [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    {bounds : List (Bound V)} (hc : Consistent bounds) : Fits bounds (scale vertices bounds) :=
  ⟨fun v => zero_lt_one.trans_le ((closure_diag_ge ..).trans
      (total_le (closure vertices bounds) vertices (covers v) v)),
   total_respects _ _ (closure_respects vertices covers hc) _⟩

theorem exists_scale_iff [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    (bounds : List (Bound V)) : (∃ s, Fits bounds s) ↔ Consistent bounds :=
  ⟨fun ⟨_, h⟩ => fits_consistent h, fun h => ⟨_, scale_fits vertices covers h⟩⟩

/-- A finite test for the all-walk criterion. Every diagonal above one has
an actual closed-walk witness, even when other diagonals also fail. -/
theorem consistent_iff_diagonal [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    (bounds : List (Bound V)) : Consistent bounds ↔ ∀ v ∈ vertices, closure vertices bounds v v ≤ 1 := by
  constructor
  · exact fun hc v _ => (closure_diag hc vertices v).le
  · intro diag v q w
    have tri (i : V) : Triangle (closure vertices bounds) i :=
      close_triangle _ _ (fun k => diag k (covers k)) i (.inl (covers i))
    exact (walk_le_of_triangle vertices tri w).trans (diag v (covers v))

/-- Array-backed rows, indexed by the same finite type as the observed bounds. -/
abbrev Table (n : Nat) := Vector (Vector ℚ≥0 n) n

private def readTable {n : Nat} (t : Table n) : Matrix (Fin n) := fun i j => t[i.val][j.val]

private def tabulate {n : Nat} (m : Matrix (Fin n)) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (m i)

private theorem read_tabulate {n : Nat} (m : Matrix (Fin n)) : readTable (tabulate m) = m := by
  funext i j
  simp [readTable, tabulate]

private def insertBound {n : Nat} (e : Bound (Fin n)) (t : Table n) : Table n :=
  let update (row : Vector ℚ≥0 n) := row.set e.dst.val (max e.factor row[e.dst.val])
  ⟨t.toArray.modify e.src.val update, by simp⟩

private theorem read_insertBound {n : Nat} (e : Bound (Fin n)) (t : Table n) (i j : Fin n) :
    readTable (insertBound e t) i j = if i = e.src ∧ j = e.dst then
      max e.factor (readTable t i j) else readTable t i j := by
  by_cases hi : i = e.src
  · subst i
    by_cases hj : j = e.dst
    · subst j
      simp [insertBound, readTable, Array.getElem_modify]
    · have ne : e.dst.val ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [insertBound, readTable, hj, Array.getElem_modify, ne]
  · have ne : e.src.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [insertBound, readTable, hi, Array.getElem_modify, ne]

/-- Fill the diagonal with ones, then merge each observed bound into its own cell. -/
private def initialTable {n : Nat} (bounds : List (Bound (Fin n))) : Table n :=
  bounds.foldr insertBound (tabulate (direct []))

private theorem read_initialTable {n : Nat} (bounds : List (Bound (Fin n))) :
    readTable (initialTable bounds) = direct bounds := by
  induction bounds with
  | nil => exact read_tabulate _
  | cons e es ih =>
    funext i j
    change readTable (insertBound e (initialTable es)) i j = direct (e :: es) i j
    rw [read_insertBound, ih, direct]

private def pivotTable {n : Nat} (t : Table n) (k : Fin n) : Table n :=
  tabulate (pivot (readTable t) k)

private noncomputable def closeTable {n : Nat} : List (Fin n) → Table n → Table n
  | [], t => t
  | k :: ks, t => closeTable ks (pivotTable t k)

private theorem read_closeTable {n : Nat} (ks : List (Fin n)) (t : Table n) :
    readTable (closeTable ks t) = close ks (readTable t) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    rw [closeTable, ih, pivotTable, read_tabulate, close]

/-- Reference table after all pivots, including on inconsistent inputs. -/
private noncomputable def fullTable {n : Nat} (bounds : List (Bound (Fin n))) : Table n :=
  closeTable (List.finRange n) (initialTable bounds)

private theorem fullTable_exact {n : Nat} (bounds : List (Bound (Fin n))) :
    readTable (fullTable bounds) = closure (List.finRange n) bounds := by
  rw [fullTable, read_closeTable, read_initialTable, closure]

private def diagonalOK {n : Nat} (vertices : List (Fin n)) (t : Table n) : Bool :=
  vertices.all fun v => decide (readTable t v v ≤ 1)

private theorem diagonalOK_iff {n : Nat} (vertices : List (Fin n)) (t : Table n) :
    diagonalOK vertices t = true ↔ ∀ v ∈ vertices, readTable t v v ≤ 1 := by simp [diagonalOK]

/-- A diagonal above one can only grow. A successful run keeps the final table. -/
private def checkLayers {n : Nat} (vertices : List (Fin n)) : List (Fin n) → Table n → Option (Table n)
  | [], t => if diagonalOK vertices t then some t else none
  | k :: ks, t => if diagonalOK vertices t then checkLayers vertices ks (pivotTable t k) else none

private theorem checkLayers_exact {n : Nat} (vertices ks : List (Fin n)) (t : Table n) :
    checkLayers vertices ks t = if diagonalOK vertices (closeTable ks t) then
      some (closeTable ks t) else none := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    rw [checkLayers]
    split
    · exact ih (pivotTable t k)
    · rename_i prior
      apply (if_neg _).symm
      intro finalOK
      apply prior
      apply (diagonalOK_iff vertices t).2
      intro v hv
      have h := (diagonalOK_iff vertices _).1 finalOK v hv
      rw [read_closeTable] at h
      exact (close_ge (k :: ks) (readTable t) v v).trans h

private def checkedTable {n : Nat} (bounds : List (Bound (Fin n))) : Option (Table n) :=
  let vertices := List.finRange n
  checkLayers vertices vertices (initialTable bounds)

private theorem checkedTable_spec {n : Nat} (bounds : List (Bound (Fin n))) :
    checkedTable bounds = if diagonalOK (List.finRange n) (fullTable bounds) then
      some (fullTable bounds) else none :=
  checkLayers_exact ..

private theorem finalDiagonal_iff {n : Nat} (bounds : List (Bound (Fin n))) :
    diagonalOK (List.finRange n) (fullTable bounds) = true ↔ Consistent bounds := by
  rw [diagonalOK_iff, fullTable_exact]
  exact (consistent_iff_diagonal _ List.mem_finRange bounds).symm

/-- Check the complete finite roster without computing a scale. -/
def check {n : Nat} (bounds : List (Bound (Fin n))) : Bool := (checkedTable bounds).isSome

theorem check_iff {n : Nat} (bounds : List (Bound (Fin n))) : check bounds = true ↔ Consistent bounds := by
  rw [check, checkedTable_spec, ← finalDiagonal_iff bounds]
  split <;> simp_all

private theorem checkedTable_of_some {n : Nat} {bounds : List (Bound (Fin n))} {t : Table n}
    (h : checkedTable bounds = some t) :
    Consistent bounds ∧ readTable t = closure (List.finRange n) bounds := by
  rw [checkedTable_spec] at h
  split at h
  · rename_i good
    cases h
    exact ⟨(finalDiagonal_iff _).1 good, fullTable_exact _⟩
  · contradiction

theorem amplifying_diagonal_witness [DecidableEq V] (vertices : List V) (bounds : List (Bound V)) (v : V)
    (h : 1 < closure vertices bounds v v) : Walk bounds v v (closure vertices bounds v v) := by
  exact (closure_supported vertices bounds v v).resolve_left (ne_of_gt (zero_lt_one.trans h))

/-- A reachable pair has an attained greatest path weight, including a diagonal empty walk. -/
theorem strongest_path [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    {bounds : List (Bound V)} (hc : Consistent bounds) {a b : V} (h : ∃ q, Walk bounds a b q) :
    Walk bounds a b (closure vertices bounds a b) ∧
      ∀ q, Walk bounds a b q → q ≤ closure vertices bounds a b :=
  ⟨(closure_supported vertices bounds a b).resolve_left
     (ne_of_gt ((closure_positive_iff vertices covers hc a b).2 h)),
   fun _ w => w.le_closure hc vertices covers⟩

private theorem closure_scale_bound [DecidableEq V] (vertices : List V) {bounds : List (Bound V)}
    {s : V → ℚ≥0} (hs : Fits bounds s) (a b : V) : s a * closure vertices bounds a b ≤ s b := by
  rcases closure_supported vertices bounds a b with h | w
  · simp [h]
  · exact w.scale_le hs

private theorem respects_smul {bounds : List (Bound V)} {s} (hs : Respects bounds s) (c : ℚ≥0) :
    Respects bounds (fun v => c * s v) := by
  intro e he
  dsimp only
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs e he) zero_le

private theorem respects_max {bounds : List (Bound V)} {s t} (hs : Respects bounds s)
    (ht : Respects bounds t) : Respects bounds (fun v => max (s v) (t v)) := by
  intro e he
  dsimp only
  rw [max_mul_of_nonneg _ _ zero_le]
  exact max_le ((hs e he).trans (le_max_left ..)) ((ht e he).trans (le_max_right ..))

private def floorFactor (s : V → ℚ≥0) (a b : V) (r : ℚ≥0) : ℚ≥0 :=
  min (1 / s a) (r / s b)

/-- Specification of a positive common scale with two anchored values. -/
noncomputable def anchoredScale [DecidableEq V] (vertices : List V) (bounds : List (Bound V))
    (a b : V) (r : ℚ≥0) (v : V) : ℚ≥0 :=
  let c := closure vertices bounds
  let s := scale vertices bounds
  max (floorFactor s a b r * s v) (max (c a v) (r * c b v))

theorem anchoredScale_fits [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    {bounds : List (Bound V)} (hc : Consistent bounds) (a b : V) {r : ℚ≥0} (hr : 0 < r) :
    Fits bounds (anchoredScale vertices bounds a b r) := by
  let c := closure vertices bounds
  let s := scale vertices bounds
  let δ := floorFactor s a b r
  have hs : Fits bounds s := scale_fits vertices covers hc
  have hδ : 0 < δ := lt_min (div_pos zero_lt_one (hs.1 a)) (div_pos hr (hs.1 b))
  have ha : Respects bounds (c a) := closure_respects vertices covers hc a
  have hb : Respects bounds (c b) := closure_respects vertices covers hc b
  have hmax := respects_max ha (respects_smul hb r)
  have hfloor := respects_smul (s := s) hs.2 δ
  constructor
  · intro v
    change 0 < max (δ * s v) (max (c a v) (r * c b v))
    exact (mul_pos hδ (hs.1 v)).trans_le (le_max_left ..)
  · change Respects bounds (fun v => max (δ * s v) (max (c a v) (r * c b v)))
    exact respects_max hfloor hmax

theorem anchoredScale_anchors [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    {bounds : List (Bound V)} (hc : Consistent bounds) (a b : V) {r : ℚ≥0}
    (forward : closure vertices bounds a b ≤ r) (back : r * closure vertices bounds b a ≤ 1) :
    anchoredScale vertices bounds a b r a = 1 ∧ anchoredScale vertices bounds a b r b = r := by
  have hs := scale_fits vertices covers hc
  have ha : floorFactor (scale vertices bounds) a b r * scale vertices bounds a ≤ 1 :=
    (le_div_iff₀ (hs.1 a)).mp (min_le_left ..)
  have hb : floorFactor (scale vertices bounds) a b r * scale vertices bounds b ≤ r :=
    (le_div_iff₀ (hs.1 b)).mp (min_le_right ..)
  constructor
  · dsimp only [anchoredScale]
    rw [closure_diag hc vertices a, max_eq_left back, max_eq_right ha]
  · dsimp only [anchoredScale]
    rw [closure_diag hc vertices b, mul_one, max_eq_right forward, max_eq_right hb]

/-- All and only the attainable positive rational ratios. A forward path
bounds the ratio from below. A reverse path gives the reciprocal upper bound.
Absence in either direction contributes a vacuous inequality. -/
theorem ratio_attainable_iff [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    {bounds : List (Bound V)} (hc : Consistent bounds) (a b : V) {r : ℚ≥0} (hr : 0 < r) :
    (∃ s, Fits bounds s ∧ s b / s a = r) ↔
      closure vertices bounds a b ≤ r ∧ r * closure vertices bounds b a ≤ 1 := by
  constructor
  · rintro ⟨s, hs, h⟩
    rw [← h]
    constructor
    · apply (le_div_iff₀ (hs.1 a)).2
      rw [mul_comm]
      exact closure_scale_bound vertices hs a b
    · rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (hs.1 a)).2
      simpa using closure_scale_bound vertices hs b a
  · rintro ⟨f, b'⟩
    have ⟨ha, hb⟩ := anchoredScale_anchors vertices covers hc a b f b'
    exact ⟨_, anchoredScale_fits vertices covers hc a b hr, by rw [ha, hb, div_one]⟩

/-- When a direction has any path, its extremal bound is attained.
With paths in both directions this gives both endpoints of the closed interval.
With just one direction it gives the strictly positive endpoint imposed by that path. -/
theorem ratio_endpoints [DecidableEq V] (vertices : List V) (covers : ∀ v, v ∈ vertices)
    {bounds : List (Bound V)} (hc : Consistent bounds) (a b : V) :
    ((∃ q, Walk bounds a b q) → ∃ s, Fits bounds s ∧ s b / s a = closure vertices bounds a b) ∧
    ((∃ q, Walk bounds b a q) → ∃ s, Fits bounds s ∧ s b / s a = 1 / closure vertices bounds b a) := by
  have roundTrip : closure vertices bounds a b * closure vertices bounds b a ≤ 1 :=
    (closure_triangle hc vertices covers b a a).trans (closure_diag hc vertices a).le
  constructor
  · intro path
    have pos := (closure_positive_iff vertices covers hc a b).2 path
    exact (ratio_attainable_iff vertices covers hc a b pos).2 ⟨le_rfl, roundTrip⟩
  · intro path
    have pos := (closure_positive_iff vertices covers hc b a).2 path
    apply (ratio_attainable_iff vertices covers hc a b (div_pos zero_lt_one pos)).2
    exact ⟨(le_div_iff₀ pos).2 roundTrip, (div_mul_cancel₀ 1 (ne_of_gt pos)).le⟩

/-- A two-sided ratio interval supplies two oppositely directed lower bounds. -/
theorem interval_edges_iff {x y lo hi : ℚ≥0} (hx : 0 < x) (hhi : 0 < hi) :
    (x * lo ≤ y ∧ y * (1 / hi) ≤ x) ↔ lo ≤ y / x ∧ y / x ≤ hi := by
  have h : y * (1 / hi) = y / hi := by simp [div_eq_mul_inv]
  rw [h, le_div_iff₀ hx, div_le_iff₀ hhi, div_le_iff₀ hx, mul_comm x lo, mul_comm hi x]

private def ordinaryVector {n : Nat} (t : Table n) : Vector ℚ≥0 n :=
  let vertices := List.finRange n
  Vector.ofFn fun v => vertices.foldl (fun sum i => sum + readTable t i v) 0

private theorem fold_total (m : Matrix V) (v : V) (vertices : List V) (x : ℚ≥0) :
    vertices.foldl (fun sum i => sum + m i v) x = x + total m vertices v := by
  induction vertices generalizing x with
  | nil => simp [total]
  | cons k ks ih => rw [List.foldl_cons, ih, total, add_assoc]

private theorem ordinaryVector_exact {n : Nat} (t : Table n) :
    (fun v : Fin n => (ordinaryVector t)[v.val]) = total (readTable t) (List.finRange n) := by
  funext v
  simp [ordinaryVector, fold_total]

/-- One successful finite check supplies the reusable path table and ordinary scale.
Proof fields tie both arrays to their mathematical specifications. -/
structure Prepared {n : Nat} (bounds : List (Bound (Fin n))) where
  private mk ::
  table : Table n
  scale : Vector ℚ≥0 n
  consistent : Consistent bounds
  table_exact : (fun i j : Fin n => table[i.val][j.val]) = closure (List.finRange n) bounds
  scale_exact : (fun v : Fin n => scale[v.val]) = ExchangeScale.scale (List.finRange n) bounds

/-- Check once, then materialize the column totals once for ordinary and anchored queries. -/
def prepare {n : Nat} (bounds : List (Bound (Fin n))) : Option (Prepared bounds) :=
  match h : checkedTable bounds with
  | none => none
  | some t =>
    let facts := checkedTable_of_some h
    some ⟨t, ordinaryVector t, facts.1, facts.2, by
      rw [ordinaryVector_exact, facts.2]
      rfl⟩

theorem prepare_isSome_iff {n : Nat} (bounds : List (Bound (Fin n))) :
    (prepare bounds).isSome = true ↔ Consistent bounds := by
  rw [← check_iff bounds]
  unfold prepare check
  split <;> simp_all

theorem Prepared.scale_fits {n : Nat} {bounds : List (Bound (Fin n))} (p : Prepared bounds) :
    Fits bounds (fun v => p.scale[v.val]) := by
  rw [p.scale_exact]
  exact ExchangeScale.scale_fits _ List.mem_finRange p.consistent

private def anchorVector {n : Nat} {bounds : List (Bound (Fin n))} (p : Prepared bounds)
    (a b : Fin n) (r : ℚ≥0) : Vector ℚ≥0 n :=
  let floor := min (1 / p.scale[a.val]) (r / p.scale[b.val])
  Vector.ofFn fun v => max (floor * p.scale[v.val]) (max (p.table[a.val][v.val]) (r * p.table[b.val][v.val]))

private abbrev Admitted {n : Nat} {bounds : List (Bound (Fin n))} (p : Prepared bounds)
    (a b : Fin n) (r : ℚ≥0) : Prop :=
  0 < r ∧ p.table[a.val][b.val] ≤ r ∧ r * p.table[b.val][a.val] ≤ 1

/-- Query a checked network. An admissible ratio costs one pass over the stored table rows and scale. -/
def Prepared.anchoredScale {n : Nat} {bounds : List (Bound (Fin n))} (p : Prepared bounds)
    (a b : Fin n) (r : ℚ≥0) : Option (Vector ℚ≥0 n) :=
  if Admitted p a b r then some (anchorVector p a b r) else none

private theorem anchorVector_exact {n : Nat} {bounds : List (Bound (Fin n))} (p : Prepared bounds)
    (a b : Fin n) (r : ℚ≥0) :
    (fun v : Fin n => (anchorVector p a b r)[v.val]) =
      anchoredScale (List.finRange n) bounds a b r := by
  funext v
  simp only [anchorVector, Vector.getElem_ofFn, anchoredScale, floorFactor]
  have sv (i : Fin n) := congrFun p.scale_exact i
  have tv (i j : Fin n) := congrFun (congrFun p.table_exact i) j
  simp only [sv, tv]

private theorem admitted_spec {n : Nat} {bounds : List (Bound (Fin n))} (p : Prepared bounds)
    (a b : Fin n) (r : ℚ≥0) :
    Admitted p a b r ↔ 0 < r ∧ closure (List.finRange n) bounds a b ≤ r ∧
      r * closure (List.finRange n) bounds b a ≤ 1 := by
  have tv (i j : Fin n) := congrFun (congrFun p.table_exact i) j
  simp only [Admitted, tv]

theorem Prepared.anchoredScale_exact {n : Nat} {bounds : List (Bound (Fin n))} (p : Prepared bounds)
    {a b : Fin n} {r : ℚ≥0} {s : Vector ℚ≥0 n} (returned : p.anchoredScale a b r = some s) :
    (fun v : Fin n => s[v.val]) = ExchangeScale.anchoredScale (List.finRange n) bounds a b r := by
  unfold Prepared.anchoredScale at returned
  split at returned
  · cases returned
    exact anchorVector_exact ..
  · contradiction

theorem Prepared.anchoredScale_sound {n : Nat} {bounds : List (Bound (Fin n))} (p : Prepared bounds)
    {a b : Fin n} {r : ℚ≥0} {s : Vector ℚ≥0 n} (returned : p.anchoredScale a b r = some s) :
    Fits bounds (fun v => s[v.val]) ∧ s[a.val] = 1 ∧ s[b.val] = r := by
  have exactScale := p.anchoredScale_exact returned
  unfold Prepared.anchoredScale at returned
  split at returned
  · rename_i admitted
    have ⟨positive, lo, hi⟩ := (admitted_spec ..).1 admitted
    have anchors := anchoredScale_anchors _ List.mem_finRange p.consistent a b lo hi
    exact ⟨exactScale ▸ anchoredScale_fits _ List.mem_finRange p.consistent a b positive,
      (congrFun exactScale a).trans anchors.1, (congrFun exactScale b).trans anchors.2⟩
  · contradiction

/-- The vector constructor accepts every ratio realized by any positive scale, including interval endpoints. -/
theorem Prepared.anchoredScale_isSome_iff {n : Nat} {bounds : List (Bound (Fin n))} (p : Prepared bounds)
    (a b : Fin n) (r : ℚ≥0) :
    (p.anchoredScale a b r).isSome = true ↔ ∃ s, Fits bounds s ∧ s b / s a = r := by
  have accepted : (p.anchoredScale a b r).isSome = true ↔ Admitted p a b r := by
    unfold Prepared.anchoredScale
    split
    · rename_i allowed
      exact iff_of_true rfl allowed
    · rename_i denied
      exact iff_of_false Bool.false_ne_true denied
  rw [accepted, admitted_spec]
  constructor
  · rintro ⟨pos, rest⟩
    exact (ratio_attainable_iff _ List.mem_finRange p.consistent a b pos).2 rest
  · intro witness
    obtain ⟨s, hs, ratio⟩ := witness
    have pos : 0 < r := ratio ▸ div_pos (hs.1 b) (hs.1 a)
    exact ⟨pos, (ratio_attainable_iff _ List.mem_finRange p.consistent a b pos).1 ⟨s, hs, ratio⟩⟩

section Fixtures

private abbrev a : Fin 3 := 0
private abbrev b : Fin 3 := 1
private abbrev c : Fin 3 := 2

private def quote {n : Nat} (u v : Fin n) (q : ℚ≥0) (h : 0 < q := by decide +kernel) : Bound (Fin n) :=
  ⟨u, v, q, h⟩

/-- Parallel bounds select their maximum. Missing directions and an isolated vertex contribute zero. -/
example :
    let qs := [quote a b (3/2), quote a b 2, quote a a 1]
    (prepare qs).any (fun p => decide (p.table[a.val][b.val] = 2 ∧ p.table[b.val][a.val] = 0 ∧
      p.table[a.val][c.val] = 0 ∧ p.table[c.val][a.val] = 0)) = true := by decide +kernel

/-- Each pair separately fits. Together the three pairs have a closed walk of product 6/5. -/
example :
    let ab := [quote a b 2, quote b a (1/2)]
    let bc := [quote b c 3, quote c b (1/3)]
    let ac := [quote a c 5, quote c a (1/5)]
    check ab = true ∧ check bc = true ∧ check ac = true ∧
      check (ab ++ bc ++ ac) = false ∧ check [quote a a (4/3)] = false := by decide +kernel

/-- Reuse one checked table for both attainable endpoints and for two rejected ratios. -/
example :
    let qs := [quote a b 2, quote b a (1/3), quote a c 5, quote c a (1/5)]
    (do
      let p ← prepare qs
      let low ← p.anchoredScale b c (5/3)
      let high ← p.anchoredScale b c (5/2)
      pure (decide (p.table[b.val][c.val] = 5/3 ∧ p.table[c.val][b.val] = 2/5 ∧
        low[b.val] = 1 ∧ low[c.val] = 5/3 ∧ high[b.val] = 1 ∧ high[c.val] = 5/2 ∧
        (p.anchoredScale b c 1).isNone ∧ (p.anchoredScale b c 3).isNone))) = some true := by decide +kernel

/-- The second vertex is part of the input type even if it appears only in its own bound. -/
example :
    let qs := [quote (1 : Fin 2) 1 2]
    check qs = false ∧ (prepare qs).isNone = true := by decide +kernel

example : check (n := 0) [] = true ∧ (prepare (n := 0) []).isSome = true := by decide +kernel

private def widePath : List (Bound (Fin 16)) := [quote 0 7 2, quote 7 15 3]

#guard check (widePath ++ [quote 15 0 (1/6)])
#guard !check (widePath ++ [quote 15 0 (1/5)])

/-- The lower endpoint of the one-way path gives 1, 2 and 6 at its three vertices.
The isolated vertex receives a positive scale. A request below six and zero are rejected. -/
private def wideEndpoint : Option Bool := do
  let p ← prepare widePath
  let s ← p.anchoredScale 0 15 6
  pure (decide (p.table[0][15] = 6 ∧ p.table[15][0] = 0 ∧
    p.scale[0] = 1 ∧ p.scale[7] = 3 ∧ p.scale[15] = 10 ∧
    s[0] = 1 ∧ s[7] = 2 ∧ s[15] = 6 ∧ s[1] = 3/5 ∧
    (p.anchoredScale 0 15 5).isNone ∧ (p.anchoredScale 0 15 0).isNone))

#guard wideEndpoint = some true

end Fixtures

set_option pp.width 160 in
/-- info: 'Ethos.Verification.ExchangeScale.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepare

set_option pp.width 160 in
/-- info: 'Ethos.Verification.ExchangeScale.prepare_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepare_isSome_iff

set_option pp.width 160 in
/-- info: 'Ethos.Verification.ExchangeScale.Prepared.scale_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Prepared.scale_fits

set_option pp.width 160 in
/-- info: 'Ethos.Verification.ExchangeScale.Prepared.anchoredScale_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Prepared.anchoredScale_exact

set_option pp.width 160 in
/-- info: 'Ethos.Verification.ExchangeScale.Prepared.anchoredScale_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Prepared.anchoredScale_sound

set_option pp.width 160 in
/-- info: 'Ethos.Verification.ExchangeScale.Prepared.anchoredScale_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Prepared.anchoredScale_isSome_iff

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeScale.exists_scale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_scale_iff

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeScale.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_iff

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeScale.strongest_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strongest_path

set_option pp.width 140 in
/-- info: 'Ethos.Verification.ExchangeScale.ratio_attainable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ratio_attainable_iff

end Ethos.Verification.ExchangeScale
