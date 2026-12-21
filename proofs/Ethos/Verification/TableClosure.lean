import Aeneas

open Aeneas Aeneas.Std

/-!
# The shared table closure

A record lane's admitted set is a table of 64 booleans, one per slot, and its
admission rule is one round `F : Table → Table`. When `F` is monotone for the
cellwise order `Le`, sixty-four rounds from the empty table reach the least
fixed point. These laws are proved here once, for every monotone round; a
lane proves only that its own round is monotone.

* the order: `Le_refl`, `Le_trans`, `le_empty`;
* the ascending chain: `chain_up`, `chain_le`, and `chain_stable` (two equal
  consecutive iterates fix every later one);
* the closure: `iter_fixpoint` (the 64th iterate is fixed, since each strict
  step adds a true cell and there are 64), `iter_least` (every iterate lies
  below each pre-fixpoint), `iter_monotone` (a pointwise larger round iterates
  larger);
* `iterG_iter`: the early-stopping iteration the extracted loops run equals
  plain iteration;
* the warm start (RQ37 §3.5): `Le_antisymm`, `iter_mono_from`, and `iter_warm`
  with `iterG_warm` (sixty-four rounds from any table below the least fixed
  point reach it);
* restriction (the iteration half of RQ37's L1): `iter_restrict`, two rounds
  that read a set `B` only through `B` agree on `B` at every iterate.
-/

namespace Ethos.Verification.TableClosure

instance (α : Type) (n : Usize) [DecidableEq α] : DecidableEq (Array α n) :=
  inferInstanceAs (DecidableEq { l : List α // l.length = n.val })

/-! ## Arrays as functions on 0..64 -/

def cell {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (k : Nat) : α :=
  a.val.getD k default

def tab {α : Type} (f : Nat → α) : Array α 64#usize := ⟨(List.range 64).map f, by simp⟩

theorem len {α : Type} {n : Usize} (a : Array α n) : a.val.length = n.val := a.property

theorem len64 {α : Type} (a : Array α 64#usize) : a.val.length = 64 := by
  rw [len]; rfl

theorem cell_tab {α : Type} [Inhabited α] (f : Nat → α) {k : Nat} (h : k < 64) :
    cell (tab f) k = f k := by
  simp [cell, tab, List.getD_eq_getElem?_getD, h]

theorem array_ext {α : Type} [Inhabited α] {n : Usize} {a b : Array α n}
    (h : ∀ k < n.val, cell a k = cell b k) : a = b := by
  apply Subtype.ext
  apply List.ext_getElem (by rw [len, len])
  intro k h1 h2
  have e := h k (by rw [len] at h1; exact h1)
  simpa [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] using e

theorem tab_cell {α : Type} [Inhabited α] (a : Array α 64#usize) : tab (cell a) = a :=
  array_ext (fun k h => cell_tab _ (by simpa using h))

theorem tab_ext {α : Type} {f g : Nat → α} (h : ∀ k < 64, f k = g k) : tab f = tab g := by
  apply Subtype.ext
  simp only [tab]
  apply List.map_congr_left
  intro k hk
  exact h k (by simpa using hk)

theorem tab_eq_iff {α : Type} [Inhabited α] {f g : Nat → α} :
    tab f = tab g ↔ ∀ k < 64, f k = g k := by
  constructor
  · intro e k h; rw [← cell_tab f h, ← cell_tab g h, e]
  · exact tab_ext

theorem repeat_tab {α : Type} (x : α) : Array.repeat 64#usize x = tab (fun _ => x) := by
  apply Subtype.ext; simp [tab]

/-! ## Tables and their order -/

/-- A set of slots: cell `k` is true when slot `k` is in. -/
abbrev Table := Array Bool 64#usize

theorem table_eq_iff (l r : Table) : l = r ↔ ∀ k < 64, cell l k = cell r k :=
  ⟨fun e k _ => by rw [e], fun h => array_ext (fun k hk => h k (by simpa using hk))⟩

def emptyTable : Table := tab (fun _ => false)

theorem repeat_false : Array.repeat 64#usize false = emptyTable := repeat_tab false

/-- Inclusion: every slot in `t` is in `t'`. -/
def Le (t t' : Table) : Prop := ∀ k < 64, cell t k = true → cell t' k = true

theorem Le_refl (t : Table) : Le t t := fun _ _ c => c

theorem Le_trans {t u v : Table} (h1 : Le t u) (h2 : Le u v) : Le t v :=
  fun k hk c => h2 k hk (h1 k hk c)

theorem le_empty (t : Table) : Le emptyTable t := by
  intro k hk c; simp [emptyTable, cell_tab _ hk] at c

/-- A round that preserves inclusion. -/
def Monotone (F : Table → Table) : Prop := ∀ t t', Le t t' → Le (F t) (F t')

/-- The number of slots in a table. -/
def count (t : Table) : Nat := (List.range 64).countP (fun k => cell t k)

private theorem countP_lt {l : List Nat} {f g : Nat → Bool} (le : ∀ x ∈ l, f x = true → g x = true)
    (w : ∃ x ∈ l, g x = true ∧ f x = false) : l.countP f < l.countP g := by
  induction l with
  | nil => obtain ⟨_, m, _⟩ := w; cases m
  | cons y ys ih =>
    simp only [List.countP_cons]
    have base := List.countP_mono_left (fun x m => le x (List.mem_cons_of_mem _ m))
    obtain ⟨x, m, gx, fx⟩ := w
    rcases List.mem_cons.mp m with rfl | m
    · simp [gx, fx]; omega
    · have := ih (fun x m => le x (List.mem_cons_of_mem _ m)) ⟨x, m, gx, fx⟩
      have hy : f y = true → g y = true := le y (by simp)
      cases e : f y <;> cases e' : g y <;> simp_all

/-- A strict inclusion adds a slot. -/
theorem count_lt {t t' : Table} (le : Le t t') (ne : t ≠ t') : count t < count t' := by
  apply countP_lt
  · intro x m c; exact le x (List.mem_range.mp m) c
  · by_contra n
    apply ne
    apply (table_eq_iff t t').mpr
    intro k hk
    cases e : cell t k
    · cases e' : cell t' k
      · rfl
      · exact absurd ⟨k, List.mem_range.mpr hk, e', e⟩ n
    · exact (le k hk e).symm

theorem count_le (t : Table) : count t ≤ 64 := by
  have := List.countP_le_length (p := fun k => cell t k) (l := List.range 64)
  simpa [count] using this

/-! ## The ascending chain from the empty table -/

theorem chain_up (F : Table → Table) (mono : Monotone F) :
    ∀ n, Le (F^[n] emptyTable) (F^[n + 1] emptyTable) := by
  intro n
  induction n with
  | zero => exact le_empty _
  | succ n ih =>
    have e1 : F^[n + 1] emptyTable = F (F^[n] emptyTable) := Function.iterate_succ_apply' _ _ _
    have e2 : F^[n + 1 + 1] emptyTable = F (F^[n + 1] emptyTable) :=
      Function.iterate_succ_apply' _ _ _
    rw [e2, e1]
    rw [e1] at ih
    exact mono _ _ ih

theorem chain_le (F : Table → Table) (mono : Monotone F) {m n : Nat} (h : m ≤ n) :
    Le (F^[m] emptyTable) (F^[n] emptyTable) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Le_refl _
  | succ d ih => exact Le_trans (ih (by omega)) (chain_up F mono (m + d))

/-- Once two consecutive iterates agree, every later one does. -/
theorem chain_stable (F : Table → Table) (n : Nat)
    (h : F^[n + 1] emptyTable = F^[n] emptyTable) :
    ∀ m, F^[n + m] emptyTable = F^[n] emptyTable := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega, Function.iterate_succ_apply', ih,
      ← Function.iterate_succ_apply' F n, h]

/-! ## The least fixed point -/

/-- Sixty-four rounds of a monotone round reach a fixed point: until the chain
    stalls each round adds a slot, and a table holds at most 64. -/
theorem iter_fixpoint (F : Table → Table) (mono : Monotone F) :
    F (F^[64] emptyTable) = F^[64] emptyTable := by
  by_cases stuck : ∃ n, n ≤ 64 ∧ F^[n + 1] emptyTable = F^[n] emptyTable
  · obtain ⟨n, hn, e⟩ := stuck
    have a := chain_stable F n e (64 - n)
    have b := chain_stable F n e (64 - n + 1)
    rw [show n + (64 - n) = 64 by omega] at a
    rw [show n + (64 - n + 1) = 64 + 1 by omega, Function.iterate_succ_apply'] at b
    rw [b, a]
  · exfalso
    have grow : ∀ n, n ≤ 65 → n ≤ count (F^[n] emptyTable) := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have ne : F^[n] emptyTable ≠ F^[n + 1] emptyTable :=
          fun e => stuck ⟨n, by omega, e.symm⟩
        have := count_lt (chain_up F mono n) ne
        have := ih (by omega)
        omega
    have := grow 65 (by omega)
    have := count_le (F^[65] emptyTable)
    omega

/-- Every iterate lies below each table the round does not enlarge. -/
theorem iter_least (F : Table → Table) (mono : Monotone F) (u : Table) (pre : Le (F u) u) :
    ∀ n, Le (F^[n] emptyTable) u := by
  intro n
  induction n with
  | zero => exact le_empty u
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Le_trans (mono _ _ ih) pre

/-- A round that sends included tables to included tables under a second round
    iterates below it. -/
theorem iter_monotone (F G : Table → Table) (h : ∀ t t', Le t t' → Le (F t) (G t')) :
    ∀ n, Le (F^[n] emptyTable) (G^[n] emptyTable) := by
  intro n
  induction n with
  | zero => exact Le_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

/-! ## The extracted early-stopping iteration -/

/-- The iteration the extracted fuel loops run: stop at the first fixed point. -/
def iterG (F : Table → Table) (t : Table) : Nat → Table
  | 0 => t
  | n + 1 => if F t = t then t else iterG F (F t) n

theorem iterG_iter (F : Table → Table) : ∀ n t, iterG F t n = F^[n] t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    rw [iterG, Function.iterate_succ_apply]
    by_cases e : F t = t
    · rw [if_pos e, e, Function.iterate_fixed e]
    · rw [if_neg e, ih]

/-! ## Warm start and restriction (RQ37 §3.5) -/

theorem Le_antisymm {t t' : Table} (h1 : Le t t') (h2 : Le t' t) : t = t' := by
  apply (table_eq_iff t t').mpr
  intro k hk
  cases a : cell t k <;> cases b : cell t' k
  · rfl
  · have := h2 k hk b; rw [a] at this; cases this
  · have := h1 k hk a; rw [b] at this; cases this
  · rfl

/-- A monotone round iterates included tables to included tables, from any start. -/
theorem iter_mono_from (F : Table → Table) (mono : Monotone F) {t t' : Table} (h : Le t t') :
    ∀ n, Le (F^[n] t) (F^[n] t') := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact mono _ _ ih

/-- The warm start: sixty-four rounds of a monotone round from any table below its
    least fixed point reach that fixed point. No post-fixpoint premise is needed. -/
theorem iter_warm (F : Table → Table) (mono : Monotone F) (t : Table)
    (below : Le t (F^[64] emptyTable)) : F^[64] t = F^[64] emptyTable := by
  apply Le_antisymm
  · have := iter_mono_from F mono below 64
    rwa [Function.iterate_fixed (iter_fixpoint F mono)] at this
  · exact iter_mono_from F mono (le_empty t) 64

/-- The warm start over the extracted early-stopping iteration. -/
theorem iterG_warm (F : Table → Table) (mono : Monotone F) (t : Table)
    (below : Le t (iterG F emptyTable 64)) : iterG F t 64 = iterG F emptyTable 64 := by
  rw [iterG_iter] at below ⊢
  rw [iterG_iter]
  exact iter_warm F mono t below

/-- Restriction: when the value of `F` and of `G` on `B` reads its input only on
    `B`, every iterate of the two from the empty table agrees on `B`. -/
theorem iter_restrict (F G : Table → Table) (B : Nat → Prop)
    (reads : ∀ t t', (∀ k < 64, B k → cell t k = cell t' k) →
      ∀ k < 64, B k → cell (F t) k = cell (G t') k) :
    ∀ n, ∀ k < 64, B k → cell (F^[n] emptyTable) k = cell (G^[n] emptyTable) k := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact reads _ _ ih

/-! ## Axiom footprints -/

/-- info: 'Ethos.Verification.TableClosure.len' does not depend on any axioms -/
#guard_msgs in
#print axioms len
/-- info: 'Ethos.Verification.TableClosure.len64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms len64
/-- info: 'Ethos.Verification.TableClosure.cell_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cell_tab
/-- info: 'Ethos.Verification.TableClosure.array_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms array_ext
/-- info: 'Ethos.Verification.TableClosure.tab_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tab_cell
/-- info: 'Ethos.Verification.TableClosure.tab_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tab_ext
/-- info: 'Ethos.Verification.TableClosure.tab_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tab_eq_iff
/-- info: 'Ethos.Verification.TableClosure.repeat_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repeat_tab
/-- info: 'Ethos.Verification.TableClosure.table_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms table_eq_iff
/-- info: 'Ethos.Verification.TableClosure.repeat_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repeat_false
/-- info: 'Ethos.Verification.TableClosure.Le_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Le_refl
/-- info: 'Ethos.Verification.TableClosure.Le_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Le_trans
/-- info: 'Ethos.Verification.TableClosure.le_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_empty
/-- info: 'Ethos.Verification.TableClosure.count_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_lt
/-- info: 'Ethos.Verification.TableClosure.count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_le
/-- info: 'Ethos.Verification.TableClosure.chain_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain_up
/-- info: 'Ethos.Verification.TableClosure.chain_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain_le
/-- info: 'Ethos.Verification.TableClosure.chain_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain_stable
/-- info: 'Ethos.Verification.TableClosure.iter_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iter_fixpoint
/-- info: 'Ethos.Verification.TableClosure.iter_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iter_least
/-- info: 'Ethos.Verification.TableClosure.iter_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iter_monotone
/-- info: 'Ethos.Verification.TableClosure.iterG_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iterG_iter

/-- info: 'Ethos.Verification.TableClosure.Le_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Le_antisymm
/-- info: 'Ethos.Verification.TableClosure.iter_mono_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iter_mono_from
/-- info: 'Ethos.Verification.TableClosure.iter_warm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iter_warm
/-- info: 'Ethos.Verification.TableClosure.iterG_warm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iterG_warm
/-- info: 'Ethos.Verification.TableClosure.iter_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iter_restrict

end Ethos.Verification.TableClosure
