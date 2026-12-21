import Argument.Funs
import Ethos.Verification.TableClosure

open Aeneas Aeneas.Std Result

/-!
# Episode arguments and their grounded labeling (RQ34 §8.1, §9, §13)

The private `argument` test target keeps findings, arguments for the two
episode schemes (A `Nonadherence`, B `Abandonment`) and the weakness reading W
over A, with challenger arguments and typed attacks, in a 64-entry grow-only
docket keyed by seal. The stages are separate functions, each restated here
as a pure function and proved equal to its extracted body for every input:
validity (`roundP`, a Kleene closure over references), eligibility
(suspension, a second closure over the valid table), attack compilation with
propagation (`compileP`, through `dependsP`), the labeling (`charP`, Dung's
characteristic function iterated from the empty set), and the presentation
projection (`presentationP`) beside the raw contract (`rawPresentationP`).
The Attribution lane's `label` is not touched.

* Theorem V: `validity_monotone`, `validity_fixpoint`, `validity_least`,
  `no_bootstrap`;
* the labeling: `labeling_fixpoint`, `labeling_least`, `conflict_free`,
  `in_out_disjoint`, and Theorem G, `theorem_g`: over a fixed compiled graph
  the accepted set is the least complete extension, against Dung's
  definitions stated independently of the iteration;
* Theorem U: `fresh_undercutter_out`, with its boundary
  `fresh_undercutter_boundary`;
* Theorem D: `reminted_unchanged`, `duplicate_invariance`, and the
  independent-support witness `independent_support_witness`;
* Theorem R: `no_w_without_revision`;
* Theorem N: `live_warrant_nonmonotone`, lowered from the native test, with
  `live_warrant_trace`;
* the H1 witness `raw_ne_projection`, Theorem AB `a_and_b_coexist`, and the
  twenty-one report fixtures (`fixture_*`), each asserting the projected
  status of A, W and B that `results.json` gives, with the raw contrast on
  the defeater of a defeater.

* locality under graph growth (RQ37): L1 `restrict_in`, `restrict_out`,
  `restrict_induced`; L2 `outside_unchanged`; `relabel_eq`, the warm-started
  iteration from the old IN set outside `affected` equal to the from-scratch
  labeling, IN and OUT; `untouched_route_supported` (§7.4);
* the raw contract against the projection: `p1_supported`, `p1_contested`,
  `p2_undetermined`, `p2_disagree`, with coverage a fact (`raw_covers`,
  `compile_sources_eligible`, `raw_counts_compiled`, `status_disagree`);
* Q1 over two sealed slots: `q1_conservative`, `q1_readout`,
  `q1_presentation`, `q1_empty`; and six graph-level witnesses
  (`witness_*`);
* checked label proofs (RQ42, graph-relative): `certified_eq`; Theorem A,
  `certified_accepted` and `certified_rejected`; Theorem B,
  `certified_unresolved`; completeness over the closed-form `stageProofP`,
  `stage_certified` and `stage_exact`; the claim wrappers
  `certified_supported` and `certified_contested`; Theorem H,
  `certified_outside`; and the witnesses `report_proofs_accepted`,
  `lane_proofs_accepted`, `tampered_proofs_rejected`, `masked_edges_accepted`,
  `certified_defeater_of_defeater`, `defeater_of_defeater_claims`.

No number, weight, threshold or fourth status appears; burden is carried by
attacks and never changes the graph. A proof's `order` is proof order, never
strength, and no status reads a proof.
-/

namespace Ethos.Verification.Argument

open argument Ethos.Verification.TableClosure

deriving instance DecidableEq for argument.Scheme, argument.Requisite, argument.Form,
  argument.Thrust, argument.Burden, argument.Query, argument.Shown

deriving instance DecidableEq for argument.Finding, argument.Argument, argument.Attack,
  argument.Entry, argument.Docket

instance : Inhabited Entry := ⟨.Vacant⟩

/-! ## Arrays as functions on 0..64 -/

private theorem index_cast {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (x : U8)
    (h : x.val < n.val) : Array.index_usize a (UScalar.cast .Usize x) = ok (cell a x.val) := by
  have hl : x.val < a.val.length := by rw [len]; exact h
  simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl, cell,
    List.getD_eq_getElem?_getD]

private theorem index_lit {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize a i = ok (cell a i.val) := by
  have hl : i.val < a.val.length := by rw [len]; exact h
  simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl, cell,
    List.getD_eq_getElem?_getD]

private theorem update_cast {α : Type} [Inhabited α] (a : Array α 64#usize) (x : U8) (v : α)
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

private theorem u8_ge (a b : U8) : a >= b ↔ b.val ≤ a.val := by simp [GE.ge, UScalar.le_equiv]
private theorem u8_lt (a b : U8) : a < b ↔ a.val < b.val := by simp [UScalar.lt_equiv]
private theorem u8_le (a b : U8) : a <= b ↔ a.val ≤ b.val := by simp [UScalar.le_equiv]
private theorem u8_eq (a b : U8) : a = b ↔ a.val = b.val := UScalar.eq_equiv a b
private theorem u8_bound (a : U8) : a.val < 256 := by
  have := a.hBounds; simpa [UScalarTy.numBits] using this

private theorem u8_succ (x : U8) (h : x.val < 255) : ∃ y, x + 1#u8 = ok y ∧ y.val = x.val + 1 := by
  have sum := UScalar.add_equiv x 1#u8
  split at sum <;> simp_all
  omega

private theorem u8_pred (x : U8) (h : x.val ≠ 0) : ∃ y, x - 1#u8 = ok y ∧ y.val + 1 = x.val := by
  have difference := UScalar.sub_equiv x 1#u8
  split at difference <;> simp_all


/-! ## Loops over the 64 slots

Each extracted loop is recursion on a `U8` index. `map_loop` turns a
pointwise rewrite into its table, `search_loop` a search into `anyFrom`. -/

def anyFrom (i : Nat) (p : Nat → Bool) : Bool :=
  (List.range 64).any (fun k => decide (i ≤ k) && p k)

private theorem anyFrom_true {i : Nat} {p : Nat → Bool} :
    anyFrom i p = true ↔ ∃ k, i ≤ k ∧ k < 64 ∧ p k = true := by
  simp only [anyFrom, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, h, l, e⟩; exact ⟨k, l, h, e⟩
  · rintro ⟨k, l, h, e⟩; exact ⟨k, h, l, e⟩

private theorem anyFrom_step (i : Nat) (p : Nat → Bool) (h : i < 64) :
    anyFrom i p = (p i || anyFrom (i + 1) p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, anyFrom_true]
  constructor
  · rintro ⟨k, l, u, e⟩
    by_cases hk : k = i
    · subst hk; exact Or.inl e
    · exact Or.inr ⟨k, by omega, u, e⟩
  · rintro (e | ⟨k, l, u, e⟩)
    · exact ⟨i, Nat.le_refl _, h, e⟩
    · exact ⟨k, by omega, u, e⟩

private theorem anyFrom_stop (i : Nat) (p : Nat → Bool) (h : 64 ≤ i) : anyFrom i p = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨k, l, u, _⟩ := anyFrom_true.mp e
  omega

private theorem map_loop {α β : Type} [Inhabited α] (L : U8 → Array α 64#usize → Result β)
    (wrap : Array α 64#usize → β) (f : Nat → α → α)
    (stop : ∀ i out, 64 ≤ i.val → L i out = ok (wrap out))
    (step : ∀ (i : U8) out, i.val < 64 →
      L i out = (i + 1#u8) >>= fun j =>
        L j (tab (fun k => if k = i.val then f k (cell out k) else cell out k))) :
    ∀ n (i : U8) out, i.val + n = 64 →
      L i out = ok (wrap (tab (fun k => if k < i.val then cell out k else f k (cell out k)))) := by
  intro n
  induction n with
  | zero =>
    intro i out h
    rw [stop i out (by omega)]
    congr 2
    rw [← tab_cell out]
    apply tab_ext
    intro k hk
    rw [tab_cell, if_pos (by omega)]
  | succ n ih =>
    intro i out h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [step i out (by omega), hj, bind_tc_ok, ih j _ (by omega)]
    congr 2
    apply tab_ext
    intro k hk
    rw [cell_tab _ hk]
    by_cases e : k = i.val
    · subst e; simp [hv]
    · by_cases l : k < i.val
      · simp [e, l, show k < j.val by omega]
      · simp [e, l, show ¬ k < j.val by omega]

private theorem search_loop (L : U8 → Result Bool) (p : Nat → Bool) (found : Bool)
    (stop : ∀ i, 64 ≤ i.val → L i = ok (!found))
    (step : ∀ i, i.val < 64 → L i = if p i.val then ok found else (i + 1#u8) >>= L) :
    ∀ n (i : U8), i.val + n = 64 → L i = ok (if anyFrom i.val p then found else !found) := by
  intro n
  induction n with
  | zero =>
    intro i h
    rw [stop i (by omega), anyFrom_stop _ _ (by omega)]
    rfl
  | succ n ih =>
    intro i h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [step i (by omega), anyFrom_step _ _ (by omega)]
    cases e : p i.val
    · simp only [Bool.false_eq_true, if_false, hj, bind_tc_ok, ih j (by omega), hv, Bool.false_or]
    · simp only [if_true, Bool.true_or]

/-! ## Leaf functions -/


private theorem ite_ok (c : Prop) [Decidable c] (x : Bool) :
    (if c then ok x else ok false : Result Bool) = ok (decide c && x) := by
  by_cases h : c <;> simp [h]

private theorem v64 : (64#u8).val = 64 := by simp
private theorem v0 : (0#u8).val = 0 := by simp

private theorem not_ge_64 (i : U8) (h : i.val < 64) : ¬ (i >= 64#u8) := by
  rw [u8_ge, v64]; omega

private theorem ge_64 (i : U8) (h : 64 ≤ i.val) : i >= 64#u8 := by
  rw [u8_ge, v64]; omega

private theorem lt64 (i : U8) (h : i.val < 64) : i.val < (64#usize).val := by simpa using h

abbrev Graph := Array Table 64#usize

private theorem same_table_step (l r : Table) (i : U8) (h : i.val < 64) :
    same_table l r i =
      if (cell l i.val != cell r i.val) then ok false else (i + 1#u8) >>= same_table l r := by
  rw [same_table]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]

private theorem same_table_eq (l r : Table) : same_table l r 0#u8 = ok (decide (l = r)) := by
  have loop := search_loop (same_table l r) (fun k => cell l k != cell r k) false
    (fun i h => by rw [same_table, if_pos (ge_64 i h)]; rfl)
    (fun i h => same_table_step l r i h) 64 0#u8 (by rw [v0])
  rw [loop, v0, Result.ok.injEq]
  cases e : anyFrom 0 (fun k => cell l k != cell r k)
  · have : l = r := (table_eq_iff l r).mpr (fun k hk => by
      by_contra d
      have := (anyFrom_true (p := fun k => cell l k != cell r k)).mpr
        ⟨k, Nat.zero_le _, hk, by simp [d]⟩
      rw [e] at this; cases this)
    simp [this]
  · obtain ⟨k, _, hk, d⟩ := anyFrom_true.mp e
    have : ¬ l = r := fun q => by rw [q] at d; simp at d
    simp [this]

private theorem idx2 {α : Type} [Inhabited α] (a : Array α 2#usize) :
    Array.index_usize a 0#usize = ok (cell a 0) ∧ Array.index_usize a 1#usize = ok (cell a 1) :=
  ⟨index_lit a _ (by simp), index_lit a _ (by simp)⟩

private theorem idx4 {α : Type} [Inhabited α] (a : Array α 4#usize) :
    Array.index_usize a 0#usize = ok (cell a 0) ∧ Array.index_usize a 1#usize = ok (cell a 1) ∧
    Array.index_usize a 2#usize = ok (cell a 2) ∧ Array.index_usize a 3#usize = ok (cell a 3) :=
  ⟨index_lit a _ (by simp), index_lit a _ (by simp), index_lit a _ (by simp),
    index_lit a _ (by simp)⟩

private theorem idx8 {α : Type} [Inhabited α] (a : Array α 8#usize) :
    Array.index_usize a 0#usize = ok (cell a 0) ∧ Array.index_usize a 1#usize = ok (cell a 1) ∧
    Array.index_usize a 2#usize = ok (cell a 2) ∧ Array.index_usize a 3#usize = ok (cell a 3) ∧
    Array.index_usize a 4#usize = ok (cell a 4) ∧ Array.index_usize a 5#usize = ok (cell a 5) ∧
    Array.index_usize a 6#usize = ok (cell a 6) ∧ Array.index_usize a 7#usize = ok (cell a 7) :=
  ⟨index_lit a _ (by simp), index_lit a _ (by simp), index_lit a _ (by simp),
    index_lit a _ (by simp), index_lit a _ (by simp), index_lit a _ (by simp),
    index_lit a _ (by simp), index_lit a _ (by simp)⟩

private theorem lit1 : (1#u8).val = 1 := by simp
private theorem lit2 : (2#u8).val = 2 := by simp
private theorem lit3 : (3#u8).val = 3 := by simp
private theorem lit4 : (4#u8).val = 4 := by simp
private theorem lit5 : (5#u8).val = 5 := by simp
private theorem lit6 : (6#u8).val = 6 := by simp
private theorem lit7 : (7#u8).val = 7 := by simp

/-! ## The mint and the docket -/

def arityP : Scheme → U8
  | .Nonadherence => 7#u8
  | .Abandonment => 8#u8
  | .Weakness => 4#u8
  | .Excuse => 3#u8
  | .Objection => 1#u8

def subargumentsP : Scheme → U8
  | .Weakness => 1#u8
  | _ => 0#u8

def paddedP (v used position : U8) : Bool := decide (position < used) || decide (v = 255#u8)

def findingFormedP (f : Finding) : Bool :=
  decide (f.«seal» < 64#u8) && decide (f.rests_used <= 2#u8) &&
    paddedP (cell f.rests 0) f.rests_used 0#u8 && paddedP (cell f.rests 1) f.rests_used 1#u8

def premisesPaddedP (a : Argument) : Bool :=
  paddedP (cell a.premises 0) a.premises_used 0#u8 &&
    paddedP (cell a.premises 1) a.premises_used 1#u8 &&
    paddedP (cell a.premises 2) a.premises_used 2#u8 &&
    paddedP (cell a.premises 3) a.premises_used 3#u8 &&
    paddedP (cell a.premises 4) a.premises_used 4#u8 &&
    paddedP (cell a.premises 5) a.premises_used 5#u8 &&
    paddedP (cell a.premises 6) a.premises_used 6#u8 &&
    paddedP (cell a.premises 7) a.premises_used 7#u8

def supportPaddedP (a : Argument) : Bool :=
  paddedP (cell a.support 0) a.support_used 0#u8 &&
    paddedP (cell a.support 1) a.support_used 1#u8 &&
    paddedP (cell a.support 2) a.support_used 2#u8 &&
    paddedP (cell a.support 3) a.support_used 3#u8

def argumentFormedP (a : Argument) : Bool :=
  decide (a.«seal» < 64#u8) && decide (a.premises_used = arityP a.scheme) &&
    decide (a.support_used = subargumentsP a.scheme) && premisesPaddedP a && supportPaddedP a

def wellFormedP : Entry → Bool
  | .Vacant => false
  | .Finding f => findingFormedP f
  | .Argument a => argumentFormedP a
  | .Attack x => decide (x.«seal» < 64#u8) && decide (x.«from» < 64#u8) && decide (x.«to» < 64#u8)

def sealP : Entry → Option U8
  | .Vacant => none
  | .Finding f => some f.«seal»
  | .Argument a => some a.«seal»
  | .Attack x => some x.«seal»

def mergeEntryP (left right : Entry) : Entry :=
  match left with
  | .Vacant => right
  | _ => left

def insertP (d : Docket) (x : Entry) : Docket :=
  match sealP x with
  | none => d
  | some k =>
    if 64 ≤ k.val then d
    else ⟨tab (fun j => if j = k.val then mergeEntryP (cell d.entries k.val) x else cell d.entries j)⟩

private theorem arity_eq (s : Scheme) : arity s = ok (arityP s) := by cases s <;> rfl
private theorem subarguments_eq (s : Scheme) : subarguments s = ok (subargumentsP s) := by
  cases s <;> rfl

private theorem padded_eq (v used position : U8) :
    padded v used position = ok (paddedP v used position) := by
  unfold padded paddedP
  by_cases h : position < used <;> simp [h]

private theorem finding_formed_eq (f : Finding) : finding_formed f = ok (findingFormedP f) := by
  obtain ⟨e0, e1⟩ := idx2 f.rests
  simp only [finding_formed, findingFormedP, e0, e1, padded_eq, bind_tc_ok, ite_ok,
    Bool.decide_eq_true, Bool.and_assoc]

private theorem premises_padded_eq (a : Argument) : premises_padded a = ok (premisesPaddedP a) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := idx8 a.premises
  simp only [premises_padded, premisesPaddedP, e0, e1, e2, e3, e4, e5, e6, e7, padded_eq,
    bind_tc_ok, ite_ok, Bool.decide_eq_true, Bool.and_assoc]

private theorem support_padded_eq (a : Argument) : support_padded a = ok (supportPaddedP a) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 a.support
  simp only [support_padded, supportPaddedP, e0, e1, e2, e3, padded_eq, bind_tc_ok, ite_ok,
    Bool.decide_eq_true, Bool.and_assoc]

private theorem argument_formed_eq (a : Argument) : argument_formed a = ok (argumentFormedP a) := by
  simp only [argument_formed, argumentFormedP, arity_eq, subarguments_eq, premises_padded_eq,
    support_padded_eq, bind_tc_ok, ite_ok, Bool.decide_eq_true, Bool.and_assoc]

private theorem well_formed_eq (e : Entry) : well_formed e = ok (wellFormedP e) := by
  cases e with
  | Vacant => rfl
  | Finding f => exact finding_formed_eq f
  | Argument a => exact argument_formed_eq a
  | Attack x =>
    simp only [well_formed, wellFormedP]
    by_cases h1 : x.«seal» < 64#u8 <;> by_cases h2 : x.«from» < 64#u8 <;> simp [h1, h2]

/-- The mint admits exactly the well-formed entries, unchanged. -/
theorem mint_eq (e : Entry) :
    minting.mint e = ok (if wellFormedP e then some e else none) := by
  simp only [minting.mint, well_formed_eq, bind_tc_ok]
  cases wellFormedP e <;> rfl

private theorem seal_of_eq (e : Entry) : seal_of e = ok (sealP e) := by cases e <;> rfl
private theorem merge_entry_eq (x y : Entry) : merge_entry x y = ok (mergeEntryP x y) := by
  cases x <;> rfl

theorem insert_eq (d : Docket) (x : minting.Minted) :
    argument.insert d x = ok (insertP d x) := by
  unfold argument.insert insertP
  simp only [minting.entry, bind_tc_ok, seal_of_eq]
  cases sealP x with
  | none => rfl
  | some k =>
    simp only
    by_cases h : 64 ≤ k.val
    · simp [ge_64 k h, h]
    · have hk : k.val < 64 := by omega
      simp only [not_ge_64 k hk, if_false, h, lift, bind_tc_ok, index_cast _ _ (lt64 k hk),
        merge_entry_eq, update_cast _ _ _ hk]

private theorem docket_ext {a b : Docket} (h : ∀ j < 64, cell a.entries j = cell b.entries j) :
    a = b := by
  cases a; cases b; congr 1; exact array_ext (fun j hj => h j (by simpa using hj))

private theorem insert_cell (d : Docket) (x : Entry) (j : Nat) (hj : j < 64) :
    cell (insertP d x).entries j =
      match sealP x with
      | some k => if k.val = j then mergeEntryP (cell d.entries j) x else cell d.entries j
      | none => cell d.entries j := by
  unfold insertP
  cases sealP x with
  | none => rfl
  | some k =>
    simp only
    by_cases h : 64 ≤ k.val
    · simp only [h, if_true]; rw [if_neg (by omega)]
    · simp only [h, if_false, cell_tab _ hj]
      by_cases e : k.val = j
      · subst e; simp
      · simp [e, Ne.symm e]

private theorem merge_entry_idem (x y : Entry) : mergeEntryP (mergeEntryP x y) y = mergeEntryP x y := by
  cases x <;> cases y <;> rfl

theorem insertP_idem (d : Docket) (x : Entry) : insertP (insertP d x) x = insertP d x := by
  apply docket_ext
  intro j hj
  rw [insert_cell _ _ _ hj, insert_cell _ _ _ hj]
  cases sealP x with
  | none => rfl
  | some k =>
    simp only
    split
    · rename_i e; subst e; rw [merge_entry_idem]
    · rfl

/-! ## Fuel loops and Kleene iteration

`fuel_loop` turns each extracted `*_iterate` into the shared early-stopping
iteration `iterG`; the closure laws over it (`iterG_iter`, `iter_fixpoint`,
`iter_least`, `iter_monotone`) come from `TableClosure`. -/

private theorem fuel_loop (L : Table → U8 → Result Table) (F : Table → Table)
    (step : ∀ t fuel, L t fuel = if fuel = 0#u8 then ok t else
      if F t = t then ok t else (fuel - 1#u8) >>= L (F t)) :
    ∀ n (fuel : U8) t, fuel.val = n → L t fuel = ok (iterG F t n) := by
  intro n
  induction n with
  | zero =>
    intro fuel t h
    have : fuel = 0#u8 := by rw [u8_eq, v0]; exact h
    rw [step, if_pos this]; rfl
  | succ n ih =>
    intro fuel t h
    have hn : ¬ fuel = 0#u8 := by rw [u8_eq, v0]; omega
    obtain ⟨j, hj, hv⟩ := u8_pred fuel (by omega)
    rw [step, if_neg hn, iterG]
    by_cases e : F t = t
    · simp [e]
    · simp only [e, if_false, hj, bind_tc_ok]
      exact ih j _ (by omega)

/-! ## Validity: the least dependency closure (Theorem V)

A record is valid when it sits at its own seal and every reference it uses is
valid; an argument's premises are discharged only by valid findings of the
same episode and requisite whose form is `Found`. Neither attack nor
suspension is read here. -/

def readyP (t : Table) (sl : U8) : Bool := decide (sl.val < 64) && cell t sl.val

def foundP : Form → Bool
  | .Found => true
  | _ => false

def dischargesP (d : Docket) (t : Table) (sl : U8) (r : Requisite) (e : U8) : Bool :=
  readyP t sl &&
    match cell d.entries sl.val with
    | .Finding f => decide (f.episode = e) && decide (f.requisite = r) && foundP f.form
    | _ => false

def holdsP (d : Docket) (t : Table) (a : Argument) (position : Nat) (r : Requisite) : Bool :=
  dischargesP d t (cell a.premises position) r a.episode

def upholdsP (d : Docket) (t : Table) (sl : U8) (e : U8) : Bool :=
  readyP t sl &&
    match cell d.entries sl.val with
    | .Argument b => decide (b.scheme = .Nonadherence) && decide (b.episode = e)
    | _ => false

/-- Each scheme's premises in their fixed order (§10, §11). -/
def requisitesP : Scheme → List (Nat × Requisite)
  | .Nonadherence => [(0, .Identity), (1, .Formation), (2, .Deliberation), (3, .ScopeMatch),
      (4, .Priority), (5, .Opportunity), (6, .Deviation)]
  | .Abandonment => [(0, .Identity), (1, .Formation), (2, .Priority), (3, .Deviation),
      (4, .Availability), (5, .Bearing), (6, .Unfitness), (7, .Linkage)]
  | .Weakness => [(0, .Fitting), (1, .Applicable), (2, .Passion), (3, .Discharge)]
  | .Excuse => [(0, .Challenge), (1, .Resistance), (2, .Pardon)]
  | .Objection => [(0, .Grounds)]

def schemeHoldsP (d : Docket) (t : Table) (a : Argument) : Bool :=
  (requisitesP a.scheme).all (fun p => holdsP d t a p.1 p.2) &&
    (if a.scheme = .Weakness then upholdsP d t (cell a.support 0) a.episode else true)

def citesP (t : Table) (sl used position : U8) : Bool :=
  decide (used <= position) || readyP t sl

def admissibleP (d : Docket) (x : Entry) (index : Nat) (t : Table) : Bool :=
  match x with
  | .Vacant => false
  | .Finding f =>
    decide (f.«seal».val = index) && decide (f.rests_used <= 2#u8) &&
      citesP t (cell f.rests 0) f.rests_used 0#u8 && citesP t (cell f.rests 1) f.rests_used 1#u8
  | .Argument a =>
    decide (a.«seal».val = index) && decide (a.premises_used = arityP a.scheme) &&
      decide (a.support_used = subargumentsP a.scheme) && schemeHoldsP d t a
  | .Attack x => decide (x.«seal».val = index)

def roundP (d : Docket) (t : Table) : Table := tab (fun k => admissibleP d (cell d.entries k) k t)

private theorem ready_eq (t : Table) (sl : U8) : ready t sl = ok (readyP t sl) := by
  unfold ready readyP
  by_cases h : sl.val < 64
  · have hl : sl < 64#u8 := by rw [u8_lt, v64]; exact h
    simp [hl, h, lift, index_cast _ _ (lt64 sl h)]
  · have hl : ¬ sl < 64#u8 := by rw [u8_lt, v64]; exact h
    simp [hl, h]

private theorem ready_lt {t : Table} {c : U8} (h : readyP t c = true) : c.val < 64 := by
  simp only [readyP, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

private theorem same_requisite_eq (l r : Requisite) : same_requisite l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

private theorem same_scheme_eq (l r : Scheme) : same_scheme l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

private theorem found_eq (f : Form) : found f = ok (foundP f) := by cases f <;> rfl

private theorem discharges_eq (d : Docket) (t : Table) (sl : U8) (r : Requisite) (e : U8) :
    discharges d t sl r e = ok (dischargesP d t sl r e) := by
  unfold discharges dischargesP
  simp only [ready_eq, bind_tc_ok]
  cases h : readyP t sl
  · simp
  · simp only [if_true, lift, bind_tc_ok, index_cast _ _ (lt64 sl (ready_lt h)), Bool.true_and]
    cases cell d.entries sl.val <;>
      simp [same_requisite_eq, found_eq, ite_ok, Bool.and_assoc]

private theorem holds_eq (d : Docket) (t : Table) (a : Argument) (p : U8) (r : Requisite)
    (h : p.val < 8) : holds d t a p r = ok (holdsP d t a p.val r) := by
  unfold holds holdsP
  simp only [lift, bind_tc_ok, index_cast a.premises p (by simpa using h), discharges_eq]

private theorem upholds_eq (d : Docket) (t : Table) (sl e : U8) :
    upholds d t sl e = ok (upholdsP d t sl e) := by
  unfold upholds upholdsP
  simp only [ready_eq, bind_tc_ok]
  cases h : readyP t sl
  · simp
  · simp only [if_true, lift, bind_tc_ok, index_cast _ _ (lt64 sl (ready_lt h)), Bool.true_and]
    cases cell d.entries sl.val with
    | Argument b =>
      obtain ⟨_, _, sc, _, _, _, _, _⟩ := b
      cases sc <;> simp
    | _ => rfl

private theorem scheme_holds_eq (d : Docket) (t : Table) (a : Argument) :
    scheme_holds d t a = ok (schemeHoldsP d t a) := by
  obtain ⟨s0, _, _, _⟩ := idx4 a.support
  unfold scheme_holds schemeHoldsP
  cases hs : a.scheme <;>
    simp only [nonadherence_holds, abandonment_holds, weakness_holds, excuse_holds,
      requisitesP, holds_eq _ _ _ _ _ (by simp : (0#u8).val < 8),
      holds_eq _ _ _ _ _ (by simp : (1#u8).val < 8), holds_eq _ _ _ _ _ (by simp : (2#u8).val < 8),
      holds_eq _ _ _ _ _ (by simp : (3#u8).val < 8), holds_eq _ _ _ _ _ (by simp : (4#u8).val < 8),
      holds_eq _ _ _ _ _ (by simp : (5#u8).val < 8), holds_eq _ _ _ _ _ (by simp : (6#u8).val < 8),
      holds_eq _ _ _ _ _ (by simp : (7#u8).val < 8), s0, upholds_eq, bind_tc_ok, ite_ok,
      List.all_cons, List.all_nil, Bool.decide_eq_true, Bool.and_assoc, Bool.and_true, v0, lit1,
      lit2, lit3, lit4, lit5, lit6, lit7, reduceCtorEq, if_false, if_true]

private theorem cites_eq (t : Table) (sl used position : U8) :
    rests_on t sl used position = ok (citesP t sl used position) := by
  unfold rests_on citesP
  by_cases h : used <= position <;> simp [h, ready_eq]

private theorem carried_eq (t : Table) (sl used position : U8) :
    carried t sl used position = ok (citesP t sl used position) := by
  unfold carried citesP
  by_cases h : used <= position <;> simp [h, ready_eq]

private theorem admissible_eq (d : Docket) (x : Entry) (index : U8) (t : Table) :
    admissible d x index t = ok (admissibleP d x index.val t) := by
  cases x with
  | Vacant => rfl
  | Finding f =>
    obtain ⟨e0, e1⟩ := idx2 f.rests
    simp only [admissible, admissibleP, finding_admissible, e0, e1, cites_eq, bind_tc_ok, ite_ok,
      u8_eq, Bool.decide_eq_true, Bool.and_assoc]
  | Argument a =>
    simp only [admissible, admissibleP, argument_admissible, arity_eq, subarguments_eq,
      scheme_holds_eq, bind_tc_ok, ite_ok, u8_eq, Bool.and_assoc]
  | Attack x => simp [admissible, admissibleP, u8_eq]

private theorem round_from_step (d : Docket) (t : Table) (i : U8) (out : Table) (h : i.val < 64) :
    round_from d t i out = (i + 1#u8) >>= fun j =>
      round_from d t j (tab (fun k => if k = i.val then admissibleP d (cell d.entries k) k t
        else cell out k)) := by
  rw [round_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h),
    admissible_eq, update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

private theorem round_eq (d : Docket) (t : Table) : round d t = ok (roundP d t) := by
  have loop := map_loop (fun i out => round_from d t i out) id
    (fun k _ => admissibleP d (cell d.entries k) k t)
    (fun i out h => by rw [round_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [round_from_step _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold round roundP
  rw [loop]
  simp

theorem validity_eq (d : Docket) : validity d = ok ((roundP d)^[64] emptyTable) := by
  unfold validity
  rw [repeat_false, fuel_loop (iterate d) (roundP d) (fun t fuel => by
    rw [iterate]; simp only [round_eq, same_table_eq, bind_tc_ok]; split_ifs <;> simp_all)
    64 64#u8 _ v64, iterG_iter]

/-! ### Monotone, fixed, least -/

/-- `a` is contained in `b`: every present entry of `a` is the same in `b`. -/
def Sub (a b : Docket) : Prop :=
  ∀ k < 64, cell a.entries k = .Vacant ∨ cell a.entries k = cell b.entries k

private theorem ready_mono {t t' : Table} (h : Le t t') {sl : U8} (c : readyP t sl = true) :
    readyP t' sl = true := by
  simp only [readyP, Bool.and_eq_true, decide_eq_true_eq] at c ⊢
  exact ⟨c.1, h _ c.1 c.2⟩

private theorem cites_mono {t t' : Table} (h : Le t t') (sl used position : U8)
    (c : citesP t sl used position = true) : citesP t' sl used position = true := by
  simp only [citesP, Bool.or_eq_true] at c ⊢
  rcases c with c | c
  · exact Or.inl c
  · exact Or.inr (ready_mono h c)

private theorem discharges_mono {a b : Docket} (hs : Sub a b) {t t' : Table} (h : Le t t')
    (sl : U8) (r : Requisite) (e : U8) (c : dischargesP a t sl r e = true) :
    dischargesP b t' sl r e = true := by
  simp only [dischargesP, Bool.and_eq_true] at c ⊢
  obtain ⟨ry, m⟩ := c
  refine ⟨ready_mono h ry, ?_⟩
  rcases hs sl.val (ready_lt ry) with v | v
  · rw [v] at m; cases m
  · rw [← v]; exact m

private theorem upholds_mono {a b : Docket} (hs : Sub a b) {t t' : Table} (h : Le t t')
    (sl e : U8) (c : upholdsP a t sl e = true) : upholdsP b t' sl e = true := by
  simp only [upholdsP, Bool.and_eq_true] at c ⊢
  obtain ⟨ry, m⟩ := c
  refine ⟨ready_mono h ry, ?_⟩
  rcases hs sl.val (ready_lt ry) with v | v
  · rw [v] at m; cases m
  · rw [← v]; exact m

private theorem scheme_holds_mono {a b : Docket} (hs : Sub a b) {t t' : Table} (h : Le t t')
    (x : Argument) (c : schemeHoldsP a t x = true) : schemeHoldsP b t' x = true := by
  simp only [schemeHoldsP, Bool.and_eq_true, List.all_eq_true] at c ⊢
  obtain ⟨ps, w⟩ := c
  refine ⟨fun p m => discharges_mono hs h _ _ _ (ps p m), ?_⟩
  split
  · rw [if_pos (by assumption)] at w; exact upholds_mono hs h _ _ w
  · rfl

private theorem admissible_mono {a b : Docket} (hs : Sub a b) {t t' : Table} (h : Le t t') (x : Entry)
    (k : Nat) (c : admissibleP a x k t = true) : admissibleP b x k t' = true := by
  cases x with
  | Vacant => cases c
  | Finding f =>
    simp only [admissibleP, Bool.and_eq_true] at c ⊢
    obtain ⟨⟨⟨h1, h2⟩, c0⟩, c1⟩ := c
    exact ⟨⟨⟨h1, h2⟩, cites_mono h _ _ _ c0⟩, cites_mono h _ _ _ c1⟩
  | Argument x =>
    simp only [admissibleP, Bool.and_eq_true] at c ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, c0⟩ := c
    exact ⟨⟨⟨h1, h2⟩, h3⟩, scheme_holds_mono hs h x c0⟩
  | Attack x => exact c

private theorem round_mono {a b : Docket} (hs : Sub a b) {t t' : Table} (h : Le t t') :
    Le (roundP a t) (roundP b t') := by
  intro k hk c
  simp only [roundP, cell_tab _ hk] at c ⊢
  rcases hs k hk with e | e
  · rw [e] at c; cases c
  · rw [← e]; exact admissible_mono hs h _ _ c

private theorem sub_refl (a : Docket) : Sub a a := fun _ _ => Or.inr rfl

private theorem round_monotone (d : Docket) : Monotone (roundP d) :=
  fun _ _ h => round_mono (sub_refl d) h

/-- Theorem V, growth: a docket that keeps every old entry validates a superset. -/
theorem validity_monotone {a b : Docket} (hs : Sub a b) {t t' : Table}
    (ht : validity a = ok t) (ht' : validity b = ok t') : Le t t' := by
  rw [validity_eq, Result.ok.injEq] at ht ht'
  subst ht; subst ht'
  exact iter_monotone _ _ (fun _ _ h => round_mono hs h) 64

/-- Theorem V: validity is a fixed point of one round. -/
theorem validity_fixpoint (d : Docket) {t : Table} (ht : validity d = ok t) : roundP d t = t := by
  rw [validity_eq, Result.ok.injEq] at ht
  subst ht
  exact iter_fixpoint _ (round_monotone d)

/-- Theorem V: validity lies below every table one round does not enlarge, so
    a cycle without an admitted base validates nothing. -/
theorem validity_least (d : Docket) (u : Table) (pre : Le (roundP d u) u) {t : Table}
    (ht : validity d = ok t) : Le t u := by
  rw [validity_eq, Result.ok.injEq] at ht
  subst ht
  exact iter_least _ (round_monotone d) u pre 64

theorem valid_at (d : Docket) {t : Table} (ht : validity d = ok t) (k : Nat) (hk : k < 64) :
    cell t k = admissibleP d (cell d.entries k) k t := by
  have e := congrArg (fun u => cell u k) (validity_fixpoint d ht)
  simp only [roundP, cell_tab _ hk] at e
  exact e.symm

/-! ## Eligibility: suspension, outside the validity closure

A valid argument is eligible when it is not suspended and every argument it
rests on is eligible: a second least fixed point over the valid table. -/

def eligibleAtP (d : Docket) (v t : Table) (k : Nat) : Bool :=
  cell v k &&
    match cell d.entries k with
    | .Argument a => !a.suspended && citesP t (cell a.support 0) a.support_used 0#u8 &&
        citesP t (cell a.support 1) a.support_used 1#u8 &&
        citesP t (cell a.support 2) a.support_used 2#u8 &&
        citesP t (cell a.support 3) a.support_used 3#u8
    | _ => false

def eligibleRoundP (d : Docket) (v t : Table) : Table := tab (fun k => eligibleAtP d v t k)

def eligibilityP (d : Docket) (v : Table) : Table := iterG (eligibleRoundP d v) emptyTable 64

private theorem eligible_at_eq (d : Docket) (v t : Table) (i : U8) (h : i.val < 64) :
    eligible_at d v t i = ok (eligibleAtP d v t i.val) := by
  unfold eligible_at eligibleAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  cases cell v i.val
  · simp
  · simp only [if_true, Bool.true_and]
    cases cell d.entries i.val with
    | Argument a =>
      obtain ⟨_, _, _, _, _, su, _, sp⟩ := a
      obtain ⟨s0, s1, s2, s3⟩ := idx4 su
      cases sp <;> simp [s0, s1, s2, s3, carried_eq, ite_ok, Bool.and_assoc]
    | _ => rfl

private theorem eligible_from_step (d : Docket) (v t : Table) (i : U8) (out : Table) (h : i.val < 64) :
    eligible_from d v t i out = (i + 1#u8) >>= fun j =>
      eligible_from d v t j (tab (fun k => if k = i.val then eligibleAtP d v t k
        else cell out k)) := by
  rw [eligible_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, eligible_at_eq _ _ _ _ h,
    update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

private theorem eligible_from_eq (d : Docket) (v t : Table) :
    eligible_from d v t 0#u8 (Array.repeat 64#usize false) = ok (eligibleRoundP d v t) := by
  have loop := map_loop (fun i out => eligible_from d v t i out) id
    (fun k _ => eligibleAtP d v t k)
    (fun i out h => by rw [eligible_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [eligible_from_step _ _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  rw [loop]
  simp [eligibleRoundP]

theorem eligibility_eq (d : Docket) (v : Table) : eligibility d v = ok (eligibilityP d v) := by
  unfold eligibility eligibilityP
  rw [repeat_false, fuel_loop (eligible_iterate d v) (eligibleRoundP d v) (fun t fuel => by
    rw [eligible_iterate]
    simp only [eligible_from_eq, same_table_eq, bind_tc_ok]
    split_ifs <;> simp_all) 64 64#u8 _ v64]

theorem eligible_valid (d : Docket) (v : Table) : Le (eligibilityP d v) v := by
  unfold eligibilityP
  rw [iterG_iter]
  suffices ∀ n, Le ((eligibleRoundP d v)^[n] emptyTable) v from this 64
  intro n
  cases n with
  | zero => exact le_empty v
  | succ n =>
    rw [Function.iterate_succ_apply']
    intro k hk c
    simp only [eligibleRoundP, eligibleAtP, cell_tab _ hk, Bool.and_eq_true] at c
    exact c.1

/-! ## Attack compilation with propagation

`dependsP d x` holds of every record resting on `x`, itself included; an
attack whose source is eligible, whose target is valid and of its kind,
reaches every eligible argument depending on the target (§13.2, the compiler
hypothesis of Theorem G). `graph[a][b]` says `b` attacks `a`. -/

instance : Inhabited Table := ⟨emptyTable⟩

def emptyGraph : Graph := tab (fun _ => emptyTable)

private theorem ite_or (c : Prop) [Decidable c] (x : Bool) :
    (if c then ok true else ok x : Result Bool) = ok (decide c || x) := by
  by_cases h : c <;> simp [h]

def markedP (t : Table) (sl used position : U8) : Bool := decide (position < used) && readyP t sl

def restMarkedP (f : Finding) (t : Table) : Bool :=
  markedP t (cell f.rests 0) f.rests_used 0#u8 || markedP t (cell f.rests 1) f.rests_used 1#u8

def premiseMarkedP (a : Argument) (t : Table) : Bool :=
  markedP t (cell a.premises 0) a.premises_used 0#u8 ||
    markedP t (cell a.premises 1) a.premises_used 1#u8 ||
    markedP t (cell a.premises 2) a.premises_used 2#u8 ||
    markedP t (cell a.premises 3) a.premises_used 3#u8 ||
    markedP t (cell a.premises 4) a.premises_used 4#u8 ||
    markedP t (cell a.premises 5) a.premises_used 5#u8 ||
    markedP t (cell a.premises 6) a.premises_used 6#u8 ||
    markedP t (cell a.premises 7) a.premises_used 7#u8

def supportMarkedP (a : Argument) (t : Table) : Bool :=
  markedP t (cell a.support 0) a.support_used 0#u8 ||
    markedP t (cell a.support 1) a.support_used 1#u8 ||
    markedP t (cell a.support 2) a.support_used 2#u8 ||
    markedP t (cell a.support 3) a.support_used 3#u8

def dependsAtP (d : Docket) (target : U8) (t : Table) (k : Nat) : Bool :=
  decide (k = target.val) ||
    match cell d.entries k with
    | .Finding f => restMarkedP f t
    | .Argument a => premiseMarkedP a t || supportMarkedP a t
    | _ => false

def dependsRoundP (d : Docket) (target : U8) (t : Table) : Table :=
  tab (fun k => dependsAtP d target t k)

def dependsP (d : Docket) (target : U8) : Table := iterG (dependsRoundP d target) emptyTable 64

private theorem marked_eq (t : Table) (sl used position : U8) :
    marked t sl used position = ok (markedP t sl used position) := by
  unfold marked markedP
  by_cases h : position < used <;> simp [h, ready_eq]

private theorem rest_marked_eq (f : Finding) (t : Table) : rest_marked f t = ok (restMarkedP f t) := by
  obtain ⟨e0, e1⟩ := idx2 f.rests
  simp only [rest_marked, restMarkedP, e0, e1, marked_eq, bind_tc_ok, ite_or,
    Bool.decide_eq_true]

private theorem premise_marked_eq (a : Argument) (t : Table) :
    premise_marked a t = ok (premiseMarkedP a t) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := idx8 a.premises
  simp only [premise_marked, premiseMarkedP, e0, e1, e2, e3, e4, e5, e6, e7, marked_eq,
    bind_tc_ok, ite_or, Bool.decide_eq_true, Bool.or_assoc]

private theorem support_marked_eq (a : Argument) (t : Table) :
    support_marked a t = ok (supportMarkedP a t) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 a.support
  simp only [support_marked, supportMarkedP, e0, e1, e2, e3, marked_eq, bind_tc_ok, ite_or,
    Bool.decide_eq_true, Bool.or_assoc]

private theorem depends_at_eq (d : Docket) (target : U8) (t : Table) (i : U8) (h : i.val < 64) :
    depends_at d target t i = ok (dependsAtP d target t i.val) := by
  unfold depends_at dependsAtP
  by_cases e : i = target
  · subst e; simp
  · have : ¬ i.val = target.val := fun q => e ((u8_eq _ _).mpr q)
    simp only [e, this, if_false, decide_false, Bool.false_or, lift, bind_tc_ok,
      index_cast _ _ (lt64 i h)]
    cases cell d.entries i.val <;>
      simp [rest_marked_eq, argument_marked, premise_marked_eq, support_marked_eq, ite_or]

private theorem depends_from_step (d : Docket) (target : U8) (t : Table) (i : U8) (out : Table)
    (h : i.val < 64) :
    depends_from d target t i out = (i + 1#u8) >>= fun j =>
      depends_from d target t j (tab (fun k => if k = i.val then dependsAtP d target t k
        else cell out k)) := by
  rw [depends_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, depends_at_eq _ _ _ _ h,
    update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

private theorem depends_from_eq (d : Docket) (target : U8) (t : Table) :
    depends_from d target t 0#u8 (Array.repeat 64#usize false) =
      ok (dependsRoundP d target t) := by
  have loop := map_loop (fun i out => depends_from d target t i out) id
    (fun k _ => dependsAtP d target t k)
    (fun i out h => by rw [depends_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [depends_from_step _ _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  rw [loop]
  simp [dependsRoundP]

theorem dependence_eq (d : Docket) (target : U8) :
    dependence d target = ok (dependsP d target) := by
  unfold dependence dependsP
  rw [repeat_false, fuel_loop (depends_iterate d target) (dependsRoundP d target)
    (fun t fuel => by
      rw [depends_iterate]
      simp only [depends_from_eq, same_table_eq, bind_tc_ok]
      split_ifs <;> simp_all) 64 64#u8 _ v64]

def fitsP : Thrust → Entry → Bool
  | .Undermining, .Finding _ => true
  | .Rebuttal, .Argument _ => true
  | .Undercutting, .Argument _ => true
  | _, _ => false

def compilesP (d : Docket) (v e : Table) (x : Attack) : Bool :=
  readyP e x.«from» && readyP v x.«to» && fitsP x.thrust (cell d.entries x.«to».val)

def setRow (row : Table) (b : U8) : Table := tab (fun j => if j = b.val then true else cell row j)

def spreadP (g : Graph) (e r : Table) (b : U8) : Graph :=
  tab (fun k => if cell e k && cell r k then setRow (cell g k) b else cell g k)

def compileStepP (d : Docket) (v e : Table) (g : Graph) (k : Nat) : Graph :=
  match cell d.entries k with
  | .Attack x => if cell v k && compilesP d v e x then spreadP g e (dependsP d x.«to») x.«from»
      else g
  | _ => g

def compileP (d : Docket) (v e : Table) : Graph :=
  (List.range' 0 64).foldl (fun g k => compileStepP d v e g k) emptyGraph

private theorem fits_eq (x : Thrust) (y : Entry) : fits x y = ok (fitsP x y) := by
  cases x <;> cases y <;> rfl

private theorem compiles_eq (d : Docket) (v e : Table) (x : Attack) :
    compiles d v e x = ok (compilesP d v e x) := by
  unfold compiles compilesP
  simp only [ready_eq, bind_tc_ok]
  cases readyP e x.«from»
  · simp
  · cases h : readyP v x.«to»
    · simp
    · simp [lift, index_cast _ _ (lt64 _ (ready_lt h)), fits_eq]

private theorem spread_from_step (g : Graph) (e r : Table) (b : U8) (hb : b.val < 64) (i : U8)
    (h : i.val < 64) :
    spread_from g e r b i = (i + 1#u8) >>= fun j =>
      spread_from (tab (fun k => if k = i.val then
        (if cell e k && cell r k then setRow (cell g k) b else cell g k) else cell g k))
        e r b j := by
  rw [spread_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  have keep : (cell e i.val && cell r i.val) = false →
      (tab (fun k => if k = i.val then
        (if cell e k && cell r k then setRow (cell g k) b else cell g k) else cell g k)) = g := by
    intro q
    apply array_ext; intro k hk
    rw [cell_tab _ (by simpa using hk)]
    split
    · rename_i x; subst x; simp [q]
    · rfl
  cases ce : cell e i.val
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    rw [keep (by simp [ce])]
  · cases cr : cell r i.val
    · simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok]
      rw [keep (by simp [ce, cr])]
    · simp only [if_true, bind_tc_ok, update_cast _ _ _ hb, update_cast _ _ _ h]
      congr 1; funext j; congr 1
      apply tab_ext; intro k hk
      split
      · rename_i q; subst q; simp [ce, cr, setRow]
      · rfl

private theorem spread_eq (g : Graph) (e r : Table) (b : U8) (hb : b.val < 64) :
    spread_from g e r b 0#u8 = ok (spreadP g e r b) := by
  have loop := map_loop (fun i out => spread_from out e r b i) id
    (fun k row => if cell e k && cell r k then setRow row b else row)
    (fun i out h => by rw [spread_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [spread_from_step _ _ _ _ hb i h])
    64 0#u8 g (by rw [v0])
  rw [loop]
  simp only [v0, Nat.not_lt_zero, if_false, id, spreadP]

private theorem fold_loop {β : Type} (L : U8 → β → Result β) (g : Nat → β → β)
    (stop : ∀ i acc, 64 ≤ i.val → L i acc = ok acc)
    (step : ∀ (i : U8) acc, i.val < 64 → L i acc = (i + 1#u8) >>= fun j => L j (g i.val acc)) :
    ∀ n (i : U8) acc, i.val + n = 64 →
      L i acc = ok ((List.range' i.val n).foldl (fun acc k => g k acc) acc) := by
  intro n
  induction n with
  | zero => intro i acc h; rw [stop i acc (by omega)]; rfl
  | succ n ih =>
    intro i acc h
    obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
    rw [step i acc (by omega), hj, bind_tc_ok, ih j _ (by omega), List.range'_succ,
      List.foldl_cons, hv]

private theorem compile_step (d : Docket) (v e : Table) (g : Graph) (i : U8) (h : i.val < 64) :
    compile_from d v e g i = (i + 1#u8) >>= fun j =>
      compile_from d v e (compileStepP d v e g i.val) j := by
  rw [compile_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h), compileStepP]
  cases cell d.entries i.val with
  | Attack x =>
    cases cell v i.val
    · simp
    · cases c : compilesP d v e x
      · simp [compiles_eq, c]
      · have hb : x.«from».val < 64 := by
          simp only [compilesP, Bool.and_eq_true] at c; exact ready_lt c.1.1
        simp [compiles_eq, c, dependence_eq, spread_eq _ _ _ _ hb]
  | _ => rfl

theorem compile_eq (d : Docket) (v e : Table) : compile d v e = ok (compileP d v e) := by
  have loop := fold_loop (fun i g => compile_from d v e g i) (fun k g => compileStepP d v e g k)
    (fun i g h => by rw [compile_from, if_pos (ge_64 i h)])
    (fun i g h => compile_step d v e g i h) 64 0#u8 emptyGraph (by rw [v0])
  unfold compile compileP
  simp only [repeat_false]
  rw [show Array.repeat 64#usize emptyTable = emptyGraph from repeat_tab _, loop, v0]

/-! ## The labeling: Dung's characteristic function iterated from the empty set

`charP g n s` accepts the nodes all of whose node attackers are attacked by
`s`. IN is its least fixed point (`labeling_least`, `labeling_fixpoint`);
OUT is `rejectedP`, attacked by IN; UNDEC is the rest. -/

def beatenP (row acc : Table) : Bool := anyFrom 0 (fun k => cell row k && cell acc k)

def defendedP (row n down : Table) : Bool :=
  !anyFrom 0 (fun k => cell row k && cell n k && !cell down k)

def beatenTabP (g : Graph) (acc : Table) : Table := tab (fun k => beatenP (cell g k) acc)

def acceptTabP (g : Graph) (n down : Table) : Table :=
  tab (fun k => cell n k && defendedP (cell g k) n down)

def charP (g : Graph) (n acc : Table) : Table := acceptTabP g n (beatenTabP g acc)

def labelingP (g : Graph) (n : Table) : Table := iterG (charP g n) emptyTable 64

def rejectedP (g : Graph) (n acc : Table) : Table := tab (fun k => cell n k && beatenP (cell g k) acc)

private theorem beaten_eq (row acc : Table) : beaten row acc 0#u8 = ok (beatenP row acc) := by
  have loop := search_loop (beaten row acc) (fun k => cell row k && cell acc k) true
    (fun i h => by rw [beaten, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [beaten]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases cell row i.val <;> simp)
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  simp [beatenP]

private theorem defended_eq (row n down : Table) :
    defended row n down 0#u8 = ok (defendedP row n down) := by
  have loop := search_loop (defended row n down)
    (fun k => cell row k && cell n k && !cell down k) false
    (fun i h => by rw [defended, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [defended]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases cell row i.val <;> cases cell n i.val <;> simp)
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  simp [defendedP]

private theorem beaten_from_eq (g : Graph) (acc : Table) :
    beaten_from g acc 0#u8 (Array.repeat 64#usize false) = ok (beatenTabP g acc) := by
  have loop := map_loop (fun i out => beaten_from g acc i out) id
    (fun k _ => beatenP (cell g k) acc)
    (fun i out h => by rw [beaten_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by
      rw [beaten_from]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h),
        beaten_eq, update_cast _ _ _ h]
      congr 1; funext j; congr 1
      apply tab_ext; intro k hk; split <;> simp_all)
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  rw [loop]
  simp [beatenTabP]

private theorem accept_from_eq (g : Graph) (n down : Table) :
    accept_from g n down 0#u8 (Array.repeat 64#usize false) = ok (acceptTabP g n down) := by
  have loop := map_loop (fun i out => accept_from g n down i out) id
    (fun k _ => cell n k && defendedP (cell g k) n down)
    (fun i out h => by rw [accept_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by
      rw [accept_from]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases cn : cell n i.val <;>
        simp only [defended_eq, bind_tc_ok, update_cast _ _ _ h, Bool.false_eq_true, if_false,
          if_true] <;>
        (congr 1; funext j; congr 1; apply tab_ext; intro k hk; split <;> simp_all))
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  rw [loop]
  simp [acceptTabP]

theorem characteristic_eq (g : Graph) (n acc : Table) :
    characteristic g n acc = ok (charP g n acc) := by
  simp only [characteristic, beaten_from_eq, accept_from_eq, bind_tc_ok, charP]

theorem labeling_eq (g : Graph) (n : Table) : labeling g n = ok (labelingP g n) := by
  unfold labeling labelingP
  rw [repeat_false, fuel_loop (labeling_iterate g n) (charP g n) (fun t fuel => by
    rw [labeling_iterate]
    simp only [characteristic_eq, same_table_eq, bind_tc_ok]
    split_ifs <;> simp_all) 64 64#u8 _ v64]

theorem rejected_eq (g : Graph) (n acc : Table) : rejected g n acc = ok (rejectedP g n acc) := by
  have loop := map_loop (fun i out => rejected_from g n acc i out) id
    (fun k _ => cell n k && beatenP (cell g k) acc)
    (fun i out h => by rw [rejected_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by
      rw [rejected_from]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases cn : cell n i.val <;>
        simp only [beaten_eq, bind_tc_ok, update_cast _ _ _ h, Bool.false_eq_true, if_false,
          if_true] <;>
        (congr 1; funext j; congr 1; apply tab_ext; intro k hk; split <;> simp_all))
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold rejected
  rw [loop]
  simp [rejectedP]

/-! ## The presentation projection and the raw contract

Existential over routes (§14): undetermined when no eligible argument of the
scheme and episode exists; supported when one is IN; contested otherwise. The
raw contract says contested when any eligible attacker reaches a route. -/

def candidateP (d : Docket) (e : Table) (q : Query) (k : Nat) : Bool :=
  cell e k &&
    match cell d.entries k with
    | .Argument a => decide (a.scheme = q.scheme) && decide (a.episode = q.episode)
    | _ => false

def attackedP (row n : Table) : Bool := anyFrom 0 (fun k => cell row k && cell n k)

def presentationP (d : Docket) (e acc : Table) (q : Query) : Shown :=
  if anyFrom 0 (candidateP d e q) then
    (if anyFrom 0 (fun k => cell acc k && candidateP d e q k) then .Supported else .Contested)
  else .Undetermined

def rawPresentationP (d : Docket) (e : Table) (g : Graph) (q : Query) : Shown :=
  if anyFrom 0 (candidateP d e q) then
    (if anyFrom 0 (fun k => candidateP d e q k && attackedP (cell g k) e) then .Contested
      else .Supported)
  else .Undetermined

def validityP (d : Docket) : Table := iterG (roundP d) emptyTable 64

def statusP (d : Docket) (q : Query) : Shown :=
  let v := validityP d
  let e := eligibilityP d v
  presentationP d e (labelingP (compileP d v e) e) q

def rawStatusP (d : Docket) (q : Query) : Shown :=
  let v := validityP d
  let e := eligibilityP d v
  rawPresentationP d e (compileP d v e) q

private theorem candidate_eq (d : Docket) (e : Table) (q : Query) (i : U8) (h : i.val < 64) :
    candidate d e q i = ok (candidateP d e q i.val) := by
  unfold candidate candidateP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  cases cell e i.val
  · simp
  · simp only [if_true, Bool.true_and]
    cases cell d.entries i.val <;> simp [same_scheme_eq, ite_ok]

private theorem any_candidate_eq (d : Docket) (e : Table) (q : Query) :
    any_candidate d e q 0#u8 = ok (anyFrom 0 (candidateP d e q)) := by
  have loop := search_loop (any_candidate d e q) (candidateP d e q) true
    (fun i h => by rw [any_candidate, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [any_candidate]
      simp only [not_ge_64 i h, if_false, candidate_eq _ _ _ _ h, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  simp

private theorem accepted_candidate_eq (d : Docket) (e acc : Table) (q : Query) :
    accepted_candidate d e acc q 0#u8 =
      ok (anyFrom 0 (fun k => cell acc k && candidateP d e q k)) := by
  have loop := search_loop (accepted_candidate d e acc q)
    (fun k => cell acc k && candidateP d e q k) true
    (fun i h => by rw [accepted_candidate, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [accepted_candidate]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases cell acc i.val <;> simp [candidate_eq _ _ _ _ h])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  simp

private theorem attacked_eq (row n : Table) : attacked row n 0#u8 = ok (attackedP row n) := by
  have loop := search_loop (attacked row n) (fun k => cell row k && cell n k) true
    (fun i h => by rw [attacked, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [attacked]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases cell row i.val <;> simp)
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  simp [attackedP]

private theorem attacked_candidate_eq (d : Docket) (e : Table) (g : Graph) (q : Query) :
    attacked_candidate d e g q 0#u8 =
      ok (anyFrom 0 (fun k => candidateP d e q k && attackedP (cell g k) e)) := by
  have loop := search_loop (attacked_candidate d e g q)
    (fun k => candidateP d e q k && attackedP (cell g k) e) true
    (fun i h => by rw [attacked_candidate, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [attacked_candidate]
      simp only [not_ge_64 i h, if_false, candidate_eq _ _ _ _ h, bind_tc_ok]
      cases candidateP d e q i.val <;>
        simp [lift, index_cast _ _ (lt64 i h), attacked_eq])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  simp

theorem presentation_eq (d : Docket) (e acc : Table) (q : Query) :
    presentation d e acc q = ok (presentationP d e acc q) := by
  unfold presentation presentationP
  simp only [any_candidate_eq, accepted_candidate_eq, bind_tc_ok]
  split_ifs <;> rfl

theorem raw_presentation_eq (d : Docket) (e : Table) (g : Graph) (q : Query) :
    raw_presentation d e g q = ok (rawPresentationP d e g q) := by
  unfold raw_presentation rawPresentationP
  simp only [any_candidate_eq, attacked_candidate_eq, bind_tc_ok]
  split_ifs <;> rfl

private theorem validity_eq' (d : Docket) : validity d = ok (validityP d) := by
  rw [validity_eq, validityP, iterG_iter]

theorem status_eq (d : Docket) (q : Query) : status d q = ok (statusP d q) := by
  simp only [status, statusP, validity_eq', eligibility_eq, compile_eq, labeling_eq,
    presentation_eq, bind_tc_ok]

theorem raw_status_eq (d : Docket) (q : Query) : raw_status d q = ok (rawStatusP d q) := by
  simp only [raw_status, rawStatusP, validity_eq', eligibility_eq, compile_eq,
    raw_presentation_eq, bind_tc_ok]

/-! ## The labeling is the grounded extension of the compiled graph (Theorem G)

Stated against Dung's definitions, independent of the iteration: `Attacks g n b a`
says the node `b` attacks the node `a`; a complete extension is a conflict-free
set of nodes equal to the nodes it defends. Over 64 nodes this is the finite
brute-force specification, quantified rather than enumerated. -/

def Attacks (g : Graph) (n : Table) (b a : Nat) : Prop :=
  cell n b = true ∧ cell (cell g a) b = true

def ConflictFree (g : Graph) (n S : Table) : Prop :=
  ∀ a < 64, ∀ b < 64, cell S a = true → cell S b = true → ¬ Attacks g n b a

def Defends (g : Graph) (n S : Table) (a : Nat) : Prop :=
  ∀ b < 64, Attacks g n b a → ∃ c < 64, cell S c = true ∧ Attacks g n c b

def Complete (g : Graph) (n S : Table) : Prop :=
  Le S n ∧ ConflictFree g n S ∧ ∀ a < 64, cell n a = true → (cell S a = true ↔ Defends g n S a)

private theorem beaten_iff (row acc : Table) :
    beatenP row acc = true ↔ ∃ k < 64, cell row k = true ∧ cell acc k = true := by
  unfold beatenP
  rw [anyFrom_true]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨k, _, hk, h⟩; exact ⟨k, hk, h⟩
  · rintro ⟨k, hk, h⟩; exact ⟨k, Nat.zero_le _, hk, h⟩

private theorem defended_iff (row n down : Table) :
    defendedP row n down = true ↔
      ∀ k < 64, cell row k = true → cell n k = true → cell down k = true := by
  unfold defendedP
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro h k hk r m
    by_contra c
    exact h (anyFrom_true.mpr ⟨k, Nat.zero_le _, hk, by simp_all⟩)
  · intro h e
    obtain ⟨k, _, hk, q⟩ := anyFrom_true.mp e
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at q
    have := h k hk q.1.1 q.1.2
    rw [q.2] at this; cases this

private theorem char_cell (g : Graph) (n s : Table) {a : Nat} (ha : a < 64) :
    cell (charP g n s) a = (cell n a && defendedP (cell g a) n (beatenTabP g s)) := by
  simp only [charP, acceptTabP, cell_tab _ ha]

theorem char_monotone (g : Graph) (n : Table) : Monotone (charP g n) := by
  intro s s' h a ha c
  rw [char_cell _ _ _ ha, Bool.and_eq_true, defended_iff] at c ⊢
  refine ⟨c.1, fun k hk r m => ?_⟩
  have b := c.2 k hk r m
  simp only [beatenTabP, cell_tab _ hk, beaten_iff] at b ⊢
  obtain ⟨j, hj, x, y⟩ := b
  exact ⟨j, hj, x, h j hj y⟩

private theorem char_nodes (g : Graph) (n s : Table) : Le (charP g n s) n := by
  intro a ha c
  rw [char_cell _ _ _ ha, Bool.and_eq_true] at c
  exact c.1

/-- Over sets of nodes, one round accepts exactly the defended nodes. -/
theorem char_iff (g : Graph) (n S : Table) (hS : Le S n) {a : Nat} (ha : a < 64) :
    cell (charP g n S) a = true ↔ cell n a = true ∧ Defends g n S a := by
  rw [char_cell _ _ _ ha, Bool.and_eq_true, defended_iff]
  refine and_congr_right (fun _ => ⟨fun h b hb att => ?_, fun h k hk r m => ?_⟩)
  · have := h b hb att.2 att.1
    simp only [beatenTabP, cell_tab _ hb, beaten_iff] at this
    obtain ⟨c, hc, x, y⟩ := this
    exact ⟨c, hc, y, hS c hc y, x⟩
  · obtain ⟨c, hc, y, _, x⟩ := h k hk ⟨m, r⟩
    simp only [beatenTabP, cell_tab _ hk, beaten_iff]
    exact ⟨c, hc, x, y⟩

private theorem labeling_iter (g : Graph) (n : Table) {t : Table} (h : labeling g n = ok t) :
    t = (charP g n)^[64] emptyTable := by
  rw [labeling_eq, labelingP, iterG_iter, Result.ok.injEq] at h
  exact h.symm

/-- The accepted set is a fixed point of the characteristic function. -/
theorem labeling_fixpoint (g : Graph) (n : Table) {t : Table} (h : labeling g n = ok t) :
    charP g n t = t := by
  rw [labeling_iter g n h]
  exact iter_fixpoint _ (char_monotone g n)

/-- The accepted set lies below every table one round does not enlarge. -/
theorem labeling_least (g : Graph) (n u : Table) (pre : Le (charP g n u) u) {t : Table}
    (h : labeling g n = ok t) : Le t u := by
  rw [labeling_iter g n h]
  exact iter_least _ (char_monotone g n) u pre 64

private theorem iterates_nodes (g : Graph) (n : Table) : ∀ m, Le ((charP g n)^[m] emptyTable) n := by
  intro m
  cases m with
  | zero => exact le_empty n
  | succ m => rw [Function.iterate_succ_apply']; exact char_nodes g n _

private theorem char_conflict_free (g : Graph) (n s : Table) (hs : Le s n) (cf : ConflictFree g n s) :
    ConflictFree g n (charP g n s) := by
  intro a ha b hb ca cb att
  rw [char_iff g n s hs ha] at ca
  rw [char_iff g n s hs hb] at cb
  obtain ⟨c, hc, sc, cb'⟩ := ca.2 b hb att
  obtain ⟨e, he, se, ec⟩ := cb.2 c hc cb'
  exact cf c hc e he sc se ec

/-- The grounded extension is conflict-free: no accepted node attacks another. -/
theorem conflict_free (g : Graph) (n : Table) {t : Table} (h : labeling g n = ok t) :
    ConflictFree g n t := by
  rw [labeling_iter g n h]
  suffices ∀ m, ConflictFree g n ((charP g n)^[m] emptyTable) from this 64
  intro m
  induction m with
  | zero =>
    intro a ha _ _ c
    simp [emptyTable, cell_tab _ ha] at c
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact char_conflict_free g n _ (iterates_nodes g n m) ih

/-- Theorem G, conditional on the compiled graph: the labeling's IN is the
    grounded extension, the least complete extension of `g` over the nodes `n`. -/
theorem theorem_g (g : Graph) (n : Table) {t : Table} (h : labeling g n = ok t) :
    Complete g n t ∧ ∀ S, Complete g n S → Le t S := by
  have sub : Le t n := by rw [labeling_iter g n h]; exact iterates_nodes g n 64
  refine ⟨⟨sub, conflict_free g n h, fun a ha na => ?_⟩, fun S ⟨hS, _, eq⟩ => ?_⟩
  · have := char_iff g n t sub ha
    rw [labeling_fixpoint g n h] at this
    rw [this]
    exact ⟨fun x => x.2, fun x => ⟨na, x⟩⟩
  · apply labeling_least g n S _ h
    intro a ha c
    rw [char_iff g n S hS ha] at c
    exact (eq a ha c.1).mpr c.2

/-- OUT and IN are disjoint: an accepted node is never attacked by an accepted node. -/
theorem in_out_disjoint (g : Graph) (n : Table) {t r : Table} (h : labeling g n = ok t)
    (hr : rejected g n t = ok r) : ∀ a < 64, ¬ (cell t a = true ∧ cell r a = true) := by
  rw [rejected_eq, Result.ok.injEq] at hr
  subst hr
  rintro a ha ⟨ta, ra⟩
  simp only [rejectedP, cell_tab _ ha, Bool.and_eq_true, beaten_iff] at ra
  obtain ⟨_, b, hb, x, y⟩ := ra
  have sub : Le t n := by rw [labeling_iter g n h]; exact iterates_nodes g n 64
  exact conflict_free g n h a ha b hb ta y ⟨sub b hb y, x⟩

/-- Theorem U: a node no node attacks, attacking the node `a`, is IN, and `a`
    is OUT and not IN, whatever else the graph holds. -/
theorem fresh_undercutter_out (g : Graph) (n : Table) {t r : Table} (h : labeling g n = ok t)
    (hr : rejected g n t = ok r) {u a : Nat} (hu : u < 64) (ha : a < 64)
    (na : cell n a = true) (free : ∀ b < 64, ¬ Attacks g n b u) (hit : Attacks g n u a) :
    cell t u = true ∧ cell t a = false ∧ cell r a = true := by
  have sub : Le t n := by rw [labeling_iter g n h]; exact iterates_nodes g n 64
  have tu : cell t u = true := by
    have := char_iff g n t sub hu
    rw [labeling_fixpoint g n h] at this
    exact this.mpr ⟨hit.1, fun b hb att => absurd att (free b hb)⟩
  refine ⟨tu, ?_, ?_⟩
  · cases ta : cell t a
    · rfl
    · exact absurd hit (conflict_free g n h a ha u hu ta tu)
  · rw [rejected_eq, Result.ok.injEq] at hr
    subst hr
    simp only [rejectedP, cell_tab _ ha, na, Bool.true_and, beaten_iff]
    exact ⟨u, hu, hit.2, tu⟩

/-! ## Locality under graph growth (RQ37 §3.5)

`affectedP` seeds the nodes new in the grown graph and the targets of its new
edges, and closes them forward: a node attacked by an affected node is
affected. `relabelP` runs the characteristic function of the grown graph from
the old IN set outside that region. The proof order follows the report: L1
(`restrict_in`, `restrict_out`) over a set closed under attackers, then L2
(`outside_unchanged`) over the complement of the affected region, then
`relabel_eq` from the warm start (`iterG_warm`), whose premise is L2's IN
half. The growth premises (old nodes and edges within the new) are
hypotheses: compiler exactness and monotonicity for a docket insertion are
not proved here. -/

def gainedP (old row : Table) : Bool := anyFrom 0 (fun j => cell row j && !cell old j)

def seedAtP (og : Graph) (on : Table) (g : Graph) (n : Table) (k : Nat) : Bool :=
  (cell n k && !cell on k) || gainedP (cell og k) (cell g k)

def seedsP (og : Graph) (on : Table) (g : Graph) (n : Table) : Table := tab (seedAtP og on g n)

def reachRoundP (g : Graph) (s t : Table) : Table :=
  tab (fun k => cell s k || attackedP (cell g k) t)

def affectedP (og : Graph) (on : Table) (g : Graph) (n : Table) : Table :=
  iterG (reachRoundP g (seedsP og on g n)) emptyTable 64

def retainedP (old region : Table) : Table := tab (fun k => cell old k && !cell region k)

def relabelP (g : Graph) (n old region : Table) : Table :=
  iterG (charP g n) (retainedP old region) 64

private theorem gained_eq (old row : Table) : gained old row 0#u8 = ok (gainedP old row) := by
  have loop := search_loop (gained old row) (fun j => cell row j && !cell old j) true
    (fun i h => by rw [gained, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [gained]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases cell row i.val <;> cases cell old i.val <;> simp)
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  simp [gainedP]

private theorem seed_at_eq (og : Graph) (on : Table) (g : Graph) (n : Table) (i : U8)
    (h : i.val < 64) : seed_at og on g n i = ok (seedAtP og on g n i.val) := by
  unfold seed_at seedAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  cases cell n i.val <;> cases cell on i.val <;> simp [gained_eq]

private theorem seeds_from_eq (og : Graph) (on : Table) (g : Graph) (n : Table) :
    seeds_from og on g n 0#u8 (Array.repeat 64#usize false) = ok (seedsP og on g n) := by
  have loop := map_loop (fun i out => seeds_from og on g n i out) id
    (fun k _ => seedAtP og on g n k)
    (fun i out h => by rw [seeds_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by
      rw [seeds_from]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, seed_at_eq _ _ _ _ _ h,
        update_cast _ _ _ h]
      congr 1; funext j; congr 1
      apply tab_ext; intro k hk; split <;> simp_all)
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  rw [loop]
  simp [seedsP]

private theorem reach_at_eq (g : Graph) (s t : Table) (i : U8) (h : i.val < 64) :
    reach_at g s t i = ok (cell s i.val || attackedP (cell g i.val) t) := by
  unfold reach_at
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  cases cell s i.val <;> simp [attacked_eq]

private theorem reach_from_eq (g : Graph) (s t : Table) :
    reach_from g s t 0#u8 (Array.repeat 64#usize false) = ok (reachRoundP g s t) := by
  have loop := map_loop (fun i out => reach_from g s t i out) id
    (fun k _ => cell s k || attackedP (cell g k) t)
    (fun i out h => by rw [reach_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by
      rw [reach_from]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, reach_at_eq _ _ _ _ h,
        update_cast _ _ _ h]
      congr 1; funext j; congr 1
      apply tab_ext; intro k hk; split <;> simp_all)
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  rw [loop]
  simp [reachRoundP]

theorem affected_eq (og : Graph) (on : Table) (g : Graph) (n : Table) :
    affected og on g n = ok (affectedP og on g n) := by
  unfold affected affectedP
  simp only [seeds_from_eq, bind_tc_ok]
  rw [repeat_false, fuel_loop (reach_iterate g (seedsP og on g n))
    (reachRoundP g (seedsP og on g n)) (fun t fuel => by
      rw [reach_iterate]
      simp only [reach_from_eq, same_table_eq, bind_tc_ok]
      split_ifs <;> simp_all) 64 64#u8 _ v64]

private theorem retained_from_eq (old region : Table) :
    retained_from old region 0#u8 (Array.repeat 64#usize false) = ok (retainedP old region) := by
  have loop := map_loop (fun i out => retained_from old region i out) id
    (fun k _ => cell old k && !cell region k)
    (fun i out h => by rw [retained_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by
      rw [retained_from]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases co : cell old i.val <;> cases cr : cell region i.val <;>
        simp only [bind_tc_ok, update_cast _ _ _ h, Bool.false_eq_true, if_false, if_true,
          decide_true, decide_false, not_true_eq_false, not_false_eq_true] <;>
        (congr 1; funext j; congr 1; apply tab_ext; intro k hk; split <;> simp_all))
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  rw [loop]
  simp [retainedP]

private theorem labeling_iterate_eq (g : Graph) (n t : Table) :
    labeling_iterate g n t 64#u8 = ok (iterG (charP g n) t 64) :=
  fuel_loop (labeling_iterate g n) (charP g n) (fun t fuel => by
    rw [labeling_iterate]
    simp only [characteristic_eq, same_table_eq, bind_tc_ok]
    split_ifs <;> simp_all) 64 64#u8 t v64

theorem relabel_unfold (g : Graph) (n old region : Table) :
    relabel g n old region = ok (relabelP g n old region) := by
  simp only [relabel, retained_from_eq, bind_tc_ok, labeling_iterate_eq, relabelP]

/-! ### L1: restriction to a set closed under attackers -/

/-- `B` is closed under attackers in `g`: every attacker of a member is a member. -/
def Closed (g : Graph) (B : Nat → Prop) : Prop :=
  ∀ k < 64, B k → ∀ j < 64, cell (cell g k) j = true → B j

/-- Two frameworks agree on `B`: the same node cells and the same attack rows. -/
def Agree (g : Graph) (n : Table) (g' : Graph) (n' : Table) (B : Nat → Prop) : Prop :=
  ∀ k < 64, B k → cell n k = cell n' k ∧ cell g k = cell g' k

private theorem beaten_agree {g g' : Graph} {n n' : Table} {B : Nat → Prop}
    (closed : Closed g B) (agree : Agree g n g' n' B) {X X' : Table}
    (hX : ∀ k < 64, B k → cell X k = cell X' k) {j : Nat} (hj : j < 64) (bj : B j) :
    beatenP (cell g j) X = beatenP (cell g' j) X' := by
  rw [← (agree j hj bj).2]
  apply Bool.eq_iff_iff.mpr
  rw [beaten_iff, beaten_iff]
  constructor
  · rintro ⟨i, hi, r, x⟩; exact ⟨i, hi, r, by rw [← hX i hi (closed j hj bj i hi r)]; exact x⟩
  · rintro ⟨i, hi, r, x⟩; exact ⟨i, hi, r, by rw [hX i hi (closed j hj bj i hi r)]; exact x⟩

/-- L1, one round: on a set closed under attackers where two frameworks agree,
    the characteristic function reads its input only on that set. -/
theorem char_agree {g g' : Graph} {n n' : Table} {B : Nat → Prop}
    (closed : Closed g B) (agree : Agree g n g' n' B) {X X' : Table}
    (hX : ∀ k < 64, B k → cell X k = cell X' k) :
    ∀ k < 64, B k → cell (charP g n X) k = cell (charP g' n' X') k := by
  intro k hk bk
  rw [char_cell _ _ _ hk, char_cell _ _ _ hk, (agree k hk bk).1, ← (agree k hk bk).2]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [defended_iff, defended_iff]
  apply forall_congr'; intro j; apply forall_congr'; intro hj
  apply forall_congr'; intro r
  have bj := closed k hk bk j hj r
  have dj : cell (beatenTabP g X) j = cell (beatenTabP g' X') j := by
    simp only [beatenTabP, cell_tab _ hj]
    exact beaten_agree closed agree hX hj bj
  rw [(agree j hj bj).1, dj]

/-- L1 for IN: two frameworks that agree on a set closed under attackers label it alike. -/
theorem restrict_in {g g' : Graph} {n n' : Table} {B : Nat → Prop}
    (closed : Closed g B) (agree : Agree g n g' n' B) :
    ∀ k < 64, B k → cell (labelingP g n) k = cell (labelingP g' n') k := by
  unfold labelingP
  rw [iterG_iter, iterG_iter]
  exact iter_restrict _ _ B (fun _ _ h => char_agree closed agree h) 64

/-- L1 for OUT, hence for UNDEC, the rest of the nodes. -/
theorem restrict_out {g g' : Graph} {n n' : Table} {B : Nat → Prop}
    (closed : Closed g B) (agree : Agree g n g' n' B) :
    ∀ k < 64, B k → cell (rejectedP g n (labelingP g n)) k =
      cell (rejectedP g' n' (labelingP g' n')) k := by
  intro k hk bk
  simp only [rejectedP, cell_tab _ hk, (agree k hk bk).1]
  rw [beaten_agree closed agree (restrict_in closed agree) hk bk]

/-- L1 in the report's form: the labeling restricted to `B` is the labeling of
    the induced framework on `B`. -/
theorem restrict_induced (g : Graph) (n b : Table) (closed : Closed g (fun k => cell b k = true)) :
    ∀ k < 64, cell b k = true →
      cell (labelingP g n) k = cell (labelingP g (tab (fun j => cell n j && cell b j))) k ∧
      cell (rejectedP g n (labelingP g n)) k =
        cell (rejectedP g (tab (fun j => cell n j && cell b j))
          (labelingP g (tab (fun j => cell n j && cell b j)))) k := by
  have agree : Agree g n g (tab (fun j => cell n j && cell b j)) (fun k => cell b k = true) :=
    fun k hk bk => ⟨by rw [cell_tab _ hk, bk, Bool.and_true], rfl⟩
  exact fun k hk bk => ⟨restrict_in closed agree k hk bk, restrict_out closed agree k hk bk⟩

/-! ### L2: outside the affected region nothing changes -/

private theorem reach_monotone (g : Graph) (s : Table) : Monotone (reachRoundP g s) := by
  intro t t' h k hk c
  simp only [reachRoundP, cell_tab _ hk, Bool.or_eq_true] at c ⊢
  rcases c with c | c
  · exact Or.inl c
  · right
    have c' : beatenP (cell g k) t = true := c
    show beatenP (cell g k) t' = true
    rw [beaten_iff] at c' ⊢
    obtain ⟨j, hj, r, x⟩ := c'
    exact ⟨j, hj, r, h j hj x⟩

private theorem affected_fix (og : Graph) (on : Table) (g : Graph) (n : Table) {k : Nat}
    (hk : k < 64) :
    cell (affectedP og on g n) k =
      (seedAtP og on g n k || beatenP (cell g k) (affectedP og on g n)) := by
  have fix := iter_fixpoint _ (reach_monotone g (seedsP og on g n))
  rw [← iterG_iter] at fix
  conv => lhs; rw [affectedP, ← fix]
  simp only [reachRoundP, seedsP, cell_tab _ hk]
  rfl

private theorem gained_iff (old row : Table) :
    gainedP old row = true ↔ ∃ j < 64, cell row j = true ∧ cell old j = false := by
  unfold gainedP
  rw [anyFrom_true]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨j, _, hj, h⟩; exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, Nat.zero_le _, hj, h⟩

/-- Under growth, the complement of the affected region is closed under
    attackers in the grown graph, and there the two frameworks agree. -/
private theorem outside_closed_agree (og g : Graph) (on n : Table) (grow_n : Le on n)
    (grow_g : ∀ k < 64, Le (cell og k) (cell g k)) :
    Closed g (fun k => cell (affectedP og on g n) k = false) ∧
      Agree g n og on (fun k => cell (affectedP og on g n) k = false) := by
  refine ⟨fun k hk bk j hj r => ?_, fun k hk bk => ?_⟩
  · have bk : cell (affectedP og on g n) k = false := bk
    show cell (affectedP og on g n) j = false
    cases e : cell (affectedP og on g n) j
    · rfl
    · rw [affected_fix _ _ _ _ hk] at bk
      have : beatenP (cell g k) (affectedP og on g n) = true := (beaten_iff _ _).mpr ⟨j, hj, r, e⟩
      simp [this] at bk
  · have bk : cell (affectedP og on g n) k = false := bk
    rw [affected_fix _ _ _ _ hk, Bool.or_eq_false_iff] at bk
    have seed := bk.1
    simp only [seedAtP, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at seed
    refine ⟨?_, ?_⟩
    · cases a : cell n k <;> cases b : cell on k
      · rfl
      · have := grow_n k hk b; rw [a] at this; cases this
      · rcases seed.1 with c | c <;> simp_all
      · rfl
    · apply (table_eq_iff _ _).mpr
      intro j hj
      cases a : cell (cell g k) j <;> cases b : cell (cell og k) j
      · rfl
      · have := grow_g k hk j hj b; rw [a] at this; cases this
      · exact absurd ((gained_iff _ _).mpr ⟨j, hj, a, b⟩) (by rw [seed.2]; simp)
      · rfl

private theorem outside_P (og g : Graph) (on n : Table) (grow_n : Le on n)
    (grow_g : ∀ k < 64, Le (cell og k) (cell g k)) :
    ∀ k < 64, cell (affectedP og on g n) k = false →
      cell (labelingP g n) k = cell (labelingP og on) k ∧
      cell (rejectedP g n (labelingP g n)) k = cell (rejectedP og on (labelingP og on)) k := by
  obtain ⟨closed, agree⟩ := outside_closed_agree og g on n grow_n grow_g
  exact fun k hk bk => ⟨restrict_in closed agree k hk bk, restrict_out closed agree k hk bk⟩

/-- L2: when the old nodes and edges lie within the new, a node outside the
    affected region keeps its old IN and OUT label, hence its UNDEC. -/
theorem outside_unchanged (og g : Graph) (on n : Table) (grow_n : Le on n)
    (grow_g : ∀ k < 64, Le (cell og k) (cell g k)) {old new region old_out new_out : Table}
    (ho : labeling og on = ok old) (hn : labeling g n = ok new)
    (ha : affected og on g n = ok region) (hoo : rejected og on old = ok old_out)
    (hno : rejected g n new = ok new_out) :
    ∀ k < 64, cell region k = false → cell new k = cell old k ∧ cell new_out k = cell old_out k := by
  rw [labeling_eq, Result.ok.injEq] at ho hn
  rw [affected_eq, Result.ok.injEq] at ha
  rw [rejected_eq, Result.ok.injEq] at hoo hno
  subst ho hn ha hoo hno
  exact outside_P og g on n grow_n grow_g

/-- The equality: the warm-started iteration from the old IN set outside the
    affected region is the from-scratch labeling of the grown graph, IN and OUT
    alike. Its seed lies below the new least fixed point by L2's IN half. -/
theorem relabel_eq (og g : Graph) (on n : Table) (grow_n : Le on n)
    (grow_g : ∀ k < 64, Le (cell og k) (cell g k)) {old region : Table}
    (ho : labeling og on = ok old) (ha : affected og on g n = ok region) :
    relabel g n old region = labeling g n ∧
      (relabel g n old region >>= rejected g n) = (labeling g n >>= rejected g n) := by
  rw [labeling_eq, Result.ok.injEq] at ho
  rw [affected_eq, Result.ok.injEq] at ha
  subst ho ha
  have below : Le (retainedP (labelingP og on) (affectedP og on g n))
      (iterG (charP g n) emptyTable 64) := by
    intro k hk c
    simp only [retainedP, cell_tab _ hk, Bool.and_eq_true, Bool.not_eq_true'] at c
    show cell (labelingP g n) k = true
    rw [(outside_P og g on n grow_n grow_g k hk c.2).1]
    exact c.1
  have eq : relabel g n (labelingP og on) (affectedP og on g n) = labeling g n := by
    rw [relabel_unfold, labeling_eq, relabelP, iterG_warm _ (char_monotone g n) _ below]
    rfl
  exact ⟨eq, by rw [eq]⟩

/-- RQ37 §7.4: an eligible route of the query that was IN and lies outside the
    affected region stays IN, so the claim stays supported. -/
theorem untouched_route_supported (og g : Graph) (on n : Table) (grow_n : Le on n)
    (grow_g : ∀ k < 64, Le (cell og k) (cell g k)) (d : Docket) (q : Query)
    {old new region : Table} (ho : labeling og on = ok old) (hn : labeling g n = ok new)
    (ha : affected og on g n = ok region) {r : Nat} (hr : r < 64)
    (route : candidateP d n q r = true) (was : cell old r = true) (out : cell region r = false) :
    presentation d n new q = ok .Supported := by
  have hoo := rejected_eq og on old
  have hno := rejected_eq g n new
  have still := (outside_unchanged og g on n grow_n grow_g ho hn ha hoo hno r hr out).1
  rw [presentation_eq, Result.ok.injEq, presentationP]
  have c1 : anyFrom 0 (candidateP d n q) = true := anyFrom_true.mpr ⟨r, Nat.zero_le _, hr, route⟩
  have c2 : anyFrom 0 (fun k => cell new k && candidateP d n q k) = true :=
    anyFrom_true.mpr ⟨r, Nat.zero_le _, hr, by rw [still, was, route]; rfl⟩
  rw [if_pos c1, if_pos c2]

/-! ## The raw contract against the projection (RQ37 §7, P1 and P2)

Over any graph `g` labeled on the eligible table `e`, as `statusP` and
`rawStatusP` run. The raw contract counts a route's attackers among the same
nodes the labeling reads, so every attacker the labeling sees triggers it
(`raw_covers`); over the compiled graph every edge has an eligible source
(`compile_sources_eligible`), so raw counts every compiled attacker. -/

private theorem labeling_fix (g : Graph) (n : Table) : charP g n (labelingP g n) = labelingP g n := by
  unfold labelingP; rw [iterG_iter]; exact iter_fixpoint _ (char_monotone g n)

private theorem labeling_nodes (g : Graph) (n : Table) : Le (labelingP g n) n := by
  unfold labelingP; rw [iterG_iter]; exact iterates_nodes g n 64

/-- A node no node attacks is IN. -/
private theorem unattacked_in (g : Graph) (n : Table) {k : Nat} (hk : k < 64) (nk : cell n k = true)
    (free : ∀ j < 64, ¬ Attacks g n j k) : cell (labelingP g n) k = true := by
  rw [← labeling_fix, char_iff g n _ (labeling_nodes g n) hk]
  exact ⟨nk, fun j hj att => absurd att (free j hj)⟩

private theorem attacked_iff (row n : Table) :
    attackedP row n = true ↔ ∃ j < 64, cell row j = true ∧ cell n j = true := beaten_iff row n

private theorem candidate_eligible {d : Docket} {e : Table} {q : Query} {k : Nat}
    (c : candidateP d e q k = true) : cell e k = true := by
  simp only [candidateP, Bool.and_eq_true] at c; exact c.1

/-- An unattacked route is IN: a route not raw-attacked is accepted. -/
private theorem unraw_in (d : Docket) (e : Table) (g : Graph) (q : Query) {k : Nat} (hk : k < 64)
    (c : candidateP d e q k = true) (free : attackedP (cell g k) e = false) :
    cell (labelingP g e) k = true :=
  unattacked_in g e hk (candidate_eligible c) (fun j hj att => by
    have := (attacked_iff _ _).mpr ⟨j, hj, att.2, att.1⟩
    rw [free] at this; cases this)

/-- Coverage: every attacker the labeling counts against a route triggers the raw contract. -/
theorem raw_covers (g : Graph) (e : Table) {j k : Nat} (hj : j < 64) (att : Attacks g e j k) :
    attackedP (cell g k) e = true := (attacked_iff _ _).mpr ⟨j, hj, att.2, att.1⟩

private theorem foldl_inv {β : Type} (P : β → Prop) (f : β → Nat → β) (step : ∀ b k, P b → P (f b k)) :
    ∀ (l : List Nat) b, P b → P (l.foldl f b) := by
  intro l
  induction l with
  | nil => intro b h; exact h
  | cons x xs ih => intro b h; exact ih _ (step b x h)

/-- Every compiled edge has an eligible source. -/
theorem compile_sources_eligible (d : Docket) (v e : Table) :
    ∀ k < 64, ∀ j < 64, cell (cell (compileP d v e) k) j = true → cell e j = true := by
  unfold compileP
  apply foldl_inv (fun g => ∀ k < 64, ∀ j < 64, cell (cell g k) j = true → cell e j = true)
  · intro g k hg
    unfold compileStepP
    split
    · rename_i x _
      split
      · rename_i c
        simp only [Bool.and_eq_true, compilesP, readyP, decide_eq_true_eq] at c
        intro a ha j hj r
        simp only [spreadP, cell_tab _ ha] at r
        split at r
        · simp only [setRow, cell_tab _ hj] at r
          split at r
          · rename_i jb; rw [jb]; exact c.2.1.1.2
          · exact hg a ha j hj r
        · exact hg a ha j hj r
      · exact hg
    · exact hg
  · intro k hk j hj r
    simp [emptyGraph, cell_tab _ hk, emptyTable, cell_tab _ hj] at r

/-- Raw counts every compiled attacker: a route of the compiled graph is raw-attacked
    exactly when its row holds an edge. -/
theorem raw_counts_compiled (d : Docket) (v e : Table) {k : Nat} (hk : k < 64) :
    attackedP (cell (compileP d v e) k) e = true ↔ ∃ j < 64, cell (cell (compileP d v e) k) j = true := by
  rw [attacked_iff]
  constructor
  · rintro ⟨j, hj, r, _⟩; exact ⟨j, hj, r⟩
  · rintro ⟨j, hj, r⟩; exact ⟨j, hj, r, compile_sources_eligible d v e k hk j hj r⟩

/-- P1: raw supported implies projected supported. -/
theorem p1_supported (d : Docket) (e : Table) (g : Graph) (q : Query)
    (h : rawPresentationP d e g q = .Supported) : presentationP d e (labelingP g e) q = .Supported := by
  unfold rawPresentationP at h
  unfold presentationP
  split at h
  · rename_i some
    split at h
    · cases h
    · rename_i none
      obtain ⟨k, _, hk, c⟩ := anyFrom_true.mp some
      have free : attackedP (cell g k) e = false := by
        cases a : attackedP (cell g k) e
        · rfl
        · exact absurd (anyFrom_true.mpr ⟨k, Nat.zero_le _, hk, by rw [c, a]; rfl⟩) none
      have acc : anyFrom 0 (fun k => cell (labelingP g e) k && candidateP d e q k) = true :=
        anyFrom_true.mpr ⟨k, Nat.zero_le _, hk, by rw [unraw_in d e g q hk c free, c]; rfl⟩
      rw [if_pos some, if_pos acc]
  · cases h

/-- P1, contrapositive form: projected contested implies raw contested. -/
theorem p1_contested (d : Docket) (e : Table) (g : Graph) (q : Query)
    (h : presentationP d e (labelingP g e) q = .Contested) : rawPresentationP d e g q = .Contested := by
  unfold presentationP at h
  unfold rawPresentationP
  split at h
  · rename_i some
    split at h
    · cases h
    · rename_i none
      obtain ⟨k, _, hk, c⟩ := anyFrom_true.mp some
      have hit : attackedP (cell g k) e = true := by
        cases a : attackedP (cell g k) e
        · exact absurd (anyFrom_true.mpr ⟨k, Nat.zero_le _, hk,
            by rw [unraw_in d e g q hk c a, c]; rfl⟩) none
        · rfl
      rw [if_pos some, if_pos (anyFrom_true.mpr ⟨k, Nat.zero_le _, hk, by rw [c, hit]; rfl⟩)]
  · cases h

/-- P2: undetermined coincides; both read the same empty-route guard. -/
theorem p2_undetermined (d : Docket) (e : Table) (g : Graph) (q : Query) :
    rawPresentationP d e g q = .Undetermined ↔ presentationP d e (labelingP g e) q = .Undetermined := by
  unfold rawPresentationP presentationP
  split
  · constructor <;> intro h <;> split at h <;> cases h
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- P2, the exact difference: the two disagree exactly when some route is IN and
    some route has an attacker among the eligible nodes. -/
theorem p2_disagree (d : Docket) (e : Table) (g : Graph) (q : Query) :
    rawPresentationP d e g q ≠ presentationP d e (labelingP g e) q ↔
      (∃ k < 64, candidateP d e q k = true ∧ cell (labelingP g e) k = true) ∧
      (∃ k < 64, candidateP d e q k = true ∧ ∃ j < 64, Attacks g e j k) := by
  have inE : (∃ k < 64, candidateP d e q k = true ∧ cell (labelingP g e) k = true) ↔
      anyFrom 0 (fun k => cell (labelingP g e) k && candidateP d e q k) = true := by
    rw [anyFrom_true]
    constructor
    · rintro ⟨k, hk, c, a⟩; exact ⟨k, Nat.zero_le _, hk, by rw [c, a]; rfl⟩
    · rintro ⟨k, _, hk, x⟩; simp only [Bool.and_eq_true] at x; exact ⟨k, hk, x.2, x.1⟩
  have atE : (∃ k < 64, candidateP d e q k = true ∧ ∃ j < 64, Attacks g e j k) ↔
      anyFrom 0 (fun k => candidateP d e q k && attackedP (cell g k) e) = true := by
    rw [anyFrom_true]
    constructor
    · rintro ⟨k, hk, c, j, hj, att⟩
      exact ⟨k, Nat.zero_le _, hk, by rw [c, raw_covers g e hj att]; rfl⟩
    · rintro ⟨k, _, hk, x⟩
      simp only [Bool.and_eq_true] at x
      obtain ⟨j, hj, r, n⟩ := (attacked_iff _ _).mp x.2
      exact ⟨k, hk, x.1, j, hj, n, r⟩
  rw [inE, atE]
  unfold rawPresentationP presentationP
  by_cases some : anyFrom 0 (candidateP d e q) = true
  · rw [if_pos some, if_pos some]
    obtain ⟨k, _, hk, c⟩ := anyFrom_true.mp some
    cases A : anyFrom 0 (fun k => cell (labelingP g e) k && candidateP d e q k) <;>
      cases R : anyFrom 0 (fun k => candidateP d e q k && attackedP (cell g k) e) <;> simp
    have free : attackedP (cell g k) e = false := by
      cases a : attackedP (cell g k) e
      · rfl
      · have := (anyFrom_true (p := fun k => candidateP d e q k && attackedP (cell g k) e)).mpr
          ⟨k, Nat.zero_le _, hk, by rw [c, a]; rfl⟩
        rw [R] at this; cases this
    have := (anyFrom_true (p := fun k => cell (labelingP g e) k && candidateP d e q k)).mpr
      ⟨k, Nat.zero_le _, hk, by rw [unraw_in d e g q hk c free, c]; rfl⟩
    rw [A] at this; cases this
  · rw [if_neg some, if_neg some]
    simp only [ne_eq, not_true_eq_false, false_iff, not_and]
    intro x
    obtain ⟨k, _, hk, y⟩ := anyFrom_true.mp x
    simp only [Bool.and_eq_true] at y
    exact absurd (anyFrom_true.mpr ⟨k, Nat.zero_le _, hk, y.2⟩) some

/-- P2 on the extracted statuses, with coverage a fact: the raw contract and the
    projection disagree exactly when some route is IN and some route has any
    compiled attacker. -/
theorem status_disagree (d : Docket) (q : Query) :
    raw_status d q ≠ status d q ↔
      (∃ k < 64, candidateP d (eligibilityP d (validityP d)) q k = true ∧
        cell (labelingP (compileP d (validityP d) (eligibilityP d (validityP d)))
          (eligibilityP d (validityP d))) k = true) ∧
      (∃ k < 64, candidateP d (eligibilityP d (validityP d)) q k = true ∧
        ∃ j < 64, cell (cell (compileP d (validityP d) (eligibilityP d (validityP d))) k) j = true) := by
  rw [raw_status_eq, status_eq, ne_eq, Result.ok.injEq, ← ne_eq, rawStatusP, statusP]
  rw [p2_disagree]
  refine and_congr Iff.rfl (exists_congr fun k => and_congr_right fun hk =>
    and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨j, hj, att⟩; exact ⟨j, hj, att.2⟩
  · rintro ⟨j, hj, r⟩
    exact ⟨j, hj, compile_sources_eligible _ _ _ k hk j hj r, r⟩

/-! ## The query gadget (RQ37 §6.2, Q1)

The report adds two fresh vertices, `h` attacked by every route and `c`
attacked by `h`, as a disjoint sum of record vertices and presentation
vertices (§10.4). On the lane's 64-slot table the substitute is two slots
outside the node set that the compiler leaves without edges, extended with
exactly the gadget edges: each route attacks `h`, `h` attacks `c`, no
self-attack, nothing out of either. No Rust node is built; a materialized node
would occupy a slot a record could address. The empty-route case is decided
first, as the lane's guard does; the gadget alone would then read OUT. -/

def gadgetGraph (g : Graph) (routes : Table) (h c : Nat) : Graph :=
  tab (fun k => if k = h then routes else if k = c then tab (fun j => decide (j = h)) else cell g k)

def gadgetNodes (n : Table) (h c : Nat) : Table :=
  tab (fun k => cell n k || decide (k = h) || decide (k = c))

/-- The sealing hypotheses: two distinct slots outside the nodes, no edge out of either. -/
def Sealed (g : Graph) (n : Table) (h c : Nat) : Prop :=
  h < 64 ∧ c < 64 ∧ h ≠ c ∧ cell n h = false ∧ cell n c = false ∧
    ∀ k < 64, cell (cell g k) h = false ∧ cell (cell g k) c = false

private theorem gadget_agree (g : Graph) (n routes : Table) {h c : Nat} (s : Sealed g n h c) :
    Closed (gadgetGraph g routes h c) (fun k => k ≠ h ∧ k ≠ c) ∧
      Agree (gadgetGraph g routes h c) (gadgetNodes n h c) g n (fun k => k ≠ h ∧ k ≠ c) := by
  obtain ⟨_, _, _, _, _, free⟩ := s
  refine ⟨fun k hk bk j hj r => ?_, fun k hk bk => ?_⟩
  · simp only [gadgetGraph, cell_tab _ hk, if_neg bk.1, if_neg bk.2] at r
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e; rw [(free k hk).1] at r; cases r
    · subst e; rw [(free k hk).2] at r; cases r
  · simp [gadgetGraph, gadgetNodes, cell_tab _ hk, bk.1, bk.2]

/-- Q1, conservation: every original slot keeps its IN and OUT label. -/
theorem q1_conservative (g : Graph) (n routes : Table) {h c : Nat} (s : Sealed g n h c) :
    ∀ k < 64, k ≠ h → k ≠ c →
      cell (labelingP (gadgetGraph g routes h c) (gadgetNodes n h c)) k = cell (labelingP g n) k ∧
      cell (rejectedP (gadgetGraph g routes h c) (gadgetNodes n h c)
        (labelingP (gadgetGraph g routes h c) (gadgetNodes n h c))) k =
        cell (rejectedP g n (labelingP g n)) k := by
  obtain ⟨closed, agree⟩ := gadget_agree g n routes s
  exact fun k hk a b => ⟨restrict_in closed agree k hk ⟨a, b⟩, restrict_out closed agree k hk ⟨a, b⟩⟩

/-- Q1, the readout: `c` is IN exactly when some route among the nodes is IN. -/
theorem q1_readout (g : Graph) (n routes : Table) {h c : Nat} (s : Sealed g n h c)
    (inside : Le routes n) :
    cell (labelingP (gadgetGraph g routes h c) (gadgetNodes n h c)) c =
      anyFrom 0 (fun k => cell (labelingP g n) k && cell routes k) := by
  have cons := q1_conservative g n routes s
  obtain ⟨hh, hc, hne, nh, nc, _⟩ := s
  set G := gadgetGraph g routes h c
  set N := gadgetNodes n h c
  have Nc : cell N c = true := by simp [N, gadgetNodes, cell_tab _ hc]
  have Nh : cell N h = true := by simp [N, gadgetNodes, cell_tab _ hh]
  have rowc : cell G c = tab (fun j => decide (j = h)) := by
    simp [G, gadgetGraph, cell_tab _ hc, Ne.symm hne]
  have rowh : cell G h = routes := by simp [G, gadgetGraph, cell_tab _ hh]
  apply Bool.eq_iff_iff.mpr
  rw [← labeling_fix G N, char_cell _ _ _ hc, Nc, Bool.true_and, defended_iff, anyFrom_true]
  constructor
  · intro d
    have dh := d h hh (by rw [rowc, cell_tab _ hh]; simp) Nh
    simp only [beatenTabP, cell_tab _ hh, beaten_iff, rowh] at dh
    obtain ⟨r, hr, rr, lr⟩ := dh
    have rh : r ≠ h := fun e => by subst e; rw [inside r hr rr] at nh; cases nh
    have rc : r ≠ c := fun e => by subst e; rw [inside r hr rr] at nc; cases nc
    exact ⟨r, Nat.zero_le _, hr, by rw [← (cons r hr rh rc).1, lr, rr]; rfl⟩
  · rintro ⟨r, _, hr, x⟩ j hj rj _
    simp only [Bool.and_eq_true] at x
    rw [rowc, cell_tab _ hj, decide_eq_true_eq] at rj
    subst rj
    simp only [beatenTabP, cell_tab _ hh, beaten_iff, rowh]
    have rh : r ≠ j := fun e => by subst e; rw [inside r hr x.2] at nh; cases nh
    have rc : r ≠ c := fun e => by subst e; rw [inside r hr x.2] at nc; cases nc
    exact ⟨r, hr, x.2, by rw [(cons r hr rh rc).1]; exact x.1⟩

/-- Q1 over the lane's projection: with the routes of a query and the empty-route
    guard decided first, `presentationP` is the gadget's readout of `c`. -/
theorem q1_presentation (d : Docket) (e : Table) (g : Graph) (q : Query) {h c : Nat}
    (s : Sealed g e h c) :
    presentationP d e (labelingP g e) q =
      if anyFrom 0 (candidateP d e q) then
        (if cell (labelingP (gadgetGraph g (tab (candidateP d e q)) h c) (gadgetNodes e h c)) c
          then .Supported else .Contested)
      else .Undetermined := by
  have inside : Le (tab (candidateP d e q)) e := fun k hk x => by
    rw [cell_tab _ hk] at x; exact candidate_eligible x
  rw [q1_readout g e _ s inside, presentationP]
  congr 2

/-- Q1's empty case: with no route `h` is IN and `c` OUT; only the prior guard
    reads it as undetermined. -/
theorem q1_empty (g : Graph) (n routes : Table) {h c : Nat} (s : Sealed g n h c)
    (none : ∀ k < 64, cell routes k = false) :
    cell (labelingP (gadgetGraph g routes h c) (gadgetNodes n h c)) h = true ∧
      cell (rejectedP (gadgetGraph g routes h c) (gadgetNodes n h c)
        (labelingP (gadgetGraph g routes h c) (gadgetNodes n h c))) c = true := by
  obtain ⟨hh, hc, hne, _, _, _⟩ := s
  have hin : cell (labelingP (gadgetGraph g routes h c) (gadgetNodes n h c)) h = true := by
    apply unattacked_in _ _ hh (by simp [gadgetNodes, cell_tab _ hh])
    intro j hj att
    have := att.2
    simp [gadgetGraph, cell_tab _ hh, none j hj] at this
  refine ⟨hin, ?_⟩
  simp only [rejectedP, cell_tab _ hc, Bool.and_eq_true, beaten_iff]
  refine ⟨by simp [gadgetNodes, cell_tab _ hc], h, hh, ?_, hin⟩
  simp [gadgetGraph, cell_tab _ hc, Ne.symm hne, cell_tab _ hh]

/-! ## Checked label proofs (RQ42, graph-relative)

A `Proof` marks a slot `Accepted`, `Rejected` or `Unresolved`, or leaves it
`Unmarked`, which claims nothing (it is not UNDEC). `order` is proof order,
never strength; `reason` names one attacker; 255 names nothing. The checker
is a conjunction of per-slot obligations over the supplied graph and node
set, rows masked by the nodes as `defendedP` masks them, with no position
uniqueness: an accepted slot has every node attacker rejected and earlier, a
rejected slot one accepted earlier attacker, an unresolved slot one
unresolved attacker and every node attacker rejected or unresolved. Nothing
here reads a docket, validity, eligibility or compilation; no status reads a
proof. -/

instance : Inhabited Mark := ⟨.Unmarked⟩

deriving instance DecidableEq for argument.Mark

def markIsP (want held : Mark) : Bool :=
  match want, held with
  | .Unmarked, .Unmarked => true
  | .Accepted, .Accepted => true
  | .Rejected, .Rejected => true
  | .Unresolved, .Unresolved => true
  | _, _ => false

def earlierP (c : Proof) (b a : Nat) : Bool := decide ((cell c.order b).val < (cell c.order a).val)

def downP (c : Proof) (k a : Nat) : Bool :=
  match cell c.marks k with
  | .Rejected => earlierP c k a
  | _ => false

def settledP : Mark → Bool
  | .Rejected => true
  | .Unresolved => true
  | _ => false

def pointedP (g : Graph) (n : Table) (c : Proof) (a : Nat) (want : Mark) : Bool :=
  decide ((cell c.reason a).val < 64) && cell (cell g a) (cell c.reason a).val &&
    cell n (cell c.reason a).val && markIsP want (cell c.marks (cell c.reason a).val)

def answeredP (row n : Table) (c : Proof) (a : Nat) : Bool :=
  !anyFrom 0 (fun k => cell row k && cell n k && !downP c k a)

def boundedP (row n : Table) (c : Proof) : Bool :=
  !anyFrom 0 (fun k => cell row k && cell n k && !settledP (cell c.marks k))

def obligationP (g : Graph) (n : Table) (c : Proof) (a : Nat) : Bool :=
  match cell c.marks a with
  | .Unmarked => decide (cell c.order a = 255#u8) && decide (cell c.reason a = 255#u8)
  | .Accepted => !decide (cell c.order a = 255#u8) && decide (cell c.reason a = 255#u8) &&
      cell n a && answeredP (cell g a) n c a
  | .Rejected => !decide (cell c.order a = 255#u8) && !decide (cell c.reason a = 255#u8) &&
      cell n a && pointedP g n c a .Accepted && earlierP c (cell c.reason a).val a
  | .Unresolved => decide (cell c.order a = 255#u8) && !decide (cell c.reason a = 255#u8) &&
      cell n a && pointedP g n c a .Unresolved && boundedP (cell g a) n c

def certifiedP (g : Graph) (n : Table) (c : Proof) : Bool :=
  !anyFrom 0 (fun a => !obligationP g n c a)

private theorem earlier_eq (c : Proof) (b a : U8) (hb : b.val < 64) (ha : a.val < 64) :
    earlier c b a = ok (earlierP c b.val a.val) := by
  unfold earlier earlierP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 b hb), index_cast _ _ (lt64 a ha), u8_lt]

private theorem pointed_eq (g : Graph) (n : Table) (c : Proof) (a : U8) (ha : a.val < 64)
    (want : Mark) : pointed g n c a want = ok (pointedP g n c a.val want) := by
  unfold pointed pointedP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 a ha)]
  by_cases h : (cell c.reason a.val).val < 64
  · simp only [not_ge_64 _ h, if_false, index_cast _ _ (lt64 _ h), h, decide_true, Bool.true_and]
    cases cell (cell g a.val) (cell c.reason a.val).val
    · simp
    · cases cell n (cell c.reason a.val).val
      · simp
      · simp only [Bool.true_and]
        cases want <;> cases cell c.marks (cell c.reason a.val).val <;> rfl
  · simp [ge_64 (cell c.reason a.val) (by omega), h]

private theorem pointed_lt {g : Graph} {n : Table} {c : Proof} {a : Nat} {want : Mark}
    (h : pointedP g n c a want = true) : (cell c.reason a).val < 64 := by
  simp only [pointedP, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1

private theorem answered_eq (row n : Table) (c : Proof) (a : U8) (ha : a.val < 64) :
    answered row n c a 0#u8 = ok (answeredP row n c a.val) := by
  have loop := search_loop (answered row n c a) (fun k => cell row k && cell n k && !downP c k a.val)
    false
    (fun i h => by rw [answered, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [answered]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases m : cell c.marks i.val <;>
        simp only [downP, m, earlier_eq c i a h ha, bind_tc_ok] <;>
        cases cell row i.val <;> cases cell n i.val <;> simp)
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  simp [answeredP]

private theorem bounded_eq (row n : Table) (c : Proof) :
    bounded row n c 0#u8 = ok (boundedP row n c) := by
  have loop := search_loop (bounded row n c) (fun k => cell row k && cell n k && !settledP (cell c.marks k))
    false
    (fun i h => by rw [bounded, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [bounded]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
      cases m : cell c.marks i.val <;>
        simp only [settledP, bind_tc_ok] <;>
        cases cell row i.val <;> cases cell n i.val <;> simp)
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  simp [boundedP]

private theorem obligation_eq (g : Graph) (n : Table) (c : Proof) (a : U8) (ha : a.val < 64) :
    obligation g n c a = ok (obligationP g n c a.val) := by
  unfold obligation obligationP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 a ha)]
  by_cases o : cell c.order a.val = 255#u8 <;> by_cases r : cell c.reason a.val = 255#u8 <;>
    cases m : cell c.marks a.val <;> cases cell n a.val <;>
    simp [o, r, answered_eq _ _ _ _ ha, bounded_eq, pointed_eq _ _ _ _ ha]
  all_goals
    cases e : pointedP g n c a.val _
    · simp
    · simp [earlier_eq c _ a (pointed_lt e) ha]

theorem certified_eq (g : Graph) (n : Table) (c : Proof) :
    certified g n c = ok (certifiedP g n c) := by
  have loop := search_loop (certified_from g n c) (fun k => !obligationP g n c k) false
    (fun i h => by rw [certified_from, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [certified_from]
      simp only [not_ge_64 i h, if_false, obligation_eq _ _ _ _ h, bind_tc_ok]
      cases obligationP g n c i.val <;> simp)
    64 0#u8 (by rw [v0])
  unfold certified
  rw [loop, v0]
  simp [certifiedP]

private theorem not_any {p : Nat → Bool} :
    (!anyFrom 0 p) = true ↔ ∀ k < 64, p k = false := by
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro h k hk
    cases e : p k
    · rfl
    · exact absurd (anyFrom_true.mpr ⟨k, Nat.zero_le _, hk, e⟩) h
  · intro h e
    obtain ⟨k, _, hk, x⟩ := anyFrom_true.mp e
    rw [h k hk] at x; cases x

private theorem certified_iff (g : Graph) (n : Table) (c : Proof) :
    certifiedP g n c = true ↔ ∀ a < 64, obligationP g n c a = true := by
  unfold certifiedP
  rw [not_any]
  exact forall_congr' fun a => forall_congr' fun _ => by simp

private theorem obligation_accepted {g : Graph} {n : Table} {c : Proof} {a : Nat}
    (h : obligationP g n c a = true) (m : cell c.marks a = .Accepted) :
    cell n a = true ∧ ∀ k < 64, cell (cell g a) k = true → cell n k = true →
      cell c.marks k = .Rejected ∧ (cell c.order k).val < (cell c.order a).val := by
  simp only [obligationP, m, Bool.and_eq_true, answeredP] at h
  obtain ⟨⟨_, na⟩, ans⟩ := h
  refine ⟨na, fun k hk r nk => ?_⟩
  have d := (not_any.mp ans) k hk
  simp only [r, nk, Bool.true_and, Bool.not_eq_false'] at d
  unfold downP at d
  split at d
  · rename_i e; exact ⟨e, by simpa [earlierP] using d⟩
  · cases d

private theorem obligation_rejected {g : Graph} {n : Table} {c : Proof} {a : Nat}
    (h : obligationP g n c a = true) (m : cell c.marks a = .Rejected) :
    cell n a = true ∧ (cell c.reason a).val < 64 ∧ cell (cell g a) (cell c.reason a).val = true ∧
      cell n (cell c.reason a).val = true ∧ cell c.marks (cell c.reason a).val = .Accepted ∧
      (cell c.order (cell c.reason a).val).val < (cell c.order a).val := by
  simp only [obligationP, m, Bool.and_eq_true, pointedP, earlierP, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, na⟩, ⟨⟨lt, ga⟩, nr⟩, mr⟩, e⟩ := h
  refine ⟨na, lt, ga, nr, ?_, e⟩
  revert mr; unfold markIsP; split <;> simp_all

private theorem obligation_unresolved {g : Graph} {n : Table} {c : Proof} {a : Nat}
    (h : obligationP g n c a = true) (m : cell c.marks a = .Unresolved) :
    cell n a = true ∧ (cell c.reason a).val < 64 ∧ cell (cell g a) (cell c.reason a).val = true ∧
      cell n (cell c.reason a).val = true ∧ cell c.marks (cell c.reason a).val = .Unresolved ∧
      ∀ k < 64, cell (cell g a) k = true → cell n k = true →
        cell c.marks k = .Rejected ∨ cell c.marks k = .Unresolved := by
  simp only [obligationP, m, Bool.and_eq_true, pointedP, boundedP, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, na⟩, ⟨⟨lt, ga⟩, nr⟩, mr⟩, bd⟩ := h
  refine ⟨na, lt, ga, nr, ?_, fun k hk r nk => ?_⟩
  · revert mr; unfold markIsP; split <;> simp_all
  · have d := (not_any.mp bd) k hk
    simp only [r, nk, Bool.true_and, Bool.not_eq_false'] at d
    revert d; unfold settledP; split <;> simp_all

private theorem in_out_P (g : Graph) (n : Table) :
    ∀ a < 64, ¬ (cell (labelingP g n) a = true ∧ cell (rejectedP g n (labelingP g n)) a = true) :=
  in_out_disjoint g n (labeling_eq g n) (rejected_eq g n _)

private theorem rejected_iff (g : Graph) (n acc : Table) {a : Nat} (ha : a < 64) :
    cell (rejectedP g n acc) a = true ↔
      cell n a = true ∧ ∃ j < 64, cell (cell g a) j = true ∧ cell acc j = true := by
  simp only [rejectedP, cell_tab _ ha, Bool.and_eq_true, beaten_iff]

private theorem sound_ordered (g : Graph) (n : Table) (c : Proof) (h : certifiedP g n c = true) :
    ∀ N, ∀ a < 64, (cell c.order a).val = N →
      (cell c.marks a = .Accepted → cell (labelingP g n) a = true) ∧
      (cell c.marks a = .Rejected → cell (rejectedP g n (labelingP g n)) a = true) := by
  have ob := (certified_iff g n c).mp h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a ha hN
    refine ⟨fun m => ?_, fun m => ?_⟩
    · obtain ⟨na, all⟩ := obligation_accepted (ob a ha) m
      rw [← labeling_fix g n, char_iff g n _ (labeling_nodes g n) ha]
      refine ⟨na, fun b hb att => ?_⟩
      obtain ⟨mb, lt⟩ := all b hb att.2 att.1
      have out := (ih _ (by omega) b hb rfl).2 mb
      obtain ⟨_, j, hj, r, l⟩ := (rejected_iff g n _ hb).mp out
      exact ⟨j, hj, l, labeling_nodes g n j hj l, r⟩
    · obtain ⟨na, lt, ga, _, mr, e⟩ := obligation_rejected (ob a ha) m
      have l := (ih _ (by omega) _ lt rfl).1 mr
      exact (rejected_iff g n _ ha).mpr ⟨na, _, lt, ga, l⟩

/-- Theorem A, IN: an accepted certificate marks `Accepted` only grounded IN nodes. -/
theorem certified_accepted (g : Graph) (n : Table) (c : Proof) (h : certifiedP g n c = true) :
    ∀ a < 64, cell c.marks a = .Accepted → cell (labelingP g n) a = true :=
  fun a ha m => (sound_ordered g n c h _ a ha rfl).1 m

/-- Theorem A, OUT: an accepted certificate marks `Rejected` only grounded OUT nodes. -/
theorem certified_rejected (g : Graph) (n : Table) (c : Proof) (h : certifiedP g n c = true) :
    ∀ a < 64, cell c.marks a = .Rejected → cell (rejectedP g n (labelingP g n)) a = true :=
  fun a ha m => (sound_ordered g n c h _ a ha rfl).2 m

private theorem iterate_below (g : Graph) (n : Table) (m : Nat) :
    Le ((charP g n)^[m] emptyTable) (labelingP g n) :=
  iter_least _ (char_monotone g n) _ (by rw [labeling_fix]; exact Le_refl _) m

private theorem core_outside (g : Graph) (n : Table) (c : Proof) (h : certifiedP g n c = true) :
    ∀ m, ∀ k < 64, cell c.marks k = .Unresolved → cell ((charP g n)^[m] emptyTable) k = false := by
  have ob := (certified_iff g n c).mp h
  intro m
  induction m with
  | zero => intro k hk _; simp [emptyTable, cell_tab _ hk]
  | succ m ih =>
    intro k hk mk
    rw [Function.iterate_succ_apply']
    cases e : cell (charP g n ((charP g n)^[m] emptyTable)) k
    · rfl
    · exfalso
      rw [char_iff g n _ (iterates_nodes g n m) hk] at e
      obtain ⟨_, lt, ga, nr, mr, _⟩ := obligation_unresolved (ob k hk) mk
      obtain ⟨j, hj, sj, nj, gj⟩ := e.2 _ lt ⟨nr, ga⟩
      obtain ⟨_, _, _, _, _, bd⟩ := obligation_unresolved (ob _ lt) mr
      rcases bd j hj gj nj with mj | mj
      · exact in_out_P g n j hj ⟨iterate_below g n m j hj sj, certified_rejected g n c h j hj mj⟩
      · rw [ih j hj mj] at sj; cases sj

/-- Theorem B: an accepted certificate marks `Unresolved` only nodes that are
    neither grounded IN nor grounded OUT. -/
theorem certified_unresolved (g : Graph) (n : Table) (c : Proof) (h : certifiedP g n c = true) :
    ∀ a < 64, cell c.marks a = .Unresolved →
      cell n a = true ∧ cell (labelingP g n) a = false ∧
        cell (rejectedP g n (labelingP g n)) a = false := by
  have ob := (certified_iff g n c).mp h
  have notIn : ∀ a < 64, cell c.marks a = .Unresolved → cell (labelingP g n) a = false := by
    intro a ha m
    have := core_outside g n c h 64 a ha m
    unfold labelingP; rw [iterG_iter]; exact this
  intro a ha m
  obtain ⟨na, _, _, _, _, bd⟩ := obligation_unresolved (ob a ha) m
  refine ⟨na, notIn a ha m, ?_⟩
  cases e : cell (rejectedP g n (labelingP g n)) a
  · rfl
  · exfalso
    obtain ⟨_, j, hj, r, l⟩ := (rejected_iff g n _ ha).mp e
    rcases bd j hj r (labeling_nodes g n j hj l) with mj | mj
    · exact in_out_P g n j hj ⟨l, certified_rejected g n c h j hj mj⟩
    · rw [notIn j hj mj] at l; cases l

/-- Projected supported from a proof: an accepted certificate marking a route
    `Accepted` gives `.Supported`. -/
theorem certified_supported (d : Docket) (e : Table) (g : Graph) (q : Query) (c : Proof)
    (h : certifiedP g e c = true) {r : Nat} (hr : r < 64) (route : candidateP d e q r = true)
    (m : cell c.marks r = .Accepted) : presentationP d e (labelingP g e) q = .Supported := by
  have l := certified_accepted g e c h r hr m
  unfold presentationP
  rw [if_pos (anyFrom_true.mpr ⟨r, Nat.zero_le _, hr, route⟩),
    if_pos (anyFrom_true.mpr ⟨r, Nat.zero_le _, hr, by rw [l, route]; rfl⟩)]

/-- Projected contested from a proof: a nonempty route set every member of which
    the certificate marks `Rejected` or `Unresolved` gives `.Contested`. -/
theorem certified_contested (d : Docket) (e : Table) (g : Graph) (q : Query) (c : Proof)
    (h : certifiedP g e c = true) (some : ∃ r < 64, candidateP d e q r = true)
    (all : ∀ r < 64, candidateP d e q r = true →
      cell c.marks r = .Rejected ∨ cell c.marks r = .Unresolved) :
    presentationP d e (labelingP g e) q = .Contested := by
  obtain ⟨r, hr, route⟩ := some
  unfold presentationP
  rw [if_pos (anyFrom_true.mpr ⟨r, Nat.zero_le _, hr, route⟩), if_neg]
  intro x
  obtain ⟨k, _, hk, y⟩ := anyFrom_true.mp x
  simp only [Bool.and_eq_true] at y
  rcases all k hk y.2 with mk | mk
  · exact in_out_P g e k hk ⟨y.1, certified_rejected g e c h k hk mk⟩
  · have := (certified_unresolved g e c h k hk mk).2.1
    rw [y.1] at this; cases this

private theorem anyFrom_congr {p q : Nat → Bool} (h : ∀ k < 64, p k = q k) :
    anyFrom 0 p = anyFrom 0 q := by
  apply Bool.eq_iff_iff.mpr
  rw [anyFrom_true, anyFrom_true]
  constructor
  · rintro ⟨k, l, hk, x⟩; exact ⟨k, l, hk, by rw [← h k hk]; exact x⟩
  · rintro ⟨k, l, hk, x⟩; exact ⟨k, l, hk, by rw [h k hk]; exact x⟩

/-- An obligation reads its slot's node cell, its row, and the node cells of
    that row's attackers only. -/
private theorem obligation_congr {g g' : Graph} {n n' : Table} (c : Proof) {a : Nat}
    (row : cell g a = cell g' a) (na : cell n a = cell n' a)
    (att : ∀ k < 64, cell (cell g a) k = true → cell n k = cell n' k) :
    obligationP g n c a = obligationP g' n' c a := by
  have rows : ∀ k < 64, (cell (cell g a) k && cell n k) = (cell (cell g' a) k && cell n' k) := by
    intro k hk
    rw [← row]
    cases r : cell (cell g a) k
    · rfl
    · rw [att k hk r]
  have pointed : ∀ w, pointedP g n c a w = pointedP g' n' c a w := by
    intro w
    unfold pointedP
    by_cases hr : (cell c.reason a).val < 64
    · rw [← row]
      cases e : cell (cell g a) (cell c.reason a).val
      · simp
      · rw [att _ hr e]
    · simp [hr]
  have ans : answeredP (cell g a) n c a = answeredP (cell g' a) n' c a := by
    unfold answeredP
    congr 1
    exact anyFrom_congr fun k hk => by rw [rows k hk]
  have bnd : boundedP (cell g a) n c = boundedP (cell g' a) n' c := by
    unfold boundedP
    congr 1
    exact anyFrom_congr fun k hk => by rw [rows k hk]
  unfold obligationP
  rw [na, ans, bnd, pointed, pointed]

/-- Theorem H: under growth, an accepted certificate every marked slot of which
    lies outside the affected region is accepted verbatim on the grown graph. -/
theorem certified_outside (og g : Graph) (on n : Table) (grow_n : Le on n)
    (grow_g : ∀ k < 64, Le (cell og k) (cell g k)) (c : Proof) (h : certifiedP og on c = true)
    (outside : ∀ a < 64, cell c.marks a ≠ .Unmarked → cell (affectedP og on g n) a = false) :
    certifiedP g n c = true := by
  obtain ⟨closed, agree⟩ := outside_closed_agree og g on n grow_n grow_g
  have ob := (certified_iff og on c).mp h
  refine (certified_iff g n c).mpr fun a ha => ?_
  by_cases m : cell c.marks a = .Unmarked
  · have := ob a ha
    simp only [obligationP, m] at this ⊢
    exact this
  · have b := outside a ha m
    rw [obligation_congr c (agree a ha b).2 (agree a ha b).1
      (fun k hk r => (agree k hk (closed a ha b k hk r)).1)]
    exact ob a ha

/-! ### Completeness: the stage proof

A closed form, not a lowered generator: marks from `labelingP` and
`rejectedP`; an IN node at its least iterate stage `s` has order `2s - 2`, an
OUT node beaten first at stage `t` has order `2t - 1` and as reason the
least-slot attacker in that stage; an UNDEC node has as reason its least-slot
UNDEC node attacker. -/

/-- The least `m` in `i ..< i + f` with `p m`, else `i + f`. -/
def seekP (p : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | f + 1 => if p i then i else seekP p (i + 1) f

private theorem seek_none (p : Nat → Bool) :
    ∀ f i m, i ≤ m → m < seekP p i f → p m = false := by
  intro f
  induction f with
  | zero => intro i m h l; simp [seekP] at l; omega
  | succ f ih =>
    intro i m h l
    simp only [seekP] at l
    split at l
    · omega
    · rename_i pi
      by_cases e : m = i
      · subst e; simpa using pi
      · exact ih (i + 1) m (by omega) l

private theorem seek_some (p : Nat → Bool) :
    ∀ f i m, i ≤ m → m < i + f → p m = true → p (seekP p i f) = true := by
  intro f
  induction f with
  | zero => intro i m h l _; omega
  | succ f ih =>
    intro i m h l pm
    simp only [seekP]
    split
    · assumption
    · rename_i pi
      have : m ≠ i := fun e => by subst e; simp_all
      exact ih (i + 1) m (by omega) (by omega) pm

/-- The least witness lies at or below every witness. -/
private theorem seek_le (p : Nat → Bool) (f i m : Nat) (h : i ≤ m) (pm : p m = true) :
    seekP p i f ≤ m := by
  by_contra l
  rw [seek_none p f i m h (by omega)] at pm
  cases pm

def byteP (x : Nat) : U8 := ⟨BitVec.ofNat _ x⟩

private theorem byte_val {x : Nat} (h : x < 256) : (byteP x).val = x := by
  simp only [byteP, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa using h)

private theorem byte_ne {x : Nat} (h : x < 255) : byteP x ≠ 255#u8 := by
  intro e
  have := congrArg UScalar.val e
  rw [byte_val (by omega)] at this
  simp at this; omega

/-- `I m`, the `m`-th iterate from the empty table. -/
abbrev stageTab (g : Graph) (n : Table) (m : Nat) : Table := (charP g n)^[m] emptyTable

def stageP (g : Graph) (n : Table) (a : Nat) : Nat := seekP (fun m => cell (stageTab g n m) a) 0 65

def beatP (g : Graph) (n : Table) (a : Nat) : Nat :=
  seekP (fun m => beatenP (cell g a) (stageTab g n m)) 0 65

def undecP (g : Graph) (n : Table) (k : Nat) : Bool :=
  cell n k && !cell (labelingP g n) k && !cell (rejectedP g n (labelingP g n)) k

def stageMarkP (g : Graph) (n : Table) (k : Nat) : Mark :=
  if cell (labelingP g n) k then .Accepted
  else if cell (rejectedP g n (labelingP g n)) k then .Rejected
  else if cell n k then .Unresolved else .Unmarked

def stageOrderP (g : Graph) (n : Table) (k : Nat) : U8 :=
  if cell (labelingP g n) k then byteP (2 * stageP g n k - 2)
  else if cell (rejectedP g n (labelingP g n)) k then byteP (2 * beatP g n k - 1)
  else 255#u8

def stageReasonP (g : Graph) (n : Table) (k : Nat) : U8 :=
  if cell (labelingP g n) k then 255#u8
  else if cell (rejectedP g n (labelingP g n)) k then
    byteP (seekP (fun j => cell (cell g k) j && cell (stageTab g n (beatP g n k)) j) 0 64)
  else if cell n k then byteP (seekP (fun j => cell (cell g k) j && undecP g n j) 0 64)
  else 255#u8

/-- The full stage proof of a graph. -/
def stageProofP (g : Graph) (n : Table) : Proof :=
  ⟨tab (stageMarkP g n), tab (stageOrderP g n), tab (stageReasonP g n)⟩

private theorem labeling_top (g : Graph) (n : Table) : labelingP g n = stageTab g n 64 := by
  unfold labelingP; rw [iterG_iter]

private theorem stage_zero (g : Graph) (n : Table) {k : Nat} (hk : k < 64) :
    cell (stageTab g n 0) k = false := by
  simp [stageTab, emptyTable, cell_tab _ hk]

/-- An IN node enters at a stage in `1..64`, and not before. -/
private theorem stage_in (g : Graph) (n : Table) {a : Nat} (ha : a < 64)
    (l : cell (labelingP g n) a = true) :
    cell (stageTab g n (stageP g n a)) a = true ∧ 1 ≤ stageP g n a ∧ stageP g n a ≤ 64 := by
  have top : cell (stageTab g n 64) a = true := by rw [← labeling_top]; exact l
  have hit := seek_some (fun m => cell (stageTab g n m) a) 65 0 64 (by omega) (by omega) top
  have le := seek_le (fun m => cell (stageTab g n m) a) 65 0 64 (by omega) top
  refine ⟨hit, ?_, le⟩
  by_contra z
  have : stageP g n a = 0 := by omega
  unfold stageP at this
  rw [this, stage_zero g n ha] at hit
  cases hit

private theorem beat_out (g : Graph) (n : Table) {a : Nat} (ha : a < 64)
    (o : cell (rejectedP g n (labelingP g n)) a = true) :
    beatenP (cell g a) (stageTab g n (beatP g n a)) = true ∧ 1 ≤ beatP g n a ∧ beatP g n a ≤ 64 := by
  have top : beatenP (cell g a) (stageTab g n 64) = true := by
    rw [← labeling_top]
    simp only [rejectedP, cell_tab _ ha, Bool.and_eq_true] at o
    exact o.2
  have hit := seek_some (fun m => beatenP (cell g a) (stageTab g n m)) 65 0 64 (by omega) (by omega) top
  have le := seek_le (fun m => beatenP (cell g a) (stageTab g n m)) 65 0 64 (by omega) top
  refine ⟨hit, ?_, le⟩
  by_contra z
  have : beatP g n a = 0 := by omega
  unfold beatP at this
  rw [this] at hit
  obtain ⟨j, hj, _, x⟩ := (beaten_iff _ _).mp hit
  rw [stage_zero g n hj] at x
  cases x

/-- An UNDEC node has an UNDEC node attacker. -/
private theorem undec_attacked (g : Graph) (n : Table) {a : Nat} (ha : a < 64)
    (u : undecP g n a = true) : ∃ b < 64, cell (cell g a) b = true ∧ undecP g n b = true := by
  simp only [undecP, Bool.and_eq_true, Bool.not_eq_true'] at u
  obtain ⟨⟨na, la⟩, oa⟩ := u
  have nd : ¬ Defends g n (labelingP g n) a := by
    intro d
    have := (char_iff g n _ (labeling_nodes g n) ha).mpr ⟨na, d⟩
    rw [labeling_fix, la] at this; cases this
  simp only [Defends, not_forall, not_exists, not_and] at nd
  obtain ⟨b, hb, att, free⟩ := nd
  refine ⟨b, hb, att.2, ?_⟩
  simp only [undecP, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨att.1, ?_⟩, ?_⟩
  · cases lb : cell (labelingP g n) b
    · rfl
    · rw [(rejected_iff g n _ ha).mpr ⟨na, b, hb, att.2, lb⟩] at oa; cases oa
  · cases ob : cell (rejectedP g n (labelingP g n)) b
    · rfl
    · obtain ⟨_, j, hj, r, l⟩ := (rejected_iff g n _ hb).mp ob
      exact (free j hj l ⟨labeling_nodes g n j hj l, r⟩).elim

private theorem stage_cells (g : Graph) (n : Table) {k : Nat} (hk : k < 64) :
    cell (stageProofP g n).marks k = stageMarkP g n k ∧
      cell (stageProofP g n).order k = stageOrderP g n k ∧
      cell (stageProofP g n).reason k = stageReasonP g n k :=
  ⟨cell_tab _ hk, cell_tab _ hk, cell_tab _ hk⟩

/-- The stage proof's marks are the three-way grounded labels. -/
theorem stage_exact (g : Graph) (n : Table) : ∀ a < 64,
    (cell (stageProofP g n).marks a = .Accepted ↔ cell (labelingP g n) a = true) ∧
    (cell (stageProofP g n).marks a = .Rejected ↔
      cell (rejectedP g n (labelingP g n)) a = true) ∧
    (cell (stageProofP g n).marks a = .Unresolved ↔ undecP g n a = true) := by
  intro a ha
  have dj := in_out_P g n a ha
  rw [(stage_cells g n ha).1]
  simp only [stageMarkP, undecP]
  revert dj
  cases cell (labelingP g n) a <;> cases cell (rejectedP g n (labelingP g n)) a <;>
    cases cell n a <;> simp

private theorem stage_accepted_order (g : Graph) (n : Table) {a : Nat} (ha : a < 64)
    (l : cell (labelingP g n) a = true) :
    (cell (stageProofP g n).order a).val = 2 * stageP g n a - 2 := by
  rw [(stage_cells g n ha).2.1, stageOrderP, if_pos l, byte_val]
  have := (stage_in g n ha l).2.2; omega

private theorem stage_rejected_order (g : Graph) (n : Table) {a : Nat} (ha : a < 64)
    (l : cell (labelingP g n) a = false) (o : cell (rejectedP g n (labelingP g n)) a = true) :
    (cell (stageProofP g n).order a).val = 2 * beatP g n a - 1 := by
  rw [(stage_cells g n ha).2.1, stageOrderP, if_neg (by simp [l]), if_pos o, byte_val]
  have := (beat_out g n ha o).2.2; omega

private theorem stage_mark_in (g : Graph) (n : Table) {k : Nat} (hk : k < 64)
    (l : cell (labelingP g n) k = true) : cell (stageProofP g n).marks k = .Accepted :=
  (stage_exact g n k hk).1.mpr l

private theorem stage_mark_out (g : Graph) (n : Table) {k : Nat} (hk : k < 64)
    (o : cell (rejectedP g n (labelingP g n)) k = true) :
    cell (stageProofP g n).marks k = .Rejected :=
  (stage_exact g n k hk).2.1.mpr o

private theorem stage_mark_undec (g : Graph) (n : Table) {k : Nat} (hk : k < 64)
    (u : undecP g n k = true) : cell (stageProofP g n).marks k = .Unresolved :=
  (stage_exact g n k hk).2.2.mpr u

/-- Completeness: the stage proof of every graph is accepted. -/
theorem stage_certified (g : Graph) (n : Table) : certifiedP g n (stageProofP g n) = true := by
  refine (certified_iff _ _ _).mpr fun a ha => ?_
  obtain ⟨cm, co, cr⟩ := stage_cells g n ha
  have dj := in_out_P g n a ha
  unfold obligationP
  rw [cm]
  cases la : cell (labelingP g n) a
  · cases oa : cell (rejectedP g n (labelingP g n)) a
    · cases na : cell n a
      · -- not a node: unmarked, padded
        simp [stageMarkP, la, oa, na, co, cr, stageOrderP, stageReasonP]
      · -- UNDEC
        have ua : undecP g n a = true := by simp [undecP, na, la, oa]
        obtain ⟨b, hb, gb, ub⟩ := undec_attacked g n ha ua
        set p := fun j => cell (cell g a) j && undecP g n j
        have pu : p (seekP p 0 64) = true := seek_some p 64 0 b (by omega) hb (by simp [p, gb, ub])
        have lu : seekP p 0 64 < 64 := lt_of_le_of_lt (seek_le p 64 0 b (by omega) (by simp [p, gb, ub])) hb
        simp only [p, Bool.and_eq_true] at pu
        have reason : cell (stageProofP g n).reason a = byteP (seekP p 0 64) := by
          rw [cr, stageReasonP, if_neg (by simp [la]), if_neg (by simp [oa]), if_pos na]
        have rv : (cell (stageProofP g n).reason a).val = seekP p 0 64 := by
          rw [reason, byte_val (by omega)]
        have nu : cell n (seekP p 0 64) = true := by
          have := pu.2; simp only [undecP, Bool.and_eq_true] at this; exact this.1.1
        simp only [stageMarkP, la, oa, na, Bool.false_eq_true, if_false, if_true]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        refine ⟨⟨⟨⟨?_, ?_⟩, trivial⟩, ?_⟩, ?_⟩
        · rw [co, stageOrderP, if_neg (by simp [la]), if_neg (by simp [oa])]
        · rw [reason]; exact byte_ne (by omega)
        · simp only [pointedP, rv, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨lu, pu.1⟩, nu⟩, ?_⟩
          rw [stage_mark_undec g n lu pu.2]; rfl
        · unfold boundedP
          refine not_any.mpr fun k hk => ?_
          cases gk : cell (cell g a) k
          · simp
          · cases nk : cell n k
            · simp
            · have lk : cell (labelingP g n) k = false := by
                cases e : cell (labelingP g n) k
                · rfl
                · rw [(rejected_iff g n _ ha).mpr ⟨na, k, hk, gk, e⟩] at oa; cases oa
              cases ok : cell (rejectedP g n (labelingP g n)) k
              · rw [stage_mark_undec g n hk (by simp [undecP, nk, lk, ok])]; rfl
              · rw [stage_mark_out g n hk ok]; rfl
    · -- OUT
      obtain ⟨bt, t1, t64⟩ := beat_out g n ha oa
      obtain ⟨j, hj, gj, tj⟩ := (beaten_iff _ _).mp bt
      set p := fun j => cell (cell g a) j && cell (stageTab g n (beatP g n a)) j
      have pr : p (seekP p 0 64) = true := seek_some p 64 0 j (by omega) hj (by simp [p, gj, tj])
      have lr : seekP p 0 64 < 64 := lt_of_le_of_lt (seek_le p 64 0 j (by omega) (by simp [p, gj, tj])) hj
      simp only [p, Bool.and_eq_true] at pr
      have reason : cell (stageProofP g n).reason a = byteP (seekP p 0 64) := by
        rw [cr, stageReasonP, if_neg (by simp [la]), if_pos oa]
      have rv : (cell (stageProofP g n).reason a).val = seekP p 0 64 := by
        rw [reason, byte_val (by omega)]
      have lrr : cell (labelingP g n) (seekP p 0 64) = true :=
        iterate_below g n _ _ lr pr.2
      have na : cell n a = true := ((rejected_iff g n _ ha).mp oa).1
      obtain ⟨sr, s1, _⟩ := stage_in g n lr lrr
      have st : stageP g n (seekP p 0 64) ≤ beatP g n a :=
        seek_le (fun m => cell (stageTab g n m) (seekP p 0 64)) 65 0 _ (by omega) pr.2
      simp only [stageMarkP, la, oa, Bool.false_eq_true, if_false, if_true]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨⟨⟨⟨?_, ?_⟩, na⟩, ?_⟩, ?_⟩
      · intro e
        have := congrArg UScalar.val e
        rw [stage_rejected_order g n ha la oa] at this
        simp at this; omega
      · rw [reason]; exact byte_ne (by omega)
      · simp only [pointedP, rv, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨lr, pr.1⟩, iterates_nodes g n _ _ lr pr.2⟩, ?_⟩
        rw [stage_mark_in g n lr lrr]; rfl
      · simp only [earlierP, rv, decide_eq_true_eq, stage_accepted_order g n lr lrr,
          stage_rejected_order g n ha la oa]
        omega
  · -- IN
    obtain ⟨sa, s1, s64⟩ := stage_in g n ha la
    have prev : stageTab g n (stageP g n a) = charP g n (stageTab g n (stageP g n a - 1)) := by
      rw [show stageP g n a = (stageP g n a - 1) + 1 by omega, stageTab,
        Function.iterate_succ_apply']
      simp
    have def' := ((char_iff g n _ (iterates_nodes g n _) ha).mp (prev ▸ sa)).2
    simp only [stageMarkP, la, if_true]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, labeling_nodes g n a ha la⟩, ?_⟩
    · intro e
      have := congrArg UScalar.val e
      rw [stage_accepted_order g n ha la] at this
      simp at this; omega
    · rw [cr, stageReasonP, if_pos la]
    · unfold answeredP
      refine not_any.mpr fun k hk => ?_
      cases gk : cell (cell g a) k
      · simp
      · cases nk : cell n k
        · simp
        · obtain ⟨j, hj, sj, nj, gkj⟩ := def' k hk ⟨nk, gk⟩
          have ok : cell (rejectedP g n (labelingP g n)) k = true :=
            (rejected_iff g n _ hk).mpr ⟨nk, j, hj, gkj, iterate_below g n _ j hj sj⟩
          have lk : cell (labelingP g n) k = false := by
            cases e : cell (labelingP g n) k
            · rfl
            · exact absurd ⟨e, ok⟩ (in_out_P g n k hk)
          have bk : beatP g n k ≤ stageP g n a - 1 :=
            seek_le (fun m => beatenP (cell g k) (stageTab g n m)) 65 0 _ (by omega)
              ((beaten_iff _ _).mpr ⟨j, hj, gkj, sj⟩)
          have b1 := (beat_out g n hk ok).2.1
          simp only [Bool.true_and, Bool.not_eq_false', downP, stage_mark_out g n hk ok, earlierP,
            decide_eq_true_eq, stage_rejected_order g n hk lk ok, stage_accepted_order g n ha la]
          omega

/-! ## Duplicates and the revision discharge (Theorems D and R) -/

private theorem merge_entry_self (x : Entry) : mergeEntryP x x = x := by cases x <;> rfl

/-- Theorem D: re-minting a record already held at its seal leaves the docket,
    and so every derived status, unchanged. -/
theorem reminted_unchanged (d : Docket) (x : minting.Minted) {k : U8} (hk : sealP x = some k)
    (held : cell d.entries k.val = x) : argument.insert d x = ok d := by
  rw [insert_eq, Result.ok.injEq]
  apply docket_ext
  intro j hj
  rw [insert_cell _ _ _ hj, hk]
  simp only
  split
  · rename_i e; subst e; rw [held, merge_entry_self]
  · rfl

/-- Theorem D: a second delivery of the same minted record changes no status. -/
theorem duplicate_invariance (d : Docket) (x : minting.Minted) (q : Query) :
    (do let d' ← argument.insert d x; let d'' ← argument.insert d' x; status d'' q) =
      (do let d' ← argument.insert d x; status d' q) ∧
    (do let d' ← argument.insert d x; let d'' ← argument.insert d' x; raw_status d'' q) =
      (do let d' ← argument.insert d x; raw_status d' q) := by
  simp only [insert_eq, bind_tc_ok, insertP_idem, and_self]

private theorem found_iff (f : Form) : foundP f = true ↔ f = .Found := by cases f <;> simp [foundP]

/-- Theorem R: with no valid found discharge of the revision issue in an
    episode, no W argument of that episode is valid, and W is undetermined. -/
theorem no_w_without_revision (d : Docket) (e : U8) {v : Table} (hv : validity d = ok v)
    (none : ∀ k < 64, cell v k = true → ∀ f, cell d.entries k = .Finding f → f.episode = e →
      f.requisite = .Discharge → f.form ≠ .Found) :
    (∀ k < 64, cell v k = true → ∀ a, cell d.entries k = .Argument a → a.episode = e →
      a.scheme ≠ .Weakness) ∧ status d ⟨.Weakness, e⟩ = ok .Undetermined := by
  have noW : ∀ k < 64, cell v k = true → ∀ a, cell d.entries k = .Argument a →
      a.episode = e → a.scheme ≠ .Weakness := by
    intro k hk vk a ek ep ws
    have adm := (valid_at d hv k hk).symm
    rw [vk, ek] at adm
    simp only [admissibleP, schemeHoldsP, ws, requisitesP, List.all_cons, List.all_nil,
      Bool.and_true, if_true, Bool.and_eq_true] at adm
    obtain ⟨_, ⟨_, _, _, h3⟩, _⟩ := adm
    simp only [holdsP, dischargesP, Bool.and_eq_true] at h3
    obtain ⟨ry, m⟩ := h3
    have hs := ready_lt ry
    have vs : cell v (cell a.premises 3).val = true := by
      simp only [readyP, Bool.and_eq_true] at ry; exact ry.2
    cases hf : cell d.entries (cell a.premises 3).val with
    | Finding f =>
      rw [hf] at m
      simp only [Bool.and_eq_true, decide_eq_true_eq] at m
      exact none _ hs vs f hf (m.1.1.trans ep) m.1.2 ((found_iff _).mp m.2)
    | _ => rw [hf] at m; cases m
  refine ⟨noW, ?_⟩
  rw [status_eq, Result.ok.injEq]
  have hv' : v = validityP d := by rw [validity_eq', Result.ok.injEq] at hv; exact hv.symm
  subst hv'
  simp only [statusP, presentationP]
  rw [if_neg]
  intro c
  obtain ⟨k, _, hk, ck⟩ := anyFrom_true.mp c
  simp only [candidateP, Bool.and_eq_true] at ck
  obtain ⟨ek, m⟩ := ck
  have vk := eligible_valid d _ k hk ek
  cases hd : cell d.entries k with
  | Argument a =>
    rw [hd] at m
    simp only [Bool.and_eq_true, decide_eq_true_eq] at m
    exact noW k hk vk a hd m.2 m.1
  | _ => rw [hd] at m; cases m

/-! ## Kernel witnesses

Dockets are listed in seal order, as the native fixtures mint them; every
claim is about the extracted `status` and `raw_status`, evaluated through
their restatements. -/

def a2 (l : List U8) : Array U8 2#usize := ⟨(l ++ List.replicate 2 255#u8).take 2, by simp⟩
def a4 (l : List U8) : Array U8 4#usize := ⟨(l ++ List.replicate 4 255#u8).take 4, by simp⟩
def a8 (l : List U8) : Array U8 8#usize := ⟨(l ++ List.replicate 8 255#u8).take 8, by simp⟩

def docketOf (l : List Entry) : Docket := ⟨tab (fun k => l.getD k .Vacant)⟩

def qA : Query := ⟨.Nonadherence, 0#u8⟩
def qW : Query := ⟨.Weakness, 0#u8⟩
def qB : Query := ⟨.Abandonment, 0#u8⟩

instance (a b : Docket) : Decidable (Sub a b) := by unfold Sub; infer_instance

/-- Two findings resting on each other, with no admitted base. -/
def cycle : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Grounds, .Found, a2 [1#u8], 1#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Grounds, .Found, a2 [0#u8], 1#u8⟩]

/-- Theorem V's no-bootstrap witness. -/
theorem no_bootstrap : validity cycle = ok emptyTable := by
  simp only [validity_eq', Result.ok.injEq]
  decide +kernel

-- [Undetermined, Undetermined, Undetermined]
def fx_successful_correction : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Argument ⟨3#u8, 0#u8, .Nonadherence, a8 [1#u8, 255#u8, 255#u8, 255#u8, 255#u8, 2#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨4#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [3#u8], 1#u8, false⟩,
  .Argument ⟨5#u8, 0#u8, .Abandonment, a8 [1#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Supported, Supported, Undetermined]
def fx_weakness : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨13#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [12#u8], 1#u8, false⟩,
  .Argument ⟨14#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Undetermined, Undetermined, Undetermined]
def fx_impetuosity : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Argument ⟨2#u8, 0#u8, .Nonadherence, a8 [1#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨3#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [2#u8], 1#u8, false⟩,
  .Argument ⟨4#u8, 0#u8, .Abandonment, a8 [1#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Supported, Contested, Supported]
def fx_fitting_revision : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Finding ⟨12#u8, 0#u8, .Availability, .Found, a2 [], 0#u8⟩,
  .Finding ⟨13#u8, 0#u8, .Bearing, .Found, a2 [], 0#u8⟩,
  .Finding ⟨14#u8, 0#u8, .Unfitness, .Found, a2 [], 0#u8⟩,
  .Finding ⟨15#u8, 0#u8, .Linkage, .Found, a2 [], 0#u8⟩,
  .Argument ⟨16#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨17#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [16#u8], 1#u8, false⟩,
  .Argument ⟨18#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8, 12#u8, 13#u8, 14#u8, 15#u8], 8#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨19#u8, 18#u8, 17#u8, .Rebuttal, 19#u8, .Challenger⟩]

-- [Undetermined, Undetermined, Undetermined]
def fx_obstinacy : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Unfitness, .Found, a2 [], 0#u8⟩,
  .Argument ⟨4#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨5#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [4#u8], 1#u8, false⟩,
  .Argument ⟨6#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 255#u8, 255#u8, 255#u8, 255#u8, 3#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Supported, Contested, Undetermined]
def fx_selective_view : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨13#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [12#u8], 1#u8, false⟩,
  .Argument ⟨14#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨15#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨16#u8, 0#u8, .Objection, a8 [15#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨17#u8, 16#u8, 11#u8, .Undermining, 17#u8, .Challenger⟩]

-- [Undetermined, Undetermined, Undetermined]
def fx_unauthenticated_testimony : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Formation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Formation, .Found, a2 [7#u8], 2#u8⟩,
  .Argument ⟨9#u8, 0#u8, .Nonadherence, a8 [1#u8, 8#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨10#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [9#u8], 1#u8, false⟩,
  .Argument ⟨11#u8, 0#u8, .Abandonment, a8 [1#u8, 8#u8, 4#u8, 6#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Undetermined, Undetermined, Undetermined]
def fx_unestablished_opportunity : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Argument ⟨7#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 255#u8, 6#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨8#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [7#u8], 1#u8, false⟩,
  .Argument ⟨9#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 6#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Supported, Undetermined, Undetermined]
def fx_no_revision_record : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Argument ⟨11#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨12#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8], 4#u8, a4 [11#u8], 1#u8, false⟩,
  .Argument ⟨13#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Undetermined, Undetermined, Undetermined]
def fx_no_account_offered : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Deviation, .Silent, a2 [], 0#u8⟩,
  .Argument ⟨2#u8, 0#u8, .Nonadherence, a8 [], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨3#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [2#u8], 1#u8, false⟩,
  .Argument ⟨4#u8, 0#u8, .Abandonment, a8 [], 8#u8, a4 [], 0#u8, false⟩]

-- [Undetermined, Undetermined, Undetermined]
def fx_declared_not_deliberated_only : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Argument ⟨2#u8, 0#u8, .Nonadherence, a8 [], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨3#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [2#u8], 1#u8, false⟩,
  .Argument ⟨4#u8, 0#u8, .Abandonment, a8 [], 8#u8, a4 [], 0#u8, false⟩]

-- [Supported, Supported, Undetermined]
def fx_defeater_of_defeater : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨13#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [12#u8], 1#u8, false⟩,
  .Argument ⟨14#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨15#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨16#u8, 0#u8, .Objection, a8 [15#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨17#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨18#u8, 0#u8, .Objection, a8 [17#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨19#u8, 16#u8, 5#u8, .Undermining, 19#u8, .Challenger⟩,
  .Attack ⟨20#u8, 18#u8, 16#u8, .Rebuttal, 20#u8, .Proponent⟩]

-- [Supported, Contested, Undetermined]
def fx_unfit_resolution_retained : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨13#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [12#u8], 1#u8, false⟩,
  .Argument ⟨14#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨15#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨16#u8, 0#u8, .Objection, a8 [15#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨17#u8, 16#u8, 8#u8, .Undermining, 17#u8, .Challenger⟩]

-- [Supported, Contested, Undetermined]
def fx_pardonable_defeat : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨13#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [12#u8], 1#u8, false⟩,
  .Argument ⟨14#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨15#u8, 0#u8, .Challenge, .Found, a2 [], 0#u8⟩,
  .Finding ⟨16#u8, 0#u8, .Resistance, .Found, a2 [], 0#u8⟩,
  .Finding ⟨17#u8, 0#u8, .Pardon, .Found, a2 [], 0#u8⟩,
  .Argument ⟨18#u8, 0#u8, .Excuse, a8 [15#u8, 16#u8, 17#u8], 3#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨19#u8, 18#u8, 13#u8, .Undercutting, 19#u8, .Exception⟩]

-- [Supported, Supported, Undetermined]
def fx_exception_without_resistance : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨13#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [12#u8], 1#u8, false⟩,
  .Argument ⟨14#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨15#u8, 0#u8, .Challenge, .Found, a2 [], 0#u8⟩,
  .Finding ⟨16#u8, 0#u8, .Pardon, .Found, a2 [], 0#u8⟩,
  .Argument ⟨17#u8, 0#u8, .Excuse, a8 [15#u8, 255#u8, 16#u8], 3#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨18#u8, 17#u8, 13#u8, .Undercutting, 18#u8, .Exception⟩]

-- [Undetermined, Undetermined, Undetermined]
def fx_declaration_in_deliberation_slot : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Nonadherence, a8 [2#u8, 3#u8, 1#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨13#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [12#u8], 1#u8, false⟩,
  .Argument ⟨14#u8, 0#u8, .Abandonment, a8 [2#u8, 3#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Supported, Undetermined, Undetermined]
def fx_declaration_in_revision_slot : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Discharge, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Nonadherence, a8 [2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨13#u8, 0#u8, .Weakness, a8 [9#u8, 10#u8, 11#u8, 1#u8], 4#u8, a4 [12#u8], 1#u8, false⟩,
  .Argument ⟨14#u8, 0#u8, .Abandonment, a8 [2#u8, 3#u8, 6#u8, 8#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Undetermined, Undetermined, Undetermined]
def fx_suspended_support : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, true⟩,
  .Argument ⟨13#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [12#u8], 1#u8, false⟩,
  .Argument ⟨14#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Supported, Supported, Undetermined]
def fx_suspended_attacker : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Fitting, .Found, a2 [], 0#u8⟩,
  .Finding ⟨9#u8, 0#u8, .Applicable, .Found, a2 [], 0#u8⟩,
  .Finding ⟨10#u8, 0#u8, .Passion, .Found, a2 [], 0#u8⟩,
  .Finding ⟨11#u8, 0#u8, .Discharge, .Found, a2 [], 0#u8⟩,
  .Finding ⟨12#u8, 0#u8, .Availability, .Found, a2 [], 0#u8⟩,
  .Finding ⟨13#u8, 0#u8, .Bearing, .Found, a2 [], 0#u8⟩,
  .Finding ⟨14#u8, 0#u8, .Unfitness, .Found, a2 [], 0#u8⟩,
  .Finding ⟨15#u8, 0#u8, .Linkage, .Found, a2 [], 0#u8⟩,
  .Argument ⟨16#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨17#u8, 0#u8, .Weakness, a8 [8#u8, 9#u8, 10#u8, 11#u8], 4#u8, a4 [16#u8], 1#u8, false⟩,
  .Argument ⟨18#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8, 12#u8, 13#u8, 14#u8, 15#u8], 8#u8, a4 [], 0#u8, true⟩,
  .Attack ⟨19#u8, 18#u8, 17#u8, .Rebuttal, 19#u8, .Challenger⟩]

-- [Undetermined, Undetermined, Undetermined]
def fx_revision_without_priorness : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .Availability, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Bearing, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Unfitness, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Linkage, .Found, a2 [], 0#u8⟩,
  .Argument ⟨8#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 255#u8, 255#u8, 255#u8, 255#u8, 3#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨9#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [8#u8], 1#u8, false⟩,
  .Argument ⟨10#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 255#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩]

-- [Undetermined, Undetermined, Contested]
def fx_revision_priorness_attacked : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Availability, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Bearing, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Unfitness, .Found, a2 [], 0#u8⟩,
  .Finding ⟨8#u8, 0#u8, .Linkage, .Found, a2 [], 0#u8⟩,
  .Argument ⟨9#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 255#u8, 255#u8, 3#u8, 255#u8, 4#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨10#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [9#u8], 1#u8, false⟩,
  .Argument ⟨11#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8], 8#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨12#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨13#u8, 0#u8, .Objection, a8 [12#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨14#u8, 13#u8, 3#u8, .Undermining, 14#u8, .Challenger⟩]

def n1 : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Argument ⟨8#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨9#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [8#u8], 1#u8, false⟩,
  .Argument ⟨10#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩]
def n2 : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Argument ⟨8#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨9#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [8#u8], 1#u8, false⟩,
  .Argument ⟨10#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨11#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Objection, a8 [11#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨13#u8, 12#u8, 8#u8, .Undercutting, 13#u8, .Challenger⟩]
def n3 : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Deliberation, .Declared, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨7#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Argument ⟨8#u8, 0#u8, .Nonadherence, a8 [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Argument ⟨9#u8, 0#u8, .Weakness, a8 [], 4#u8, a4 [8#u8], 1#u8, false⟩,
  .Argument ⟨10#u8, 0#u8, .Abandonment, a8 [1#u8, 2#u8, 5#u8, 7#u8], 8#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨11#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨12#u8, 0#u8, .Objection, a8 [11#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨13#u8, 12#u8, 8#u8, .Undercutting, 13#u8, .Challenger⟩,
  .Finding ⟨14#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨15#u8, 0#u8, .Objection, a8 [14#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨16#u8, 15#u8, 12#u8, .Rebuttal, 16#u8, .Proponent⟩]
def routeOld : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Argument ⟨7#u8, 0#u8, .Nonadherence, a8 [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨8#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨9#u8, 0#u8, .Objection, a8 [8#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨10#u8, 9#u8, 7#u8, .Undercutting, 10#u8, .Challenger⟩]
def routeBoth : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Argument ⟨7#u8, 0#u8, .Nonadherence, a8 [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨8#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨9#u8, 0#u8, .Objection, a8 [8#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨10#u8, 9#u8, 7#u8, .Undercutting, 10#u8, .Challenger⟩,
  .Finding ⟨11#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨12#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨13#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨14#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨15#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨16#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨17#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Argument ⟨18#u8, 0#u8, .Nonadherence, a8 [11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8], 7#u8, a4 [], 0#u8, false⟩]
def routeBothCut : Docket := docketOf [
  .Finding ⟨0#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨1#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨2#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨3#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨4#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨5#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨6#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Argument ⟨7#u8, 0#u8, .Nonadherence, a8 [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨8#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨9#u8, 0#u8, .Objection, a8 [8#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨10#u8, 9#u8, 7#u8, .Undercutting, 10#u8, .Challenger⟩,
  .Finding ⟨11#u8, 0#u8, .Identity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨12#u8, 0#u8, .Formation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨13#u8, 0#u8, .Deliberation, .Found, a2 [], 0#u8⟩,
  .Finding ⟨14#u8, 0#u8, .ScopeMatch, .Found, a2 [], 0#u8⟩,
  .Finding ⟨15#u8, 0#u8, .Priority, .Found, a2 [], 0#u8⟩,
  .Finding ⟨16#u8, 0#u8, .Opportunity, .Found, a2 [], 0#u8⟩,
  .Finding ⟨17#u8, 0#u8, .Deviation, .Found, a2 [], 0#u8⟩,
  .Argument ⟨18#u8, 0#u8, .Nonadherence, a8 [11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8], 7#u8, a4 [], 0#u8, false⟩,
  .Finding ⟨19#u8, 0#u8, .Grounds, .Found, a2 [], 0#u8⟩,
  .Argument ⟨20#u8, 0#u8, .Objection, a8 [19#u8], 1#u8, a4 [], 0#u8, false⟩,
  .Attack ⟨21#u8, 20#u8, 18#u8, .Undercutting, 21#u8, .Challenger⟩]

theorem fixture_successful_correction :
    status fx_successful_correction qA = ok .Undetermined ∧ status fx_successful_correction qW = ok .Undetermined ∧
      status fx_successful_correction qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_weakness :
    status fx_weakness qA = ok .Supported ∧ status fx_weakness qW = ok .Supported ∧
      status fx_weakness qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_impetuosity :
    status fx_impetuosity qA = ok .Undetermined ∧ status fx_impetuosity qW = ok .Undetermined ∧
      status fx_impetuosity qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_fitting_revision :
    status fx_fitting_revision qA = ok .Supported ∧ status fx_fitting_revision qW = ok .Contested ∧
      status fx_fitting_revision qB = ok .Supported := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_obstinacy :
    status fx_obstinacy qA = ok .Undetermined ∧ status fx_obstinacy qW = ok .Undetermined ∧
      status fx_obstinacy qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_selective_view :
    status fx_selective_view qA = ok .Supported ∧ status fx_selective_view qW = ok .Contested ∧
      status fx_selective_view qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_unauthenticated_testimony :
    status fx_unauthenticated_testimony qA = ok .Undetermined ∧ status fx_unauthenticated_testimony qW = ok .Undetermined ∧
      status fx_unauthenticated_testimony qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_unestablished_opportunity :
    status fx_unestablished_opportunity qA = ok .Undetermined ∧ status fx_unestablished_opportunity qW = ok .Undetermined ∧
      status fx_unestablished_opportunity qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_no_revision_record :
    status fx_no_revision_record qA = ok .Supported ∧ status fx_no_revision_record qW = ok .Undetermined ∧
      status fx_no_revision_record qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_no_account_offered :
    status fx_no_account_offered qA = ok .Undetermined ∧ status fx_no_account_offered qW = ok .Undetermined ∧
      status fx_no_account_offered qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_declared_not_deliberated_only :
    status fx_declared_not_deliberated_only qA = ok .Undetermined ∧ status fx_declared_not_deliberated_only qW = ok .Undetermined ∧
      status fx_declared_not_deliberated_only qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_defeater_of_defeater :
    status fx_defeater_of_defeater qA = ok .Supported ∧ status fx_defeater_of_defeater qW = ok .Supported ∧
      status fx_defeater_of_defeater qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_unfit_resolution_retained :
    status fx_unfit_resolution_retained qA = ok .Supported ∧ status fx_unfit_resolution_retained qW = ok .Contested ∧
      status fx_unfit_resolution_retained qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_pardonable_defeat :
    status fx_pardonable_defeat qA = ok .Supported ∧ status fx_pardonable_defeat qW = ok .Contested ∧
      status fx_pardonable_defeat qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_exception_without_resistance :
    status fx_exception_without_resistance qA = ok .Supported ∧ status fx_exception_without_resistance qW = ok .Supported ∧
      status fx_exception_without_resistance qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_declaration_in_deliberation_slot :
    status fx_declaration_in_deliberation_slot qA = ok .Undetermined ∧ status fx_declaration_in_deliberation_slot qW = ok .Undetermined ∧
      status fx_declaration_in_deliberation_slot qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_declaration_in_revision_slot :
    status fx_declaration_in_revision_slot qA = ok .Supported ∧ status fx_declaration_in_revision_slot qW = ok .Undetermined ∧
      status fx_declaration_in_revision_slot qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_suspended_support :
    status fx_suspended_support qA = ok .Undetermined ∧ status fx_suspended_support qW = ok .Undetermined ∧
      status fx_suspended_support qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_suspended_attacker :
    status fx_suspended_attacker qA = ok .Supported ∧ status fx_suspended_attacker qW = ok .Supported ∧
      status fx_suspended_attacker qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_revision_without_priorness :
    status fx_revision_without_priorness qA = ok .Undetermined ∧ status fx_revision_without_priorness qW = ok .Undetermined ∧
      status fx_revision_without_priorness qB = ok .Undetermined := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

theorem fixture_revision_priorness_attacked :
    status fx_revision_priorness_attacked qA = ok .Undetermined ∧ status fx_revision_priorness_attacked qW = ok .Undetermined ∧
      status fx_revision_priorness_attacked qB = ok .Contested := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

/-- The raw contract on the defeater of a defeater: contested for A and W,
    where the projection supports both. -/
theorem fixture_defeater_of_defeater_raw :
    raw_status fx_defeater_of_defeater qA = ok .Contested ∧
      raw_status fx_defeater_of_defeater qW = ok .Contested := by
  simp only [raw_status_eq, Result.ok.injEq]
  decide +kernel

/-- The H1 witness: `a` supported by its evidence, `b` undercutting `a`, `c`
    rebutting `b`. The raw contract sees a valid attacker and says contested;
    the projection reinstates `a`. -/
theorem raw_ne_projection : raw_status n3 qA = ok .Contested ∧ status n3 qA = ok .Supported := by
  simp only [raw_status_eq, status_eq, Result.ok.injEq]
  decide +kernel

theorem live_warrant_trace :
    Sub n1 n2 ∧ Sub n2 n3 ∧
      status n1 qA = ok .Supported ∧ status n2 qA = ok .Contested ∧
      status n3 qA = ok .Supported ∧ raw_status n1 qA = ok .Supported ∧
      raw_status n2 qA = ok .Contested ∧ raw_status n3 qA = ok .Contested := by
  simp only [status_eq, raw_status_eq, Result.ok.injEq]
  decide +kernel

/-- Theorem N, lowered from the native `a_defeater_defeater_makes_live_warrant_nonmonotone`:
    no join-only flag tracks live warrant, since once set it cannot retract when
    the defeater arrives. -/
theorem live_warrant_nonmonotone :
    ¬ ∃ flag : Docket → Bool, (∀ a b, Sub a b → flag a = true → flag b = true) ∧
      ∀ d, (flag d = true ↔ status d qA = ok .Supported) := by
  rintro ⟨flag, mono, iff⟩
  obtain ⟨s12, _, h1, h2, _⟩ := live_warrant_trace
  have := (iff n2).mp (mono n1 n2 s12 ((iff n1).mpr h1))
  rw [h2] at this
  simp at this

/-- Theorem D's companion: an independent route, with its own findings, turns
    a contested claim into a supported one; new information is not pooled. -/
theorem independent_support_witness :
    Sub routeOld routeBoth ∧ status routeOld qA = ok .Contested ∧
      status routeBoth qA = ok .Supported := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

/-- Theorem U's boundary: an undercutter of one route leaves the claim
    supported; only undercutting every eligible route leaves it contested. -/
theorem fresh_undercutter_boundary :
    Sub routeBoth routeBothCut ∧ status routeBoth qA = ok .Supported ∧
      status routeBothCut qA = ok .Contested := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

/-- Theorem AB: in the fitting-revision episode A and B are both supported. -/
theorem a_and_b_coexist :
    status fx_fitting_revision qA = ok .Supported ∧ status fx_fitting_revision qB = ok .Supported := by
  simp only [status_eq, Result.ok.injEq]
  decide +kernel

/-! ### Graph-level witnesses (RQ37 §10.2)

Edges are listed as `(from, to)`; every claim is about the extracted
`labeling`, `rejected`, `affected`, `relabel` and `presentation`. -/

def graphOf (edges : List (Nat × Nat)) : Graph := tab (fun a => tab (fun b => decide ((b, a) ∈ edges)))

def nodesOf (l : List Nat) : Table := tab (fun k => decide (k ∈ l))

/-- An extra edge on top of a graph. -/
def withEdge (g : Graph) (b a : Nat) : Graph :=
  tab (fun k => if k = a then tab (fun j => decide (j = b) || cell (cell g k) j) else cell g k)

/-- The unresolved boundary: `b→b` and `b→a` leave both UNDEC; dropping the
    boundary edge accepts `a`. The relabeling from `b→b` keeps `a` out of IN. -/
theorem witness_unresolved_boundary :
    labeling (graphOf [(1, 1), (1, 0)]) (nodesOf [0, 1]) = ok emptyTable ∧
      rejected (graphOf [(1, 1), (1, 0)]) (nodesOf [0, 1]) emptyTable = ok emptyTable ∧
      labeling (graphOf []) (nodesOf [0]) = ok (nodesOf [0]) ∧
      affected (graphOf [(1, 1)]) (nodesOf [0, 1]) (graphOf [(1, 1), (1, 0)]) (nodesOf [0, 1]) =
        ok (nodesOf [0]) ∧
      relabel (graphOf [(1, 1), (1, 0)]) (nodesOf [0, 1]) (nodesOf [0]) (nodesOf [0]) =
        ok emptyTable := by
  simp only [labeling_eq, rejected_eq, affected_eq, relabel_unfold, Result.ok.injEq]
  decide +kernel

/-- The stale complete solution: after `a→b`, adding `b→a` leaves the old IN a
    fixed point of the characteristic function, yet the grounded IN is empty; a
    warm start that resets nothing keeps the stale set, one that resets the
    affected region does not. -/
theorem witness_stale_complete :
    labeling (graphOf [(0, 1)]) (nodesOf [0, 1]) = ok (nodesOf [0]) ∧
      characteristic (graphOf [(0, 1), (1, 0)]) (nodesOf [0, 1]) (nodesOf [0]) = ok (nodesOf [0]) ∧
      labeling (graphOf [(0, 1), (1, 0)]) (nodesOf [0, 1]) = ok emptyTable ∧
      relabel (graphOf [(0, 1), (1, 0)]) (nodesOf [0, 1]) (nodesOf [0]) emptyTable =
        ok (nodesOf [0]) ∧
      affected (graphOf [(0, 1)]) (nodesOf [0, 1]) (graphOf [(0, 1), (1, 0)]) (nodesOf [0, 1]) =
        ok (nodesOf [0, 1]) ∧
      relabel (graphOf [(0, 1), (1, 0)]) (nodesOf [0, 1]) (nodesOf [0]) (nodesOf [0, 1]) =
        ok emptyTable := by
  simp only [labeling_eq, characteristic_eq, affected_eq, relabel_unfold, Result.ok.injEq]
  decide +kernel

/-- The indirect loss: routes `a`, `b` with `a→d→b`; a fresh `c→a` takes both
    out of IN though it attacks only `a`. -/
theorem witness_indirect_loss :
    labeling (graphOf [(0, 2), (2, 1)]) (nodesOf [0, 1, 2]) = ok (nodesOf [0, 1]) ∧
      labeling (graphOf [(0, 2), (2, 1), (3, 0)]) (nodesOf [0, 1, 2, 3]) = ok (nodesOf [2, 3]) ∧
      affected (graphOf [(0, 2), (2, 1)]) (nodesOf [0, 1, 2]) (graphOf [(0, 2), (2, 1), (3, 0)])
        (nodesOf [0, 1, 2, 3]) = ok (nodesOf [0, 1, 2, 3]) ∧
      relabel (graphOf [(0, 2), (2, 1), (3, 0)]) (nodesOf [0, 1, 2, 3]) (nodesOf [0, 1])
        (nodesOf [0, 1, 2, 3]) = ok (nodesOf [2, 3]) := by
  simp only [labeling_eq, affected_eq, relabel_unfold, Result.ok.injEq]
  decide +kernel

/-- The empty route set: the projection says undetermined, while the gadget's
    `h` is IN and its `c` OUT. -/
theorem witness_empty_routes :
    presentation (docketOf []) emptyTable (labelingP emptyGraph emptyTable) qA = ok .Undetermined ∧
      labeling (gadgetGraph emptyGraph (tab (candidateP (docketOf []) emptyTable qA)) 0 1)
        (gadgetNodes emptyTable 0 1) = ok (nodesOf [0]) ∧
      rejected (gadgetGraph emptyGraph (tab (candidateP (docketOf []) emptyTable qA)) 0 1)
        (gadgetNodes emptyTable 0 1) (nodesOf [0]) = ok (nodesOf [1]) := by
  simp only [presentation_eq, labeling_eq, rejected_eq, Result.ok.injEq]
  decide +kernel

/-- The unsealed auxiliary: route `r` (slot 0) is OUT under an unattacked `x`
    (slot 1); the sealed gadget leaves `c` (slot 3) out of IN, an extra `x→h`
    puts it IN though no route is accepted. -/
theorem witness_unsealed :
    labeling (gadgetGraph (graphOf [(1, 0)]) (nodesOf [0]) 2 3) (gadgetNodes (nodesOf [0, 1]) 2 3) =
        ok (nodesOf [1, 2]) ∧
      labeling (withEdge (gadgetGraph (graphOf [(1, 0)]) (nodesOf [0]) 2 3) 1 2)
        (gadgetNodes (nodesOf [0, 1]) 2 3) = ok (nodesOf [1, 3]) := by
  simp only [labeling_eq, Result.ok.injEq]
  decide +kernel

/-- Feedback: with `r→h→c` sealed, `r` and `c` are IN; adding `c→r` makes all
    three UNDEC, so the gadget changes the route it should only observe. -/
theorem witness_feedback :
    labeling (gadgetGraph emptyGraph (nodesOf [0]) 1 2) (gadgetNodes (nodesOf [0]) 1 2) =
        ok (nodesOf [0, 2]) ∧
      labeling (withEdge (gadgetGraph emptyGraph (nodesOf [0]) 1 2) 2 0)
        (gadgetNodes (nodesOf [0]) 1 2) = ok emptyTable := by
  simp only [labeling_eq, Result.ok.injEq]
  decide +kernel

/-! ### Checked label proofs (RQ42 §12.1)

Proofs are listed as `(slot, mark, order, reason)` with 255 for padding; the
report's graphs are re-expressed in the lane's orientation, `(from, to)` as
`graphOf` reads it. Every claim is about the extracted `certified`. -/

def proofOf (l : List (Nat × Mark × Nat × Nat)) : Proof :=
  ⟨tab (fun k => ((l.find? (·.1 = k)).map (·.2.1)).getD .Unmarked),
    tab (fun k => byteP (((l.find? (·.1 = k)).map (·.2.2.1)).getD 255)),
    tab (fun k => byteP (((l.find? (·.1 = k)).map (·.2.2.2)).getD 255))⟩

/-- The report's eight graphs with its own proofs, and the smaller proof of the
    stage-order case: reinstatement, the mutual attack, the self-attacking
    boundary attacker, the self-loop with an IN boundary, the indirect
    two-route loss before and after, the propagated undermining graph, and the
    stage order that is not support-minimal. -/
theorem report_proofs_accepted :
    certified (graphOf [(0, 1), (1, 2)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Accepted, 0, 255), (1, .Rejected, 1, 0), (2, .Accepted, 2, 255)]) = ok true ∧
      certified (graphOf [(1, 0), (0, 1)]) (nodesOf [0, 1])
        (proofOf [(0, .Unresolved, 255, 1), (1, .Unresolved, 255, 0)]) = ok true ∧
      certified (graphOf [(0, 0), (2, 0), (1, 1), (1, 2)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Unresolved, 255, 0), (1, .Unresolved, 255, 1),
          (2, .Unresolved, 255, 1)]) = ok true ∧
      certified (graphOf [(0, 0), (1, 0)]) (nodesOf [0, 1])
        (proofOf [(0, .Rejected, 1, 1), (1, .Accepted, 0, 255)]) = ok true ∧
      certified (graphOf [(0, 1), (1, 2), (1, 3)]) (nodesOf [0, 1, 2, 3])
        (proofOf [(0, .Accepted, 0, 255), (1, .Rejected, 1, 0), (2, .Accepted, 2, 255),
          (3, .Accepted, 3, 255)]) = ok true ∧
      certified (graphOf [(4, 0), (0, 1), (1, 2), (1, 3)]) (nodesOf [0, 1, 2, 3, 4])
        (proofOf [(0, .Rejected, 1, 4), (1, .Accepted, 2, 255), (2, .Rejected, 3, 1),
          (3, .Rejected, 4, 1), (4, .Accepted, 0, 255)]) = ok true ∧
      certified (graphOf [(2, 1)]) (nodesOf [1, 2])
        (proofOf [(1, .Rejected, 1, 2), (2, .Accepted, 0, 255)]) = ok true ∧
      certified (graphOf [(1, 0), (2, 0), (3, 1), (4, 1), (4, 2)]) (nodesOf [0, 1, 2, 3, 4])
        (proofOf [(0, .Accepted, 4, 255), (1, .Rejected, 2, 3), (2, .Rejected, 3, 4),
          (3, .Accepted, 0, 255), (4, .Accepted, 1, 255)]) = ok true ∧
      certified (graphOf [(1, 0), (2, 0), (3, 1), (4, 1), (4, 2)]) (nodesOf [0, 1, 2, 3, 4])
        (proofOf [(0, .Accepted, 4, 255), (1, .Rejected, 2, 4), (2, .Rejected, 3, 4),
          (4, .Accepted, 1, 255)]) = ok true := by
  simp only [certified_eq, Result.ok.injEq]
  decide +kernel

/-- The lane's own graph witnesses carry accepted proofs: the unresolved
    boundary `b→b`, `b→a` (both UNDEC), and the indirect loss before and after
    the fresh `c→a`. -/
theorem lane_proofs_accepted :
    certified (graphOf [(1, 1), (1, 0)]) (nodesOf [0, 1])
        (proofOf [(0, .Unresolved, 255, 1), (1, .Unresolved, 255, 1)]) = ok true ∧
      certified (graphOf [(0, 2), (2, 1)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Accepted, 0, 255), (2, .Rejected, 1, 0), (1, .Accepted, 2, 255)]) = ok true ∧
      certified (graphOf [(0, 2), (2, 1), (3, 0)]) (nodesOf [0, 1, 2, 3])
        (proofOf [(3, .Accepted, 0, 255), (0, .Rejected, 1, 3), (2, .Accepted, 2, 255),
          (1, .Rejected, 3, 2)]) = ok true := by
  simp only [certified_eq, Result.ok.injEq]
  decide +kernel

/-- The report's tampered proofs (`negative_suite`), each rejected: an omitted
    attacker, an OUT reason that is OUT or no attacker, a shared or backward
    position (one case, rejected by order, not uniqueness), stray padding, a
    mark outside the nodes, the complete nongrounded mutual attack, a core
    with a missing or false predecessor, a core ignoring its boundary, an
    UNDEC with an IN attacker, an unattacked UNDEC, and the IN padding faults.
    `unknown_tag` is not expressible: `Mark` has four constructors. -/
theorem tampered_proofs_rejected :
    certified (graphOf [(0, 1), (1, 2)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Accepted, 0, 255), (2, .Accepted, 2, 255)]) = ok false ∧
      certified (graphOf [(0, 1), (1, 2)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Accepted, 0, 255), (1, .Rejected, 1, 1), (2, .Accepted, 2, 255)]) = ok false ∧
      certified (graphOf [(0, 1), (1, 2)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Accepted, 0, 255), (1, .Rejected, 1, 2), (2, .Accepted, 2, 255)]) = ok false ∧
      certified (graphOf [(0, 1), (1, 2)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Accepted, 0, 255), (1, .Rejected, 1, 0), (2, .Accepted, 0, 255)]) = ok false ∧
      certified (graphOf [(0, 1), (1, 2)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Accepted, 0, 255), (1, .Rejected, 1, 0), (2, .Accepted, 2, 255),
          (63, .Unmarked, 255, 0)]) = ok false ∧
      certified (graphOf [(0, 1), (1, 2)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Accepted, 0, 255), (1, .Rejected, 1, 0), (2, .Accepted, 2, 255),
          (63, .Accepted, 255, 255)]) = ok false ∧
      certified (graphOf [(1, 0), (0, 1)]) (nodesOf [0, 1])
        (proofOf [(0, .Accepted, 0, 255), (1, .Rejected, 1, 0)]) = ok false ∧
      certified (graphOf [(1, 0), (0, 1)]) (nodesOf [0, 1])
        (proofOf [(0, .Unresolved, 255, 1)]) = ok false ∧
      certified (graphOf [(1, 0), (0, 1)]) (nodesOf [0, 1])
        (proofOf [(0, .Unresolved, 255, 0), (1, .Unresolved, 255, 0)]) = ok false ∧
      certified (graphOf [(0, 0), (2, 0), (1, 1), (1, 2)]) (nodesOf [0, 1, 2])
        (proofOf [(0, .Unresolved, 255, 0)]) = ok false ∧
      certified (graphOf [(0, 0), (1, 0)]) (nodesOf [0, 1])
        (proofOf [(0, .Unresolved, 255, 0), (1, .Accepted, 0, 255)]) = ok false ∧
      certified (graphOf []) (nodesOf [0]) (proofOf [(0, .Unresolved, 255, 0)]) = ok false ∧
      certified (graphOf []) (nodesOf [0]) (proofOf [(0, .Accepted, 0, 0)]) = ok false ∧
      certified (graphOf []) (nodesOf [0]) (proofOf [(0, .Accepted, 255, 255)]) = ok false := by
  simp only [certified_eq, Result.ok.injEq]
  decide +kernel

/-- The report's two hygiene cases, an edge from or to a slot outside the nodes,
    are masked as the labeling masks them, not rejected; the proof stays true
    (`certified_accepted`). -/
theorem masked_edges_accepted :
    certified (graphOf [(1, 0)]) (nodesOf [0]) (proofOf [(0, .Accepted, 0, 255)]) = ok true ∧
      certified (graphOf [(0, 1)]) (nodesOf [0]) (proofOf [(0, .Accepted, 0, 255)]) = ok true := by
  simp only [certified_eq, Result.ok.injEq]
  decide +kernel

/-- The proof of the defeater of a defeater over its compiled graph: 18 IN,
    16 OUT by 18, routes A (12) and W (13) IN; 16 attacks A by the propagated
    undermining of finding 5. -/
def defeaterProof : Proof :=
  proofOf [(18, .Accepted, 0, 255), (16, .Rejected, 1, 18), (12, .Accepted, 2, 255),
    (13, .Accepted, 2, 255)]

/-- At record level: the projection-supported proof of A and W, beside the raw
    contested edge `16 → 12` with an eligible source. -/
theorem certified_defeater_of_defeater :
    certifiedP (compileP fx_defeater_of_defeater (validityP fx_defeater_of_defeater)
        (eligibilityP fx_defeater_of_defeater (validityP fx_defeater_of_defeater)))
      (eligibilityP fx_defeater_of_defeater (validityP fx_defeater_of_defeater)) defeaterProof = true ∧
      candidateP fx_defeater_of_defeater
        (eligibilityP fx_defeater_of_defeater (validityP fx_defeater_of_defeater)) qA 12 = true ∧
      candidateP fx_defeater_of_defeater
        (eligibilityP fx_defeater_of_defeater (validityP fx_defeater_of_defeater)) qW 13 = true ∧
      Attacks (compileP fx_defeater_of_defeater (validityP fx_defeater_of_defeater)
        (eligibilityP fx_defeater_of_defeater (validityP fx_defeater_of_defeater)))
        (eligibilityP fx_defeater_of_defeater (validityP fx_defeater_of_defeater)) 16 12 := by
  unfold Attacks
  decide +kernel

/-- The claim wrappers on that docket: A and W projected supported from the
    proof, A raw contested from the one edge (`raw_covers`). -/
theorem defeater_of_defeater_claims :
    statusP fx_defeater_of_defeater qA = .Supported ∧ statusP fx_defeater_of_defeater qW = .Supported ∧
      rawStatusP fx_defeater_of_defeater qA = .Contested := by
  obtain ⟨h, a, w, att⟩ := certified_defeater_of_defeater
  refine ⟨certified_supported _ _ _ _ _ h (by omega) a (by decide +kernel),
    certified_supported _ _ _ _ _ h (by omega) w (by decide +kernel), ?_⟩
  have hit := raw_covers _ _ (by omega) att
  unfold rawStatusP rawPresentationP
  simp only
  rw [if_pos (anyFrom_true.mpr ⟨12, Nat.zero_le _, by omega, a⟩),
    if_pos (anyFrom_true.mpr ⟨12, Nat.zero_le _, by omega, by rw [a, hit]; rfl⟩)]

/-! ## Axiom footprints -/

/-- info: 'Ethos.Verification.Argument.mint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mint_eq
/-- info: 'Ethos.Verification.Argument.insert_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insert_eq
/-- info: 'Ethos.Verification.Argument.insertP_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insertP_idem
/-- info: 'Ethos.Verification.Argument.validity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms validity_eq
/-- info: 'Ethos.Verification.Argument.validity_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms validity_monotone
/-- info: 'Ethos.Verification.Argument.validity_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms validity_fixpoint
/-- info: 'Ethos.Verification.Argument.validity_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms validity_least
/-- info: 'Ethos.Verification.Argument.valid_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_at
/-- info: 'Ethos.Verification.Argument.eligibility_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eligibility_eq
/-- info: 'Ethos.Verification.Argument.eligible_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eligible_valid
/-- info: 'Ethos.Verification.Argument.dependence_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependence_eq
/-- info: 'Ethos.Verification.Argument.compile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_eq
/-- info: 'Ethos.Verification.Argument.characteristic_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms characteristic_eq
/-- info: 'Ethos.Verification.Argument.labeling_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms labeling_eq
/-- info: 'Ethos.Verification.Argument.rejected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rejected_eq
/-- info: 'Ethos.Verification.Argument.presentation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms presentation_eq
/-- info: 'Ethos.Verification.Argument.raw_presentation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms raw_presentation_eq
/-- info: 'Ethos.Verification.Argument.status_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms status_eq
/-- info: 'Ethos.Verification.Argument.raw_status_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms raw_status_eq
/-- info: 'Ethos.Verification.Argument.char_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms char_monotone
/-- info: 'Ethos.Verification.Argument.char_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms char_iff
/-- info: 'Ethos.Verification.Argument.labeling_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms labeling_fixpoint
/-- info: 'Ethos.Verification.Argument.labeling_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms labeling_least
/-- info: 'Ethos.Verification.Argument.conflict_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conflict_free
/-- info: 'Ethos.Verification.Argument.theorem_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_g
/-- info: 'Ethos.Verification.Argument.in_out_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms in_out_disjoint
/-- info: 'Ethos.Verification.Argument.fresh_undercutter_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fresh_undercutter_out
/-- info: 'Ethos.Verification.Argument.reminted_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reminted_unchanged
/-- info: 'Ethos.Verification.Argument.duplicate_invariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms duplicate_invariance
/-- info: 'Ethos.Verification.Argument.no_w_without_revision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_w_without_revision
/-- info: 'Ethos.Verification.Argument.no_bootstrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_bootstrap
/-- info: 'Ethos.Verification.Argument.fixture_successful_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_successful_correction
/-- info: 'Ethos.Verification.Argument.fixture_weakness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_weakness
/-- info: 'Ethos.Verification.Argument.fixture_impetuosity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_impetuosity
/-- info: 'Ethos.Verification.Argument.fixture_fitting_revision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_fitting_revision
/-- info: 'Ethos.Verification.Argument.fixture_obstinacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_obstinacy
/-- info: 'Ethos.Verification.Argument.fixture_selective_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_selective_view
/-- info: 'Ethos.Verification.Argument.fixture_unauthenticated_testimony' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_unauthenticated_testimony
/-- info: 'Ethos.Verification.Argument.fixture_unestablished_opportunity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_unestablished_opportunity
/-- info: 'Ethos.Verification.Argument.fixture_no_revision_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_no_revision_record
/-- info: 'Ethos.Verification.Argument.fixture_no_account_offered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_no_account_offered
/-- info: 'Ethos.Verification.Argument.fixture_declared_not_deliberated_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_declared_not_deliberated_only
/-- info: 'Ethos.Verification.Argument.fixture_defeater_of_defeater' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_defeater_of_defeater
/-- info: 'Ethos.Verification.Argument.fixture_unfit_resolution_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_unfit_resolution_retained
/-- info: 'Ethos.Verification.Argument.fixture_pardonable_defeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_pardonable_defeat
/-- info: 'Ethos.Verification.Argument.fixture_exception_without_resistance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_exception_without_resistance
/-- info: 'Ethos.Verification.Argument.fixture_declaration_in_deliberation_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_declaration_in_deliberation_slot
/-- info: 'Ethos.Verification.Argument.fixture_declaration_in_revision_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_declaration_in_revision_slot
/-- info: 'Ethos.Verification.Argument.fixture_suspended_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_suspended_support
/-- info: 'Ethos.Verification.Argument.fixture_suspended_attacker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixture_suspended_attacker
/-- info: 'Ethos.Verification.Argument.fixture_revision_without_priorness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_revision_without_priorness
/-- info: 'Ethos.Verification.Argument.fixture_revision_priorness_attacked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_revision_priorness_attacked
/-- info: 'Ethos.Verification.Argument.fixture_defeater_of_defeater_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixture_defeater_of_defeater_raw
/-- info: 'Ethos.Verification.Argument.raw_ne_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms raw_ne_projection
/-- info: 'Ethos.Verification.Argument.live_warrant_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live_warrant_trace
/-- info: 'Ethos.Verification.Argument.live_warrant_nonmonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live_warrant_nonmonotone
/-- info: 'Ethos.Verification.Argument.independent_support_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms independent_support_witness
/-- info: 'Ethos.Verification.Argument.fresh_undercutter_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fresh_undercutter_boundary
/-- info: 'Ethos.Verification.Argument.a_and_b_coexist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms a_and_b_coexist

/-- info: 'Ethos.Verification.Argument.affected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affected_eq
/-- info: 'Ethos.Verification.Argument.relabel_unfold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relabel_unfold
/-- info: 'Ethos.Verification.Argument.char_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms char_agree
/-- info: 'Ethos.Verification.Argument.restrict_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restrict_in
/-- info: 'Ethos.Verification.Argument.restrict_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restrict_out
/-- info: 'Ethos.Verification.Argument.restrict_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restrict_induced
/-- info: 'Ethos.Verification.Argument.outside_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outside_unchanged
/-- info: 'Ethos.Verification.Argument.relabel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms relabel_eq
/-- info: 'Ethos.Verification.Argument.untouched_route_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms untouched_route_supported
/-- info: 'Ethos.Verification.Argument.raw_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms raw_covers
/-- info: 'Ethos.Verification.Argument.compile_sources_eligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_sources_eligible
/-- info: 'Ethos.Verification.Argument.raw_counts_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms raw_counts_compiled
/-- info: 'Ethos.Verification.Argument.p1_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p1_supported
/-- info: 'Ethos.Verification.Argument.p1_contested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p1_contested
/-- info: 'Ethos.Verification.Argument.p2_undetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p2_undetermined
/-- info: 'Ethos.Verification.Argument.p2_disagree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p2_disagree
/-- info: 'Ethos.Verification.Argument.status_disagree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms status_disagree
/-- info: 'Ethos.Verification.Argument.q1_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms q1_conservative
/-- info: 'Ethos.Verification.Argument.q1_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms q1_readout
/-- info: 'Ethos.Verification.Argument.q1_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms q1_presentation
/-- info: 'Ethos.Verification.Argument.q1_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms q1_empty
/-- info: 'Ethos.Verification.Argument.witness_unresolved_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_unresolved_boundary
/-- info: 'Ethos.Verification.Argument.witness_stale_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_stale_complete
/-- info: 'Ethos.Verification.Argument.witness_indirect_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_indirect_loss
/-- info: 'Ethos.Verification.Argument.witness_empty_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_empty_routes
/-- info: 'Ethos.Verification.Argument.witness_unsealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_unsealed
/-- info: 'Ethos.Verification.Argument.witness_feedback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_feedback


/-- info: 'Ethos.Verification.Argument.certified_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_eq
/-- info: 'Ethos.Verification.Argument.certified_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_accepted
/-- info: 'Ethos.Verification.Argument.certified_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_rejected
/-- info: 'Ethos.Verification.Argument.certified_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_unresolved
/-- info: 'Ethos.Verification.Argument.certified_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_supported
/-- info: 'Ethos.Verification.Argument.certified_contested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_contested
/-- info: 'Ethos.Verification.Argument.certified_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_outside
/-- info: 'Ethos.Verification.Argument.stage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stage_exact
/-- info: 'Ethos.Verification.Argument.stage_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stage_certified
/-- info: 'Ethos.Verification.Argument.report_proofs_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_proofs_accepted
/-- info: 'Ethos.Verification.Argument.lane_proofs_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lane_proofs_accepted
/-- info: 'Ethos.Verification.Argument.tampered_proofs_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tampered_proofs_rejected
/-- info: 'Ethos.Verification.Argument.masked_edges_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms masked_edges_accepted
/-- info: 'Ethos.Verification.Argument.certified_defeater_of_defeater' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified_defeater_of_defeater
/-- info: 'Ethos.Verification.Argument.defeater_of_defeater_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defeater_of_defeater_claims

end Ethos.Verification.Argument
