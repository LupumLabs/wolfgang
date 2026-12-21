import Ethos.Verification.CertificateComplete
import Ethos.Verification.Regulation
import Mathlib.Tactic.DeriveFintype

open Aeneas Aeneas.Std Result

/-!
# Trap completeness modulo capacity and the unbounded negative (RQ27)

`Certificate.trap_post` derives each row's obligations from acceptance and
`trap_disjoint` (N1) puts every accepted row outside every attractor layer.
This module proves the converse over the extracted checker and adds the
unbounded negative.

* `Win`, `Losing`: some layer of `W`; nonempty and in no layer.
* `round_total`: every input admits some report from every nonempty family,
  derived from `Regulation.admitted_run_exists` through `succ_exact` and the
  alphabet bijections.
* `losing_successor`: a losing family has, under every input, a possible
  slot whose successor is losing (by the maximum of finitely many layer
  indices).
* `trap_encode_accepts`: a list of at most 64 families, the start first,
  each nonempty and off the goal, closed under one admitted slot per input,
  encodes to a trap the shipped checker accepts; one acceptance lemma per
  checker loop, the mirror of `trap_cell_post` and `trap_rows_post`.
* `trap_complete_with_support`: a losing start whose selected support
  (`TrapSupport`, RQ27 §5.1 `T_f(s)`) is listed in at most 64 entries has an
  accepted trap with one row per entry; `accepted_losing` is the converse.
* `branch_of_unbounded_finite_tree`: König's lemma for words over a finite
  alphabet, the one classical step.
* `sure_eventual_has_uniform_horizon`: a policy with no infinite execution
  has one horizon bounding every execution; the horizon is the policy's own,
  not the start's rank.
* `accepted_trap_no_sure_eventual` (N3): an accepted trap leaves every policy
  an execution that never stops validly.
* `regime_no_sure_eventual`: for a regime goal from a family in which
  Disturbed dominates, the same by primitive recursion on that invariant,
  with no tree lemma.
* kernel fixtures: the RQ27 selected-support traps of the sixteen contexts
  under both startup conventions, and the report's reuse under a wrong goal;
  `all_law_never_sure` (N3 from the all-law start in every context) and
  `full_start_regime_walk` (the regime goals by the walk alone).

Not established here: the computed universal bound of nineteen rows (RQ27
§6.1), which needs the catalogue evaluated in the kernel (source equivalence
against the extracted successor is `MarginalTransport.succ_congr`, RQ40, and
an equivalent start gains at most one row by `MarginalTransport.trap_prepend`);
a bound on any trap beyond the capacity premise; a constructive N3.
-/

namespace Ethos.Verification.TrapComplete

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence
open Ethos.Verification.RegimeFamily
open Ethos.Verification.Certificate

/-! ## Winning and losing families -/

/-- Some attractor layer holds the family. -/
def Win (ctx : Context) (family : Family) : Prop := ∃ n, W ctx n family

/-- Nonempty, so some law admits some state, and in no attractor layer. -/
def Losing (ctx : Context) (family : Family) : Prop :=
  nonemptyB family = true ∧ ¬ Win ctx family

/-! ## Round totality at the belief level -/

/-- One admitted round from every state under every input: the first round
    of the constant-input run `Regulation.admitted_run_exists` provides. -/
theorem step_total (model : Model) (row : Triad) (u : Option Pull) (source : AugmentedState) :
    ∃ report target, Step model row u report source target := by
  obtain ⟨run, current, _⟩ :=
    Regulation.admitted_run_exists model row (fun _ _ => u) source.old source.current
      (fun _ => .Now)
  have first : run.states 0 = source := by
    have old := run.initial_old
    revert old current
    generalize run.states 0 = state
    intro current old
    cases state; cases source; simp_all
  have step := run.step 0
  rw [first] at step
  exact ⟨_, _, step⟩

/-- A possible successor is nonempty. -/
theorem succ_nonempty {row : Triad} {interface : Interface} {family : Family}
    {u : Option Pull} {q : Nat} {next : Family}
    (e : succ row interface family u q = some next) : nonemptyB next = true := by
  cases interface <;> simp only [succ] at e <;> split at e <;> (try cases e) <;>
    split at e <;> (try cases e) <;> split at e <;> cases e <;> assumption

/-- A possible slot lies below the interface's width. -/
theorem succ_lt_width {row : Triad} {interface : Interface} {family : Family}
    {u : Option Pull} {q : Nat} {next : Family}
    (e : succ row interface family u q = some next) {w : U8}
    (hw : delayed_evidence.width interface = ok w) : q < w.val := by
  cases interface with
  | Rich =>
    cases hw
    rw [u8_val_18]
    by_contra large
    have none' : reportAtN row q = ok none := by
      unfold reportAtN; split <;> first | (exfalso; omega) | rfl
    simp only [succ, none'] at e; cases e
  | Coarse =>
    cases hw
    rw [show (6#u8).val = 6 by simp]
    by_contra large
    have none' : sampleAtN q = ok none := by
      unfold sampleAtN; split <;> first | (exfalso; omega) | rfl
    simp only [succ, none'] at e; cases e

/-- **Round totality** at the belief level: under every input a nonempty
    family has a possible slot. Derived, not evaluated. -/
theorem round_total (ctx : Context) {family : Family} (full : nonemptyB family = true)
    (u : Option Pull) : ∃ q next, q < 18 ∧ succ ctx.row ctx.interface family u q = some next := by
  obtain ⟨model, source, member⟩ := (nonemptyB_iff family).mp full
  obtain ⟨report, target, step⟩ := step_total model ctx.row u source
  obtain ⟨slot, _, small, inside⟩ := slot_report_in step ctx.interface
  obtain ⟨next, e, _⟩ := (succ_exact ctx.row ctx.interface family u slot.val model target).mpr
    ⟨source, report, member, step, inside⟩
  exact ⟨slot.val, next, small, e⟩

/-! ## The closure lemma -/

private theorem uniform_layer (ctx : Context) (family : Family) (u : Option Pull) :
    ∀ k, (∀ q < k, ∀ next, succ ctx.row ctx.interface family u q = some next → Win ctx next) →
      ∃ N, ∀ q < k, ∀ next, succ ctx.row ctx.interface family u q = some next → W ctx N next := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, fun q hq => by omega⟩
  | succ k ih =>
    intro win
    obtain ⟨N, below⟩ := ih (fun q hq => win q (by omega))
    cases e : succ ctx.row ctx.interface family u k with
    | none =>
      refine ⟨N, fun q hq next found => ?_⟩
      by_cases last : q = k
      · subst last; rw [e] at found; cases found
      · exact below q (by omega) next found
    | some next =>
      obtain ⟨n, layer⟩ := win k (by omega) next e
      refine ⟨max N n, fun q hq next' found => ?_⟩
      by_cases last : q = k
      · subst last; rw [e] at found; cases found
        exact W_mono ctx (by omega) layer
      · exact W_mono ctx (by omega) (below q (by omega) next' found)

/-- **The closure lemma** (RQ27 §5.1): under every input a losing family has
    a possible slot whose successor is losing. Were every possible successor
    winning, the greatest of their finitely many layers would put the family
    one layer higher. -/
theorem losing_successor {ctx : Context} {family : Family} (losing : Losing ctx family)
    (u : Option Pull) :
    ∃ q next, q < 18 ∧ succ ctx.row ctx.interface family u q = some next ∧ Losing ctx next := by
  by_contra none'
  have win : ∀ q < 18, ∀ next, succ ctx.row ctx.interface family u q = some next →
      Win ctx next := by
    intro q hq next e
    by_contra lost
    exact none' ⟨q, next, hq, e, succ_nonempty e, lost⟩
  obtain ⟨N, all⟩ := uniform_layer ctx family u 18 win
  obtain ⟨q, next, hq, e⟩ := round_total ctx losing.1 u
  exact losing.2 ⟨N + 1, Or.inr ⟨losing.1, u, ⟨q, hq, by rw [e]; simp⟩, all⟩⟩

open Classical in
/-- A chosen losing slot of a losing family under an input; 0 elsewhere. -/
noncomputable def chosenSlot (ctx : Context) (family : Family) (u : Option Pull) : Nat :=
  if h : ∃ q next, q < 18 ∧ succ ctx.row ctx.interface family u q = some next ∧
      Losing ctx next then Classical.choose h else 0

/-- The successor at the chosen slot; the empty family where none. -/
noncomputable def chosenNext (ctx : Context) (family : Family) (u : Option Pull) : Family :=
  (succ ctx.row ctx.interface family u (chosenSlot ctx family u)).getD zeroFamily

/-- The chosen slot is possible, below 18, and its successor losing. -/
theorem chosen_spec {ctx : Context} {family : Family} (losing : Losing ctx family)
    (u : Option Pull) :
    chosenSlot ctx family u < 18 ∧
      succ ctx.row ctx.interface family u (chosenSlot ctx family u) =
        some (chosenNext ctx family u) ∧ Losing ctx (chosenNext ctx family u) := by
  classical
  have h := losing_successor losing u
  obtain ⟨next, small, e, lost⟩ := Classical.choose_spec h
  have slot : chosenSlot ctx family u = Classical.choose h := by simp only [chosenSlot, dif_pos h]
  rw [slot]
  have nextIs : chosenNext ctx family u = next := by
    simp only [chosenNext, slot, e, Option.getD_some]
  rw [nextIs]
  exact ⟨small, e, lost⟩

/-- The selected support of a start (RQ27 §5.1, `T_f(s)`): the least set
    holding the start and the chosen successor of each member under each
    input. Not the reachable graph, and not one path of one policy. -/
inductive TrapSupport (ctx : Context) (start : Family) : Family → Prop
  | root : TrapSupport ctx start start
  | step {family : Family} (u : Option Pull) : TrapSupport ctx start family →
      TrapSupport ctx start (chosenNext ctx family u)

/-- Every member of a losing start's support is losing. -/
theorem support_losing {ctx : Context} {start : Family} (losing : Losing ctx start)
    {family : Family} (member : TrapSupport ctx start family) : Losing ctx family := by
  induction member with
  | root => exact losing
  | step u _ ih => exact (chosen_spec ih u).2.2

/-! ## Acceptance from the row conditions

The converse of `trap_post`: a trap whose active rows are nonempty, off the
goal, and carry under each input an in-width slot and an in-range
destination whose row is the exact successor, is accepted. -/

/-- The row at a position; past the table, the blank row. -/
def rowAt (trap : Trap) (r : Nat) : TrapRow := trap.rows.val.getD r blankTrapRow

/-- The cell at a position of a row. -/
def cellAt (row : TrapRow) (i : Nat) : U8 × U8 := row.cells.val.getD i (0#u8, 0#u8)

/-- What `trap_cell` checks of one cell. -/
def CellOK (ctx : Context) (trap : Trap) (family : Family) (u : Option Pull) (cell : U8 × U8) :
    Prop :=
  (∀ w, delayed_evidence.width ctx.interface = ok w → cell.1.val < w.val) ∧
    cell.2.val < trap.used.val ∧
    succ ctx.row ctx.interface family u cell.1.val = some (trapRowAt trap cell.2.val)

/-- What `trap_rows` checks of one row, cells in the order (zero pull,
    toward deficiency, toward excess). -/
def RowAccepted (ctx : Context) (trap : Trap) (r : Nat) : Prop :=
  nonemptyB (trapRowAt trap r) = true ∧ reachedB ctx.goal (trapRowAt trap r) = none ∧
    CellOK ctx trap (trapRowAt trap r) none (cellAt (rowAt trap r) 0) ∧
    CellOK ctx trap (trapRowAt trap r) (some .«ΠρὸςἜλλειψιν») (cellAt (rowAt trap r) 1) ∧
    CellOK ctx trap (trapRowAt trap r) (some .«ΠρὸςὙπερβολήν») (cellAt (rowAt trap r) 2)

/-- One cell is accepted from `CellOK`; the mirror of `trap_cell_post`. -/
theorem trap_cell_accept (trap : Trap) (ctx : Context) (cap : trap.used.val ≤ 64) (index : U8)
    (family : Family) (u : Option Pull) (cell : U8 × U8) (position : U8)
    (ok' : CellOK ctx trap family u cell) :
    delayed_evidence.trap_cell trap ctx index family u cell position = ok none := by
  obtain ⟨report, destination⟩ := cell
  obtain ⟨narrow, inside, e⟩ := ok'
  simp only at narrow inside e
  rw [trap_cell_value]
  unfold trapCellF
  simp only [delayed_evidence.permitted, bind_tc_ok, ↓reduceIte]
  obtain ⟨w, hw, _⟩ := width_le ctx.interface
  have small := narrow w hw
  have notWide : ¬ report >= w := by rw [u8_ge]; omega
  have notFar : ¬ destination >= trap.used := by rw [u8_ge]; omega
  simp only [hw, bind_tc_ok, notWide, notFar, ↓reduceIte, e,
    getF_of_lt (a := trap.rows) (k := destination.val) (by rw [len64]; omega) blankTrapRow]
  simp [trapRowAt]

/-- The row loop is accepted from `RowAccepted` at every active row; the
    mirror of `trap_rows_post`. -/
theorem trap_rows_accept (trap : Trap) (ctx : Context) (cap : trap.used.val ≤ 64)
    (rows : ∀ r < trap.used.val, RowAccepted ctx trap r) :
    ∀ n (index : U8), index.val + n = trap.used.val →
      delayed_evidence.trap_rows trap ctx index = ok .Accepted := by
  intro n
  induction n with
  | zero =>
    intro index sum
    rw [trap_rows_unfold]; unfold trapRowsB
    have late : index >= trap.used := by rw [u8_ge]; omega
    simp [late]
  | succ n ih =>
    intro index sum
    rw [trap_rows_unfold]; unfold trapRowsB
    have early : ¬ index >= trap.used := by rw [u8_ge]; omega
    obtain ⟨full, open', c0, c1, c2⟩ := rows index.val (by omega)
    obtain ⟨i1, added, i1v⟩ := u8_succ index (by omega)
    have three : (rowAt trap index.val).cells.val.length = 3 := by simp
    simp only [early, ↓reduceIte, getF_of_lt (a := trap.rows) (k := index.val)
      (by rw [len64]; omega) blankTrapRow, bind_tc_ok]
    have rowIs : trap.rows.val.getD index.val blankTrapRow = rowAt trap index.val := rfl
    have famIs : (rowAt trap index.val).family = trapRowAt trap index.val := rfl
    rw [rowIs, famIs]
    simp only [full, ↓reduceIte, open',
      getF_of_lt (a := (rowAt trap index.val).cells) (k := 0) (by omega) (0#u8, 0#u8),
      getF_of_lt (a := (rowAt trap index.val).cells) (k := 1) (by omega) (0#u8, 0#u8),
      getF_of_lt (a := (rowAt trap index.val).cells) (k := 2) (by omega) (0#u8, 0#u8),
      bind_tc_ok]
    rw [show (rowAt trap index.val).cells.val.getD 0 (0#u8, 0#u8) = cellAt (rowAt trap index.val) 0
      from rfl, trap_cell_accept trap ctx cap _ _ _ _ _ c0]
    simp only [bind_tc_ok]
    rw [show (rowAt trap index.val).cells.val.getD 1 (0#u8, 0#u8) = cellAt (rowAt trap index.val) 1
      from rfl, trap_cell_accept trap ctx cap _ _ _ _ _ c1]
    simp only [bind_tc_ok]
    rw [show (rowAt trap index.val).cells.val.getD 2 (0#u8, 0#u8) = cellAt (rowAt trap index.val) 2
      from rfl, trap_cell_accept trap ctx cap _ _ _ _ _ c2]
    simp only [bind_tc_ok, added]
    exact ih i1 (by omega)

/-- **Acceptance** from the row conditions: the converse of `trap_post`. -/
theorem check_trap_accept (trap : Trap) (ctx : Context) (start : Family)
    (positive : 0 < trap.used.val) (cap : trap.used.val ≤ 64) (root : trapRowAt trap 0 = start)
    (rows : ∀ r < trap.used.val, RowAccepted ctx trap r) :
    delayed_evidence.check_trap trap ctx start = ok .Accepted := by
  rw [check_trap_unfold]; unfold checkTrapB
  have notZero : ¬ trap.used = 0#u8 := by rw [u8_eq]; simp; omega
  have notLarge : ¬ trap.used > 64#u8 := by rw [u8_gt]; simp; omega
  simp only [notZero, notLarge, ↓reduceIte, getF_of_lt (a := trap.rows) (k := 0)
    (by rw [len64]; omega) blankTrapRow, bind_tc_ok]
  have same : (trap.rows.val.getD 0 blankTrapRow).family = start := root
  simp only [same, decide_true, ↓reduceIte]
  exact trap_rows_accept trap ctx cap rows trap.used.val 0#u8 (by simp)

/-! ## The encoding -/

/-- The cell of a family under an input: its slot, and the position in the
    list of the successor there. -/
def cellOf (ctx : Context) (L : List Family) (slot : Family → Option Pull → Nat)
    (family : Family) (u : Option Pull) : U8 × U8 :=
  (CertificateComplete.toU8 (slot family u),
    CertificateComplete.toU8
      (L.idxOf ((succ ctx.row ctx.interface family u (slot family u)).getD zeroFamily)))

/-- A family's row, cells in the order (zero pull, toward deficiency, toward
    excess). -/
def encodeRow (ctx : Context) (L : List Family) (slot : Family → Option Pull → Nat)
    (family : Family) : TrapRow :=
  ⟨family, ⟨[cellOf ctx L slot family none, cellOf ctx L slot family (some .«ΠρὸςἜλλειψιν»),
    cellOf ctx L slot family (some .«ΠρὸςὙπερβολήν»)], by simp⟩⟩

/-- The serialized trap: one row per family in order, blank rows past the
    active count, which the checker never reads. -/
def encodeTrap (ctx : Context) (L : List Family) (slot : Family → Option Pull → Nat)
    (fits : L.length ≤ 64) : Trap :=
  ⟨⟨L.map (encodeRow ctx L slot) ++ List.replicate (64 - L.length) blankTrapRow, by simp; omega⟩,
    UScalar.ofNatCore L.length (by simp only [UScalarTy.numBits]; omega)⟩

private theorem toU8_val {k : Nat} (h : k < 256) : (CertificateComplete.toU8 k).val = k := by
  simp [CertificateComplete.toU8, h]

private theorem encode_used (ctx : Context) (L : List Family) (slot : Family → Option Pull → Nat)
    (fits : L.length ≤ 64) : (encodeTrap ctx L slot fits).used.val = L.length := by
  simp [encodeTrap]

private theorem encode_row (ctx : Context) (L : List Family) (slot : Family → Option Pull → Nat)
    (fits : L.length ≤ 64) {r : Nat} (hr : r < L.length) :
    rowAt (encodeTrap ctx L slot fits) r = encodeRow ctx L slot (L.getD r zeroFamily) := by
  simp [rowAt, encodeTrap, List.getD_eq_getElem?_getD, List.getElem?_append_left, hr]

private theorem encode_family (ctx : Context) (L : List Family)
    (slot : Family → Option Pull → Nat) (fits : L.length ≤ 64) {r : Nat} (hr : r < L.length) :
    trapRowAt (encodeTrap ctx L slot fits) r = L.getD r zeroFamily := by
  have := encode_row ctx L slot fits hr
  simp only [rowAt] at this
  simp only [trapRowAt, this, encodeRow]

/-- The obligations a list and a slot choice meet: the start first, within
    capacity, every member nonempty and off the goal, and under each input
    an in-width slot whose successor is a member. -/
structure Closed (ctx : Context) (start : Family) (L : List Family)
    (slot : Family → Option Pull → Nat) : Prop where
  first : L[0]? = some start
  fits : L.length ≤ 64
  full : ∀ family ∈ L, nonemptyB family = true
  open' : ∀ family ∈ L, ¬ GoalSet ctx family
  narrow : ∀ family ∈ L, ∀ u w, delayed_evidence.width ctx.interface = ok w → slot family u < w.val
  closed : ∀ family ∈ L, ∀ u, ∃ next ∈ L, succ ctx.row ctx.interface family u (slot family u) =
    some next

private theorem cell_ok (ctx : Context) {start : Family} {L : List Family}
    {slot : Family → Option Pull → Nat} (closed : Closed ctx start L slot) {family : Family}
    (member : family ∈ L) (u : Option Pull) :
    CellOK ctx (encodeTrap ctx L slot closed.fits) family u (cellOf ctx L slot family u) := by
  obtain ⟨next, inside, e⟩ := closed.closed family member u
  have width18 : slot family u < 18 := by
    obtain ⟨w, hw, small⟩ := width_le ctx.interface
    have := closed.narrow family member u w hw; omega
  have small := List.idxOf_lt_length_iff.mpr inside
  have fits := closed.fits
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  · simp only [cellOf]; rw [toU8_val (by omega)]; exact closed.narrow family member u w hw
  · simp only [cellOf, e, Option.getD_some]
    rw [toU8_val (by omega), encode_used]; exact small
  · simp only [cellOf, e, Option.getD_some]
    rw [toU8_val (by omega), toU8_val (by omega), e,
      encode_family ctx L slot closed.fits small, List.getD_eq_getElem _ _ small,
      List.getElem_idxOf small]

/-- **The trap encoding lemma**, the converse of `trap_post`: a closed list
    encodes to a trap the shipped checker accepts, with one row per member. -/
theorem trap_encode_accepts {ctx : Context} {start : Family} {L : List Family}
    {slot : Family → Option Pull → Nat} (closed : Closed ctx start L slot) :
    delayed_evidence.check_trap (encodeTrap ctx L slot closed.fits) ctx start = ok .Accepted ∧
      (encodeTrap ctx L slot closed.fits).used.val = L.length := by
  have first := closed.first
  rw [List.getElem?_eq_some_iff] at first
  obtain ⟨positive, rootIs⟩ := first
  refine ⟨check_trap_accept _ ctx start (by rw [encode_used]; exact positive)
    (by rw [encode_used]; exact closed.fits)
    (by rw [encode_family ctx L slot closed.fits positive, List.getD_eq_getElem _ _ positive,
      rootIs]) (fun r hr => ?_), encode_used ctx L slot closed.fits⟩
  rw [encode_used] at hr
  have member : L.getD r zeroFamily ∈ L := by
    rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
  unfold RowAccepted
  rw [encode_family ctx L slot closed.fits hr, encode_row ctx L slot closed.fits hr]
  have full := closed.full _ member
  refine ⟨full, (reached_goal_set full).mpr (closed.open' _ member), ?_, ?_, ?_⟩ <;>
    simp only [cellAt, encodeRow, List.getD_eq_getElem?_getD] <;>
    exact cell_ok ctx closed member _

/-! ## Completeness modulo capacity -/

/-- An accepted trap's start is losing: nonempty, and outside every layer by
    N1. -/
theorem accepted_losing (trap : Trap) (ctx : Context) (start : Family)
    (accepted : delayed_evidence.check_trap trap ctx start = ok .Accepted) : Losing ctx start := by
  obtain ⟨positive, _, root, rows⟩ := trap_post trap ctx start accepted
  obtain ⟨full, _, _⟩ := rows 0 positive
  rw [root] at full
  refine ⟨full, fun ⟨n, inside⟩ => trap_disjoint trap ctx start accepted n 0 positive ?_⟩
  rw [root]; exact inside

/-- **Trap completeness modulo capacity** (RQ27 §5.1, E1 and E2): a losing
    start whose selected support is listed in at most 64 entries has a trap
    the shipped checker accepts with one row per entry; a duplicate-free
    list gives the support's cardinality. The capacity is a premise: some
    losing regions exceed it while their supports fit, and no bound on the
    support is claimed here. -/
theorem trap_complete_with_support {ctx : Context} {start : Family} (losing : Losing ctx start)
    {L : List Family} (exact : ∀ family, family ∈ L ↔ TrapSupport ctx start family)
    (fits : L.length ≤ 64) :
    ∃ trap : Trap, delayed_evidence.check_trap trap ctx start = ok .Accepted ∧
      trap.used.val = L.length := by
  classical
  have root := (exact start).mpr .root
  let M := start :: L.erase start
  have length : M.length = L.length := by
    simp only [M, List.length_cons]
    rw [List.length_erase_of_mem root]
    have := List.length_pos_of_mem root
    omega
  have mem : ∀ family, family ∈ M ↔ family ∈ L := by
    intro family
    simp only [M, List.mem_cons]
    constructor
    · rintro (same | other)
      · rw [same]; exact root
      · exact List.mem_of_mem_erase other
    · intro member
      by_cases same : family = start
      · exact Or.inl same
      · exact Or.inr ((List.mem_erase_of_ne same).mpr member)
  have support : ∀ family ∈ M, Losing ctx family :=
    fun family member => support_losing losing ((exact family).mp ((mem family).mp member))
  have closed : Closed ctx start M (chosenSlot ctx) := {
    first := rfl
    fits := by rw [length]; exact fits
    full := fun family member => (support family member).1
    open' := fun family member goal =>
      (support family member).2 ⟨0, goal⟩
    narrow := fun family member u w hw =>
      succ_lt_width (chosen_spec (support family member) u).2.1 hw
    closed := fun family member u =>
      ⟨chosenNext ctx family u, (mem _).mpr ((exact _).mpr
        (.step u ((exact family).mp ((mem family).mp member)))),
        (chosen_spec (support family member) u).2.1⟩ }
  obtain ⟨accepted, used⟩ := trap_encode_accepts closed
  exact ⟨_, accepted, by rw [used, length]⟩

/-! ## The classical tree lemma -/

/-- Pigeonhole over a finite type: if every length has a witness at some
    root and witnesses shorten, one root has witnesses of every length. -/
theorem unbounded_root {β : Type} [Fintype β] (P : β → Nat → Prop)
    (down : ∀ b n m, n ≤ m → P b m → P b n) (every : ∀ n, ∃ b, P b n) : ∃ b, ∀ n, P b n := by
  classical
  by_contra none'
  simp only [not_exists, not_forall] at none'
  choose bound hb using none'
  obtain ⟨b, hp⟩ := every (Finset.univ.sup bound)
  exact hb b (down b _ _ (Finset.le_sup (Finset.mem_univ b)) hp)

/-- Closure under dropping the last letter gives closure under dropping any
    suffix. -/
theorem prefix_of_append {α : Type} (T : List α → Prop) (closed : ∀ w a, T (w ++ [a]) → T w) :
    ∀ v w, T (w ++ v) → T w := by
  intro v
  induction v using List.reverseRecOn with
  | nil => intro w h; simpa using h
  | append_singleton v a ih =>
    intro w h
    exact ih w (closed _ a (by simpa [List.append_assoc] using h))

/-- Words with extensions of every length. -/
private def Extensible {α : Type} (T : List α → Prop) (w : List α) : Prop :=
  ∀ n, ∃ v : List α, v.length = n ∧ T (w ++ v)

open Classical in
private noncomputable def retained {α : Type} (T : List α → Prop) (fallback : α) (w : List α) :
    α :=
  if h : ∃ a, Extensible T (w ++ [a]) then Classical.choose h else fallback

private noncomputable def branchWord {α : Type} (T : List α → Prop) (fallback : α) :
    Nat → List α
  | 0 => []
  | n + 1 => branchWord T fallback n ++ [retained T fallback (branchWord T fallback n)]

/-- **König's lemma** (RQ27 §4.3, `branch_of_unbounded_finite_tree`): a
    prefix-closed set of words over a finite alphabet with words of every
    length has an infinite branch, every prefix of which it holds. The
    retained child is a classical choice among those with extensions of every
    length, not a computed one. -/
theorem branch_of_unbounded_finite_tree {α : Type} [Fintype α] (T : List α → Prop)
    (closed : ∀ w a, T (w ++ [a]) → T w) (unbounded : ∀ n, ∃ w, w.length = n ∧ T w) :
    ∃ f : Nat → α, ∀ n, T ((List.range n).map f) := by
  classical
  obtain ⟨w1, h1, _⟩ := unbounded 1
  obtain ⟨fallback, _⟩ : ∃ a : α, w1 = [a] := by
    match w1, h1 with
    | [a], _ => exact ⟨a, rfl⟩
  have grow : ∀ w, Extensible T w → ∃ a, Extensible T (w ++ [a]) := by
    intro w big
    obtain ⟨a, all⟩ := unbounded_root (fun a n => ∃ v : List α, v.length = n ∧ T (w ++ a :: v))
      (fun a n m le ⟨v, hv, hT⟩ => ⟨v.take n, by simp; omega,
        prefix_of_append T closed (v.drop n) (w ++ a :: v.take n) (by
          rw [List.append_assoc, List.cons_append, List.take_append_drop]; exact hT)⟩)
      (fun n => by
        obtain ⟨v, hv, hT⟩ := big (n + 1)
        match v, hv with
        | a :: v', hv => exact ⟨a, v', by simp at hv; omega, hT⟩)
    exact ⟨a, fun n => by obtain ⟨v, hv, hT⟩ := all n; exact ⟨v, hv, by simpa using hT⟩⟩
  have extensible : ∀ n, Extensible T (branchWord T fallback n) := by
    intro n
    induction n with
    | zero => intro n; obtain ⟨w, hw, hT⟩ := unbounded n; exact ⟨w, hw, by simpa [branchWord] using hT⟩
    | succ n ih =>
      have h := grow _ ih
      simp only [branchWord, retained, dif_pos h]
      exact Classical.choose_spec h
  refine ⟨fun n => retained T fallback (branchWord T fallback n), fun n => ?_⟩
  have word : (List.range n).map (fun n => retained T fallback (branchWord T fallback n)) =
      branchWord T fallback n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, ih]; rfl
  rw [word]
  obtain ⟨v, hv, hT⟩ := extensible n 0
  rw [List.length_eq_zero_iff] at hv
  simpa [hv] using hT

/-! ## Infinite executions and the uniform horizon

`Certificate.Exec` is a finite execution of one law under a policy. An
`Unending` execution is an infinite one: the policy acts on every prefix and
every round is admitted. A policy is surely eventually valid from a start
(`SureEventual`) when every stop it reaches on an admitted execution names a
claim the goal allows and the exact belief establishes, and no admitted
execution is unending: the unrestricted maximal-run semantics, with no
fairness filter. -/

deriving instance Fintype for ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις»
deriving instance Fintype for delayed_evidence.State
deriving instance Fintype for delayed_evidence.Model
deriving instance Fintype for ethos.«ἦθος».«φάσμα».«ἕλξις».«Ἕλξις»

/-- An infinite execution of one law under a policy. -/
structure Unending (ctx : Context) (policy : Policy) (model : Model) (origin : AugmentedState) where
  entries : Nat → Option Pull × Nat
  states : Nat → AugmentedState
  reports : Nat → Report
  initial : states 0 = origin
  acts : ∀ n, policy ((List.range n).map entries) = .act (entries n).1
  step : ∀ n, Step model ctx.row (entries n).1 (reports n) (states n) (states (n + 1))
  observed : ∀ n, ReportIn ctx.row ctx.interface (entries n).2 (reports n)

/-- Every finite prefix of an unending execution is an execution. -/
theorem unending_prefix {ctx : Context} {policy : Policy} {model : Model}
    {origin : AugmentedState} (run : Unending ctx policy model origin) :
    ∀ n, Exec ctx policy model origin ((List.range n).map run.entries) (run.states n) := by
  intro n
  induction n with
  | zero => rw [run.initial]; exact .nil _
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    simpa using Exec.snoc (q := (run.entries n).2) ih (run.acts n) (run.step n) (run.observed n)

/-- The policy surely and eventually stops validly from the start. -/
def SureEventual (ctx : Context) (start : Family) (policy : Policy) : Prop :=
  (∀ model origin history state claim, Contains (part start model) origin →
    Exec ctx policy model origin history state → policy history = .stop claim →
    ∀ family, along ctx start history = some family →
      allowedB ctx.goal claim = true ∧ holdsB claim family = true) ∧
  ∀ model origin, Contains (part start model) origin → IsEmpty (Unending ctx policy model origin)

/-- The policy's own horizon: no admitted execution exceeds `H` rounds. It
    bounds this policy only and is not the start's rank. -/
def Horizon (ctx : Context) (start : Family) (policy : Policy) (H : Nat) : Prop :=
  ∀ model origin history state, Contains (part start model) origin →
    Exec ctx policy model origin history state → history.length ≤ H

/-- A round as a letter of a finite alphabet: input, slot, reached state. -/
abbrev Letter := Option Pull × Fin 18 × AugmentedState

def visible (w : List Letter) : History := w.map fun a => (a.1, a.2.1.val)

/-- The state before round `i` of a word. -/
def before (origin : AugmentedState) (w : List Letter) : Nat → AugmentedState
  | 0 => origin
  | i + 1 => (w[i]?.map fun a => a.2.2).getD origin

/-- A word every round of which the policy chose, the law admits, and the
    slot observes. -/
def Admitted (ctx : Context) (policy : Policy) (model : Model) (origin : AugmentedState)
    (w : List Letter) : Prop :=
  ∀ i (hi : i < w.length), policy (visible (w.take i)) = .act w[i].1 ∧
    ∃ report, Step model ctx.row w[i].1 report (before origin w i) w[i].2.2 ∧
      ReportIn ctx.row ctx.interface w[i].2.1.val report

private theorem before_append (origin : AugmentedState) (w : List Letter) (a : Letter) {i : Nat}
    (hi : i ≤ w.length) : before origin (w ++ [a]) i = before origin w i := by
  cases i with
  | zero => rfl
  | succ j => simp only [before, List.getElem?_append_left (show j < w.length by omega)]

private theorem admitted_prefix {ctx : Context} {policy : Policy} {model : Model}
    {origin : AugmentedState} (w : List Letter) (a : Letter)
    (h : Admitted ctx policy model origin (w ++ [a])) : Admitted ctx policy model origin w := by
  intro i hi
  obtain ⟨acts, report, step, observed⟩ := h i (by simp; omega)
  rw [List.take_append_of_le_length (by omega), List.getElem_append_left hi,
    before_append origin w a (by omega)] at *
  exact ⟨acts, report, step, observed⟩

private theorem report_in_lt {row : Triad} {interface : Interface} {q : Nat} {report : Report}
    (inside : ReportIn row interface q report) : q < 18 := by
  cases interface with
  | Rich =>
    by_contra large
    simp only [ReportIn, reportAtN] at inside
    split at inside <;> first | omega | cases inside
  | Coarse =>
    by_contra large
    simp only [ReportIn, sampleAtN] at inside
    split at inside <;> first | omega | cases inside

private theorem exec_word {ctx : Context} {policy : Policy} {model : Model}
    {origin state : AugmentedState} {history : History}
    (exec : Exec ctx policy model origin history state) :
    ∃ w, Admitted ctx policy model origin w ∧ visible w = history ∧
      before origin w w.length = state := by
  induction exec with
  | nil => exact ⟨[], fun i hi => by simp at hi, rfl, rfl⟩
  | @snoc state next history u q report _ chosen step inside ih =>
    obtain ⟨w, admitted, seen, last⟩ := ih
    let a : Letter := (u, ⟨q, report_in_lt inside⟩, next)
    refine ⟨w ++ [a], fun i hi => ?_, by simp [visible, ← seen, a], by simp [before, a]⟩
    by_cases old : i < w.length
    · obtain ⟨acts, report', step', observed⟩ := admitted i old
      rw [List.take_append_of_le_length (by omega), List.getElem_append_left old,
        before_append origin w a (by omega)]
      exact ⟨acts, report', step', observed⟩
    · have same : i = w.length := by simp at hi; omega
      subst same
      rw [List.take_append_of_le_length (le_refl _), List.take_length,
        List.getElem_append_right (le_refl _), before_append origin w a (le_refl _), last, seen]
      simp only [Nat.sub_self, List.getElem_singleton]
      exact ⟨chosen, report, step, inside⟩

private theorem unending_of_branch {ctx : Context} {policy : Policy} {model : Model}
    {origin : AugmentedState} {f : Nat → Letter}
    (branch : ∀ n, Admitted ctx policy model origin ((List.range n).map f)) :
    Nonempty (Unending ctx policy model origin) := by
  let entry : Nat → Option Pull × Nat := fun k => ((f k).1, (f k).2.1.val)
  let state : Nat → AugmentedState := fun n => match n with
    | 0 => origin
    | n + 1 => (f n).2.2
  have round : ∀ n, policy ((List.range n).map entry) = .act (f n).1 ∧
      ∃ report, Step model ctx.row (f n).1 report (state n) (state (n + 1)) ∧
        ReportIn ctx.row ctx.interface (f n).2.1.val report := by
    intro n
    obtain ⟨acts, report, step, observed⟩ := branch (n + 1) n (by simp)
    have prefix' : ((List.range (n + 1)).map f).take n = (List.range n).map f := by
      rw [List.range_succ, List.map_append, List.take_append_of_le_length (by simp)]; simp
    have stateIs : before origin ((List.range (n + 1)).map f) n = state n := by
      cases n with
      | zero => rfl
      | succ j => simp [before, state]
    rw [prefix'] at acts
    simp only [List.getElem_map, List.getElem_range] at acts step observed
    rw [stateIs] at step
    refine ⟨?_, report, step, observed⟩
    rw [← acts]; simp [visible, entry, Function.comp_def]
  choose report step observed using fun n => (round n).2
  exact ⟨{
    entries := entry
    states := state
    reports := report
    initial := rfl
    acts := fun n => (round n).1
    step := step
    observed := observed }⟩

/-- **The uniform-horizon bridge** (RQ27 §4.3,
    `sure_eventual_has_uniform_horizon`): a policy none of whose admitted
    executions is unending has one horizon bounding them all. The proof is
    König's lemma on the tree of executions under an artificial root (the law
    and the start state), finitely branching in the slot and the next state;
    the horizon depends on the policy. -/
theorem sure_eventual_has_uniform_horizon (ctx : Context) (start : Family) (policy : Policy)
    (finite : ∀ model origin, Contains (part start model) origin →
      IsEmpty (Unending ctx policy model origin)) :
    ∃ H, Horizon ctx start policy H := by
  classical
  by_contra none'
  have long : ∀ n, ∃ root : Model × AugmentedState, Contains (part start root.1) root.2 ∧
      ∃ w, w.length = n ∧ Admitted ctx policy root.1 root.2 w := by
    intro n
    have unbounded : ¬ Horizon ctx start policy n := fun h => none' ⟨n, h⟩
    simp only [Horizon, not_forall, not_le] at unbounded
    obtain ⟨model, origin, history, state, admitted, exec, longer⟩ := unbounded
    obtain ⟨w, words, seen, _⟩ := exec_word exec
    have length : w.length = history.length := by rw [← seen]; simp [visible]
    refine ⟨(model, origin), admitted, w.take n, by simp; omega, ?_⟩
    exact prefix_of_append (Admitted ctx policy model origin) admitted_prefix (w.drop n) _
      (by rw [List.take_append_drop]; exact words)
  let P : Model × AugmentedState → Nat → Prop := fun root n =>
    Contains (part start root.1) root.2 ∧ ∃ w, w.length = n ∧ Admitted ctx policy root.1 root.2 w
  have down : ∀ root n m, n ≤ m → P root m → P root n := by
    rintro root n m le ⟨admitted, w, hw, words⟩
    exact ⟨admitted, w.take n, by simp; omega,
      prefix_of_append _ admitted_prefix (w.drop n) _ (by rw [List.take_append_drop]; exact words)⟩
  obtain ⟨⟨model, origin⟩, all⟩ := unbounded_root P down long
  obtain ⟨f, branch⟩ := branch_of_unbounded_finite_tree (Admitted ctx policy model origin)
    admitted_prefix (fun n => (all n).2)
  exact (finite model origin (all 0).1).false (unending_of_branch branch).some

/-- **N3** (RQ27 §4.7, `accepted_trap_no_sure_eventual`): if a trap is
    accepted for a start, no policy is surely eventually valid from it. Were
    one, the bridge would bound its executions by its own horizon `H`, and N2
    at horizon `H + 1` gives an admitted execution that either completes
    `H + 1` rounds or stops on a claim the exact belief does not establish.
    The law of the counterexecution may depend on the policy. -/
theorem accepted_trap_no_sure_eventual (trap : Trap) (ctx : Context) (start : Family)
    (accepted : delayed_evidence.check_trap trap ctx start = ok .Accepted) (policy : Policy) :
    ¬ SureEventual ctx start policy := by
  rintro ⟨valid, finite⟩
  obtain ⟨H, bounded⟩ := sure_eventual_has_uniform_horizon ctx start policy finite
  obtain ⟨model, origin, history, state, admitted, exec, _, _, ended⟩ :=
    trap_bounded_sound trap ctx start accepted (H + 1) policy
  rcases ended with exact | ⟨claim, family, stopped, reached, invalid⟩
  · have := bounded model origin history state admitted exec; omega
  · exact invalid (valid model origin history state claim admitted exec stopped family reached)

/-! ## The regime goals without the tree lemma

Where Disturbed dominates, no reachable family names a law (the invariant of
`RegimeFamily.never_named_frozen_or_assimilation`, here along the checker's
own successor). A run of Frozen or Assimilation keeps its own component and
so Disturbed's nonempty; no regime claim is ever established on its exact
beliefs. Following one law by primitive recursion gives, for every policy,
an execution that stops invalidly or never stops. -/

/-- Domination is kept by every possible successor: Disturbed admits every
    round Frozen or Assimilation admits. -/
theorem dominated_succ {row : Triad} {interface : Interface} {family next : Family}
    {u : Option Pull} {q : Nat} (dominated : Dominated family)
    (e : succ row interface family u q = some next) : Dominated next := by
  have lift : ∀ model, (∀ state, Contains (part family model) state →
      Contains (part family .Disturbed) state) →
      (∀ report source target, Step model row u report source target →
        Step .Disturbed row u report source target) →
      ∀ target, Contains (part next model) target → Contains (part next .Disturbed) target := by
    intro model included steps target present
    obtain ⟨source, report, member, step, inside⟩ :=
      (succ_exact row interface family u q model target).mp ⟨next, e, present⟩
    obtain ⟨next', e', present'⟩ := (succ_exact row interface family u q .Disturbed target).mpr
      ⟨source, report, included source member, steps report source target step, inside⟩
    rw [e] at e'; cases e'
    exact present'
  exact ⟨lift .Frozen dominated.1 (fun report source target => step_frozen_disturbed row u report
      source target),
    lift .Assimilation dominated.2 (fun report source target =>
      step_assimilation_disturbed row u report source target)⟩

/-- Domination holds along every history from a dominated start. -/
theorem dominated_along (ctx : Context) {start : Family} (dominated : Dominated start) :
    ∀ history family, along ctx start history = some family → Dominated family := by
  intro history
  induction history using List.reverseRecOn with
  | nil => intro family e; simp only [along, List.foldl_nil, Option.some.injEq] at e; rw [← e]
           exact dominated
  | append_singleton history entry ih =>
    intro family e
    obtain ⟨u, q⟩ := entry
    rw [along_snoc] at e
    cases prior : along ctx start history with
    | none => rw [prior] at e; cases e
    | some before' =>
      rw [prior] at e
      exact dominated_succ (ih before' prior) e

/-- Where Disturbed dominates and an undisturbed law's component holds a
    state, no regime claim holds. -/
theorem dominated_unnamed {family : Family} (dominated : Dominated family) {model : Model}
    (undisturbed : model ≠ .Disturbed) {state : AugmentedState}
    (present : Contains (part family model) state) (named : Model) :
    holdsB (.Regime named) family = false := by
  by_contra holds
  have identified : delayed_evidence.identify family = ok (.Named named) := by
    have := (claim_holds_exact (.Regime named) family).2.mp
      (by rw [holds_value]; simpa using holds)
    exact this
  obtain ⟨_, others⟩ := ((identify_exact family).2.1 named).mp identified
  have disturbed : Contains (part family .Disturbed) state := by
    cases model with
    | Frozen => exact dominated.1 state present
    | Assimilation => exact dominated.2 state present
    | Disturbed => exact absurd rfl undisturbed
  by_cases same : named = .Disturbed
  · subst same; exact others model undisturbed ⟨state, present⟩
  · exact others .Disturbed (Ne.symm same) ⟨state, disturbed⟩

private theorem exec_run {ctx : Context} {policy : Policy} {model : Model}
    {origin state : AugmentedState} {history : History}
    (exec : Exec ctx policy model origin history state) : Run ctx model origin history state := by
  induction exec with
  | nil => exact .nil _
  | snoc _ _ step inside ih => exact .snoc ih step inside

/-- The exact belief of an execution's history holds its state. -/
theorem exec_along {ctx : Context} {policy : Policy} {model : Model} {start : Family}
    {origin state : AugmentedState} {history : History}
    (admitted : Contains (part start model) origin)
    (exec : Exec ctx policy model origin history state) :
    ∃ family, along ctx start history = some family ∧ Contains (part family model) state := by
  have run := exec_run exec
  cases e : along ctx start history with
  | none => exact absurd run ((along_exact ctx start model history).2 e origin state admitted)
  | some family =>
    exact ⟨family, rfl, (((along_exact ctx start model history).1 family e state).mpr
      ⟨origin, admitted, run⟩)⟩

private theorem chosen_round_exists (ctx : Context) (model : Model) (u : Option Pull)
    (source : AugmentedState) :
    ∃ round : Report × AugmentedState × Nat, Step model ctx.row u round.1 source round.2.1 ∧
      ReportIn ctx.row ctx.interface round.2.2 round.1 := by
  obtain ⟨report, target, step⟩ := step_total model ctx.row u source
  obtain ⟨slot, _, _, inside⟩ := slot_report_in step ctx.interface
  exact ⟨(report, target, slot.val), step, inside⟩

/-- A chosen admitted round: report, reached state, slot. -/
noncomputable def chosenRound (ctx : Context) (model : Model) (u : Option Pull)
    (source : AugmentedState) : Report × AugmentedState × Nat :=
  Classical.choose (chosen_round_exists ctx model u source)

/-- One law followed under a policy: each round the policy acts the chosen
    round is taken; once it stops, the walk stays. -/
noncomputable def walk (ctx : Context) (policy : Policy) (model : Model) (origin : AugmentedState) :
    Nat → History × AugmentedState
  | 0 => ([], origin)
  | n + 1 =>
    match policy (walk ctx policy model origin n).1 with
    | .stop _ => walk ctx policy model origin n
    | .act u =>
      ((walk ctx policy model origin n).1 ++
          [(u, (chosenRound ctx model u (walk ctx policy model origin n).2).2.2)],
        (chosenRound ctx model u (walk ctx policy model origin n).2).2.1)

private theorem walk_exec (ctx : Context) (policy : Policy) (model : Model)
    (origin : AugmentedState) :
    ∀ n, Exec ctx policy model origin (walk ctx policy model origin n).1
      (walk ctx policy model origin n).2 := by
  intro n
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    cases chosen : policy (walk ctx policy model origin n).1 with
    | stop claim => simp only [walk, chosen]; exact ih
    | act u =>
      have spec := Classical.choose_spec
        (chosen_round_exists ctx model u (walk ctx policy model origin n).2)
      simp only [walk, chosen]
      exact .snoc ih chosen spec.1 spec.2

/-- **The regime goals, unboundedly, without König** (RQ27 §6.6; the direct
    counterrun the report omits): from a family in which Disturbed
    dominates, with an undisturbed law admitting the start state, no policy
    is surely eventually valid for a regime goal. The walk of that law is the
    counterexecution: it stops on an unestablished claim or never stops. -/
theorem regime_no_sure_eventual (ctx : Context) {start : Family} (dominated : Dominated start)
    (regime : ctx.goal = .IdentifyRegime ∨ ∃ named, ctx.goal = .AssertRegime named)
    {model : Model} (undisturbed : model ≠ .Disturbed) {origin : AugmentedState}
    (admitted : Contains (part start model) origin) (policy : Policy) :
    ¬ SureEventual ctx start policy := by
  classical
  rintro ⟨valid, finite⟩
  by_cases stops : ∃ n claim, policy (walk ctx policy model origin n).1 = .stop claim
  · obtain ⟨n, claim, stopped⟩ := stops
    have exec := walk_exec ctx policy model origin n
    obtain ⟨family, reached, present⟩ := exec_along admitted exec
    obtain ⟨allowed, holds⟩ := valid model origin _ _ claim admitted exec stopped family reached
    cases claim with
    | Regime named =>
      rw [dominated_unnamed (dominated_along ctx dominated _ family reached) undisturbed present]
        at holds
      cases holds
    | Current lean =>
      rcases regime with goal | ⟨named, goal⟩ <;> simp [allowedB, goal] at allowed
  · have acting : ∀ n, ∃ u, policy (walk ctx policy model origin n).1 = .act u := by
      intro n
      cases chosen : policy (walk ctx policy model origin n).1 with
      | stop claim => exact absurd ⟨n, claim, chosen⟩ stops
      | act u => exact ⟨u, rfl⟩
    choose input chosen using acting
    let entry : Nat → Option Pull × Nat := fun n =>
      (input n, (chosenRound ctx model (input n) (walk ctx policy model origin n).2).2.2)
    have next : ∀ n, walk ctx policy model origin (n + 1) =
        ((walk ctx policy model origin n).1 ++ [entry n],
          (chosenRound ctx model (input n) (walk ctx policy model origin n).2).2.1) := by
      intro n; simp only [walk, chosen n, entry]
    have histories : ∀ n, (walk ctx policy model origin n).1 = (List.range n).map entry := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [next n, ih, List.range_succ, List.map_append, List.map_singleton]
    have spec := fun n => Classical.choose_spec
      (chosen_round_exists ctx model (input n) (walk ctx policy model origin n).2)
    refine (finite model origin admitted).false
      { entries := entry, states := fun n => (walk ctx policy model origin n).2,
        reports := fun n => (chosenRound ctx model (input n) (walk ctx policy model origin n).2).1,
        initial := rfl, acts := fun n => by rw [← histories n]; exact chosen n,
        step := fun n => by rw [next n]; exact (spec n).1,
        observed := fun n => (spec n).2 }

section Fixtures

open Ethos.Verification.CertificateBundle

/-! ## Kernel fixtures at the model size

The RQ27 selected-support traps of the all-law start (the generator's
`*Selected*` fixtures), from the fully unknown start and from the mean
startup sample, are accepted in all sixteen contexts on every triad row: 9,
8, 8, 9, 11, 7, 6, 7 rich rows and 4, 13, 13, 4, 11, 11, 12, 11 coarse, in
the order identification of the law, its three assertions, identification
of the lean, its three assertions. The two named-law goals' whole losing
regions, 69 and 85 families, exceed the capacity. -/

/-- RQ27's fully unknown startup: every state of every law possible. -/
def unknownStart : Family := family 511 511 511

/-- The rich traps for the law's identification and its three assertions. -/
theorem selected_rich_law_accepted (row : Triad) :
    delayed_evidence.check_trap richSelectedIdentifyRegimeUnknown ⟨row, .Rich, .IdentifyRegime⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedIdentifyRegimeSampled ⟨row, .Rich, .IdentifyRegime⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertFrozenUnknown ⟨row, .Rich, (.AssertRegime .Frozen)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertFrozenSampled ⟨row, .Rich, (.AssertRegime .Frozen)⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertAssimilationUnknown ⟨row, .Rich, (.AssertRegime .Assimilation)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertAssimilationSampled ⟨row, .Rich, (.AssertRegime .Assimilation)⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertDisturbedUnknown ⟨row, .Rich, (.AssertRegime .Disturbed)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertDisturbedSampled ⟨row, .Rich, (.AssertRegime .Disturbed)⟩ fullStart =
      ok .Accepted := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases row <;> exact check_trap_of_N _ _ _ _ (by decide +kernel)

/-- The rich traps for the lean's identification and its three assertions. -/
theorem selected_rich_lean_accepted (row : Triad) :
    delayed_evidence.check_trap richSelectedIdentifyLeanUnknown ⟨row, .Rich, .IdentifyLean⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedIdentifyLeanSampled ⟨row, .Rich, .IdentifyLean⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertDeficiencyUnknown ⟨row, .Rich, (.AssertLean .«Ἔλλειψις»)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertDeficiencySampled ⟨row, .Rich, (.AssertLean .«Ἔλλειψις»)⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertMeanUnknown ⟨row, .Rich, (.AssertLean .«Μέσον»)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertMeanSampled ⟨row, .Rich, (.AssertLean .«Μέσον»)⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertExcessUnknown ⟨row, .Rich, (.AssertLean .«Ὑπερβολή»)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap richSelectedAssertExcessSampled ⟨row, .Rich, (.AssertLean .«Ὑπερβολή»)⟩ fullStart =
      ok .Accepted := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases row <;> exact check_trap_of_N _ _ _ _ (by decide +kernel)

/-- The coarse traps for the law's identification and its three assertions. -/
theorem selected_coarse_law_accepted (row : Triad) :
    delayed_evidence.check_trap coarseSelectedIdentifyRegimeUnknown ⟨row, .Coarse, .IdentifyRegime⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedIdentifyRegimeSampled ⟨row, .Coarse, .IdentifyRegime⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertFrozenUnknown ⟨row, .Coarse, (.AssertRegime .Frozen)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertFrozenSampled ⟨row, .Coarse, (.AssertRegime .Frozen)⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertAssimilationUnknown ⟨row, .Coarse, (.AssertRegime .Assimilation)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertAssimilationSampled ⟨row, .Coarse, (.AssertRegime .Assimilation)⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertDisturbedUnknown ⟨row, .Coarse, (.AssertRegime .Disturbed)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertDisturbedSampled ⟨row, .Coarse, (.AssertRegime .Disturbed)⟩ fullStart =
      ok .Accepted := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases row <;> exact check_trap_of_N _ _ _ _ (by decide +kernel)

/-- The coarse traps for the lean's identification and its three assertions. -/
theorem selected_coarse_lean_accepted (row : Triad) :
    delayed_evidence.check_trap coarseSelectedIdentifyLeanUnknown ⟨row, .Coarse, .IdentifyLean⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedIdentifyLeanSampled ⟨row, .Coarse, .IdentifyLean⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertDeficiencyUnknown ⟨row, .Coarse, (.AssertLean .«Ἔλλειψις»)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertDeficiencySampled ⟨row, .Coarse, (.AssertLean .«Ἔλλειψις»)⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertMeanUnknown ⟨row, .Coarse, (.AssertLean .«Μέσον»)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertMeanSampled ⟨row, .Coarse, (.AssertLean .«Μέσον»)⟩ fullStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertExcessUnknown ⟨row, .Coarse, (.AssertLean .«Ὑπερβολή»)⟩ unknownStart =
      ok .Accepted ∧
    delayed_evidence.check_trap coarseSelectedAssertExcessSampled ⟨row, .Coarse, (.AssertLean .«Ὑπερβολή»)⟩ fullStart =
      ok .Accepted := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases row <;> exact check_trap_of_N _ _ _ _ (by decide +kernel)

/-- The report's fourth mutant (RQ27 §11.4): the Disturbed-only start's trap
    for Frozen's assertion is rejected under Disturbed's, whose goal its
    first row already meets. The goal is the caller's, not the trap's. -/
theorem disturbed_trap_bound_to_its_goal (row : Triad) :
    delayed_evidence.check_trap richDisturbedAssertFrozen ⟨row, .Rich, .AssertRegime .Frozen⟩
      (family 0 0 511) = ok .Accepted ∧
    delayed_evidence.check_trap richDisturbedAssertFrozen ⟨row, .Rich, .AssertRegime .Disturbed⟩
      (family 0 0 511) = ok (.TerminalRow 0#u8) := by
  refine ⟨?_, ?_⟩ <;> cases row <;> exact check_trap_of_N _ _ _ _ (by decide +kernel)

/-- **N3 at the model size**: from the all-law start under either startup
    convention, in all sixteen contexts and on every triad row, no policy is
    surely eventually valid. -/
theorem all_law_never_sure (row : Triad) (interface : Interface) (goal : Goal) (policy : Policy) :
    ¬ SureEventual ⟨row, interface, goal⟩ unknownStart policy ∧
      ¬ SureEventual ⟨row, interface, goal⟩ fullStart policy := by
  have both := fun {trapU trapS : Trap} {ctx : Context}
      (hU : delayed_evidence.check_trap trapU ctx unknownStart = ok .Accepted)
      (hS : delayed_evidence.check_trap trapS ctx fullStart = ok .Accepted) =>
    And.intro (accepted_trap_no_sure_eventual trapU ctx _ hU policy)
      (accepted_trap_no_sure_eventual trapS ctx _ hS policy)
  cases interface
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := selected_rich_law_accepted row
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := selected_rich_lean_accepted row
    rcases goal with _ | model | _ | lean
    · exact both l1 l2
    · cases model
      · exact both l3 l4
      · exact both l5 l6
      · exact both l7 l8
    · exact both c1 c2
    · cases lean
      · exact both c5 c6
      · exact both c7 c8
      · exact both c3 c4
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := selected_coarse_law_accepted row
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := selected_coarse_lean_accepted row
    rcases goal with _ | model | _ | lean
    · exact both l1 l2
    · cases model
      · exact both l3 l4
      · exact both l5 l6
      · exact both l7 l8
    · exact both c1 c2
    · cases lean
      · exact both c5 c6
      · exact both c7 c8
      · exact both c3 c4

/-- The regime goals from the mean-sample all-law start by the walk of
    Frozen alone, with no tree lemma and no trap. -/
theorem full_start_regime_walk (row : Triad) (interface : Interface) (policy : Policy) :
    ¬ SureEventual ⟨row, interface, .IdentifyRegime⟩ fullStart policy ∧
      ∀ named, ¬ SureEventual ⟨row, interface, .AssertRegime named⟩ fullStart policy := by
  have dominated : Dominated fullStart := by
    unfold Dominated Included; simp only [Contains]; decide
  have admitted : Contains (part fullStart .Frozen) ⟨.«Μέσον», .«Μέσον»⟩ := by
    simp only [Contains]; decide
  exact ⟨regime_no_sure_eventual _ dominated (.inl rfl) (by decide) admitted policy,
    fun named => regime_no_sure_eventual _ dominated (.inr ⟨named, rfl⟩) (by decide) admitted
      policy⟩

end Fixtures

/-- info: 'Ethos.Verification.TrapComplete.step_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms step_total

/-- info: 'Ethos.Verification.TrapComplete.succ_nonempty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms succ_nonempty

/-- info: 'Ethos.Verification.TrapComplete.succ_lt_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms succ_lt_width

/-- info: 'Ethos.Verification.TrapComplete.round_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms round_total

/-- info: 'Ethos.Verification.TrapComplete.losing_successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms losing_successor

/-- info: 'Ethos.Verification.TrapComplete.chosen_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chosen_spec

/-- info: 'Ethos.Verification.TrapComplete.support_losing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms support_losing

/-- info: 'Ethos.Verification.TrapComplete.trap_cell_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_cell_accept

/-- info: 'Ethos.Verification.TrapComplete.trap_rows_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_rows_accept

/-- info: 'Ethos.Verification.TrapComplete.check_trap_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_trap_accept

/-- info: 'Ethos.Verification.TrapComplete.trap_encode_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_encode_accepts

/-- info: 'Ethos.Verification.TrapComplete.accepted_losing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepted_losing

/-- info: 'Ethos.Verification.TrapComplete.trap_complete_with_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_complete_with_support

/-- info: 'Ethos.Verification.TrapComplete.unbounded_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unbounded_root

/-- info: 'Ethos.Verification.TrapComplete.prefix_of_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms prefix_of_append

/-- info: 'Ethos.Verification.TrapComplete.branch_of_unbounded_finite_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms branch_of_unbounded_finite_tree

/-- info: 'Ethos.Verification.TrapComplete.unending_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unending_prefix

/-- info: 'Ethos.Verification.TrapComplete.sure_eventual_has_uniform_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sure_eventual_has_uniform_horizon

/-- info: 'Ethos.Verification.TrapComplete.accepted_trap_no_sure_eventual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms accepted_trap_no_sure_eventual

/-- info: 'Ethos.Verification.TrapComplete.dominated_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dominated_succ

/-- info: 'Ethos.Verification.TrapComplete.dominated_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dominated_along

/-- info: 'Ethos.Verification.TrapComplete.dominated_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dominated_unnamed

/-- info: 'Ethos.Verification.TrapComplete.exec_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exec_along

/-- info: 'Ethos.Verification.TrapComplete.regime_no_sure_eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regime_no_sure_eventual

/-- info: 'Ethos.Verification.TrapComplete.selected_rich_law_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selected_rich_law_accepted

/-- info: 'Ethos.Verification.TrapComplete.selected_rich_lean_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selected_rich_lean_accepted

/-- info: 'Ethos.Verification.TrapComplete.selected_coarse_law_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms selected_coarse_law_accepted

/-- info: 'Ethos.Verification.TrapComplete.selected_coarse_lean_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms selected_coarse_lean_accepted

/-- info: 'Ethos.Verification.TrapComplete.disturbed_trap_bound_to_its_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disturbed_trap_bound_to_its_goal

/-- info: 'Ethos.Verification.TrapComplete.all_law_never_sure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_law_never_sure

/-- info: 'Ethos.Verification.TrapComplete.full_start_regime_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms full_start_regime_walk

end Ethos.Verification.TrapComplete
