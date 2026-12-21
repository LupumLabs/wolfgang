import LinkedStance.Funs
import Ethos.Verification.TableClosure

open Aeneas Aeneas.Std Result

/-!
# Predecessor-linked stances (RQ30 §6, §7, §8, §9; RQ36 §5, §6, §7; RQ45 §4, §8, §10)

The private `linked_stance` test target keeps verified bodies in a 64-slot
grow-only store keyed by the body itself (RQ45 §4.2): the slots hold a strictly
increasing list of bodies in the canonical order `rankN` (the bytes' order),
then vacancies, so a store is a set and two unequal bodies under one
identifier are both kept. `mint.insert` is the only writer: a held body is a
no-op, a new body takes its canonical place, and a full store refuses with
`Defect.Full`, never silently. The identifier is derived: `ident`, a symbolic
injective encoding of party, proposal, operation and context on a declared
domain standing where the report puts SHA-512/256, or under `Digest.Aliased a
b` the same with `b` moved under `a`'s identifier, a synthetic collision. The
seal is a free witness kept on the record; the store holds no witness and no
stamp. A body names its predecessor's identifier through its context (`Legacy`,
`First`, `Successor p`); `verify` is the stateless boundary (unsigned records,
First retractions and bodies outside the encoding refused, the witness and
stamp dropped). The theorems are about the extracted bodies, for every
in-memory value, except where they name the reference delivery `deliverP`
(the first-arrival writer on a `View`, the subject of chain A, E and F below
and of `report_first_wins_order`); `view_apply` carries those to the
production delivery `applyP`, as `witness_apply`, `second_witness_apply`,
`stamps_apply`, `pending_apply` and `legacy_apply`, and `guarded_replay` covers
`replay_noop` and `held_replay`. The order theorems `delivery_order` and
`heads_delivery_order` stay reference-only; the production order theorems are
`store_delivery_order` and `guarded_delivery_order`, with no premise.

`view` indexes the held bodies by `ident` into a `View`, the identifier-keyed
table the clean fold (`closure`, `heads`, `effect`) reads. Its writer is
`first_wins`: collision-free under `Exact` on the domain, so `view` uses it,
and under a colliding digest the reference whose first arrival wins, a witness
only. The report's chain, in the lane's names, over `View`:

* A, evidence normalization: `delivery_order`, `heads_delivery_order` (P3),
  `replay_noop` (P1, P4 A), `stamps_irrelevant` (stamps and witnesses), and
  `witness_invariance` (a second witness of a delivered body changes no store,
  head or effect), here for the reference delivery `deliverP`;
* B, one successor: `one_successor` (the grammar fixes the body, `ident` the
  slot) and `report_two_devices`;
* C, one predecessor: `walk`, the ancestry lemmas (`Anc`, `succ_split`,
  `anc_first`) and `retraction_binds_target` (P5);
* D, one path, one head: `compare`, `head_unique`, `one_head`,
  `effect_follows_head`;
* E, replay safety: `replay_noop`, `retired_never_head` (P4 B),
  `report_linked_chain`;
* F, monotone evidence: `closure_monotone`, `deliver_extends`,
  `pending_then_valid` (§9.4), `legacy_isolation` (P8);
* G, the computational boundary: `Collisionless` (equal identifiers give equal
  bodies) on the reference's order theorems; `ident_collisionless` discharges
  it for the lane's encoding (`ident_injective`).

The guarded fold (RQ45 §8.1, R20), over the body-keyed store: `guarded`
returns `Clean` (a reading and the sole head's slot) or `Blocked` (a cause), in
the order collision (`affected`, over `collisions`), fork (`forked`, over the
body-level closure `admitted`), the legacy rule when nothing linked is
admitted, exactly one head (`tops`); `positive` holds only for a clean
`Upheld`. `Adm` is the closure as a statement about bodies (`admitted_iff`).
Proved: `store_delivery_order` and `guarded_delivery_order` (T7) with no
collision premise, `guarded_replay`; `root_det` and `succ_det`, the obligations
a grammar extension must re-prove, and from them `fork_needs_collision` (§3.1),
`top_unique`, `top_exists` and `blocked_only_collision` (T6: the fork and
topology causes are unreachable, kept for totality); `blocked_persists` (T9);
`positive_sound` (T10: a positive reading is a clean endorsement by the sole
head, `Blocked` is never positive, a linked context is never read by the legacy
rule), with `linked_persists` and `no_resurrection` carrying the last clause
across growth; `clean_of_collisionless` (T4: on a naming agreeing with `ident`
on the held bodies the fold is `Clean (effect (view s))`, so every head theorem
on `View` applies) and `exact_never_blocked`. The `guarded_*` corollaries state
these over the extracted `guarded`. Capacity is stated, not assumed: `room`
and `apply_spec` show the 62 encodable bodies never meet `Full`, and reachable
stores start from the extracted `mint.empty` (`empty_eq`).

The two rejected identities are reference folds over the arrival log
(`ref_heads`, beside `lww`): `BySeal`, the lane's former seal-keyed fold, and
`Hybrid`, body identity with a witness-valued predecessor. Kernel witnesses
(`decide +kernel`): the legacy replay that `lww` lets win
(`report_legacy_replay`), the First, retraction, renewal chain
(`report_linked_chain`), the pending retraction (`report_pending`), two devices
(`report_two_devices`), one withdrawal signed twice giving two heads under
`BySeal` and one under body identity (`report_signature_fork`), two
withdrawals naming two witnesses of one root, both admitted by `Hybrid` and one
by body identity (`report_hybrid_fork`); and for RQ45 the headless cycle
(`report_headless_collision`), the one-head collision with a fork
(`report_one_head_collision`), the first-arrival writer's order dependence
(`report_first_wins_order`), the context scope of the block
(`report_collision_scope`) and the capacity rule (`report_capacity`).

Identifiers are `U8` in 0..64; 255 marks a body outside the domain. No
determinism of the signer is assumed anywhere.
-/

namespace Ethos.Verification.LinkedStance

open linked_stance Ethos.Verification.TableClosure

deriving instance DecidableEq for linked_stance.Operation, linked_stance.Context,
  linked_stance.Body, linked_stance.Record, linked_stance.Stance, linked_stance.Defect,
  linked_stance.Entry, linked_stance.Outcome

deriving instance DecidableEq for linked_stance.View, linked_stance.mint.Store, linked_stance.Log, linked_stance.Naming

deriving instance DecidableEq for linked_stance.Digest, linked_stance.Cause, linked_stance.Guarded,
  core.result.Result

instance : Inhabited Entry := ⟨.Vacant⟩
instance : Inhabited Record := ⟨⟨⟨0#u8, 0#u8, .Endorse, .Legacy⟩, 0#u8, 0#u8, false⟩⟩

/-! ## Arrays as functions on 0..64 -/

theorem index_cast {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (x : U8)
    (h : x.val < n.val) : Array.index_usize a (UScalar.cast .Usize x) = ok (cell a x.val) := by
  have hl : x.val < a.val.length := by rw [len]; exact h
  simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl, cell,
    List.getD_eq_getElem?_getD]

theorem index_lit {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize a i = ok (cell a i.val) := by
  have hl : i.val < a.val.length := by rw [len]; exact h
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

theorem u8_ge (a b : U8) : a >= b ↔ b.val ≤ a.val := by simp [GE.ge, UScalar.le_equiv]
theorem u8_lt (a b : U8) : a < b ↔ a.val < b.val := by simp [UScalar.lt_equiv]
theorem u8_le (a b : U8) : a <= b ↔ a.val ≤ b.val := by simp [UScalar.le_equiv]
theorem u8_eq (a b : U8) : a = b ↔ a.val = b.val := UScalar.eq_equiv a b
theorem u8_bound (a : U8) : a.val < 256 := by
  have := a.hBounds; simpa [UScalarTy.numBits] using this

theorem u8_succ (x : U8) (h : x.val < 255) : ∃ y, x + 1#u8 = ok y ∧ y.val = x.val + 1 := by
  have sum := UScalar.add_equiv x 1#u8
  split at sum <;> simp_all
  omega

theorem u8_pred (x : U8) (h : x.val ≠ 0) : ∃ y, x - 1#u8 = ok y ∧ y.val + 1 = x.val := by
  have difference := UScalar.sub_equiv x 1#u8
  split at difference <;> simp_all

theorem u8_add (x y : U8) (h : x.val + y.val < 256) : ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have sum := UScalar.add_equiv x y
  split at sum <;> simp_all

theorem u8_sub (x y : U8) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  have difference := UScalar.sub_equiv x y
  split at difference <;> simp_all; omega

/-! ## Loops over the 64 slots

Each extracted loop is recursion on a `U8` index. `map_loop` turns a
pointwise rewrite into its table, `search_loop` a search into `anyFrom`. -/

def anyFrom (i : Nat) (p : Nat → Bool) : Bool :=
  (List.range 64).any (fun k => decide (i ≤ k) && p k)

theorem anyFrom_true {i : Nat} {p : Nat → Bool} :
    anyFrom i p = true ↔ ∃ k, i ≤ k ∧ k < 64 ∧ p k = true := by
  simp only [anyFrom, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, h, l, e⟩; exact ⟨k, l, h, e⟩
  · rintro ⟨k, l, h, e⟩; exact ⟨k, h, l, e⟩

theorem anyFrom_step (i : Nat) (p : Nat → Bool) (h : i < 64) :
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

theorem anyFrom_stop (i : Nat) (p : Nat → Bool) (h : 64 ≤ i) : anyFrom i p = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨k, l, u, _⟩ := anyFrom_true.mp e
  omega

theorem map_loop {α β : Type} [Inhabited α] (L : U8 → Array α 64#usize → Result β)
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

theorem search_loop (L : U8 → Result Bool) (p : Nat → Bool) (found : Bool)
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


theorem ite_ok (c : Prop) [Decidable c] (x : Bool) :
    (if c then ok x else ok false : Result Bool) = ok (decide c && x) := by
  by_cases h : c <;> simp [h]

theorem v64 : (64#u8).val = 64 := by simp
theorem v0 : (0#u8).val = 0 := by simp

theorem not_ge_64 (i : U8) (h : i.val < 64) : ¬ (i >= 64#u8) := by
  rw [u8_ge, v64]; omega

theorem ge_64 (i : U8) (h : 64 ≤ i.val) : i >= 64#u8 := by
  rw [u8_ge, v64]; omega

theorem lt64 (i : U8) (h : i.val < 64) : i.val < (64#usize).val := by simpa using h

theorem same_table_step (l r : Table) (i : U8) (h : i.val < 64) :
    same_table l r i =
      if (cell l i.val != cell r i.val) then ok false else (i + 1#u8) >>= same_table l r := by
  rw [same_table]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]

theorem same_table_eq (l r : Table) : same_table l r 0#u8 = ok (decide (l = r)) := by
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


/-! ## The identifier (RQ36 §5)

`ident` is the body's identity: a symbolic injective encoding on a declared
domain (parties 0 and 1, the one proposal 7), standing where the report puts
SHA-512/256. No witness and no stamp enters it; 255 marks a body outside the
domain, which the boundary refuses. Each step equals a `Nat` model. -/

def classN (pa : U8) : Operation → Nat
  | .Endorse => if pa = 0#u8 then 0 else 2
  | .Retract => if pa = 0#u8 then 1 else 3

def firstN (pa : U8) : Operation → Nat
  | .Endorse => if pa = 0#u8 then 4 else 22
  | .Retract => 255

def startN (pa : U8) : Nat := if pa = 0#u8 then 4 else 22

def chainN (start : Nat) (o : Operation) (p : Nat) : Nat :=
  if p < start then 255
  else if 17 ≤ p - start then 255
  else match o with
    | .Endorse => if 9 ≤ p - start then p - 8 else 255
    | .Retract => if p - start < 9 then p + 9 else 255

def baseN (c : Nat) : Nat := if c = 0 then 40 else if c = 1 then 46 else if c = 2 then 52 else 58

def strayN (c p : Nat) : Nat := if 6 ≤ p then 255 else baseN c + p

def succN (pa : U8) (o : Operation) (c p : Nat) : Nat :=
  if chainN (startN pa) o p < 64 then chainN (startN pa) o p else strayN c p

def domainP (b : Body) : Bool := decide (b.party.val < 2) && decide (b.proposal = 7#u8)

def identN (b : Body) : Nat :=
  if domainP b then
    match b.context with
    | .Legacy => classN b.party b.operation
    | .First => firstN b.party b.operation
    | .Successor p => succN b.party b.operation (classN b.party b.operation) p.val
  else 255

/-- A `U8` computation that returns `n`. -/
def Gives (r : Result U8) (n : Nat) : Prop := ∃ u, r = ok u ∧ u.val = n

theorem gives_lit (u : U8) : Gives (ok u) u.val := ⟨u, rfl, rfl⟩

theorem class_of_eq (pa : U8) (o : Operation) : Gives (class_of pa o) (classN pa o) := by
  cases o <;> by_cases h : pa = 0#u8 <;> simp [class_of, classN, h, Gives]

theorem first_ident_eq (pa : U8) (o : Operation) : Gives (first_ident pa o) (firstN pa o) := by
  cases o <;> by_cases h : pa = 0#u8 <;> simp [first_ident, firstN, is_retract, h, Gives]

theorem chain_ident_eq (start : U8) (o : Operation) (p : U8) (hs : start.val ≤ 22) :
    Gives (chain_ident start o p) (chainN start.val o p.val) := by
  unfold chain_ident chainN
  by_cases h1 : p.val < start.val
  · simp [h1, Gives]
  · obtain ⟨d, hd, dv⟩ := u8_sub p start (by omega)
    simp only [show ¬ p < start by simpa using h1, if_false, h1, hd, bind_tc_ok, ← dv]
    have hp8 : 9 ≤ d.val → ∃ z, p - 8#u8 = ok z ∧ z.val = p.val - 8 := fun h3 => by
      obtain ⟨z, hz, zv⟩ := u8_sub p 8#u8 (by simp; omega); exact ⟨z, hz, by simpa using zv⟩
    have hp9 : d.val < 9 → ∃ z, p + 9#u8 = ok z ∧ z.val = p.val + 9 := fun h3 => by
      obtain ⟨z, hz, zv⟩ := u8_add p 9#u8 (by simp; omega); exact ⟨z, hz, by simpa using zv⟩
    by_cases h2 : 17 ≤ d.val
    · simp [h2, Gives]
    · cases o
      · by_cases h3 : 9 ≤ d.val
        · obtain ⟨z, hz, zv⟩ := hp8 h3; simp [h2, h3, hz, zv, Gives]
        · simp [h2, h3, Gives]
      · by_cases h3 : d.val < 9
        · obtain ⟨z, hz, zv⟩ := hp9 h3; simp [h2, h3, hz, zv, Gives]
        · simp [h2, h3, Gives]

theorem stray_ident_eq (c p : U8) : Gives (stray_ident c p) (strayN c.val p.val) := by
  unfold stray_ident strayN baseN
  by_cases h : 6 ≤ p.val
  · simp [h, Gives]
  · have add : ∀ b : U8, b.val ≤ 58 → ∃ z, b + p = ok z ∧ z.val = b.val + p.val :=
      fun b hb => u8_add b p (by omega)
    simp only [if_neg h, show ¬ (p >= 6#u8) by simp; omega, if_false]
    by_cases e0 : c = 0#u8
    · obtain ⟨z, hz, zv⟩ := add 40#u8 (by simp); subst e0; simp_all [Gives]
    · by_cases e1 : c = 1#u8
      · obtain ⟨z, hz, zv⟩ := add 46#u8 (by simp); subst e1; simp_all [Gives]
      · by_cases e2 : c = 2#u8
        · obtain ⟨z, hz, zv⟩ := add 52#u8 (by simp); subst e2; simp_all [Gives]
        · have n0 : c.val ≠ 0 := fun q => e0 ((u8_eq _ _).mpr (by simpa using q))
          have n1 : c.val ≠ 1 := fun q => e1 ((u8_eq _ _).mpr (by simpa using q))
          have n2 : c.val ≠ 2 := fun q => e2 ((u8_eq _ _).mpr (by simpa using q))
          obtain ⟨z, hz, zv⟩ := add 58#u8 (by simp)
          simp_all [Gives]

theorem successor_ident_eq (pa : U8) (o : Operation) (c p : U8) :
    Gives (successor_ident pa o c p) (succN pa o c.val p.val) := by
  unfold successor_ident succN
  have start : ∃ st : U8, (if pa = 0#u8 then ok 4#u8 else ok 22#u8 : Result U8) = ok st ∧
      st.val = startN pa ∧ st.val ≤ 22 := by
    unfold startN; by_cases h : pa = 0#u8 <;> simp [h]
  obtain ⟨st, hst, sv, sl⟩ := start
  rw [hst, bind_tc_ok]
  obtain ⟨l, hl, lv⟩ := chain_ident_eq st o p sl
  rw [hl, bind_tc_ok, ← sv, ← lv]
  by_cases h : l.val < 64
  · simp [h, Gives]
  · simp only [show ¬ l < 64#u8 by simpa using h, if_false, h]
    exact stray_ident_eq c p

theorem in_domain_eq (b : Body) : in_domain b = ok (domainP b) := by
  unfold in_domain domainP
  by_cases h : b.party.val < 2 <;> simp [h]

/-- The identifier is a function of the body alone, equal to its model. -/
theorem ident_eq (b : Body) : Gives (ident b) (identN b) := by
  unfold ident identN
  rw [in_domain_eq, bind_tc_ok]
  cases domainP b
  · exact gives_lit _
  · simp only [if_true]
    obtain ⟨c, hc, cv⟩ := class_of_eq b.party b.operation
    rw [hc, bind_tc_ok]
    cases b.context with
    | Legacy => exact ⟨c, rfl, cv⟩
    | First => exact first_ident_eq _ _
    | Successor p => rw [← cv]; exact successor_ident_eq _ _ _ _

def opBit : Operation → Nat
  | .Endorse => 0
  | .Retract => 1

def tagOf : Context → Nat × Nat
  | .Legacy => (0, 0)
  | .First => (1, 0)
  | .Successor p => (2, p.val)

/-- The inverse of `identN` on 0..64: party, operation bit, context tag, predecessor. -/
def decodeN (k : Nat) : Nat × Nat × Nat × Nat :=
  if k < 4 then (k / 2, k % 2, 0, 0)
  else if k = 4 then (0, 0, 1, 0)
  else if k = 22 then (1, 0, 1, 0)
  else if k < 40 then
    let pa := if k < 22 then 0 else 1
    let st := if k < 22 then 4 else 22
    if k - st < 9 then (pa, 0, 2, k + 8) else (pa, 1, 2, k - 9)
  else ((k - 40) / 6 / 2, (k - 40) / 6 % 2, 2, (k - 40) % 6)


/-- The encoding over `Nat` fields: party, operation bit, context tag. -/
def encodeNat (pa ob : Nat) : Nat × Nat → Nat
  | (0, _) => pa * 2 + ob
  | (1, _) => if ob = 0 then (if pa = 0 then 4 else 22) else 255
  | (_, p) =>
    let st := if pa = 0 then 4 else 22
    let ch := if p < st then 255 else if 17 ≤ p - st then 255
      else if ob = 0 then (if 9 ≤ p - st then p - 8 else 255)
      else (if p - st < 9 then p + 9 else 255)
    if ch < 64 then ch else strayN (pa * 2 + ob) p

def decodeCheck : Bool :=
  (List.range 2).all fun pa => (List.range 2).all fun ob => (List.range 3).all fun t =>
    (List.range 256).all fun p => !decide (encodeNat pa ob (t, p) < 64) ||
      decide (decodeN (encodeNat pa ob (t, p)) = (pa, ob, t, if t = 2 then p else 0))

theorem decode_check : decodeCheck = true := by decide +kernel

theorem decode_encode {pa ob t p : Nat} (h1 : pa < 2) (h2 : ob < 2) (h3 : t < 3) (h4 : p < 256)
    (lt : encodeNat pa ob (t, p) < 64) :
    decodeN (encodeNat pa ob (t, p)) = (pa, ob, t, if t = 2 then p else 0) := by
  have c := decode_check
  simp only [decodeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at c
  rcases c pa h1 ob h2 t h3 p h4 with n | e
  · exact absurd lt n
  · exact e

theorem ident_nat (b : Body) (d : domainP b = true) :
    identN b = encodeNat b.party.val (opBit b.operation) (tagOf b.context) := by
  obtain ⟨pa, ra, oa, ca⟩ := b
  have p2 : pa.val < 2 := by simp [domainP] at d; omega
  have z : pa = 0#u8 ↔ pa.val = 0 := by rw [u8_eq]; simp
  simp only [identN, d, if_true]
  rcases (by omega : pa.val = 0 ∨ pa.val = 1) with h | h <;>
    cases ca <;> cases oa <;>
    simp [classN, firstN, succN, chainN, startN, encodeNat, opBit, tagOf, z, h]

/-- The encoding is injective on its domain: equal identifiers below 64 give
    equal bodies. -/
theorem ident_injective {a b : Body} (lt : identN a < 64) (e : identN a = identN b) : a = b := by
  have dom : ∀ c : Body, identN c < 64 → domainP c = true := fun c h => by
    cases q : domainP c
    · simp [identN, q] at h
    · rfl
  have da := dom a lt
  have db := dom b (by omega)
  have fields : ∀ c : Body, domainP c = true → identN c < 64 →
      decodeN (identN c) = (c.party.val, opBit c.operation, (tagOf c.context).1,
        if (tagOf c.context).1 = 2 then (tagOf c.context).2 else 0) := fun c dc hc => by
    rw [ident_nat c dc] at hc ⊢
    have p2 : c.party.val < 2 := by simp [domainP] at dc; omega
    have o2 : opBit c.operation < 2 := by cases c.operation <;> simp [opBit]
    have t3 : (tagOf c.context).1 < 3 := by cases c.context <;> simp [tagOf]
    have pv : (tagOf c.context).2 < 256 := by
      cases c.context <;> simp [tagOf]; exact u8_bound _
    exact decode_encode p2 o2 t3 pv hc
  have fa := fields a da lt
  have fb := fields b db (by omega)
  rw [e, fb] at fa
  obtain ⟨pa, ra, oa, ca⟩ := a
  obtain ⟨pb, rb, ob, cb⟩ := b
  simp only [domainP, Bool.and_eq_true, decide_eq_true_eq] at da db
  simp only [Prod.mk.injEq] at fa
  obtain ⟨f1, f2, f3, f4⟩ := fa
  have : pa = pb := (u8_eq _ _).mpr f1.symm
  subst this
  rw [da.2, db.2]
  have : oa = ob := by cases oa <;> cases ob <;> simp_all [opBit]
  subst this
  cases ca <;> cases cb <;> simp_all [tagOf]
  exact (u8_eq _ _).mpr f4.symm

/-! ## The boundary and the index

`verify` is the stateless boundary. A `View` is the identifier-keyed table
the clean fold reads: `view` builds it from the body-keyed store, and the
reference writer `first_wins` (`insertP` under `ident`, `winsP` under any
digest) writes it at the body's identifier, keeping the first arrival. A held
identifier is never rewritten. -/

def firstP : Context → Bool
  | .First => true
  | _ => false

def legacyP : Context → Bool
  | .Legacy => true
  | _ => false

def retractP : Operation → Bool
  | .Retract => true
  | .Endorse => false

theorem is_first_eq (c : Context) : is_first c = ok (firstP c) := by cases c <;> rfl
theorem is_legacy_eq (c : Context) : is_legacy c = ok (legacyP c) := by cases c <;> rfl
theorem is_retract_eq (o : Operation) : is_retract o = ok (retractP o) := by cases o <;> rfl

theorem same_operation_eq (l r : Operation) : same_operation l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_context_eq (l r : Context) : same_context l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> simp [same_context]

/-- Body equality, the canonical bytes' equality (RQ45 §4.2). -/
theorem same_body_eq (l r : Body) : same_body l r = ok (decide (l = r)) := by
  obtain ⟨pa, pr, o, c⟩ := l
  obtain ⟨pa', pr', o', c'⟩ := r
  unfold same_body
  by_cases e1 : pa = pa' <;> by_cases e2 : pr = pr' <;> by_cases e3 : o = o' <;>
    simp [e1, e2, e3, same_operation_eq, same_context_eq]

/-- The store's identifier: `ident`, or `ident` with `b` moved under `a`'s
    identifier, a synthetic digest collision (RQ45 §4.1, §13). -/
def digestN : Digest → Body → Nat
  | .Exact, x => identN x
  | .Aliased a b, x => if x = b then identN a else identN x

theorem digest_eq (n : Digest) (x : Body) : Gives (digest n x) (digestN n x) := by
  cases n with
  | Exact => exact ident_eq x
  | Aliased a b =>
    unfold digest digestN
    dsimp only
    rw [same_body_eq, bind_tc_ok]
    by_cases e : x = b
    · simp only [e, decide_true, if_true]; exact ident_eq a
    · simp only [e, decide_false, Bool.false_eq_true, if_false]; exact ident_eq x

def verifyP (r : Record) : core.result.Result Stance Defect :=
  if r.valid then
    if firstP r.body.context && retractP r.body.operation then .Err .FirstRetraction
    else if 64 ≤ identN r.body then .Err .Unencodable
    else .Ok ⟨r.body⟩
  else .Err .Unsigned

theorem verify_eq (r : Record) : verify r = ok (verifyP r) := by
  obtain ⟨u, hu, uv⟩ := ident_eq r.body
  unfold verify verifyP
  cases hv : r.valid <;> cases hc : firstP r.body.context <;>
    cases ho : retractP r.body.operation <;>
    simp [is_first_eq, is_retract_eq, hc, ho, hu, uv] <;>
    by_cases h : 64 ≤ identN r.body <;> simp [h]

def emptyView : View := ⟨Array.repeat 64#usize .Vacant⟩

theorem cell_default {α : Type} [Inhabited α] (a : Array α 64#usize) (k : Nat) (h : 64 ≤ k) :
    cell a k = default := by
  have : a.val.length ≤ k := by rw [len64]; exact h
  simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

theorem lookup_eq (s : View) (i : U8) : lookup s i = ok (cell s.slots i.val) := by
  unfold lookup
  by_cases h : i.val < 64
  · simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  · rw [if_pos (ge_64 i (by omega)), cell_default _ _ (by omega)]; rfl

def fillP (e : Entry) (x : Stance) : Entry :=
  match e with
  | .Vacant => .Kept x
  | .Kept y => .Kept y

def insertP (s : View) (x : Stance) : View :=
  if 64 ≤ identN x.body then s
  else ⟨tab (fun j => if j = identN x.body then fillP (cell s.slots j) x else cell s.slots j)⟩

/-- The rejected first-arrival writer under any digest (RQ45 §4.2); on `Exact`
    it is `insertP`. -/
def winsP (s : View) (n : Digest) (x : Stance) : View :=
  if 64 ≤ digestN n x.body then s
  else ⟨tab (fun j => if j = digestN n x.body then fillP (cell s.slots j) x else cell s.slots j)⟩

theorem wins_exact (s : View) (x : Stance) : winsP s .Exact x = insertP s x := rfl

/-- The reference delivery: the boundary, then the first-arrival writer under
    `ident`. The production delivery is `storeP` on the body-keyed store. -/
def deliverP (s : View) (r : Record) : View :=
  match verifyP r with
  | .Ok x => insertP s x
  | .Err _ => s

theorem view_ext {a b : View} (h : ∀ j < 64, cell a.slots j = cell b.slots j) : a = b := by
  cases a; cases b; congr 1; exact array_ext (fun j hj => h j (by simpa using hj))

theorem first_wins_eq (s : View) (n : Digest) (x : Stance) :
    first_wins s n x = ok (winsP s n x) := by
  obtain ⟨u, hu, uv⟩ := digest_eq n x.body
  unfold first_wins winsP
  rw [hu, bind_tc_ok, ← uv]
  by_cases h : 64 ≤ u.val
  · simp [ge_64 _ h, h]
  · have hk : u.val < 64 := by omega
    simp only [not_ge_64 _ hk, if_false, h, lift, bind_tc_ok, index_cast _ _ (lt64 _ hk)]
    cases e : cell s.slots u.val with
    | Vacant =>
      simp only [update_cast _ _ _ hk, bind_tc_ok, Result.ok.injEq]
      congr 2; funext j
      by_cases q : j = u.val
      · subst q; simp [e, fillP]
      · simp [q]
    | Kept y =>
      simp only [Result.ok.injEq]
      apply view_ext; intro j hj
      rw [cell_tab _ hj]
      by_cases q : j = u.val
      · subst q; simp [e, fillP]
      · simp [q]

theorem insert_cell (s : View) (x : Stance) (j : Nat) (hj : j < 64) :
    cell (insertP s x).slots j =
      if identN x.body = j then fillP (cell s.slots j) x else cell s.slots j := by
  unfold insertP
  by_cases h : 64 ≤ identN x.body
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, cell_tab _ hj]
    by_cases e : j = identN x.body
    · subst e; simp
    · simp [e, Ne.symm e]

/-- Theorem G's premise, the report's finite collision-free execution: two
    encodable records of one identifier carry one body. On a collision the
    reference writer keeps the first arrival, an arrival-order choice the
    report forbids (`report_first_wins_order`); the premise excludes it.
    `ident_collisionless` discharges it for the lane's encoding; the
    body-keyed store needs no premise (`store_delivery_order`). -/
def Collisionless (l : List Record) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, identN x.body < 64 → identN x.body = identN y.body → x.body = y.body

/-- Theorem G in the model: the lane's encoding meets the premise for every
    delivery, so no execution of the model collides. -/
theorem ident_collisionless (l : List Record) : Collisionless l :=
  fun _ _ _ _ lt e => ident_injective lt e

theorem insert_comm (s : View) (x y : Stance) (h : identN x.body = identN y.body → x = y) :
    insertP (insertP s x) y = insertP (insertP s y) x := by
  apply view_ext; intro j hj
  rw [insert_cell _ _ _ hj, insert_cell _ _ _ hj, insert_cell _ _ _ hj, insert_cell _ _ _ hj]
  by_cases e : identN x.body = identN y.body
  · rw [h e]
  · by_cases ex : identN x.body = j <;> by_cases ey : identN y.body = j <;>
      simp only [ex, ey, if_true, if_false]
    exact absurd (by omega) e

theorem deliver_comm (s : View) (x y : Record)
    (h : identN x.body < 64 → identN x.body = identN y.body → x.body = y.body) :
    deliverP (deliverP s x) y = deliverP (deliverP s y) x := by
  unfold deliverP verifyP
  split_ifs <;> try rfl
  all_goals
    simp only
    apply insert_comm
    intro e
    simp only at e
    rw [h (by omega) e]

/-- Deliveries are equal sets: any permutation of a collision-free delivery
    folds to one store, so to one closure, one head set and one effect. -/
theorem delivery_order {l l' : List Record} (p : l.Perm l') (h : Collisionless l) (s : View) :
    l.foldl deliverP s = l'.foldl deliverP s := by
  induction p generalizing s with
  | nil => rfl
  | cons x _ ih =>
    exact ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) _
  | swap x y t =>
    simp only [List.foldl_cons]
    rw [deliver_comm s y x (h y (by simp) x (by simp))]
  | trans p1 _ ih1 ih2 =>
    rw [ih1 h, ih2 (fun a ha b hb => h a (p1.mem_iff.mpr ha) b (p1.mem_iff.mpr hb))]

/-! ## Admission: the least rooted closure (§7.2)

A First endorsement is a root; a successor enters when its predecessor is
admitted, of the same party and proposal, and of the other operation. A legacy
body never enters. -/

def readyP (t : Table) (sl : U8) : Bool := decide (sl.val < 64) && cell t sl.val

def linksP (s : View) (t : Table) (x : Stance) (p : U8) : Bool :=
  readyP t p &&
    match cell s.slots p.val with
    | .Vacant => false
    | .Kept h => decide (h.body.party = x.body.party) && decide (h.body.proposal = x.body.proposal) &&
        !decide (h.body.operation = x.body.operation)

def admissibleP (s : View) (e : Entry) (k : Nat) (t : Table) : Bool :=
  match e with
  | .Vacant => false
  | .Kept x => decide (identN x.body = k) &&
      match x.body.context with
      | .Legacy => false
      | .First => decide (x.body.operation = .Endorse)
      | .Successor p => linksP s t x p

def roundP (s : View) (t : Table) : Table := tab (fun k => admissibleP s (cell s.slots k) k t)

def iterE (s : View) (t : Table) : Nat → Table
  | 0 => t
  | n + 1 => if roundP s t = t then t else iterE s (roundP s t) n

theorem ready_eq (t : Table) (sl : U8) : ready t sl = ok (readyP t sl) := by
  unfold ready readyP
  by_cases h : sl.val < 64
  · have hl : sl < 64#u8 := by rw [u8_lt, v64]; exact h
    simp [hl, h, lift, index_cast _ _ (lt64 sl h)]
  · have hl : ¬ sl < 64#u8 := by rw [u8_lt, v64]; exact h
    simp [hl, h]

theorem links_eq (s : View) (t : Table) (x : Stance) (p : U8) :
    links s t x p = ok (linksP s t x p) := by
  unfold links linksP
  rw [ready_eq, bind_tc_ok]
  cases readyP t p
  · rfl
  · simp only [if_true, Bool.true_and, lookup_eq, bind_tc_ok]
    cases cell s.slots p.val with
    | Vacant => rfl
    | Kept h =>
      simp only [same_operation_eq, bind_tc_ok]
      by_cases e1 : h.body.party = x.body.party <;> by_cases e2 : h.body.proposal = x.body.proposal <;>
        simp [e1, e2]

theorem admissible_eq (s : View) (e : Entry) (index : U8) (t : Table) :
    admissible s e index t = ok (admissibleP s e index.val t) := by
  cases e with
  | Vacant => rfl
  | Kept x =>
    obtain ⟨u, hu, uv⟩ := ident_eq x.body
    unfold admissible admissibleP
    dsimp only
    rw [hu, bind_tc_ok, ← uv]
    by_cases q : u = index
    · simp only [q, bne_self_eq_false, Bool.false_eq_true, if_false, decide_true, Bool.true_and]
      cases x.body.context with
      | Legacy => rfl
      | First => cases x.body.operation <;> rfl
      | Successor p => exact links_eq _ _ _ _
    · have qv : ¬ u.val = index.val := fun v => q ((u8_eq _ _).mpr v)
      have b : (u != index) = true := by simp [q]
      simp [b, qv]

theorem round_from_step (s : View) (t : Table) (i : U8) (out : Table) (h : i.val < 64) :
    round_from s t i out = (i + 1#u8) >>= fun j =>
      round_from s t j (tab (fun k => if k = i.val then admissibleP s (cell s.slots k) k t
        else cell out k)) := by
  rw [round_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, lookup_eq, admissible_eq,
    update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

theorem round_eq (s : View) (t : Table) : round s t = ok (roundP s t) := by
  have loop := map_loop (fun i out => round_from s t i out) id
    (fun k _ => admissibleP s (cell s.slots k) k t)
    (fun i out h => by rw [round_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [round_from_step _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold round roundP
  rw [loop]
  simp

theorem iterate_eq (s : View) : ∀ n (fuel : U8) (t : Table), fuel.val = n →
    iterate s t fuel = ok (iterE s t n) := by
  intro n
  induction n with
  | zero =>
    intro fuel t h
    have : fuel = 0#u8 := by rw [u8_eq, v0]; exact h
    rw [iterate, if_pos this]; rfl
  | succ n ih =>
    intro fuel t h
    have hn : ¬ fuel = 0#u8 := by rw [u8_eq, v0]; omega
    obtain ⟨j, hj, hv⟩ := u8_pred fuel (by omega)
    rw [iterate, if_neg hn]
    simp only [round_eq, same_table_eq, bind_tc_ok, iterE]
    by_cases e : roundP s t = t
    · simp [e]
    · simp only [e, decide_false, Bool.false_eq_true, if_false, hj, bind_tc_ok]
      exact ih j _ (by omega)

theorem iterE_iter (s : View) : ∀ n t, iterE s t n = (roundP s)^[n] t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    rw [iterE, Function.iterate_succ_apply]
    by_cases e : roundP s t = t
    · rw [if_pos e, e, Function.iterate_fixed e]
    · rw [if_neg e, ih]

/-- The admitted set: the closure as a function of the store alone. -/
def closureT (s : View) : Table := (roundP s)^[64] emptyTable

theorem closure_eq (s : View) : closure s = ok (closureT s) := by
  unfold closure closureT
  rw [repeat_false, iterate_eq s 64 64#u8 _ v64, iterE_iter]

/-! ## Heads and the effect (§7.3, §7.4)

A head is an admitted stance of the scope that no admitted stance names. In
linked mode a retracting head gives `Withdrawn`, else `Upheld`; a party with no
admitted linked stance is read by the legacy rule. No stamp is read. -/

def inScopeP (x : Stance) (pa pr : U8) : Bool :=
  decide (x.body.party = pa) && decide (x.body.proposal = pr)

def namesAtP (s : View) (t : Table) (sl : Nat) (k : Nat) : Bool :=
  cell t k &&
    match cell s.slots k with
    | .Vacant => false
    | .Kept x =>
      match x.body.context with
      | .Successor p => decide (p.val = sl)
      | _ => false

def namedP (s : View) (t : Table) (sl : Nat) : Bool := anyFrom 0 (namesAtP s t sl)

def headP (s : View) (t : Table) (pa pr : U8) (k : Nat) : Bool :=
  cell t k &&
    match cell s.slots k with
    | .Vacant => false
    | .Kept x => inScopeP x pa pr && !namedP s t k

def linkedAtP (s : View) (t : Table) (pa pr : U8) (k : Nat) : Bool :=
  cell t k &&
    match cell s.slots k with
    | .Vacant => false
    | .Kept x => inScopeP x pa pr

def withdrawnAtP (s : View) (t : Table) (pa pr : U8) (k : Nat) : Bool :=
  headP s t pa pr k &&
    match cell s.slots k with
    | .Vacant => false
    | .Kept x => retractP x.body.operation

def legacyAtP (s : View) (pa pr : U8) (o : Operation) (k : Nat) : Bool :=
  match cell s.slots k with
  | .Vacant => false
  | .Kept x => legacyP x.body.context && inScopeP x pa pr && decide (x.body.operation = o)

def linkedP (s : View) (t : Table) (pa pr : U8) : Bool := anyFrom 0 (linkedAtP s t pa pr)
def withdrawnP (s : View) (t : Table) (pa pr : U8) : Bool :=
  anyFrom 0 (withdrawnAtP s t pa pr)
def legacyFromP (s : View) (pa pr : U8) (o : Operation) : Bool :=
  anyFrom 0 (legacyAtP s pa pr o)

def effectT (s : View) (t : Table) (pa pr : U8) : Outcome :=
  if linkedP s t pa pr then
    if withdrawnP s t pa pr then .Withdrawn else .Upheld
  else
    if legacyFromP s pa pr .Endorse then
      if legacyFromP s pa pr .Retract then .Unsettled else .Upheld
    else if legacyFromP s pa pr .Retract then .Withdrawn else .Silent

def effectP (s : View) (pa pr : U8) : Outcome := effectT s (closureT s) pa pr

theorem in_scope_eq (x : Stance) (pa pr : U8) : in_scope x pa pr = ok (inScopeP x pa pr) := by
  unfold in_scope inScopeP
  by_cases e : x.body.party = pa <;> simp [e]

theorem names_at_eq (s : View) (t : Table) (sl i : U8) (h : i.val < 64) :
    names_at s t sl i = ok (namesAtP s t sl.val i.val) := by
  unfold names_at namesAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h), lookup_eq]
  cases cell t i.val
  · rfl
  · simp only [if_true, Bool.true_and]
    cases cell s.slots i.val with
    | Vacant => rfl
    | Kept x =>
      simp only
      cases x.body.context <;> simp [u8_eq]

theorem named_eq (s : View) (t : Table) (sl : U8) :
    named s t sl 0#u8 = ok (namedP s t sl.val) := by
  have loop := search_loop (named s t sl) (namesAtP s t sl.val) true
    (fun i h => by rw [named, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [named, if_neg (not_ge_64 i h)]
      simp only [names_at_eq _ _ _ _ h, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  unfold namedP
  cases anyFrom 0 _ <;> rfl

theorem head_at_eq (s : View) (t : Table) (pa pr i : U8) (h : i.val < 64) :
    head_at s t pa pr i = ok (headP s t pa pr i.val) := by
  unfold head_at headP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h), lookup_eq]
  cases cell t i.val
  · rfl
  · simp only [if_true, Bool.true_and]
    cases cell s.slots i.val with
    | Vacant => rfl
    | Kept x =>
      simp only [in_scope_eq, bind_tc_ok]
      cases inScopeP x pa pr <;> simp [named_eq]

theorem heads_from_step (s : View) (t : Table) (pa pr : U8) (i : U8) (out : Table)
    (h : i.val < 64) :
    heads_from s t pa pr i out = (i + 1#u8) >>= fun j =>
      heads_from s t pa pr j (tab (fun k => if k = i.val then headP s t pa pr k else cell out k)) := by
  rw [heads_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, head_at_eq _ _ _ _ i h,
    update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

/-- The heads are a function of the store alone. -/
theorem heads_eq (s : View) (pa pr : U8) :
    heads s pa pr = ok (tab (headP s (closureT s) pa pr)) := by
  have loop := map_loop (fun i out => heads_from s (closureT s) pa pr i out) id
    (fun k _ => headP s (closureT s) pa pr k)
    (fun i out h => by rw [heads_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [heads_from_step _ _ _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold heads
  rw [closure_eq, bind_tc_ok, loop]
  simp

theorem linked_at_eq (s : View) (t : Table) (pa pr i : U8) (h : i.val < 64) :
    linked_at s t pa pr i = ok (linkedAtP s t pa pr i.val) := by
  unfold linked_at linkedAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h), lookup_eq]
  cases cell t i.val
  · rfl
  · simp only [if_true, Bool.true_and]
    cases cell s.slots i.val with
    | Vacant => rfl
    | Kept x => exact in_scope_eq _ _ _

theorem linked_from_eq (s : View) (t : Table) (pa pr : U8) :
    linked_from s t pa pr 0#u8 = ok (linkedP s t pa pr) := by
  have loop := search_loop (linked_from s t pa pr) (linkedAtP s t pa pr) true
    (fun i h => by rw [linked_from, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [linked_from, if_neg (not_ge_64 i h)]
      simp only [linked_at_eq _ _ _ _ _ h, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  unfold linkedP
  cases anyFrom 0 _ <;> rfl

theorem withdrawn_at_eq (s : View) (t : Table) (pa pr i : U8) (h : i.val < 64) :
    withdrawn_at s t pa pr i = ok (withdrawnAtP s t pa pr i.val) := by
  unfold withdrawn_at withdrawnAtP
  simp only [head_at_eq _ _ _ _ _ h, bind_tc_ok, lookup_eq]
  cases headP s t pa pr i.val
  · rfl
  · simp only [if_true, Bool.true_and]
    cases cell s.slots i.val with
    | Vacant => rfl
    | Kept x => cases e : x.body.operation <;> simp [e, retractP]

theorem withdrawn_from_eq (s : View) (t : Table) (pa pr : U8) :
    withdrawn_from s t pa pr 0#u8 = ok (withdrawnP s t pa pr) := by
  have loop := search_loop (withdrawn_from s t pa pr) (withdrawnAtP s t pa pr) true
    (fun i h => by rw [withdrawn_from, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [withdrawn_from, if_neg (not_ge_64 i h)]
      simp only [withdrawn_at_eq _ _ _ _ _ h, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  unfold withdrawnP
  cases anyFrom 0 _ <;> rfl

theorem legacy_at_eq (s : View) (pa pr : U8) (o : Operation) (i : U8) :
    legacy_at s pa pr o i = ok (legacyAtP s pa pr o i.val) := by
  unfold legacy_at legacyAtP
  simp only [lookup_eq, bind_tc_ok]
  cases cell s.slots i.val with
  | Vacant => rfl
  | Kept x =>
    simp only [is_legacy_eq, bind_tc_ok]
    cases legacyP x.body.context
    · rfl
    · simp only [if_true, Bool.true_and, in_scope_eq, bind_tc_ok]
      cases inScopeP x pa pr <;> simp [same_operation_eq]

theorem legacy_from_eq (s : View) (pa pr : U8) (o : Operation) :
    legacy_from s pa pr o 0#u8 = ok (legacyFromP s pa pr o) := by
  have loop := search_loop (legacy_from s pa pr o) (legacyAtP s pa pr o) true
    (fun i h => by rw [legacy_from, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [legacy_from, if_neg (not_ge_64 i h)]
      simp only [legacy_at_eq, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  unfold legacyFromP
  cases anyFrom 0 _ <;> rfl

theorem effect_eq (s : View) (pa pr : U8) : effect s pa pr = ok (effectP s pa pr) := by
  unfold effect effectP effectT
  simp only [closure_eq, bind_tc_ok, linked_from_eq, withdrawn_from_eq, legacy_from_eq]
  cases linkedP s (closureT s) pa pr <;> cases withdrawnP s (closureT s) pa pr <;>
    cases legacyFromP s pa pr .Endorse <;> cases legacyFromP s pa pr .Retract <;> rfl

/-! ## The reference fold (`ἀναθεώρησις.rs`)

Per party, the verified record with the greatest (stamp, priority) pair over
the arrival log, the retraction winning ties; the first such record is kept.
It reads stamps, and exists only to exhibit the defect. -/

def countsP (e : Record) (pa pr : U8) : Bool :=
  decide (e.body.party = pa) && decide (e.body.proposal = pr) &&
    (match verifyP e with | .Ok _ => true | .Err _ => false)

def prio : Operation → Nat
  | .Endorse => 0
  | .Retract => 1

def laterP (a b : Record) : Bool :=
  if a.stamp = b.stamp then decide (prio b.body.operation < prio a.body.operation)
  else decide (b.stamp.val < a.stamp.val)

def replacesP (log : Log) (e : Record) (best : Nat) : Bool :=
  decide (16 ≤ best) || laterP e (cell log.events best)

def stepP (log : Log) (pa pr : U8) (k best : Nat) : Nat :=
  if countsP (cell log.events k) pa pr && replacesP log (cell log.events k) best then k else best

def lwwFromP (log : Log) (pa pr : U8) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | n + 1, k, best =>
    if log.used.val ≤ k then best else lwwFromP log pa pr n (k + 1) (stepP log pa pr k best)

def lwwP (log : Log) (pa pr : U8) : Outcome :=
  let b := lwwFromP log pa pr 16 0 255
  if 16 ≤ b then .Silent
  else
    match (cell log.events b).body.operation with
    | .Endorse => .Upheld
    | .Retract => .Withdrawn

theorem v16 : (16#u8).val = 16 := by simp

theorem later_eq (a b : Record) : later a b = ok (laterP a b) := by
  unfold later laterP
  by_cases e : a.stamp = b.stamp
  · simp only [e, bne_self_eq_false, Bool.false_eq_true, if_false, if_true]
    cases a.body.operation <;> cases b.body.operation <;> rfl
  · have b1 : (a.stamp != b.stamp) = true := by simp [e]
    simp [b1, e, GT.gt]

theorem counts_eq (e : Record) (pa pr : U8) : counts e pa pr = ok (countsP e pa pr) := by
  unfold counts countsP
  by_cases ep : e.body.party = pa <;> by_cases eq : e.body.proposal = pr <;>
    simp [ep, eq, verify_eq]
  all_goals (cases verifyP e <;> rfl)

theorem replaces_eq (log : Log) (e : Record) (best : U8) :
    replaces log e best = ok (replacesP log e best.val) := by
  unfold replaces replacesP
  by_cases bb : 16 ≤ best.val
  · rw [if_pos ((u8_ge _ _).mpr (by rw [v16]; exact bb))]; simp [bb]
  · have bl : best.val < (16#usize).val := by simpa using (by omega : best.val < 16)
    rw [if_neg (fun q => bb (by rw [← v16]; exact (u8_ge _ _).mp q))]
    simp [lift, index_cast _ _ bl, later_eq, bb]

theorem lww_from_eq (log : Log) (pa pr : U8) : ∀ n (i best : U8), i.val + n = 16 →
    ∃ r, lww_from log pa pr i best = ok r ∧ r.val = lwwFromP log pa pr n i.val best.val := by
  intro n
  induction n with
  | zero =>
    intro i best h
    exact ⟨best, by rw [lww_from, if_pos (by rw [u8_ge, v16]; omega)], rfl⟩
  | succ n ih =>
    intro i best h
    have hi : i.val < 16 := by omega
    have n16 : ¬ i >= 16#u8 := by rw [u8_ge, v16]; omega
    rw [lww_from, if_neg n16]
    by_cases u : log.used.val ≤ i.val
    · refine ⟨best, by rw [if_pos ((u8_ge _ _).mpr u)], ?_⟩
      simp [lwwFromP, u]
    · have nu : ¬ i >= log.used := fun q => u ((u8_ge _ _).mp q)
      obtain ⟨j, hj, hv⟩ := u8_succ i (by omega)
      rw [if_neg nu]
      simp only [lift, bind_tc_ok, index_cast _ _ (show i.val < (16#usize).val by simpa using hi),
        counts_eq, replaces_eq]
      have pick : ∃ next : U8, next.val = stepP log pa pr i.val best.val ∧
          (if countsP (cell log.events i.val) pa pr then
            (if replacesP log (cell log.events i.val) best.val then ok i else ok best)
          else ok best : Result U8) = ok next := by
        unfold stepP
        cases countsP (cell log.events i.val) pa pr <;>
          cases replacesP log (cell log.events i.val) best.val <;> simp
      obtain ⟨next, nv, e⟩ := pick
      obtain ⟨r, hr, rv⟩ := ih j next (by omega)
      refine ⟨r, ?_, ?_⟩
      · cases c : countsP (cell log.events i.val) pa pr <;>
          cases d : replacesP log (cell log.events i.val) best.val <;>
          simp only [c, d, if_true, if_false, Bool.false_eq_true] at e ⊢ <;>
          simp only [Result.ok.injEq] at e <;> subst e <;> simpa [hj] using hr
      · simp only [lwwFromP, u, if_false, rv, hv, nv]

theorem lww_eq (log : Log) (pa pr : U8) : lww log pa pr = ok (lwwP log pa pr) := by
  obtain ⟨r, hr, rv⟩ := lww_from_eq log pa pr 16 0#u8 255#u8 (by rw [v0])
  unfold lww lwwP
  rw [hr, bind_tc_ok]
  simp only [v0, show (255#u8).val = 255 from rfl] at rv
  by_cases b : 16 ≤ r.val
  · rw [if_pos ((u8_ge _ _).mpr (by rw [v16]; exact b))]; simp [← rv, b]
  · have bl : r.val < (16#usize).val := by simpa using (by omega : r.val < 16)
    rw [if_neg (fun q => b (by rw [← v16]; exact (u8_ge _ _).mp q))]
    simp only [lift, bind_tc_ok, index_cast _ _ bl, ← rv, b, if_false]
    cases (cell log.events r.val).body.operation <;> rfl

/-! ## Monotonicity and the fixed point -/

/-- `a` is contained in `b`: every held slot of `a` is the same in `b`. -/
def Sub (a b : View) : Prop :=
  ∀ k < 64, cell a.slots k = .Vacant ∨ cell a.slots k = cell b.slots k

theorem links_mono {a b : View} (hs : Sub a b) {t t' : Table} (h : Le t t') (x : Stance)
    (p : U8) (c : linksP a t x p = true) : linksP b t' x p = true := by
  simp only [linksP, readyP, Bool.and_eq_true, decide_eq_true_eq] at c ⊢
  obtain ⟨⟨hp, ht⟩, m⟩ := c
  refine ⟨⟨hp, h _ hp ht⟩, ?_⟩
  rcases hs _ hp with e | e
  · rw [e] at m; cases m
  · rw [← e]; exact m

theorem admissible_mono {a b : View} (hs : Sub a b) {t t' : Table} (h : Le t t') (e : Entry)
    (k : Nat) (c : admissibleP a e k t = true) : admissibleP b e k t' = true := by
  cases e with
  | Vacant => cases c
  | Kept x =>
    simp only [admissibleP, Bool.and_eq_true] at c ⊢
    refine ⟨c.1, ?_⟩
    have c2 := c.2
    cases hc : x.body.context with
    | Legacy => rw [hc] at c2; cases c2
    | First => rw [hc] at c2; exact c2
    | Successor p => rw [hc] at c2; exact links_mono hs h x p c2

theorem round_mono {a b : View} (hs : Sub a b) {t t' : Table} (h : Le t t') :
    Le (roundP a t) (roundP b t') := by
  intro k hk c
  simp only [roundP, cell_tab _ hk] at c ⊢
  rcases hs k hk with e | e
  · rw [e] at c; cases c
  · rw [← e]; exact admissible_mono hs h _ _ c

theorem sub_refl (a : View) : Sub a a := fun _ _ => Or.inr rfl

theorem round_monotone (s : View) : Monotone (roundP s) :=
  fun _ _ h => round_mono (sub_refl s) h

/-- A larger store admits a larger set (P2). -/
theorem closure_monotone {a b : View} (hs : Sub a b) : Le (closureT a) (closureT b) :=
  iter_monotone _ _ (fun _ _ h => round_mono hs h) 64

/-- The closure is a fixed point of one round: a record is valid exactly when
    its own admission test holds against the valid records. -/
theorem closure_fixpoint (s : View) : roundP s (closureT s) = closureT s :=
  iter_fixpoint _ (round_monotone s)

/-! ## The admission rule, read back -/

/-- The rounds of admission; the closure is the 64th. -/
def I (s : View) (n : Nat) : Table := (roundP s)^[n] emptyTable

theorem valid_at (s : View) (k : Nat) (hk : k < 64) :
    cell (closureT s) k = admissibleP s (cell s.slots k) k (closureT s) := by
  have e := congrArg (fun u => cell u k) (closure_fixpoint s)
  simp only [roundP, cell_tab _ hk] at e
  exact e.symm

/-- What admission at a table asserts: a root, or a linked successor of an
    admitted predecessor of the same party and proposal and the other operation. -/
theorem adm_cases {s : View} {t : Table} {k : Nat}
    (h : admissibleP s (cell s.slots k) k t = true) :
    ∃ x, cell s.slots k = .Kept x ∧ identN x.body = k ∧
      ((x.body.context = .First ∧ x.body.operation = .Endorse) ∨
        ∃ p e, x.body.context = .Successor p ∧ p.val < 64 ∧ cell t p.val = true ∧
          cell s.slots p.val = .Kept e ∧ e.body.party = x.body.party ∧
          e.body.proposal = x.body.proposal ∧ e.body.operation ≠ x.body.operation) := by
  cases hk : cell s.slots k with
  | Vacant => rw [hk] at h; cases h
  | Kept x =>
    rw [hk] at h
    simp only [admissibleP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs, hc⟩ := h
    refine ⟨x, rfl, hs, ?_⟩
    cases c : x.body.context with
    | Legacy => rw [c] at hc; cases hc
    | First => rw [c] at hc; exact Or.inl ⟨rfl, by simpa using hc⟩
    | Successor p =>
      rw [c] at hc
      simp only [linksP, readyP, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hp, ht⟩, hm⟩ := hc
      cases e2 : cell s.slots p.val with
      | Vacant => rw [e2] at hm; cases hm
      | Kept e =>
        rw [e2] at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hm
        exact Or.inr ⟨p, e, rfl, hp, ht, e2, hm.1.1, hm.1.2, hm.2⟩

theorem admitted_cases {s : View} {k : Nat} (hk : k < 64) (h : cell (closureT s) k = true) :
    ∃ x, cell s.slots k = .Kept x ∧ identN x.body = k ∧
      ((x.body.context = .First ∧ x.body.operation = .Endorse) ∨
        ∃ p e, x.body.context = .Successor p ∧ p.val < 64 ∧ cell (closureT s) p.val = true ∧
          cell s.slots p.val = .Kept e ∧ e.body.party = x.body.party ∧
          e.body.proposal = x.body.proposal ∧ e.body.operation ≠ x.body.operation) := by
  rw [valid_at s k hk] at h
  exact adm_cases h

theorem names_cases {s : View} {t : Table} {k j : Nat} (h : namesAtP s t k j = true) :
    cell t j = true ∧ ∃ y p, cell s.slots j = .Kept y ∧ y.body.context = .Successor p ∧ p.val = k := by
  simp only [namesAtP, Bool.and_eq_true] at h
  obtain ⟨ht, m⟩ := h
  refine ⟨ht, ?_⟩
  cases e : cell s.slots j with
  | Vacant => rw [e] at m; cases m
  | Kept y =>
    rw [e] at m
    simp only at m
    cases c : y.body.context with
    | Successor p => rw [c] at m; exact ⟨y, p, rfl, c, by simpa using m⟩
    | Legacy => rw [c] at m; cases m
    | First => rw [c] at m; cases m

/-- P5: an admitted retraction names, as predecessor and target, an admitted
    endorsement of the same party and proposal. -/
theorem retraction_binds_target (s : View) {t : Table} (ht : closure s = ok t) (k : Nat)
    (hk : k < 64) (adm : cell t k = true) (x : Stance) (hx : cell s.slots k = .Kept x)
    (r : x.body.operation = .Retract) :
    ∃ p e, x.body.context = .Successor p ∧ p.val < 64 ∧ cell t p.val = true ∧
      cell s.slots p.val = .Kept e ∧ e.body.operation = .Endorse ∧
      e.body.party = x.body.party ∧ e.body.proposal = x.body.proposal := by
  rw [closure_eq, Result.ok.injEq] at ht
  subst ht
  obtain ⟨y, hy, _, c⟩ := admitted_cases hk adm
  rw [hx] at hy; cases hy
  rcases c with ⟨_, o⟩ | ⟨p, e, hc, hp, ha, he, pa, pr, op⟩
  · rw [r] at o; cases o
  · refine ⟨p, e, hc, hp, ha, he, ?_, pa, pr⟩
    rw [r] at op
    cases q : e.body.operation
    · rfl
    · exact absurd q op

theorem body_ext {a b : Body} (h1 : a.party = b.party) (h2 : a.proposal = b.proposal)
    (h3 : a.operation = b.operation) (h4 : a.context = b.context) : a = b := by
  cases a; cases b; simp_all

theorem other_op {a b c : Operation} (h1 : a ≠ c) (h2 : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem ident_index {i j : Nat} {x y : Stance} (hx : identN x.body = i)
    (hy : identN y.body = j) (e : x.body = y.body) : i = j := by
  rw [← hx, ← hy, e]

/-- Theorem B: an admitted stance has at most one admitted successor. The
    grammar fixes the successor's body, and the identifier is a function of the
    body; no signer is trusted to sign once. -/
theorem one_successor (s : View) {k j1 j2 : Nat} (h1 : j1 < 64) (h2 : j2 < 64)
    (n1 : namesAtP s (closureT s) k j1 = true) (n2 : namesAtP s (closureT s) k j2 = true) :
    j1 = j2 := by
  obtain ⟨a1, y1, p1, e1, c1, v1⟩ := names_cases n1
  obtain ⟨a2, y2, p2, e2, c2, v2⟩ := names_cases n2
  obtain ⟨x1, f1, s1, r1⟩ := admitted_cases h1 a1
  obtain ⟨x2, f2, s2, r2⟩ := admitted_cases h2 a2
  rw [e1] at f1; cases f1
  rw [e2] at f2; cases f2
  rcases r1 with ⟨c, _⟩ | ⟨q1, g1, d1, _, _, g1e, pa1, pr1, op1⟩
  · rw [c1] at c; cases c
  rcases r2 with ⟨c, _⟩ | ⟨q2, g2, d2, _, _, g2e, pa2, pr2, op2⟩
  · rw [c2] at c; cases c
  rw [c1] at d1; cases d1
  rw [c2] at d2; cases d2
  have pq : p1 = p2 := (u8_eq _ _).mpr (by omega)
  subst pq
  rw [g1e] at g2e; cases g2e
  have hb : y1.body = y2.body :=
    body_ext (by rw [← pa1, pa2]) (by rw [← pr1, pr2]) (other_op (Ne.symm op1) (Ne.symm op2))
      (by rw [c1, c2])
  exact ident_index s1 s2 hb

/-! ## One chain per party (§7.3)

From one root per party and one successor per stance, a party's admitted
linked stances form a chain under the naming relation, so a party in linked
mode has exactly one head. Existence walks successors through strictly later
rounds; uniqueness is comparability, by induction on the round. -/

theorem I_succ (s : View) (n : Nat) : I s (n + 1) = roundP s (I s n) :=
  Function.iterate_succ_apply' _ _ _

theorem I_zero (s : View) (k : Nat) (hk : k < 64) : cell (I s 0) k = false := by
  simp [I, emptyTable, cell_tab _ hk]

theorem round_at {s : View} {n k : Nat} (hk : k < 64) (h : cell (I s (n + 1)) k = true) :
    admissibleP s (cell s.slots k) k (I s n) = true := by
  rw [I_succ] at h; simpa [roundP, cell_tab _ hk] using h

theorem iter_le_closure (s : View) : ∀ n, Le (I s n) (closureT s) := by
  intro n
  induction n with
  | zero => exact le_empty _
  | succ n ih => rw [I_succ, ← closure_fixpoint]; exact round_mono (sub_refl s) ih

theorem iter_le (s : View) {m n : Nat} (h : m ≤ n) : Le (I s m) (I s n) :=
  chain_le _ (round_monotone s) h

/-- The admitted stance at `k` lies in the scope. -/
def InScope (s : View) (pa pr : U8) (k : Nat) : Prop :=
  ∃ x, cell s.slots k = .Kept x ∧ inScopeP x pa pr = true

theorem scope_of_names {s : View} {pa pr : U8} {k j : Nat} (hj : j < 64)
    (n : namesAtP s (closureT s) k j = true) (sk : InScope s pa pr k) : InScope s pa pr j := by
  obtain ⟨a, y, p, e, c, v⟩ := names_cases n
  obtain ⟨x, f, _, r⟩ := admitted_cases hj a
  rw [e] at f; cases f
  rcases r with ⟨c', _⟩ | ⟨q, g, d, _, _, ge, pa', pr', _⟩
  · rw [c] at c'; cases c'
  rw [c] at d; cases d
  obtain ⟨z, hz, iz⟩ := sk
  rw [v, hz] at ge; cases ge
  refine ⟨y, e, ?_⟩
  simp only [inScopeP, Bool.and_eq_true, decide_eq_true_eq] at iz ⊢
  exact ⟨by rw [← pa', iz.1], by rw [← pr', iz.2]⟩

theorem head_of_unnamed {s : View} {t : Table} {pa pr : U8} {k : Nat} (hk : cell t k = true)
    (sk : InScope s pa pr k) (u : namedP s t k = false) : headP s t pa pr k = true := by
  obtain ⟨x, hx, ix⟩ := sk
  simp [headP, hk, hx, ix, u]

theorem walk (s : View) (pa pr : U8) : ∀ m n, n + m = 64 → ∀ k < 64,
    cell (closureT s) k = true → cell (I s n) k = false → InScope s pa pr k →
    ∃ h < 64, headP s (closureT s) pa pr h = true := by
  intro m
  induction m with
  | zero =>
    intro n hn k _ a f _
    rw [show n = 64 by omega] at f
    rw [show I s 64 = closureT s from rfl, a] at f; cases f
  | succ m ih =>
    intro n hn k hk a f sk
    cases u : namedP s (closureT s) k
    · exact ⟨k, hk, head_of_unnamed a sk u⟩
    · obtain ⟨j, _, hj, nj⟩ := anyFrom_true.mp u
      have aj := (names_cases nj).1
      refine ih (n + 1) (by omega) j hj aj ?_ (scope_of_names hj nj sk)
      cases g : cell (I s (n + 1)) j
      · rfl
      · obtain ⟨y, e, _, r⟩ := adm_cases (round_at hj g)
        obtain ⟨_, y', p, e', c, v⟩ := names_cases nj
        rw [e] at e'; cases e'
        rcases r with ⟨c', _⟩ | ⟨q, _, d, _, hq, _, _, _, _⟩
        · rw [c] at c'; cases c'
        rw [c] at d; cases d
        rw [v, f] at hq; cases hq

/-- `Anc s a b`: `b` is reached from `a` by admitted naming steps. -/
inductive Anc (s : View) : Nat → Nat → Prop
  | refl (k : Nat) : Anc s k k
  | step {a b c : Nat} : Anc s a b → c < 64 → namesAtP s (closureT s) b c = true → Anc s a c

theorem succ_split {s : View} {a b : Nat} (h : Anc s a b) :
    b = a ∨ ∃ c < 64, namesAtP s (closureT s) a c = true ∧ Anc s c b := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hc n ih =>
    rcases ih with rfl | ⟨d, hd, nd, ad⟩
    · exact Or.inr ⟨_, hc, n, .refl _⟩
    · exact Or.inr ⟨d, hd, nd, .step ad hc n⟩

theorem anc_first {s : View} {a b : Nat} {x : Stance} (h : Anc s a b)
    (hx : cell s.slots b = .Kept x) (f : x.body.context = .First) : a = b := by
  cases h with
  | refl => rfl
  | step _ _ n =>
    obtain ⟨_, y, p, e, c, _⟩ := names_cases n
    rw [hx] at e; cases e
    rw [f] at c; cases c

theorem root_round (s : View) {k : Nat} (hk : k < 64) {x : Stance}
    (hx : cell s.slots k = .Kept x) (hs : identN x.body = k) (f : x.body.context = .First)
    (o : x.body.operation = .Endorse) : cell (I s 1) k = true := by
  rw [I_succ]
  simp [roundP, cell_tab _ hk, hx, admissibleP, hs, f, o]

/-- Two successors, ordered at their predecessors, are ordered. -/
theorem succ_order (s : View) {a b a' b' : Nat} (ha : a < 64) (hb : b < 64)
    (h : Anc s a' b') (na : namesAtP s (closureT s) a' a = true)
    (nb : namesAtP s (closureT s) b' b = true) : Anc s a b ∨ Anc s b a := by
  rcases succ_split h with rfl | ⟨c, hc, nc, ac⟩
  · exact Or.inl (by rw [one_successor s ha hb na nb]; exact .refl _)
  · rw [one_successor s hc ha nc na] at ac
    exact Or.inl (.step ac hb nb)

theorem compare (s : View) (pa pr : U8) : ∀ n a b, a < 64 → b < 64 →
    cell (I s n) a = true → cell (I s n) b = true → InScope s pa pr a → InScope s pa pr b →
    Anc s a b ∨ Anc s b a := by
  intro n
  induction n with
  | zero => intro a b ha _ ia _ _ _; rw [I_zero s a ha] at ia; cases ia
  | succ n ih =>
    intro a b ha hb ia ib sa sb
    obtain ⟨x, ex, xs, rx⟩ := adm_cases (round_at ha ia)
    obtain ⟨y, ey, ys, ry⟩ := adm_cases (round_at hb ib)
    have ta := iter_le_closure s (n + 1) a ha ia
    have tb := iter_le_closure s (n + 1) b hb ib
    -- a successor names its predecessor in the closure
    have namer : ∀ {k : Nat} {z : Stance} {p : U8}, k < 64 → cell (closureT s) k = true →
        cell s.slots k = .Kept z → z.body.context = .Successor p →
        namesAtP s (closureT s) p.val k = true := by
      intro k z p _ hk hz hc
      simp [namesAtP, hk, hz, hc]
    have scope_pred : ∀ {k : Nat} {z e : Stance} {p : U8}, InScope s pa pr k →
        cell s.slots k = .Kept z → cell s.slots p.val = .Kept e → e.body.party = z.body.party →
        e.body.proposal = z.body.proposal → InScope s pa pr p.val := by
      intro k z e p sk hz he e1 e2
      obtain ⟨w, hw, iw⟩ := sk
      rw [hz] at hw; cases hw
      refine ⟨e, he, ?_⟩
      simp only [inScopeP, Bool.and_eq_true, decide_eq_true_eq] at iw ⊢
      exact ⟨by rw [e1, iw.1], by rw [e2, iw.2]⟩
    -- a root against a successor: the root is already admitted at round `n`
    have root_vs : ∀ {r k : Nat} {z w : Stance} {p : U8} {e : Stance}, r < 64 → k < 64 →
        cell s.slots r = .Kept z → identN z.body = r → z.body.context = .First →
        z.body.operation = .Endorse → InScope s pa pr r → InScope s pa pr k →
        cell (closureT s) k = true → cell s.slots k = .Kept w → w.body.context = .Successor p →
        p.val < 64 → cell (I s n) p.val = true → cell s.slots p.val = .Kept e →
        e.body.party = w.body.party → e.body.proposal = w.body.proposal → Anc s r k := by
      intro r k z w p e hr hk hz zs zc zo sr sk tk hw wc hp ip he e1 e2
      have n1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | q
        · rw [I_zero s _ hp] at ip; cases ip
        · exact q
      have ir : cell (I s n) r = true := iter_le s n1 r hr (root_round s hr hz zs zc zo)
      have nk := namer hk tk hw wc
      rcases ih r p.val hr hp ir ip sr (scope_pred sk hw he e1 e2) with q | q
      · exact .step q hk nk
      · rw [anc_first q hz zc] at nk; exact .step (.refl _) hk nk
    rcases rx with ⟨xc, xo⟩ | ⟨p, e, xc, hp, ip, he, e1, e2, _⟩ <;>
      rcases ry with ⟨yc, yo⟩ | ⟨q, f, yc, hq, iq, hf, f1, f2, _⟩
    · left
      obtain ⟨z, hz, iz⟩ := sa
      obtain ⟨w, hw, iw⟩ := sb
      rw [ex] at hz; cases hz
      rw [ey] at hw; cases hw
      simp only [inScopeP, Bool.and_eq_true, decide_eq_true_eq] at iz iw
      have hb' : x.body = y.body :=
        body_ext (by rw [iz.1, iw.1]) (by rw [iz.2, iw.2]) (by rw [xo, yo]) (by rw [xc, yc])
      rw [ident_index xs ys hb']
      exact .refl _
    · exact Or.inl (root_vs ha hb ex xs xc xo sa sb tb ey yc hq iq hf f1 f2)
    · exact Or.inr (root_vs hb ha ey ys yc yo sb sa ta ex xc hp ip he e1 e2)
    · rcases ih p.val q.val hp hq ip iq (scope_pred sa ex he e1 e2) (scope_pred sb ey hf f1 f2)
        with c | c
      · exact succ_order s ha hb c (namer ha ta ex xc) (namer hb tb ey yc)
      · exact (succ_order s hb ha c (namer hb tb ey yc) (namer ha ta ex xc)).symm

theorem head_parts {s : View} {t : Table} {pa pr : U8} {k : Nat}
    (h : headP s t pa pr k = true) : cell t k = true ∧ InScope s pa pr k ∧ namedP s t k = false := by
  simp only [headP, Bool.and_eq_true] at h
  obtain ⟨hk, m⟩ := h
  cases e : cell s.slots k with
  | Vacant => rw [e] at m; cases m
  | Kept x =>
    rw [e] at m
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at m
    exact ⟨hk, ⟨x, e, m.1⟩, m.2⟩

theorem named_of {s : View} {t : Table} {k c : Nat} (hc : c < 64)
    (n : namesAtP s t k c = true) : namedP s t k = true :=
  anyFrom_true.mpr ⟨c, Nat.zero_le _, hc, n⟩

theorem head_unique (s : View) (pa pr : U8) {h h' : Nat} (hh : h < 64)
    (hh' : h' < 64) (a : headP s (closureT s) pa pr h = true)
    (b : headP s (closureT s) pa pr h' = true) : h' = h := by
  obtain ⟨ta, sa, ua⟩ := head_parts a
  obtain ⟨tb, sb, ub⟩ := head_parts b
  rcases compare s pa pr 64 h h' hh hh' ta tb sa sb with c | c
  · rcases succ_split c with e | ⟨d, hd, nd, _⟩
    · exact e
    · rw [named_of hd nd] at ua; cases ua
  · rcases succ_split c with e | ⟨d, hd, nd, _⟩
    · exact e.symm
    · rw [named_of hd nd] at ub; cases ub

/-- Theorem D: a party in linked mode has exactly one head (one root, one
    successor per stance). -/
theorem one_head (s : View) (pa pr : U8) {t H : Table}
    (ht : closure s = ok t) (hh : heads s pa pr = ok H) (k : Nat) (hk : k < 64)
    (adm : cell t k = true) (sk : InScope s pa pr k) :
    ∃ h < 64, cell H h = true ∧ ∀ h' < 64, cell H h' = true → h' = h := by
  rw [closure_eq, Result.ok.injEq] at ht
  subst ht
  rw [heads_eq, Result.ok.injEq] at hh
  subst hh
  obtain ⟨h, hl, hd⟩ := walk s pa pr 64 0 rfl k hk adm (I_zero s k hk) sk
  refine ⟨h, hl, by rw [cell_tab _ hl]; exact hd, ?_⟩
  intro h' hl' c
  rw [cell_tab _ hl'] at c
  exact head_unique s pa pr hl hl' hd c

def outcomeOf : Operation → Outcome
  | .Endorse => .Upheld
  | .Retract => .Withdrawn

/-- In linked mode the effect is the head's operation. -/
theorem effect_follows_head (s : View) (pa pr : U8) {k : Nat} (hk : k < 64)
    (hh : headP s (closureT s) pa pr k = true) {x : Stance} (hx : cell s.slots k = .Kept x) :
    effect s pa pr = ok (outcomeOf x.body.operation) := by
  rw [effect_eq, Result.ok.injEq]
  obtain ⟨tk, ⟨z, hz, iz⟩, _⟩ := head_parts hh
  rw [hx] at hz; cases hz
  have lk : linkedP s (closureT s) pa pr = true :=
    anyFrom_true.mpr ⟨k, Nat.zero_le _, hk, by simp [linkedAtP, tk, hx, iz]⟩
  have wd : withdrawnP s (closureT s) pa pr = retractP x.body.operation := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro w
      obtain ⟨j, _, hj, wj⟩ := anyFrom_true.mp w
      simp only [withdrawnAtP, Bool.and_eq_true] at wj
      rw [head_unique s pa pr hk hj hh wj.1, hx] at wj
      exact wj.2
    · intro r
      exact anyFrom_true.mpr ⟨k, Nat.zero_le _, hk, by simp [withdrawnAtP, hh, hx, r]⟩
  unfold effectP effectT
  rw [lk, wd]
  cases x.body.operation <;> rfl

/-! ## Replay, retirement, pending (P4, §9.4) -/

theorem verify_ok {r : Record} {x : Stance} (h : verifyP r = .Ok x) : x = ⟨r.body⟩ := by
  unfold verifyP at h
  split_ifs at h
  all_goals simp_all

theorem deliver_cell (s : View) (r : Record) (j : Nat) (hj : j < 64) :
    cell (deliverP s r).slots j = cell s.slots j ∨
      (cell s.slots j = .Vacant ∧ identN r.body = j ∧
        cell (deliverP s r).slots j = .Kept ⟨r.body⟩) := by
  unfold deliverP
  cases v : verifyP r with
  | Err _ => exact Or.inl rfl
  | Ok x =>
    simp only
    rw [verify_ok v, insert_cell _ _ _ hj]
    by_cases e : identN r.body = j
    · rw [if_pos e]
      cases c : cell s.slots j with
      | Vacant => exact Or.inr ⟨rfl, e, rfl⟩
      | Kept y => exact Or.inl rfl
    · simp [e]

theorem deliver_extends (s : View) (r : Record) : Sub s (deliverP s r) := by
  intro k hk
  rcases deliver_cell s r k hk with e | ⟨e, _⟩
  · exact Or.inr e.symm
  · exact Or.inl e

/-- P1, P4 A, Theorem E: a delivery whose identifier is held changes nothing;
    a replay of a held body, with any stamp and any witness, is one such. -/
theorem replay_noop (s : View) (r : Record) (x : Stance)
    (held : cell s.slots (identN r.body) = .Kept x) :
    deliverP s r = s ∧ ∀ pa pr, effect (deliverP s r) pa pr = effect s pa pr ∧
      heads (deliverP s r) pa pr = heads s pa pr := by
  have e : deliverP s r = s := by
    apply view_ext; intro j hj
    rcases deliver_cell s r j hj with c | ⟨c, v, _⟩
    · exact c
    · rw [← v, held] at c; cases c
  exact ⟨e, fun _ _ => ⟨by rw [e], by rw [e]⟩⟩

/-- P4 B, permanent retirement: once an admitted stance is named by an
    admitted successor, it is a head of no store containing the same records. -/
theorem retired_never_head (s s' : View) (grow : Sub s s') (pa pr : U8) {k j : Nat}
    (hj : j < 64) (n : namesAtP s (closureT s) k j = true) {H : Table}
    (hh : heads s' pa pr = ok H) (hk : k < 64) : cell H k = false := by
  rw [heads_eq, Result.ok.injEq] at hh
  subst hh
  rw [cell_tab _ hk]
  obtain ⟨a, y, p, e, c, v⟩ := names_cases n
  have e' : cell s'.slots j = .Kept y := by
    rcases grow j hj with q | q
    · rw [e] at q; cases q
    · rw [← q, e]
  have n' : namesAtP s' (closureT s') k j = true := by
    simp [namesAtP, closure_monotone grow j hj a, e', c, v]
  cases hd : headP s' (closureT s') pa pr k
  · rfl
  · obtain ⟨_, _, u⟩ := head_parts hd
    rw [named_of hj n'] at u; cases u

/-- §9.4: a successor whose predecessor is absent is held and pending; once
    an admitted predecessor of the same party and proposal and the other
    operation is present it is admitted, and as head it gives the effect. -/
theorem pending_then_valid (s : View) (r : Record) (k : Nat) (hk : k < 64) (a : Stance)
    (ha : cell s.slots k = .Kept a) (hs : identN a.body = k) (p : U8)
    (hc : a.body.context = .Successor p) (hp : p.val < 64) (absent : cell s.slots p.val = .Vacant)
    (e : Stance) (he : cell (deliverP s r).slots p.val = .Kept e)
    (adm : cell (closureT (deliverP s r)) p.val = true) (e1 : e.body.party = a.body.party)
    (e2 : e.body.proposal = a.body.proposal) (e3 : e.body.operation ≠ a.body.operation) :
    cell (closureT s) k = false ∧ cell (deliverP s r).slots k = .Kept a ∧
      cell (closureT (deliverP s r)) k = true ∧
      (namedP (deliverP s r) (closureT (deliverP s r)) k = false →
        effect (deliverP s r) a.body.party a.body.proposal = ok (outcomeOf a.body.operation)) := by
  have kept : cell (deliverP s r).slots k = .Kept a := by
    rcases deliver_extends s r k hk with q | q
    · rw [ha] at q; cases q
    · rw [← q, ha]
  have now : cell (closureT (deliverP s r)) k = true := by
    rw [valid_at _ k hk, kept]
    simp [admissibleP, hs, hc, linksP, readyP, hp, adm, he, e1, e2, e3]
  refine ⟨?_, kept, now, ?_⟩
  · cases q : cell (closureT s) k
    · rfl
    · obtain ⟨x, hx, _, c⟩ := admitted_cases hk q
      rw [ha] at hx; cases hx
      rcases c with ⟨c', _⟩ | ⟨p', _, c', _, _, hp', _⟩
      · rw [hc] at c'; cases c'
      · rw [hc] at c'; cases c'
        rw [absent] at hp'; cases hp'
  · intro u
    have sk : InScope (deliverP s r) a.body.party a.body.proposal k :=
      ⟨a, kept, by simp [inScopeP]⟩
    exact effect_follows_head _ _ _ hk (head_of_unnamed now sk u) kept

/-! ## Order, stamps, legacy (P3, P8) -/

/-- P3: delivery order changes neither the heads nor the effect. -/
theorem heads_delivery_order {l l' : List Record} (p : l.Perm l') (h : Collisionless l)
    (s : View) (pa pr : U8) :
    heads (l.foldl deliverP s) pa pr = heads (l'.foldl deliverP s) pa pr ∧
      effect (l.foldl deliverP s) pa pr = effect (l'.foldl deliverP s) pa pr := by
  rw [delivery_order p h s]; exact ⟨rfl, rfl⟩

/-- Records equal but for their stamps and witnesses. -/
def SameButStamp (x y : Record) : Prop := x.body = y.body ∧ x.valid = y.valid

theorem deliver_stamp (s : View) {x y : Record} (h : SameButStamp x y) :
    deliverP s x = deliverP s y := by
  obtain ⟨b, v⟩ := h
  have : verifyP x = verifyP y := by unfold verifyP; rw [b, v]
  unfold deliverP; rw [this]

/-- The fold reads no stamp and no witness (the analogue of
    `stamps_profile_only`): two deliveries equal up to stamps and witnesses
    give one store, one head set, one effect. -/
theorem stamps_irrelevant {l l' : List Record} (h : List.Forall₂ SameButStamp l l')
    (s : View) (pa pr : U8) :
    l.foldl deliverP s = l'.foldl deliverP s ∧
      heads (l.foldl deliverP s) pa pr = heads (l'.foldl deliverP s) pa pr ∧
      effect (l.foldl deliverP s) pa pr = effect (l'.foldl deliverP s) pa pr := by
  suffices e : l.foldl deliverP s = l'.foldl deliverP s by rw [e]; exact ⟨rfl, rfl, rfl⟩
  induction h generalizing s with
  | nil => rfl
  | cons hxy _ ih => simp only [List.foldl_cons]; rw [deliver_stamp s hxy]; exact ih _

theorem anyFrom_congr {p q : Nat → Bool} (h : ∀ k < 64, p k = q k) : anyFrom 0 p = anyFrom 0 q := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyFrom_true]
  constructor
  · rintro ⟨k, a, b, c⟩; exact ⟨k, a, b, by rw [← h k b]; exact c⟩
  · rintro ⟨k, a, b, c⟩; exact ⟨k, a, b, by rw [h k b]; exact c⟩

/-- Everything admitted at `t` is a held linked stance. -/
def Linked (s : View) (t : Table) : Prop :=
  ∀ k < 64, cell t k = true → ∃ x, cell s.slots k = .Kept x ∧ legacyP x.body.context = false

theorem iter_linked (s : View) : ∀ n, Linked s (I s n) := by
  intro n
  cases n with
  | zero => intro k hk c; rw [I_zero s k hk] at c; cases c
  | succ n =>
    intro k hk c
    obtain ⟨x, hx, _, r⟩ := adm_cases (round_at hk c)
    refine ⟨x, hx, ?_⟩
    rcases r with ⟨c', _⟩ | ⟨p, _, c', _⟩ <;> rw [c'] <;> rfl

theorem legacy_cell {s : View} {r : Record} (lg : r.body.context = .Legacy) (j : Nat)
    (hj : j < 64) : cell (deliverP s r).slots j = cell s.slots j ∨
      (cell s.slots j = .Vacant ∧ ∃ x, cell (deliverP s r).slots j = .Kept x ∧
        legacyP x.body.context = true) := by
  rcases deliver_cell s r j hj with e | ⟨e, _, k⟩
  · exact Or.inl e
  · exact Or.inr ⟨e, _, k, by simp [lg, legacyP]⟩

theorem legacy_agree {s : View} {r : Record} (lg : r.body.context = .Legacy) {t : Table}
    (L : Linked s t) (j : Nat) (hj : j < 64) (c : cell t j = true) :
    cell (deliverP s r).slots j = cell s.slots j := by
  rcases legacy_cell lg j hj with e | ⟨e, _⟩
  · exact e
  · obtain ⟨x, hx, _⟩ := L j hj c; rw [hx] at e; cases e

theorem legacy_round {s : View} {r : Record} (lg : r.body.context = .Legacy) {t : Table}
    (L : Linked s t) : roundP (deliverP s r) t = roundP s t := by
  apply tab_ext; intro k hk
  have links_same : ∀ x p, linksP (deliverP s r) t x p = linksP s t x p := by
    intro x p
    unfold linksP readyP
    cases q : decide (p.val < 64) && cell t p.val
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at q
      rw [legacy_agree lg L _ q.1 q.2]
  rcases legacy_cell lg k hk with e | ⟨e, x, hx, lx⟩
  · rw [e]
    cases cell s.slots k with
    | Vacant => rfl
    | Kept x => simp only [admissibleP]; cases x.body.context <;> simp [links_same]
  · rw [e, hx]
    cases c : x.body.context <;> simp_all [admissibleP, legacyP]

theorem legacy_iter {s : View} {r : Record} (lg : r.body.context = .Legacy) :
    ∀ n, I (deliverP s r) n = I s n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [I_succ, I_succ, ih, legacy_round lg (iter_linked s n)]

/-- P8, legacy isolation: a version-one record is never admitted and never a
    predecessor, and delivering one changes neither the admitted set nor any
    head, nor the effect of a party in linked mode. -/
theorem legacy_isolation (s : View) {t : Table} (ht : closure s = ok t) :
    (∀ k < 64, cell t k = true → ∃ x, cell s.slots k = .Kept x ∧ legacyP x.body.context = false) ∧
    (∀ k j, j < 64 → namesAtP s t k j = true → k < 64 →
      ∃ x, cell s.slots k = .Kept x ∧ legacyP x.body.context = false) ∧
    (∀ r : Record, r.body.context = .Legacy → closure (deliverP s r) = ok t ∧
      ∀ pa pr, heads (deliverP s r) pa pr = heads s pa pr ∧
        (linkedP s t pa pr = true → effect (deliverP s r) pa pr = effect s pa pr)) := by
  rw [closure_eq, Result.ok.injEq] at ht
  subst ht
  have L : Linked s (closureT s) := iter_linked s 64
  refine ⟨L, ?_, ?_⟩
  · intro k j hj n hk
    obtain ⟨a, y, p, e, c, v⟩ := names_cases n
    obtain ⟨x, hx, _, rr⟩ := admitted_cases hj a
    rw [e] at hx; cases hx
    rcases rr with ⟨c', _⟩ | ⟨q, _, c', _, hq, _⟩
    · rw [c] at c'; cases c'
    · rw [c] at c'; cases c'
      rw [v] at hq
      exact L k hk hq
  · intro r lg
    have T : closureT (deliverP s r) = closureT s := legacy_iter lg 64
    refine ⟨by rw [closure_eq, T], fun pa pr => ?_⟩
    have ag := legacy_agree (s := s) lg L
    have names_same : ∀ sl j, j < 64 →
        namesAtP (deliverP s r) (closureT s) sl j = namesAtP s (closureT s) sl j := by
      intro sl j hj
      unfold namesAtP
      cases q : cell (closureT s) j
      · rfl
      · simp only [Bool.true_and]; rw [ag j hj q]
    have named_same : ∀ sl, namedP (deliverP s r) (closureT s) sl = namedP s (closureT s) sl :=
      fun sl => anyFrom_congr (fun j hj => names_same sl j hj)
    have head_same : ∀ k, k < 64 →
        headP (deliverP s r) (closureT s) pa pr k = headP s (closureT s) pa pr k := by
      intro k hk
      unfold headP
      cases q : cell (closureT s) k
      · rfl
      · simp only [Bool.true_and]; rw [ag k hk q, named_same]
    refine ⟨?_, ?_⟩
    · rw [heads_eq, heads_eq, T]
      congr 1; exact tab_ext head_same
    · intro lk
      rw [effect_eq, effect_eq, Result.ok.injEq]
      unfold effectP effectT
      have link_same : linkedP (deliverP s r) (closureT s) pa pr = linkedP s (closureT s) pa pr := by
        apply anyFrom_congr; intro k hk
        unfold linkedAtP
        cases q : cell (closureT s) k
        · rfl
        · simp only [Bool.true_and]; rw [ag k hk q]
      have wd_same : withdrawnP (deliverP s r) (closureT s) pa pr =
          withdrawnP s (closureT s) pa pr := by
        apply anyFrom_congr; intro k hk
        unfold withdrawnAtP
        rw [head_same k hk]
        cases q : headP s (closureT s) pa pr k
        · rfl
        · simp only [Bool.true_and]
          rw [ag k hk (head_parts q).1]
      rw [T, link_same, wd_same, lk]
      rfl

/-! ## Witness invariance (Theorem A)

The fold reads no witness: two records of one body deliver alike, and a second
witness of a body already delivered changes no store, head or effect. The
first valid witness is not claimed inert. -/

theorem insert_holds (s : View) (x : Stance) (h : identN x.body < 64) :
    ∃ y, cell (insertP s x).slots (identN x.body) = .Kept y := by
  rw [insert_cell _ _ _ h, if_pos rfl]
  cases cell s.slots (identN x.body) with
  | Vacant => exact ⟨x, rfl⟩
  | Kept y => exact ⟨y, rfl⟩

theorem verify_body {r r' : Record} (b : r'.body = r.body) (v : r'.valid = r.valid) :
    verifyP r' = verifyP r := by
  unfold verifyP; rw [b, v]

/-- Theorem A, witness invariance: two witnesses of one body are one
    declaration. -/
theorem witness_invariance (s : View) {r r' : Record} (b : r'.body = r.body) :
    (r'.valid = r.valid → deliverP s r' = deliverP s r) ∧
    (r.valid = true → deliverP (deliverP s r) r' = deliverP s r ∧
      ∀ pa pr, heads (deliverP (deliverP s r) r') pa pr = heads (deliverP s r) pa pr ∧
        effect (deliverP (deliverP s r) r') pa pr = effect (deliverP s r) pa pr) := by
  refine ⟨fun v => by unfold deliverP; rw [verify_body b v], fun v => ?_⟩
  have same : deliverP (deliverP s r) r' = deliverP s r := by
    cases c : verifyP r with
    | Err d =>
      have q : deliverP s r = s := by unfold deliverP; rw [c]
      rw [q]
      unfold deliverP
      cases v' : r'.valid
      · unfold verifyP; simp [v']
      · rw [verify_body b (by rw [v, v']), c]
    | Ok x =>
      have hx := verify_ok c
      have lt : identN r.body < 64 := by
        unfold verifyP at c; split_ifs at c; omega
      have q : deliverP s r = insertP s x := by unfold deliverP; rw [c]
      subst hx
      obtain ⟨y, hy⟩ := insert_holds s ⟨r.body⟩ lt
      have hy' : cell (insertP s ⟨r.body⟩).slots (identN r'.body) = .Kept y := by rw [b]; exact hy
      rw [q]
      exact (replay_noop _ r' y hy').1
  exact ⟨same, fun _ _ => ⟨by rw [same], by rw [same]⟩⟩

/-- A delivery whose identifier is held leaves the store. -/
theorem held_replay (s : View) (r : Record) (x : Stance)
    (held : cell s.slots (identN r.body) = .Kept x) : deliverP s r = s := by
  exact (replay_noop s r x held).1

/-- A second witness of a delivered body leaves the store. -/
theorem second_witness (s : View) {r r' : Record} (b : r'.body = r.body)
    (v : r.valid = true) : deliverP (deliverP s r) r' = deliverP s r := by
  exact ((witness_invariance s b).2 v).1

/-! ## The rejected identities (RQ36 §7.1, §7.2)

`ref_heads` reads the arrival log under two rejected identities. `BySeal`, the
lane's former fold, keys a vertex by its seal and reads a predecessor as a
seal; `Hybrid` keys a vertex by its identifier but resolves a predecessor
witness to the identifier of the body it signed. The first verified arrival
under a key is the vertex. They exist only to exhibit the forks. -/

def verifiedP (e : Record) : Bool :=
  match verifyP e with
  | .Ok _ => true
  | .Err _ => false

theorem verified_eq (e : Record) : verified e = ok (verifiedP e) := by
  unfold verified verifiedP
  rw [verify_eq, bind_tc_ok]
  cases verifyP e <;> rfl

def keyOfN : Naming → Record → Nat
  | .BySeal, e => e.seal.val
  | .Hybrid, e => identN e.body

theorem key_of_eq (n : Naming) (e : Record) : Gives (key_of n e) (keyOfN n e) := by
  cases n
  · exact gives_lit _
  · exact ident_eq _

def vertexFromP (log : Log) (n : Naming) (key : Nat) : Nat → Nat → Nat
  | 0, _ => 255
  | f + 1, k =>
    if log.used.val ≤ k then 255
    else if verifiedP (cell log.events k) && decide (keyOfN n (cell log.events k) = key) then k
    else vertexFromP log n key f (k + 1)

def vertexP (log : Log) (n : Naming) (key : Nat) : Nat := vertexFromP log n key 16 0

theorem vertex_from_eq (log : Log) (n : Naming) (key : U8) : ∀ f (i : U8), i.val + f = 16 →
    Gives (vertex_from log n key i) (vertexFromP log n key.val f i.val) := by
  intro f
  induction f with
  | zero =>
    intro i h
    rw [vertex_from, if_pos (by rw [u8_ge, v16]; omega)]
    exact gives_lit _
  | succ f ih =>
    intro i h
    have hi : i.val < 16 := by omega
    rw [vertex_from, if_neg (by rw [u8_ge, v16]; omega)]
    by_cases u : log.used.val ≤ i.val
    · rw [if_pos ((u8_ge _ _).mpr u)]; simp [vertexFromP, u, Gives]
    · rw [if_neg (fun q => u ((u8_ge _ _).mp q))]
      obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
      simp only [lift, bind_tc_ok, index_cast _ _ (show i.val < (16#usize).val by simpa using hi),
        verified_eq]
      simp only [vertexFromP, u, if_false]
      cases c : verifiedP (cell log.events i.val)
      · simp only [Bool.false_eq_true, if_false, Bool.false_and, hj, bind_tc_ok]
        rw [← jv]; exact ih j (by omega)
      · simp only [if_true, Bool.true_and]
        obtain ⟨k, hk, kv⟩ := key_of_eq n (cell log.events i.val)
        rw [hk, bind_tc_ok]
        by_cases e : k = key
        · have ev : keyOfN n (cell log.events i.val) = key.val := by rw [← kv, e]
          simp [e, ev, Gives]
        · have ev : ¬ keyOfN n (cell log.events i.val) = key.val :=
            fun q => e ((u8_eq _ _).mpr (by rw [kv, q]))
          simp only [e, if_false, ev, decide_false, hj, bind_tc_ok]
          rw [← jv]; exact ih j (by omega)

theorem vertex_eq (log : Log) (n : Naming) (key : U8) :
    Gives (vertex log n key) (vertexP log n key.val) := by
  unfold vertex vertexP
  exact vertex_from_eq log n key 16 0#u8 (by rw [v0])

/-- An event of the log at a searched position, or `none` past the end. -/
theorem found_eq {β : Type} (log : Log) (r : U8) (k : Record → Result β) (none : Result β) :
    (if r >= 16#u8 then none else
      (do let e ← Array.index_usize log.events (UScalar.cast .Usize r); k e)) =
      if 16 ≤ r.val then none else k (cell log.events r.val) := by
  by_cases h : 16 ≤ r.val
  · rw [if_pos ((u8_ge _ _).mpr (by rw [v16]; exact h)), if_pos h]
  · rw [if_neg (fun q => h (by rw [← v16]; exact (u8_ge _ _).mp q)), if_neg h]
    simp [index_cast _ _ (show r.val < (16#usize).val by simpa using (by omega : r.val < 16))]

def resolveN (log : Log) (n : Naming) (p : Nat) : Nat :=
  match n with
  | .BySeal => p
  | .Hybrid =>
    if 16 ≤ vertexP log .BySeal p then 255 else identN (cell log.events (vertexP log .BySeal p)).body

theorem resolve_eq (log : Log) (n : Naming) (p : U8) :
    Gives (resolve log n p) (resolveN log n p.val) := by
  cases n
  · exact gives_lit _
  · unfold resolve resolveN
    obtain ⟨f, hf, fv⟩ := vertex_eq log .BySeal p
    simp only [hf, bind_tc_ok, lift]
    rw [found_eq log f (fun e => ident e.body) (ok 255#u8), ← fv]
    by_cases h : 16 ≤ f.val
    · rw [if_pos h, if_pos h]; exact gives_lit _
    · rw [if_neg h, if_neg h]; exact ident_eq _

def refLinksP (log : Log) (n : Naming) (t : Table) (e : Record) (p : Nat) : Bool :=
  decide (resolveN log n p < 64) && cell t (resolveN log n p) &&
    if 16 ≤ vertexP log n (resolveN log n p) then false
    else
      decide ((cell log.events (vertexP log n (resolveN log n p))).body.party = e.body.party) &&
        decide ((cell log.events (vertexP log n (resolveN log n p))).body.proposal =
          e.body.proposal) &&
        !decide ((cell log.events (vertexP log n (resolveN log n p))).body.operation =
          e.body.operation)

theorem ref_links_eq (log : Log) (n : Naming) (t : Table) (e : Record) (p : U8) :
    ref_links log n t e p = ok (refLinksP log n t e p.val) := by
  unfold ref_links refLinksP
  obtain ⟨q, hq, qv⟩ := resolve_eq log n p
  rw [hq, bind_tc_ok, ready_eq, bind_tc_ok, ← qv]
  unfold readyP
  cases decide (q.val < 64) && cell t q.val
  · rfl
  · simp only [if_true, Bool.true_and]
    obtain ⟨f, hf, fv⟩ := vertex_eq log n q
    simp only [hf, bind_tc_ok, lift]
    rw [found_eq, ← fv]
    by_cases h : 16 ≤ f.val
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      by_cases e1 : (cell log.events f.val).body.party = e.body.party <;>
        by_cases e2 : (cell log.events f.val).body.proposal = e.body.proposal <;>
        simp [e1, e2, same_operation_eq]

def refAdmissibleP (log : Log) (n : Naming) (t : Table) (k : Nat) : Bool :=
  if 16 ≤ vertexP log n k then false
  else
    match (cell log.events (vertexP log n k)).body.context with
    | .Legacy => false
    | .First => decide ((cell log.events (vertexP log n k)).body.operation = .Endorse)
    | .Successor p => refLinksP log n t (cell log.events (vertexP log n k)) p.val

theorem ref_admissible_eq (log : Log) (n : Naming) (t : Table) (index : U8) :
    ref_admissible log n t index = ok (refAdmissibleP log n t index.val) := by
  unfold ref_admissible refAdmissibleP
  obtain ⟨f, hf, fv⟩ := vertex_eq log n index
  simp only [hf, bind_tc_ok, lift]
  rw [found_eq, ← fv]
  by_cases h : 16 ≤ f.val
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    cases (cell log.events f.val).body.context with
    | Legacy => rfl
    | First => cases (cell log.events f.val).body.operation <;> rfl
    | Successor p => exact ref_links_eq _ _ _ _ _

def refRoundP (log : Log) (n : Naming) (t : Table) : Table := tab (fun k => refAdmissibleP log n t k)

theorem ref_round_from_step (log : Log) (n : Naming) (t : Table) (i : U8) (out : Table)
    (h : i.val < 64) :
    ref_round_from log n t i out = (i + 1#u8) >>= fun j =>
      ref_round_from log n t j (tab (fun k => if k = i.val then refAdmissibleP log n t k
        else cell out k)) := by
  rw [ref_round_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, ref_admissible_eq, update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

theorem ref_round_eq (log : Log) (n : Naming) (t : Table) :
    ref_round log n t = ok (refRoundP log n t) := by
  have loop := map_loop (fun i out => ref_round_from log n t i out) id
    (fun k _ => refAdmissibleP log n t k)
    (fun i out h => by rw [ref_round_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [ref_round_from_step _ _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold ref_round refRoundP
  rw [loop]
  simp

theorem ref_iterate_eq (log : Log) (n : Naming) : ∀ m (fuel : U8) (t : Table), fuel.val = m →
    ref_iterate log n t fuel = ok (iterG (refRoundP log n) t m) := by
  intro m
  induction m with
  | zero =>
    intro fuel t h
    have : fuel = 0#u8 := by rw [u8_eq, v0]; exact h
    rw [ref_iterate, if_pos this]; rfl
  | succ m ih =>
    intro fuel t h
    have hn : ¬ fuel = 0#u8 := by rw [u8_eq, v0]; omega
    obtain ⟨j, hj, hv⟩ := u8_pred fuel (by omega)
    rw [ref_iterate, if_neg hn]
    simp only [ref_round_eq, same_table_eq, bind_tc_ok, iterG]
    by_cases e : refRoundP log n t = t
    · simp [e]
    · simp only [e, decide_false, Bool.false_eq_true, if_false, hj, bind_tc_ok]
      exact ih j _ (by omega)

/-- The reference admitted set, the least closure under the rejected identity. -/
def refClosureT (log : Log) (n : Naming) : Table := (refRoundP log n)^[64] emptyTable

theorem ref_closure_eq (log : Log) (n : Naming) : ref_closure log n = ok (refClosureT log n) := by
  unfold ref_closure refClosureT
  rw [repeat_false, ref_iterate_eq log n 64 64#u8 _ v64, iterG_iter]

def refNamesAtP (log : Log) (n : Naming) (t : Table) (target k : Nat) : Bool :=
  cell t k &&
    if 16 ≤ vertexP log n k then false
    else
      match (cell log.events (vertexP log n k)).body.context with
      | .Successor p => decide (resolveN log n p.val = target)
      | _ => false

def refNamedP (log : Log) (n : Naming) (t : Table) (target : Nat) : Bool :=
  anyFrom 0 (refNamesAtP log n t target)

theorem ref_names_at_eq (log : Log) (n : Naming) (t : Table) (target i : U8) (h : i.val < 64) :
    ref_names_at log n t target i = ok (refNamesAtP log n t target.val i.val) := by
  unfold ref_names_at refNamesAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  cases cell t i.val
  · rfl
  · simp only [if_true, Bool.true_and]
    obtain ⟨f, hf, fv⟩ := vertex_eq log n i
    simp only [hf, bind_tc_ok]
    rw [found_eq, ← fv]
    by_cases hb : 16 ≤ f.val
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      cases (cell log.events f.val).body.context with
      | Legacy => rfl
      | First => rfl
      | Successor p =>
        obtain ⟨q, hq, qv⟩ := resolve_eq log n p
        simp only [hq, bind_tc_ok, ← qv, Result.ok.injEq]
        by_cases e : q = target
        · subst e; simp
        · have ev : ¬ q.val = target.val := fun v => e ((u8_eq _ _).mpr v)
          simp [e, ev]

theorem ref_named_eq (log : Log) (n : Naming) (t : Table) (target : U8) :
    ref_named log n t target 0#u8 = ok (refNamedP log n t target.val) := by
  have loop := search_loop (ref_named log n t target) (refNamesAtP log n t target.val) true
    (fun i h => by rw [ref_named, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [ref_named, if_neg (not_ge_64 i h)]
      simp only [ref_names_at_eq _ _ _ _ _ h, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  unfold refNamedP
  cases anyFrom 0 _ <;> rfl

def refHeadP (log : Log) (n : Naming) (t : Table) (pa pr : U8) (k : Nat) : Bool :=
  cell t k &&
    if 16 ≤ vertexP log n k then false
    else
      decide ((cell log.events (vertexP log n k)).body.party = pa) &&
        decide ((cell log.events (vertexP log n k)).body.proposal = pr) && !refNamedP log n t k

theorem ref_head_at_eq (log : Log) (n : Naming) (t : Table) (pa pr i : U8) (h : i.val < 64) :
    ref_head_at log n t pa pr i = ok (refHeadP log n t pa pr i.val) := by
  unfold ref_head_at refHeadP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  cases cell t i.val
  · rfl
  · simp only [if_true, Bool.true_and]
    obtain ⟨f, hf, fv⟩ := vertex_eq log n i
    simp only [hf, bind_tc_ok]
    rw [found_eq, ← fv]
    by_cases hb : 16 ≤ f.val
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      by_cases e1 : (cell log.events f.val).body.party = pa <;>
        by_cases e2 : (cell log.events f.val).body.proposal = pr <;>
        simp [e1, e2, ref_named_eq]

theorem ref_heads_from_step (log : Log) (n : Naming) (t : Table) (pa pr : U8) (i : U8)
    (out : Table) (h : i.val < 64) :
    ref_heads_from log n t pa pr i out = (i + 1#u8) >>= fun j =>
      ref_heads_from log n t pa pr j
        (tab (fun k => if k = i.val then refHeadP log n t pa pr k else cell out k)) := by
  rw [ref_heads_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, ref_head_at_eq _ _ _ _ _ i h,
    update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

/-- The reference heads are a function of the log and the identity. -/
theorem ref_heads_eq (log : Log) (n : Naming) (pa pr : U8) :
    ref_heads log n pa pr = ok (tab (refHeadP log n (refClosureT log n) pa pr)) := by
  have loop := map_loop (fun i out => ref_heads_from log n (refClosureT log n) pa pr i out) id
    (fun k _ => refHeadP log n (refClosureT log n) pa pr k)
    (fun i out h => by rw [ref_heads_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [ref_heads_from_step _ _ _ _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold ref_heads
  rw [ref_closure_eq, bind_tc_ok, loop]
  simp

/-! ## The report's witnesses, evaluated by the kernel (RQ30 §9, RQ36 §7)

`iterE` and `iterG` stop at the first fixed point; `effectE_eq`,
`heads_transfer` and `ref_heads_transfer` carry each evaluation to the
extracted functions. Witnesses are free inputs: a replay or a second device
carries a fresh seal. -/

def P : U8 := 7#u8
def alice : U8 := 0#u8
def bob : U8 := 1#u8

def stanceRecord (sl pa : U8) (o : Operation) (c : Context) (st : U8) : Record :=
  ⟨⟨pa, P, o, c⟩, sl, st, true⟩

def build (l : List Record) : View := l.foldl deliverP emptyView
def members (t : Table) : List Nat := (List.range 64).filter (fun k => cell t k)
def closureE (s : View) : Table := iterE s emptyTable 64
def headsE (s : View) (pa pr : U8) : List Nat := members (tab (headP s (closureE s) pa pr))
def effectE (s : View) (pa pr : U8) : Outcome := effectT s (closureE s) pa pr
def fill16 (l : List Record) : Array Record 16#usize :=
  ⟨(List.range 16).map (fun k => l.getD k default), by simp⟩
def logOf (l : List Record) : Log := ⟨fill16 l, ⟨BitVec.ofNat 8 l.length⟩⟩
def refClosureE (log : Log) (n : Naming) : Table := iterG (refRoundP log n) emptyTable 64
def refHeadsE (log : Log) (n : Naming) (pa pr : U8) : List Nat :=
  members (tab (refHeadP log n (refClosureE log n) pa pr))

theorem closureE_eq (s : View) : closureE s = closureT s := by
  rw [closureE, iterE_iter]; rfl

theorem effectE_eq (s : View) (pa pr : U8) : effect s pa pr = ok (effectE s pa pr) := by
  rw [effect_eq, effectE, closureE_eq]; rfl

theorem heads_transfer (s : View) (pa pr : U8) {H : Table} (hh : heads s pa pr = ok H) :
    members H = headsE s pa pr := by
  rw [heads_eq, Result.ok.injEq] at hh
  rw [← hh, headsE, closureE_eq]

theorem closure_transfer (s : View) {t : Table} (ht : closure s = ok t) :
    members t = members (closureE s) := by
  rw [closure_eq, Result.ok.injEq] at ht
  rw [← ht, closureE_eq]

theorem refClosureE_eq (log : Log) (n : Naming) : refClosureE log n = refClosureT log n := by
  rw [refClosureE, iterG_iter]; rfl

theorem ref_heads_transfer (log : Log) (n : Naming) (pa pr : U8) {H : Table}
    (hh : ref_heads log n pa pr = ok H) : members H = refHeadsE log n pa pr := by
  rw [ref_heads_eq, Result.ok.injEq] at hh
  rw [← hh, refHeadsE, refClosureE_eq]

theorem ref_closure_transfer (log : Log) (n : Naming) {t : Table}
    (ht : ref_closure log n = ok t) : members t = members (refClosureE log n) := by
  rw [ref_closure_eq, Result.ok.injEq] at ht
  rw [← ht, refClosureE_eq]

def legacyE : Record := stanceRecord 10#u8 alice .Endorse .Legacy 1#u8
def legacyR : Record := stanceRecord 11#u8 alice .Retract .Legacy 2#u8
def legacyReplay : Record := { legacyE with «seal» := 12#u8, stamp := 3#u8 }

/-- §9.1: the legacy endorsement re-appended with a later stamp and a fresh
    witness wins under the reference fold, needing no key; the linked fold
    holds the same two bodies and reads no positive support. -/
theorem report_legacy_replay :
    lwwP ⟨fill16 [legacyE, legacyR], 2#u8⟩ alice P = .Withdrawn ∧
    lwwP ⟨fill16 [legacyE, legacyR, legacyReplay], 3#u8⟩ alice P = .Upheld ∧
    build [legacyE, legacyR, legacyReplay] = build [legacyE, legacyR] ∧
    effectE (build [legacyE, legacyR, legacyReplay]) alice P = .Unsettled :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem report_legacy_replay_extracted :
    lww ⟨fill16 [legacyE, legacyR, legacyReplay], 3#u8⟩ alice P = ok .Upheld ∧
    effect (build [legacyE, legacyR, legacyReplay]) alice P = ok .Unsettled := by
  rw [lww_eq, effectE_eq, report_legacy_replay.2.1, report_legacy_replay.2.2.2]
  exact ⟨rfl, rfl⟩

def eA : Record := stanceRecord 30#u8 alice .Endorse .First 1#u8
def rB : Record := stanceRecord 31#u8 alice .Retract (.Successor 4#u8) 2#u8
def eC : Record := stanceRecord 32#u8 alice .Endorse (.Successor 13#u8) 3#u8
def replayA : Record := { eA with «seal» := 99#u8, stamp := 9#u8 }

/-- §9.2: First, retraction, renewal at identifiers 4, 13 and 5; the replay
    of the First under a fresh witness is a no-op and the renewal is the head. -/
theorem report_linked_chain :
    headsE (build [eA, rB]) alice P = [13] ∧
    effectE (build [eA, rB]) alice P = .Withdrawn ∧
    deliverP (build [eA, rB]) replayA = build [eA, rB] ∧
    members (closureE (build [eA, rB, eC, replayA])) = [4, 5, 13] ∧
    headsE (build [eA, rB, eC, replayA]) alice P = [5] ∧
    effectE (build [eA, rB, eC, replayA]) alice P = .Upheld :=
  ⟨by decide +kernel, by decide +kernel, held_replay _ _ ⟨eA.body⟩ (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- §9.4: a retraction before its endorsement is pending, then admitted, and
    the retraction is the head. -/
theorem report_pending :
    members (closureE (build [rB])) = [] ∧
    effectE (build [rB]) alice P = .Silent ∧
    members (closureE (build [rB, eA])) = [4, 13] ∧
    headsE (build [rB, eA]) alice P = [13] ∧
    effectE (build [rB, eA]) alice P = .Withdrawn :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem report_pending_extracted {t t' : Table} (ht : closure (build [rB]) = ok t)
    (ht' : closure (build [rB, eA]) = ok t') : members t = [] ∧ members t' = [4, 13] := by
  rw [closure_transfer _ ht, closure_transfer _ ht']
  exact ⟨report_pending.1, report_pending.2.2.1⟩

def deviceB : Record := { eA with «seal» := 77#u8, stamp := 5#u8 }
def firstB : Record := stanceRecord 30#u8 bob .Endorse .First 1#u8
def firstRetract : Record := stanceRecord 0#u8 alice .Retract .First 1#u8

/-- I3: two devices signing the same First under different witnesses make one
    record; two parties' Firsts, differing only in the party, make two; a First
    retraction is refused at the boundary. -/
theorem report_two_devices :
    build [eA, deviceB] = build [eA] ∧
    headsE (build [eA, deviceB]) alice P = [4] ∧
    headsE (build [eA, firstB]) alice P = [4] ∧
    headsE (build [eA, firstB]) bob P = [22] ∧
    (match verifyP firstRetract with | .Err .FirstRetraction => true | _ => false) = true ∧
    build [firstRetract] = emptyView :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem report_two_devices_extracted {H : Table}
    (hh : heads (build [eA, deviceB]) alice P = ok H) : members H = [4] := by
  rw [heads_transfer _ _ _ hh]; exact report_two_devices.2.1

def root : Record := stanceRecord 4#u8 alice .Endorse .First 1#u8
def once : Record := stanceRecord 10#u8 alice .Retract (.Successor 4#u8) 2#u8
def twice : Record := { once with «seal» := 11#u8, stamp := 3#u8 }

/-- RQ36 §7.1: one withdrawal signed twice. Under signature identity the two
    witnesses are two vertices naming one root, so two heads; under body
    identity one declaration and one head. The root's witness equals its
    identifier, so one input serves both readings. -/
theorem report_signature_fork :
    refHeadsE (logOf [root, once, twice]) .BySeal alice P = [10, 11] ∧
    build [root, once, twice] = build [root, once] ∧
    headsE (build [root, once, twice]) alice P = [13] :=
  ⟨by decide +kernel, second_witness (build [root]) (r := once) (r' := twice) rfl rfl,
    by decide +kernel⟩

theorem report_signature_fork_extracted {H H' : Table}
    (hr : ref_heads (logOf [root, once, twice]) .BySeal alice P = ok H)
    (hh : heads (build [root, once, twice]) alice P = ok H') :
    members H = [10, 11] ∧ members H' = [13] := by
  rw [ref_heads_transfer _ _ _ _ hr, heads_transfer _ _ _ hh]
  exact ⟨report_signature_fork.1, report_signature_fork.2.2⟩

def again : Record := { root with «seal» := 2#u8, stamp := 2#u8 }
def byIdent : Record := stanceRecord 20#u8 alice .Retract (.Successor 4#u8) 3#u8
def byWitness : Record := stanceRecord 21#u8 alice .Retract (.Successor 2#u8) 4#u8

/-- RQ36 §7.2: two withdrawals naming the two witnesses of one root. The
    hybrid resolves both witnesses to the root's identifier and admits both,
    two heads; body identity admits only the withdrawal naming the identifier
    (13) and leaves the other (48) pending. -/
theorem report_hybrid_fork :
    members (refClosureE (logOf [root, again, byIdent, byWitness]) .Hybrid) = [4, 13, 48] ∧
    refHeadsE (logOf [root, again, byIdent, byWitness]) .Hybrid alice P = [13, 48] ∧
    members (closureE (build [root, again, byIdent, byWitness])) = [4, 13] ∧
    headsE (build [root, again, byIdent, byWitness]) alice P = [13] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem report_hybrid_fork_extracted {t t' : Table}
    (hr : ref_closure (logOf [root, again, byIdent, byWitness]) .Hybrid = ok t)
    (hh : closure (build [root, again, byIdent, byWitness]) = ok t') :
    members t = [4, 13, 48] ∧ members t' = [4, 13] := by
  rw [ref_closure_transfer _ _ hr, closure_transfer _ hh]
  exact ⟨report_hybrid_fork.1, report_hybrid_fork.2.2.1⟩

/-! ## The canonical order and the body-keyed store (RQ45 §4.2, R11) -/

def ctxN : Context → Nat
  | .Legacy => 0
  | .First => 1
  | .Successor p => 2 + p.val

/-- The canonical order: party, proposal, operation, context, as the bytes. -/
def rankN (b : Body) : Nat :=
  ((b.party.val * 256 + b.proposal.val) * 2 + opBit b.operation) * 258 + ctxN b.context

theorem ctxN_lt (c : Context) : ctxN c < 258 := by
  cases c with
  | Successor p => have := u8_bound p; simp [ctxN]; omega
  | _ => simp [ctxN]

theorem opBit_lt (o : Operation) : opBit o < 2 := by cases o <;> simp [opBit]

theorem rank_inj {a b : Body} (h : rankN a = rankN b) : a = b := by
  obtain ⟨pa, pr, o, c⟩ := a
  obtain ⟨pa', pr', o', c'⟩ := b
  have h1 := u8_bound pa; have h2 := u8_bound pa'; have h3 := u8_bound pr; have h4 := u8_bound pr'
  have h5 := opBit_lt o; have h6 := opBit_lt o'; have h7 := ctxN_lt c; have h8 := ctxN_lt c'
  simp only [rankN] at h
  have ep : pa.val = pa' := by omega
  have er : pr.val = pr'.val := by omega
  have eo : opBit o = opBit o' := by omega
  have ec : ctxN c = ctxN c' := by omega
  have eo' : o = o' := by cases o <;> cases o' <;> simp_all [opBit]
  have ec' : c = c' := by
    cases c <;> cases c' <;> simp only [ctxN] at ec <;>
      first | rfl | omega | (congr 1; exact (u8_eq _ _).mpr (by omega))
  rw [(u8_eq _ _).mpr ep, (u8_eq _ _).mpr er, eo', ec']

theorem lt_dec (a b : U8) : decide (a < b) = decide (a.val < b.val) := by
  simp

theorem context_less_eq (c c' : Context) : context_less c c' = ok (decide (ctxN c < ctxN c')) := by
  cases c <;> cases c' <;> simp [context_less, context_tag, ctxN]
  omega

theorem less_eq (a b : Body) : less a b = ok (decide (rankN a < rankN b)) := by
  obtain ⟨pa, pr, o, c⟩ := a
  obtain ⟨pa', pr', o', c'⟩ := b
  have h1 := u8_bound pa; have h2 := u8_bound pa'; have h3 := u8_bound pr; have h4 := u8_bound pr'
  have h5 := opBit_lt o; have h6 := opBit_lt o'; have h7 := ctxN_lt c; have h8 := ctxN_lt c'
  unfold less rankN
  by_cases e1 : pa = pa'
  · subst e1
    by_cases e2 : pr = pr'
    · subst e2
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
      cases o <;> cases o' <;> simp [priority, context_less_eq, opBit] <;> omega
    · have v2 : pr.val ≠ pr'.val := fun q => e2 ((u8_eq _ _).mpr q)
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false, bne_iff_ne, ne_eq, e2,
        not_false_eq_true, if_true, lt_dec, Result.ok.injEq, decide_eq_decide]
      omega
  · have v1 : pa.val ≠ pa'.val := fun q => e1 ((u8_eq _ _).mpr q)
    simp only [bne_iff_ne, ne_eq, e1, not_false_eq_true, if_true, lt_dec, Result.ok.injEq,
      decide_eq_decide]
    omega

theorem slot_eq (s : mint.Store) (i : U8) : mint.slot s i = ok (cell s.slots i.val) := by
  unfold mint.slot
  by_cases h : i.val < 64
  · simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  · rw [if_pos (ge_64 i (by omega)), cell_default _ _ (by omega)]; rfl

theorem store_ext {a b : mint.Store} (h : ∀ j < 64, cell a.slots j = cell b.slots j) : a = b := by
  cases a; cases b; congr 1; exact array_ext (fun j hj => h j (by simpa using hj))

def holdsAtP (s : mint.Store) (b : Body) (k : Nat) : Bool :=
  match cell s.slots k with
  | .Vacant => false
  | .Kept y => decide (y.body = b)

def holdsP (s : mint.Store) (b : Body) : Bool := anyFrom 0 (holdsAtP s b)

theorem holds_from_eq (s : mint.Store) (b : Body) : mint.holds_from s b 0#u8 = ok (holdsP s b) := by
  have loop := search_loop (mint.holds_from s b) (holdsAtP s b) true
    (fun i h => by rw [mint.holds_from, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [mint.holds_from, if_neg (not_ge_64 i h)]
      simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h), holdsAtP]
      split <;> rename_i hc <;> simp [same_body_eq, hc])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  unfold holdsP
  cases anyFrom 0 _ <;> rfl

/-- The first slot at or after `i` that is vacant or holds a larger body. -/
def posFrom (s : mint.Store) (b : Body) : Nat → Nat → Nat
  | 0, _ => 64
  | f + 1, i =>
    match cell s.slots i with
    | .Vacant => i
    | .Kept y => if rankN b < rankN y.body then i else posFrom s b f (i + 1)

theorem position_from_eq (s : mint.Store) (b : Body) : ∀ f (i : U8), i.val + f = 64 →
    Gives (mint.position_from s b i) (posFrom s b f i.val) := by
  intro f
  induction f with
  | zero =>
    intro i h
    rw [mint.position_from, if_pos (ge_64 i (by omega))]
    exact ⟨64#u8, rfl, rfl⟩
  | succ f ih =>
    intro i h
    have hi : i.val < 64 := by omega
    rw [mint.position_from, if_neg (not_ge_64 i hi)]
    simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i hi), posFrom]
    cases cell s.slots i.val with
    | Vacant => exact gives_lit i
    | Kept y =>
      simp only [less_eq, bind_tc_ok]
      by_cases c : rankN b < rankN y.body
      · simp only [c, decide_true, if_true]; exact gives_lit i
      · obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
        simp only [c, decide_false, Bool.false_eq_true, if_false, hj, bind_tc_ok]
        rw [← jv]; exact ih j (by omega)

theorem posFrom_le (s : mint.Store) (b : Body) : ∀ f i, i + f = 64 → posFrom s b f i ≤ 64 := by
  intro f
  induction f with
  | zero => intro i _; simp [posFrom]
  | succ f ih =>
    intro i h
    simp only [posFrom]
    split
    · omega
    · split
      · omega
      · exact ih _ (by omega)

/-- `carry` placed at `pos`, the slots from `pos` on moved one later. -/
def shiftP (s : mint.Store) (pos : Nat) (carry : Entry) : mint.Store :=
  ⟨tab (fun j => if j < pos then cell s.slots j else if j = pos then carry else cell s.slots (j - 1))⟩

theorem place_from_eq : ∀ f (i : U8) (s : mint.Store) (carry : Entry), i.val + f = 64 →
    mint.place_from s i carry = ok (shiftP s i.val carry) := by
  intro f
  induction f with
  | zero =>
    intro i s carry h
    rw [mint.place_from, if_pos (ge_64 i (by omega))]
    congr 1
    apply store_ext; intro j hj
    simp [shiftP, cell_tab _ hj, show j < i.val by omega]
  | succ f ih =>
    intro i s carry h
    have hi : i.val < 64 := by omega
    obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
    rw [mint.place_from, if_neg (not_ge_64 i hi)]
    simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i hi), update_cast _ _ _ hi, hj]
    rw [ih j _ _ (by omega)]
    congr 1
    apply store_ext; intro k hk
    simp only [shiftP, cell_tab _ hk, jv]
    by_cases a : k < i.val
    · simp [a, show k < i.val + 1 by omega, show k ≠ i.val by omega]
    · by_cases b : k = i.val
      · subst b; simp
      · by_cases c : k = i.val + 1
        · subst c; simp
        · have k1 : k - 1 < 64 := by omega
          simp [a, b, c, show ¬ k < i.val + 1 by omega, cell_tab _ k1, show k - 1 ≠ i.val by omega]

/-- The store's only writer, as a function: a held body changes nothing, a
    new body fills its canonical place, a full store refuses by name. -/
def putP (s : mint.Store) (x : Stance) : core.result.Result mint.Store Defect :=
  if holdsP s x.body then .Ok s
  else
    match cell s.slots 63 with
    | .Kept _ => .Err .Full
    | .Vacant => .Ok (shiftP s (posFrom s x.body 64 0) (.Kept x))

theorem insert_eq (s : mint.Store) (x : Stance) : mint.insert s x = ok (putP s x) := by
  unfold mint.insert putP
  rw [holds_from_eq, bind_tc_ok]
  cases holdsP s x.body
  · simp only [Bool.false_eq_true, if_false, index_lit _ _ (show (63#usize).val < (64#usize).val by simp),
      bind_tc_ok]
    have : (63#usize).val = 63 := by simp
    rw [this]
    cases cell s.slots 63 with
    | Kept _ => rfl
    | Vacant =>
      obtain ⟨u, hu, uv⟩ := position_from_eq s x.body 64 0#u8 (by rw [v0])
      rw [v0] at uv
      have le := posFrom_le s x.body 64 0 rfl
      simp only [hu, bind_tc_ok, place_from_eq (64 - u.val) u _ _ (by omega), uv]
  · rfl

/-- The production delivery: the boundary, then the body-keyed store. -/
def storeP (s : mint.Store) (r : Record) : core.result.Result mint.Store Defect :=
  match verifyP r with
  | .Ok x => putP s x
  | .Err d => .Err d

theorem deliver_eq (s : mint.Store) (r : Record) : deliver s r = ok (storeP s r) := by
  unfold deliver storeP
  rw [verify_eq, bind_tc_ok]
  cases verifyP r <;> simp [insert_eq]

/-- A caller keeps its store on a defect. -/
def applyP (s : mint.Store) (r : Record) : mint.Store :=
  match storeP s r with
  | .Ok t => t
  | .Err _ => s

/-! ## Canonical stores

A store in canonical form is a strictly increasing list of bodies followed by
vacancies. `insert` keeps the form; two canonical stores holding the same
bodies are one store, so the store is a set (RQ45 §10.2, T7). -/

def ofList (L : List Body) : mint.Store :=
  ⟨tab (fun j => match L[j]? with | some x => .Kept ⟨x⟩ | none => .Vacant)⟩

def Sorted (L : List Body) : Prop := L.Pairwise (fun a b => rankN a < rankN b)

/-- `x` is held at some slot. -/
def Held (s : mint.Store) (x : Body) : Prop := ∃ j < 64, cell s.slots j = .Kept ⟨x⟩

def Canon (s : mint.Store) : Prop := ∃ L, Sorted L ∧ L.length ≤ 64 ∧ s = ofList L

theorem cell_ofList (L : List Body) {j : Nat} (hj : j < 64) :
    cell (ofList L).slots j = match L[j]? with | some x => .Kept ⟨x⟩ | none => .Vacant :=
  cell_tab _ hj

theorem held_ofList {L : List Body} (hl : L.length ≤ 64) (x : Body) : Held (ofList L) x ↔ x ∈ L := by
  constructor
  · rintro ⟨j, hj, e⟩
    rw [cell_ofList L hj] at e
    cases q : L[j]? with
    | none => rw [q] at e; cases e
    | some y => rw [q] at e; cases e; exact List.mem_of_getElem? q
  · intro m
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
    refine ⟨j, by omega, ?_⟩
    rw [cell_ofList L (by omega), List.getElem?_eq_getElem hj, e]

theorem holds_iff (s : mint.Store) (b : Body) : holdsP s b = true ↔ Held s b := by
  unfold holdsP
  rw [anyFrom_true]
  constructor
  · rintro ⟨k, _, hk, e⟩
    simp only [holdsAtP] at e
    split at e
    · cases e
    · rename_i y hy
      simp only [decide_eq_true_eq] at e
      subst e
      exact ⟨k, hk, by rw [hy]⟩
  · rintro ⟨k, hk, e⟩
    exact ⟨k, Nat.zero_le _, hk, by simp [holdsAtP, e]⟩

theorem sorted_get {L : List Body} (h : Sorted L) {i j : Nat} {x y : Body} (lt : i < j)
    (hx : L[i]? = some x) (hy : L[j]? = some y) : rankN x < rankN y := by
  have hj : j < L.length := (List.getElem?_eq_some_iff.mp hy).1
  have hi : i < L.length := by omega
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hy
  subst hx; subst hy
  exact List.pairwise_iff_getElem.mp h i j hi hj lt

theorem sorted_unique : ∀ {L M : List Body}, Sorted L → Sorted M → (∀ x, x ∈ L ↔ x ∈ M) → L = M
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: _, [], _, _, h => absurd ((h a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: L, b :: M, hL, hM, h => by
    rw [Sorted, List.pairwise_cons] at hL hM
    have ab : a = b := by
      rcases List.mem_cons.mp ((h a).mp (List.mem_cons_self ..)) with e | m
      · exact e
      rcases List.mem_cons.mp ((h b).mpr (List.mem_cons_self ..)) with e | m'
      · exact e.symm
      have := hM.1 a m; have := hL.1 b m'; omega
    subst ab
    congr 1
    refine sorted_unique hL.2 hM.2 (fun x => ⟨fun m => ?_, fun m => ?_⟩)
    · rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ m)) with e | m'
      · subst e; have := hL.1 x m; omega
      · exact m'
    · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ m)) with e | m'
      · subst e; have := hM.1 x m; omega
      · exact m'

/-- Theorem T7's core: a canonical store is determined by what it holds. -/
theorem canon_eq {a b : mint.Store} (ha : Canon a) (hb : Canon b) (h : ∀ x, Held a x ↔ Held b x) :
    a = b := by
  obtain ⟨L, sL, lL, rfl⟩ := ha
  obtain ⟨M, sM, lM, rfl⟩ := hb
  rw [sorted_unique sL sM (fun x => by rw [← held_ofList lL, ← held_ofList lM]; exact h x)]

def insAt (L : List Body) (k : Nat) (b : Body) : List Body := L.take k ++ b :: L.drop k

theorem insAt_get (L : List Body) {k : Nat} (hk : k ≤ L.length) (b : Body) (j : Nat) :
    (insAt L k b)[j]? = if j < k then L[j]? else if j = k then some b else L[j - 1]? := by
  unfold insAt
  have lt : (L.take k).length = k := by simp; omega
  by_cases a : j < k
  · rw [if_pos a, List.getElem?_append_left (by omega), List.getElem?_take, if_pos a]
  · rw [if_neg a, List.getElem?_append_right (by omega), lt]
    by_cases e : j = k
    · subst e; simp
    · rw [if_neg e, show j - k = (j - k - 1) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_drop]
      congr 1; omega

theorem insAt_length (L : List Body) {k : Nat} (hk : k ≤ L.length) (b : Body) :
    (insAt L k b).length = L.length + 1 := by
  simp [insAt]; omega

theorem insAt_mem (L : List Body) (k : Nat) (b x : Body) : x ∈ insAt L k b ↔ x ∈ L ∨ x = b := by
  unfold insAt
  constructor
  · intro m
    rcases List.mem_append.mp m with m | m
    · exact Or.inl (List.mem_of_mem_take m)
    · rcases List.mem_cons.mp m with e | m
      · exact Or.inr e
      · exact Or.inl (List.mem_of_mem_drop m)
  · rintro (m | e)
    · rw [← List.take_append_drop k L] at m
      rcases List.mem_append.mp m with m | m
      · exact List.mem_append_left _ m
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
    · subst e; exact List.mem_append_right _ (List.mem_cons_self ..)

theorem sorted_of_get {L : List Body}
    (h : ∀ (i j : Nat) (x y : Body), i < j → L[i]? = some x → L[j]? = some y → rankN x < rankN y) :
    Sorted L := by
  unfold Sorted
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  exact h i j _ _ lt (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

theorem insAt_sorted {L : List Body} (h : Sorted L) {k : Nat} (hk : k ≤ L.length) {b : Body}
    (below : ∀ j x, j < k → L[j]? = some x → rankN x < rankN b)
    (above : ∀ j x, k ≤ j → L[j]? = some x → rankN b < rankN x) : Sorted (insAt L k b) := by
  apply sorted_of_get
  intro i j x y lt hx hy
  rw [insAt_get L hk] at hx hy
  by_cases i1 : i < k
  · rw [if_pos i1] at hx
    by_cases j1 : j < k
    · rw [if_pos j1] at hy; exact sorted_get h lt hx hy
    · rw [if_neg j1] at hy
      by_cases j2 : j = k
      · rw [if_pos j2, Option.some.injEq] at hy; subst hy; exact below i x i1 hx
      · rw [if_neg j2] at hy
        exact Nat.lt_trans (below i x i1 hx) (above (j - 1) y (by omega) hy)
  · rw [if_neg i1] at hx
    by_cases i2 : i = k
    · rw [if_pos i2, Option.some.injEq] at hx; subst hx
      rw [if_neg (by omega), if_neg (by omega)] at hy
      exact above (j - 1) y (by omega) hy
    · rw [if_neg i2] at hx
      rw [if_neg (by omega), if_neg (by omega)] at hy
      exact sorted_get h (by omega) hx hy

theorem shift_ofList (L : List Body) {k : Nat} (hk : k ≤ L.length) (b : Body) :
    shiftP (ofList L) k (.Kept ⟨b⟩) = ofList (insAt L k b) := by
  apply store_ext; intro j hj
  rw [cell_ofList _ hj, insAt_get L hk]
  simp only [shiftP, cell_tab _ hj]
  by_cases a : j < k
  · rw [if_pos a, if_pos a, cell_ofList _ hj]
  · rw [if_neg a, if_neg a]
    by_cases e : j = k
    · rw [if_pos e, if_pos e]
    · rw [if_neg e, if_neg e, cell_ofList _ (by omega)]

theorem pos_ofList {L : List Body} (h : Sorted L) (hl : L.length < 64) {b : Body} (nb : b ∉ L) :
    ∀ f i, i + f = 64 → i ≤ L.length → (∀ j x, j < i → L[j]? = some x → rankN x < rankN b) →
      let k := posFrom (ofList L) b f i
      k ≤ L.length ∧ (∀ j x, j < k → L[j]? = some x → rankN x < rankN b) ∧
        (∀ j x, k ≤ j → L[j]? = some x → rankN b < rankN x) := by
  intro f
  induction f with
  | zero => intro i hi le; omega
  | succ f ih =>
    intro i hi le below
    have above : ∀ j x, i ≤ j → L[j]? = some x → ∀ y, L[i]? = some y → rankN b < rankN y →
        rankN b < rankN x := by
      intro j x ij hx y hy lt
      rcases Nat.eq_or_lt_of_le ij with e | q
      · subst e; rw [hx, Option.some.injEq] at hy; subst hy; exact lt
      · exact Nat.lt_trans lt (sorted_get h q hy hx)
    simp only [posFrom, cell_ofList L (show i < 64 by omega)]
    cases q : L[i]? with
    | none =>
      dsimp only
      have : L.length ≤ i := List.getElem?_eq_none_iff.mp q
      refine ⟨by omega, below, fun j x ij hx => ?_⟩
      have := (List.getElem?_eq_some_iff.mp hx).1; omega
    | some y =>
      have il : i < L.length := (List.getElem?_eq_some_iff.mp q).1
      dsimp only
      by_cases c : rankN b < rankN y
      · rw [if_pos c]
        exact ⟨by omega, below, fun j x ij hx => above j x ij hx y q c⟩
      · rw [if_neg c]
        have ne : rankN y ≠ rankN b := fun e => nb (rank_inj e ▸ List.mem_of_getElem? q)
        apply ih (i + 1) (by omega) (by omega)
        intro j x ji hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp ji with ji | ji
        · exact below j x ji hx
        · subst ji; rw [q, Option.some.injEq] at hx; subst hx; omega

/-- The writer keeps canonical form and adds exactly its body. -/
theorem put_canon {s t : mint.Store} (hc : Canon s) {x : Stance} (h : putP s x = .Ok t) :
    Canon t ∧ ∀ y, Held t y ↔ Held s y ∨ y = x.body := by
  obtain ⟨L, sL, lL, rfl⟩ := hc
  unfold putP at h
  by_cases hh : holdsP (ofList L) x.body
  · rw [if_pos hh, core.result.Result.Ok.injEq] at h
    subst h
    refine ⟨⟨L, sL, lL, rfl⟩, fun y => ⟨Or.inl, ?_⟩⟩
    rintro (m | e)
    · exact m
    · subst e; exact (holds_iff _ _).mp hh
  · rw [if_neg hh] at h
    rw [cell_ofList L (by omega)] at h
    have nb : x.body ∉ L := fun m => hh ((holds_iff _ _).mpr ((held_ofList lL _).mpr m))
    cases q : L[63]? with
    | some _ => rw [q] at h; cases h
    | none =>
      rw [q] at h
      simp only [core.result.Result.Ok.injEq] at h
      have hl : L.length < 64 := by have := List.getElem?_eq_none_iff.mp q; omega
      obtain ⟨le, below, above⟩ := pos_ofList sL hl nb 64 0 rfl (Nat.zero_le _)
        (fun j _ lt _ => absurd lt (Nat.not_lt_zero _))
      have hx : x = ⟨x.body⟩ := rfl
      rw [hx, shift_ofList L le] at h
      subst h
      refine ⟨⟨_, insAt_sorted sL le below above, by rw [insAt_length L le]; omega, rfl⟩, ?_⟩
      intro y
      rw [held_ofList (by rw [insAt_length L le]; omega), held_ofList lL, insAt_mem]

/-- The capacity hypothesis, discharged by the encoding's domain (RQ45 §10.3):
    a canonical store of encodable bodies has room for every encodable body it
    does not hold, since `ident` is injective into 64 slots. -/
theorem room {L : List Body} (h : Sorted L) (enc : ∀ y ∈ L, identN y < 64) {b : Body}
    (hb : identN b < 64) (nb : b ∉ L) : L.length < 64 := by
  have nd : (b :: L).Nodup := by
    refine List.nodup_cons.mpr ⟨nb, ?_⟩
    exact h.imp (fun {_ _} lt e => by subst e; omega)
  have md : ((b :: L).map identN).Nodup := by
    refine List.Nodup.map_on (fun x mx y _ e => ident_injective ?_ e) nd
    rcases List.mem_cons.mp mx with q | q
    · subst q; exact hb
    · exact enc x q
  have sub : ((b :: L).map identN) ⊆ List.range 64 := by
    intro k mk
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mk
    rw [List.mem_range]
    rcases List.mem_cons.mp mx with q | q
    · subst q; exact hb
    · exact enc x q
  have := (md.subperm sub).length_le
  simp at this
  omega

/-- The delivery invariant: canonical, and every held body encodable. -/
def Inv (s : mint.Store) : Prop := Canon s ∧ ∀ x, Held s x → identN x < 64

def emptyStore : mint.Store := ⟨Array.repeat 64#usize .Vacant⟩

/-- Reachable stores start from the extracted `mint.empty`. -/
theorem empty_eq : mint.empty = ok emptyStore := rfl

theorem empty_ofList : emptyStore = ofList [] := by
  apply store_ext; intro j hj
  rw [cell_ofList _ hj]
  simp [emptyStore, repeat_tab, cell_tab _ hj]

theorem inv_empty : Inv emptyStore := by
  refine ⟨⟨[], List.Pairwise.nil, by simp, empty_ofList⟩, fun x hx => ?_⟩
  rw [empty_ofList, held_ofList (by simp)] at hx
  cases hx

theorem put_ok {s : mint.Store} (hs : Inv s) {x : Stance} (hx : identN x.body < 64) :
    ∃ t, putP s x = .Ok t := by
  obtain ⟨⟨L, sL, lL, rfl⟩, enc⟩ := hs
  unfold putP
  by_cases hh : holdsP (ofList L) x.body
  · exact ⟨_, by rw [if_pos hh]⟩
  · rw [if_neg hh, cell_ofList L (by omega)]
    have nb : x.body ∉ L := fun m => hh ((holds_iff _ _).mpr ((held_ofList lL _).mpr m))
    have hl := room sL (fun y m => enc y ((held_ofList lL _).mpr m)) hx nb
    rw [List.getElem?_eq_none_iff.mpr (by omega)]
    exact ⟨_, rfl⟩

theorem verify_ident {r : Record} {x : Stance} (h : verifyP r = .Ok x) : identN x.body < 64 := by
  unfold verifyP at h
  split_ifs at h with h1 h2 h3
  cases h; simp only; omega

/-- A delivery keeps the invariant and adds exactly its verified body; a
    verified body never meets a full store. -/
theorem apply_spec {s : mint.Store} (hs : Inv s) (r : Record) :
    Inv (applyP s r) ∧ ∀ y, Held (applyP s r) y ↔ Held s y ∨ verifyP r = .Ok ⟨y⟩ := by
  unfold applyP storeP
  cases v : verifyP r with
  | Err d =>
    exact ⟨hs, fun y => ⟨Or.inl, fun h => h.elim id (fun q => by cases q)⟩⟩
  | Ok x =>
    obtain ⟨t, ht⟩ := put_ok hs (verify_ident v)
    simp only [ht]
    obtain ⟨ct, mt⟩ := put_canon hs.1 ht
    refine ⟨⟨ct, fun y hy => ?_⟩, fun y => ?_⟩
    · rcases (mt y).mp hy with q | q
      · exact hs.2 y q
      · subst q; exact verify_ident v
    · rw [mt y]
      constructor
      · rintro (q | q)
        · exact Or.inl q
        · subst q; exact Or.inr rfl
      · rintro (q | q)
        · exact Or.inl q
        · cases q; exact Or.inr rfl

theorem apply_comm {s : mint.Store} (hs : Inv s) (x y : Record) :
    applyP (applyP s x) y = applyP (applyP s y) x := by
  obtain ⟨ix, mx⟩ := apply_spec hs x
  obtain ⟨iy, my⟩ := apply_spec hs y
  obtain ⟨ixy, mxy⟩ := apply_spec ix y
  obtain ⟨iyx, myx⟩ := apply_spec iy x
  apply canon_eq ixy.1 iyx.1
  intro z
  rw [mxy, myx, mx, my]
  tauto

theorem fold_inv {s : mint.Store} (hs : Inv s) (l : List Record) : Inv (l.foldl applyP s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons r l ih => exact ih (apply_spec hs r).1

/-- Theorem T7, the store: any permutation of any delivery folds to one store.
    No collision premise: the store keeps bodies, not identifiers. -/
theorem store_delivery_order {l l' : List Record} (p : l.Perm l') {s : mint.Store} (hs : Inv s) :
    l.foldl applyP s = l'.foldl applyP s := by
  induction p generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih (apply_spec hs x).1
  | swap x y t =>
    simp only [List.foldl_cons]
    rw [apply_comm hs y x]
  | trans _ _ ih1 ih2 => rw [ih1 hs, ih2 hs]

/-! ## The guarded fold, read back (RQ45 §8.1)

Each extracted function equals a model over the slots; the identifier is
`digestN`, computed per body, never a slot. -/

theorem search_any (L : U8 → Result Bool) (p : Nat → Bool)
    (stop : ∀ i, 64 ≤ i.val → L i = ok false)
    (step : ∀ i, i.val < 64 → L i = if p i.val then ok true else (i + 1#u8) >>= L) (i : U8) :
    L i = ok (anyFrom i.val p) := by
  by_cases hi : 64 ≤ i.val
  · rw [stop i hi, anyFrom_stop _ _ hi]
  · rw [search_loop L p true stop step (64 - i.val) i (by omega)]
    cases anyFrom i.val p <;> rfl

def clashP (s : mint.Store) (n : Digest) (i j : Nat) : Bool :=
  match cell s.slots i, cell s.slots j with
  | .Kept a, .Kept b => !decide (a.body = b.body) && decide (digestN n a.body < 64) &&
      decide (digestN n a.body = digestN n b.body)
  | _, _ => false

theorem clash_eq (s : mint.Store) (n : Digest) (i j : U8) :
    clash s n i j = ok (clashP s n i.val j.val) := by
  unfold clash clashP
  simp only [slot_eq, bind_tc_ok]
  cases cell s.slots i.val with
  | Vacant => rfl
  | Kept a =>
    cases cell s.slots j.val with
    | Vacant => rfl
    | Kept b =>
      obtain ⟨u, hu, uv⟩ := digest_eq n a.body
      obtain ⟨w, hw, wv⟩ := digest_eq n b.body
      simp only [hu, bind_tc_ok, same_body_eq]
      by_cases e : a.body = b.body
      · simp [e]
      · simp only [e, decide_false, Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and]
        by_cases l : u.val < 64
        · have : u < 64#u8 := by rw [u8_lt, v64]; exact l
          simp only [this, if_true, hw, bind_tc_ok, ← uv, ← wv, l, decide_true, Bool.true_and,
            Result.ok.injEq, decide_eq_decide]
          exact u8_eq u w
        · have : ¬ u < 64#u8 := by rw [u8_lt, v64]; exact l
          simp [this, ← uv, l]

def clashFromP (s : mint.Store) (n : Digest) (i : Nat) : Bool := anyFrom 0 (clashP s n i)

theorem clash_from_eq (s : mint.Store) (n : Digest) (i : U8) :
    clash_from s n i 0#u8 = ok (clashFromP s n i.val) := by
  have := search_any (clash_from s n i) (clashP s n i.val)
    (fun j h => by rw [clash_from, if_pos (ge_64 j h)])
    (fun j h => by rw [clash_from, if_neg (not_ge_64 j h)]; simp only [clash_eq, bind_tc_ok]) 0#u8
  rw [this, v0]; rfl

def markP (s : mint.Store) (n : Digest) (j k : Nat) : Bool :=
  match cell s.slots j with
  | .Kept x => decide (digestN n x.body = k)
  | .Vacant => false

/-- The ambiguous identifiers: those under which two unequal held bodies sit. -/
def collisionsT (s : mint.Store) (n : Digest) : Table :=
  tab (fun k => anyFrom 0 (fun j => markP s n j k && clashFromP s n j))

theorem collisions_from_eq (s : mint.Store) (n : Digest) : ∀ f (i : U8) (out : Table), i.val + f = 64 →
    collisions_from s n i out =
      ok (tab (fun k => cell out k || anyFrom i.val (fun j => clashFromP s n j && markP s n j k))) := by
  intro f
  induction f with
  | zero =>
    intro i out h
    rw [collisions_from, if_pos (ge_64 i (by omega))]
    congr 1
    rw [← tab_cell out]; apply tab_ext; intro k hk
    rw [tab_cell, anyFrom_stop _ _ (by omega), Bool.or_false]
  | succ f ih =>
    intro i out h
    have hi : i.val < 64 := by omega
    obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
    rw [collisions_from, if_neg (not_ge_64 i hi)]
    simp only [clash_from_eq, bind_tc_ok]
    have close : ∀ out1 : Table,
        (∀ k < 64, cell out1 k = (cell out k || (clashFromP s n i.val && markP s n i.val k))) →
        collisions_from s n j out1 =
          ok (tab (fun k => cell out k || anyFrom i.val (fun j => clashFromP s n j && markP s n j k))) := by
      intro out1 c1
      rw [ih j out1 (by omega)]
      congr 1; apply tab_ext; intro k hk
      rw [c1 k hk, anyFrom_step _ _ hi, jv]
      cases cell out k <;> cases clashFromP s n i.val && markP s n i.val k <;> simp
    cases c : clashFromP s n i.val
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok, hj]
      refine close out (fun k _ => ?_)
      simp only [c, Bool.false_and, Bool.or_false]
    · simp only [if_true, slot_eq, bind_tc_ok]
      cases e : cell s.slots i.val with
      | Vacant =>
        simp only [bind_tc_ok, hj]
        exact close out (fun k _ => by simp [markP, e, c])
      | Kept x =>
        obtain ⟨u, hu, uv⟩ := digest_eq n x.body
        simp only [hu, bind_tc_ok]
        by_cases l : u.val < 64
        · have : u < 64#u8 := by rw [u8_lt, v64]; exact l
          simp only [this, if_true, lift, bind_tc_ok, update_cast _ _ _ l, hj]
          refine close _ (fun k hk => ?_)
          rw [cell_tab _ hk, c]
          simp only [markP, e, ← uv, Bool.true_and]
          by_cases q : k = u.val
          · subst q; simp
          · simp [q, Ne.symm q]
        · have : ¬ u < 64#u8 := by rw [u8_lt, v64]; exact l
          simp only [this, if_false, bind_tc_ok, hj]
          refine close out (fun k hk => ?_)
          have : digestN n x.body ≠ k := by rw [← uv]; omega
          simp [markP, e, this, c]

theorem collisions_eq (s : mint.Store) (n : Digest) : collisions s n = ok (collisionsT s n) := by
  unfold collisions collisionsT
  rw [repeat_false, collisions_from_eq s n 64 0#u8 _ (by rw [v0]), v0]
  congr 1; apply tab_ext; intro k hk
  rw [emptyTable, cell_tab _ hk, Bool.false_or]
  unfold anyFrom; congr 1; funext j; simp only [Bool.and_comm (clashFromP s n j)]

def readyN (t : Table) (k : Nat) : Bool := decide (k < 64) && cell t k

def touchesP (s : mint.Store) (n : Digest) (D : Table) (pa pr : U8) (j : Nat) : Bool :=
  match cell s.slots j with
  | .Vacant => false
  | .Kept x => inScopeP x pa pr && (readyN D (digestN n x.body) ||
      match x.body.context with
      | .Successor p => readyN D p.val
      | _ => false)

theorem touches_eq (s : mint.Store) (n : Digest) (D : Table) (pa pr j : U8) :
    touches s n D pa pr j = ok (touchesP s n D pa pr j.val) := by
  unfold touches touchesP
  simp only [slot_eq, bind_tc_ok]
  cases cell s.slots j.val with
  | Vacant => rfl
  | Kept x =>
    simp only [in_scope_eq, bind_tc_ok]
    cases inScopeP x pa pr
    · rfl
    · obtain ⟨u, hu, uv⟩ := digest_eq n x.body
      simp only [if_true, hu, bind_tc_ok, ready_eq, Bool.true_and]
      have : readyP D u = readyN D (digestN n x.body) := by simp [readyP, readyN, uv]
      rw [this]
      cases readyN D (digestN n x.body)
      · simp only [Bool.false_eq_true, if_false, Bool.false_or]
        cases x.body.context <;> simp [readyP, readyN]
      · rfl

/-- A context is affected when a held body of it carries or names an ambiguous
    identifier (RQ45 §4.3, R12). -/
def affectedP (s : mint.Store) (n : Digest) (pa pr : U8) : Bool :=
  anyFrom 0 (touchesP s n (collisionsT s n) pa pr)

theorem affected_eq (s : mint.Store) (n : Digest) (pa pr : U8) :
    affected s n pa pr = ok (affectedP s n pa pr) := by
  unfold affected affectedP
  rw [collisions_eq, bind_tc_ok]
  have := search_any (touches_from s n (collisionsT s n) pa pr) (touchesP s n (collisionsT s n) pa pr)
    (fun j h => by rw [touches_from, if_pos (ge_64 j h)])
    (fun j h => by rw [touches_from, if_neg (not_ge_64 j h)]; simp only [touches_eq, bind_tc_ok]) 0#u8
  rw [this, v0]

def parentAtP (s : mint.Store) (n : Digest) (t : Table) (x : Stance) (p j : Nat) : Bool :=
  cell t j &&
    match cell s.slots j with
    | .Vacant => false
    | .Kept h => decide (digestN n h.body = p) && decide (h.body.party = x.body.party) &&
        decide (h.body.proposal = x.body.proposal) && !decide (h.body.operation = x.body.operation)

theorem parent_at_eq (s : mint.Store) (n : Digest) (t : Table) (x : Stance) (p j : U8)
    (hj : j.val < 64) : parent_at s n t x p j = ok (parentAtP s n t x p.val j.val) := by
  unfold parent_at parentAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 j hj), slot_eq]
  cases cell t j.val
  · rfl
  · simp only [if_true, Bool.true_and]
    cases cell s.slots j.val with
    | Vacant => rfl
    | Kept h =>
      obtain ⟨u, hu, uv⟩ := digest_eq n h.body
      simp only [hu, bind_tc_ok]
      by_cases e : u = p
      · have ev : digestN n h.body = p.val := by rw [← uv, e]
        simp only [e, if_true, ev, decide_true, Bool.true_and]
        by_cases e1 : h.body.party = x.body.party <;> by_cases e2 : h.body.proposal = x.body.proposal <;>
          simp [e1, e2, same_operation_eq]
      · have ev : ¬ digestN n h.body = p.val := fun q => e ((u8_eq _ _).mpr (by rw [uv, q]))
        simp [e, ev]

def parentP (s : mint.Store) (n : Digest) (t : Table) (x : Stance) (p : Nat) : Bool :=
  anyFrom 0 (parentAtP s n t x p)

theorem parent_from_eq (s : mint.Store) (n : Digest) (t : Table) (x : Stance) (p : U8) :
    parent_from s n t x p 0#u8 = ok (parentP s n t x p.val) := by
  have := search_any (parent_from s n t x p) (parentAtP s n t x p.val)
    (fun j h => by rw [parent_from, if_pos (ge_64 j h)])
    (fun j h => by
      rw [parent_from, if_neg (not_ge_64 j h)]; simp only [parent_at_eq _ _ _ _ _ _ h, bind_tc_ok]) 0#u8
  rw [this, v0]; rfl

/-- The admission rule, per body: a root, or a successor with an admitted
    held body of its predecessor's identifier, same party and proposal, the
    other operation. Any such body serves, so a collision admits both. -/
def admitsP (s : mint.Store) (n : Digest) (t : Table) (j : Nat) : Bool :=
  match cell s.slots j with
  | .Vacant => false
  | .Kept x =>
    match x.body.context with
    | .Legacy => false
    | .First => decide (x.body.operation = .Endorse)
    | .Successor p => decide (p.val < 64) && parentP s n t x p.val

theorem admits_eq (s : mint.Store) (n : Digest) (t : Table) (j : U8) :
    admits s n t j = ok (admitsP s n t j.val) := by
  unfold admits admitsP
  simp only [slot_eq, bind_tc_ok]
  cases cell s.slots j.val with
  | Vacant => rfl
  | Kept x =>
    simp only
    cases x.body.context with
    | Legacy => rfl
    | First => cases x.body.operation <;> rfl
    | Successor p =>
      simp only
      by_cases l : p.val < 64
      · have : p < 64#u8 := by rw [u8_lt, v64]; exact l
        simp only [this, if_true, parent_from_eq, l, decide_true, Bool.true_and]
      · have : ¬ p < 64#u8 := by rw [u8_lt, v64]; exact l
        simp [this, l]

def admitRoundP (s : mint.Store) (n : Digest) (t : Table) : Table := tab (admitsP s n t)

theorem admit_from_step (s : mint.Store) (n : Digest) (t : Table) (i : U8) (out : Table)
    (h : i.val < 64) :
    admit_from s n t i out = (i + 1#u8) >>= fun j =>
      admit_from s n t j (tab (fun k => if k = i.val then admitsP s n t k else cell out k)) := by
  rw [admit_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, admits_eq, update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

theorem admit_round_eq (s : mint.Store) (n : Digest) (t : Table) :
    admit_round s n t = ok (admitRoundP s n t) := by
  have loop := map_loop (fun i out => admit_from s n t i out) id (fun k _ => admitsP s n t k)
    (fun i out h => by rw [admit_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [admit_from_step _ _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold admit_round admitRoundP
  rw [loop]
  simp

def admitE (s : mint.Store) (n : Digest) (t : Table) : Nat → Table
  | 0 => t
  | m + 1 => if admitRoundP s n t = t then t else admitE s n (admitRoundP s n t) m

theorem admit_iterate_eq (s : mint.Store) (n : Digest) : ∀ m (fuel : U8) (t : Table), fuel.val = m →
    admit_iterate s n t fuel = ok (admitE s n t m) := by
  intro m
  induction m with
  | zero =>
    intro fuel t h
    have : fuel = 0#u8 := by rw [u8_eq, v0]; exact h
    rw [admit_iterate, if_pos this]; rfl
  | succ m ih =>
    intro fuel t h
    have hn : ¬ fuel = 0#u8 := by rw [u8_eq, v0]; omega
    obtain ⟨j, hj, hv⟩ := u8_pred fuel (by omega)
    rw [admit_iterate, if_neg hn]
    simp only [admit_round_eq, same_table_eq, bind_tc_ok, admitE]
    by_cases e : admitRoundP s n t = t
    · simp [e]
    · simp only [e, decide_false, Bool.false_eq_true, if_false, hj, bind_tc_ok]
      exact ih j _ (by omega)

theorem admitE_iter (s : mint.Store) (n : Digest) : ∀ m t, admitE s n t m = (admitRoundP s n)^[m] t := by
  intro m
  induction m with
  | zero => intro t; rfl
  | succ m ih =>
    intro t
    rw [admitE, Function.iterate_succ_apply]
    by_cases e : admitRoundP s n t = t
    · rw [if_pos e, e, Function.iterate_fixed e]
    · rw [if_neg e, ih]

/-- The rooted closure over the held bodies (RQ45 §8.1, A). -/
def admittedT (s : mint.Store) (n : Digest) : Table := (admitRoundP s n)^[64] emptyTable

theorem admitted_eq (s : mint.Store) (n : Digest) : admitted s n = ok (admittedT s n) := by
  unfold admitted admittedT
  rw [repeat_false, admit_iterate_eq s n 64 64#u8 _ v64, admitE_iter]

def childAtP (s : mint.Store) (t : Table) (target j : Nat) : Bool :=
  cell t j &&
    match cell s.slots j with
    | .Vacant => false
    | .Kept x =>
      match x.body.context with
      | .Successor p => decide (p.val = target)
      | _ => false

theorem child_at_eq (s : mint.Store) (t : Table) (target j : U8) (hj : j.val < 64) :
    child_at s t target j = ok (childAtP s t target.val j.val) := by
  unfold child_at childAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 j hj), slot_eq]
  cases cell t j.val
  · rfl
  · simp only [if_true, Bool.true_and]
    cases cell s.slots j.val with
    | Vacant => rfl
    | Kept x =>
      simp only
      cases x.body.context <;> simp [u8_eq]

def childP (s : mint.Store) (t : Table) (target : Nat) : Bool := anyFrom 0 (childAtP s t target)

theorem child_from_eq (s : mint.Store) (t : Table) (target : U8) :
    child_from s t target 0#u8 = ok (childP s t target.val) := by
  have := search_any (child_from s t target) (childAtP s t target.val)
    (fun j h => by rw [child_from, if_pos (ge_64 j h)])
    (fun j h => by
      rw [child_from, if_neg (not_ge_64 j h)]; simp only [child_at_eq _ _ _ _ h, bind_tc_ok]) 0#u8
  rw [this, v0]; rfl

/-- A head: admitted, of the scope, its identifier named by no admitted body. -/
def topAtP (s : mint.Store) (n : Digest) (t : Table) (pa pr : U8) (j : Nat) : Bool :=
  cell t j &&
    match cell s.slots j with
    | .Vacant => false
    | .Kept x => inScopeP x pa pr && !childP s t (digestN n x.body)

theorem top_at_eq (s : mint.Store) (n : Digest) (t : Table) (pa pr j : U8) (hj : j.val < 64) :
    top_at s n t pa pr j = ok (topAtP s n t pa pr j.val) := by
  unfold top_at topAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 j hj), slot_eq]
  cases cell t j.val
  · rfl
  · simp only [if_true, Bool.true_and]
    cases cell s.slots j.val with
    | Vacant => rfl
    | Kept x =>
      simp only [in_scope_eq, bind_tc_ok]
      cases inScopeP x pa pr
      · rfl
      · obtain ⟨u, hu, uv⟩ := digest_eq n x.body
        simp only [if_true, hu, bind_tc_ok, child_from_eq, uv, Bool.true_and]
        cases childP s t (digestN n x.body) <;> rfl

def topsT (s : mint.Store) (n : Digest) (t : Table) (pa pr : U8) : Table := tab (topAtP s n t pa pr)

theorem tops_from_eq (s : mint.Store) (n : Digest) (t : Table) (pa pr : U8) :
    tops_from s n t pa pr 0#u8 (Array.repeat 64#usize false) = ok (topsT s n t pa pr) := by
  have loop := map_loop (fun i out => tops_from s n t pa pr i out) id (fun k _ => topAtP s n t pa pr k)
    (fun i out h => by rw [tops_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by
      rw [tops_from]
      simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, top_at_eq _ _ _ _ _ i h, update_cast _ _ _ h]
      congr 1; funext j; congr 1
      apply tab_ext; intro k hk; split <;> simp_all)
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  rw [loop]
  simp [topsT]

theorem tops_eq (s : mint.Store) (n : Digest) (pa pr : U8) :
    tops s n pa pr = ok (topsT s n (admittedT s n) pa pr) := by
  unfold tops
  rw [admitted_eq, bind_tc_ok, tops_from_eq]

def memberAtP (s : mint.Store) (t : Table) (pa pr : U8) (j : Nat) : Bool :=
  cell t j &&
    match cell s.slots j with
    | .Vacant => false
    | .Kept x => inScopeP x pa pr

def memberP (s : mint.Store) (t : Table) (pa pr : U8) : Bool := anyFrom 0 (memberAtP s t pa pr)

theorem member_from_eq (s : mint.Store) (t : Table) (pa pr : U8) :
    member_from s t pa pr 0#u8 = ok (memberP s t pa pr) := by
  have := search_any (member_from s t pa pr) (memberAtP s t pa pr)
    (fun j h => by rw [member_from, if_pos (ge_64 j h)])
    (fun j h => by
      rw [member_from, if_neg (not_ge_64 j h)]
      have : member_at s t pa pr j = ok (memberAtP s t pa pr j.val) := by
        unfold member_at memberAtP
        simp only [lift, bind_tc_ok, index_cast _ _ (lt64 j h), slot_eq]
        cases cell t j.val
        · rfl
        · simp only [if_true, Bool.true_and]
          cases cell s.slots j.val with
          | Vacant => rfl
          | Kept x => exact in_scope_eq _ _ _
      simp only [this, bind_tc_ok]) 0#u8
  rw [this, v0]; rfl

def sameParentP : Context → Context → Bool
  | .First, .First => true
  | .Successor p, .Successor q => decide (p = q)
  | _, _ => false

def siblingsP (s : mint.Store) (t : Table) (pa pr : U8) (i j : Nat) : Bool :=
  !decide (i = j) && cell t i && cell t j &&
    match cell s.slots i, cell s.slots j with
    | .Kept a, .Kept b => inScopeP a pa pr && inScopeP b pa pr && sameParentP a.body.context b.body.context
    | _, _ => false

theorem siblings_eq (s : mint.Store) (t : Table) (pa pr i j : U8) (hi : i.val < 64) (hj : j.val < 64) :
    siblings s t pa pr i j = ok (siblingsP s t pa pr i.val j.val) := by
  unfold siblings siblingsP
  by_cases e : i = j
  · have : i.val = j.val := by rw [e]
    simp [e]
  · have ev : ¬ i.val = j.val := fun q => e ((u8_eq _ _).mpr q)
    simp only [e, if_false, ev, decide_false, Bool.not_false, Bool.true_and, lift, bind_tc_ok,
      index_cast _ _ (lt64 i hi), index_cast _ _ (lt64 j hj), slot_eq]
    cases cell t i.val
    · simp
    · cases cell t j.val
      · simp
      · simp only [if_true, Bool.true_and]
        cases cell s.slots i.val with
        | Vacant => rfl
        | Kept a =>
          cases cell s.slots j.val with
          | Vacant => rfl
          | Kept b =>
            simp only [in_scope_eq, bind_tc_ok]
            cases inScopeP a pa pr
            · rfl
            · cases inScopeP b pa pr
              · rfl
              · simp only [if_true, Bool.true_and]
                cases a.body.context <;> cases b.body.context <;> simp [same_parent, sameParentP, is_first]

/-- A fork: two admitted bodies of the scope, both roots or both naming one
    predecessor (RQ45 §3.1). -/
def forkP (s : mint.Store) (t : Table) (pa pr : U8) : Bool :=
  anyFrom 0 (fun i => anyFrom 0 (siblingsP s t pa pr i))

theorem forked_eq (s : mint.Store) (t : Table) (pa pr : U8) :
    forked s t pa pr = ok (forkP s t pa pr) := by
  have inner : ∀ i : U8, i.val < 64 →
      sibling_from s t pa pr i 0#u8 = ok (anyFrom 0 (siblingsP s t pa pr i.val)) := by
    intro i hi
    have := search_any (sibling_from s t pa pr i) (siblingsP s t pa pr i.val)
      (fun j h => by rw [sibling_from, if_pos (ge_64 j h)])
      (fun j h => by
        rw [sibling_from, if_neg (not_ge_64 j h)]; simp only [siblings_eq _ _ _ _ _ _ hi h, bind_tc_ok])
      0#u8
    rw [this, v0]
  unfold forked forkP
  have := search_any (fork_from s t pa pr) (fun i => anyFrom 0 (siblingsP s t pa pr i))
    (fun j h => by rw [fork_from, if_pos (ge_64 j h)])
    (fun j h => by rw [fork_from, if_neg (not_ge_64 j h)]; simp only [inner j h, bind_tc_ok]) 0#u8
  rw [this, v0]

def priorAtP (s : mint.Store) (pa pr : U8) (o : Operation) (j : Nat) : Bool :=
  match cell s.slots j with
  | .Vacant => false
  | .Kept x => legacyP x.body.context && inScopeP x pa pr && decide (x.body.operation = o)

def priorP (s : mint.Store) (pa pr : U8) (o : Operation) : Bool := anyFrom 0 (priorAtP s pa pr o)

theorem prior_from_eq (s : mint.Store) (pa pr : U8) (o : Operation) :
    prior_from s pa pr o 0#u8 = ok (priorP s pa pr o) := by
  have := search_any (prior_from s pa pr o) (priorAtP s pa pr o)
    (fun j h => by rw [prior_from, if_pos (ge_64 j h)])
    (fun j h => by
      rw [prior_from, if_neg (not_ge_64 j h)]
      have : prior_at s pa pr o j = ok (priorAtP s pa pr o j.val) := by
        unfold prior_at priorAtP
        simp only [slot_eq, bind_tc_ok]
        cases cell s.slots j.val with
        | Vacant => rfl
        | Kept x =>
          simp only [is_legacy_eq, bind_tc_ok]
          cases legacyP x.body.context
          · rfl
          · simp only [if_true, Bool.true_and, in_scope_eq, bind_tc_ok]
            cases inScopeP x pa pr <;> simp [same_operation_eq]
      simp only [this, bind_tc_ok]) 0#u8
  rw [this, v0]; rfl

def legacyRuleP (s : mint.Store) (pa pr : U8) : Outcome :=
  if priorP s pa pr .Endorse then
    if priorP s pa pr .Retract then .Unsettled else .Upheld
  else if priorP s pa pr .Retract then .Withdrawn else .Silent

theorem legacy_rule_eq (s : mint.Store) (pa pr : U8) : legacy_rule s pa pr = ok (legacyRuleP s pa pr) := by
  unfold legacy_rule legacyRuleP
  simp only [prior_from_eq, bind_tc_ok]
  cases priorP s pa pr .Endorse <;> cases priorP s pa pr .Retract <;> rfl

def firstFrom (t : Table) : Nat → Nat → Nat
  | 0, _ => 64
  | f + 1, i => if cell t i then i else firstFrom t f (i + 1)

theorem first_from_eq (t : Table) : ∀ f (i : U8), i.val + f = 64 →
    Gives (first_from t i) (firstFrom t f i.val) := by
  intro f
  induction f with
  | zero =>
    intro i h
    rw [first_from, if_pos (ge_64 i (by omega))]
    exact ⟨64#u8, rfl, rfl⟩
  | succ f ih =>
    intro i h
    have hi : i.val < 64 := by omega
    rw [first_from, if_neg (not_ge_64 i hi)]
    simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i hi), firstFrom]
    cases cell t i.val
    · obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
      simp only [Bool.false_eq_true, if_false, hj, bind_tc_ok]
      rw [← jv]; exact ih j (by omega)
    · exact gives_lit i

theorem any_from_eq (t : Table) (i : U8) : any_from t i = ok (anyFrom i.val (cell t)) :=
  search_any (any_from t) (cell t)
    (fun j h => by rw [any_from, if_pos (ge_64 j h)])
    (fun j h => by
      rw [any_from, if_neg (not_ge_64 j h)]
      simp only [lift, bind_tc_ok, index_cast _ _ (lt64 j h)]) i

theorem outcome_of_eq (o : Operation) : outcome_of o = ok (outcomeOf o) := by cases o <;> rfl

def u8N (k : Nat) : U8 := ⟨BitVec.ofNat 8 k⟩

theorem u8N_val (x : U8) : u8N x.val = x := by
  cases x; simp [u8N]

/-- The guarded outcome in the report's order (RQ45 §8.1, R20), over an
    admitted table `t`. -/
def guardedAt (s : mint.Store) (n : Digest) (t : Table) (pa pr : U8) : Guarded :=
  if affectedP s n pa pr then .Blocked .DigestCollision
  else if forkP s t pa pr then .Blocked .GrammarInvariantFailure
  else if memberP s t pa pr then
    if 64 ≤ firstFrom (topsT s n t pa pr) 64 0 then .Blocked .TopologyInvariantFailure
    else if anyFrom (firstFrom (topsT s n t pa pr) 64 0 + 1) (cell (topsT s n t pa pr)) then
      .Blocked .TopologyInvariantFailure
    else
      match cell s.slots (firstFrom (topsT s n t pa pr) 64 0) with
      | .Vacant => .Blocked .TopologyInvariantFailure
      | .Kept x => .Clean (outcomeOf x.body.operation) (some (u8N (firstFrom (topsT s n t pa pr) 64 0)))
  else .Clean (legacyRuleP s pa pr) none

def guardedT (s : mint.Store) (n : Digest) (pa pr : U8) : Guarded :=
  guardedAt s n (admittedT s n) pa pr

theorem guarded_eq (s : mint.Store) (n : Digest) (pa pr : U8) :
    guarded s n pa pr = ok (guardedT s n pa pr) := by
  unfold guarded guardedT guardedAt
  rw [affected_eq, bind_tc_ok]
  cases affectedP s n pa pr
  · simp only [Bool.false_eq_true, if_false, admitted_eq, bind_tc_ok, forked_eq]
    cases forkP s (admittedT s n) pa pr
    · simp only [Bool.false_eq_true, if_false, member_from_eq, bind_tc_ok]
      cases memberP s (admittedT s n) pa pr
      · simp [legacy_rule_eq]
      · simp only [if_true, tops_from_eq, bind_tc_ok]
        obtain ⟨h, hh, hv⟩ := first_from_eq (topsT s n (admittedT s n) pa pr) 64 0#u8 (by rw [v0])
        rw [v0] at hv
        rw [hh, bind_tc_ok, ← hv]
        by_cases l : 64 ≤ h.val
        · simp [ge_64 _ l, l]
        · simp only [not_ge_64 h (by omega), if_false, l]
          obtain ⟨j, hj, jv⟩ := u8_succ h (by omega)
          rw [hj, bind_tc_ok, any_from_eq, jv]
          cases anyFrom (h.val + 1) (cell (topsT s n (admittedT s n) pa pr))
          · simp only [Bool.false_eq_true, if_false, slot_eq, bind_tc_ok]
            cases cell s.slots h.val with
            | Vacant => rfl
            | Kept x => simp [outcome_of_eq, u8N_val]
          · rfl
    · rfl
  · rfl

def positiveP : Guarded → Bool
  | .Clean .Upheld _ => true
  | _ => false

theorem positive_eq (g : Guarded) : positive g = ok (positiveP g) := by
  rcases g with ⟨o, _⟩ | c
  · cases o <;> rfl
  · rfl

/-! ## The guarded fold, as a statement about bodies

`Adm` is the least rooted set of held bodies; the extracted closure computes
it slot by slot, whatever the digest, so a collision admits every body under
the ambiguous identifier. The rest of the fold is read back in the same terms. -/

def Scope (x : Body) (pa pr : U8) : Prop := x.party = pa ∧ x.proposal = pr

inductive Adm (s : mint.Store) (n : Digest) : Body → Prop
  | root {x : Body} : Held s x → x.context = .First → x.operation = .Endorse → Adm s n x
  | step {x h : Body} {p : U8} : Held s x → x.context = .Successor p → p.val < 64 → Adm s n h →
      digestN n h = p.val → h.party = x.party → h.proposal = x.proposal →
      h.operation ≠ x.operation → Adm s n x

theorem adm_held {s : mint.Store} {n : Digest} {x : Body} (h : Adm s n x) : Held s x := by
  cases h with
  | root hx => exact hx
  | step hx => exact hx

theorem stance_eta (y : Stance) : y = ⟨y.body⟩ := rfl

theorem scope_iff (x : Body) (pa pr : U8) : inScopeP ⟨x⟩ pa pr = true ↔ Scope x pa pr := by
  simp [inScopeP, Scope]

theorem admits_mono (s : mint.Store) (n : Digest) {t t' : Table} (le : Le t t') (j : Nat)
    (h : admitsP s n t j = true) : admitsP s n t' j = true := by
  unfold admitsP at h ⊢
  split at h
  · cases h
  · rename_i x _
    split at h
    · cases h
    · exact h
    · rename_i p _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      refine ⟨h.1, ?_⟩
      obtain ⟨i, _, hi, e⟩ := anyFrom_true.mp h.2
      simp only [parentAtP, Bool.and_eq_true] at e
      exact anyFrom_true.mpr ⟨i, Nat.zero_le _, hi, by simp [parentAtP, le i hi e.1, e.2]⟩

theorem admit_monotone (s : mint.Store) (n : Digest) : Monotone (admitRoundP s n) := by
  intro t t' le k hk c
  simp only [admitRoundP, cell_tab _ hk] at c ⊢
  exact admits_mono s n le k c

theorem admitted_fixpoint (s : mint.Store) (n : Digest) :
    admitRoundP s n (admittedT s n) = admittedT s n :=
  iter_fixpoint _ (admit_monotone s n)

def IB (s : mint.Store) (n : Digest) (m : Nat) : Table := (admitRoundP s n)^[m] emptyTable

theorem IB_succ (s : mint.Store) (n : Digest) (m : Nat) : IB s n (m + 1) = admitRoundP s n (IB s n m) :=
  Function.iterate_succ_apply' _ _ _

/-- What one admission round asserts of slot `j`, in terms of bodies. -/
theorem admits_cases {s : mint.Store} {n : Digest} {t : Table} {j : Nat} (h : admitsP s n t j = true) :
    ∃ x, cell s.slots j = .Kept ⟨x⟩ ∧
      ((x.context = .First ∧ x.operation = .Endorse) ∨
        ∃ p i y, x.context = .Successor p ∧ p.val < 64 ∧ i < 64 ∧ cell t i = true ∧
          cell s.slots i = .Kept ⟨y⟩ ∧ digestN n y = p.val ∧ y.party = x.party ∧
          y.proposal = x.proposal ∧ y.operation ≠ x.operation) := by
  unfold admitsP at h
  split at h
  · cases h
  · rename_i x hx
    refine ⟨x.body, by rw [hx], ?_⟩
    split at h
    · cases h
    · rename_i c; exact Or.inl ⟨c, by simpa using h⟩
    · rename_i p c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨i, _, hi, e⟩ := anyFrom_true.mp h.2
      simp only [parentAtP, Bool.and_eq_true] at e
      obtain ⟨ti, m⟩ := e
      split at m
      · cases m
      · rename_i y hy
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at m
        exact Or.inr ⟨p, i, y.body, c, h.1, hi, ti, by rw [hy], m.1.1.1, m.1.1.2, m.1.2, m.2⟩

/-- The extracted closure is `Adm`, slot by slot. -/
theorem admitted_iff (s : mint.Store) (n : Digest) {j : Nat} (hj : j < 64) :
    cell (admittedT s n) j = true ↔ ∃ x, cell s.slots j = .Kept ⟨x⟩ ∧ Adm s n x := by
  constructor
  · have sound : ∀ m j, j < 64 → cell (IB s n m) j = true →
        ∃ x, cell s.slots j = .Kept ⟨x⟩ ∧ Adm s n x := by
      intro m
      induction m with
      | zero => intro j hj c; simp [IB, emptyTable, cell_tab _ hj] at c
      | succ m ih =>
        intro j hj c
        rw [IB_succ] at c
        simp only [admitRoundP, cell_tab _ hj] at c
        obtain ⟨x, hx, r⟩ := admits_cases c
        refine ⟨x, hx, ?_⟩
        rcases r with ⟨c1, c2⟩ | ⟨p, i, y, c1, hp, hi, ti, hy, d, e1, e2, e3⟩
        · exact .root ⟨j, hj, hx⟩ c1 c2
        · obtain ⟨y', hy', ay⟩ := ih i hi ti
          rw [hy] at hy'; cases hy'
          exact .step ⟨j, hj, hx⟩ c1 hp ay d e1 e2 e3
    exact sound 64 j hj
  · rintro ⟨x, hx, a⟩
    induction a generalizing j with
    | root _ c o =>
      rw [← admitted_fixpoint]
      simp [admitRoundP, cell_tab _ hj, admitsP, hx, c, o]
    | step _ c hp ah d e1 e2 e3 ih =>
      rename_i h p
      obtain ⟨i, hi, hh⟩ := adm_held ah
      have ti := ih hi hh
      rw [← admitted_fixpoint]
      simp only [admitRoundP, cell_tab _ hj, admitsP, hx, c, hp, decide_true, Bool.true_and]
      exact anyFrom_true.mpr ⟨i, Nat.zero_le _, hi, by simp [parentAtP, ti, hh, d, e1, e2, e3]⟩

theorem admitted_held {s : mint.Store} {n : Digest} {x : Body} (a : Adm s n x) :
    ∃ j < 64, cell s.slots j = .Kept ⟨x⟩ ∧ cell (admittedT s n) j = true := by
  obtain ⟨j, hj, hx⟩ := adm_held a
  exact ⟨j, hj, hx, (admitted_iff s n hj).mpr ⟨x, hx, a⟩⟩

/-- `k` is named by an admitted body. -/
def Named (s : mint.Store) (n : Digest) (k : Nat) : Prop :=
  ∃ y p, Adm s n y ∧ y.context = .Successor p ∧ p.val = k

/-- A head: admitted, of the scope, its identifier named by no admitted body. -/
def Top (s : mint.Store) (n : Digest) (pa pr : U8) (x : Body) : Prop :=
  Adm s n x ∧ Scope x pa pr ∧ ¬ Named s n (digestN n x)

def LinkedB (s : mint.Store) (n : Digest) (pa pr : U8) : Prop := ∃ x, Adm s n x ∧ Scope x pa pr

/-- Two unequal held bodies under one identifier of the domain. -/
def Amb (s : mint.Store) (n : Digest) (k : Nat) : Prop :=
  ∃ x y, Held s x ∧ Held s y ∧ x ≠ y ∧ digestN n x = k ∧ digestN n y = k ∧ k < 64

def Affected (s : mint.Store) (n : Digest) (pa pr : U8) : Prop :=
  ∃ z, Held s z ∧ Scope z pa pr ∧
    (Amb s n (digestN n z) ∨ ∃ p, z.context = .Successor p ∧ Amb s n p.val)

def Fork (s : mint.Store) (n : Digest) (pa pr : U8) : Prop :=
  ∃ x y, x ≠ y ∧ Adm s n x ∧ Adm s n y ∧ Scope x pa pr ∧ Scope y pa pr ∧
    sameParentP x.context y.context = true

theorem child_iff (s : mint.Store) (n : Digest) (k : Nat) :
    childP s (admittedT s n) k = true ↔ Named s n k := by
  unfold childP
  rw [anyFrom_true]
  constructor
  · rintro ⟨i, _, hi, e⟩
    simp only [childAtP, Bool.and_eq_true] at e
    obtain ⟨ti, m⟩ := e
    obtain ⟨y, hy, ay⟩ := (admitted_iff s n hi).mp ti
    rw [hy] at m
    simp only at m
    split at m
    · rename_i p c; exact ⟨y, p, ay, c, by simpa using m⟩
    · cases m
  · rintro ⟨y, p, ay, c, e⟩
    obtain ⟨i, hi, hy, ti⟩ := admitted_held ay
    exact ⟨i, Nat.zero_le _, hi, by simp [childAtP, ti, hy, c, e]⟩

theorem top_iff (s : mint.Store) (n : Digest) (pa pr : U8) {j : Nat} (hj : j < 64) :
    cell (topsT s n (admittedT s n) pa pr) j = true ↔
      ∃ x, cell s.slots j = .Kept ⟨x⟩ ∧ Top s n pa pr x := by
  simp only [topsT, cell_tab _ hj, topAtP]
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ti, m⟩ := h
    obtain ⟨x, hx, ax⟩ := (admitted_iff s n hj).mp ti
    rw [hx] at m
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at m
    refine ⟨x, hx, ax, (scope_iff _ _ _).mp m.1, fun nm => ?_⟩
    rw [(child_iff s n _).mpr nm] at m; cases m.2
  · rintro ⟨x, hx, ax, sx, nx⟩
    have ti := (admitted_iff s n hj).mpr ⟨x, hx, ax⟩
    have : childP s (admittedT s n) (digestN n x) = false := by
      cases e : childP s (admittedT s n) (digestN n x)
      · rfl
      · exact absurd ((child_iff s n _).mp e) nx
    simp [ti, hx, (scope_iff _ _ _).mpr sx, this]

theorem member_iff (s : mint.Store) (n : Digest) (pa pr : U8) :
    memberP s (admittedT s n) pa pr = true ↔ LinkedB s n pa pr := by
  unfold memberP
  rw [anyFrom_true]
  constructor
  · rintro ⟨j, _, hj, e⟩
    simp only [memberAtP, Bool.and_eq_true] at e
    obtain ⟨x, hx, ax⟩ := (admitted_iff s n hj).mp e.1
    have m := e.2
    rw [hx] at m
    exact ⟨x, ax, (scope_iff _ _ _).mp m⟩
  · rintro ⟨x, ax, sx⟩
    obtain ⟨j, hj, hx, tj⟩ := admitted_held ax
    exact ⟨j, Nat.zero_le _, hj, by simp [memberAtP, tj, hx, (scope_iff _ _ _).mpr sx]⟩

theorem collisions_iff (s : mint.Store) (n : Digest) {k : Nat} (hk : k < 64) :
    cell (collisionsT s n) k = true ↔ Amb s n k := by
  simp only [collisionsT, cell_tab _ hk]
  rw [anyFrom_true]
  constructor
  · rintro ⟨j, _, hj, e⟩
    simp only [Bool.and_eq_true] at e
    obtain ⟨mk, c⟩ := e
    obtain ⟨i, _, hi, ci⟩ := anyFrom_true.mp c
    simp only [clashP] at ci
    split at ci
    · rename_i a b ha hb
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at ci
      simp only [markP, ha, decide_eq_true_eq] at mk
      exact ⟨a.body, b.body, ⟨j, hj, by rw [ha]⟩, ⟨i, hi, by rw [hb]⟩, ci.1.1, mk,
        by rw [← ci.2, mk], by rw [← mk]; exact ci.1.2⟩
    · cases ci
  · rintro ⟨x, y, ⟨j, hj, hx⟩, ⟨i, hi, hy⟩, ne, dx, dy, lk⟩
    refine ⟨j, Nat.zero_le _, hj, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨by simp [markP, hx, dx], anyFrom_true.mpr ⟨i, Nat.zero_le _, hi, ?_⟩⟩
    simp [clashP, hx, hy, ne, dx, dy, lk]

theorem affected_iff (s : mint.Store) (n : Digest) (pa pr : U8) :
    affectedP s n pa pr = true ↔ Affected s n pa pr := by
  unfold affectedP
  rw [anyFrom_true]
  have rd : ∀ k, readyN (collisionsT s n) k = true ↔ Amb s n k := by
    intro k
    simp only [readyN, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨lk, c⟩; exact (collisions_iff s n lk).mp c
    · rintro ⟨x, y, hx, hy, ne, dx, dy, lk⟩
      exact ⟨lk, (collisions_iff s n lk).mpr ⟨x, y, hx, hy, ne, dx, dy, lk⟩⟩
  constructor
  · rintro ⟨j, _, hj, e⟩
    simp only [touchesP] at e
    split at e
    · cases e
    · rename_i z hz
      simp only [Bool.and_eq_true, Bool.or_eq_true] at e
      refine ⟨z.body, ⟨j, hj, by rw [hz]⟩, (scope_iff _ _ _).mp e.1, ?_⟩
      rcases e.2 with q | q
      · exact Or.inl ((rd _).mp q)
      · split at q
        · rename_i p c; exact Or.inr ⟨p, c, (rd _).mp q⟩
        · cases q
  · rintro ⟨z, ⟨j, hj, hz⟩, sz, q⟩
    refine ⟨j, Nat.zero_le _, hj, ?_⟩
    simp only [touchesP, hz, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨(scope_iff _ _ _).mpr sz, ?_⟩
    rcases q with q | ⟨p, c, q⟩
    · exact Or.inl ((rd _).mpr q)
    · exact Or.inr (by simp only [c]; exact (rd _).mpr q)

/-- Two slots of a canonical store holding one body are one slot. -/
theorem canon_slot {s : mint.Store} (hc : Canon s) {i j : Nat} (hi : i < 64) (hj : j < 64) {x : Body}
    (ei : cell s.slots i = .Kept ⟨x⟩) (ej : cell s.slots j = .Kept ⟨x⟩) : i = j := by
  obtain ⟨L, sL, _, rfl⟩ := hc
  rw [cell_ofList L hi] at ei
  rw [cell_ofList L hj] at ej
  cases qi : L[i]? with
  | none => rw [qi] at ei; cases ei
  | some a =>
    cases qj : L[j]? with
    | none => rw [qj] at ej; cases ej
    | some b =>
      rw [qi] at ei; rw [qj] at ej
      cases ei; cases ej
      rcases Nat.lt_trichotomy i j with l | e | l
      · have := sorted_get sL l qi qj; omega
      · exact e
      · have := sorted_get sL l qj qi; omega

theorem fork_iff {s : mint.Store} (hc : Canon s) (n : Digest) (pa pr : U8) :
    forkP s (admittedT s n) pa pr = true ↔ Fork s n pa pr := by
  unfold forkP
  rw [anyFrom_true]
  constructor
  · rintro ⟨i, _, hi, e⟩
    obtain ⟨j, _, hj, f⟩ := anyFrom_true.mp e
    simp only [siblingsP, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at f
    obtain ⟨⟨⟨ne, ti⟩, tj⟩, m⟩ := f
    obtain ⟨x, hx, ax⟩ := (admitted_iff s n hi).mp ti
    obtain ⟨y, hy, ay⟩ := (admitted_iff s n hj).mp tj
    rw [hx, hy] at m
    simp only [Bool.and_eq_true] at m
    refine ⟨x, y, fun q => ne (canon_slot hc hi hj hx (q ▸ hy)), ax, ay,
      (scope_iff _ _ _).mp m.1.1, (scope_iff _ _ _).mp m.1.2, m.2⟩
  · rintro ⟨x, y, ne, ax, ay, sx, sy, sp⟩
    obtain ⟨i, hi, hx, ti⟩ := admitted_held ax
    obtain ⟨j, hj, hy, tj⟩ := admitted_held ay
    have ij : i ≠ j := fun q => by subst q; rw [hx] at hy; cases hy; exact ne rfl
    refine ⟨i, Nat.zero_le _, hi, anyFrom_true.mpr ⟨j, Nat.zero_le _, hj, ?_⟩⟩
    simp [siblingsP, ij, ti, tj, hx, hy, (scope_iff _ _ _).mpr sx, (scope_iff _ _ _).mpr sy, sp]

/-! ## Determinacy, and what a collision is needed for (RQ45 §3.1, T4 to T6)

The two obligations a grammar or version extension must re-prove: one root
body per context, one opposite-operation successor body per predecessor. Under
them a context no collision touches has no fork and, once linked, exactly one
head; so both later guards of the fold are unreachable there. -/

/-- Root determinacy: a context has one root body. -/
theorem root_det {x y : Body} (cx : x.context = .First) (cy : y.context = .First)
    (ox : x.operation = .Endorse) (oy : y.operation = .Endorse) (pa : x.party = y.party)
    (pr : x.proposal = y.proposal) : x = y :=
  body_ext pa pr (by rw [ox, oy]) (by rw [cx, cy])

/-- Successor determinacy: a predecessor has one opposite-operation successor
    body in its context. Proved over `Body` by `body_ext`; `one_successor` is
    its slot form on a `View`. -/
theorem succ_det {x y e : Body} (c : x.context = y.context) (pa : x.party = y.party)
    (pr : x.proposal = y.proposal) (ox : e.operation ≠ x.operation)
    (oy : e.operation ≠ y.operation) : x = y :=
  body_ext pa pr (other_op (Ne.symm ox) (Ne.symm oy)) c

theorem adm_succ {s : mint.Store} {n : Digest} {x : Body} {p : U8} (a : Adm s n x)
    (c : x.context = .Successor p) :
    ∃ h, Adm s n h ∧ digestN n h = p.val ∧ p.val < 64 ∧ h.party = x.party ∧
      h.proposal = x.proposal ∧ h.operation ≠ x.operation := by
  cases a with
  | root _ c' => rw [c] at c'; cases c'
  | step _ c' hp ah d e1 e2 e3 =>
    rw [c] at c'; cases c'
    exact ⟨_, ah, d, hp, e1, e2, e3⟩

theorem adm_first {s : mint.Store} {n : Digest} {x : Body} (a : Adm s n x)
    (c : x.context = .First) : x.operation = .Endorse := by
  cases a with
  | root _ _ o => exact o
  | step _ c' => rw [c] at c'; cases c'

/-- Outside a collision a named identifier of the scope is one held body. -/
theorem unamb {s : mint.Store} {n : Digest} {pa pr : U8} (na : ¬ Affected s n pa pr) {z : Body}
    (hz : Held s z) (sz : Scope z pa pr) {k : Nat}
    (hk : digestN n z = k ∨ ∃ p, z.context = .Successor p ∧ p.val = k) (lk : k < 64) {h h' : Body}
    (hh : Held s h) (hh' : Held s h') (d : digestN n h = k) (d' : digestN n h' = k) : h = h' := by
  by_contra ne
  apply na
  refine ⟨z, hz, sz, ?_⟩
  rcases hk with e | ⟨p, c, e⟩
  · exact Or.inl ⟨h, h', hh, hh', ne, by rw [d, e], by rw [d', e], by rw [e]; exact lk⟩
  · exact Or.inr ⟨p, c, h, h', hh, hh', ne, by rw [d, e], by rw [d', e], by rw [e]; exact lk⟩

/-- The premise of T6 (RQ45 §3.1): in the baseline grammar a fork needs a
    collision. The report's T5, head uniqueness in a fork-capable grammar, is
    deferred with that grammar. -/
theorem fork_needs_collision {s : mint.Store} {n : Digest} {pa pr : U8} (f : Fork s n pa pr) :
    Affected s n pa pr := by
  by_contra na
  obtain ⟨x, y, ne, ax, ay, ⟨px, rx⟩, ⟨py, ry⟩, sp⟩ := f
  cases cx : x.context with
  | Legacy => rw [cx] at sp; cases sp
  | First =>
    cases cy : y.context with
    | First =>
      exact ne (root_det cx cy (adm_first ax cx) (adm_first ay cy) (by rw [px, py]) (by rw [rx, ry]))
    | _ => rw [cx, cy] at sp; cases sp
  | Successor p =>
    cases cy : y.context with
    | Successor q =>
      rw [cx, cy] at sp
      simp only [sameParentP, decide_eq_true_eq] at sp
      subst sp
      obtain ⟨h, ah, dh, lp, h1, h2, h3⟩ := adm_succ ax cx
      obtain ⟨h', ah', dh', _, h1', h2', h3'⟩ := adm_succ ay cy
      have e : h = h' := unamb na (adm_held ax) ⟨px, rx⟩ (Or.inr ⟨p, cx, rfl⟩) lp
        (adm_held ah) (adm_held ah') dh dh'
      subst e
      exact ne (succ_det (by rw [cx, cy]) (by rw [px, py]) (by rw [rx, ry]) h3 h3')
    | _ => rw [cx, cy] at sp; cases sp

def Child (s : mint.Store) (n : Digest) (a c : Body) : Prop :=
  Adm s n c ∧ ∃ p, c.context = .Successor p ∧ p.val = digestN n a

inductive AncB (s : mint.Store) (n : Digest) : Body → Body → Prop
  | refl (x : Body) : AncB s n x x
  | step {a b c : Body} : AncB s n a b → Child s n b c → AncB s n a c

theorem anc_split {s : mint.Store} {n : Digest} {a b : Body} (h : AncB s n a b) :
    b = a ∨ ∃ c, Child s n a c ∧ AncB s n c b := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ ch ih =>
    rcases ih with rfl | ⟨d, cd, ad⟩
    · exact Or.inr ⟨_, ch, .refl _⟩
    · exact Or.inr ⟨d, cd, .step ad ch⟩

theorem anc_root {s : mint.Store} {n : Digest} {a b : Body} (h : AncB s n a b)
    (f : b.context = .First) : a = b := by
  cases h with
  | refl => rfl
  | step _ ch =>
    obtain ⟨_, p, c, _⟩ := ch
    rw [f] at c; cases c

/-- A child of an admitted body of the scope is of the scope, and its parent. -/
theorem child_parent {s : mint.Store} {n : Digest} {pa pr : U8} (na : ¬ Affected s n pa pr)
    {a c : Body} (aa : Adm s n a) (sa : Scope a pa pr) (ch : Child s n a c) :
    Scope c pa pr ∧ a.operation ≠ c.operation := by
  obtain ⟨ac, p, cc, e⟩ := ch
  obtain ⟨h, ah, dh, lp, h1, h2, h3⟩ := adm_succ ac cc
  have eq : h = a := unamb na (adm_held aa) sa (Or.inl e.symm) lp (adm_held ah) (adm_held aa) dh e.symm
  subst eq
  exact ⟨⟨by rw [← h1, sa.1], by rw [← h2, sa.2]⟩, h3⟩

/-- Comparability: the admitted bodies of an unaffected scope form one chain. -/
theorem compareB {s : mint.Store} {n : Digest} {pa pr : U8} (na : ¬ Affected s n pa pr) {x : Body}
    (ax : Adm s n x) : Scope x pa pr → ∀ y, Adm s n y → Scope y pa pr → AncB s n x y ∨ AncB s n y x := by
  induction ax with
  | root hx cx ox =>
    rename_i x
    intro sx y ay sy
    induction ay with
    | root _ cy oy =>
      exact Or.inl (by rw [root_det cx cy ox oy (by rw [sx.1, sy.1]) (by rw [sx.2, sy.2])]; exact .refl _)
    | step hy cy hp ah d e1 e2 e3 ih =>
      rename_i y h p
      have sh : Scope h pa pr := ⟨by rw [e1, sy.1], by rw [e2, sy.2]⟩
      have ch : Child s n h y := ⟨.step hy cy hp ah d e1 e2 e3, p, cy, d.symm⟩
      rcases ih sh with q | q
      · exact Or.inl (.step q ch)
      · rw [anc_root q cx] at ch; exact Or.inl (.step (.refl _) ch)
  | step hx cx hp ah d e1 e2 e3 ih =>
    rename_i x h p
    intro sx y ay sy
    have sh : Scope h pa pr := ⟨by rw [e1, sx.1], by rw [e2, sx.2]⟩
    have ax : Adm s n x := .step hx cx hp ah d e1 e2 e3
    have chx : Child s n h x := ⟨ax, p, cx, d.symm⟩
    rcases ih sh y ay sy with q | q
    · rcases anc_split q with e | ⟨c, cc, ac⟩
      · subst e; exact Or.inr (.step (.refl _) chx)
      · obtain ⟨sc, oc⟩ := child_parent na ah sh cc
        obtain ⟨_, p', cc', e'⟩ := cc
        have pp : p' = p := (u8_eq _ _).mpr (by rw [e', ← d])
        subst pp
        have xc : x = c := succ_det (by rw [cx, cc']) (by rw [sx.1, sc.1]) (by rw [sx.2, sc.2]) e3 oc
        subst xc
        exact Or.inl ac
    · exact Or.inr (.step q chx)

/-- At most one head in an unaffected scope. -/
theorem top_unique {s : mint.Store} {n : Digest} {pa pr : U8} (na : ¬ Affected s n pa pr) {x y : Body}
    (tx : Top s n pa pr x) (ty : Top s n pa pr y) : x = y := by
  obtain ⟨ax, sx, ux⟩ := tx
  obtain ⟨ay, sy, uy⟩ := ty
  rcases compareB na ax sx y ay sy with q | q
  · rcases anc_split q with e | ⟨c, ⟨ac, p, cc, e⟩, _⟩
    · exact e.symm
    · exact absurd ⟨c, p, ac, cc, e⟩ ux
  · rcases anc_split q with e | ⟨c, ⟨ac, p, cc, e⟩, _⟩
    · exact e
    · exact absurd ⟨c, p, ac, cc, e⟩ uy

def InRound (s : mint.Store) (n : Digest) (m : Nat) (x : Body) : Prop :=
  ∃ j < 64, cell s.slots j = .Kept ⟨x⟩ ∧ cell (IB s n m) j = true

/-- A child is admitted strictly after its parent. -/
theorem child_later {s : mint.Store} {n : Digest} {pa pr : U8} (na : ¬ Affected s n pa pr) {a c : Body}
    (aa : Adm s n a) (sa : Scope a pa pr) (ch : Child s n a c) {m : Nat} (r : InRound s n (m + 1) c) :
    InRound s n m a := by
  obtain ⟨j, hj, hc, t⟩ := r
  rw [IB_succ] at t
  simp only [admitRoundP, cell_tab _ hj] at t
  obtain ⟨x, hx, q⟩ := admits_cases t
  rw [hc] at hx; cases hx
  obtain ⟨_, p, cc, e⟩ := ch
  rcases q with ⟨cf, _⟩ | ⟨p', i, y, cp, lp, hi, ti, hy, d, _, _, _⟩
  · rw [cc] at cf; cases cf
  · rw [cc] at cp; cases cp
    have ya : y = a := unamb na (adm_held aa) sa (Or.inl e.symm) lp ⟨i, hi, hy⟩ (adm_held aa) d e.symm
    subst ya
    exact ⟨i, hi, hy, ti⟩

theorem IB_64 (s : mint.Store) (n : Digest) : IB s n 64 = admittedT s n := rfl

/-- Head existence: a linked unaffected scope has a head. -/
theorem top_exists {s : mint.Store} {n : Digest} {pa pr : U8} (na : ¬ Affected s n pa pr)
    (l : LinkedB s n pa pr) : ∃ x, Top s n pa pr x := by
  have walk : ∀ f m, m + f = 64 → ∀ x, Adm s n x → Scope x pa pr → ¬ InRound s n m x →
      ∃ t, Top s n pa pr t := by
    intro f
    induction f with
    | zero =>
      intro m hm x ax _ nr
      rw [show m = 64 by omega] at nr
      obtain ⟨j, hj, hx, t⟩ := admitted_held ax
      exact absurd ⟨j, hj, hx, by rw [IB_64]; exact t⟩ nr
    | succ f ih =>
      intro m hm x ax sx nr
      by_cases nm : Named s n (digestN n x)
      · obtain ⟨y, p, ay, cy, e⟩ := nm
        have ch : Child s n x y := ⟨ay, p, cy, e⟩
        obtain ⟨sy, _⟩ := child_parent na ax sx ch
        exact ih (m + 1) (by omega) y ay sy (fun r => nr (child_later na ax sx ch r))
      · exact ⟨x, ax, sx, nm⟩
  obtain ⟨x, ax, sx⟩ := l
  refine walk 64 0 rfl x ax sx ?_
  rintro ⟨j, hj, _, t⟩
  simp [IB, emptyTable, cell_tab _ hj] at t

theorem firstFrom_at (t : Table) {j : Nat} (hj : j < 64) (tj : cell t j = true) :
    ∀ f i, i + f = 64 → i ≤ j → (∀ k, i ≤ k → k < j → cell t k = false) → firstFrom t f i = j := by
  intro f
  induction f with
  | zero => intro i h ij _; omega
  | succ f ih =>
    intro i h ij below
    simp only [firstFrom]
    rcases Nat.eq_or_lt_of_le ij with e | l
    · subst e; simp [tj]
    · rw [below i (Nat.le_refl _) l]
      simp only [Bool.false_eq_true, if_false]
      exact ih (i + 1) (by omega) (by omega) (fun k a b => below k (by omega) b)

/-- The guarded fold on an unaffected scope of a canonical store: the legacy
    rule when nothing is linked, else the sole head's operation and slot. -/
theorem guarded_clean {s : mint.Store} (hc : Canon s) (n : Digest) (pa pr : U8)
    (na : ¬ Affected s n pa pr) :
    (¬ LinkedB s n pa pr → guardedT s n pa pr = .Clean (legacyRuleP s pa pr) none) ∧
    ∀ x, Top s n pa pr x → ∃ j < 64, cell s.slots j = .Kept ⟨x⟩ ∧
      guardedT s n pa pr = .Clean (outcomeOf x.operation) (some (u8N j)) := by
  have a0 : affectedP s n pa pr = false := by
    cases e : affectedP s n pa pr
    · rfl
    · exact absurd ((affected_iff s n pa pr).mp e) na
  have f0 : forkP s (admittedT s n) pa pr = false := by
    cases e : forkP s (admittedT s n) pa pr
    · rfl
    · exact absurd (fork_needs_collision ((fork_iff hc n pa pr).mp e)) na
  refine ⟨fun nl => ?_, fun x tx => ?_⟩
  · have m0 : memberP s (admittedT s n) pa pr = false := by
      cases e : memberP s (admittedT s n) pa pr
      · rfl
      · exact absurd ((member_iff s n pa pr).mp e) nl
    simp [guardedT, guardedAt, a0, f0, m0]
  · have m1 : memberP s (admittedT s n) pa pr = true := (member_iff s n pa pr).mpr ⟨x, tx.1, tx.2.1⟩
    obtain ⟨j, hj, hx, _⟩ := admitted_held tx.1
    have tj : cell (topsT s n (admittedT s n) pa pr) j = true := (top_iff s n pa pr hj).mpr ⟨x, hx, tx⟩
    have sole : ∀ k < 64, cell (topsT s n (admittedT s n) pa pr) k = true → k = j := by
      intro k hk tk
      obtain ⟨y, hy, ty⟩ := (top_iff s n pa pr hk).mp tk
      rw [top_unique na ty tx] at hy
      exact canon_slot hc hk hj hy hx
    have fj : firstFrom (topsT s n (admittedT s n) pa pr) 64 0 = j :=
      firstFrom_at _ hj tj 64 0 rfl (Nat.zero_le _) (fun k _ kj => by
        cases e : cell (topsT s n (admittedT s n) pa pr) k
        · rfl
        · exact absurd (sole k (by omega) e) (by omega))
    have none : anyFrom (j + 1) (cell (topsT s n (admittedT s n) pa pr)) = false := by
      cases e : anyFrom (j + 1) (cell (topsT s n (admittedT s n) pa pr))
      · rfl
      · obtain ⟨k, jk, hk, tk⟩ := anyFrom_true.mp e
        exact absurd (sole k hk tk) (by omega)
    refine ⟨j, hj, hx, ?_⟩
    simp [guardedT, guardedAt, a0, f0, m1, fj, none, hx, show ¬ 64 ≤ j by omega]

/-- T6: on a canonical store the guarded fold blocks only on a collision; the
    fork and topology causes are unreachable under the determinacy theorems,
    kept for totality (RQ45 §8.1). -/
theorem blocked_only_collision {s : mint.Store} (hc : Canon s) (n : Digest) (pa pr : U8) {c : Cause}
    (h : guardedT s n pa pr = .Blocked c) : Affected s n pa pr ∧ c = .DigestCollision := by
  by_cases na : Affected s n pa pr
  · refine ⟨na, ?_⟩
    have : affectedP s n pa pr = true := (affected_iff s n pa pr).mpr na
    simp only [guardedT, guardedAt, this, if_true, Guarded.Blocked.injEq] at h
    exact h.symm
  · obtain ⟨hl, ht⟩ := guarded_clean hc n pa pr na
    by_cases l : LinkedB s n pa pr
    · obtain ⟨x, tx⟩ := top_exists na l
      obtain ⟨_, _, _, e⟩ := ht x tx
      rw [e] at h; cases h
    · rw [hl l] at h; cases h

/-- T9: a collision persists under growth, so a blocked context stays blocked
    in every larger store; the cause is then the collision. -/
theorem blocked_persists {a b : mint.Store} (ha : Canon a) (grow : ∀ x, Held a x → Held b x)
    (n : Digest) (pa pr : U8) {c : Cause} (h : guardedT a n pa pr = .Blocked c) :
    guardedT b n pa pr = .Blocked .DigestCollision := by
  obtain ⟨⟨z, hz, sz, q⟩, _⟩ := blocked_only_collision ha n pa pr h
  have amb : ∀ {k}, Amb a n k → Amb b n k := by
    rintro k ⟨x, y, hx, hy, ne, dx, dy, lk⟩
    exact ⟨x, y, grow x hx, grow y hy, ne, dx, dy, lk⟩
  have ab : Affected b n pa pr := by
    refine ⟨z, grow z hz, sz, ?_⟩
    rcases q with q | ⟨p, c, q⟩
    · exact Or.inl (amb q)
    · exact Or.inr ⟨p, c, amb q⟩
  have : affectedP b n pa pr = true := (affected_iff b n pa pr).mpr ab
  simp [guardedT, guardedAt, this]

/-- T10: a positive reading is a clean endorsement, by the sole head when the
    context is linked and by the legacy rule only when nothing linked is
    admitted; `Blocked` is never positive, and a linked context is never read
    by the legacy rule, blocked or not (RQ45 §8.2, §8.3). -/
theorem positive_sound {s : mint.Store} (hc : Canon s) (n : Digest) (pa pr : U8) :
    (positiveP (guardedT s n pa pr) = true →
      (∃ x, Top s n pa pr x ∧ x.operation = .Endorse ∧ (∀ y, Top s n pa pr y → y = x) ∧
        ∃ j < 64, cell s.slots j = .Kept ⟨x⟩ ∧ guardedT s n pa pr = .Clean .Upheld (some (u8N j))) ∨
      (¬ LinkedB s n pa pr ∧ guardedT s n pa pr = .Clean .Upheld none ∧
        priorP s pa pr .Endorse = true ∧ priorP s pa pr .Retract = false)) ∧
    (∀ c, positiveP (.Blocked c) = false) ∧
    (LinkedB s n pa pr → ∀ o, guardedT s n pa pr ≠ .Clean o none) := by
  refine ⟨fun pos => ?_, fun _ => rfl, fun l o e => ?_⟩
  · by_cases na : Affected s n pa pr
    · have : affectedP s n pa pr = true := (affected_iff s n pa pr).mpr na
      simp [guardedT, guardedAt, this, positiveP] at pos
    · obtain ⟨hl, ht⟩ := guarded_clean hc n pa pr na
      by_cases l : LinkedB s n pa pr
      · obtain ⟨x, tx⟩ := top_exists na l
        obtain ⟨j, hj, hx, e⟩ := ht x tx
        rw [e] at pos
        have ox : x.operation = .Endorse := by
          cases q : x.operation
          · rfl
          · rw [q] at pos; simp [outcomeOf, positiveP] at pos
        refine Or.inl ⟨x, tx, ox, fun y ty => top_unique na ty tx, j, hj, hx, ?_⟩
        rw [e, ox]; rfl
      · rw [hl l] at pos ⊢
        refine Or.inr ⟨l, ?_⟩
        unfold legacyRuleP at pos ⊢
        cases e1 : priorP s pa pr .Endorse <;> cases e2 : priorP s pa pr .Retract <;>
          simp_all [positiveP]
  · by_cases na : Affected s n pa pr
    · have : affectedP s n pa pr = true := (affected_iff s n pa pr).mpr na
      simp [guardedT, guardedAt, this] at e
    · obtain ⟨x, tx⟩ := top_exists na l
      obtain ⟨_, _, _, e'⟩ := (guarded_clean hc n pa pr na).2 x tx
      rw [e'] at e; cases e

/-! ## The index and the clean fold (RQ45 §10.2, T4)

`view` indexes the held bodies by `ident`; on the delivery invariant nothing is
lost, and the index's closure, heads and effect are the body-level ones under
`Exact`. So on a naming that agrees with `ident` on the held bodies the
guarded fold is `Clean (effect …)`, and every head theorem on `View` applies. -/

def viewFrom (s : mint.Store) : Nat → Nat → View → View
  | 0, _, v => v
  | f + 1, i, v =>
    viewFrom s f (i + 1) (match cell s.slots i with | .Vacant => v | .Kept x => insertP v x)

def viewP (s : mint.Store) : View := viewFrom s 64 0 emptyView

theorem view_from_eq (s : mint.Store) : ∀ f (i : U8) (v : View), i.val + f = 64 →
    view_from s i v = ok (viewFrom s f i.val v) := by
  intro f
  induction f with
  | zero => intro i v h; rw [view_from, if_pos (ge_64 i (by omega))]; rfl
  | succ f ih =>
    intro i v h
    have hi : i.val < 64 := by omega
    obtain ⟨j, hj, jv⟩ := u8_succ i (by omega)
    rw [view_from, if_neg (not_ge_64 i hi)]
    simp only [slot_eq, bind_tc_ok, viewFrom]
    cases cell s.slots i.val with
    | Vacant => simp only [bind_tc_ok, hj]; rw [ih j _ (by omega), jv]
    | Kept x => simp only [first_wins_eq, wins_exact, bind_tc_ok, hj]; rw [ih j _ (by omega), jv]

theorem view_eq (s : mint.Store) : view s = ok (viewP s) := by
  unfold view viewP
  rw [view_from_eq s 64 0#u8 _ (by rw [v0]), v0]; rfl

/-- The index holds exactly the held bodies, each at its identifier. -/
theorem view_cell {s : mint.Store} (enc : ∀ x, Held s x → identN x < 64) {k : Nat} (hk : k < 64)
    (y : Stance) : cell (viewP s).slots k = .Kept y ↔ Held s y.body ∧ identN y.body = k := by
  have inv : ∀ f i v, i + f = 64 →
      (∀ k < 64, ∀ y : Stance, cell v.slots k = .Kept y ↔
        ∃ j < i, cell s.slots j = .Kept y ∧ identN y.body = k) →
      ∀ k < 64, ∀ y : Stance, cell (viewFrom s f i v).slots k = .Kept y ↔
        ∃ j < 64, cell s.slots j = .Kept y ∧ identN y.body = k := by
    intro f
    induction f with
    | zero =>
      intro i v h g k hk y
      rw [show viewFrom s 0 i v = v from rfl, g k hk y]
      constructor
      · rintro ⟨j, hj, e⟩; exact ⟨j, by omega, e⟩
      · rintro ⟨j, hj, e⟩; exact ⟨j, by omega, e⟩
    | succ f ih =>
      intro i v h g
      apply ih (i + 1) _ (by omega)
      intro k hk y
      have widen : (∃ j < i + 1, cell s.slots j = .Kept y ∧ identN y.body = k) ↔
          (∃ j < i, cell s.slots j = .Kept y ∧ identN y.body = k) ∨
            (cell s.slots i = .Kept y ∧ identN y.body = k) := by
        constructor
        · rintro ⟨j, hj, e⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with q | q
          · exact Or.inl ⟨j, q, e⟩
          · subst q; exact Or.inr e
        · rintro (⟨j, hj, e⟩ | e)
          · exact ⟨j, by omega, e⟩
          · exact ⟨i, by omega, e⟩
      rw [widen]
      cases ci : cell s.slots i with
      | Vacant => simp only; rw [g k hk y]; simp
      | Kept x =>
        simp only
        have lx : identN x.body < 64 := enc x.body ⟨i, by omega, by rw [ci]⟩
        rw [insert_cell _ _ _ hk]
        by_cases e : identN x.body = k
        · rw [if_pos e]
          cases cv : cell v.slots k with
          | Vacant =>
            have none : ∀ y', ¬ ∃ j < i, cell s.slots j = .Kept y' ∧ identN y'.body = k :=
              fun y' q => by have := (g k hk y').mpr q; rw [cv] at this; cases this
            simp only [fillP]
            constructor
            · intro q; cases q; exact Or.inr ⟨rfl, e⟩
            · rintro (q | ⟨q, _⟩)
              · exact absurd q (none y)
              · cases q; rfl
          | Kept y0 =>
            obtain ⟨j0, hj0, e0, d0⟩ := (g k hk y0).mp cv
            have same : y0 = x := by
              have hb : y0.body = x.body :=
                ident_injective (by rw [d0]; exact hk) (by rw [d0, e])
              cases y0; cases x; simp_all
            subst same
            simp only [fillP]
            constructor
            · intro q; cases q; exact Or.inl ⟨j0, hj0, e0, d0⟩
            · rintro (q | ⟨q, _⟩)
              · obtain ⟨j1, _, e1, d1⟩ := q
                have hb : y.body = y0.body := ident_injective (by rw [d1]; exact hk) (by rw [d1, d0])
                cases y; cases y0; simp_all
              · cases q; rfl
        · rw [if_neg e, g k hk y]
          constructor
          · exact Or.inl
          · rintro (q | ⟨q, d⟩)
            · exact q
            · cases q; exact absurd d e
  rw [viewP, inv 64 0 emptyView rfl (fun k hk y => by
    simp only [emptyView, repeat_tab, cell_tab _ hk]
    constructor
    · intro q; cases q
    · rintro ⟨j, hj, _⟩; omega) k hk y]
  constructor
  · rintro ⟨j, hj, e, d⟩; exact ⟨⟨j, hj, by rw [e]⟩, d⟩
  · rintro ⟨⟨j, hj, e⟩, d⟩; exact ⟨j, hj, by rw [e], d⟩

theorem view_vacant {s : mint.Store} (enc : ∀ x, Held s x → identN x < 64) {k : Nat} (hk : k < 64)
    (v : cell (viewP s).slots k = .Vacant) {x : Body} (hx : Held s x) : identN x ≠ k := by
  intro e
  have := (view_cell enc hk ⟨x⟩).mpr ⟨hx, e⟩
  rw [v] at this; cases this

/-- The index's closure is the body-level closure under `Exact`. -/
theorem view_closure {s : mint.Store} (enc : ∀ x, Held s x → identN x < 64) {k : Nat} (hk : k < 64) :
    cell (closureT (viewP s)) k = true ↔
      ∃ x, cell (viewP s).slots k = .Kept ⟨x⟩ ∧ Adm s .Exact x := by
  constructor
  · have sound : ∀ m k, k < 64 → cell (I (viewP s) m) k = true →
        ∃ x, cell (viewP s).slots k = .Kept ⟨x⟩ ∧ Adm s .Exact x := by
      intro m
      induction m with
      | zero => intro k hk c; rw [I_zero _ _ hk] at c; cases c
      | succ m ih =>
        intro k hk c
        obtain ⟨y, hy, d, r⟩ := adm_cases (round_at hk c)
        have hb := ((view_cell enc hk y).mp hy).1
        refine ⟨y.body, hy, ?_⟩
        rcases r with ⟨c1, c2⟩ | ⟨p, e, c1, hp, tp, he, e1, e2, e3⟩
        · exact .root hb c1 c2
        · have de := ((view_cell enc hp e).mp he).2
          obtain ⟨e', he', ae⟩ := ih p.val hp tp
          rw [he] at he'; cases he'
          exact .step hb c1 hp ae de e1 e2 e3
    exact sound 64 k hk
  · rintro ⟨x, hx, a⟩
    induction a generalizing k with
    | root hb c o =>
      have d := ((view_cell enc hk _).mp hx).2
      rw [valid_at _ _ hk, hx]
      simp [admissibleP, d, c, o]
    | step hb c hp ah d e1 e2 e3 ih =>
      rename_i x h p
      have dk := ((view_cell enc hk _).mp hx).2
      have hh : cell (viewP s).slots p.val = .Kept ⟨h⟩ :=
        (view_cell enc hp ⟨h⟩).mpr ⟨adm_held ah, d⟩
      have tp := ih hp hh
      rw [valid_at _ _ hk, hx]
      simp [admissibleP, dk, c, linksP, readyP, hp, tp, hh, e1, e2, e3]

theorem view_named {s : mint.Store} (enc : ∀ x, Held s x → identN x < 64) (k : Nat) :
    namedP (viewP s) (closureT (viewP s)) k = true ↔ Named s .Exact k := by
  unfold namedP
  rw [anyFrom_true]
  constructor
  · rintro ⟨i, _, hi, e⟩
    obtain ⟨ti, y, p, hy, c, v⟩ := names_cases e
    obtain ⟨x, hx, ax⟩ := (view_closure enc hi).mp ti
    rw [hy] at hx; cases hx
    exact ⟨_, p, ax, c, v⟩
  · rintro ⟨y, p, ay, c, v⟩
    have hy := (view_cell enc (enc y (adm_held ay)) ⟨y⟩).mpr ⟨adm_held ay, rfl⟩
    have ty := (view_closure enc (enc y (adm_held ay))).mpr ⟨y, hy, ay⟩
    exact ⟨identN y, Nat.zero_le _, enc y (adm_held ay), by simp [namesAtP, ty, hy, c, v]⟩

theorem view_head {s : mint.Store} (enc : ∀ x, Held s x → identN x < 64) (pa pr : U8) {k : Nat}
    (hk : k < 64) : headP (viewP s) (closureT (viewP s)) pa pr k = true ↔
      ∃ x, cell (viewP s).slots k = .Kept ⟨x⟩ ∧ Top s .Exact pa pr x := by
  constructor
  · intro h
    obtain ⟨tk, ⟨y, hy, iy⟩, u⟩ := head_parts h
    obtain ⟨x, hx, ax⟩ := (view_closure enc hk).mp tk
    rw [hy] at hx; cases hx
    have d := ((view_cell enc hk _).mp hy).2
    refine ⟨_, hy, ax, (scope_iff _ _ _).mp iy, fun nm => ?_⟩
    rw [show digestN .Exact x = k from d, ← view_named enc] at nm
    rw [nm] at u; cases u
  · rintro ⟨x, hx, ax, sx, nx⟩
    have d := ((view_cell enc hk _).mp hx).2
    have tk := (view_closure enc hk).mpr ⟨x, hx, ax⟩
    have u : namedP (viewP s) (closureT (viewP s)) k = false := by
      cases e : namedP (viewP s) (closureT (viewP s)) k
      · rfl
      · exact absurd ((view_named enc k).mp e) (by rw [← d]; exact nx)
    exact head_of_unnamed tk ⟨⟨x⟩, hx, (scope_iff _ _ _).mpr sx⟩ u

theorem adm_agree {s : mint.Store} {n m : Digest} (agree : ∀ x, Held s x → digestN n x = digestN m x)
    {x : Body} (a : Adm s n x) : Adm s m x := by
  induction a with
  | root hb c o => exact .root hb c o
  | step hb c hp ah d e1 e2 e3 ih => exact .step hb c hp ih (by rw [← agree _ (adm_held ah), d]) e1 e2 e3

theorem identN_exact (x : Body) : digestN .Exact x = identN x := rfl

/-- T4 with T6: on a naming that agrees with `ident` on the held bodies (the
    production naming among them), no context is affected, and the guarded
    fold is `Clean` with the index's `effect`; every head theorem on `View`
    stays in force through `viewP`. -/
theorem clean_of_collisionless {s : mint.Store} (hs : Inv s) (n : Digest)
    (agree : ∀ x, Held s x → digestN n x = identN x) (pa pr : U8) :
    ¬ Affected s n pa pr ∧ ∃ o, guardedT s n pa pr = .Clean (effectP (viewP s) pa pr) o := by
  obtain ⟨hc, enc⟩ := hs
  have na : ¬ Affected s n pa pr := by
    rintro ⟨_, _, _, q⟩
    have nz : ∀ k, ¬ Amb s n k := by
      rintro k ⟨x, y, hx, hy, ne, dx, dy, lk⟩
      rw [agree x hx] at dx; rw [agree y hy] at dy
      exact ne (ident_injective (by rw [dx]; exact lk) (by rw [dx, dy]))
    rcases q with q | ⟨_, _, q⟩
    · exact nz _ q
    · exact nz _ q
  refine ⟨na, ?_⟩
  have toE : ∀ x, Adm s n x ↔ Adm s .Exact x := fun x =>
    ⟨adm_agree (m := .Exact) (fun y hy => agree y hy),
      adm_agree (n := .Exact) (m := n) (fun y hy => (agree y hy).symm)⟩
  have namedE : ∀ k, Named s n k ↔ Named s .Exact k := by
    intro k
    constructor
    · rintro ⟨y, p, a, c, v⟩; exact ⟨y, p, (toE y).mp a, c, v⟩
    · rintro ⟨y, p, a, c, v⟩; exact ⟨y, p, (toE y).mpr a, c, v⟩
  have topE : ∀ x, Top s n pa pr x ↔ Top s .Exact pa pr x := by
    intro x
    constructor
    · rintro ⟨a, sx, u⟩
      refine ⟨(toE x).mp a, sx, fun q => u ?_⟩
      rw [agree x (adm_held a), namedE]; exact q
    · rintro ⟨a, sx, u⟩
      refine ⟨(toE x).mpr a, sx, fun q => u ?_⟩
      rw [identN_exact, ← agree x (adm_held a), ← namedE]; exact q
  obtain ⟨hl, ht⟩ := guarded_clean hc n pa pr na
  have linkE : linkedP (viewP s) (closureT (viewP s)) pa pr = true ↔ LinkedB s n pa pr := by
    unfold linkedP
    rw [anyFrom_true]
    constructor
    · rintro ⟨k, _, hk, e⟩
      simp only [linkedAtP, Bool.and_eq_true] at e
      obtain ⟨x, hx, ax⟩ := (view_closure enc hk).mp e.1
      have m := e.2
      rw [hx] at m
      exact ⟨x, (toE x).mpr ax, (scope_iff _ _ _).mp m⟩
    · rintro ⟨x, ax, sx⟩
      have lk := enc x (adm_held ax)
      have hx := (view_cell enc lk ⟨x⟩).mpr ⟨adm_held ax, rfl⟩
      have tx := (view_closure enc lk).mpr ⟨x, hx, (toE x).mp ax⟩
      exact ⟨identN x, Nat.zero_le _, lk, by simp [linkedAtP, tx, hx, (scope_iff _ _ _).mpr sx]⟩
  by_cases l : LinkedB s n pa pr
  · obtain ⟨x, tx⟩ := top_exists na l
    obtain ⟨j, _, _, e⟩ := ht x tx
    refine ⟨some (u8N j), ?_⟩
    rw [e]
    congr 1
    have lk := enc x (adm_held tx.1)
    have hx := (view_cell enc lk ⟨x⟩).mpr ⟨adm_held tx.1, rfl⟩
    have hd : headP (viewP s) (closureT (viewP s)) pa pr (identN x) = true :=
      (view_head enc pa pr lk).mpr ⟨x, hx, (topE x).mp tx⟩
    have := effect_follows_head (viewP s) pa pr lk hd hx
    rw [effect_eq, Result.ok.injEq] at this
    exact this.symm
  · refine ⟨none, ?_⟩
    rw [hl l]
    congr 1
    have l0 : linkedP (viewP s) (closureT (viewP s)) pa pr = false := by
      cases e : linkedP (viewP s) (closureT (viewP s)) pa pr
      · rfl
      · exact absurd (linkE.mp e) l
    have pri : ∀ o, legacyFromP (viewP s) pa pr o = priorP s pa pr o := by
      intro o
      apply Bool.eq_iff_iff.mpr
      unfold legacyFromP priorP
      rw [anyFrom_true, anyFrom_true]
      constructor
      · rintro ⟨k, _, hk, e⟩
        simp only [legacyAtP] at e
        split at e
        · cases e
        · rename_i y hy
          obtain ⟨⟨j, hj, hj'⟩, _⟩ := (view_cell enc hk y).mp hy
          exact ⟨j, Nat.zero_le _, hj, by simp only [priorAtP, hj']; exact e⟩
      · rintro ⟨j, _, hj, e⟩
        simp only [priorAtP] at e
        split at e
        · cases e
        · rename_i y hy
          have lk := enc y.body ⟨j, hj, hy⟩
          have hv := (view_cell enc lk y).mpr ⟨⟨j, hj, hy⟩, rfl⟩
          exact ⟨identN y.body, Nat.zero_le _, lk, by simp only [legacyAtP, hv]; exact e⟩
    simp only [effectP, effectT, l0, Bool.false_eq_true, if_false, pri, legacyRuleP]

/-! ## Order and replay, through the error case (RQ45 §10.2, T7) -/

/-- Any permutation of any delivery gives one guarded result, collisions
    included: the store is one set, so every reading of it is one. -/
theorem guarded_delivery_order {l l' : List Record} (p : l.Perm l') {s : mint.Store} (hs : Inv s)
    (n : Digest) (pa pr : U8) :
    guarded (l.foldl applyP s) n pa pr = guarded (l'.foldl applyP s) n pa pr := by
  rw [store_delivery_order p hs]

/-- A delivery of a held body, under any witness and stamp, leaves the store
    and every guarded result; a signed one is accepted as a no-op. -/
theorem guarded_replay {s : mint.Store} (hs : Inv s) (r : Record) (held : Held s r.body) :
    applyP s r = s ∧ (r.valid = true → deliver s r = ok (.Ok s)) ∧
      ∀ n pa pr, guarded (applyP s r) n pa pr = guarded s n pa pr := by
  have put : putP s ⟨r.body⟩ = .Ok s := by
    unfold putP; rw [if_pos ((holds_iff _ _).mpr held)]
  have lt := hs.2 _ held
  have ok_of : r.valid = true → verifyP r = .Ok ⟨r.body⟩ := by
    intro v
    unfold verifyP
    have nf : ¬ (firstP r.body.context && retractP r.body.operation) = true := by
      intro q
      simp only [Bool.and_eq_true] at q
      have c : r.body.context = .First := by
        cases e : r.body.context <;> simp_all [firstP]
      have o : r.body.operation = .Retract := by
        cases e : r.body.operation <;> simp_all [retractP]
      have : identN r.body = 255 := by
        unfold identN; split <;> simp [c, o, firstN]
      omega
    simp [v, nf, show ¬ 64 ≤ identN r.body by omega]
  have same : applyP s r = s := by
    unfold applyP storeP
    cases v : verifyP r with
    | Err _ => rfl
    | Ok x => rw [verify_ok v]; simp only [put]
  refine ⟨same, fun v => ?_, fun _ _ _ => by rw [same]⟩
  rw [deliver_eq, storeP, ok_of v]; simp only [put]

/-! ## The production delivery, through the index (P2)

`view_apply` carries the reference results to the production delivery: on the
invariant, the index of the delivered store is the reference delivery on the
index. Witness invariance, stamps, pending admission and legacy isolation then
hold for `applyP`. -/

theorem entry_ext {a b : Entry} (h : ∀ y, a = .Kept y ↔ b = .Kept y) : a = b := by
  cases a with
  | Kept x => exact ((h x).mp rfl).symm
  | Vacant =>
    cases b with
    | Vacant => rfl
    | Kept y => cases (h y).mpr rfl

theorem view_apply {s : mint.Store} (hs : Inv s) (r : Record) :
    viewP (applyP s r) = deliverP (viewP s) r := by
  obtain ⟨ia, ma⟩ := apply_spec hs r
  apply view_ext; intro k hk
  apply entry_ext; intro y
  rw [view_cell ia.2 hk y, ma]
  unfold deliverP
  cases v : verifyP r with
  | Err _ =>
    rw [view_cell hs.2 hk y]
    exact ⟨fun ⟨q, d⟩ => ⟨q.elim id (fun q => by cases q), d⟩, fun ⟨q, d⟩ => ⟨Or.inl q, d⟩⟩
  | Ok x =>
    have lx : identN x.body < 64 := verify_ident v
    simp only [core.result.Result.Ok.injEq]
    rw [insert_cell _ _ _ hk]
    by_cases e : identN x.body = k
    · rw [if_pos e]
      cases cv : cell (viewP s).slots k with
      | Vacant =>
        simp only [fillP]
        constructor
        · rintro ⟨q | q, d⟩
          · have := (view_cell hs.2 hk y).mpr ⟨q, d⟩; rw [cv] at this; cases this
          · cases q; rfl
        · intro q; cases q; exact ⟨Or.inr rfl, e⟩
      | Kept y0 =>
        obtain ⟨h0, d0⟩ := (view_cell hs.2 hk y0).mp cv
        simp only [fillP]
        constructor
        · rintro ⟨_, d⟩
          have hb : y.body = y0.body := ident_injective (by rw [d]; exact hk) (by rw [d, d0])
          cases y; cases y0; simp_all
        · intro q; cases q; exact ⟨Or.inl h0, d0⟩
    · rw [if_neg e, view_cell hs.2 hk y]
      constructor
      · rintro ⟨q | q, d⟩
        · exact ⟨q, d⟩
        · cases q; exact absurd d e
      · rintro ⟨q, d⟩; exact ⟨Or.inl q, d⟩

theorem apply_body {s : mint.Store} {r r' : Record} (b : r'.body = r.body) (v : r'.valid = r.valid) :
    applyP s r' = applyP s r := by
  unfold applyP storeP; rw [verify_body b v]

/-- Theorem A on the production delivery: two witnesses of one body deliver
    alike, and a second witness of a delivered body changes no store, head or
    effect. -/
theorem witness_apply {s : mint.Store} (hs : Inv s) {r r' : Record} (b : r'.body = r.body) :
    (r'.valid = r.valid → applyP s r' = applyP s r) ∧
    (r.valid = true → applyP (applyP s r) r' = applyP s r ∧
      ∀ pa pr, heads (viewP (applyP (applyP s r) r')) pa pr = heads (viewP (applyP s r)) pa pr ∧
        effect (viewP (applyP (applyP s r) r')) pa pr = effect (viewP (applyP s r)) pa pr) := by
  refine ⟨apply_body b, fun v => ?_⟩
  have same : applyP (applyP s r) r' = applyP s r := by
    obtain ⟨i1, m1⟩ := apply_spec hs r
    obtain ⟨i2, m2⟩ := apply_spec i1 r'
    apply canon_eq i2.1 i1.1
    intro z
    rw [m2, m1]
    constructor
    · rintro (q | q)
      · exact q
      · right
        cases v' : r'.valid
        · unfold verifyP at q; simp [v'] at q
        · rw [← verify_body b (by rw [v, v']), q]
    · exact Or.inl
  exact ⟨same, fun _ _ => ⟨by rw [same], by rw [same]⟩⟩

/-- A second witness of a delivered body leaves the production store. -/
theorem second_witness_apply {s : mint.Store} (hs : Inv s) {r r' : Record} (b : r'.body = r.body)
    (v : r.valid = true) : applyP (applyP s r) r' = applyP s r :=
  ((witness_apply hs b).2 v).1

/-- The production fold reads no stamp and no witness. -/
theorem stamps_apply {l l' : List Record} (h : List.Forall₂ SameButStamp l l') (s : mint.Store) :
    l.foldl applyP s = l'.foldl applyP s := by
  induction h generalizing s with
  | nil => rfl
  | cons hx _ ih =>
    simp only [List.foldl_cons]
    rw [apply_body hx.1.symm hx.2.symm, ih]

/-- §9.4 on the production delivery, read through the index. -/
theorem pending_apply {s : mint.Store} (hs : Inv s) (r : Record) (k : Nat) (hk : k < 64) (a : Stance)
    (ha : cell (viewP s).slots k = .Kept a) (hs' : identN a.body = k) (p : U8)
    (hc : a.body.context = .Successor p) (hp : p.val < 64)
    (absent : cell (viewP s).slots p.val = .Vacant)
    (e : Stance) (he : cell (viewP (applyP s r)).slots p.val = .Kept e)
    (adm : cell (closureT (viewP (applyP s r))) p.val = true) (e1 : e.body.party = a.body.party)
    (e2 : e.body.proposal = a.body.proposal) (e3 : e.body.operation ≠ a.body.operation) :
    cell (closureT (viewP s)) k = false ∧ cell (viewP (applyP s r)).slots k = .Kept a ∧
      cell (closureT (viewP (applyP s r))) k = true ∧
      (namedP (viewP (applyP s r)) (closureT (viewP (applyP s r))) k = false →
        effect (viewP (applyP s r)) a.body.party a.body.proposal = ok (outcomeOf a.body.operation)) := by
  rw [view_apply hs r] at he adm ⊢
  exact pending_then_valid _ r k hk a ha hs' p hc hp absent e he adm e1 e2 e3

/-- P8 on the production delivery: a legacy delivery changes no closure and no
    head of the index, nor a linked effect. -/
theorem legacy_apply {s : mint.Store} (hs : Inv s) {t : Table} (ht : closure (viewP s) = ok t)
    (r : Record) (lg : r.body.context = .Legacy) :
    closure (viewP (applyP s r)) = ok t ∧
      ∀ pa pr, heads (viewP (applyP s r)) pa pr = heads (viewP s) pa pr ∧
        (linkedP (viewP s) t pa pr = true →
          effect (viewP (applyP s r)) pa pr = effect (viewP s) pa pr) := by
  rw [view_apply hs r]
  exact (legacy_isolation (viewP s) ht).2.2 r lg

/-! ## The guarded fold, over the extracted functions -/

/-- `blocked_persists` for the extracted `guarded`. -/
theorem guarded_blocked_persists {a b : mint.Store} (ha : Canon a) (grow : ∀ x, Held a x → Held b x)
    (n : Digest) (pa pr : U8) {c : Cause} (h : guarded a n pa pr = ok (.Blocked c)) :
    guarded b n pa pr = ok (.Blocked .DigestCollision) := by
  rw [guarded_eq, Result.ok.injEq] at h ⊢
  exact blocked_persists ha grow n pa pr h

/-- `positive_sound` for the extracted `guarded` and `positive`: a positive
    reading is a clean `Upheld`, by the sole endorsing head when linked. -/
theorem guarded_positive_sound {s : mint.Store} (hc : Canon s) (n : Digest) (pa pr : U8) {g : Guarded}
    (hg : guarded s n pa pr = ok g) (pos : positive g = ok true) :
    (∃ x, Top s n pa pr x ∧ x.operation = .Endorse ∧ (∀ y, Top s n pa pr y → y = x) ∧
        ∃ j < 64, cell s.slots j = .Kept ⟨x⟩ ∧ g = .Clean .Upheld (some (u8N j))) ∨
      (¬ LinkedB s n pa pr ∧ g = .Clean .Upheld none) := by
  rw [guarded_eq, Result.ok.injEq] at hg
  subst hg
  rw [positive_eq, Result.ok.injEq] at pos
  rcases (positive_sound hc n pa pr).1 pos with q | ⟨l, e, _⟩
  · exact Or.inl q
  · exact Or.inr ⟨l, e⟩

/-- `clean_of_collisionless` for the extracted `guarded`, `view` and `effect`. -/
theorem guarded_clean_of_collisionless {s : mint.Store} (hs : Inv s) (n : Digest)
    (agree : ∀ x, Held s x → digestN n x = identN x) (pa pr : U8) :
    ∃ o, guarded s n pa pr = ok (.Clean (effectP (viewP s) pa pr) o) ∧ view s = ok (viewP s) ∧
      effect (viewP s) pa pr = ok (effectP (viewP s) pa pr) := by
  obtain ⟨_, o, e⟩ := clean_of_collisionless hs n agree pa pr
  exact ⟨o, by rw [guarded_eq, e], view_eq s, effect_eq _ _ _⟩

/-- Under the production naming an invariant store is never blocked. -/
theorem exact_never_blocked {s : mint.Store} (hs : Inv s) (pa pr : U8) (c : Cause) :
    guarded s .Exact pa pr ≠ ok (.Blocked c) := by
  obtain ⟨o, e, _⟩ := guarded_clean_of_collisionless hs .Exact (fun _ _ => rfl) pa pr
  rw [e]; intro q; cases q

theorem adm_grow {a b : mint.Store} (grow : ∀ x, Held a x → Held b x) {n : Digest} {x : Body}
    (h : Adm a n x) : Adm b n x := by
  induction h with
  | root hx c o => exact .root (grow _ hx) c o
  | step hx c hp _ d e1 e2 e3 ih => exact .step (grow _ hx) c hp ih d e1 e2 e3

/-- Admission only grows, so a linked context stays linked in every larger
    store. -/
theorem linked_persists {a b : mint.Store} (grow : ∀ x, Held a x → Held b x) {n : Digest} {pa pr : U8}
    (l : LinkedB a n pa pr) : LinkedB b n pa pr := by
  obtain ⟨x, ax, sx⟩ := l
  exact ⟨x, adm_grow grow ax, sx⟩

/-- No resurrection across growth: once a linked body of the context is
    admitted, no larger canonical store is read by the legacy rule, blocked
    or not. -/
theorem no_resurrection {a b : mint.Store} (hb : Canon b) (grow : ∀ x, Held a x → Held b x)
    (n : Digest) (pa pr : U8) (l : LinkedB a n pa pr) (o : Outcome) :
    guarded b n pa pr ≠ ok (.Clean o none) := by
  rw [guarded_eq]
  intro q
  rw [Result.ok.injEq] at q
  exact (positive_sound hb n pa pr).2.2 (linked_persists grow l) o q

/-! ## Kernel witnesses (RQ45 §4.1 to §4.3, §10.3)

Stores are built by the production delivery `applyP`; the closure is the
early-stopping iteration the extracted loop runs. -/

def buildS (l : List Record) : mint.Store := l.foldl applyP emptyStore
def admittedE (s : mint.Store) (n : Digest) : Table := admitE s n emptyTable 64
def guardedE (s : mint.Store) (n : Digest) (pa pr : U8) : Guarded := guardedAt s n (admittedE s n) pa pr

theorem admittedE_eq (s : mint.Store) (n : Digest) : admittedE s n = admittedT s n := by
  rw [admittedE, admitE_iter]; rfl

theorem guardedE_eq (s : mint.Store) (n : Digest) (pa pr : U8) :
    guarded s n pa pr = ok (guardedE s n pa pr) := by
  rw [guarded_eq, guardedE, admittedE_eq]; rfl

theorem admitted_transfer (s : mint.Store) (n : Digest) {t : Table} (ht : admitted s n = ok t) :
    t = admittedE s n := by
  rw [admitted_eq, Result.ok.injEq] at ht; rw [← ht, admittedE_eq]

theorem tops_transfer (s : mint.Store) (n : Digest) (pa pr : U8) {H : Table}
    (hh : tops s n pa pr = ok H) : H = topsT s n (admittedE s n) pa pr := by
  rw [tops_eq, Result.ok.injEq] at hh; rw [← hh, admittedE_eq]

/-- The cycle's naming: the renewal `eC` sits under the root's identifier 4. -/
def cycleNaming : Digest := .Aliased eA.body eC.body

/-- R10, the headless cycle: root q, retraction r naming q, endorsement under
    q naming r. Slots hold q, the renewal and r; all three admit by the third
    round, no head remains, no fork, and the guard blocks before heads. -/
theorem report_headless_collision :
    digestN cycleNaming eC.body = 4 ∧
    members (admitE (buildS [eA, rB, eC]) cycleNaming emptyTable 2) = [0, 2] ∧
    admitE (buildS [eA, rB, eC]) cycleNaming emptyTable 3 = admittedE (buildS [eA, rB, eC]) cycleNaming ∧
    members (admittedE (buildS [eA, rB, eC]) cycleNaming) = [0, 1, 2] ∧
    members (topsT (buildS [eA, rB, eC]) cycleNaming (admittedE (buildS [eA, rB, eC]) cycleNaming)
      alice P) = [] ∧
    forkP (buildS [eA, rB, eC]) (admittedE (buildS [eA, rB, eC]) cycleNaming) alice P = false ∧
    members (collisionsT (buildS [eA, rB, eC]) cycleNaming) = [4] ∧
    guardedE (buildS [eA, rB, eC]) cycleNaming alice P = .Blocked .DigestCollision :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem report_headless_collision_extracted {t H : Table}
    (ht : admitted (buildS [eA, rB, eC]) cycleNaming = ok t)
    (hh : tops (buildS [eA, rB, eC]) cycleNaming alice P = ok H) :
    members t = [0, 1, 2] ∧ members H = [] ∧
      guarded (buildS [eA, rB, eC]) cycleNaming alice P = ok (.Blocked .DigestCollision) := by
  rw [admitted_transfer _ _ ht, tops_transfer _ _ _ _ hh, guardedE_eq]
  exact ⟨report_headless_collision.2.2.2.1, report_headless_collision.2.2.2.2.1,
    by rw [report_headless_collision.2.2.2.2.2.2.2]⟩

def eZ : Record := stanceRecord 33#u8 alice .Endorse (.Successor 4#u8) 4#u8

/-- The retraction `rB` under the root's identifier. -/
def forkNaming : Digest := .Aliased eA.body rB.body

/-- R11, the one-head collision: root q, a retraction under q naming q, an
    endorsement z naming q. Two admitted children of q, so the fork predicate
    holds, and exactly one head, z: neither head count nor fork detects the
    collision; the guard does. -/
theorem report_one_head_collision :
    members (admittedE (buildS [eA, rB, eZ]) forkNaming) = [0, 1, 2] ∧
    forkP (buildS [eA, rB, eZ]) (admittedE (buildS [eA, rB, eZ]) forkNaming) alice P = true ∧
    members (topsT (buildS [eA, rB, eZ]) forkNaming (admittedE (buildS [eA, rB, eZ]) forkNaming)
      alice P) = [1] ∧
    cell (buildS [eA, rB, eZ]).slots 1 = .Kept ⟨eZ.body⟩ ∧
    guardedE (buildS [eA, rB, eZ]) forkNaming alice P = .Blocked .DigestCollision :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem report_one_head_collision_extracted {H : Table}
    (hh : tops (buildS [eA, rB, eZ]) forkNaming alice P = ok H) :
    members H = [1] ∧
      guarded (buildS [eA, rB, eZ]) forkNaming alice P = ok (.Blocked .DigestCollision) := by
  rw [tops_transfer _ _ _ _ hh, guardedE_eq]
  exact ⟨report_one_head_collision.2.2.1, by rw [report_one_head_collision.2.2.2.2]⟩

def writeFirst (n : Digest) (l : List Record) : View :=
  l.foldl (fun v r => winsP v n ⟨r.body⟩) emptyView

/-- R11, the cost of the old writer: under the cycle's naming the first
    arrival wins, so forward the retraction is the head and in reverse nothing
    is admitted; the body-keyed store is one store either way, and blocked. -/
theorem report_first_wins_order :
    headsE (writeFirst cycleNaming [eA, rB, eC]) alice P = [13] ∧
    effectE (writeFirst cycleNaming [eA, rB, eC]) alice P = .Withdrawn ∧
    members (closureE (writeFirst cycleNaming [eC, rB, eA])) = [] ∧
    buildS [eA, rB, eC] = buildS [eC, rB, eA] ∧
    guardedE (buildS [eC, rB, eA]) cycleNaming alice P = .Blocked .DigestCollision :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem report_first_wins_order_extracted {H : Table} {t : Table}
    (hh : heads (writeFirst cycleNaming [eA, rB, eC]) alice P = ok H)
    (ht : closure (writeFirst cycleNaming [eC, rB, eA]) = ok t) :
    members H = [13] ∧ members t = [] ∧
      first_wins (writeFirst cycleNaming [eA, rB]) cycleNaming ⟨eC.body⟩ =
        ok (writeFirst cycleNaming [eA, rB, eC]) := by
  rw [heads_transfer _ _ _ hh, closure_transfer _ ht, first_wins_eq]
  exact ⟨report_first_wins_order.1, report_first_wins_order.2.2.1, rfl⟩

def acrossNaming : Digest := .Aliased eA.body firstB.body
def unsignedRef : Record := { stanceRecord 34#u8 alice .Retract (.Successor 22#u8) 5#u8 with valid := false }
def bobNames : Record := stanceRecord 35#u8 bob .Retract (.Successor 4#u8) 6#u8

/-- R12, the scope: two parties colliding are both blocked. A collision
    within one party leaves the other clean; a collider's unsigned body naming
    the clean party's identifier and a First retraction are refused at the
    boundary and change nothing; the clean party is blocked only once it
    names the ambiguous identifier itself. The domain encodes two parties, so
    the report's third party is the uncollided party of a one-party collision. -/
theorem report_collision_scope :
    guardedE (buildS [eA, firstB]) acrossNaming alice P = .Blocked .DigestCollision ∧
    guardedE (buildS [eA, firstB]) acrossNaming bob P = .Blocked .DigestCollision ∧
    guardedE (buildS [eA, rB, firstB]) forkNaming alice P = .Blocked .DigestCollision ∧
    guardedE (buildS [eA, rB, firstB]) forkNaming bob P = .Clean .Upheld (some (u8N 2)) ∧
    storeP (buildS [eA, rB, firstB]) unsignedRef = .Err .Unsigned ∧
    storeP (buildS [eA, rB, firstB]) firstRetract = .Err .FirstRetraction ∧
    guardedE (buildS [eA, rB, firstB, unsignedRef, firstRetract]) forkNaming bob P =
      .Clean .Upheld (some (u8N 2)) ∧
    guardedE (buildS [eA, rB, firstB, bobNames]) forkNaming bob P = .Blocked .DigestCollision :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem report_collision_scope_extracted :
    guarded (buildS [eA, rB, firstB]) forkNaming bob P = ok (.Clean .Upheld (some (u8N 2))) ∧
    guarded (buildS [eA, rB, firstB, bobNames]) forkNaming bob P = ok (.Blocked .DigestCollision) ∧
    deliver (buildS [eA, rB, firstB]) unsignedRef = ok (.Err .Unsigned) := by
  rw [guardedE_eq, guardedE_eq, deliver_eq, report_collision_scope.2.2.2.1,
    report_collision_scope.2.2.2.2.2.2.2, report_collision_scope.2.2.2.2.1]
  exact ⟨rfl, rfl, rfl⟩

/-- Every body of the declared domain with a predecessor below 64, signed. -/
def domainRecords : List Record :=
  [alice, bob].flatMap fun pa => [Operation.Endorse, .Retract].flatMap fun o =>
    ([Context.Legacy, .First] ++ (List.range 64).map (fun p => Context.Successor (u8N p))).map
      fun c => stanceRecord 0#u8 pa o c 0#u8

def heldCount (s : mint.Store) : Nat :=
  ((List.range 64).filter (fun j => match cell s.slots j with | .Kept _ => true | .Vacant => false)).length

def stray (p : Nat) : Stance := ⟨⟨2#u8, P, .Endorse, .Successor (u8N p)⟩⟩

def fullStep (acc : Bool × mint.Store) (r : Record) : Bool × mint.Store :=
  match storeP acc.2 r with
  | .Ok t => (acc.1, t)
  | .Err .Full => (true, acc.2)
  | .Err _ => acc

/-- Whether any delivery of `l`, in order from the empty store, met `Full`. -/
def fullHit (l : List Record) : Bool := (l.foldl fullStep (false, emptyStore)).1

def fullStore : mint.Store :=
  (List.range 64).foldl (fun s p => match putP s (stray p) with | .Ok t => t | .Err _ => s) emptyStore

theorem capacity_held : heldCount (buildS domainRecords) = 62 := by decide +kernel

theorem capacity_fold : fullHit domainRecords = false := by decide +kernel

/-- §10.3, the capacity rule stated, not assumed: delivered one after another
    along the fold, the 62 encodable bodies all fit the 64 slots and none meets
    `Full` (in general, `room` and `apply_spec`); a store filled by the writer
    itself refuses a 65th body by name and accepts a held one. -/
theorem report_capacity :
    heldCount (buildS domainRecords) = 62 ∧
    fullHit domainRecords = false ∧
    heldCount fullStore = 64 ∧
    putP fullStore (stray 64) = .Err .Full ∧
    putP fullStore (stray 3) = .Ok fullStore :=
  ⟨capacity_held, capacity_fold, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem report_capacity_extracted :
    mint.insert fullStore (stray 64) = ok (.Err .Full) ∧ mint.insert fullStore (stray 3) = ok (.Ok fullStore) := by
  rw [insert_eq, insert_eq, report_capacity.2.2.2.1, report_capacity.2.2.2.2]
  exact ⟨rfl, rfl⟩

/-! ## Axiom guards -/

/-- info: 'Ethos.Verification.LinkedStance.heads_delivery_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heads_delivery_order

/-- info: 'Ethos.Verification.LinkedStance.delivery_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delivery_order

/-- info: 'Ethos.Verification.LinkedStance.replay_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_noop

/-- info: 'Ethos.Verification.LinkedStance.retired_never_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms retired_never_head

/-- info: 'Ethos.Verification.LinkedStance.pending_then_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pending_then_valid

/-- info: 'Ethos.Verification.LinkedStance.retraction_binds_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms retraction_binds_target

/-- info: 'Ethos.Verification.LinkedStance.one_successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_successor

/-- info: 'Ethos.Verification.LinkedStance.one_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_head

/-- info: 'Ethos.Verification.LinkedStance.effect_follows_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms effect_follows_head

/-- info: 'Ethos.Verification.LinkedStance.legacy_isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms legacy_isolation

/-- info: 'Ethos.Verification.LinkedStance.stamps_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stamps_irrelevant

/-- info: 'Ethos.Verification.LinkedStance.closure_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closure_monotone

/-- info: 'Ethos.Verification.LinkedStance.closure_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closure_fixpoint

/-- info: 'Ethos.Verification.LinkedStance.head_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms head_unique

/-- info: 'Ethos.Verification.LinkedStance.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compare

/-- info: 'Ethos.Verification.LinkedStance.walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk

/-- info: 'Ethos.Verification.LinkedStance.verify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_eq

/-- info: 'Ethos.Verification.LinkedStance.first_wins_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_wins_eq

/-- info: 'Ethos.Verification.LinkedStance.lookup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lookup_eq

/-- info: 'Ethos.Verification.LinkedStance.links_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms links_eq

/-- info: 'Ethos.Verification.LinkedStance.admissible_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admissible_eq

/-- info: 'Ethos.Verification.LinkedStance.closure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closure_eq

/-- info: 'Ethos.Verification.LinkedStance.heads_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heads_eq

/-- info: 'Ethos.Verification.LinkedStance.named_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms named_eq

/-- info: 'Ethos.Verification.LinkedStance.linked_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms linked_from_eq

/-- info: 'Ethos.Verification.LinkedStance.withdrawn_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms withdrawn_from_eq

/-- info: 'Ethos.Verification.LinkedStance.legacy_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms legacy_from_eq

/-- info: 'Ethos.Verification.LinkedStance.effect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms effect_eq

/-- info: 'Ethos.Verification.LinkedStance.later_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms later_eq

/-- info: 'Ethos.Verification.LinkedStance.counts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counts_eq

/-- info: 'Ethos.Verification.LinkedStance.replaces_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replaces_eq

/-- info: 'Ethos.Verification.LinkedStance.lww_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lww_from_eq

/-- info: 'Ethos.Verification.LinkedStance.lww_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lww_eq

/-- info: 'Ethos.Verification.LinkedStance.report_legacy_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_legacy_replay

/-- info: 'Ethos.Verification.LinkedStance.report_legacy_replay_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_legacy_replay_extracted

/-- info: 'Ethos.Verification.LinkedStance.report_linked_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_linked_chain

/-- info: 'Ethos.Verification.LinkedStance.report_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_pending

/-- info: 'Ethos.Verification.LinkedStance.report_pending_extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_pending_extracted

/-- info: 'Ethos.Verification.LinkedStance.report_two_devices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_two_devices

/-- info: 'Ethos.Verification.LinkedStance.report_two_devices_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_two_devices_extracted

/-- info: 'Ethos.Verification.LinkedStance.succ_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms succ_split

/-- info: 'Ethos.Verification.LinkedStance.anc_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms anc_first

/-- info: 'Ethos.Verification.LinkedStance.deliver_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deliver_extends

/-- info: 'Ethos.Verification.LinkedStance.ident_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ident_eq

/-- info: 'Ethos.Verification.LinkedStance.ident_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ident_injective

/-- info: 'Ethos.Verification.LinkedStance.ident_collisionless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ident_collisionless

/-- info: 'Ethos.Verification.LinkedStance.decode_check' does not depend on any axioms -/
#guard_msgs in
#print axioms decode_check

/-- info: 'Ethos.Verification.LinkedStance.witness_invariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_invariance

/-- info: 'Ethos.Verification.LinkedStance.vertex_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vertex_from_eq

/-- info: 'Ethos.Verification.LinkedStance.resolve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resolve_eq

/-- info: 'Ethos.Verification.LinkedStance.ref_links_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ref_links_eq

/-- info: 'Ethos.Verification.LinkedStance.ref_admissible_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ref_admissible_eq

/-- info: 'Ethos.Verification.LinkedStance.ref_closure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ref_closure_eq

/-- info: 'Ethos.Verification.LinkedStance.ref_named_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ref_named_eq

/-- info: 'Ethos.Verification.LinkedStance.ref_heads_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ref_heads_eq

/-- info: 'Ethos.Verification.LinkedStance.report_signature_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_signature_fork

/-- info: 'Ethos.Verification.LinkedStance.report_signature_fork_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_signature_fork_extracted

/-- info: 'Ethos.Verification.LinkedStance.report_hybrid_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_hybrid_fork

/-- info: 'Ethos.Verification.LinkedStance.report_hybrid_fork_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_hybrid_fork_extracted

/-- info: 'Ethos.Verification.LinkedStance.same_context_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms same_context_eq

/-- info: 'Ethos.Verification.LinkedStance.same_body_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_body_eq

/-- info: 'Ethos.Verification.LinkedStance.digest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_eq

/-- info: 'Ethos.Verification.LinkedStance.wins_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wins_exact

/-- info: 'Ethos.Verification.LinkedStance.ctxN_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ctxN_lt

/-- info: 'Ethos.Verification.LinkedStance.opBit_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opBit_lt

/-- info: 'Ethos.Verification.LinkedStance.rank_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_inj

/-- info: 'Ethos.Verification.LinkedStance.lt_dec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lt_dec

/-- info: 'Ethos.Verification.LinkedStance.context_less_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_less_eq

/-- info: 'Ethos.Verification.LinkedStance.less_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms less_eq

/-- info: 'Ethos.Verification.LinkedStance.slot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slot_eq

/-- info: 'Ethos.Verification.LinkedStance.store_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms store_ext

/-- info: 'Ethos.Verification.LinkedStance.holds_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms holds_from_eq

/-- info: 'Ethos.Verification.LinkedStance.position_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms position_from_eq

/-- info: 'Ethos.Verification.LinkedStance.posFrom_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms posFrom_le

/-- info: 'Ethos.Verification.LinkedStance.place_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms place_from_eq

/-- info: 'Ethos.Verification.LinkedStance.insert_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insert_eq

/-- info: 'Ethos.Verification.LinkedStance.deliver_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deliver_eq

/-- info: 'Ethos.Verification.LinkedStance.cell_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cell_ofList

/-- info: 'Ethos.Verification.LinkedStance.held_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms held_ofList

/-- info: 'Ethos.Verification.LinkedStance.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms holds_iff

/-- info: 'Ethos.Verification.LinkedStance.sorted_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sorted_get

/-- info: 'Ethos.Verification.LinkedStance.sorted_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sorted_unique

/-- info: 'Ethos.Verification.LinkedStance.canon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canon_eq

/-- info: 'Ethos.Verification.LinkedStance.insAt_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insAt_get

/-- info: 'Ethos.Verification.LinkedStance.insAt_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms insAt_length

/-- info: 'Ethos.Verification.LinkedStance.insAt_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms insAt_mem

/-- info: 'Ethos.Verification.LinkedStance.sorted_of_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sorted_of_get

/-- info: 'Ethos.Verification.LinkedStance.insAt_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insAt_sorted

/-- info: 'Ethos.Verification.LinkedStance.shift_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shift_ofList

/-- info: 'Ethos.Verification.LinkedStance.pos_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pos_ofList

/-- info: 'Ethos.Verification.LinkedStance.put_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms put_canon

/-- info: 'Ethos.Verification.LinkedStance.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms room

/-- info: 'Ethos.Verification.LinkedStance.empty_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_ofList

/-- info: 'Ethos.Verification.LinkedStance.inv_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inv_empty

/-- info: 'Ethos.Verification.LinkedStance.put_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms put_ok

/-- info: 'Ethos.Verification.LinkedStance.verify_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_ident

/-- info: 'Ethos.Verification.LinkedStance.apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms apply_spec

/-- info: 'Ethos.Verification.LinkedStance.apply_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms apply_comm

/-- info: 'Ethos.Verification.LinkedStance.fold_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fold_inv

/-- info: 'Ethos.Verification.LinkedStance.store_delivery_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms store_delivery_order

/-- info: 'Ethos.Verification.LinkedStance.search_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms search_any

/-- info: 'Ethos.Verification.LinkedStance.clash_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clash_eq

/-- info: 'Ethos.Verification.LinkedStance.clash_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clash_from_eq

/-- info: 'Ethos.Verification.LinkedStance.collisions_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms collisions_from_eq

/-- info: 'Ethos.Verification.LinkedStance.collisions_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms collisions_eq

/-- info: 'Ethos.Verification.LinkedStance.touches_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms touches_eq

/-- info: 'Ethos.Verification.LinkedStance.affected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affected_eq

/-- info: 'Ethos.Verification.LinkedStance.parent_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parent_at_eq

/-- info: 'Ethos.Verification.LinkedStance.parent_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parent_from_eq

/-- info: 'Ethos.Verification.LinkedStance.admits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admits_eq

/-- info: 'Ethos.Verification.LinkedStance.admit_from_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admit_from_step

/-- info: 'Ethos.Verification.LinkedStance.admit_round_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admit_round_eq

/-- info: 'Ethos.Verification.LinkedStance.admit_iterate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admit_iterate_eq

/-- info: 'Ethos.Verification.LinkedStance.admitE_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitE_iter

/-- info: 'Ethos.Verification.LinkedStance.admitted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitted_eq

/-- info: 'Ethos.Verification.LinkedStance.child_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms child_at_eq

/-- info: 'Ethos.Verification.LinkedStance.child_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms child_from_eq

/-- info: 'Ethos.Verification.LinkedStance.top_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms top_at_eq

/-- info: 'Ethos.Verification.LinkedStance.tops_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tops_from_eq

/-- info: 'Ethos.Verification.LinkedStance.tops_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tops_eq

/-- info: 'Ethos.Verification.LinkedStance.member_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms member_from_eq

/-- info: 'Ethos.Verification.LinkedStance.siblings_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms siblings_eq

/-- info: 'Ethos.Verification.LinkedStance.forked_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forked_eq

/-- info: 'Ethos.Verification.LinkedStance.prior_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prior_from_eq

/-- info: 'Ethos.Verification.LinkedStance.legacy_rule_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms legacy_rule_eq

/-- info: 'Ethos.Verification.LinkedStance.first_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_from_eq

/-- info: 'Ethos.Verification.LinkedStance.any_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms any_from_eq

/-- info: 'Ethos.Verification.LinkedStance.outcome_of_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms outcome_of_eq

/-- info: 'Ethos.Verification.LinkedStance.u8N_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms u8N_val

/-- info: 'Ethos.Verification.LinkedStance.guarded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guarded_eq

/-- info: 'Ethos.Verification.LinkedStance.positive_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms positive_eq

/-- info: 'Ethos.Verification.LinkedStance.adm_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adm_held

/-- info: 'Ethos.Verification.LinkedStance.stance_eta' does not depend on any axioms -/
#guard_msgs in
#print axioms stance_eta

/-- info: 'Ethos.Verification.LinkedStance.scope_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms scope_iff

/-- info: 'Ethos.Verification.LinkedStance.admits_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admits_mono

/-- info: 'Ethos.Verification.LinkedStance.admit_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admit_monotone

/-- info: 'Ethos.Verification.LinkedStance.admitted_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitted_fixpoint

/-- info: 'Ethos.Verification.LinkedStance.IB_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IB_succ

/-- info: 'Ethos.Verification.LinkedStance.admits_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admits_cases

/-- info: 'Ethos.Verification.LinkedStance.admitted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitted_iff

/-- info: 'Ethos.Verification.LinkedStance.admitted_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitted_held

/-- info: 'Ethos.Verification.LinkedStance.child_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms child_iff

/-- info: 'Ethos.Verification.LinkedStance.top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms top_iff

/-- info: 'Ethos.Verification.LinkedStance.member_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms member_iff

/-- info: 'Ethos.Verification.LinkedStance.collisions_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms collisions_iff

/-- info: 'Ethos.Verification.LinkedStance.affected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affected_iff

/-- info: 'Ethos.Verification.LinkedStance.canon_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canon_slot

/-- info: 'Ethos.Verification.LinkedStance.fork_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fork_iff

/-- info: 'Ethos.Verification.LinkedStance.root_det' depends on axioms: [propext] -/
#guard_msgs in
#print axioms root_det

/-- info: 'Ethos.Verification.LinkedStance.succ_det' depends on axioms: [propext] -/
#guard_msgs in
#print axioms succ_det

/-- info: 'Ethos.Verification.LinkedStance.adm_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adm_succ

/-- info: 'Ethos.Verification.LinkedStance.adm_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adm_first

/-- info: 'Ethos.Verification.LinkedStance.unamb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unamb

/-- info: 'Ethos.Verification.LinkedStance.fork_needs_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fork_needs_collision

/-- info: 'Ethos.Verification.LinkedStance.anc_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms anc_split

/-- info: 'Ethos.Verification.LinkedStance.anc_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms anc_root

/-- info: 'Ethos.Verification.LinkedStance.child_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms child_parent

/-- info: 'Ethos.Verification.LinkedStance.compareB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compareB

/-- info: 'Ethos.Verification.LinkedStance.top_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms top_unique

/-- info: 'Ethos.Verification.LinkedStance.child_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms child_later

/-- info: 'Ethos.Verification.LinkedStance.IB_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IB_64

/-- info: 'Ethos.Verification.LinkedStance.top_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms top_exists

/-- info: 'Ethos.Verification.LinkedStance.firstFrom_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstFrom_at

/-- info: 'Ethos.Verification.LinkedStance.guarded_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guarded_clean

/-- info: 'Ethos.Verification.LinkedStance.blocked_only_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blocked_only_collision

/-- info: 'Ethos.Verification.LinkedStance.blocked_persists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blocked_persists

/-- info: 'Ethos.Verification.LinkedStance.positive_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive_sound

/-- info: 'Ethos.Verification.LinkedStance.view_from_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_from_eq

/-- info: 'Ethos.Verification.LinkedStance.view_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_eq

/-- info: 'Ethos.Verification.LinkedStance.view_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_cell

/-- info: 'Ethos.Verification.LinkedStance.view_vacant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_vacant

/-- info: 'Ethos.Verification.LinkedStance.view_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_closure

/-- info: 'Ethos.Verification.LinkedStance.view_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_named

/-- info: 'Ethos.Verification.LinkedStance.view_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_head

/-- info: 'Ethos.Verification.LinkedStance.adm_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adm_agree

/-- info: 'Ethos.Verification.LinkedStance.identN_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identN_exact

/-- info: 'Ethos.Verification.LinkedStance.clean_of_collisionless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clean_of_collisionless

/-- info: 'Ethos.Verification.LinkedStance.guarded_delivery_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guarded_delivery_order

/-- info: 'Ethos.Verification.LinkedStance.guarded_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guarded_replay

/-- info: 'Ethos.Verification.LinkedStance.admittedE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admittedE_eq

/-- info: 'Ethos.Verification.LinkedStance.guardedE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guardedE_eq

/-- info: 'Ethos.Verification.LinkedStance.admitted_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitted_transfer

/-- info: 'Ethos.Verification.LinkedStance.tops_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tops_transfer

/-- info: 'Ethos.Verification.LinkedStance.report_headless_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_headless_collision

/-- info: 'Ethos.Verification.LinkedStance.report_headless_collision_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_headless_collision_extracted

/-- info: 'Ethos.Verification.LinkedStance.report_one_head_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_one_head_collision

/-- info: 'Ethos.Verification.LinkedStance.report_one_head_collision_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_one_head_collision_extracted

/-- info: 'Ethos.Verification.LinkedStance.report_first_wins_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_first_wins_order

/-- info: 'Ethos.Verification.LinkedStance.report_first_wins_order_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_first_wins_order_extracted

/-- info: 'Ethos.Verification.LinkedStance.report_collision_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_collision_scope

/-- info: 'Ethos.Verification.LinkedStance.report_collision_scope_extracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_collision_scope_extracted

/-- info: 'Ethos.Verification.LinkedStance.report_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_capacity

/-- info: 'Ethos.Verification.LinkedStance.report_capacity_extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_capacity_extracted

/-- info: 'Ethos.Verification.LinkedStance.empty_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_eq

/-- info: 'Ethos.Verification.LinkedStance.entry_ext' does not depend on any axioms -/
#guard_msgs in
#print axioms entry_ext

/-- info: 'Ethos.Verification.LinkedStance.view_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view_apply

/-- info: 'Ethos.Verification.LinkedStance.apply_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms apply_body

/-- info: 'Ethos.Verification.LinkedStance.witness_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_apply

/-- info: 'Ethos.Verification.LinkedStance.second_witness_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms second_witness_apply

/-- info: 'Ethos.Verification.LinkedStance.stamps_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stamps_apply

/-- info: 'Ethos.Verification.LinkedStance.pending_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pending_apply

/-- info: 'Ethos.Verification.LinkedStance.legacy_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms legacy_apply

/-- info: 'Ethos.Verification.LinkedStance.guarded_blocked_persists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guarded_blocked_persists

/-- info: 'Ethos.Verification.LinkedStance.guarded_positive_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guarded_positive_sound

/-- info: 'Ethos.Verification.LinkedStance.guarded_clean_of_collisionless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms guarded_clean_of_collisionless

/-- info: 'Ethos.Verification.LinkedStance.exact_never_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_never_blocked

/-- info: 'Ethos.Verification.LinkedStance.adm_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adm_grow

/-- info: 'Ethos.Verification.LinkedStance.linked_persists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms linked_persists

/-- info: 'Ethos.Verification.LinkedStance.no_resurrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_resurrection

/-- info: 'Ethos.Verification.LinkedStance.capacity_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capacity_held

/-- info: 'Ethos.Verification.LinkedStance.capacity_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capacity_fold

end Ethos.Verification.LinkedStance
