import Attribution.Funs
import Ethos.Verification.TableClosure

open Aeneas Aeneas.Std Result

/-!
# Attributed records outside the judges (RQ17 §6, §7, §10)

The private `attribution` test target keeps attributed accounts and scoped
assessments in a 64-slot grow-only store keyed by symbolic seal. Every theorem
below is about the extracted bodies, for every in-memory value:

* `merge_comm` (under `conflicts = false`), `merge_assoc`, `merge_idem`,
  `merge_empty`, `insert_comm`, `delivery_order`;
* `closure_monotone`, `closure_fixpoint`, `closure_least`,
  `pending_then_valid`, `self_reference_invalid`;
* `heads_of_store`, `heads_antichain`, `concurrent_antichain`,
  `cross_stream_retires_nothing`, `unsigned_retires_nothing`;
* `cross_reading_retires_nothing`, `heads_per_reading_antichain`,
  `label_reading_invariant`: the interpretation reading is stream identity
  (RQ20 §3, §14), never evidence;
* `profile_join_exact` and the join laws, `label_exact`;
* `no_stipulation_constructor`, `examine_only_mint`;
* kernel evaluations of the report's examples, and of RQ20 §11's completed
  C1 (`reading_in_identity`);
* the standing assessment, a fourth record kind (RQ22 §10): its own streams,
  the licensing rule `eligible` and the label `standing_label`, with
  `standing_extensional` (P1, and P2 for any public-only evaluator),
  `cross_kind_retires_nothing` and `standing_cross_reading_retires_nothing`
  (P3), `eligible_closure` (P4), `eligible_delivery_order` and
  `eligible_irrelevant_append` (P5), `p6_witnesses` (P6),
  `continuation_retires_nothing` (P7), `policy_streams_separate` (P8), and
  kernel evaluations of the twelve isolated cases, S2 and S4; eligibility reads
  the closure of the store restricted to the record's view and requires a
  supporting episode concluding the same (`report_support_checked`,
  `report_view_regression`), a conclusion in its issue's aspect
  (`report_aspect_checked`), and a stability contrast of two distinct episodes
  whose accounts describe different times (`report_one_episode`). The rule is
  conservative: a supporting episode must itself be supported
  (`report_support_warrant`); the mask is discharged only by a conflict account
  of the same target and time, and the mimic, the fink and every completeness
  obligation but concordant appetite are never met (`report_rivals`,
  `p6_witnesses`). Time is read through two established relations only,
  `withinP` and `apartTimesP`: the claim interval must be bounded and contain
  every account and episode the licence uses (`report_scope`,
  `report_episode_scope`), a contrast needs separated accounts
  (`report_overlap`), and a reversed interval establishes nothing
  (`report_malformed`). The trust, interpretation and bridge premises must each
  be stated by a used, grounded premise (`report_premises_stated`), and a
  supporting or concordant episode must rest on an account used as defeasible
  support, never on a declaration alone (`report_declared_episodes`), and
  state its own premises (`report_episode_premises`); a mask conflict lies
  within the supporting episode's own interval (`report_mask_within`); two
  assessments of one episode are no contrast (`report_same_episode`); a
  continuation names an established earlier interval
  (`report_continuation_order`); an episode's accounts lie within its own
  interval (`report_episode_own_time`);
* the evidence view (RQ25 §6, §8): a signed `ViewMode`, the eight-defect
  table `legitimacy` with `legitimate_iff`, eligibility read from the store
  restricted to the view and the signatures inside it (`eligible_view_local`,
  `eligible_append_outside_view`, `eligible_closure` against the view's
  closure), the verifier `verify` with `verify_true` and `verify_eq_issuer`,
  stamps beside the store and read only under a profile bit
  (`stamps_profile_only`), the view bound by the signature
  (`examine_standing_binds`), and kernel witnesses for the three modes and the
  stamp reversal and signing gap (`report_three_modes`, `report_stamps`).

Seals are `U8` in 0..64; the binding assumption (one seal, one content) is an
admission assumption, so `merge_comm` carries `conflicts a b = ok false`.
-/

namespace Ethos.Verification.Attribution

open attribution Ethos.Verification.TableClosure

deriving instance DecidableEq for attribution.Basis, attribution.Time, attribution.Source,
  attribution.Claim, attribution.Account, attribution.Aspect, attribution.Issue,
  attribution.Role, attribution.EvidenceUse, attribution.PremiseKind, attribution.Premise,
  attribution.AppetiteReading, attribution.MotiveReading, attribution.Reading,
  attribution.Consideration, attribution.Conclusion, attribution.Lifted, attribution.Stability,
  attribution.Completeness, attribution.Rival, attribution.Obligation, attribution.Ground,
  attribution.Witness, attribution.StandingIssue, attribution.StandingConclusion,
  attribution.ViewMode

deriving instance DecidableEq for attribution.Assessment, attribution.StandingRecord,
  attribution.Slot, attribution.Store, attribution.Stream, attribution.Profile, attribution.Label,
  attribution.StandingStream, attribution.PolicyRequirements

instance : Inhabited Slot := ⟨.Empty⟩
instance : Inhabited Witness := ⟨⟨.Coverage 0#u8, .Episode, 0#u8, false⟩⟩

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

/-! ## Leaf functions -/

def presentP : Slot → Bool
  | .Empty => false
  | _ => true

def sealP : Slot → Option U8
  | .Empty => none
  | .Account a => some a.«seal»
  | .Assessment a => some a.«seal»
  | .Standing a => some a.«seal»

def mergeSlotP (left right : Slot) : Slot :=
  match left with
  | .Empty => right
  | _ => left

theorem present_eq (s : Slot) : present s = ok (presentP s) := by cases s <;> rfl
theorem seal_of_eq (s : Slot) : seal_of s = ok (sealP s) := by cases s <;> rfl
theorem merge_slot_eq (x y : Slot) : merge_slot x y = ok (mergeSlotP x y) := by cases x <;> rfl

theorem same_time_eq (l r : Time) : same_time l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> simp [same_time]
  split <;> simp_all

theorem same_source_eq (l r : Source) : same_source l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> simp [same_source]

theorem same_claim_eq (l r : Claim) : same_claim l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_basis_eq (l r : Basis) : same_basis l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_aspect_eq (l r : Aspect) : same_aspect l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_account_eq (l r : Account) : same_account l r = ok (decide (l = r)) := by
  cases l; cases r
  simp only [same_account, same_source_eq, same_claim_eq, same_time_eq, same_basis_eq,
    bind_tc_ok, Account.mk.injEq]
  split_ifs <;> simp_all

theorem same_issue_eq (l r : Issue) : same_issue l r = ok (decide (l = r)) := by
  cases l; cases r
  simp only [same_issue, same_aspect_eq, same_time_eq, bind_tc_ok, Issue.mk.injEq]
  split_ifs <;> simp_all

theorem same_use_eq (l r : EvidenceUse) : same_use l r = ok (decide (l = r)) := by
  cases l with | mk s1 r1 => cases r with | mk s2 r2 =>
  cases r1 <;> cases r2 <;> simp [same_use] <;> split <;> simp_all

theorem same_premise_eq (l r : Premise) : same_premise l r = ok (decide (l = r)) := by
  cases l with | mk k1 g1 => cases r with | mk k2 g2 =>
  cases k1 <;> cases k2 <;> simp [same_premise] <;> split <;> simp_all

theorem same_appetite_reading_eq (l r : AppetiteReading) :
    same_appetite_reading l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_motive_reading_eq (l r : MotiveReading) :
    same_motive_reading l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_reading_eq (l r : Reading) : same_reading l r = ok (decide (l = r)) := by
  cases l; cases r
  simp only [same_reading, same_appetite_reading_eq, same_motive_reading_eq, bind_tc_ok,
    Reading.mk.injEq]
  split_ifs <;> simp_all

theorem same_consideration_eq (l r : Consideration) :
    same_consideration l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> simp [same_consideration]

theorem same_conclusion_eq (l r : Conclusion) : same_conclusion l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> simp [same_conclusion, same_claim_eq]

instance : Inhabited EvidenceUse := ⟨⟨0#u8, .DeclarationMade⟩⟩
instance : Inhabited Premise := ⟨⟨.Trust, false⟩⟩
instance : Inhabited Consideration := ⟨.Support 0#u8⟩

theorem idx4 {α : Type} [Inhabited α] (a : Array α 4#usize) :
    Array.index_usize a 0#usize = ok (cell a 0) ∧ Array.index_usize a 1#usize = ok (cell a 1) ∧
    Array.index_usize a 2#usize = ok (cell a 2) ∧ Array.index_usize a 3#usize = ok (cell a 3) :=
  ⟨index_lit a _ (by simp), index_lit a _ (by simp), index_lit a _ (by simp),
    index_lit a _ (by simp)⟩

theorem idx2 {α : Type} [Inhabited α] (a : Array α 2#usize) :
    Array.index_usize a 0#usize = ok (cell a 0) ∧ Array.index_usize a 1#usize = ok (cell a 1) :=
  ⟨index_lit a _ (by simp), index_lit a _ (by simp)⟩

theorem eq4 {α : Type} [Inhabited α] (l r : Array α 4#usize) :
    l = r ↔ (cell l 0 = cell r 0 ∧ cell l 1 = cell r 1 ∧ cell l 2 = cell r 2 ∧
      cell l 3 = cell r 3) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2, h3⟩
    apply array_ext
    intro k hk
    have : k < 4 := by simpa using hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> assumption

theorem eq2 {α : Type} [Inhabited α] (l r : Array α 2#usize) :
    l = r ↔ (cell l 0 = cell r 0 ∧ cell l 1 = cell r 1) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    apply array_ext
    intro k hk
    have : k < 2 := by simpa using hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption

theorem same_evidence_eq (l r : Array EvidenceUse 4#usize) :
    same_evidence l r = ok (decide (l = r)) := by
  obtain ⟨a0, a1, a2, a3⟩ := idx4 l
  obtain ⟨b0, b1, b2, b3⟩ := idx4 r
  simp only [same_evidence, a0, a1, a2, a3, b0, b1, b2, b3, same_use_eq, bind_tc_ok]
  simp only [eq4 l r]
  split_ifs <;> simp_all

theorem same_premises_eq (l r : Array Premise 4#usize) :
    same_premises l r = ok (decide (l = r)) := by
  obtain ⟨a0, a1, a2, a3⟩ := idx4 l
  obtain ⟨b0, b1, b2, b3⟩ := idx4 r
  simp only [same_premises, a0, a1, a2, a3, b0, b1, b2, b3, same_premise_eq, bind_tc_ok]
  simp only [eq4 l r]
  split_ifs <;> simp_all

theorem same_considerations_eq (l r : Array Consideration 4#usize) :
    same_considerations l r = ok (decide (l = r)) := by
  obtain ⟨a0, a1, a2, a3⟩ := idx4 l
  obtain ⟨b0, b1, b2, b3⟩ := idx4 r
  simp only [same_considerations, a0, a1, a2, a3, b0, b1, b2, b3, same_consideration_eq,
    bind_tc_ok]
  simp only [eq4 l r]
  split_ifs <;> simp_all

theorem ite_ok (c : Prop) [Decidable c] (x : Bool) :
    (if c then ok x else ok false : Result Bool) = ok (decide c && x) := by
  by_cases h : c <;> simp [h]

theorem same_assessment_eq (l r : Assessment) : same_assessment l r = ok (decide (l = r)) := by
  cases l with | mk s a c p rd i t k e eu pr pu co cu su sv =>
  cases r with | mk s' a' c' p' rd' i' t' k' e' eu' pr' pu' co' cu' su' sv' =>
  obtain ⟨a0, a1⟩ := idx2 su
  obtain ⟨b0, b1⟩ := idx2 su'
  simp only [same_assessment, same_reading_eq, same_issue_eq, same_time_eq, same_conclusion_eq,
    same_evidence_eq, same_premises_eq, same_considerations_eq, a0, a1, b0, b1, bind_tc_ok,
    ite_ok, decide_eq_true_eq, Assessment.mk.injEq, eq2 su su', Bool.decide_and,
    Bool.and_assoc]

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

theorem same_lifted_eq (l r : Lifted) : same_lifted l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_stability_eq (l r : Stability) : same_stability l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_completeness_eq (l r : Completeness) :
    same_completeness l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_rival_eq (l r : Rival) : same_rival l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_obligation_eq (l r : Obligation) : same_obligation l r = ok (decide (l = r)) := by
  cases l <;> cases r <;>
    simp [same_obligation, same_stability_eq, same_completeness_eq, same_rival_eq]

theorem same_ground_eq (l r : Ground) : same_ground l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_witness_eq (l r : Witness) : same_witness l r = ok (decide (l = r)) := by
  cases l; cases r
  simp only [same_witness, same_obligation_eq, same_ground_eq, bind_tc_ok, Witness.mk.injEq]
  split_ifs <;> simp_all

theorem idx6 {α : Type} [Inhabited α] (a : Array α 6#usize) :
    Array.index_usize a 0#usize = ok (cell a 0) ∧ Array.index_usize a 1#usize = ok (cell a 1) ∧
    Array.index_usize a 2#usize = ok (cell a 2) ∧ Array.index_usize a 3#usize = ok (cell a 3) ∧
    Array.index_usize a 4#usize = ok (cell a 4) ∧ Array.index_usize a 5#usize = ok (cell a 5) :=
  ⟨index_lit a _ (by simp), index_lit a _ (by simp), index_lit a _ (by simp),
    index_lit a _ (by simp), index_lit a _ (by simp), index_lit a _ (by simp)⟩

theorem idx3 {α : Type} [Inhabited α] (a : Array α 3#usize) :
    Array.index_usize a 0#usize = ok (cell a 0) ∧ Array.index_usize a 1#usize = ok (cell a 1) ∧
    Array.index_usize a 2#usize = ok (cell a 2) :=
  ⟨index_lit a _ (by simp), index_lit a _ (by simp), index_lit a _ (by simp)⟩

theorem eq6 {α : Type} [Inhabited α] (l r : Array α 6#usize) :
    l = r ↔ (cell l 0 = cell r 0 ∧ cell l 1 = cell r 1 ∧ cell l 2 = cell r 2 ∧
      cell l 3 = cell r 3 ∧ cell l 4 = cell r 4 ∧ cell l 5 = cell r 5) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    apply array_ext
    intro k hk
    have : k < 6 := by simpa using hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem same_witnesses_eq (l r : Array Witness 6#usize) :
    same_witnesses l r = ok (decide (l = r)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := idx6 l
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := idx6 r
  simp only [same_witnesses, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, same_witness_eq,
    bind_tc_ok]
  simp only [eq6 l r]
  split_ifs <;> simp_all

theorem same_standing_issue_eq (l r : StandingIssue) :
    same_standing_issue l r = ok (decide (l = r)) := by
  cases l; cases r
  simp only [same_standing_issue, same_aspect_eq, same_time_eq, bind_tc_ok,
    StandingIssue.mk.injEq]
  split_ifs <;> simp_all

theorem same_standing_conclusion_eq (l r : StandingConclusion) :
    same_standing_conclusion l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> simp [same_standing_conclusion, same_lifted_eq]

theorem same_continuation_eq (l r : Option U8) :
    same_continuation l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> simp [same_continuation]

theorem same_view_mode_eq (l r : ViewMode) : same_view_mode l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem same_standing_eq (l r : StandingRecord) :
    same_standing l r = ok (decide (l = r)) := by
  cases l with | mk s a p rd i v md sp cu t k w wu e eu pr pu co cou su sv cn =>
  cases r with
  | mk s' a' p' rd' i' v' md' sp' cu' t' k' w' wu' e' eu' pr' pu' co' cou' su' sv' cn' =>
  obtain ⟨a0, a1⟩ := idx2 su
  obtain ⟨b0, b1⟩ := idx2 su'
  simp only [same_standing, same_reading_eq, same_standing_issue_eq, same_time_eq,
    same_standing_conclusion_eq, same_witnesses_eq, same_evidence_eq, same_premises_eq,
    same_considerations_eq, same_continuation_eq, same_table_eq, same_view_mode_eq, a0, a1, b0,
    b1, bind_tc_ok,
    ite_ok,
    decide_eq_true_eq, StandingRecord.mk.injEq, eq2 su su', Bool.decide_and, Bool.and_assoc]

theorem same_slot_eq (l r : Slot) : same_slot l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> simp [same_slot, same_account_eq, same_assessment_eq, same_standing_eq]

/-! ## The store: insertion, merge, conflicts -/

def emptyStore : Store := ⟨Array.repeat 64#usize .Empty⟩

def insertP (s : Store) (x : Slot) : Store :=
  match sealP x with
  | none => s
  | some k =>
    if 64 ≤ k.val then s
    else ⟨tab (fun j => if j = k.val then mergeSlotP (cell s.slots k.val) x else cell s.slots j)⟩

def conflictP (s : Store) (x : Slot) : Bool :=
  match sealP x with
  | none => false
  | some k => if 64 ≤ k.val then false
    else presentP (cell s.slots k.val) && !decide (cell s.slots k.val = x)

def mergeP (a b : Store) : Store := ⟨tab (fun k => mergeSlotP (cell a.slots k) (cell b.slots k))⟩

/-- Two slots disagree: both present, different content. -/
def clash (x y : Slot) : Bool := presentP x && presentP y && !decide (x = y)

def conflictsP (a b : Store) : Bool := anyFrom 0 (fun k => clash (cell a.slots k) (cell b.slots k))

theorem store_ext {a b : Store} (h : ∀ j < 64, cell a.slots j = cell b.slots j) : a = b := by
  cases a; cases b; congr 1; exact array_ext (fun j hj => h j (by simpa using hj))


theorem insert_eq (s : Store) (x : Slot) : attribution.insert s x = ok (insertP s x) := by
  unfold attribution.insert insertP
  rw [seal_of_eq]
  simp only [bind_tc_ok]
  cases sealP x with
  | none => rfl
  | some k =>
    simp only
    by_cases h : 64 ≤ k.val
    · simp [ge_64 k h, h]
    · have hk : k.val < 64 := by omega
      simp only [not_ge_64 k hk, if_false, h, lift, bind_tc_ok, index_cast _ _ (lt64 k hk),
        merge_slot_eq, update_cast _ _ _ hk]

theorem conflict_eq (s : Store) (x : Slot) : conflict s x = ok (conflictP s x) := by
  unfold conflict conflictP
  rw [seal_of_eq]
  simp only [bind_tc_ok]
  cases sealP x with
  | none => rfl
  | some k =>
    simp only
    by_cases h : 64 ≤ k.val
    · simp [ge_64 k h, h]
    · have hk : k.val < 64 := by omega
      simp only [not_ge_64 k hk, if_false, h, lift, bind_tc_ok, index_cast _ _ (lt64 k hk),
        present_eq, same_slot_eq]
      cases presentP (cell s.slots k.val) <;> simp

theorem merge_from_step (left right : Store) (i : U8) (h : i.val < 64) :
    merge_from left right i = (i + 1#u8) >>= fun j =>
      merge_from ⟨tab (fun k => if k = i.val then mergeSlotP (cell left.slots k)
        (cell right.slots k) else cell left.slots k)⟩ right j := by
  rw [merge_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h),
    merge_slot_eq, update_cast _ _ _ h]
  congr 1; funext j; congr 2
  apply tab_ext; intro k hk; split <;> simp_all

theorem merge_eq (a b : Store) : merge a b = ok (mergeP a b) := by
  have loop := map_loop (fun i out => merge_from ⟨out⟩ b i) Store.mk
    (fun k x => mergeSlotP x (cell b.slots k))
    (fun i out h => by rw [merge_from, if_pos (ge_64 i h)])
    (fun i out h => by rw [merge_from_step _ _ i h])
    64 0#u8 a.slots (by rw [v0])
  unfold merge mergeP
  rw [show a = ⟨a.slots⟩ from rfl, loop]
  simp

theorem conflicts_from_step (l r : Store) (i : U8) (h : i.val < 64) :
    conflicts_from l r i =
      if clash (cell l.slots i.val) (cell r.slots i.val) then ok true
      else (i + 1#u8) >>= conflicts_from l r := by
  rw [conflicts_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h), present_eq,
    same_slot_eq, clash]
  by_cases e1 : presentP (cell l.slots i.val) = true <;>
    by_cases e2 : presentP (cell r.slots i.val) = true <;>
    by_cases e : cell l.slots i.val = cell r.slots i.val <;> simp [e1, e2, e]

theorem conflicts_eq (a b : Store) : conflicts a b = ok (conflictsP a b) := by
  have loop := search_loop (conflicts_from a b) (fun k => clash (cell a.slots k) (cell b.slots k))
    true (fun i h => by rw [conflicts_from, if_pos (ge_64 i h)]; rfl)
    (fun i h => conflicts_from_step a b i h) 64 0#u8 (by rw [v0])
  unfold conflicts conflictsP
  rw [loop, v0]
  cases anyFrom 0 _ <;> rfl

theorem conflicts_false {a b : Store} (h : conflicts a b = ok false) :
    ∀ k < 64, clash (cell a.slots k) (cell b.slots k) = false := by
  rw [conflicts_eq] at h
  have e : conflictsP a b = false := by simpa using h
  intro k hk
  cases c : clash (cell a.slots k) (cell b.slots k)
  · rfl
  · have t : anyFrom 0 (fun k => clash (cell a.slots k) (cell b.slots k)) = true :=
      anyFrom_true.mpr ⟨k, Nat.zero_le _, hk, c⟩
    rw [conflictsP, t] at e
    cases e

theorem merge_slot_assoc (x y z : Slot) :
    mergeSlotP (mergeSlotP x y) z = mergeSlotP x (mergeSlotP y z) := by
  cases x <;> rfl

theorem merge_slot_comm (x y : Slot) (h : clash x y = false) :
    mergeSlotP x y = mergeSlotP y x := by
  cases x <;> cases y <;> simp_all [clash, presentP, mergeSlotP]

/-- Merge is associative, with no hypothesis. -/
theorem merge_assoc (a b c : Store) :
    (do let ab ← merge a b; merge ab c) = (do let bc ← merge b c; merge a bc) := by
  simp only [merge_eq, bind_tc_ok, Result.ok.injEq]
  apply store_ext; intro j hj
  simp [mergeP, cell_tab _ hj, merge_slot_assoc]

theorem merge_idem (a : Store) : merge a a = ok a := by
  rw [merge_eq, Result.ok.injEq]
  apply store_ext; intro j hj
  simp only [mergeP, cell_tab _ hj]
  cases cell a.slots j <;> rfl

theorem cell_empty (j : Nat) (h : j < 64) : cell emptyStore.slots j = .Empty := by
  simp [emptyStore, repeat_tab, cell_tab _ h]

theorem merge_empty (a : Store) : merge a emptyStore = ok a ∧ merge emptyStore a = ok a := by
  simp only [merge_eq, Result.ok.injEq]
  constructor <;> apply store_ext <;> intro j hj <;>
    simp only [mergeP, cell_tab _ hj, cell_empty j hj]
  · cases cell a.slots j <;> rfl
  · rfl

/-- Merge is commutative exactly when no seal carries two contents (§10.1's
    binding assumption, checked by `conflicts`). -/
theorem merge_comm (a b : Store) (h : conflicts a b = ok false) : merge a b = merge b a := by
  simp only [merge_eq, Result.ok.injEq]
  apply store_ext; intro j hj
  simp only [mergeP, cell_tab _ hj]
  exact merge_slot_comm _ _ (conflicts_false h j hj)

theorem insert_cell (s : Store) (x : Slot) (j : Nat) (hj : j < 64) :
    cell (insertP s x).slots j =
      match sealP x with
      | some k => if k.val = j then mergeSlotP (cell s.slots j) x else cell s.slots j
      | none => cell s.slots j := by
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

/-- Two insertions commute unless one seal would carry two contents. -/
theorem insert_comm (s : Store) (x y : Slot) (h : x = y ∨ sealP x ≠ sealP y) :
    (do let t ← attribution.insert s x; attribution.insert t y) =
      (do let t ← attribution.insert s y; attribution.insert t x) := by
  simp only [insert_eq, bind_tc_ok, Result.ok.injEq]
  apply store_ext; intro j hj
  rw [insert_cell _ _ _ hj, insert_cell _ _ _ hj, insert_cell _ _ _ hj, insert_cell _ _ _ hj]
  rcases h with rfl | h
  · rfl
  cases hx : sealP x <;> cases hy : sealP y <;> simp only
  rename_i k l
  by_cases ek : k.val = j <;> by_cases el : l.val = j <;> simp only [ek, el, if_true, if_false]
  exact absurd (by rw [hx, hy, (u8_eq k l).mpr (by omega)]) h

/-- Deliveries are equal sets: any permutation of compatible records folds to
    the same store. -/
theorem delivery_order {l l' : List Slot} (p : l.Perm l')
    (h : ∀ x ∈ l, ∀ y ∈ l, x = y ∨ sealP x ≠ sealP y) (s : Store) :
    l.foldl insertP s = l'.foldl insertP s := by
  induction p generalizing s with
  | nil => rfl
  | cons x _ ih =>
    exact ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) _
  | swap x y t =>
    simp only [List.foldl_cons]
    have c := insert_comm s y x (h y (by simp) x (by simp))
    simp only [insert_eq, bind_tc_ok, Result.ok.injEq] at c
    rw [c]
  | trans p1 _ ih1 ih2 =>
    rw [ih1 h, ih2 (fun a ha b hb => h a (p1.mem_iff.mpr ha) b (p1.mem_iff.mpr hb))]

/-! ## Validity: the least dependency closure

`round` is one Kleene step; `iterate` repeats it from the empty table, stopping
early at a fixed point. `closure` is the least fixed point (`closure_least`,
`closure_fixpoint`): a record is valid when present at its own seal and every
used reference is valid. -/


def readyP (t : Table) (sl : U8) : Bool := decide (sl.val < 64) && cell t sl.val

def citesP (t : Table) (sl used : U8) (position : Nat) : Bool :=
  decide (used.val ≤ position) || readyP t sl

/-- A grounded witness in use names a valid record; a gap names nothing (RQ22 P4). -/
def groundsP (t : Table) (w : Witness) (used : U8) (position : Nat) : Bool :=
  decide (used.val ≤ position) || !w.grounded || readyP t w.«seal»

/-- The earlier interval ends before the later begins, both well formed;
    never anything unspecified (§10.2). -/
def precedesP : Time → Time → Bool
  | .At x, .At y => decide (x.val < y.val)
  | .At x, .Between c d => decide (c.val ≤ d.val) && decide (x.val < c.val)
  | .Between a b, .At y => decide (a.val ≤ b.val) && decide (b.val < y.val)
  | .Between a b, .Between c d =>
    decide (a.val ≤ b.val) && decide (c.val ≤ d.val) && decide (b.val < c.val)
  | _, _ => false

theorem precedes_ne {t u : Time} (h : precedesP t u = true) : t ≠ u := by
  intro e; subst e
  cases t <;> simp [precedesP] at h; omega

/-- A continuation names a valid standing record of the same assessor, policy,
    reading, target, aspect, domain and frame, over an established earlier
    interval (§10.2). -/
def continuesP (s : Store) (t : Table) (a : StandingRecord) : Bool :=
  match a.continuation with
  | none => true
  | some c => readyP t c &&
    match cell s.slots c.val with
    | .Standing p => decide (p.assessor = a.assessor) && decide (p.policy = a.policy) &&
        decide (p.reading = a.reading) && decide (p.issue.target = a.issue.target) &&
        decide (p.issue.aspect = a.issue.aspect) && decide (p.issue.domain = a.issue.domain) &&
        decide (p.issue.frame = a.issue.frame) && precedesP p.issue.interval a.issue.interval
    | _ => false

def standingCountsP (a : StandingRecord) (index : Nat) : Bool :=
  decide (a.«seal».val = index) && decide (a.witnesses_used.val ≤ 6) &&
    decide (a.evidence_used.val ≤ 4) && decide (a.premises_used.val ≤ 4) &&
    decide (a.considerations_used.val ≤ 4) && decide (a.supersedes_used.val ≤ 2)

def standingCitesP (t : Table) (a : StandingRecord) : Bool :=
  citesP t (cell a.evidence 0).«seal» a.evidence_used 0 &&
    citesP t (cell a.evidence 1).«seal» a.evidence_used 1 &&
    citesP t (cell a.evidence 2).«seal» a.evidence_used 2 &&
    citesP t (cell a.evidence 3).«seal» a.evidence_used 3 &&
    citesP t (cell a.supersedes 0) a.supersedes_used 0 &&
    citesP t (cell a.supersedes 1) a.supersedes_used 1

def standingGroundsP (t : Table) (a : StandingRecord) : Bool :=
  groundsP t (cell a.witnesses 0) a.witnesses_used 0 &&
    groundsP t (cell a.witnesses 1) a.witnesses_used 1 &&
    groundsP t (cell a.witnesses 2) a.witnesses_used 2 &&
    groundsP t (cell a.witnesses 3) a.witnesses_used 3 &&
    groundsP t (cell a.witnesses 4) a.witnesses_used 4 &&
    groundsP t (cell a.witnesses 5) a.witnesses_used 5

def standingAdmissibleP (s : Store) (a : StandingRecord) (index : Nat) (t : Table) : Bool :=
  standingCountsP a index && standingCitesP t a && standingGroundsP t a && continuesP s t a

def admissibleP (s : Store) (x : Slot) (index : Nat) (t : Table) : Bool :=
  match x with
  | .Empty => false
  | .Account a => decide (a.«seal».val = index)
  | .Assessment a =>
    decide (a.«seal».val = index) && decide (a.evidence_used.val ≤ 4) &&
      decide (a.supersedes_used.val ≤ 2) && decide (a.premises_used.val ≤ 4) &&
      decide (a.considerations_used.val ≤ 4) &&
      citesP t (cell a.evidence 0).«seal» a.evidence_used 0 &&
      citesP t (cell a.evidence 1).«seal» a.evidence_used 1 &&
      citesP t (cell a.evidence 2).«seal» a.evidence_used 2 &&
      citesP t (cell a.evidence 3).«seal» a.evidence_used 3 &&
      citesP t (cell a.supersedes 0) a.supersedes_used 0 &&
      citesP t (cell a.supersedes 1) a.supersedes_used 1
  | .Standing a => standingAdmissibleP s a index t

def roundP (s : Store) (t : Table) : Table := tab (fun k => admissibleP s (cell s.slots k) k t)

def iterE (s : Store) (t : Table) : Nat → Table
  | 0 => t
  | n + 1 => if roundP s t = t then t else iterE s (roundP s t) n

theorem ready_eq (t : Table) (sl : U8) : ready t sl = ok (readyP t sl) := by
  unfold ready readyP
  by_cases h : sl.val < 64
  · have hl : sl < 64#u8 := by rw [u8_lt, v64]; exact h
    simp [hl, h, lift, index_cast _ _ (lt64 sl h)]
  · have hl : ¬ sl < 64#u8 := by rw [u8_lt, v64]; exact h
    simp [hl, h]

theorem cites_eq (t : Table) (sl used position : U8) :
    cites t sl used position = ok (citesP t sl used position.val) := by
  unfold cites citesP
  by_cases h : used.val ≤ position.val
  · simp [(u8_le used position).mpr h, h]
  · have hn : ¬ used <= position := fun e => h ((u8_le _ _).mp e)
    simp [hn, h, ready_eq]

theorem lit1 : (1#u8).val = 1 := by simp
theorem lit2 : (2#u8).val = 2 := by simp
theorem lit3 : (3#u8).val = 3 := by simp
theorem lit4 : (4#u8).val = 4 := by simp

theorem lit5 : (5#u8).val = 5 := by simp
theorem lit6 : (6#u8).val = 6 := by simp

theorem grounds_eq (t : Table) (w : Witness) (used position : U8) :
    grounds t w used position = ok (groundsP t w used position.val) := by
  unfold grounds groundsP
  by_cases h : used.val ≤ position.val
  · simp [(u8_le used position).mpr h, h]
  · have hn : ¬ used <= position := fun e => h ((u8_le _ _).mp e)
    cases w.grounded <;> simp [hn, h, ready_eq]

theorem ready_lt {t : Table} {c : U8} (h : readyP t c = true) : c.val < 64 := by
  simp only [readyP, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem precedes_eq (t u : Time) : precedes t u = ok (precedesP t u) := by
  cases t <;> cases u <;> simp [precedes, precedesP, ite_ok, Bool.and_assoc]

theorem continues_eq (s : Store) (t : Table) (a : StandingRecord) :
    continues s t a = ok (continuesP s t a) := by
  unfold continues continuesP
  cases hc : a.continuation with
  | none => rfl
  | some c =>
    simp only [ready_eq, bind_tc_ok]
    cases r : readyP t c
    · simp
    · simp only [if_true, lift, bind_tc_ok, index_cast _ _ (lt64 c (ready_lt r)), Bool.true_and]
      cases cell s.slots c.val <;>
        simp [same_reading_eq, same_aspect_eq, precedes_eq, ite_ok, Bool.and_assoc]

theorem standing_counts_eq (a : StandingRecord) (index : U8) :
    standing_counts a index = ok (standingCountsP a index.val) := by
  simp only [standing_counts, standingCountsP, ite_ok, u8_eq, u8_le, lit2, lit4, lit6,
    Bool.and_assoc]

theorem standing_cites_eq (t : Table) (a : StandingRecord) :
    standing_cites t a = ok (standingCitesP t a) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 a.evidence
  obtain ⟨s0, s1⟩ := idx2 a.supersedes
  simp only [standing_cites, standingCitesP, e0, e1, e2, e3, s0, s1, cites_eq, bind_tc_ok,
    ite_ok, v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.and_assoc]

theorem standing_grounds_eq (t : Table) (a : StandingRecord) :
    standing_grounds t a = ok (standingGroundsP t a) := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := idx6 a.witnesses
  simp only [standing_grounds, standingGroundsP, w0, w1, w2, w3, w4, w5, grounds_eq, bind_tc_ok,
    ite_ok, v0, lit1, lit2, lit3, lit4, lit5, Bool.decide_eq_true, Bool.and_assoc]

theorem standing_admissible_eq (s : Store) (a : StandingRecord) (index : U8) (t : Table) :
    standing_admissible s a index t = ok (standingAdmissibleP s a index.val t) := by
  simp only [standing_admissible, standingAdmissibleP, standing_counts_eq, standing_cites_eq,
    standing_grounds_eq, continues_eq, bind_tc_ok, ite_ok, Bool.decide_eq_true, Bool.and_assoc]

theorem admissible_eq (s : Store) (x : Slot) (index : U8) (t : Table) :
    admissible s x index t = ok (admissibleP s x index.val t) := by
  cases x with
  | Empty => rfl
  | Account a => simp [admissible, admissibleP, u8_eq]
  | Assessment a =>
    obtain ⟨e0, e1, e2, e3⟩ := idx4 a.evidence
    obtain ⟨s0, s1⟩ := idx2 a.supersedes
    simp only [admissible, admissibleP, e0, e1, e2, e3, s0, s1, cites_eq, bind_tc_ok, ite_ok,
      u8_eq, u8_le, v0, lit1, lit2, lit3, lit4, Bool.decide_eq_true, Bool.and_assoc]
  | Standing a => simp only [admissible, admissibleP, standing_admissible_eq]

theorem round_from_step (s : Store) (t : Table) (i : U8) (out : Table) (h : i.val < 64) :
    round_from s t i out = (i + 1#u8) >>= fun j =>
      round_from s t j (tab (fun k => if k = i.val then admissibleP s (cell s.slots k) k t
        else cell out k)) := by
  rw [round_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h),
    admissible_eq, update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

theorem round_eq (s : Store) (t : Table) : round s t = ok (roundP s t) := by
  have loop := map_loop (fun i out => round_from s t i out) id
    (fun k _ => admissibleP s (cell s.slots k) k t)
    (fun i out h => by rw [round_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [round_from_step _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold round roundP
  rw [loop]
  simp

theorem iterate_eq (s : Store) : ∀ n (fuel : U8) (t : Table), fuel.val = n →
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

theorem iterE_iter (s : Store) : ∀ n t, iterE s t n = (roundP s)^[n] t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    rw [iterE, Function.iterate_succ_apply]
    by_cases e : roundP s t = t
    · rw [if_pos e, e, Function.iterate_fixed e]
    · rw [if_neg e, ih]

theorem closure_eq (s : Store) : closure s = ok ((roundP s)^[64] emptyTable) := by
  unfold closure
  rw [repeat_false, iterate_eq s 64 64#u8 _ v64, iterE_iter]

theorem valid_eq (s : Store) (sl fuel : U8) :
    valid s sl fuel =
      ok (decide (sl.val < 64) && cell ((roundP s)^[fuel.val] emptyTable) sl.val) := by
  unfold valid
  by_cases h : sl.val < 64
  · simp only [not_ge_64 sl h, if_false, repeat_false, iterate_eq s fuel.val fuel _ rfl,
      iterE_iter, bind_tc_ok, lift, index_cast _ _ (lt64 sl h), h, decide_true,
      Bool.true_and]
  · simp [ge_64 sl (by omega), h]

/-! ### Monotonicity, fixed point, leastness -/

/-- `a` is contained in `b`: every present slot of `a` is the same in `b`. -/
def Sub (a b : Store) : Prop := ∀ k < 64, cell a.slots k = .Empty ∨ cell a.slots k = cell b.slots k

theorem cites_mono {t t' : Table} (h : Le t t') (sl used : U8) (position : Nat)
    (c : citesP t sl used position = true) : citesP t' sl used position = true := by
  simp only [citesP, readyP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  rcases c with c | ⟨l, c⟩
  · exact Or.inl c
  · exact Or.inr ⟨l, h _ l c⟩

theorem grounds_mono {t t' : Table} (h : Le t t') (w : Witness) (used : U8) (position : Nat)
    (c : groundsP t w used position = true) : groundsP t' w used position = true := by
  simp only [groundsP, readyP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  rcases c with (c | c) | ⟨l, c⟩
  · exact Or.inl (Or.inl c)
  · exact Or.inl (Or.inr c)
  · exact Or.inr ⟨l, h _ l c⟩

theorem continues_mono {a b : Store} (hs : Sub a b) {t t' : Table} (h : Le t t')
    (p : StandingRecord) (c : continuesP a t p = true) : continuesP b t' p = true := by
  unfold continuesP at c ⊢
  cases hc : p.continuation with
  | none => rfl
  | some x =>
    rw [hc] at c
    simp only [Bool.and_eq_true] at c
    obtain ⟨r, m⟩ := c
    have l := ready_lt r
    have r' : readyP t' x = true := by
      simp only [readyP, Bool.and_eq_true, decide_eq_true_eq] at r ⊢
      exact ⟨r.1, h _ r.1 r.2⟩
    simp only [r', Bool.true_and]
    rcases hs x.val l with e | e
    · rw [e] at m; cases m
    · rw [← e]; exact m

theorem standing_admissible_mono {a b : Store} (hs : Sub a b) {t t' : Table} (h : Le t t')
    (p : StandingRecord) (k : Nat) (c : standingAdmissibleP a p k t = true) :
    standingAdmissibleP b p k t' = true := by
  simp only [standingAdmissibleP, standingCitesP, standingGroundsP, Bool.and_eq_true] at c ⊢
  obtain ⟨⟨⟨n, ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, d0⟩, d1⟩⟩, ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩⟩, q⟩ := c
  exact ⟨⟨⟨n, ⟨⟨⟨⟨⟨cites_mono h _ _ _ c0, cites_mono h _ _ _ c1⟩, cites_mono h _ _ _ c2⟩,
    cites_mono h _ _ _ c3⟩, cites_mono h _ _ _ d0⟩, cites_mono h _ _ _ d1⟩⟩,
    ⟨⟨⟨⟨⟨grounds_mono h _ _ _ g0, grounds_mono h _ _ _ g1⟩, grounds_mono h _ _ _ g2⟩,
    grounds_mono h _ _ _ g3⟩, grounds_mono h _ _ _ g4⟩, grounds_mono h _ _ _ g5⟩⟩,
    continues_mono hs h p q⟩

theorem admissible_mono {a b : Store} (hs : Sub a b) {t t' : Table} (h : Le t t') (x : Slot)
    (k : Nat) (c : admissibleP a x k t = true) : admissibleP b x k t' = true := by
  cases x with
  | Empty => cases c
  | Account a => exact c
  | Assessment a =>
    simp only [admissibleP, Bool.and_eq_true] at c ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, c0⟩, c1⟩, c2⟩, c3⟩, d0⟩, d1⟩ := c
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, cites_mono h _ _ _ c0⟩, cites_mono h _ _ _ c1⟩,
      cites_mono h _ _ _ c2⟩, cites_mono h _ _ _ c3⟩, cites_mono h _ _ _ d0⟩,
      cites_mono h _ _ _ d1⟩
  | Standing p => exact standing_admissible_mono hs h p k c

theorem round_mono {a b : Store} (hs : Sub a b) {t t' : Table} (h : Le t t') :
    Le (roundP a t) (roundP b t') := by
  intro k hk c
  simp only [roundP, cell_tab _ hk] at c ⊢
  rcases hs k hk with e | e
  · rw [e] at c; cases c
  · rw [← e]; exact admissible_mono hs h _ _ c

theorem sub_refl (a : Store) : Sub a a := fun _ _ => Or.inr rfl

theorem round_monotone (s : Store) : Monotone (roundP s) :=
  fun _ _ h => round_mono (sub_refl s) h

/-- A superset store validates a superset: closure is monotone in the raw set. -/
theorem closure_monotone {a b : Store} (hs : Sub a b) {t t' : Table}
    (ht : closure a = ok t) (ht' : closure b = ok t') : Le t t' := by
  rw [closure_eq, Result.ok.injEq] at ht ht'
  subst ht; subst ht'
  exact iter_monotone _ _ (fun _ _ h => round_mono hs h) 64

theorem merge_extends (a b : Store) : Sub a (mergeP a b) := by
  intro k hk
  simp only [mergeP, cell_tab _ hk]
  cases cell a.slots k <;> simp [mergeSlotP]

theorem merge_extends_right (a b : Store) (h : conflicts a b = ok false) : Sub b (mergeP a b) := by
  intro k hk
  simp only [mergeP, cell_tab _ hk]
  rw [merge_slot_comm _ _ (conflicts_false h k hk)]
  cases cell b.slots k <;> simp [mergeSlotP]

theorem insert_extends (s : Store) (x : Slot) : Sub s (insertP s x) := by
  intro k hk
  rw [insert_cell _ _ _ hk]
  cases sealP x with
  | none => exact Or.inr rfl
  | some j =>
    simp only
    split
    · cases cell s.slots k <;> simp [mergeSlotP]
    · exact Or.inr rfl

/-- The closure lies below every table the round does not enlarge. -/
theorem closure_least (s : Store) (u : Table) (pre : Le (roundP s u) u) {t : Table}
    (ht : closure s = ok t) : Le t u := by
  rw [closure_eq, Result.ok.injEq] at ht
  subst ht
  exact iter_least _ (round_monotone s) u pre 64

/-- The closure is a fixed point of one round: a record is valid exactly when
    its own admission test holds against the valid records. -/
theorem closure_fixpoint (s : Store) {t : Table} (ht : closure s = ok t) : roundP s t = t := by
  rw [closure_eq, Result.ok.injEq] at ht
  subst ht
  exact iter_fixpoint _ (round_monotone s)

/-- A used reference: an evidence position or a superseded position below its count. -/
def Cites (a : Assessment) (p : U8) : Prop :=
  (∃ j < 4, j < a.evidence_used.val ∧ (cell a.evidence j).«seal» = p) ∨
  (∃ j < 2, j < a.supersedes_used.val ∧ cell a.supersedes j = p)

theorem cites_needed {s : Store} {a : Assessment} {p : U8} (c : Cites a p) {k : Nat} {t : Table}
    (h : admissibleP s (.Assessment a) k t = true) : p.val < 64 ∧ cell t p.val = true := by
  simp only [admissibleP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, c0⟩, c1⟩, c2⟩, c3⟩, d0⟩, d1⟩ := h
  have use : ∀ (q used : U8) (j : Nat), j < used.val → citesP t q used j = true →
      q.val < 64 ∧ cell t q.val = true := by
    intro q used j l h
    simp only [citesP, readyP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · exact h
  rcases c with ⟨j, hj, l, e⟩ | ⟨j, hj, l, e⟩
  · subst e
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact use _ _ _ l c0
    · exact use _ _ _ l c1
    · exact use _ _ _ l c2
    · exact use _ _ _ l c3
  · subst e
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact use _ _ _ l d0
    · exact use _ _ _ l d1

theorem valid_at (s : Store) {t : Table} (ht : closure s = ok t) (k : Nat) (hk : k < 64) :
    cell t k = admissibleP s (cell s.slots k) k t := by
  have e := congrArg (fun u => cell u k) (closure_fixpoint s ht)
  simp only [roundP, cell_tab _ hk] at e
  exact e.symm

/-- Admission bounds every count by its slots: a count beyond them is
    rejected, never truncated. -/
theorem admitted_bounds {s : Store} {a : Assessment} {k : Nat} {t : Table}
    (h : admissibleP s (.Assessment a) k t = true) :
    a.evidence_used.val ≤ 4 ∧ a.supersedes_used.val ≤ 2 ∧ a.premises_used.val ≤ 4 ∧
      a.considerations_used.val ≤ 4 := by
  simp only [admissibleP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, e⟩, u⟩, p⟩, c⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨e, u, p, c⟩

theorem valid_bounds (s : Store) {t : Table} (ht : closure s = ok t) (k : Nat) (hk : k < 64)
    (a : Assessment) (hs : cell s.slots k = .Assessment a) (v : cell t k = true) :
    a.evidence_used.val ≤ 4 ∧ a.supersedes_used.val ≤ 2 ∧ a.premises_used.val ≤ 4 ∧
      a.considerations_used.val ≤ 4 := by
  rw [valid_at s ht k hk, hs] at v
  exact admitted_bounds v

/-- A present slot survives every insertion: nothing is ever rejected. -/
theorem insert_keeps (s : Store) (x : Slot) (k : Nat) (hk : k < 64)
    (h : presentP (cell s.slots k) = true) : cell (insertP s x).slots k = cell s.slots k := by
  rcases insert_extends s x k hk with e | e
  · rw [e] at h; cases h
  · exact e.symm

/-- A successor delivered before its parent is invalid, kept, and admitted
    once the parent arrives and its references are valid (§10.1). -/
theorem pending_then_valid (s : Store) (x : Slot) (k : Nat) (hk : k < 64) (a : Assessment)
    (p : U8) (hp : p.val < 64) (hs : cell s.slots k = .Assessment a) (c : Cites a p)
    (absent : cell s.slots p.val = .Empty) {t t' : Table} (ht : closure s = ok t)
    (ht' : closure (insertP s x) = ok t')
    (ready : admissibleP (insertP s x) (.Assessment a) k t' = true) :
    cell t k = false ∧ cell (insertP s x).slots k = .Assessment a ∧ cell t' k = true := by
  have kept : cell (insertP s x).slots k = .Assessment a := by
    rw [insert_keeps s x k hk (by rw [hs]; rfl), hs]
  refine ⟨?_, kept, ?_⟩
  · cases e : cell t k
    · rfl
    · rw [valid_at s ht k hk, hs] at e
      have := (cites_needed c e).2
      rw [valid_at s ht _ hp, absent] at this
      cases this
  · rw [valid_at _ ht' k hk, kept]; exact ready

/-- A record citing its own sl never enters the closure: a reference must
    reach an existing record, and the least closure has no first member for
    a cycle (§10.3). -/
theorem self_reference_invalid (s : Store) (k : Nat) (hk : k < 64) (a : Assessment)
    (hs : cell s.slots k = .Assessment a) (p : U8) (hp : p.val = k) (c : Cites a p) {t : Table}
    (ht : closure s = ok t) : cell t k = false := by
  rw [closure_eq, Result.ok.injEq] at ht
  subst ht
  suffices ∀ n, cell ((roundP s)^[n] emptyTable) k = false from this 64
  intro n
  induction n with
  | zero => simp [emptyTable, cell_tab _ hk]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases e : cell (roundP s ((roundP s)^[n] emptyTable)) k
    · rfl
    · simp only [roundP, cell_tab _ hk, hs] at e
      have := (cites_needed c e).2
      rw [hp, ih] at this
      cases this

/-! ## Streams and heads (§10.2)

A head is valid, signed, in the stream, and named by no valid, signed,
same-stream record. Time, seal and arrival never enter. -/

def closureT (s : Store) : Table := (roundP s)^[64] emptyTable

def signedP (σ : Table) (k : Nat) : Bool := decide (k < 64) && cell σ k

def inStreamP (a : Assessment) (q : Stream) : Bool :=
  decide (a.assessor = q.assessor) && decide (a.policy = q.policy) && decide (a.issue = q.issue) &&
    decide (a.reading = q.reading)

def namesP (a : Assessment) (sl : Nat) : Bool :=
  (decide (1 ≤ a.supersedes_used.val) && decide ((cell a.supersedes 0).val = sl)) ||
    (decide (2 ≤ a.supersedes_used.val) && decide ((cell a.supersedes 1).val = sl))

def successorP (s : Store) (t σ : Table) (sl : Nat) (q : Stream) (k : Nat) : Bool :=
  cell t k && signedP σ k &&
    match cell s.slots k with
    | .Assessment a => inStreamP a q && namesP a sl
    | _ => false

def retiresP (s : Store) (t σ : Table) (sl : Nat) (q : Stream) : Bool :=
  anyFrom 0 (successorP s t σ sl q)

def headP (s : Store) (t σ : Table) (q : Stream) (k : Nat) : Bool :=
  cell t k && signedP σ k &&
    match cell s.slots k with
    | .Assessment a => inStreamP a q && !retiresP s t σ k q
    | _ => false

/-- Both endpoints in the stream (§10.2): the named record is a valid, signed
    assessment of the queried stream. -/
def retirableP (s : Store) (t σ : Table) (sl : Nat) (q : Stream) : Bool :=
  decide (sl < 64) && cell t sl && signedP σ sl &&
    match cell s.slots sl with
    | .Assessment a => inStreamP a q
    | _ => false

theorem signed_at_eq (σ : Table) (sl : U8) : mint.signed_at σ sl = ok (signedP σ sl.val) := by
  have := ready_eq σ sl
  unfold ready at this
  unfold mint.signed_at
  rw [this]; rfl

theorem in_stream_eq (a : Assessment) (q : Stream) : in_stream a q = ok (inStreamP a q) := by
  unfold in_stream inStreamP
  rw [same_issue_eq, bind_tc_ok]
  cases decide (a.issue = q.issue) <;>
    simp [same_reading_eq, ite_ok, Bool.and_assoc]

theorem names_eq (a : Assessment) (sl : U8) : names a sl = ok (namesP a sl.val) := by
  obtain ⟨s0, s1⟩ := idx2 a.supersedes
  unfold names namesP
  simp only [s0, s1, bind_tc_ok, u8_ge, u8_eq, lit1, lit2]
  by_cases h1 : 1 ≤ a.supersedes_used.val <;> by_cases h2 : 2 ≤ a.supersedes_used.val <;>
    by_cases e0 : (cell a.supersedes 0).val = sl.val <;>
    simp [h1, h2, e0]

theorem successor_at_eq (s : Store) (t σ : Table) (sl : U8) (q : Stream) (i : U8)
    (h : i.val < 64) :
    successor_at s t σ sl q i = ok (successorP s t σ sl.val q i.val) := by
  unfold successor_at successorP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h), signed_at_eq]
  cases cell t i.val <;> cases signedP σ i.val <;> simp only [Bool.false_eq_true, if_false,
    if_true, Bool.false_and, Bool.true_and, Bool.and_false]
  cases cell s.slots i.val <;> simp [in_stream_eq, names_eq, ite_ok]

theorem retires_eq (s : Store) (t σ : Table) (sl : U8) (q : Stream) :
    retires s t σ sl q 0#u8 = ok (retiresP s t σ sl.val q) := by
  have loop := search_loop (retires s t σ sl q) (successorP s t σ sl.val q) true
    (fun i h => by rw [retires, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [retires, if_neg (not_ge_64 i h)]
      simp only [successor_at_eq _ _ _ _ _ i h, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  unfold retiresP
  cases anyFrom 0 _ <;> rfl

theorem retirable_eq (s : Store) (t σ : Table) (sl : U8) (q : Stream) :
    retirable s t σ sl q = ok (retirableP s t σ sl.val q) := by
  unfold retirable retirableP
  by_cases h : sl.val < 64
  · simp only [not_ge_64 sl h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 sl h),
      signed_at_eq, h, decide_true, Bool.true_and]
    cases cell t sl.val <;> cases signedP σ sl.val <;> simp only [Bool.false_eq_true, if_false,
      if_true, Bool.false_and, Bool.true_and]
    cases cell s.slots sl.val <;> simp [in_stream_eq]
  · simp [ge_64 sl (by omega), h]

theorem superseded_eq (s : Store) (σ : Table) (sl : U8) (q : Stream) :
    superseded s σ sl q =
      ok (retirableP s (closureT s) σ sl.val q && retiresP s (closureT s) σ sl.val q) := by
  unfold superseded
  rw [closure_eq, bind_tc_ok, show (roundP s)^[64] emptyTable = closureT s from rfl,
    retirable_eq, bind_tc_ok]
  cases retirableP s (closureT s) σ sl.val q <;> simp [retires_eq]

theorem head_at_eq (s : Store) (t σ : Table) (q : Stream) (i : U8) (h : i.val < 64) :
    head_at s t σ q i = ok (headP s t σ q i.val) := by
  unfold head_at headP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h), signed_at_eq]
  cases cell t i.val <;> cases signedP σ i.val <;> simp only [Bool.false_eq_true, if_false,
    if_true, Bool.false_and, Bool.true_and, Bool.and_false]
  cases cell s.slots i.val <;> simp [in_stream_eq, retires_eq, ite_ok]

theorem heads_from_step (s : Store) (t σ : Table) (q : Stream) (i : U8) (out : Table)
    (h : i.val < 64) :
    heads_from s t σ q i out = (i + 1#u8) >>= fun j =>
      heads_from s t σ q j (tab (fun k => if k = i.val then headP s t σ q k else cell out k)) := by
  rw [heads_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, head_at_eq _ _ _ _ i h,
    update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

/-- The heads are a function of the store and the signed table alone. -/
theorem heads_of_store (s : Store) (σ : Table) (q : Stream) :
    heads s σ q = ok (tab (headP s (closureT s) σ q)) := by
  have loop := map_loop (fun i out => heads_from s (closureT s) σ q i out) id
    (fun k _ => headP s (closureT s) σ q k)
    (fun i out h => by rw [heads_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [heads_from_step _ _ _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold heads
  rw [closure_eq, bind_tc_ok]
  rw [show (roundP s)^[64] emptyTable = closureT s from rfl, loop]
  simp

/-- Delivery order never changes the heads: replicas that received the same
    compatible records in any order agree (Proposition B). -/
theorem heads_delivery_order {l l' : List Slot} (p : l.Perm l')
    (h : ∀ x ∈ l, ∀ y ∈ l, x = y ∨ sealP x ≠ sealP y) (s : Store) (σ : Table) (q : Stream) :
    heads (l.foldl insertP s) σ q = heads (l'.foldl insertP s) σ q := by
  rw [delivery_order p h s]

theorem retires_false {s : Store} {t σ : Table} {sl : Nat} {q : Stream}
    (h : retiresP s t σ sl q = false) (k : Nat) (hk : k < 64) : successorP s t σ sl q k = false := by
  cases e : successorP s t σ sl q k
  · rfl
  · have := (anyFrom_true (p := successorP s t σ sl q)).mpr ⟨k, Nat.zero_le _, hk, e⟩
    unfold retiresP at h
    rw [h] at this; cases this

theorem retires_true {s : Store} {t σ : Table} {sl : Nat} {q : Stream} {k : Nat} (hk : k < 64)
    (e : successorP s t σ sl q k = true) : retiresP s t σ sl q = true :=
  (anyFrom_true (p := successorP s t σ sl q)).mpr ⟨k, Nat.zero_le _, hk, e⟩

/-- No head retires another: the heads form an antichain. -/
theorem heads_antichain (s : Store) (σ : Table) (q : Stream) {h : Table}
    (hh : heads s σ q = ok h) (x y : Nat) (hx : x < 64) (hy : y < 64)
    (head : cell h x = true) : successorP s (closureT s) σ x q y = false := by
  rw [heads_of_store, Result.ok.injEq] at hh
  subst hh
  rw [cell_tab _ hx] at head
  simp only [headP, Bool.and_eq_true] at head
  obtain ⟨_, m⟩ := head
  split at m
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at m
    exact retires_false m.2 y hy
  · cases m

/-- Two signed same-stream successors of one record, each without a
    successor of its own, are both heads; the record is not; neither retires
    the other (RQ17 §10.2, `{a, b, c}`). -/
theorem concurrent_antichain (s : Store) (σ : Table) (q : Stream) {h : Table}
    (hh : heads s σ q = ok h) (a b c : Nat) (ha : a < 64) (hb : b < 64) (hc : c < 64)
    (sb : successorP s (closureT s) σ a q b = true) (sc : successorP s (closureT s) σ a q c = true)
    (fb : retiresP s (closureT s) σ b q = false) (fc : retiresP s (closureT s) σ c q = false) :
    cell h b = true ∧ cell h c = true ∧ cell h a = false ∧
      successorP s (closureT s) σ b q c = false ∧ successorP s (closureT s) σ c q b = false := by
  rw [heads_of_store, Result.ok.injEq] at hh
  subst hh
  have head_of : ∀ k, k < 64 → successorP s (closureT s) σ a q k = true →
      retiresP s (closureT s) σ k q = false → headP s (closureT s) σ q k = true := by
    intro k hk e f
    simp only [successorP, headP, Bool.and_eq_true] at e ⊢
    obtain ⟨⟨v, g⟩, m⟩ := e
    refine ⟨⟨v, g⟩, ?_⟩
    split at m
    · rename_i x hx
      simp only [Bool.and_eq_true] at m
      simp [m.1, f]
    · cases m
  refine ⟨?_, ?_, ?_, retires_false fb c hc, retires_false fc b hb⟩
  · rw [cell_tab _ hb]; exact head_of b hb sb fb
  · rw [cell_tab _ hc]; exact head_of c hc sc fc
  · rw [cell_tab _ ha]
    simp only [headP]
    have r := retires_true hb sb
    split <;> simp [r]

/-- A record whose every valid, signed namer lies outside the stream is not
    retired in it: another assessor or another issue retires nothing. -/
theorem cross_stream_retires_nothing (s : Store) (σ : Table) (x : U8) (q : Stream)
    (other : ∀ k < 64, ∀ b, cell s.slots k = .Assessment b → namesP b x.val = true →
      inStreamP b q = false) :
    superseded s σ x q = ok false := by
  rw [superseded_eq, Result.ok.injEq]
  cases e : retiresP s (closureT s) σ x.val q
  · simp
  · obtain ⟨k, _, hk, m⟩ := (anyFrom_true (p := successorP s (closureT s) σ x.val q)).mp e
    simp only [successorP, Bool.and_eq_true] at m
    obtain ⟨_, m⟩ := m
    split at m
    · rename_i b hb
      simp only [Bool.and_eq_true] at m
      rw [other k hk b hb m.2] at m
      cases m.1
    · cases m

/-- An unsigned supersession retires nothing. -/
theorem unsigned_retires_nothing (s : Store) (σ : Table) (x : U8) (q : Stream)
    (unsigned : ∀ k < 64, ∀ b, cell s.slots k = .Assessment b → namesP b x.val = true →
      inStreamP b q = true → signedP σ k = false) :
    superseded s σ x q = ok false := by
  rw [superseded_eq, Result.ok.injEq]
  cases e : retiresP s (closureT s) σ x.val q
  · simp
  · obtain ⟨k, _, hk, m⟩ := (anyFrom_true (p := successorP s (closureT s) σ x.val q)).mp e
    simp only [successorP, Bool.and_eq_true] at m
    obtain ⟨⟨_, g⟩, m⟩ := m
    split at m
    · rename_i b hb
      simp only [Bool.and_eq_true] at m
      rw [unsigned k hk b hb m.2 m.1] at g
      cases g
    · cases m

/-- A successor naming a record outside the queried stream retires nothing:
    the named endpoint must itself be an assessment of that stream. -/
theorem foreign_target_retires_nothing (s : Store) (σ : Table) (x : U8) (q : Stream)
    (outside : ∀ a, cell s.slots x.val = .Assessment a → inStreamP a q = false) :
    superseded s σ x q = ok false := by
  rw [superseded_eq, Result.ok.injEq]
  cases h : cell s.slots x.val with
  | Empty => simp [retirableP, h]
  | Account c => simp [retirableP, h]
  | Assessment a => simp [retirableP, h, outside a h]
  | Standing c => simp [retirableP, h]

/-- An account is never superseded. -/
theorem account_never_superseded (s : Store) (σ : Table) (x : U8) (q : Stream) (c : Account)
    (h : cell s.slots x.val = .Account c) : superseded s σ x q = ok false :=
  foreign_target_retires_nothing s σ x q (fun a e => by rw [h] at e; cases e)

/-- An unsigned record is never superseded. -/
theorem unsigned_target_retires_nothing (s : Store) (σ : Table) (x : U8) (q : Stream)
    (h : signedP σ x.val = false) : superseded s σ x q = ok false := by
  rw [superseded_eq, Result.ok.injEq]
  simp [retirableP, h]

/-- A head is exactly a retirable record that nothing retires. -/
theorem heads_retirable (s : Store) (t σ : Table) (q : Stream) (k : Nat) (hk : k < 64) :
    headP s t σ q k = (retirableP s t σ k q && !retiresP s t σ k q) := by
  unfold headP retirableP
  cases cell s.slots k <;> cases cell t k <;> cases signedP σ k <;> simp [hk]

/-- On a retirable record, the heads and `superseded` agree: it is a head
    exactly when it is not superseded. -/
theorem heads_superseded (s : Store) (σ : Table) (q : Stream) (x : U8) {h : Table} {b : Bool}
    (hh : heads s σ q = ok h) (hs : superseded s σ x q = ok b) (hx : x.val < 64)
    (r : retirableP s (closureT s) σ x.val q = true) : cell h x.val = !b := by
  rw [heads_of_store, Result.ok.injEq] at hh
  rw [superseded_eq, Result.ok.injEq] at hs
  subst hh; subst hs
  rw [cell_tab _ hx, heads_retirable _ _ _ _ _ hx, r]
  simp

/-- A retirable record with a signed same-stream successor is superseded. -/
theorem concurrent_superseded (s : Store) (σ : Table) (q : Stream) (a : U8) (b : Nat)
    (hb : b < 64) (r : retirableP s (closureT s) σ a.val q = true)
    (sb : successorP s (closureT s) σ a.val q b = true) : superseded s σ a q = ok true := by
  rw [superseded_eq, r, retires_true hb sb]; rfl

/-! ## The reading as stream identity (RQ20 §3, §14) -/

theorem other_reading_out (a : Assessment) (q : Stream) (h : a.reading ≠ q.reading) :
    inStreamP a q = false := by
  simp [inStreamP, h]

/-- The reading is part of the stream key: an assessment under another
    reading than the queried stream's is never superseded in it, and a
    successor under another reading retires nothing. Both are instances of
    `foreign_target_retires_nothing` and `cross_stream_retires_nothing`. -/
theorem cross_reading_retires_nothing (s : Store) (σ : Table) (x : U8) (q : Stream) :
    ((∀ a, cell s.slots x.val = .Assessment a → a.reading ≠ q.reading) →
      superseded s σ x q = ok false) ∧
    ((∀ k < 64, ∀ b, cell s.slots k = .Assessment b → namesP b x.val = true →
      b.reading ≠ q.reading) → superseded s σ x q = ok false) :=
  ⟨fun h => foreign_target_retires_nothing s σ x q (fun a e => other_reading_out a q (h a e)),
    fun h => cross_stream_retires_nothing s σ x q
      (fun k hk b e n => other_reading_out b q (h k hk b e n))⟩

/-- The heads of a stream with reading `r` form an antichain and hold only
    assessments under `r`. -/
theorem heads_per_reading_antichain (s : Store) (σ : Table) (q : Stream) {h : Table}
    (hh : heads s σ q = ok h) :
    (∀ x y, x < 64 → y < 64 → cell h x = true → successorP s (closureT s) σ x q y = false) ∧
    (∀ k, k < 64 → cell h k = true →
      ∃ a, cell s.slots k = .Assessment a ∧ a.reading = q.reading) := by
  refine ⟨fun x y hx hy head => heads_antichain s σ q hh x y hx hy head, ?_⟩
  intro k hk head
  rw [heads_of_store, Result.ok.injEq] at hh
  subst hh
  rw [cell_tab _ hk] at head
  simp only [headP, Bool.and_eq_true] at head
  obtain ⟨_, m⟩ := head
  split at m
  · rename_i a e
    simp only [Bool.and_eq_true, inStreamP, decide_eq_true_eq] at m
    exact ⟨a, e, m.1.2⟩
  · cases m

/-! ## The derived profile and the presentation label (§7) -/

def bottom : Profile := ⟨false, false, false⟩

def classifyP (c : Consideration) (p : Profile) : Profile :=
  match c with
  | .Support _ => { p with support := true }
  | .Rebut _ => { p with rebutter := true }
  | .Undercut _ => { p with undercutter := true }

def isSupport : Consideration → Bool | .Support _ => true | _ => false
def isRebut : Consideration → Bool | .Rebut _ => true | _ => false
def isUndercut : Consideration → Bool | .Undercut _ => true | _ => false

/-- The considerations in use, in order. -/
def usedC (a : Assessment) : List Consideration :=
  (List.range (min a.considerations_used.val 4)).map (cell a.considerations)

def profileL (l : List Consideration) : Profile := l.foldl (fun p c => classifyP c p) bottom

def joinP (x y : Profile) : Profile :=
  ⟨x.support || y.support, x.rebutter || y.rebutter, x.undercutter || y.undercutter⟩

theorem classify_eq (c : Consideration) (p : Profile) : classify c p = ok (classifyP c p) := by
  cases c <;> rfl

theorem fold_fields (l : List Consideration) (p : Profile) :
    l.foldl (fun p c => classifyP c p) p =
      ⟨p.support || l.any isSupport, p.rebutter || l.any isRebut,
        p.undercutter || l.any isUndercut⟩ := by
  induction l generalizing p with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    cases c <;> simp [classifyP, isSupport, isRebut, isUndercut]

theorem profileL_fields (l : List Consideration) :
    profileL l = ⟨l.any isSupport, l.any isRebut, l.any isUndercut⟩ := by
  rw [profileL, fold_fields]; simp [bottom]

theorem profile_eq (a : Assessment) : profile a = ok (profileL (usedC a)) := by
  obtain ⟨c0, c1, c2, c3⟩ := idx4 a.considerations
  unfold profile usedC profileL
  simp only [c0, c1, c2, c3, bind_tc_ok, classify_eq, u8_ge, lit1, lit2, lit3, lit4]
  have u := a.considerations_used.val
  by_cases h4 : 4 ≤ a.considerations_used.val
  · have m : min a.considerations_used.val 4 = 4 := by omega
    simp [h4, show 1 ≤ a.considerations_used.val by omega,
      show 2 ≤ a.considerations_used.val by omega, show 3 ≤ a.considerations_used.val by omega,
      List.range_succ, bottom]
  · by_cases h3 : 3 ≤ a.considerations_used.val
    · have m : min a.considerations_used.val 4 = 3 := by omega
      simp [h4, h3, show 1 ≤ a.considerations_used.val by omega,
        show 2 ≤ a.considerations_used.val by omega, m, List.range_succ, bottom]
    · by_cases h2 : 2 ≤ a.considerations_used.val
      · have m : min a.considerations_used.val 4 = 2 := by omega
        simp [h4, h3, h2, show 1 ≤ a.considerations_used.val by omega, m, List.range_succ,
          bottom]
      · by_cases h1 : 1 ≤ a.considerations_used.val
        · have m : min a.considerations_used.val 4 = 1 := by omega
          simp [h4, h3, h2, h1, m, List.range_succ, bottom]
        · have m : min a.considerations_used.val 4 = 0 := by omega
          simp [h4, h3, h2, h1, m, bottom]

/-- A used count is a count of entries once admitted. -/
theorem usedC_length (a : Assessment) (h : a.considerations_used.val ≤ 4) :
    (usedC a).length = a.considerations_used.val := by
  simp [usedC, Nat.min_eq_left h]

theorem profile_join_eq (x y : Profile) : profile_join x y = ok (joinP x y) := by
  obtain ⟨xs, xr, xu⟩ := x
  obtain ⟨ys, yr, yu⟩ := y
  cases xs <;> cases xr <;> cases xu <;> rfl

theorem any_union {l l1 l2 : List Consideration}
    (h : ∀ c, c ∈ l ↔ c ∈ l1 ∨ c ∈ l2) (f : Consideration → Bool) :
    l.any f = (l1.any f || l2.any f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨c, m, e⟩
    rcases (h c).mp m with m | m
    · exact Or.inl ⟨c, m, e⟩
    · exact Or.inr ⟨c, m, e⟩
  · rintro (⟨c, m, e⟩ | ⟨c, m, e⟩)
    · exact ⟨c, (h c).mpr (Or.inl m), e⟩
    · exact ⟨c, (h c).mpr (Or.inr m), e⟩

/-- The projection of a union of classified considerations is the join of
    the projections (§7.2). It says nothing of live warrant: a new joint
    route or a defeater-defeater is not a union of summaries. -/
theorem profile_join_exact (x y z : Assessment)
    (h : ∀ c, c ∈ usedC z ↔ c ∈ usedC x ∨ c ∈ usedC y) :
    profile z = (do let px ← profile x; let py ← profile y; profile_join px py) := by
  simp only [profile_eq, bind_tc_ok, profile_join_eq, profileL_fields, joinP,
    any_union h]

theorem join_comm (x y : Profile) : profile_join x y = profile_join y x := by
  simp only [profile_join_eq, joinP, Bool.or_comm]

theorem join_assoc (x y z : Profile) :
    (do let xy ← profile_join x y; profile_join xy z) =
      (do let yz ← profile_join y z; profile_join x yz) := by
  simp only [profile_join_eq, bind_tc_ok, joinP, Bool.or_assoc]

theorem join_idem (x : Profile) : profile_join x x = ok x := by
  simp only [profile_join_eq, joinP, Bool.or_self]

theorem join_bottom (x : Profile) : profile_join x bottom = ok x := by
  simp only [profile_join_eq, joinP, bottom, Bool.or_false]

def holdsP (p : Premise) (used : U8) (position : Nat) : Bool :=
  decide (used.val ≤ position) || p.grounded

def groundedP (a : Assessment) : Bool :=
  holdsP (cell a.premises 0) a.premises_used 0 && holdsP (cell a.premises 1) a.premises_used 1 &&
    holdsP (cell a.premises 2) a.premises_used 2 && holdsP (cell a.premises 3) a.premises_used 3

theorem holds_eq (p : Premise) (used position : U8) :
    holds p used position = ok (holdsP p used position.val) := by
  unfold holds holdsP
  by_cases h : used.val ≤ position.val
  · simp [(u8_le used position).mpr h, h]
  · have hn : ¬ used <= position := fun e => h ((u8_le _ _).mp e)
    simp [hn, h]

theorem grounded_eq (a : Assessment) : grounded a = ok (groundedP a) := by
  obtain ⟨p0, p1, p2, p3⟩ := idx4 a.premises
  simp only [grounded, groundedP, p0, p1, p2, p3, holds_eq, bind_tc_ok, ite_ok, v0, lit1, lit2,
    lit3, Bool.decide_eq_true, Bool.and_assoc]

theorem grounded_false (a : Assessment) :
    groundedP a = false ↔
      ∃ j < 4, j < a.premises_used.val ∧ (cell a.premises j).grounded = false := by
  simp only [groundedP, holdsP, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Nat.not_le]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
  · rintro ⟨j, hj, h⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- The label is a function of the conclusion, the used premises and the
    derived profile: undetermined on suspension or an ungrounded used
    premise (`grounded_false`), contested on a recorded rebutter or undercutter, else supported. -/
theorem label_exact (a : Assessment) :
    label a = ok (if a.conclusion = .Suspended ∨ groundedP a = false then .Undetermined
    else if (profileL (usedC a)).rebutter || (profileL (usedC a)).undercutter then .Contested
    else .Supported) := by
  have sus : suspended a.conclusion = ok (decide (a.conclusion = .Suspended)) := by
    cases a.conclusion <;> rfl
  unfold label
  rw [sus, bind_tc_ok, grounded_eq]
  by_cases hs : a.conclusion = .Suspended
  · simp [hs]
  · simp only [hs, decide_false, Bool.false_eq_true, if_false, false_or, bind_tc_ok]
    cases g : groundedP a
    · simp
    · simp only [Bool.true_eq_false, if_false, if_true, profile_eq, bind_tc_ok]
      cases (profileL (usedC a)).rebutter <;> cases (profileL (usedC a)).undercutter <;> rfl

def labelP (a : Assessment) : Label :=
  if a.conclusion = .Suspended ∨ groundedP a = false then .Undetermined
  else if (profileL (usedC a)).rebutter || (profileL (usedC a)).undercutter then .Contested
  else .Supported

theorem label_eq (a : Assessment) : label a = ok (labelP a) := label_exact a

/-- The label reads suspension, groundedness and profile only: the reading
    never changes it. -/
theorem label_reading_invariant (a : Assessment) (r : Reading) :
    label a = label { a with reading := r } := by
  rw [label_exact, label_exact]; rfl

/-! ## The standing assessment (RQ22 §7, §10)

A standing record has its own streams, keyed by assessor, policy, reading and
standing issue (with its interval). Only a standing record retires a standing
record; an episode assessment never does, and is never retired by one. -/

def inStandingP (a : StandingRecord) (q : StandingStream) : Bool :=
  decide (a.assessor = q.assessor) && decide (a.policy = q.policy) &&
    decide (a.reading = q.reading) && decide (a.issue = q.issue)

def standingNamesP (a : StandingRecord) (sl : Nat) : Bool :=
  (decide (1 ≤ a.supersedes_used.val) && decide ((cell a.supersedes 0).val = sl)) ||
    (decide (2 ≤ a.supersedes_used.val) && decide ((cell a.supersedes 1).val = sl))

def standingSuccessorP (s : Store) (t σ : Table) (sl : Nat) (q : StandingStream) (k : Nat) :
    Bool :=
  cell t k && signedP σ k &&
    match cell s.slots k with
    | .Standing a => inStandingP a q && standingNamesP a sl
    | _ => false

def standingRetiresP (s : Store) (t σ : Table) (sl : Nat) (q : StandingStream) : Bool :=
  anyFrom 0 (standingSuccessorP s t σ sl q)

def standingHeadP (s : Store) (t σ : Table) (q : StandingStream) (k : Nat) : Bool :=
  cell t k && signedP σ k &&
    match cell s.slots k with
    | .Standing a => inStandingP a q && !standingRetiresP s t σ k q
    | _ => false

def standingRetirableP (s : Store) (t σ : Table) (sl : Nat) (q : StandingStream) : Bool :=
  decide (sl < 64) && cell t sl && signedP σ sl &&
    match cell s.slots sl with
    | .Standing a => inStandingP a q
    | _ => false

theorem in_standing_stream_eq (a : StandingRecord) (q : StandingStream) :
    in_standing_stream a q = ok (inStandingP a q) := by
  unfold in_standing_stream inStandingP
  rw [same_reading_eq]
  by_cases h1 : a.assessor = q.assessor <;> by_cases h2 : a.policy = q.policy <;>
    by_cases h3 : a.reading = q.reading <;> simp [h1, h2, h3, same_standing_issue_eq]

theorem standing_names_eq (a : StandingRecord) (sl : U8) :
    standing_names a sl = ok (standingNamesP a sl.val) := by
  obtain ⟨s0, s1⟩ := idx2 a.supersedes
  unfold standing_names standingNamesP
  simp only [s0, s1, bind_tc_ok, u8_ge, u8_eq, lit1, lit2]
  by_cases h1 : 1 ≤ a.supersedes_used.val <;> by_cases h2 : 2 ≤ a.supersedes_used.val <;>
    by_cases e0 : (cell a.supersedes 0).val = sl.val <;>
    simp [h1, h2, e0]

theorem standing_successor_at_eq (s : Store) (t σ : Table) (sl : U8) (q : StandingStream)
    (i : U8) (h : i.val < 64) :
    standing_successor_at s t σ sl q i = ok (standingSuccessorP s t σ sl.val q i.val) := by
  unfold standing_successor_at standingSuccessorP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h), signed_at_eq]
  cases cell t i.val <;> cases signedP σ i.val <;> simp only [Bool.false_eq_true, if_false,
    if_true, Bool.false_and, Bool.true_and, Bool.and_false]
  cases cell s.slots i.val <;> simp [in_standing_stream_eq, standing_names_eq, ite_ok]

theorem standing_retires_eq (s : Store) (t σ : Table) (sl : U8) (q : StandingStream) :
    standing_retires s t σ sl q 0#u8 = ok (standingRetiresP s t σ sl.val q) := by
  have loop := search_loop (standing_retires s t σ sl q) (standingSuccessorP s t σ sl.val q) true
    (fun i h => by rw [standing_retires, if_pos (ge_64 i h)]; rfl)
    (fun i h => by
      rw [standing_retires, if_neg (not_ge_64 i h)]
      simp only [standing_successor_at_eq _ _ _ _ _ i h, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  unfold standingRetiresP
  cases anyFrom 0 _ <;> rfl

theorem standing_retirable_eq (s : Store) (t σ : Table) (sl : U8) (q : StandingStream) :
    standing_retirable s t σ sl q = ok (standingRetirableP s t σ sl.val q) := by
  unfold standing_retirable standingRetirableP
  by_cases h : sl.val < 64
  · simp only [not_ge_64 sl h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 sl h),
      signed_at_eq, h, decide_true, Bool.true_and]
    cases cell t sl.val <;> cases signedP σ sl.val <;> simp only [Bool.false_eq_true, if_false,
      if_true, Bool.false_and, Bool.true_and]
    cases cell s.slots sl.val <;> simp [in_standing_stream_eq]
  · simp [ge_64 sl (by omega), h]

theorem standing_superseded_eq (s : Store) (σ : Table) (sl : U8) (q : StandingStream) :
    standing_superseded s σ sl q =
      ok (standingRetirableP s (closureT s) σ sl.val q &&
        standingRetiresP s (closureT s) σ sl.val q) := by
  unfold standing_superseded
  rw [closure_eq, bind_tc_ok, show (roundP s)^[64] emptyTable = closureT s from rfl,
    standing_retirable_eq, bind_tc_ok]
  cases standingRetirableP s (closureT s) σ sl.val q <;> simp [standing_retires_eq]

theorem standing_head_at_eq (s : Store) (t σ : Table) (q : StandingStream) (i : U8)
    (h : i.val < 64) : standing_head_at s t σ q i = ok (standingHeadP s t σ q i.val) := by
  unfold standing_head_at standingHeadP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i h), signed_at_eq]
  cases cell t i.val <;> cases signedP σ i.val <;> simp only [Bool.false_eq_true, if_false,
    if_true, Bool.false_and, Bool.true_and, Bool.and_false]
  cases cell s.slots i.val <;> simp [in_standing_stream_eq, standing_retires_eq, ite_ok]

theorem standing_heads_from_step (s : Store) (t σ : Table) (q : StandingStream) (i : U8)
    (out : Table) (h : i.val < 64) :
    standing_heads_from s t σ q i out = (i + 1#u8) >>= fun j =>
      standing_heads_from s t σ q j
        (tab (fun k => if k = i.val then standingHeadP s t σ q k else cell out k)) := by
  rw [standing_heads_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, standing_head_at_eq _ _ _ _ i h,
    update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

/-- The standing heads are a function of the store and the signed table. -/
theorem standing_heads_of_store (s : Store) (σ : Table) (q : StandingStream) :
    standing_heads s σ q = ok (tab (standingHeadP s (closureT s) σ q)) := by
  have loop := map_loop (fun i out => standing_heads_from s (closureT s) σ q i out) id
    (fun k _ => standingHeadP s (closureT s) σ q k)
    (fun i out h => by rw [standing_heads_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [standing_heads_from_step _ _ _ _ i out h])
    64 0#u8 (Array.repeat 64#usize false) (by rw [v0])
  unfold standing_heads
  rw [closure_eq, bind_tc_ok]
  rw [show (roundP s)^[64] emptyTable = closureT s from rfl, loop]
  simp

/-! ### Witnesses, the policy, the label and the licensing rule (§7.3) -/

def witnessAtP (w : Witness) (used : U8) (position : Nat) (o : Obligation) (g : Ground) : Bool :=
  decide (position < used.val) && w.grounded && decide (w.obligation = o) && decide (w.ground = g)

def declaredP (a : StandingRecord) (o : Obligation) (g : Ground) : Bool :=
  witnessAtP (cell a.witnesses 0) a.witnesses_used 0 o g ||
    witnessAtP (cell a.witnesses 1) a.witnesses_used 1 o g ||
    witnessAtP (cell a.witnesses 2) a.witnesses_used 2 o g ||
    witnessAtP (cell a.witnesses 3) a.witnesses_used 3 o g ||
    witnessAtP (cell a.witnesses 4) a.witnesses_used 4 o g ||
    witnessAtP (cell a.witnesses 5) a.witnesses_used 5 o g

def counterpartP : Lifted → Claim
  | .ReasonGuided => .ReasonGuided
  | .ReasonNotGuiding => .ReasonNotGuiding
  | .AppetiteContrary => .AppetiteContrary
  | .AppetiteConcordant => .AppetiteConcordant

def liftedAspectP : Lifted → Aspect
  | .ReasonGuided => .Guidance
  | .ReasonNotGuiding => .Guidance
  | .AppetiteContrary => .Appetite
  | .AppetiteConcordant => .Appetite

/-- An interval is well formed when it does not end before it begins. -/
def wellFormedP : Time → Bool
  | .Between a b => decide (a.val ≤ b.val)
  | _ => true

def withinCore : Time → Time → Bool
  | .At x, .Between a b => decide (a.val ≤ x.val) && decide (x.val ≤ b.val)
  | .At x, .At y => decide (x = y)
  | .Between c d, .Between a b => decide (a.val ≤ c.val) && decide (d.val ≤ b.val)
  | _, _ => false

/-- Established containment (§10.1): both operands well formed, an instant
    in an interval or at itself, an interval in an interval; never anything
    unspecified. -/
def withinP (t i : Time) : Bool := wellFormedP t && wellFormedP i && withinCore t i

def apartCore : Time → Time → Bool
  | .At x, .At y => !decide (x = y)
  | .At x, .Between a b => decide (x.val < a.val) || decide (b.val < x.val)
  | .Between a b, .At x => decide (x.val < a.val) || decide (b.val < x.val)
  | .Between a b, .Between c d => decide (b.val < c.val) || decide (d.val < a.val)
  | _, _ => false

/-- Established separation (N4): both operands well formed, distinct
    instants, an instant outside an interval, disjoint intervals; never
    anything unspecified or overlapping. -/
def apartTimesP (t u : Time) : Bool := wellFormedP t && wellFormedP u && apartCore t u

/-- The claim interval is a bounded, well-formed interval. -/
def boundedP (a : StandingRecord) : Bool :=
  match a.issue.interval with
  | .Between x y => wellFormedP (.Between x y)
  | _ => false

def namesAccountP (s : Store) (u : EvidenceUse) (used : U8) (position : Nat) : Bool :=
  decide (position < used.val) && decide (u.«seal».val < 64) &&
    match cell s.slots u.«seal».val with
    | .Account _ => true
    | _ => false

def citesAccountsP (s : Store) (e : Assessment) : Bool :=
  namesAccountP s (cell e.evidence 0) e.evidence_used 0 ||
    namesAccountP s (cell e.evidence 1) e.evidence_used 1 ||
    namesAccountP s (cell e.evidence 2) e.evidence_used 2 ||
    namesAccountP s (cell e.evidence 3) e.evidence_used 3

/-- A used, grounded premise of the kind. -/
def premiseAtP (p : Premise) (used : U8) (position : Nat) (k : PremiseKind) : Bool :=
  decide (position < used.val) && p.grounded && decide (p.kind = k)

def statesP (ps : Array Premise 4#usize) (used : U8) (k : PremiseKind) : Bool :=
  premiseAtP (cell ps 0) used 0 k || premiseAtP (cell ps 1) used 1 k ||
    premiseAtP (cell ps 2) used 2 k || premiseAtP (cell ps 3) used 3 k

/-- The trust, interpretation and bridge premises each stated by a used,
    grounded premise, of a supporting episode as of a standing record. -/
def premisedP (ps : Array Premise 4#usize) (used : U8) : Bool :=
  statesP ps used .Trust && statesP ps used .Interpretation && statesP ps used .Bridge

/-- A used defeasible-support use, never a declaration alone, naming an account. -/
def restsAtP (s : Store) (u : EvidenceUse) (used : U8) (position : Nat) : Bool :=
  decide (position < used.val) && decide (u.role = .DefeasibleSupport) &&
    decide (u.«seal».val < 64) &&
    match cell s.slots u.«seal».val with
    | .Account _ => true
    | _ => false

/-- The episode rests on an account used as defeasible support (R-45): a
    declaration alone supplies no support, not even through an episode. -/
def restsP (s : Store) (e : Assessment) : Bool :=
  restsAtP s (cell e.evidence 0) e.evidence_used 0 ||
    restsAtP s (cell e.evidence 1) e.evidence_used 1 ||
    restsAtP s (cell e.evidence 2) e.evidence_used 2 ||
    restsAtP s (cell e.evidence 3) e.evidence_used 3

def scopedAtP (s : Store) (u : EvidenceUse) (used : U8) (position : Nat) (t : Time) : Bool :=
  !decide (position < used.val) || !decide (u.«seal».val < 64) ||
    match cell s.slots u.«seal».val with
    | .Account x => withinP x.described t
    | _ => true

/-- The episode's own interval lies within the interval, and it cites
    accounts, every one described within it and within the episode's own
    interval. -/
def scopedP (s : Store) (e : Assessment) (t : Time) : Bool :=
  withinP e.issue.interval t && citesAccountsP s e && scopedAtP s (cell e.evidence 0) e.evidence_used 0 t &&
    scopedAtP s (cell e.evidence 1) e.evidence_used 1 t &&
    scopedAtP s (cell e.evidence 2) e.evidence_used 2 t &&
    scopedAtP s (cell e.evidence 3) e.evidence_used 3 t &&
    scopedAtP s (cell e.evidence 0) e.evidence_used 0 e.issue.interval &&
    scopedAtP s (cell e.evidence 1) e.evidence_used 1 e.issue.interval &&
    scopedAtP s (cell e.evidence 2) e.evidence_used 2 e.issue.interval &&
    scopedAtP s (cell e.evidence 3) e.evidence_used 3 e.issue.interval

/-- The episode is itself supported (its premises grounded, no rebutter, no
    undercutter) and concludes the standing claim's counterpart, of the same
    target, in the lifted claim's aspect, under the same reading, every cited
    account within the claim interval, resting on an account used as
    defeasible support, and stating its trust, interpretation and bridge
    premises (§7.3, §10.1, R-45). -/
def backsP (s : Store) (e : Assessment) (a : StandingRecord) : Bool :=
  match a.conclusion with
  | .Lifted l => decide (labelP e = .Supported) &&
      decide (e.conclusion = .Supported (counterpartP l)) &&
      decide (e.issue.target = a.issue.target) && decide (e.issue.aspect = liftedAspectP l) &&
      decide (e.reading = a.reading) && scopedP s e a.issue.interval && restsP s e &&
      premisedP e.premises e.premises_used
  | .Suspended => false

/-- The store restricted to a view: slots outside it are empty (§10.1). -/
def restrictP (s : Store) (v : Table) : Store :=
  ⟨tab (fun k => if cell v k then cell s.slots k else .Empty)⟩

/-- The continuation, if any, is valid in the view. -/
def continuedP (t : Table) : Option U8 → Bool
  | none => true
  | some c => readyP t c

/-- Every used evidence seal, every used grounded witness seal, every used
    predecessor and the continuation are valid in the view (RQ25 P6). -/
def viewedP (W : Window) (a : StandingRecord) : Bool :=
  citesP W.seen (cell a.evidence 0).«seal» a.evidence_used 0 &&
    citesP W.seen (cell a.evidence 1).«seal» a.evidence_used 1 &&
    citesP W.seen (cell a.evidence 2).«seal» a.evidence_used 2 &&
    citesP W.seen (cell a.evidence 3).«seal» a.evidence_used 3 &&
    groundsP W.seen (cell a.witnesses 0) a.witnesses_used 0 &&
    groundsP W.seen (cell a.witnesses 1) a.witnesses_used 1 &&
    groundsP W.seen (cell a.witnesses 2) a.witnesses_used 2 &&
    groundsP W.seen (cell a.witnesses 3) a.witnesses_used 3 &&
    groundsP W.seen (cell a.witnesses 4) a.witnesses_used 4 &&
    groundsP W.seen (cell a.witnesses 5) a.witnesses_used 5 &&
    citesP W.seen (cell a.supersedes 0) a.supersedes_used 0 &&
    citesP W.seen (cell a.supersedes 1) a.supersedes_used 1 &&
    continuedP W.seen a.continuation

/-- A used defeasible-support evidence use, never a declaration alone, naming
    an episode valid in the view, signed, and concluding the same. -/
def supportAtP (s : Store) (W : Window) (a : StandingRecord) (e : EvidenceUse)
    (position : Nat) : Bool :=
  decide (position < a.evidence_used.val) && decide (e.role = .DefeasibleSupport) &&
    decide (e.«seal».val < 64) && cell W.seen e.«seal».val && signedP W.signed e.«seal».val &&
    match cell s.slots e.«seal».val with
    | .Assessment ep => backsP s ep a
    | _ => false

def supportedP (s : Store) (W : Window) (a : StandingRecord) : Bool :=
  supportAtP s W a (cell a.evidence 0) 0 || supportAtP s W a (cell a.evidence 1) 1 ||
    supportAtP s W a (cell a.evidence 2) 2 || supportAtP s W a (cell a.evidence 3) 3

/-- Concordant appetite (N6): a supported episode of the same target, in the
    appetite aspect, under the same reading, concluding concordance, resting on
    an account used as defeasible support, its premises stated. -/
def concordantP (s : Store) (e : Assessment) (a : StandingRecord) : Bool :=
  decide (labelP e = .Supported) && decide (e.conclusion = .Supported .AppetiteConcordant) &&
    decide (e.issue.target = a.issue.target) && decide (e.issue.aspect = .Appetite) &&
    decide (e.reading = a.reading) && scopedP s e a.issue.interval && restsP s e &&
    premisedP e.premises e.premises_used

def accountTimeP (s : Store) (u : EvidenceUse) (used : U8) (position : Nat) (t : Time) : Bool :=
  decide (position < used.val) && decide (u.«seal».val < 64) &&
    match cell s.slots u.«seal».val with
    | .Account x => withinP t x.described
    | _ => false

/-- An account cited by the episode describes a time `t` lies within. -/
def describedInP (s : Store) (e : Assessment) (t : Time) : Bool :=
  accountTimeP s (cell e.evidence 0) e.evidence_used 0 t ||
    accountTimeP s (cell e.evidence 1) e.evidence_used 1 t ||
    accountTimeP s (cell e.evidence 2) e.evidence_used 2 t ||
    accountTimeP s (cell e.evidence 3) e.evidence_used 3 t

def closeAtP (s : Store) (u : EvidenceUse) (used : U8) (position : Nat) (t : Time) : Bool :=
  decide (position < used.val) && decide (u.«seal».val < 64) &&
    match cell s.slots u.«seal».val with
    | .Account y => !apartTimesP y.described t
    | _ => false

/-- An account cited by `f` is not established apart from `t`. -/
def nearP (s : Store) (f : Assessment) (t : Time) : Bool :=
  closeAtP s (cell f.evidence 0) f.evidence_used 0 t ||
    closeAtP s (cell f.evidence 1) f.evidence_used 1 t ||
    closeAtP s (cell f.evidence 2) f.evidence_used 2 t ||
    closeAtP s (cell f.evidence 3) f.evidence_used 3 t

def clashAtP (s : Store) (u : EvidenceUse) (used : U8) (position : Nat) (f : Assessment) :
    Bool :=
  decide (position < used.val) && decide (u.«seal».val < 64) &&
    match cell s.slots u.«seal».val with
    | .Account x => nearP s f x.described
    | _ => false

/-- Two episodes are distinct (N4): each cites an account, and every account
    of the one is established apart (`apartTimesP`) from every account of the
    other, and the episodes' own intervals are established apart; the same
    seal therefore never. Stated times are not read. -/
def separateP (s : Store) (e f : Assessment) : Bool :=
  citesAccountsP s e && citesAccountsP s f &&
    !clashAtP s (cell e.evidence 0) e.evidence_used 0 f &&
    !clashAtP s (cell e.evidence 1) e.evidence_used 1 f &&
    !clashAtP s (cell e.evidence 2) e.evidence_used 2 f &&
    !clashAtP s (cell e.evidence 3) e.evidence_used 3 f &&
    apartTimesP e.issue.interval f.issue.interval

def anchoredAtP (s : Store) (W : Window) (a : StandingRecord) (u : EvidenceUse)
    (position : Nat) (c : Account) : Bool :=
  supportAtP s W a u position && decide (u.«seal».val < 64) &&
    match cell s.slots u.«seal».val with
    | .Assessment e => describedInP s e c.described && withinP c.described e.issue.interval
    | _ => false

/-- A conflict account describes the time an account cited by a supporting
    episode describes, within that episode's own interval. -/
def anchoredP (s : Store) (W : Window) (a : StandingRecord) (c : Account) : Bool :=
  anchoredAtP s W a (cell a.evidence 0) 0 c || anchoredAtP s W a (cell a.evidence 1) 1 c ||
    anchoredAtP s W a (cell a.evidence 2) 2 c || anchoredAtP s W a (cell a.evidence 3) 3 c

/-- The kind of record a witness's ground names (§8), conservatively: what the
    present vocabulary expresses, with its own discriminator, and nothing
    else. An episode backs the claim; for the affective completeness
    obligation it is concordant; the other completeness obligations no record
    expresses (P-17). A conflict account is an account of contrary appetite
    of the same target at a supporting episode's time. A sanction's absence
    and the before, during and after of a change are not expressible. -/
def kindFitsP (s : Store) (W : Window) (a : StandingRecord) (x : Slot) (o : Obligation)
    (g : Ground) : Bool :=
  match g, x with
  | .Episode, .Assessment e =>
    match o with
    | .Completeness .Affective => concordantP s e a
    | .Completeness _ => false
    | _ => backsP s e a
  | .ConflictAccount, .Account c =>
    decide (c.target = a.issue.target) && withinP c.described a.issue.interval &&
      anchoredP s W a c &&
      decide (c.claim = .AppetiteContrary)
  | _, _ => false

def episodicP : Ground → Bool
  | .Episode => true
  | _ => false

/-- A witness counts when in use, grounded, of the obligation and ground, valid
    in the view, signed if it names an episode, and of the named kind. -/
def foundAtP (s : Store) (W : Window) (a : StandingRecord) (w : Witness) (position : Nat)
    (o : Obligation) (g : Ground) : Bool :=
  witnessAtP w a.witnesses_used position o g && decide (w.«seal».val < 64) &&
    cell W.seen w.«seal».val && (!episodicP g || signedP W.signed w.«seal».val) &&
    kindFitsP s W a (cell s.slots w.«seal».val) o g

def foundP (s : Store) (W : Window) (a : StandingRecord) (o : Obligation) (g : Ground) : Bool :=
  foundAtP s W a (cell a.witnesses 0) 0 o g || foundAtP s W a (cell a.witnesses 1) 1 o g ||
    foundAtP s W a (cell a.witnesses 2) 2 o g || foundAtP s W a (cell a.witnesses 3) 3 o g ||
    foundAtP s W a (cell a.witnesses 4) 4 o g || foundAtP s W a (cell a.witnesses 5) 5 o g

def heldP (a : StandingRecord) (o : Obligation) : Bool :=
  match o with
  | .Rival .Mask => declaredP a o .ConflictAccount
  | .Rival .Mimic => declaredP a o .SanctionAbsent
  | .Rival .Fink => declaredP a o .Before && declaredP a o .During && declaredP a o .After
  | _ => declaredP a o .Episode

def heldInP (s : Store) (W : Window) (a : StandingRecord) (o : Obligation) : Bool :=
  match o with
  | .Rival .Mask => foundP s W a o .ConflictAccount
  | .Rival .Mimic => foundP s W a o .SanctionAbsent
  | .Rival .Fink => foundP s W a o .Before && foundP s W a o .During && foundP s W a o .After
  | _ => foundP s W a o .Episode

/-- The fifteen obligations a policy may require, in the order of `meets`. -/
def obligations : List (Nat × Obligation) :=
  [(0, .Coverage 0#u8), (1, .Coverage 1#u8), (2, .Coverage 2#u8), (3, .Coverage 3#u8),
    (4, .Stability .Continuity), (5, .Stability .TemporalComparison),
    (6, .Completeness .Knowledge), (7, .Completeness .Choice), (8, .Completeness .OwnSake),
    (9, .Completeness .FittingReason), (10, .Completeness .Affective),
    (11, .Completeness .PracticalWisdom), (12, .Rival .Mask), (13, .Rival .Mimic),
    (14, .Rival .Fink)]

/-- The policy's flag for the `n`th obligation. -/
def flagP (p : PolicyRequirements) (n : Nat) : Bool :=
  if n < 4 then cell p.coverage n else if n < 6 then cell p.stability (n - 4)
  else if n < 12 then cell p.completeness (n - 6) else cell p.rivals (n - 12)

def meetsWith (p : PolicyRequirements) (held : Obligation → Bool) : Bool :=
  obligations.all (fun e => !flagP p e.1 || held e.2)

def meetsP (a : StandingRecord) (p : PolicyRequirements) : Bool := meetsWith p (heldP a)

def meetsInP (s : Store) (W : Window) (a : StandingRecord) (p : PolicyRequirements) : Bool :=
  meetsWith p (heldInP s W a)

/-- Every used premise grounded, and the trust, interpretation and bridge
    premises each stated by a used, grounded premise (P-17 N8, R-45): an
    omitted premise is not filled by silence, nor by a duplicated kind. -/
def standingGroundedP (a : StandingRecord) : Bool :=
  holdsP (cell a.premises 0) a.premises_used 0 && holdsP (cell a.premises 1) a.premises_used 1 &&
    holdsP (cell a.premises 2) a.premises_used 2 && holdsP (cell a.premises 3) a.premises_used 3 &&
    premisedP a.premises a.premises_used

def usedSC (a : StandingRecord) : List Consideration :=
  (List.range (min a.considerations_used.val 4)).map (cell a.considerations)

/-- A lifted conclusion in the aspect its claim speaks of: a reason lift in a
    guidance issue, an appetite lift in an appetite issue (§10.1). -/
def liftedP (a : StandingRecord) : Bool :=
  match a.conclusion with
  | .Lifted l => decide (a.issue.aspect = liftedAspectP l)
  | .Suspended => false

def standingLabelP (a : StandingRecord) (p : PolicyRequirements) : Label :=
  if liftedP a = false ∨ standingGroundedP a = false ∨ meetsP a p = false then
    .Undetermined
  else if (profileL (usedSC a)).rebutter || (profileL (usedSC a)).undercutter then .Contested
  else .Supported

/-- The witness at `i` counts for continuity or for the temporal comparison. -/
def steadyP (s : Store) (W : Window) (a : StandingRecord) (w : Witness) (i : Nat) : Bool :=
  foundAtP s W a w i (.Stability .Continuity) .Episode ||
    foundAtP s W a w i (.Stability .TemporalComparison) .Episode

/-- Two distinct episode assessments of different times (`separateP`). -/
def apartP (s : Store) (w v : Witness) : Bool :=
  !decide (w.«seal» = v.«seal») && decide (w.«seal».val < 64) && decide (v.«seal».val < 64) &&
    match cell s.slots w.«seal».val, cell s.slots v.«seal».val with
    | .Assessment e, .Assessment f => separateP s e f
    | _, _ => false

def pairP (s : Store) (W : Window) (a : StandingRecord) (w : Witness) (i : Nat) (v : Witness)
    (j : Nat) : Bool :=
  steadyP s W a w i && steadyP s W a v j && apartP s w v

/-- One episode never suffices (R-45): two counting stability witnesses name
    distinct episodes whose accounts describe different times. -/
def contrastedP (s : Store) (W : Window) (a : StandingRecord) : Bool :=
  (List.range 6).any (fun i => (List.range 6).any (fun j =>
    decide (i < j) && pairP s W a (cell a.witnesses i) i (cell a.witnesses j) j))

/-- The signed table masked to the view: a bit is kept only inside it. -/
def maskP (σ v : Table) : Table := tab (fun k => cell σ k && cell v k)

/-- The licensing rule over the view-restricted store `h` and its window: the
    record admitted against the view's closure, its references valid there,
    one supporting episode at least, the policy met there. -/
def licensedP (h : Store) (W : Window) (a : StandingRecord) (sl : Nat) (p : PolicyRequirements) :
    Bool :=
  standingAdmissibleP h a sl W.seen && liftedP a && boundedP a && standingGroundedP a &&
    viewedP W a && supportedP h W a && contrastedP h W a && meetsInP h W a p &&
    !(profileL (usedSC a)).rebutter && !(profileL (usedSC a)).undercutter

/-- The licensing rule against a given closure function: the record signed,
    and judged on the store restricted to its view, the closure of that store
    and the signatures inside the view only (RQ25 P3). -/
def eligibleAt (s : Store) (cl : Store → Table) (σ : Table) (sl : Nat) (p : PolicyRequirements) :
    Bool :=
  decide (sl < 64) && signedP σ sl &&
    match cell s.slots sl with
    | .Standing a =>
      licensedP (restrictP s a.view) ⟨cl (restrictP s a.view), maskP σ a.view⟩ a sl p
    | _ => false

def eligibleP (s : Store) (σ : Table) (sl : Nat) (p : PolicyRequirements) : Bool :=
  eligibleAt s closureT σ sl p

theorem ite_ok_or (c : Prop) [Decidable c] (x : Bool) :
    (if c then ok true else ok x : Result Bool) = ok (decide c || x) := by
  by_cases h : c <;> simp [h]

theorem witness_at_eq (w : Witness) (used position : U8) (o : Obligation) (g : Ground) :
    witness_at w used position o g = ok (witnessAtP w used position.val o g) := by
  unfold witness_at witnessAtP
  by_cases h : position.val < used.val
  · have hl : position < used := (u8_lt _ _).mpr h
    cases w.grounded <;> simp [hl, h, same_obligation_eq, same_ground_eq, ite_ok]
  · have hn : ¬ position < used := fun e => h ((u8_lt _ _).mp e)
    simp [hn, h]

theorem declared_eq (a : StandingRecord) (o : Obligation) (g : Ground) :
    declared a o g = ok (declaredP a o g) := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := idx6 a.witnesses
  simp only [declared, declaredP, w0, w1, w2, w3, w4, w5, witness_at_eq, bind_tc_ok, ite_ok_or,
    v0, lit1, lit2, lit3, lit4, lit5, Bool.decide_eq_true, Bool.or_assoc]

theorem counterpart_eq (l : Lifted) : counterpart l = ok (counterpartP l) := by cases l <;> rfl
theorem lifted_aspect_eq (l : Lifted) : lifted_aspect l = ok (liftedAspectP l) := by
  cases l <;> rfl

theorem well_formed_eq (t : Time) : well_formed t = ok (wellFormedP t) := by
  cases t <;> simp [well_formed, wellFormedP]

theorem within_eq (t i : Time) : within t i = ok (withinP t i) := by
  unfold within withinP
  rw [well_formed_eq, well_formed_eq]
  cases wellFormedP t <;> cases wellFormedP i <;> cases t <;> cases i <;>
    simp [withinCore, ite_ok]

theorem apart_times_eq (t u : Time) : apart_times t u = ok (apartTimesP t u) := by
  unfold apart_times apartTimesP
  rw [well_formed_eq, well_formed_eq]
  cases wellFormedP t <;> cases wellFormedP u <;> cases t <;> cases u <;>
    simp [apartCore, ite_ok_or]
  all_goals (rename_i x y; by_cases h : x = y <;> simp [h])

theorem bounded_eq (a : StandingRecord) : bounded a = ok (boundedP a) := by
  unfold bounded boundedP
  cases a.issue.interval <;> simp [well_formed_eq]

theorem names_account_eq (s : Store) (u : EvidenceUse) (used position : U8) :
    names_account s u used position = ok (namesAccountP s u used position.val) := by
  unfold names_account namesAccountP
  by_cases hp : position.val < used.val
  · have hn : ¬ position >= used := by rw [u8_ge]; omega
    by_cases h : u.«seal».val < 64
    · simp only [hn, not_ge_64 _ h, if_false, hp, h, decide_true, Bool.true_and, lift,
        bind_tc_ok, index_cast _ _ (lt64 _ h)]
      cases cell s.slots u.«seal».val <;> rfl
    · simp [hn, ge_64 u.«seal» (by omega), h]
  · have hn : position >= used := by rw [u8_ge]; omega
    simp [hn, hp]

theorem cites_accounts_eq (s : Store) (e : Assessment) :
    cites_accounts s e = ok (citesAccountsP s e) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 e.evidence
  simp only [cites_accounts, citesAccountsP, e0, e1, e2, e3, names_account_eq, bind_tc_ok,
    ite_ok_or, v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.or_assoc]

theorem same_kind_eq (l r : PremiseKind) : same_kind l r = ok (decide (l = r)) := by
  cases l <;> cases r <;> rfl

theorem premise_at_eq (p : Premise) (used position : U8) (k : PremiseKind) :
    premise_at p used position k = ok (premiseAtP p used position.val k) := by
  unfold premise_at premiseAtP
  by_cases h : position.val < used.val
  · have hl : position < used := (u8_lt _ _).mpr h
    cases hg : p.grounded <;> simp [hl, h, same_kind_eq]
  · have hl : ¬ position < used := fun e => h ((u8_lt _ _).mp e)
    simp [hl, h]

theorem states_eq (ps : Array Premise 4#usize) (used : U8) (k : PremiseKind) :
    states ps used k = ok (statesP ps used k) := by
  obtain ⟨p0, p1, p2, p3⟩ := idx4 ps
  simp only [states, statesP, p0, p1, p2, p3, premise_at_eq, bind_tc_ok,
    ite_ok_or, v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.or_assoc]

theorem premised_eq (ps : Array Premise 4#usize) (used : U8) :
    premised ps used = ok (premisedP ps used) := by
  simp only [premised, premisedP, states_eq, bind_tc_ok, ite_ok, Bool.decide_eq_true,
    Bool.and_assoc]

theorem rests_at_eq (s : Store) (u : EvidenceUse) (used position : U8) :
    rests_at s u used position = ok (restsAtP s u used position.val) := by
  unfold rests_at restsAtP
  by_cases hp : position.val < used.val
  · have hn : ¬ position >= used := by rw [u8_ge]; omega
    cases hr : u.role
    · simp [hn, hp]
    · by_cases h : u.«seal».val < 64
      · simp only [hn, not_ge_64 _ h, if_false, if_true, hp, h, decide_true, Bool.true_and, lift,
          bind_tc_ok, index_cast _ _ (lt64 _ h)]
        cases cell s.slots u.«seal».val <;> rfl
      · simp [hn, ge_64 u.«seal» (by omega), h]
  · have hn : position >= used := by rw [u8_ge]; omega
    simp [hn, hp]

theorem rests_eq (s : Store) (e : Assessment) : rests s e = ok (restsP s e) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 e.evidence
  simp only [rests, restsP, e0, e1, e2, e3, rests_at_eq, bind_tc_ok,
    ite_ok_or, v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.or_assoc]

theorem in_scope_at_eq (s : Store) (u : EvidenceUse) (used position : U8) (t : Time) :
    in_scope_at s u used position t = ok (scopedAtP s u used position.val t) := by
  unfold in_scope_at scopedAtP
  by_cases hp : position.val < used.val
  · have hn : ¬ position >= used := by rw [u8_ge]; omega
    by_cases h : u.«seal».val < 64
    · simp only [hn, not_ge_64 _ h, if_false, hp, h, decide_true, Bool.not_true, Bool.false_or,
        lift, bind_tc_ok, index_cast _ _ (lt64 _ h)]
      cases cell s.slots u.«seal».val <;> simp [within_eq]
    · simp [hn, ge_64 u.«seal» (by omega), h]
  · have hn : position >= used := by rw [u8_ge]; omega
    simp [hn, hp]

theorem in_scope_eq (s : Store) (e : Assessment) (t : Time) :
    in_scope s e t = ok (scopedP s e t) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 e.evidence
  simp only [in_scope, scopedP, e0, e1, e2, e3, within_eq, cites_accounts_eq, in_scope_at_eq, bind_tc_ok, ite_ok,
    v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.and_assoc]

theorem backs_eq (s : Store) (e : Assessment) (a : StandingRecord) :
    backs s e a = ok (backsP s e a) := by
  unfold backs backsP
  cases a.conclusion with
  | Suspended => rfl
  | Lifted l =>
    simp only [label_eq, counterpart_eq, lifted_aspect_eq, in_scope_eq, rests_eq, premised_eq,
      bind_tc_ok]
    cases hl : labelP e <;> cases hc : e.conclusion <;>
      simp [same_claim_eq, same_aspect_eq, same_reading_eq, ite_ok, Bool.and_assoc]

theorem concordant_eq (s : Store) (e : Assessment) (a : StandingRecord) :
    concordant s e a = ok (concordantP s e a) := by
  unfold concordant concordantP
  simp only [label_eq, in_scope_eq, rests_eq, premised_eq, bind_tc_ok]
  cases hc : e.conclusion with
  | Suspended => cases labelP e <;> simp
  | Supported c =>
    cases labelP e <;> cases c <;> simp [same_aspect_eq, same_reading_eq, ite_ok, Bool.and_assoc]

theorem support_at_eq (s : Store) (W : Window) (a : StandingRecord) (e : EvidenceUse)
    (position : U8) :
    support_at s W a e position = ok (supportAtP s W a e position.val) := by
  unfold support_at supportAtP
  by_cases hp : position.val < a.evidence_used.val
  · have hn : ¬ position >= a.evidence_used := by rw [u8_ge]; omega
    simp only [hn, if_false, hp, decide_true, Bool.true_and]
    cases e.role
    · simp
    · simp only [decide_true, Bool.true_and]
      by_cases h : e.«seal».val < 64
      · simp only [not_ge_64 _ h, if_false, h, decide_true, Bool.true_and, lift, bind_tc_ok,
          index_cast _ _ (lt64 _ h), signed_at_eq]
        cases cell W.seen e.«seal».val <;> cases signedP W.signed e.«seal».val <;>
          simp only [Bool.false_eq_true, if_false, if_true, Bool.false_and, Bool.true_and,
            Bool.and_false]
        cases cell s.slots e.«seal».val <;> simp [backs_eq]
      · simp [ge_64 e.«seal» (by omega), h]
  · have hn : position >= a.evidence_used := by rw [u8_ge]; omega
    simp [hn, hp]

theorem account_time_eq (s : Store) (u : EvidenceUse) (used position : U8) (t : Time) :
    account_time s u used position t = ok (accountTimeP s u used position.val t) := by
  unfold account_time accountTimeP
  by_cases hp : position.val < used.val
  · have hn : ¬ position >= used := by rw [u8_ge]; omega
    by_cases h : u.«seal».val < 64
    · simp only [hn, not_ge_64 _ h, if_false, hp, h, decide_true, Bool.true_and, lift,
        bind_tc_ok, index_cast _ _ (lt64 _ h)]
      cases cell s.slots u.«seal».val <;> simp [within_eq]
    · simp [hn, ge_64 u.«seal» (by omega), h]
  · have hn : position >= used := by rw [u8_ge]; omega
    simp [hn, hp]

theorem described_in_eq (s : Store) (e : Assessment) (t : Time) :
    described_in s e t = ok (describedInP s e t) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 e.evidence
  simp only [described_in, describedInP, e0, e1, e2, e3, account_time_eq, bind_tc_ok,
    ite_ok_or, v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.or_assoc]

theorem close_at_eq (s : Store) (u : EvidenceUse) (used position : U8) (t : Time) :
    close_at s u used position t = ok (closeAtP s u used position.val t) := by
  unfold close_at closeAtP
  by_cases hp : position.val < used.val
  · have hn : ¬ position >= used := by rw [u8_ge]; omega
    by_cases h : u.«seal».val < 64
    · simp only [hn, not_ge_64 _ h, if_false, hp, h, decide_true, Bool.true_and, lift,
        bind_tc_ok, index_cast _ _ (lt64 _ h)]
      cases cell s.slots u.«seal».val <;> simp [apart_times_eq]
    · simp [hn, ge_64 u.«seal» (by omega), h]
  · have hn : position >= used := by rw [u8_ge]; omega
    simp [hn, hp]

theorem near_eq (s : Store) (f : Assessment) (t : Time) : near s f t = ok (nearP s f t) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 f.evidence
  simp only [near, nearP, e0, e1, e2, e3, close_at_eq, bind_tc_ok, ite_ok_or,
    v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.or_assoc]

theorem clash_at_eq (s : Store) (u : EvidenceUse) (used position : U8) (f : Assessment) :
    clash_at s u used position f = ok (clashAtP s u used position.val f) := by
  unfold clash_at clashAtP
  by_cases hp : position.val < used.val
  · have hn : ¬ position >= used := by rw [u8_ge]; omega
    by_cases h : u.«seal».val < 64
    · simp only [hn, not_ge_64 _ h, if_false, hp, h, decide_true, Bool.true_and, lift,
        bind_tc_ok, index_cast _ _ (lt64 _ h)]
      cases cell s.slots u.«seal».val <;> simp [near_eq]
    · simp [hn, ge_64 u.«seal» (by omega), h]
  · have hn : position >= used := by rw [u8_ge]; omega
    simp [hn, hp]

theorem separate_eq (s : Store) (e f : Assessment) :
    separate s e f = ok (separateP s e f) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 e.evidence
  unfold separate separateP
  simp only [cites_accounts_eq, bind_tc_ok, e0, e1, e2, e3, clash_at_eq, apart_times_eq, v0,
    lit1, lit2, lit3]
  cases apartTimesP e.issue.interval f.issue.interval <;>
  cases citesAccountsP s e <;> cases citesAccountsP s f <;>
    cases clashAtP s (cell e.evidence 0) e.evidence_used 0 f <;>
    cases clashAtP s (cell e.evidence 1) e.evidence_used 1 f <;>
    cases clashAtP s (cell e.evidence 2) e.evidence_used 2 f <;>
    cases clashAtP s (cell e.evidence 3) e.evidence_used 3 f <;> rfl

theorem anchored_at_eq (s : Store) (W : Window) (a : StandingRecord) (u : EvidenceUse)
    (position : U8) (c : Account) :
    anchored_at s W a u position c = ok (anchoredAtP s W a u position.val c) := by
  unfold anchored_at anchoredAtP
  rw [support_at_eq, bind_tc_ok]
  cases supportAtP s W a u position.val
  · simp
  · by_cases h : u.«seal».val < 64
    · simp only [not_ge_64 _ h, if_false, if_true, h, decide_true, Bool.true_and, lift,
        bind_tc_ok, index_cast _ _ (lt64 _ h)]
      cases cell s.slots u.«seal».val <;> simp [described_in_eq, within_eq, ite_ok]
    · simp [ge_64 u.«seal» (by omega), h]

theorem anchored_eq (s : Store) (W : Window) (a : StandingRecord) (c : Account) :
    anchored s W a c = ok (anchoredP s W a c) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 a.evidence
  simp only [anchored, anchoredP, e0, e1, e2, e3, anchored_at_eq, bind_tc_ok, ite_ok_or,
    v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.or_assoc]

theorem kind_fits_eq (s : Store) (W : Window) (a : StandingRecord) (x : Slot) (o : Obligation)
    (g : Ground) : kind_fits s W a x o g = ok (kindFitsP s W a x o g) := by
  cases g <;> cases x <;> try rfl
  · rename_i e
    cases o with
    | Completeness c => cases c <;> first | rfl | exact concordant_eq s e a
    | _ => exact backs_eq s e a
  · rename_i c
    simp only [kind_fits, kindFitsP]
    by_cases t : c.target = a.issue.target
    · simp only [t, if_true, decide_true, Bool.true_and, within_eq, anchored_eq, bind_tc_ok]
      cases withinP c.described a.issue.interval <;> cases anchoredP s W a c <;> cases c.claim <;>
        simp
    · simp [t]

theorem found_at_eq (s : Store) (W : Window) (a : StandingRecord) (w : Witness) (position : U8)
    (o : Obligation) (g : Ground) :
    found_at s W a w position o g = ok (foundAtP s W a w position.val o g) := by
  unfold found_at foundAtP
  rw [witness_at_eq, bind_tc_ok]
  cases witnessAtP w a.witnesses_used position.val o g
  · simp
  · by_cases h : w.«seal».val < 64
    · have hl : w.«seal» < 64#u8 := by rw [u8_lt, v64]; exact h
      simp only [hl, if_true, h, decide_true, lift, bind_tc_ok, index_cast _ _ (lt64 _ h),
        Bool.true_and]
      cases cell W.seen w.«seal».val
      · simp
      · cases g <;> simp [episodicP, signed_at_eq, kind_fits_eq, ite_ok]
    · have hl : ¬ w.«seal» < 64#u8 := by rw [u8_lt, v64]; exact h
      simp [hl, h]

theorem found_eq (s : Store) (W : Window) (a : StandingRecord) (o : Obligation) (g : Ground) :
    found s W a o g = ok (foundP s W a o g) := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := idx6 a.witnesses
  simp only [found, foundP, w0, w1, w2, w3, w4, w5, found_at_eq, bind_tc_ok, ite_ok_or,
    v0, lit1, lit2, lit3, lit4, lit5, Bool.decide_eq_true, Bool.or_assoc]

theorem held_eq (a : StandingRecord) (o : Obligation) : held a o = ok (heldP a o) := by
  cases o with
  | Rival r => cases r <;> simp [held, heldP, declared_eq, ite_ok, Bool.and_assoc]
  | _ => simp [held, heldP, declared_eq]

theorem held_in_eq (s : Store) (W : Window) (a : StandingRecord) (o : Obligation) :
    held_in s W a o = ok (heldInP s W a o) := by
  cases o with
  | Rival r => cases r <;> simp [held_in, heldInP, found_eq, ite_ok, Bool.and_assoc]
  | _ => simp [held_in, heldInP, found_eq]

theorem demands_eq (f m : Bool) : demands f m = ok (!f || m) := by
  cases f <;> rfl

theorem meets_eq (a : StandingRecord) (p : PolicyRequirements) : meets a p = ok (meetsP a p) := by
  obtain ⟨c0, c1, c2, c3⟩ := idx4 p.coverage
  obtain ⟨s0, s1⟩ := idx2 p.stability
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := idx6 p.completeness
  obtain ⟨r0, r1, r2⟩ := idx3 p.rivals
  simp only [meets, c0, c1, c2, c3, s0, s1, k0, k1, k2, k3, k4, k5, r0, r1, r2, held_eq,
    demands_eq, bind_tc_ok, ite_ok, Bool.decide_eq_true]
  simp [meetsP, meetsWith, obligations, flagP]

theorem meets_in_eq (s : Store) (W : Window) (a : StandingRecord) (p : PolicyRequirements) :
    meets_in s W a p = ok (meetsInP s W a p) := by
  obtain ⟨c0, c1, c2, c3⟩ := idx4 p.coverage
  obtain ⟨s0, s1⟩ := idx2 p.stability
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := idx6 p.completeness
  obtain ⟨r0, r1, r2⟩ := idx3 p.rivals
  simp only [meets_in, c0, c1, c2, c3, s0, s1, k0, k1, k2, k3, k4, k5, r0, r1, r2, held_in_eq,
    demands_eq, bind_tc_ok, ite_ok, Bool.decide_eq_true]
  simp [meetsInP, meetsWith, obligations, flagP]

theorem standing_grounded_eq (a : StandingRecord) :
    standing_grounded a = ok (standingGroundedP a) := by
  obtain ⟨p0, p1, p2, p3⟩ := idx4 a.premises
  simp only [standing_grounded, standingGroundedP, p0, p1, p2, p3, holds_eq, premised_eq,
    bind_tc_ok, ite_ok, v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.and_assoc]

theorem standing_profile_eq (a : StandingRecord) :
    standing_profile a = ok (profileL (usedSC a)) := by
  obtain ⟨c0, c1, c2, c3⟩ := idx4 a.considerations
  unfold standing_profile usedSC profileL
  simp only [c0, c1, c2, c3, bind_tc_ok, classify_eq, u8_ge, lit1, lit2, lit3, lit4]
  by_cases h4 : 4 ≤ a.considerations_used.val
  · simp [h4, show 1 ≤ a.considerations_used.val by omega,
      show 2 ≤ a.considerations_used.val by omega, show 3 ≤ a.considerations_used.val by omega,
      List.range_succ, bottom]
  · by_cases h3 : 3 ≤ a.considerations_used.val
    · have m : min a.considerations_used.val 4 = 3 := by omega
      simp [h4, h3, show 1 ≤ a.considerations_used.val by omega,
        show 2 ≤ a.considerations_used.val by omega, m, List.range_succ, bottom]
    · by_cases h2 : 2 ≤ a.considerations_used.val
      · have m : min a.considerations_used.val 4 = 2 := by omega
        simp [h4, h3, h2, show 1 ≤ a.considerations_used.val by omega, m, List.range_succ,
          bottom]
      · by_cases h1 : 1 ≤ a.considerations_used.val
        · have m : min a.considerations_used.val 4 = 1 := by omega
          simp [h4, h3, h2, h1, m, List.range_succ, bottom]
        · have m : min a.considerations_used.val 4 = 0 := by omega
          simp [h4, h3, h2, h1, m, bottom]

theorem lifted_eq (a : StandingRecord) : lifted a = ok (liftedP a) := by
  unfold lifted liftedP
  cases a.conclusion with
  | Suspended => rfl
  | Lifted l => simp [lifted_aspect_eq, same_aspect_eq]

/-- The standing label: undetermined on suspension, an ungrounded used
    premise, or a policy-required obligation without a grounded witness;
    contested on a recorded rebutter or undercutter; else supported. -/
theorem standing_label_exact (a : StandingRecord) (p : PolicyRequirements) :
    standing_label a p = ok (standingLabelP a p) := by
  unfold standing_label standingLabelP
  rw [lifted_eq, bind_tc_ok]
  cases liftedP a
  · simp
  · simp only [if_true, standing_grounded_eq, bind_tc_ok]
    cases standingGroundedP a
    · simp
    · simp only [if_true, meets_eq, bind_tc_ok]
      cases meetsP a p
      · simp
      · simp only [if_true, standing_profile_eq, bind_tc_ok]
        cases (profileL (usedSC a)).rebutter <;> cases (profileL (usedSC a)).undercutter <;> rfl

theorem closure_eqT (s : Store) : closure s = ok (closureT s) := closure_eq s

theorem kept_eq (x : Slot) (b : Bool) : kept x b = ok (if b then x else .Empty) := by
  cases b <;> rfl

theorem restrict_from_step (s : Store) (v : Table) (out : Store) (i : U8) (h : i.val < 64) :
    restrict_from s v out i = (i + 1#u8) >>= fun j =>
      restrict_from s v ⟨tab (fun k => if k = i.val then
        (if cell v k then cell s.slots k else .Empty) else cell out.slots k)⟩ j := by
  rw [restrict_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h), kept_eq,
    update_cast _ _ _ h]
  congr 1; funext j; congr 2
  apply tab_ext; intro k hk; split <;> simp_all

theorem restrict_eq (s : Store) (v : Table) : restrict s v = ok (restrictP s v) := by
  have loop := map_loop (fun i out => restrict_from s v ⟨out⟩ i) Store.mk
    (fun k _ => if cell v k then cell s.slots k else .Empty)
    (fun i out h => by rw [restrict_from, if_pos (ge_64 i h)])
    (fun i out h => by rw [restrict_from_step _ _ _ i h])
    64 0#u8 s.slots (by rw [v0])
  unfold restrict restrictP
  rw [show s = ⟨s.slots⟩ from rfl, loop]
  simp

theorem continued_eq (t : Table) (c : Option U8) : continued t c = ok (continuedP t c) := by
  cases c <;> simp [continued, continuedP, ready_eq]

theorem viewed_eq (W : Window) (a : StandingRecord) : viewed W a = ok (viewedP W a) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 a.evidence
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := idx6 a.witnesses
  obtain ⟨s0, s1⟩ := idx2 a.supersedes
  simp only [viewed, viewedP, e0, e1, e2, e3, w0, w1, w2, w3, w4, w5, s0, s1, cites_eq,
    grounds_eq, continued_eq, bind_tc_ok, ite_ok, v0, lit1, lit2, lit3, lit4, lit5,
    Bool.decide_eq_true, Bool.and_assoc]

theorem supported_eq (s : Store) (W : Window) (a : StandingRecord) :
    supported s W a = ok (supportedP s W a) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 a.evidence
  simp only [supported, supportedP, e0, e1, e2, e3, support_at_eq, bind_tc_ok, ite_ok_or,
    v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.or_assoc]

theorem steady_eq (s : Store) (W : Window) (a : StandingRecord) (w : Witness) (i : U8) :
    steady s W a w i = ok (steadyP s W a w i.val) := by
  simp only [steady, steadyP, found_at_eq, bind_tc_ok, ite_ok_or, Bool.decide_eq_true]

theorem apart_eq (s : Store) (w v : Witness) : apart s w v = ok (apartP s w v) := by
  unfold apart apartP
  by_cases e : w.«seal» = v.«seal»
  · simp [e]
  · by_cases h1 : w.«seal».val < 64
    · by_cases h2 : v.«seal».val < 64
      · simp only [e, if_false, not_ge_64 _ h1, not_ge_64 _ h2, lift, bind_tc_ok,
          index_cast _ _ (lt64 _ h1), index_cast _ _ (lt64 _ h2), h1, h2, decide_true,
          decide_false, Bool.not_false, Bool.true_and]
        cases cell s.slots w.«seal».val <;> cases cell s.slots v.«seal».val <;>
          simp [separate_eq]
      · simp [e, ge_64 v.«seal» (by omega), h2]
    · simp [e, ge_64 w.«seal» (by omega), h1]

theorem pair_eq (s : Store) (W : Window) (a : StandingRecord) (w : Witness) (i : U8)
    (v : Witness) (j : U8) : pair s W a w i v j = ok (pairP s W a w i.val v j.val) := by
  simp only [pair, pairP, steady_eq, apart_eq, bind_tc_ok, ite_ok, Bool.decide_eq_true,
    Bool.and_assoc]

theorem contrasted_eq (s : Store) (W : Window) (a : StandingRecord) :
    contrasted s W a = ok (contrastedP s W a) := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := idx6 a.witnesses
  simp only [contrasted, w0, w1, w2, w3, w4, w5, pair_eq, bind_tc_ok, ite_ok_or,
    Bool.decide_eq_true, v0, lit1, lit2, lit3, lit4, lit5]
  simp [contrastedP, List.range_succ, Bool.or_assoc]

theorem mask_from_step (bits v : Table) (i : U8) (h : i.val < 64) :
    mint.mask_from bits v i = (i + 1#u8) >>= fun j =>
      mint.mask_from (tab (fun k => if k = i.val then (cell bits k && cell v k) else cell bits k))
        v j := by
  rw [mint.mask_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h)]
  cases hb : cell bits i.val <;>
    simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, lift, index_cast _ _ (lt64 i h),
      update_cast _ _ _ h] <;>
    (congr 1; funext j; congr 1; apply tab_ext; intro k hk; split <;> simp_all)

theorem masked_eq (σ v : Table) : mint.masked σ v = ok (maskP σ v) := by
  have loop := map_loop (fun i out => mint.mask_from out v i) id
    (fun k x => x && cell v k)
    (fun i out h => by rw [mint.mask_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [mask_from_step _ _ i h])
    64 0#u8 σ (by rw [v0])
  unfold mint.masked maskP
  rw [loop]
  simp

theorem licensed_eq (h : Store) (W : Window) (a : StandingRecord) (x : U8)
    (p : PolicyRequirements) : licensed h W a x p = ok (licensedP h W a x.val p) := by
  unfold licensed licensedP
  simp only [standing_profile_eq, standing_admissible_eq, lifted_eq, bounded_eq,
    standing_grounded_eq, viewed_eq, supported_eq, contrasted_eq, meets_in_eq, bind_tc_ok]
  cases standingAdmissibleP h a x.val W.seen <;> cases liftedP a <;> cases boundedP a <;>
    cases standingGroundedP a <;> cases viewedP W a <;> cases supportedP h W a <;>
    cases contrastedP h W a <;> cases meetsInP h W a p <;>
    cases (profileL (usedSC a)).rebutter <;> cases (profileL (usedSC a)).undercutter <;> rfl

theorem eligible_eq (s : Store) (σ : Table) (x : U8) (p : PolicyRequirements) :
    eligible s σ x p = ok (eligibleP s σ x.val p) := by
  unfold eligible eligibleP eligibleAt
  by_cases h : x.val < 64
  · simp only [not_ge_64 x h, if_false, signed_at_eq, h, decide_true, Bool.true_and]
    cases signedP σ x.val
    · rfl
    · simp only [if_true, Bool.true_and, lift, bind_tc_ok, index_cast _ _ (lt64 x h)]
      cases cell s.slots x.val with
      | Standing a => simp only [restrict_eq, closure_eqT, masked_eq, bind_tc_ok, licensed_eq]
      | _ => rfl
  · simp [ge_64 x (by omega), h]

/-! ### The evidence view's legitimacy (RQ25 §6.6) and the verifier (§6.3) -/

theorem commit_eq (v : Table) : commit v = ok v := rfl

/-- A well-formed, specified interval that does not begin at the first
    instant, so some earlier interval could precede it (§10.2). -/
def followableP : Time → Bool
  | .At y => decide (0 < y.val)
  | .Between c d => decide (c.val ≤ d.val) && decide (0 < c.val)
  | .Unspecified => false

theorem followable_eq (t : Time) : followable t = ok (followableP t) := by
  cases t <;> simp [followable, followableP, ite_ok, GT.gt, u8_lt, u8_le]

/-- A standing record waiting only for an absent continuation target, its
    own interval followable and its other references ready in `t`. -/
def waitsP (s : Store) (t : Table) (x : Slot) (k : Nat) : Bool :=
  match x with
  | .Standing a =>
    match a.continuation with
    | some c => decide (c.val < 64) && !presentP (cell s.slots c.val) &&
        followableP a.issue.interval && standingCountsP a k &&
        standingCitesP t a && standingGroundsP t a
    | none => false
  | _ => false

/-- The pending-tolerant widening of a round's table `t` computed from `p`:
    empty slots count ready, and so does a record waiting only for an absent
    continuation. -/
def widenP (s : Store) (p t : Table) : Table :=
  tab (fun k => cell t k || !presentP (cell s.slots k) || waitsP s p (cell s.slots k) k)

/-- The pending-tolerant closure (§5.4): a record waiting only for an absent
    parent or continuation enters it, a cycle or an inadmissible record does
    not; nothing is fabricated. -/
def tolerantT (s : Store) : Table :=
  (fun t => widenP s t (roundP s t))^[64] (widenP s emptyTable emptyTable)

theorem waits_eq (s : Store) (t : Table) (x : Slot) (k : U8) :
    waits s t x k = ok (waitsP s t x k.val) := by
  unfold waits waitsP
  cases x with
  | Standing a =>
    simp only
    cases hc : a.continuation with
    | none => simp
    | some c =>
      simp only
      by_cases b : c.val < 64
      · simp only [(u8_lt c 64#u8).mpr (by simpa using b), if_true, lift, bind_tc_ok,
          index_cast _ _ (lt64 c b), present_eq, followable_eq, standing_counts_eq,
          standing_cites_eq,
          standing_grounds_eq, b, decide_true, Bool.true_and]
        cases presentP (cell s.slots c.val) <;> simp [ite_ok, Bool.and_assoc]
      · have hn : ¬ c < 64#u8 := fun e => b (by simpa using (u8_lt _ _).mp e)
        simp [hn, b]
  | _ => rfl

theorem widened_eq (b : Bool) (x : Slot) (w : Bool) :
    widened b x w = ok (b || !presentP x || w) := by
  cases b <;> cases x <;> cases w <;> rfl

theorem widen_from_step (s : Store) (p t : Table) (i : U8) (h : i.val < 64) :
    widen_from s p t i = (i + 1#u8) >>= fun j =>
      widen_from s p (tab (fun k => if k = i.val then
        (cell t k || !presentP (cell s.slots k) || waitsP s p (cell s.slots k) k)
        else cell t k)) j := by
  rw [widen_from]
  simp only [not_ge_64 i h, if_false, lift, bind_tc_ok, index_cast _ _ (lt64 i h), waits_eq,
    widened_eq, update_cast _ _ _ h]
  congr 1; funext j; congr 1
  apply tab_ext; intro k hk; split <;> simp_all

theorem widen_eq (s : Store) (p t : Table) : widen_from s p t 0#u8 = ok (widenP s p t) := by
  have loop := map_loop (fun i out => widen_from s p out i) id
    (fun k x => x || !presentP (cell s.slots k) || waitsP s p (cell s.slots k) k)
    (fun i out h => by rw [widen_from, if_pos (ge_64 i h)]; rfl)
    (fun i out h => by rw [widen_from_step _ _ _ i h])
    64 0#u8 t (by rw [v0])
  rw [loop]
  unfold widenP
  simp

theorem tolerant_from_eq (s : Store) : ∀ n (fuel : U8) (t : Table), fuel.val = n →
    tolerant_from s t fuel = ok ((fun t => widenP s t (roundP s t))^[n] t) := by
  intro n
  induction n with
  | zero =>
    intro fuel t h
    have : fuel = 0#u8 := by rw [u8_eq, v0]; exact h
    rw [tolerant_from, if_pos this]; rfl
  | succ n ih =>
    intro fuel t h
    have hn : ¬ fuel = 0#u8 := by rw [u8_eq, v0]; omega
    obtain ⟨j, hj, hv⟩ := u8_pred fuel (by omega)
    rw [tolerant_from, if_neg hn]
    simp only [round_eq, widen_eq, bind_tc_ok, hj, Function.iterate_succ_apply]
    exact ih j _ (by omega)

theorem tolerant_eq (s : Store) : tolerant s = ok (tolerantT s) := by
  unfold tolerant tolerantT
  simp only [repeat_false, widen_eq, bind_tc_ok]
  exact tolerant_from_eq s 64 64#u8 _ v64

def absentAtP (h : Store) (v : Table) (k : Nat) : Bool := cell v k && !presentP (cell h.slots k)

def outAtP (v : Table) (sl used : U8) (position : Nat) : Bool :=
  decide (position < used.val) && !readyP v sl

def witnessOutP (v : Table) (w : Witness) (used : U8) (position : Nat) : Bool :=
  decide (position < used.val) && w.grounded && !readyP v w.«seal»

def continuationOutP (v : Table) : Option U8 → Bool
  | none => false
  | some c => !readyP v c

def assessmentOutP (v : Table) (e : Assessment) : Bool :=
  outAtP v (cell e.evidence 0).«seal» e.evidence_used 0 ||
    outAtP v (cell e.evidence 1).«seal» e.evidence_used 1 ||
    outAtP v (cell e.evidence 2).«seal» e.evidence_used 2 ||
    outAtP v (cell e.evidence 3).«seal» e.evidence_used 3 ||
    outAtP v (cell e.supersedes 0) e.supersedes_used 0 ||
    outAtP v (cell e.supersedes 1) e.supersedes_used 1

def standingOutP (v : Table) (a : StandingRecord) : Bool :=
  outAtP v (cell a.evidence 0).«seal» a.evidence_used 0 ||
    outAtP v (cell a.evidence 1).«seal» a.evidence_used 1 ||
    outAtP v (cell a.evidence 2).«seal» a.evidence_used 2 ||
    outAtP v (cell a.evidence 3).«seal» a.evidence_used 3 ||
    outAtP v (cell a.supersedes 0) a.supersedes_used 0 ||
    outAtP v (cell a.supersedes 1) a.supersedes_used 1 ||
    witnessOutP v (cell a.witnesses 0) a.witnesses_used 0 ||
    witnessOutP v (cell a.witnesses 1) a.witnesses_used 1 ||
    witnessOutP v (cell a.witnesses 2) a.witnesses_used 2 ||
    witnessOutP v (cell a.witnesses 3) a.witnesses_used 3 ||
    witnessOutP v (cell a.witnesses 4) a.witnesses_used 4 ||
    witnessOutP v (cell a.witnesses 5) a.witnesses_used 5 ||
    continuationOutP v a.continuation

/-- A record of the slot uses a reference outside the view. -/
def reachesOutP (x : Slot) (v : Table) : Bool :=
  match x with
  | .Assessment e => assessmentOutP v e
  | .Standing a => standingOutP v a
  | _ => false

/-- A viewed record reaches outside the view; raw holdings with closure keep
    a pending record visible, so the defect is not raised there. -/
def danglingAtP (h : Store) (v : Table) (m : ViewMode) (k : Nat) : Bool :=
  cell v k && match m with
    | .RawPlusClosure => false
    | _ => reachesOutP (cell h.slots k) v

/-- Grounding, in every mode: under raw holdings the closure equals the view;
    otherwise a held record of the view lies outside the pending-tolerant
    closure, as a cycle does. -/
def ungroundedAtP (h : Store) (v cl tol : Table) (m : ViewMode) (k : Nat) : Bool :=
  cell v k && match m with
    | .RawHoldings => !cell cl k
    | _ => presentP (cell h.slots k) && !cell tol k

/-- A viewed, held seal stamped no earlier than the assessment itself, whose
    stamp is `own`: the bound is the verifier's comparison `τ(r) < τ(a)` over
    the stamps alone, never a number the issuer signs (RQ29). -/
def lateAtP (h : Store) (τ : Stamps) (v : Table) (own : U8) (k : Nat) : Bool :=
  cell v k && presentP (cell h.slots k) && decide (own.val ≤ (cell τ k).val)

def lateP (h : Store) (τ : Stamps) (a : StandingRecord) : Bool :=
  a.stamp_profile && decide (a.«seal».val < 64) &&
    anyFrom 0 (lateAtP h τ a.view (cell τ a.«seal».val))

def ownSealViewedP (a : StandingRecord) : Bool := readyP a.view a.«seal»

def predecessorOutsideP (a : StandingRecord) : Bool :=
  outAtP a.view (cell a.supersedes 0) a.supersedes_used 0 ||
    outAtP a.view (cell a.supersedes 1) a.supersedes_used 1

def foreignAtP (h : Store) (a : StandingRecord) (sl used : U8) (position : Nat) : Bool :=
  decide (position < used.val) && decide (sl.val < 64) &&
    match cell h.slots sl.val with
    | .Empty => false
    | .Standing p => !inStandingP p ⟨a.assessor, a.policy, a.reading, a.issue⟩
    | _ => true

def foreignPredecessorP (h : Store) (a : StandingRecord) : Bool :=
  foreignAtP h a (cell a.supersedes 0) a.supersedes_used 0 ||
    foreignAtP h a (cell a.supersedes 1) a.supersedes_used 1

/-- The eight defects, read from the store restricted to the view, its
    closure, its pending-tolerant closure, and the stamps of viewed seals. -/
def defectsP (s : Store) (τ : Stamps) (a : StandingRecord) : Array Bool 8#usize :=
  Array.make 8#usize
    [anyFrom 0 (absentAtP (restrictP s a.view) a.view), ownSealViewedP a,
      anyFrom 0 (danglingAtP (restrictP s a.view) a.view a.mode),
      anyFrom 0 (ungroundedAtP (restrictP s a.view) a.view (closureT (restrictP s a.view))
        (tolerantT (restrictP s a.view)) a.mode),
      predecessorOutsideP a, continuationOutP a.view a.continuation,
      foreignPredecessorP (restrictP s a.view) a, lateP (restrictP s a.view) τ a]

def clearP (d : Array Bool 8#usize) : Bool :=
  !cell d 0 && !cell d 1 && !cell d 2 && !cell d 3 && !cell d 4 && !cell d 5 && !cell d 6 &&
    !cell d 7

/-- Legitimacy: every defect absent. -/
def legitimateP (s : Store) (τ : Stamps) (a : StandingRecord) : Prop :=
  clearP (defectsP s τ a) = true

/-- A viewed assessment or standing record without a signature (RQ25 L2);
    an account is reported, never signed. -/
def unsignedAtP (h : Store) (σ : Table) (v : Table) (k : Nat) : Bool :=
  cell v k && match cell h.slots k with
    | .Assessment _ => !signedP σ k
    | .Standing _ => !signedP σ k
    | _ => false

/-- Every viewed assessment and standing record is signed, read from the
    store restricted to the view. -/
def authenticatedP (s : Store) (σ : Table) (a : StandingRecord) : Bool :=
  !anyFrom 0 (unsignedAtP (restrictP s a.view) σ a.view)

/-- The verifier (§6.3): the commitment equal, the defect table clear, every
    viewed body authenticated, the record licensed. -/
def verifyP (s : Store) (τ : Stamps) (σ : Table) (x : Nat) (c : Table) (p : PolicyRequirements) :
    Bool :=
  decide (x < 64) && match cell s.slots x with
    | .Standing a =>
      decide (a.view = c) && clearP (defectsP s τ a) && authenticatedP s σ a && eligibleP s σ x p
    | _ => false

theorem unsigned_at_eq (h : Store) (σ v : Table) (i : U8) (hi : i.val < 64) :
    unsigned_at h σ v i = ok (unsignedAtP h σ v i.val) := by
  unfold unsigned_at unsignedAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i hi)]
  cases cell v i.val
  · simp
  · simp only [if_true, Bool.true_and, index_cast _ _ (lt64 i hi)]
    cases cell h.slots i.val <;> simp [signed_at_eq]

theorem unsigned_from_eq (h : Store) (σ v : Table) :
    unsigned_from h σ v 0#u8 = ok (anyFrom 0 (unsignedAtP h σ v)) := by
  have loop := search_loop (unsigned_from h σ v) (unsignedAtP h σ v) true
    (fun i hi => by rw [unsigned_from, if_pos (ge_64 i hi)]; rfl)
    (fun i hi => by
      rw [unsigned_from, if_neg (not_ge_64 i hi)]
      simp only [unsigned_at_eq _ _ _ i hi, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  cases anyFrom 0 _ <;> rfl

theorem authenticated_eq (s : Store) (σ : Table) (a : StandingRecord) :
    authenticated s σ a = ok (authenticatedP s σ a) := by
  unfold authenticated authenticatedP
  simp only [restrict_eq, unsigned_from_eq, bind_tc_ok]
  cases anyFrom 0 _ <;> rfl

theorem absent_at_eq (h : Store) (v : Table) (i : U8) (hi : i.val < 64) :
    absent_at h v i = ok (absentAtP h v i.val) := by
  unfold absent_at absentAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i hi), present_eq]
  cases cell v i.val <;> simp

theorem absent_from_eq (h : Store) (v : Table) :
    absent_from h v 0#u8 = ok (anyFrom 0 (absentAtP h v)) := by
  have loop := search_loop (absent_from h v) (absentAtP h v) true
    (fun i hi => by rw [absent_from, if_pos (ge_64 i hi)]; rfl)
    (fun i hi => by
      rw [absent_from, if_neg (not_ge_64 i hi)]
      simp only [absent_at_eq _ _ i hi, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  cases anyFrom 0 _ <;> rfl

theorem out_at_eq (v : Table) (sl used position : U8) :
    out_at v sl used position = ok (outAtP v sl used position.val) := by
  unfold out_at outAtP
  by_cases h : position.val < used.val
  · simp [(u8_lt position used).mpr h, h, ready_eq]
  · have hn : ¬ position < used := fun e => h ((u8_lt _ _).mp e)
    simp [hn, h]

theorem witness_out_eq (v : Table) (w : Witness) (used position : U8) :
    witness_out v w used position = ok (witnessOutP v w used position.val) := by
  unfold witness_out witnessOutP
  by_cases h : position.val < used.val
  · cases g : w.grounded <;> simp [(u8_lt position used).mpr h, h, g, ready_eq]
  · have hn : ¬ position < used := fun e => h ((u8_lt _ _).mp e)
    simp [hn, h]

theorem continuation_out_eq (v : Table) (c : Option U8) :
    continuation_out v c = ok (continuationOutP v c) := by
  cases c <;> simp [continuation_out, continuationOutP, ready_eq]

theorem assessment_out_eq (v : Table) (e : Assessment) :
    assessment_out v e = ok (assessmentOutP v e) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 e.evidence
  obtain ⟨s0, s1⟩ := idx2 e.supersedes
  simp only [assessment_out, assessmentOutP, e0, e1, e2, e3, s0, s1, out_at_eq, bind_tc_ok,
    ite_ok_or, v0, lit1, lit2, lit3, Bool.decide_eq_true, Bool.or_assoc]

theorem standing_out_eq (v : Table) (a : StandingRecord) :
    standing_out v a = ok (standingOutP v a) := by
  obtain ⟨e0, e1, e2, e3⟩ := idx4 a.evidence
  obtain ⟨s0, s1⟩ := idx2 a.supersedes
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := idx6 a.witnesses
  simp only [standing_out, standingOutP, e0, e1, e2, e3, s0, s1, w0, w1, w2, w3, w4, w5,
    out_at_eq, witness_out_eq, continuation_out_eq, bind_tc_ok, ite_ok_or, v0, lit1, lit2,
    lit3, lit4, lit5, Bool.decide_eq_true, Bool.or_assoc]

theorem reaches_out_eq (x : Slot) (v : Table) : reaches_out x v = ok (reachesOutP x v) := by
  cases x <;> simp [reaches_out, reachesOutP, assessment_out_eq, standing_out_eq]

theorem dangling_at_eq (h : Store) (v : Table) (m : ViewMode) (i : U8) (hi : i.val < 64) :
    dangling_at h v m i = ok (danglingAtP h v m i.val) := by
  unfold dangling_at danglingAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i hi)]
  cases cell v i.val <;> cases m <;> simp [lift, index_cast _ _ (lt64 i hi), reaches_out_eq]

theorem dangling_from_eq (h : Store) (v : Table) (m : ViewMode) :
    dangling_from h v m 0#u8 = ok (anyFrom 0 (danglingAtP h v m)) := by
  have loop := search_loop (dangling_from h v m) (danglingAtP h v m) true
    (fun i hi => by rw [dangling_from, if_pos (ge_64 i hi)]; rfl)
    (fun i hi => by
      rw [dangling_from, if_neg (not_ge_64 i hi)]
      simp only [dangling_at_eq _ _ _ i hi, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  cases anyFrom 0 _ <;> rfl

theorem ungrounded_at_eq (h : Store) (v cl tol : Table) (m : ViewMode) (i : U8)
    (hi : i.val < 64) :
    ungrounded_at h v cl tol m i = ok (ungroundedAtP h v cl tol m i.val) := by
  unfold ungrounded_at ungroundedAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i hi)]
  cases cell v i.val <;> cases m <;>
    simp [lift, index_cast _ _ (lt64 i hi), present_eq] <;>
    cases presentP (cell h.slots i.val) <;> simp [lift, index_cast _ _ (lt64 i hi)]

theorem ungrounded_from_eq (h : Store) (v cl tol : Table) (m : ViewMode) :
    ungrounded_from h v cl tol m 0#u8 = ok (anyFrom 0 (ungroundedAtP h v cl tol m)) := by
  have loop := search_loop (ungrounded_from h v cl tol m) (ungroundedAtP h v cl tol m) true
    (fun i hi => by rw [ungrounded_from, if_pos (ge_64 i hi)]; rfl)
    (fun i hi => by
      rw [ungrounded_from, if_neg (not_ge_64 i hi)]
      simp only [ungrounded_at_eq _ _ _ _ _ i hi, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  cases anyFrom 0 _ <;> rfl

theorem late_at_eq (h : Store) (τ : Stamps) (v : Table) (hz i : U8) (hi : i.val < 64) :
    late_at h τ v hz i = ok (lateAtP h τ v hz i.val) := by
  unfold late_at lateAtP
  simp only [lift, bind_tc_ok, index_cast _ _ (lt64 i hi), present_eq]
  cases cell v i.val <;> simp <;> cases presentP (cell h.slots i.val) <;>
    simp [lift, index_cast _ _ (lt64 i hi), GE.ge, u8_le]

theorem late_from_eq (h : Store) (τ : Stamps) (v : Table) (hz : U8) :
    late_from h τ v hz 0#u8 = ok (anyFrom 0 (lateAtP h τ v hz)) := by
  have loop := search_loop (late_from h τ v hz) (lateAtP h τ v hz) true
    (fun i hi => by rw [late_from, if_pos (ge_64 i hi)]; rfl)
    (fun i hi => by
      rw [late_from, if_neg (not_ge_64 i hi)]
      simp only [late_at_eq _ _ _ _ i hi, bind_tc_ok])
    64 0#u8 (by rw [v0])
  rw [loop, v0]
  cases anyFrom 0 _ <;> rfl

theorem late_eq (h : Store) (τ : Stamps) (a : StandingRecord) : late h τ a = ok (lateP h τ a) := by
  unfold late lateP
  cases a.stamp_profile
  · simp
  · by_cases b : a.«seal».val < 64
    · simp [(u8_lt a.«seal» 64#u8).mpr (by simpa using b), b, lift, index_cast _ _ (lt64 _ b),
        late_from_eq]
    · have hn : ¬ a.«seal» < 64#u8 := fun e => b (by simpa using (u8_lt _ _).mp e)
      simp [hn, b]

theorem foreign_at_eq (h : Store) (a : StandingRecord) (sl used position : U8) :
    foreign_at h a sl used position = ok (foreignAtP h a sl used position.val) := by
  unfold foreign_at foreignAtP
  by_cases hp : position.val < used.val
  · have hn : ¬ position >= used := by rw [u8_ge]; omega
    by_cases b : sl.val < 64
    · simp only [hn, not_ge_64 _ b, if_false, hp, b, decide_true, Bool.true_and, lift,
        bind_tc_ok, index_cast _ _ (lt64 _ b)]
      cases cell h.slots sl.val <;> simp [in_standing_stream_eq]
    · simp [hn, ge_64 sl (by omega), b]
  · have hn : position >= used := by rw [u8_ge]; omega
    simp [hn, hp]

theorem foreign_predecessor_eq (h : Store) (a : StandingRecord) :
    foreign_predecessor h a = ok (foreignPredecessorP h a) := by
  obtain ⟨s0, s1⟩ := idx2 a.supersedes
  simp only [foreign_predecessor, foreignPredecessorP, s0, s1, foreign_at_eq, bind_tc_ok,
    ite_ok_or, v0, lit1, Bool.decide_eq_true]

theorem predecessor_outside_eq (a : StandingRecord) :
    predecessor_outside a = ok (predecessorOutsideP a) := by
  obtain ⟨s0, s1⟩ := idx2 a.supersedes
  simp only [predecessor_outside, predecessorOutsideP, s0, s1, out_at_eq, bind_tc_ok, ite_ok_or,
    v0, lit1, Bool.decide_eq_true]

theorem own_seal_viewed_eq (a : StandingRecord) : own_seal_viewed a = ok (ownSealViewedP a) := by
  simp [own_seal_viewed, ownSealViewedP, ready_eq]

theorem legitimacy_eq (s : Store) (τ : Stamps) (a : StandingRecord) :
    legitimacy s τ a = ok (defectsP s τ a) := by
  simp only [legitimacy, defectsP, restrict_eq, closure_eqT, tolerant_eq, absent_from_eq,
    own_seal_viewed_eq, dangling_from_eq, ungrounded_from_eq, predecessor_outside_eq,
    continuation_out_eq, foreign_predecessor_eq, late_eq, bind_tc_ok]

theorem clear_eq (d : Array Bool 8#usize) : clear d = ok (clearP d) := by
  have ix : ∀ (i : Usize) (k : Nat), i.val = k → k < 8 →
      Array.index_usize d i = ok (cell d k) := by
    intro i k e hk; subst e; exact index_lit d i (by simp; omega)
  unfold clear clearP
  simp only [ix 0#usize 0 (by simp) (by omega), ix 1#usize 1 (by simp) (by omega),
    ix 2#usize 2 (by simp) (by omega), ix 3#usize 3 (by simp) (by omega),
    ix 4#usize 4 (by simp) (by omega), ix 5#usize 5 (by simp) (by omega),
    ix 6#usize 6 (by simp) (by omega), ix 7#usize 7 (by simp) (by omega), bind_tc_ok]
  cases cell d 0 <;> cases cell d 1 <;> cases cell d 2 <;> cases cell d 3 <;> cases cell d 4 <;>
    cases cell d 5 <;> cases cell d 6 <;> cases cell d 7 <;> rfl

theorem verify_eq (s : Store) (τ : Stamps) (σ : Table) (x : U8) (c : Table)
    (p : PolicyRequirements) : verify s τ σ x c p = ok (verifyP s τ σ x.val c p) := by
  unfold verify verifyP
  by_cases h : x.val < 64
  · simp only [not_ge_64 x h, if_false, h, decide_true, Bool.true_and, lift, bind_tc_ok,
      index_cast _ _ (lt64 x h)]
    cases cell s.slots x.val with
    | Standing a =>
      simp only [commit_eq, same_table_eq, legitimacy_eq, clear_eq, authenticated_eq, eligible_eq,
        bind_tc_ok]
      by_cases e : a.view = c <;> cases clearP (defectsP s τ a) <;>
        cases authenticatedP s σ a <;> simp [e]
    | _ => rfl
  · simp [ge_64 x (by omega), h]

/-! ### What the report asks (RQ22 §10.2, P1 to P8) -/

/-- P1, public-input extensionality: the licensing rule, the standing label and
    the standing heads are total functions of the store, the signed table, the
    seal or stream and the policy, and of nothing else, so equal public inputs
    give equal results. P2 follows for any evaluator whose inputs are public
    only: two worlds that agree on every admitted record and differ in a hidden
    or later fact receive one answer, so no such evaluator determines that fact
    in both. -/
theorem standing_extensional (s s' : Store) (σ σ' : Table) (x : U8) (q : StandingStream)
    (a a' : StandingRecord) (p p' : PolicyRequirements) (hs : s = s') (hσ : σ = σ')
    (ha : a = a') (hp : p = p') :
    eligible s σ x p = eligible s' σ' x p' ∧ standing_heads s σ q = standing_heads s' σ' q ∧
      standing_label a p = standing_label a' p' ∧ eligible s σ x p = ok (eligibleP s σ x.val p) ∧
      standing_label a p = ok (standingLabelP a p) := by
  subst hs hσ ha hp
  exact ⟨rfl, rfl, rfl, eligible_eq s σ x p, standing_label_exact a p⟩

/-- Cross-kind (P3): a standing record is never retired in an episode stream,
    an episode assessment never in a standing stream, and neither kind is a
    successor in the other's streams. -/
theorem cross_kind_retires_nothing (s : Store) (σ : Table) (x : U8) (q : Stream)
    (r : StandingStream) :
    ((∃ a, cell s.slots x.val = .Standing a) → superseded s σ x q = ok false) ∧
    ((∃ a, cell s.slots x.val = .Assessment a) → standing_superseded s σ x r = ok false) ∧
    (∀ k a, cell s.slots k = .Standing a → successorP s (closureT s) σ x.val q k = false) ∧
    (∀ k a, cell s.slots k = .Assessment a →
      standingSuccessorP s (closureT s) σ x.val r k = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, h⟩
    exact foreign_target_retires_nothing s σ x q (fun b e => by rw [h] at e; cases e)
  · rintro ⟨a, h⟩
    rw [standing_superseded_eq]; simp [standingRetirableP, h]
  · intro k a h; simp [successorP, h]
  · intro k a h; simp [standingSuccessorP, h]

theorem standing_foreign_target_retires_nothing (s : Store) (σ : Table) (x : U8)
    (q : StandingStream)
    (outside : ∀ a, cell s.slots x.val = .Standing a → inStandingP a q = false) :
    standing_superseded s σ x q = ok false := by
  rw [standing_superseded_eq, Result.ok.injEq]
  cases h : cell s.slots x.val with
  | Standing a => simp [standingRetirableP, h, outside a h]
  | _ => simp [standingRetirableP, h]

theorem standing_cross_stream_retires_nothing (s : Store) (σ : Table) (x : U8)
    (q : StandingStream)
    (other : ∀ k < 64, ∀ b, cell s.slots k = .Standing b → standingNamesP b x.val = true →
      inStandingP b q = false) :
    standing_superseded s σ x q = ok false := by
  rw [standing_superseded_eq, Result.ok.injEq]
  cases e : standingRetiresP s (closureT s) σ x.val q
  · simp
  · obtain ⟨k, _, hk, m⟩ :=
      (anyFrom_true (p := standingSuccessorP s (closureT s) σ x.val q)).mp e
    simp only [standingSuccessorP, Bool.and_eq_true] at m
    obtain ⟨_, m⟩ := m
    split at m
    · rename_i b hb
      simp only [Bool.and_eq_true] at m
      rw [other k hk b hb m.2] at m
      cases m.1
    · cases m

/-- P3 for standing streams: a standing record under another reading is never
    superseded in the queried stream, and a rival-reading successor retires
    nothing. -/
theorem standing_cross_reading_retires_nothing (s : Store) (σ : Table) (x : U8)
    (q : StandingStream) :
    ((∀ a, cell s.slots x.val = .Standing a → a.reading ≠ q.reading) →
      standing_superseded s σ x q = ok false) ∧
    ((∀ k < 64, ∀ b, cell s.slots k = .Standing b → standingNamesP b x.val = true →
      b.reading ≠ q.reading) → standing_superseded s σ x q = ok false) :=
  ⟨fun h => standing_foreign_target_retires_nothing s σ x q
      (fun a e => by simp [inStandingP, h a e]),
    fun h => standing_cross_stream_retires_nothing s σ x q
      (fun k hk b e n => by simp [inStandingP, h k hk b e n])⟩

/-- P8: the policy seal is stream identity, so a tightened policy is its own
    stream: a record under another policy is never superseded in the queried
    stream, and another policy's successor retires nothing. -/
theorem policy_streams_separate (s : Store) (σ : Table) (x : U8) (q : StandingStream) :
    ((∀ a, cell s.slots x.val = .Standing a → a.policy ≠ q.policy) →
      standing_superseded s σ x q = ok false) ∧
    ((∀ k < 64, ∀ b, cell s.slots k = .Standing b → standingNamesP b x.val = true →
      b.policy ≠ q.policy) → standing_superseded s σ x q = ok false) :=
  ⟨fun h => standing_foreign_target_retires_nothing s σ x q
      (fun a e => by simp [inStandingP, h a e]),
    fun h => standing_cross_stream_retires_nothing s σ x q
      (fun k hk b e n => by simp [inStandingP, h k hk b e n])⟩

/-- P4, provenance closure: an eligible record is a valid standing record, and
    every grounded witness it uses names a record of the least closure; a cycle
    of mutually witnessing records never enters it. -/
theorem eligible_closure (s : Store) (σ : Table) (x : U8) (p : PolicyRequirements)
    (h : eligible s σ x p = ok true) :
    ∃ a, cell s.slots x.val = .Standing a ∧
      standingAdmissibleP (restrictP s a.view) a x.val (closureT (restrictP s a.view)) = true ∧
      ∀ j < 6, j < a.witnesses_used.val → (cell a.witnesses j).grounded = true →
        (cell a.witnesses j).«seal».val < 64 ∧
          cell (closureT (restrictP s a.view)) (cell a.witnesses j).«seal».val = true := by
  rw [eligible_eq, Result.ok.injEq] at h
  unfold eligibleP eligibleAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, m⟩ := h
  split at m
  · rename_i a e
    unfold licensedP at m
    simp only [Bool.and_eq_true] at m
    have adm := m.1.1.1.1.1.1.1.1.1
    refine ⟨a, e, adm, ?_⟩
    simp only [standingAdmissibleP, standingGroundsP, Bool.and_eq_true] at adm
    obtain ⟨⟨_, ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩⟩, _⟩ := adm
    have use : ∀ (w : Witness) (j : Nat), j < a.witnesses_used.val → w.grounded = true →
        groundsP (closureT (restrictP s a.view)) w a.witnesses_used j = true →
        w.«seal».val < 64 ∧ cell (closureT (restrictP s a.view)) w.«seal».val = true := by
      intro w j l g c
      simp only [groundsP, readyP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, g,
        Bool.not_true, Bool.false_eq_true, or_false] at c
      rcases c with c | c
      · omega
      · exact c
    intro j hj l g
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact use _ _ l g g0
    · exact use _ _ l g g1
    · exact use _ _ l g g2
    · exact use _ _ l g g3
    · exact use _ _ l g g4
    · exact use _ _ l g g5
  · cases m

/-- P5, delivery order: replicas that received the same compatible records in
    any order license and head alike. -/
theorem eligible_delivery_order {l l' : List Slot} (perm : l.Perm l')
    (h : ∀ x ∈ l, ∀ y ∈ l, x = y ∨ sealP x ≠ sealP y) (s : Store) (σ : Table) (x : U8)
    (p : PolicyRequirements) (q : StandingStream) :
    eligible (l.foldl insertP s) σ x p = eligible (l'.foldl insertP s) σ x p ∧
      standing_heads (l.foldl insertP s) σ q = standing_heads (l'.foldl insertP s) σ q := by
  rw [delivery_order perm h s]; exact ⟨rfl, rfl⟩

/-- No used reference of the slot names seal `j`: evidence, superseded
    predecessors, witnesses and the continuation. -/
def Avoids (x : Slot) (j : Nat) : Prop :=
  match x with
  | .Assessment a => (∀ i < 4, i < a.evidence_used.val → (cell a.evidence i).«seal».val ≠ j) ∧
      (∀ i < 2, i < a.supersedes_used.val → (cell a.supersedes i).val ≠ j)
  | .Standing a => (∀ i < 4, i < a.evidence_used.val → (cell a.evidence i).«seal».val ≠ j) ∧
      (∀ i < 2, i < a.supersedes_used.val → (cell a.supersedes i).val ≠ j) ∧
      (∀ i < 6, i < a.witnesses_used.val → (cell a.witnesses i).«seal».val ≠ j) ∧
      (∀ c, a.continuation = some c → c.val ≠ j)
  | _ => True

/-- Two tables, or two stores, agree off seal `j`. -/
def Agree (t t' : Table) (j : Nat) : Prop := ∀ k < 64, k ≠ j → cell t k = cell t' k
def AgreeS (s s' : Store) (j : Nat) : Prop := ∀ k < 64, k ≠ j → cell s.slots k = cell s'.slots k

theorem off {n : Nat} {used : U8} {j : Nat} {f : Nat → Nat}
    (h : ∀ i < n, i < used.val → f i ≠ j) (i : Nat) (hi : i < n) : used.val ≤ i ∨ f i ≠ j := by
  by_cases e : i < used.val
  · exact Or.inr (h i hi e)
  · exact Or.inl (by omega)

theorem ready_congr {t t' : Table} {j : Nat} (h : Agree t t' j) (sl : U8) (n : sl.val ≠ j) :
    readyP t sl = readyP t' sl := by
  unfold readyP
  by_cases l : sl.val < 64
  · rw [h _ l n]
  · simp [l]

theorem cites_congr {t t' : Table} {j : Nat} (h : Agree t t' j) (sl used : U8) (i : Nat)
    (n : used.val ≤ i ∨ sl.val ≠ j) : citesP t sl used i = citesP t' sl used i := by
  unfold citesP
  rcases n with n | n
  · simp [n]
  · rw [ready_congr h sl n]

theorem grounds_congr {t t' : Table} {j : Nat} (h : Agree t t' j) (w : Witness) (used : U8)
    (i : Nat) (n : used.val ≤ i ∨ w.«seal».val ≠ j) :
    groundsP t w used i = groundsP t' w used i := by
  unfold groundsP
  rcases n with n | n
  · simp [n]
  · rw [ready_congr h _ n]

theorem continues_congr {s s' : Store} {t t' : Table} {j : Nat} (h : Agree t t' j)
    (hs : AgreeS s s' j) (a : StandingRecord) (n : ∀ c, a.continuation = some c → c.val ≠ j) :
    continuesP s t a = continuesP s' t' a := by
  unfold continuesP
  cases hc : a.continuation with
  | none => rfl
  | some c =>
    have nc := n c hc
    dsimp only
    rw [ready_congr h c nc]
    by_cases l : c.val < 64
    · rw [hs _ l nc]
    · simp [readyP, l]

theorem admissible_congr {s s' : Store} {t t' : Table} {j : Nat} (h : Agree t t' j)
    (hs : AgreeS s s' j) (x : Slot) (k : Nat) (av : Avoids x j) :
    admissibleP s x k t = admissibleP s' x k t' := by
  cases x with
  | Empty => rfl
  | Account a => rfl
  | Assessment a =>
    obtain ⟨ev, su⟩ := av
    simp only [admissibleP]
    rw [cites_congr h _ _ _ (off ev 0 (by omega)), cites_congr h _ _ _ (off ev 1 (by omega)),
      cites_congr h _ _ _ (off ev 2 (by omega)), cites_congr h _ _ _ (off ev 3 (by omega)),
      cites_congr h _ _ _ (off su 0 (by omega)), cites_congr h _ _ _ (off su 1 (by omega))]
  | Standing a =>
    obtain ⟨ev, su, wi, co⟩ := av
    simp only [admissibleP, standingAdmissibleP, standingCitesP, standingGroundsP]
    rw [cites_congr h _ _ _ (off ev 0 (by omega)), cites_congr h _ _ _ (off ev 1 (by omega)),
      cites_congr h _ _ _ (off ev 2 (by omega)), cites_congr h _ _ _ (off ev 3 (by omega)),
      cites_congr h _ _ _ (off su 0 (by omega)), cites_congr h _ _ _ (off su 1 (by omega)),
      grounds_congr h _ _ _ (off wi 0 (by omega)), grounds_congr h _ _ _ (off wi 1 (by omega)),
      grounds_congr h _ _ _ (off wi 2 (by omega)), grounds_congr h _ _ _ (off wi 3 (by omega)),
      grounds_congr h _ _ _ (off wi 4 (by omega)), grounds_congr h _ _ _ (off wi 5 (by omega)),
      continues_congr h hs a co]

theorem insert_agree (s : Store) (c : Account) : AgreeS (insertP s (.Account c)) s c.«seal».val := by
  intro k hk n
  rw [insert_cell _ _ _ hk]
  simp only [sealP]
  rw [if_neg (fun e => n e.symm)]

theorem closure_agree_of {s' s : Store} {j : Nat} (hs : AgreeS s' s j)
    (unnamed : ∀ k < 64, Avoids (cell s.slots k) j) : Agree (closureT s') (closureT s) j := by
  suffices ∀ n, Agree ((roundP s')^[n] emptyTable) ((roundP s)^[n] emptyTable) j from this 64
  intro n
  induction n with
  | zero => intro k _ _; rfl
  | succ n ih =>
    intro k hk e
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [roundP, cell_tab _ hk]
    rw [hs k hk e]
    exact admissible_congr ih hs _ k (unnamed k hk)

theorem closure_agree (s : Store) (c : Account)
    (unnamed : ∀ k < 64, Avoids (cell s.slots k) c.«seal».val) :
    Agree (closureT (insertP s (.Account c))) (closureT s) c.«seal».val :=
  closure_agree_of (insert_agree s c) unnamed

theorem restrict_agree {s' s : Store} {j : Nat} (hs : AgreeS s' s j) (v : Table) :
    AgreeS (restrictP s' v) (restrictP s v) j := by
  intro k hk n
  simp only [restrictP, cell_tab _ hk]
  rw [hs k hk n]

theorem restrict_avoids {s : Store} {j : Nat} (unnamed : ∀ k < 64, Avoids (cell s.slots k) j)
    (v : Table) : ∀ k < 64, Avoids (cell (restrictP s v).slots k) j := by
  intro k hk
  simp only [restrictP, cell_tab _ hk]
  split
  · exact unnamed k hk
  · simp [Avoids]

/-- What a record's evidence names, read off a store that avoids `j`. -/
theorem evidence_avoids {s : Store} {j k : Nat} (na : ∀ k < 64, Avoids (cell s.slots k) j)
    (hk : k < 64) {e : Assessment} (h : cell s.slots k = .Assessment e) :
    ∀ i < 4, i < e.evidence_used.val → (cell e.evidence i).«seal».val ≠ j := by
  have a := na k hk
  rw [h] at a
  exact a.1

theorem account_time_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (u : EvidenceUse)
    (used : U8) (i : Nat) (t : Time) (n : i < used.val → u.«seal».val ≠ j) :
    accountTimeP s u used i t = accountTimeP s' u used i t := by
  unfold accountTimeP
  by_cases l : i < used.val
  · by_cases b : u.«seal».val < 64
    · rw [hs _ b (n l)]
    · simp [b]
  · simp [l]

theorem described_in_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (e : Assessment)
    (ev : ∀ i < 4, i < e.evidence_used.val → (cell e.evidence i).«seal».val ≠ j) (t : Time) :
    describedInP s e t = describedInP s' e t := by
  simp only [describedInP]
  rw [account_time_congr hs _ _ _ _ (ev 0 (by omega)), account_time_congr hs _ _ _ _ (ev 1 (by omega)),
    account_time_congr hs _ _ _ _ (ev 2 (by omega)), account_time_congr hs _ _ _ _ (ev 3 (by omega))]

theorem names_account_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (u : EvidenceUse)
    (used : U8) (i : Nat) (n : i < used.val → u.«seal».val ≠ j) :
    namesAccountP s u used i = namesAccountP s' u used i := by
  unfold namesAccountP
  by_cases l : i < used.val
  · by_cases b : u.«seal».val < 64
    · rw [hs _ b (n l)]
    · simp [b]
  · simp [l]

theorem names_account_congr' {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (u : EvidenceUse)
    (used : U8) (i : Nat) (n : i < used.val → u.«seal».val ≠ j) :
    namesAccountP s u used i = namesAccountP s' u used i := names_account_congr hs u used i n

theorem cites_accounts_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (g : Assessment)
    (gv : ∀ i < 4, i < g.evidence_used.val → (cell g.evidence i).«seal».val ≠ j) :
    citesAccountsP s g = citesAccountsP s' g := by
  simp only [citesAccountsP]
  rw [names_account_congr hs _ _ _ (gv 0 (by omega)), names_account_congr hs _ _ _ (gv 1 (by omega)),
    names_account_congr hs _ _ _ (gv 2 (by omega)), names_account_congr hs _ _ _ (gv 3 (by omega))]

theorem rests_at_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (u : EvidenceUse)
    (used : U8) (i : Nat) (n : i < used.val → u.«seal».val ≠ j) :
    restsAtP s u used i = restsAtP s' u used i := by
  unfold restsAtP
  by_cases l : i < used.val
  · by_cases b : u.«seal».val < 64
    · rw [hs _ b (n l)]
    · simp [b]
  · simp [l]

theorem rests_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (g : Assessment)
    (gv : ∀ i < 4, i < g.evidence_used.val → (cell g.evidence i).«seal».val ≠ j) :
    restsP s g = restsP s' g := by
  simp only [restsP]
  rw [rests_at_congr hs _ _ _ (gv 0 (by omega)), rests_at_congr hs _ _ _ (gv 1 (by omega)),
    rests_at_congr hs _ _ _ (gv 2 (by omega)), rests_at_congr hs _ _ _ (gv 3 (by omega))]

theorem scoped_at_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (u : EvidenceUse)
    (used : U8) (i : Nat) (t : Time) (n : i < used.val → u.«seal».val ≠ j) :
    scopedAtP s u used i t = scopedAtP s' u used i t := by
  unfold scopedAtP
  by_cases l : i < used.val
  · by_cases b : u.«seal».val < 64
    · rw [hs _ b (n l)]
    · simp [b]
  · simp [l]

theorem scoped_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (e : Assessment)
    (ev : ∀ i < 4, i < e.evidence_used.val → (cell e.evidence i).«seal».val ≠ j) (t : Time) :
    scopedP s e t = scopedP s' e t := by
  simp only [scopedP]
  rw [cites_accounts_congr hs e ev, scoped_at_congr hs _ _ _ _ (ev 0 (by omega)),
    scoped_at_congr hs _ _ _ _ (ev 1 (by omega)), scoped_at_congr hs _ _ _ _ (ev 2 (by omega)),
    scoped_at_congr hs _ _ _ _ (ev 3 (by omega)), scoped_at_congr hs _ _ _ _ (ev 0 (by omega)),
    scoped_at_congr hs _ _ _ _ (ev 1 (by omega)), scoped_at_congr hs _ _ _ _ (ev 2 (by omega)),
    scoped_at_congr hs _ _ _ _ (ev 3 (by omega))]

theorem backs_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (e : Assessment)
    (ev : ∀ i < 4, i < e.evidence_used.val → (cell e.evidence i).«seal».val ≠ j)
    (a : StandingRecord) : backsP s e a = backsP s' e a := by
  unfold backsP
  cases a.conclusion with
  | Suspended => rfl
  | Lifted l => simp only [scoped_congr hs e ev, rests_congr hs e ev]

theorem concordant_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (e : Assessment)
    (ev : ∀ i < 4, i < e.evidence_used.val → (cell e.evidence i).«seal».val ≠ j)
    (a : StandingRecord) : concordantP s e a = concordantP s' e a := by
  unfold concordantP
  rw [scoped_congr hs e ev, rests_congr hs e ev]

theorem close_at_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (u : EvidenceUse)
    (used : U8) (i : Nat) (t : Time) (n : i < used.val → u.«seal».val ≠ j) :
    closeAtP s u used i t = closeAtP s' u used i t := by
  unfold closeAtP
  by_cases l : i < used.val
  · by_cases b : u.«seal».val < 64
    · rw [hs _ b (n l)]
    · simp [b]
  · simp [l]

theorem near_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (f : Assessment)
    (fv : ∀ i < 4, i < f.evidence_used.val → (cell f.evidence i).«seal».val ≠ j) (t : Time) :
    nearP s f t = nearP s' f t := by
  simp only [nearP]
  rw [close_at_congr hs _ _ _ _ (fv 0 (by omega)), close_at_congr hs _ _ _ _ (fv 1 (by omega)),
    close_at_congr hs _ _ _ _ (fv 2 (by omega)), close_at_congr hs _ _ _ _ (fv 3 (by omega))]

theorem clash_at_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (u : EvidenceUse) (used : U8) (i : Nat)
    (f : Assessment) (n : i < used.val → u.«seal».val ≠ j)
    (fv : ∀ i < 4, i < f.evidence_used.val → (cell f.evidence i).«seal».val ≠ j) :
    clashAtP s u used i f = clashAtP s' u used i f := by
  unfold clashAtP
  by_cases l : i < used.val
  · by_cases b : u.«seal».val < 64
    · rw [hs _ b (n l)]
      cases cell s'.slots u.«seal».val <;> simp only
      rw [near_congr hs f fv]
    · simp [b]
  · simp [l]

theorem separate_congr {s s' : Store} {j : Nat} (hs : AgreeS s s' j) (e f : Assessment)
    (ev : ∀ i < 4, i < e.evidence_used.val → (cell e.evidence i).«seal».val ≠ j)
    (fv : ∀ i < 4, i < f.evidence_used.val → (cell f.evidence i).«seal».val ≠ j) :
    separateP s e f = separateP s' e f := by
  have ca : ∀ (g : Assessment), (∀ i < 4, i < g.evidence_used.val →
      (cell g.evidence i).«seal».val ≠ j) → citesAccountsP s g = citesAccountsP s' g := by
    intro g gv
    simp only [citesAccountsP]
    rw [names_account_congr hs _ _ _ (gv 0 (by omega)), names_account_congr hs _ _ _ (gv 1 (by omega)),
      names_account_congr hs _ _ _ (gv 2 (by omega)), names_account_congr hs _ _ _ (gv 3 (by omega))]
  simp only [separateP]
  rw [ca e ev, ca f fv, clash_at_congr hs _ _ _ _ (ev 0 (by omega)) fv,
    clash_at_congr hs _ _ _ _ (ev 1 (by omega)) fv, clash_at_congr hs _ _ _ _ (ev 2 (by omega)) fv,
    clash_at_congr hs _ _ _ _ (ev 3 (by omega)) fv]

theorem support_at_congr {s s' : Store} {t t' σ : Table} {j : Nat} (hs : AgreeS s s' j)
    (hw : Agree t t' j) (na : ∀ k < 64, Avoids (cell s'.slots k) j) (a : StandingRecord)
    (u : EvidenceUse) (i : Nat) (n : i < a.evidence_used.val → u.«seal».val ≠ j) :
    supportAtP s ⟨t, σ⟩ a u i = supportAtP s' ⟨t', σ⟩ a u i := by
  unfold supportAtP
  by_cases l : i < a.evidence_used.val
  · by_cases b : u.«seal».val < 64
    · simp only
      rw [hs _ b (n l), hw _ b (n l)]
      cases h : cell s'.slots u.«seal».val <;> simp only
      rename_i ep
      rw [backs_congr hs ep (evidence_avoids na b h)]
    · simp [b]
  · simp [l]

theorem anchored_congr {s s' : Store} {t t' σ : Table} {j : Nat} (hs : AgreeS s s' j)
    (hw : Agree t t' j) (na : ∀ k < 64, Avoids (cell s'.slots k) j) (a : StandingRecord)
    (ev : ∀ i < 4, i < a.evidence_used.val → (cell a.evidence i).«seal».val ≠ j) (c : Account) :
    anchoredP s ⟨t, σ⟩ a c = anchoredP s' ⟨t', σ⟩ a c := by
  have f : ∀ i < 4, anchoredAtP s ⟨t, σ⟩ a (cell a.evidence i) i c =
      anchoredAtP s' ⟨t', σ⟩ a (cell a.evidence i) i c := by
    intro i hi
    unfold anchoredAtP
    rw [support_at_congr hs hw na a _ i (ev i hi)]
    by_cases l : i < a.evidence_used.val
    · by_cases b : (cell a.evidence i).«seal».val < 64
      · rw [hs _ b (ev i hi l)]
        cases h : cell s'.slots (cell a.evidence i).«seal».val <;> simp only
        rename_i e
        rw [described_in_congr hs e (evidence_avoids na b h)]
      · simp [b]
    · simp [supportAtP, l]
  simp only [anchoredP]
  rw [f 0 (by omega), f 1 (by omega), f 2 (by omega), f 3 (by omega)]

theorem kind_fits_congr {s s' : Store} {t t' σ : Table} {j : Nat} (hs : AgreeS s s' j)
    (hw : Agree t t' j) (na : ∀ k < 64, Avoids (cell s'.slots k) j) (a : StandingRecord)
    (ev : ∀ i < 4, i < a.evidence_used.val → (cell a.evidence i).«seal».val ≠ j) (x : Slot)
    (ax : Avoids x j) (o : Obligation) (g : Ground) :
    kindFitsP s ⟨t, σ⟩ a x o g = kindFitsP s' ⟨t', σ⟩ a x o g := by
  cases g <;> cases x <;> simp only [kindFitsP]
  · rename_i e
    have ev' : ∀ i < 4, i < e.evidence_used.val → (cell e.evidence i).«seal».val ≠ j := by
      simp only [Avoids] at ax; exact ax.1
    cases o with
    | Completeness c => cases c <;> simp [concordant_congr hs e ev']
    | _ => simp [backs_congr hs e ev']
  · rw [anchored_congr hs hw na a ev]

theorem found_at_congr {s s' : Store} {t t' σ : Table} {j : Nat} (hs : AgreeS s s' j)
    (hw : Agree t t' j) (na : ∀ k < 64, Avoids (cell s'.slots k) j) (a : StandingRecord)
    (ev : ∀ i < 4, i < a.evidence_used.val → (cell a.evidence i).«seal».val ≠ j) (w : Witness)
    (i : Nat) (o : Obligation) (g : Ground) (n : i < a.witnesses_used.val → w.«seal».val ≠ j) :
    foundAtP s ⟨t, σ⟩ a w i o g = foundAtP s' ⟨t', σ⟩ a w i o g := by
  unfold foundAtP
  cases e : witnessAtP w a.witnesses_used i o g
  · rfl
  · have l : i < a.witnesses_used.val := by
      simp only [witnessAtP, Bool.and_eq_true, decide_eq_true_eq] at e; exact e.1.1.1
    by_cases b : w.«seal».val < 64
    · simp only
      rw [hs _ b (n l), hw _ b (n l), kind_fits_congr hs hw na a ev _ (na _ b)]
    · simp [b]

theorem held_in_congr {s s' : Store} {t t' σ : Table} {j : Nat} (hs : AgreeS s s' j)
    (hw : Agree t t' j) (na : ∀ k < 64, Avoids (cell s'.slots k) j) (a : StandingRecord)
    (ev : ∀ i < 4, i < a.evidence_used.val → (cell a.evidence i).«seal».val ≠ j)
    (wi : ∀ i < 6, i < a.witnesses_used.val → (cell a.witnesses i).«seal».val ≠ j) :
    heldInP s ⟨t, σ⟩ a = heldInP s' ⟨t', σ⟩ a := by
  have f : ∀ o g, foundP s ⟨t, σ⟩ a o g = foundP s' ⟨t', σ⟩ a o g := by
    intro o g
    simp only [foundP]
    rw [found_at_congr hs hw na a ev _ _ _ _ (wi 0 (by omega)),
      found_at_congr hs hw na a ev _ _ _ _ (wi 1 (by omega)),
      found_at_congr hs hw na a ev _ _ _ _ (wi 2 (by omega)),
      found_at_congr hs hw na a ev _ _ _ _ (wi 3 (by omega)),
      found_at_congr hs hw na a ev _ _ _ _ (wi 4 (by omega)),
      found_at_congr hs hw na a ev _ _ _ _ (wi 5 (by omega))]
  funext o
  unfold heldInP
  split <;> simp only [f]

theorem continued_congr {t t' : Table} {j : Nat} (hw : Agree t t' j) (c : Option U8)
    (n : ∀ x, c = some x → x.val ≠ j) : continuedP t c = continuedP t' c := by
  cases c with
  | none => rfl
  | some x => exact ready_congr hw x (n x rfl)

theorem viewed_congr {t t' σ : Table} {j : Nat} (hw : Agree t t' j) (a : StandingRecord)
    (ev : ∀ i < 4, i < a.evidence_used.val → (cell a.evidence i).«seal».val ≠ j)
    (wi : ∀ i < 6, i < a.witnesses_used.val → (cell a.witnesses i).«seal».val ≠ j)
    (su : ∀ i < 2, i < a.supersedes_used.val → (cell a.supersedes i).val ≠ j)
    (cn : ∀ c, a.continuation = some c → c.val ≠ j) :
    viewedP ⟨t, σ⟩ a = viewedP ⟨t', σ⟩ a := by
  simp only [viewedP]
  rw [cites_congr hw _ _ _ (off su 0 (by omega)), cites_congr hw _ _ _ (off su 1 (by omega)),
    continued_congr hw _ cn]
  rw [cites_congr hw _ _ _ (off ev 0 (by omega)), cites_congr hw _ _ _ (off ev 1 (by omega)),
    cites_congr hw _ _ _ (off ev 2 (by omega)), cites_congr hw _ _ _ (off ev 3 (by omega)),
    grounds_congr hw _ _ _ (off wi 0 (by omega)), grounds_congr hw _ _ _ (off wi 1 (by omega)),
    grounds_congr hw _ _ _ (off wi 2 (by omega)), grounds_congr hw _ _ _ (off wi 3 (by omega)),
    grounds_congr hw _ _ _ (off wi 4 (by omega)), grounds_congr hw _ _ _ (off wi 5 (by omega))]

theorem supported_congr {s s' : Store} {t t' σ : Table} {j : Nat} (hs : AgreeS s s' j)
    (hw : Agree t t' j) (na : ∀ k < 64, Avoids (cell s'.slots k) j) (a : StandingRecord)
    (ev : ∀ i < 4, i < a.evidence_used.val → (cell a.evidence i).«seal».val ≠ j) :
    supportedP s ⟨t, σ⟩ a = supportedP s' ⟨t', σ⟩ a := by
  simp only [supportedP]
  rw [support_at_congr hs hw na a _ _ (ev 0 (by omega)),
    support_at_congr hs hw na a _ _ (ev 1 (by omega)),
    support_at_congr hs hw na a _ _ (ev 2 (by omega)),
    support_at_congr hs hw na a _ _ (ev 3 (by omega))]

theorem contrasted_congr {s s' : Store} {t t' σ : Table} {jj : Nat} (hs : AgreeS s s' jj)
    (hw : Agree t t' jj) (na : ∀ k < 64, Avoids (cell s'.slots k) jj) (a : StandingRecord)
    (ev : ∀ i < 4, i < a.evidence_used.val → (cell a.evidence i).«seal».val ≠ jj)
    (wi : ∀ i < 6, i < a.witnesses_used.val → (cell a.witnesses i).«seal».val ≠ jj) :
    contrastedP s ⟨t, σ⟩ a = contrastedP s' ⟨t', σ⟩ a := by
  have st : ∀ i < 6, steadyP s ⟨t, σ⟩ a (cell a.witnesses i) i =
      steadyP s' ⟨t', σ⟩ a (cell a.witnesses i) i := by
    intro i hi
    unfold steadyP
    rw [found_at_congr hs hw na a ev _ _ _ _ (wi i hi),
      found_at_congr hs hw na a ev _ _ _ _ (wi i hi)]
  have off_used : ∀ i (w : Witness), ¬ i < a.witnesses_used.val →
      steadyP s' ⟨t', σ⟩ a w i = false := by
    intro i w n
    simp [steadyP, foundAtP, witnessAtP, n]
  have pr : ∀ i < 6, ∀ j < 6,
      pairP s ⟨t, σ⟩ a (cell a.witnesses i) i (cell a.witnesses j) j =
        pairP s' ⟨t', σ⟩ a (cell a.witnesses i) i (cell a.witnesses j) j := by
    intro i hi j hj
    unfold pairP
    rw [st i hi, st j hj]
    by_cases ui : i < a.witnesses_used.val
    · by_cases uj : j < a.witnesses_used.val
      · have ni := wi i hi ui
        have nj := wi j hj uj
        unfold apartP
        by_cases b1 : (cell a.witnesses i).«seal».val < 64 <;>
          by_cases b2 : (cell a.witnesses j).«seal».val < 64
        · rw [hs _ b1 ni, hs _ b2 nj]
          cases h1 : cell s'.slots (cell a.witnesses i).«seal».val <;>
            cases h2 : cell s'.slots (cell a.witnesses j).«seal».val <;> simp only
          rename_i e f
          rw [separate_congr hs e f (evidence_avoids na b1 h1) (evidence_avoids na b2 h2)]
        all_goals simp [b1, b2]
      · simp [off_used j _ uj]
    · simp [off_used i _ ui]
  unfold contrastedP
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, hj, lt, h⟩
    exact ⟨i, hi, j, hj, lt, (pr i hi j hj) ▸ h⟩
  · rintro ⟨i, hi, j, hj, lt, h⟩
    exact ⟨i, hi, j, hj, lt, (pr i hi j hj).symm ▸ h⟩

/-- P5, irrelevant append: inserting an account that no record's evidence,
    predecessor, witness or continuation names leaves the licensing rule
    unchanged at every other seal; this holds for the view-restricted
    closure as for the live one. -/
theorem eligible_irrelevant_append (s : Store) (σ : Table) (x : U8) (p : PolicyRequirements)
    (c : Account) (hx : x.val ≠ c.«seal».val)
    (unnamed : ∀ k < 64, Avoids (cell s.slots k) c.«seal».val) :
    eligible (insertP s (.Account c)) σ x p = eligible s σ x p := by
  rw [eligible_eq, eligible_eq]
  congr 1
  unfold eligibleP eligibleAt
  by_cases l : x.val < 64
  · have hs := insert_agree s c
    rw [hs _ l hx]
    cases e : cell s.slots x.val with
    | Standing a =>
      have av := unnamed _ l
      rw [e] at av
      have av' := av
      obtain ⟨ev, su, wi, cn⟩ := av
      have hr := restrict_agree hs a.view
      have na := restrict_avoids unnamed a.view
      have hc := closure_agree_of hr na
      dsimp only
      unfold licensedP
      have adm := admissible_congr hc hr (.Standing a) x.val av'
      simp only [admissibleP] at adm
      rw [adm, viewed_congr hc a ev wi su cn, supported_congr hr hc na a ev,
        contrasted_congr hr hc na a ev wi]
      simp only [meetsInP, held_in_congr hr hc na a ev wi]
    | _ => rfl
  · simp [l]

/-- P7, a temporal continuation retires nothing: a valid record continuing `x`
    covers another interval, so it lies outside every stream holding `x` and is
    never `x`'s successor there, whatever it names. -/
theorem continuation_retires_nothing (s : Store) (σ : Table) (q : StandingStream) (k : Nat)
    (hk : k < 64) (b : StandingRecord) (hb : cell s.slots k = .Standing b) (x : U8)
    (hc : b.continuation = some x) (a : StandingRecord) (ha : cell s.slots x.val = .Standing a)
    (hq : inStandingP a q = true) : standingSuccessorP s (closureT s) σ x.val q k = false := by
  cases v : cell (closureT s) k
  · simp [standingSuccessorP, v]
  · have adm0 : cell (closureT s) k = admissibleP s (cell s.slots k) k (closureT s) :=
      valid_at s (closure_eq s) k hk
    have adm : admissibleP s (.Standing b) k (closureT s) = true := by
      rw [← hb, ← adm0]; exact v
    simp only [admissibleP, standingAdmissibleP, Bool.and_eq_true] at adm
    have co := adm.2
    unfold continuesP at co
    rw [hc] at co
    dsimp only at co
    rw [ha] at co
    simp only [Bool.and_eq_true, decide_eq_true_eq] at co
    have differ := precedes_ne co.2.2
    simp only [inStandingP, Bool.and_eq_true, decide_eq_true_eq] at hq
    have out : inStandingP b q = false := by
      simp only [inStandingP, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inr (fun e => differ (by rw [hq.2, ← e]))
    simp [standingSuccessorP, hb, out]

/-! ## No stipulation, one mint -/

/-- The evidence sum has exactly four constructors, the standing assessment
    the fourth (RQ22 §10.1); none carries an experimenter's stipulation
    (§12). -/
theorem no_stipulation_constructor (x : Slot) :
    x = .Empty ∨ (∃ a, x = .Account a) ∨ (∃ a, x = .Assessment a) ∨
      (∃ a, x = .Standing a) := by
  cases x with
  | Empty => exact Or.inl rfl
  | Account a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | Assessment a => exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  | Standing a => exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))

/-- A claimed basis is perception, report, interpretation or unspecified;
    an evidence role is a declaration made or defeasible support. -/
theorem closed_bases (b : Basis) (r : Role) :
    (b = .Perceived ∨ b = .Received ∨ b = .Interpreted ∨ b = .Unspecified) ∧
      (r = .DeclarationMade ∨ r = .DefeasibleSupport) := by
  constructor
  · cases b <;> simp
  · cases r <;> simp

def examineP (a : Assessment) (w : mint.KeyWitness) : Option mint.Signed :=
  if w.verified ∧ w.key = a.assessor then some a else none

def markP (σ : Table) (x : mint.Signed) : Table :=
  if 64 ≤ x.«seal».val then σ else tab (fun k => if k = x.«seal».val then true else cell σ k)

/-- Minted from a list of examinations, starting unsigned. -/
def minted (l : List (Assessment × mint.KeyWitness)) : Table :=
  l.foldl (fun σ e => match examineP e.1 e.2 with
    | some x => markP σ x
    | none => σ) emptyTable

/-- What the extraction gives: `mint.Signed` is a reducible alias of
    `Assessment` (Lean has no privacy), `examine` returns the very assessment
    exactly when the witness is verified for its assessor, `mark` sets that
    seal's bit alone, and `unsigned` is empty. Rust's private field is what
    makes `examine` the only constructor site; Lean cannot state it. -/
theorem examine_only_mint (a : Assessment) (w : mint.KeyWitness) (σ : Table) (x : mint.Signed) :
    mint.examine a w = ok (examineP a w) ∧ mint.mark σ x = ok (markP σ x) ∧
      mint.unsigned = ok emptyTable ∧ mint.assessment x = ok x := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold mint.examine examineP
    by_cases v : w.verified <;> by_cases k : w.key = a.assessor <;> simp [v, k]
  · unfold mint.mark markP
    by_cases h : 64 ≤ x.«seal».val
    · simp [ge_64 _ h, h]
    · have hl : x.«seal».val < 64 := by omega
      simp only [not_ge_64 x.«seal» hl, if_false, h, lift, bind_tc_ok,
        update_cast _ x.«seal» _ hl]
  · unfold mint.unsigned; rw [repeat_false]

/-- Every signed bit arises from a verified examination of an assessment
    carrying that seal. -/
theorem minted_bits (l : List (Assessment × mint.KeyWitness)) (k : Nat) (hk : k < 64) :
    cell (minted l) k = true ↔
      ∃ e ∈ l, e.2.verified = true ∧ e.2.key = e.1.assessor ∧ e.1.«seal».val = k := by
  unfold minted
  suffices ∀ σ, cell (l.foldl (fun σ e => match examineP e.1 e.2 with
      | some x => markP σ x
      | none => σ) σ) k = true ↔
      cell σ k = true ∨ ∃ e ∈ l, e.2.verified = true ∧ e.2.key = e.1.assessor ∧
        e.1.«seal».val = k by
    rw [this]; simp [emptyTable, cell_tab _ hk]
  induction l with
  | nil => intro σ; simp
  | cons e es ih =>
    intro σ
    rw [List.foldl_cons, ih]
    unfold examineP
    by_cases g : e.2.verified = true ∧ e.2.key = e.1.assessor
    · simp only [g, and_self, if_true, markP]
      by_cases big : 64 ≤ e.1.«seal».val
      · simp only [big, if_true]
        constructor
        · rintro (c | ⟨f, m, r⟩)
          · exact Or.inl c
          · exact Or.inr ⟨f, List.mem_cons_of_mem _ m, r⟩
        · rintro (c | ⟨f, m, r⟩)
          · exact Or.inl c
          · rcases List.mem_cons.mp m with rfl | m
            · omega
            · exact Or.inr ⟨f, m, r⟩
      · simp only [big, if_false, cell_tab _ hk]
        by_cases e' : k = e.1.«seal».val
        · simp only [e', if_true, true_or, true_iff]
          exact Or.inr ⟨e, List.mem_cons_self, g.1, g.2, rfl⟩
        · simp only [e', if_false]
          constructor
          · rintro (c | ⟨f, m, r⟩)
            · exact Or.inl c
            · exact Or.inr ⟨f, List.mem_cons_of_mem _ m, r⟩
          · rintro (c | ⟨f, m, r⟩)
            · exact Or.inl c
            · rcases List.mem_cons.mp m with rfl | m
              · exact absurd r.2.2.symm e'
              · exact Or.inr ⟨f, m, r⟩
    · simp only [g, if_false]
      constructor
      · rintro (c | ⟨f, m, r⟩)
        · exact Or.inl c
        · exact Or.inr ⟨f, List.mem_cons_of_mem _ m, r⟩
      · rintro (c | ⟨f, m, r⟩)
        · exact Or.inl c
        · rcases List.mem_cons.mp m with rfl | m
          · exact absurd ⟨r.1, r.2.1⟩ g
          · exact Or.inr ⟨f, m, r⟩

def markSP (σ : Table) (x : mint.SignedStanding) : Table :=
  if 64 ≤ x.«seal».val then σ else tab (fun k => if k = x.«seal».val then true else cell σ k)

/-- The standing mint is the same door: `examine_standing` returns the very
    record exactly when the witness is verified for its assessor and its
    commitment is the record's committed view (RQ25 §4.3), and `mark_standing`
    sets that seal's bit alone. -/
theorem examine_standing_only_mint (a : StandingRecord) (w : mint.KeyWitness) (σ : Table)
    (x : mint.SignedStanding) :
    mint.examine_standing a w =
        ok (if w.verified ∧ w.key = a.assessor ∧ w.commitment = a.view then some a else none) ∧
      mint.mark_standing σ x = ok (markSP σ x) ∧ mint.standing x = ok x := by
  refine ⟨?_, ?_, rfl⟩
  · unfold mint.examine_standing
    by_cases v : w.verified <;> by_cases k : w.key = a.assessor <;>
      simp [v, k, commit, same_table_eq] <;> split <;> rfl
  · unfold mint.mark_standing markSP
    by_cases h : 64 ≤ x.«seal».val
    · simp [ge_64 _ h, h]
    · have hl : x.«seal».val < 64 := by omega
      simp only [not_ge_64 x.«seal» hl, if_false, h, lift, bind_tc_ok,
        update_cast _ x.«seal» _ hl]

/-! ### Legitimacy, locality to the view, and the verifier (RQ25 P3, P5, §6.3) -/

/-- P5, the defect table is decidable and legitimacy is exactly the absence of
    every one of its eight defects. -/
theorem legitimate_iff (s : Store) (τ : Stamps) (a : StandingRecord) :
    legitimateP s τ a ↔ ∀ d < 8, cell (defectsP s τ a) d = false := by
  unfold legitimateP clearP
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ d hd
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
      h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩

/-- Two stores agree on a view. -/
def AgreeOn (v : Table) (s s' : Store) : Prop :=
  ∀ k < 64, cell v k = true → cell s.slots k = cell s'.slots k

/-- Two tables agree on a view. -/
def AgreeOnT {α : Type} [Inhabited α] (v : Table) (t t' : Array α 64#usize) : Prop :=
  ∀ k < 64, cell v k = true → cell t k = cell t' k

theorem restrict_on {v : Table} {s s' : Store} (h : AgreeOn v s s') :
    restrictP s v = restrictP s' v := by
  unfold restrictP
  congr 1
  apply tab_ext; intro k hk
  by_cases e : cell v k = true
  · simp [e, h k hk e]
  · simp [e]

theorem mask_on {v σ σ' : Table} (h : AgreeOnT v σ σ') : maskP σ v = maskP σ' v := by
  unfold maskP
  apply tab_ext; intro k hk
  by_cases e : cell v k = true
  · simp [e, h k hk e]
  · simp [e]

theorem anyFrom_congr {p q : Nat → Bool} (h : ∀ k < 64, p k = q k) (i : Nat) :
    anyFrom i p = anyFrom i q := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyFrom_true]
  constructor
  · rintro ⟨k, l, u, e⟩; exact ⟨k, l, u, (h k u) ▸ e⟩
  · rintro ⟨k, l, u, e⟩; exact ⟨k, l, u, (h k u).symm ▸ e⟩

theorem eligibleP_view_local {s s' : Store} {σ σ' : Table} {x : Nat} (p : PolicyRequirements)
    {a : StandingRecord} (hx : cell s.slots x = .Standing a) (hx' : cell s'.slots x = .Standing a)
    (hs : AgreeOn a.view s s') (hσ : AgreeOnT a.view σ σ') (hsig : signedP σ x = signedP σ' x) :
    eligibleP s σ x p = eligibleP s' σ' x p := by
  unfold eligibleP eligibleAt
  rw [hx, hx', hsig]
  dsimp only
  rw [restrict_on hs, mask_on hσ]

/-- P3, eligibility is local to the view (RQ25 §6.3): two stores that agree on
    the view, both holding the same standing record at the queried seal, and
    two signed tables that agree on the view and at that seal give the same
    licence. This generalizes the `_congr` lemmas from agreement off one seal
    to agreement on the view: nothing outside the view is read. -/
theorem eligible_view_local (s s' : Store) (σ σ' : Table) (x : U8) (p : PolicyRequirements)
    (a : StandingRecord) (hx : cell s.slots x.val = .Standing a)
    (hx' : cell s'.slots x.val = .Standing a) (hs : AgreeOn a.view s s')
    (hσ : AgreeOnT a.view σ σ') (hsig : signedP σ x.val = signedP σ' x.val) :
    eligible s σ x p = eligible s' σ' x p := by
  rw [eligible_eq, eligible_eq, eligibleP_view_local p hx hx' hs hσ hsig]

theorem late_on {h : Store} {τ τ' : Stamps} (a : StandingRecord) (hτ : AgreeOnT a.view τ τ')
    (own : cell τ a.«seal».val = cell τ' a.«seal».val) : lateP h τ a = lateP h τ' a := by
  unfold lateP
  rw [own, anyFrom_congr (q := lateAtP h τ' a.view (cell τ' a.«seal».val)) (fun k hk => by
    unfold lateAtP
    by_cases e : cell a.view k = true
    · rw [hτ k hk e]
    · simp [e])]

/-- The defect table is local to the view as well: it reads the store
    restricted to the view, the stamps of viewed seals, and the assessment's
    own stamp only. -/
theorem defects_view_local {s s' : Store} {τ τ' : Stamps} (a : StandingRecord)
    (hs : AgreeOn a.view s s') (hτ : AgreeOnT a.view τ τ')
    (own : cell τ a.«seal».val = cell τ' a.«seal».val) :
    defectsP s τ a = defectsP s' τ' a := by
  unfold defectsP
  rw [restrict_on hs, late_on a hτ own]

theorem authenticated_on {s s' : Store} {σ σ' : Table} (a : StandingRecord)
    (hs : AgreeOn a.view s s') (hσ : AgreeOnT a.view σ σ') :
    authenticatedP s σ a = authenticatedP s' σ' a := by
  unfold authenticatedP
  rw [restrict_on hs, anyFrom_congr (q := unsignedAtP (restrictP s' a.view) σ' a.view)
    (fun k hk => by
      unfold unsignedAtP
      by_cases e : cell a.view k = true
      · simp only [e, Bool.true_and, signedP, hσ k hk e]
      · simp [e])]

/-- P3, the verifier's answer is the issuer's (RQ25 §6.3): a verifier holding
    a store, a signed table and stamps that agree with the issuer's on the
    record's view, the same record at the queried seal, and the same
    signature bit and stamp there, returns the issuer's verdict for every
    commitment. -/
theorem verify_eq_issuer (s s' : Store) (τ τ' : Stamps) (σ σ' : Table) (x : U8) (c : Table)
    (p : PolicyRequirements) (a : StandingRecord) (hx : cell s.slots x.val = .Standing a)
    (hx' : cell s'.slots x.val = .Standing a) (hs : AgreeOn a.view s s')
    (hσ : AgreeOnT a.view σ σ') (hτ : AgreeOnT a.view τ τ')
    (hsig : signedP σ x.val = signedP σ' x.val)
    (own : cell τ a.«seal».val = cell τ' a.«seal».val) :
    verify s τ σ x c p = verify s' τ' σ' x c p := by
  rw [verify_eq, verify_eq]
  unfold verifyP
  rw [eligibleP_view_local p hx hx' hs hσ hsig, hx, hx']
  dsimp only
  rw [defects_view_local a hs hτ own, authenticated_on a hs hσ]

/-- The verifier is the stated fold: the commitment is the record's view,
    every defect is absent, every viewed body is signed, and the record is
    licensed. -/
theorem verify_true (s : Store) (τ : Stamps) (σ : Table) (x : U8) (c : Table)
    (p : PolicyRequirements) :
    verify s τ σ x c p = ok true ↔ ∃ a, cell s.slots x.val = .Standing a ∧ commit a.view = ok c ∧
      legitimateP s τ a ∧ authenticatedP s σ a = true ∧ eligible s σ x p = ok true := by
  rw [verify_eq, Result.ok.injEq]
  unfold verifyP legitimateP
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hx, m⟩ := h
    split at m
    · rename_i a e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at m
      exact ⟨a, e, by rw [commit_eq, m.1.1.1], m.1.1.2, m.1.2, by rw [eligible_eq, m.2]⟩
    · cases m
  · rintro ⟨a, e, hc, hl, ha, he⟩
    rw [commit_eq, Result.ok.injEq] at hc
    rw [eligible_eq, Result.ok.injEq] at he
    have hx : x.val < 64 := by
      rcases Nat.lt_or_ge x.val 64 with l | l
      · exact l
      · unfold eligibleP eligibleAt at he; simp [Nat.not_lt.mpr l] at he
    simp [hx, e, hc, hl, ha, he]

/-- Every record kind appended outside the view, at a seal other than the
    queried one, leaves the licence unchanged (RQ25 P3, generalizing
    `eligible_irrelevant_append`). -/
theorem eligible_append_outside_view (s : Store) (σ : Table) (x : U8) (p : PolicyRequirements)
    (y : Slot) (a : StandingRecord) (hx : cell s.slots x.val = .Standing a)
    (out : ∀ k, sealP y = some k → k.val ≠ x.val ∧ (k.val < 64 → cell a.view k.val = false)) :
    eligible (insertP s y) σ x p = eligible s σ x p := by
  have hl : x.val < 64 := by
    by_contra l
    have : cell s.slots x.val = default := by
      simp only [cell]; rw [List.getD_eq_default]; rw [len64]; omega
    rw [hx] at this; cases this
  have same : ∀ k < 64, (∀ j, sealP y = some j → j.val ≠ k) →
      cell (insertP s y).slots k = cell s.slots k := by
    intro k hk n
    rw [insert_cell _ _ _ hk]
    cases e : sealP y with
    | none => rfl
    | some j => simp only; rw [if_neg (n j e)]
  have hx' : cell (insertP s y).slots x.val = .Standing a := by
    rw [same _ hl (fun j e => (out j e).1), hx]
  apply eligible_view_local _ _ _ _ _ _ a hx' hx _ (fun _ _ _ => rfl) rfl
  intro k hk v
  apply same k hk
  intro j e eq
  subst eq
  rw [(out j e).2 hk] at v
  cases v

/-- Stamps are total when they are injective on the present seals. -/
def StampsTotal (s : Store) (τ : Stamps) : Prop :=
  ∀ i < 64, ∀ j < 64, presentP (cell s.slots i) = true → presentP (cell s.slots j) = true →
    cell τ i = cell τ j → i = j

/-- The stamps are a profile, never an order of the record: without the
    profile bit the defect table reads no stamp, and the standing heads take
    no stamp table at all, so two stamp assignments, total or not, give one
    table and one head set (P-13's tie rule as a theorem). -/
theorem stamps_profile_only (s : Store) (τ τ' : Stamps) (a : StandingRecord)
    (h : a.stamp_profile = false) (σ : Table) (q : StandingStream) :
    defectsP s τ a = defectsP s τ' a ∧
      standing_heads s σ q = ok (tab (standingHeadP s (closureT s) σ q)) := by
  refine ⟨?_, standing_heads_of_store s σ q⟩
  unfold defectsP lateP
  rw [h]
  rfl

/-- The signature authenticates the view (RQ25 §4.3, collision resistance a
    named hypothesis, the commitment the identity here): `examine_standing`
    mints only under a witness whose commitment is the record's committed
    view. -/
theorem examine_standing_binds (a : StandingRecord) (w : mint.KeyWitness)
    (x : mint.SignedStanding) (h : mint.examine_standing a w = ok (some x)) :
    x = a ∧ w.verified = true ∧ w.key = a.assessor ∧ commit a.view = ok w.commitment := by
  rw [(examine_standing_only_mint a w emptyTable x).1, Result.ok.injEq] at h
  split at h
  · rename_i c
    obtain ⟨v, k, m⟩ := c
    cases h
    exact ⟨rfl, v, k, by rw [commit_eq, m]⟩
  · cases h

/-! ## The report's examples, evaluated by the kernel

`iterE` stops at the first fixed point, so the kernel evaluates the closure
in a few rounds; `iterE_iter` and `heads_of_store` transfer each result to
the extracted functions. -/

def issueQ : Issue := ⟨9#u8, .Appetite, .Between 1#u8 4#u8⟩
def issueO : Issue := ⟨9#u8, .Guidance, .Between 1#u8 4#u8⟩
def strict : Reading := ⟨.Strict, .Minimal⟩
def residue : Reading := ⟨.Residue, .Minimal⟩
def streamQ : Stream := ⟨1#u8, issueQ, 5#u8, strict⟩

def record (sl assessor : U8) (issue : Issue) (s0 s1 used : U8) : Assessment :=
  { «seal» := sl, assessor := assessor, context := 3#u8, policy := 5#u8, reading := strict,
    issue := issue,
    stated := .Unspecified, conclusion := .Supported .AppetiteContrary,
    evidence := ⟨List.replicate 4 ⟨0#u8, .DeclarationMade⟩, by simp⟩, evidence_used := 0#u8,
    premises := ⟨List.replicate 4 ⟨.Trust, true⟩, by simp⟩, premises_used := 0#u8,
    considerations := ⟨List.replicate 4 (.Support 0#u8), by simp⟩, considerations_used := 0#u8,
    supersedes := ⟨[s0, s1], by simp⟩, supersedes_used := used }

def ra : Assessment := record 0#u8 1#u8 issueQ 0#u8 0#u8 0#u8
def rb : Assessment := record 1#u8 1#u8 issueQ 0#u8 0#u8 1#u8
def rc : Assessment := record 2#u8 1#u8 issueQ 0#u8 0#u8 1#u8
def rd : Assessment := record 3#u8 1#u8 issueQ 1#u8 2#u8 2#u8
def rdb : Assessment := record 3#u8 1#u8 issueQ 1#u8 0#u8 1#u8
def rival : Assessment := record 1#u8 2#u8 issueQ 0#u8 0#u8 1#u8
def elsewhere : Assessment := record 2#u8 1#u8 issueO 0#u8 0#u8 1#u8
def own : Assessment := record 0#u8 1#u8 issueQ 0#u8 0#u8 1#u8
def ru : Assessment := record 0#u8 1#u8 issueQ 1#u8 0#u8 1#u8
def rv : Assessment := record 1#u8 1#u8 issueQ 0#u8 0#u8 1#u8

def verified (a : Assessment) : Assessment × mint.KeyWitness :=
  (a, ⟨a.assessor, true, tab (fun _ => false)⟩)
def build (l : List Assessment) : Store := (l.map Slot.Assessment).foldl insertP emptyStore
def members (t : Table) : List Nat := (List.range 64).filter (fun k => cell t k)
def headsE (s : Store) (σ : Table) (q : Stream) : List Nat :=
  members (tab (headP s (iterE s emptyTable 64) σ q))

theorem heads_transfer (s : Store) (σ : Table) (q : Stream) {h : Table}
    (hh : heads s σ q = ok h) : members h = headsE s σ q := by
  rw [heads_of_store, Result.ok.injEq] at hh
  subst hh
  rw [headsE, closureT, ← iterE_iter]

theorem closure_transfer (s : Store) {t : Table} (ht : closure s = ok t) :
    members t = members (iterE s emptyTable 64) := by
  rw [closure_eq, Result.ok.injEq, ← iterE_iter] at ht
  rw [ht]

/-- `{a, b, c}` with `b` and `c` superseding `a` has heads `{b, c}`; a `d`
    superseding both leaves `{d}`; a `d` superseding only `b` leaves
    `{c, d}`. -/
theorem report_heads :
    headsE (build [ra, rb, rc]) (minted [verified ra, verified rb, verified rc]) streamQ = [1, 2] ∧
    headsE (build [ra, rb, rc, rd])
      (minted [verified ra, verified rb, verified rc, verified rd]) streamQ = [3] ∧
    headsE (build [ra, rb, rc, rdb])
      (minted [verified ra, verified rb, verified rc, verified rdb]) streamQ = [2, 3] ∧
    headsE (build [ra]) (minted [verified ra]) streamQ = [0] ∧
    headsE (build [ra, rb]) (minted [verified ra, verified rb]) streamQ = [1] := by
  decide +kernel

/-- An unsigned successor and another stream's successors retire nothing. -/
theorem report_retire_nothing :
    headsE (build [ra, rb]) (minted [verified ra]) streamQ = [0] ∧
    headsE (build [ra, rival, elsewhere])
      (minted [verified ra, verified rival, verified elsewhere]) streamQ = [0] ∧
    headsE (build [ra, rival, elsewhere])
      (minted [verified ra, verified rival, verified elsewhere]) ⟨2#u8, issueQ, 5#u8, strict⟩ = [1] := by
  decide +kernel

/-- `b` before `a` is pending, then valid; a self-reference and a two-cycle
    never enter the closure. -/
theorem report_closure :
    members (iterE (build [rb]) emptyTable 64) = [] ∧
    members (iterE (build [rb, ra]) emptyTable 64) = [0, 1] ∧
    members (iterE (build [own]) emptyTable 64) = [] ∧
    members (iterE (build [ru, rv]) emptyTable 64) = [] := by
  decide +kernel

theorem report_heads_extracted {h : Table}
    (hh : heads (build [ra, rb, rc]) (minted [verified ra, verified rb, verified rc]) streamQ =
      ok h) : members h = [1, 2] := by
  rw [heads_transfer _ _ _ hh]; exact report_heads.1

theorem report_pending_extracted {t t' : Table} (ht : closure (build [rb]) = ok t)
    (ht' : closure (build [rb, ra]) = ok t') : members t = [] ∧ members t' = [0, 1] := by
  rw [closure_transfer _ ht, closure_transfer _ ht']
  exact ⟨report_closure.1, report_closure.2.1⟩

def supersededE (s : Store) (σ : Table) (sl : Nat) (q : Stream) : Bool :=
  retirableP s (iterE s emptyTable 64) σ sl q && retiresP s (iterE s emptyTable 64) σ sl q

theorem superseded_transfer (s : Store) (σ : Table) (x : U8) (q : Stream) {b : Bool}
    (hs : superseded s σ x q = ok b) : b = supersededE s σ x.val q := by
  rw [superseded_eq, Result.ok.injEq] at hs
  rw [← hs, supersededE, closureT, ← iterE_iter]

def foreignA : Assessment := record 0#u8 1#u8 issueO 0#u8 0#u8 0#u8
def acct0 : Account :=
  ⟨0#u8, 3#u8, .Key 7#u8, 9#u8, .AppetiteContrary, .At 2#u8, .At 6#u8, .Perceived, false⟩
def withPremises (n : U8) : Assessment := { rb with premises_used := n }
def withConsiderations (n : U8) : Assessment := { rb with considerations_used := n }

/-- A successor naming a foreign record, an account, or an unsigned record
    retires nothing; a signed same-stream successor of a signed record does. -/
theorem report_foreign_target :
    supersededE (build [foreignA, rb]) (minted [verified foreignA, verified rb]) 0 streamQ = false ∧
    supersededE (build [foreignA, rb]) (minted [verified foreignA, verified rb]) 0
      ⟨1#u8, issueO, 5#u8, strict⟩ = false ∧
    headsE (build [foreignA, rb]) (minted [verified foreignA, verified rb])
      ⟨1#u8, issueO, 5#u8, strict⟩ = [0] ∧
    supersededE ((([Slot.Account acct0, .Assessment rb]).foldl insertP emptyStore))
      (minted [verified rb]) 0 streamQ = false ∧
    supersededE (build [ra, rb]) (minted [verified rb]) 0 streamQ = false ∧
    supersededE (build [ra, rb]) (minted [verified ra, verified rb]) 0 streamQ = true := by
  decide +kernel

/-- Five premises or considerations, or 255, are rejected, never truncated. -/
theorem report_malformed_counts :
    members (iterE (build [ra, withPremises 4#u8]) emptyTable 64) = [0, 1] ∧
    members (iterE (build [ra, withPremises 5#u8]) emptyTable 64) = [0] ∧
    members (iterE (build [ra, withPremises 255#u8]) emptyTable 64) = [0] ∧
    members (iterE (build [ra, withConsiderations 4#u8]) emptyTable 64) = [0, 1] ∧
    members (iterE (build [ra, withConsiderations 5#u8]) emptyTable 64) = [0] ∧
    members (iterE (build [ra, withConsiderations 255#u8]) emptyTable 64) = [0] ∧
    headsE (build [ra, withPremises 5#u8])
      (minted [verified ra, verified (withPremises 5#u8)]) streamQ = [0] := by
  decide +kernel

def residueOf (a : Assessment) : Assessment := { a with reading := residue }
def streamR : Stream := ⟨1#u8, issueQ, 5#u8, residue⟩
def c1Strict : Assessment := ra
def c1Residue : Assessment := residueOf (record 1#u8 1#u8 issueQ 0#u8 0#u8 0#u8)
def residueSuccessor : Assessment := residueOf rb

/-- C1 completed (RQ20 §11): one issue, one assessor, one policy, two
    readings. Each is the only head of its own stream, neither is superseded
    in either stream, and a residue successor naming the strict record
    retires nothing. -/
theorem reading_in_identity :
    headsE (build [c1Strict, c1Residue]) (minted [verified c1Strict, verified c1Residue])
      streamQ = [0] ∧
    headsE (build [c1Strict, c1Residue]) (minted [verified c1Strict, verified c1Residue])
      streamR = [1] ∧
    supersededE (build [c1Strict, c1Residue]) (minted [verified c1Strict, verified c1Residue])
      0 streamQ = false ∧
    supersededE (build [c1Strict, c1Residue]) (minted [verified c1Strict, verified c1Residue])
      1 streamR = false ∧
    supersededE (build [c1Strict, c1Residue]) (minted [verified c1Strict, verified c1Residue])
      0 streamR = false ∧
    supersededE (build [c1Strict, c1Residue]) (minted [verified c1Strict, verified c1Residue])
      1 streamQ = false ∧
    members (iterE (build [c1Strict, residueSuccessor]) emptyTable 64) = [0, 1] ∧
    supersededE (build [c1Strict, residueSuccessor])
      (minted [verified c1Strict, verified residueSuccessor]) 0 streamQ = false ∧
    headsE (build [c1Strict, residueSuccessor])
      (minted [verified c1Strict, verified residueSuccessor]) streamQ = [0] ∧
    headsE (build [c1Strict, residueSuccessor])
      (minted [verified c1Strict, verified residueSuccessor]) streamR = [1] := by
  decide +kernel

/-! ## RQ22's fixture, evaluated by the kernel

The twelve isolated cases under the strict and the developmental reading, the
positive sequence S2, its retrospective correction S4, and P6's two separation
witnesses. `eligible_transfer` and `standing_label_exact` carry each result to
the extracted functions. -/

def unusedW : Witness := ⟨.Coverage 3#u8, .Episode, 0#u8, false⟩
def wE (o : Obligation) (sl : U8) : Witness := ⟨o, .Episode, sl, true⟩
def gapW (o : Obligation) : Witness := ⟨o, .Episode, 0#u8, false⟩

def arr6 (l : List Witness) : Array Witness 6#usize :=
  ⟨(l ++ List.replicate 6 unusedW).take 6, by simp⟩
def arr4E (l : List U8) : Array EvidenceUse 4#usize :=
  ⟨(l.map (fun e => (⟨e, .DefeasibleSupport⟩ : EvidenceUse)) ++
    List.replicate 4 (⟨0#u8, .DeclarationMade⟩ : EvidenceUse)).take 4, by simp⟩
def arr4C (l : List Consideration) : Array Consideration 4#usize :=
  ⟨(l ++ List.replicate 4 (Consideration.Support 0#u8)).take 4, by simp⟩
def threePremises : Array Premise 4#usize :=
  ⟨[⟨.Trust, true⟩, ⟨.Interpretation, true⟩, ⟨.Bridge, true⟩, ⟨.Trust, true⟩], by simp⟩

def sIssue (aspect : Aspect) (interval : Time) : StandingIssue :=
  ⟨9#u8, aspect, 20#u8, 21#u8, interval⟩
def developmental : Reading := ⟨.Developmental, .Minimal⟩

def stand (sl : U8) (reading : Reading) (issue : StandingIssue) (c : Lifted) (ws : List Witness)
    (wu : U8) (ev : List U8) (eu : U8) : StandingRecord :=
  { «seal» := sl, assessor := 1#u8, policy := 5#u8, reading := reading, issue := issue,
    view := tab (fun _ => true), mode := .SelectedEvidence, stamp_profile := false, cutoff := .At 30#u8, stated := .At 31#u8, conclusion := .Lifted c,
    witnesses := arr6 ws, witnesses_used := wu, evidence := arr4E ev, evidence_used := eu,
    premises := threePremises, premises_used := 3#u8,
    considerations := arr4C [.Support 0#u8], considerations_used := 1#u8,
    supersedes := ⟨[0#u8, 0#u8], by simp⟩, supersedes_used := 0#u8, continuation := none }

def epi (sl acct : U8) (claim : Claim) (aspect : Aspect) (t0 : U8) : Assessment :=
  { «seal» := sl, assessor := 1#u8, context := 3#u8, policy := 5#u8, reading := strict,
    issue := ⟨9#u8, aspect, .At t0⟩, stated := .At t0, conclusion := .Supported claim,
    evidence := arr4E [acct], evidence_used := 1#u8, premises := threePremises,
    premises_used := 3#u8, considerations := arr4C [], considerations_used := 1#u8,
    supersedes := ⟨[0#u8, 0#u8], by simp⟩, supersedes_used := 0#u8 }

def acc (sl : U8) (claim : Claim) (t0 : U8) (src : Source) (endorsed : Bool) : Account :=
  ⟨sl, 3#u8, src, 9#u8, claim, .At t0, .At t0, .Perceived, endorsed⟩

/-- The fixture's policy: two coverage obligations, continuity and a temporal
    comparison; and the stricter one adding five completeness obligations. -/
def basePolicy : PolicyRequirements :=
  ⟨⟨[true, true, false, false], by simp⟩, ⟨[true, true], by simp⟩,
    ⟨List.replicate 6 false, by simp⟩, ⟨[false, false, false], by simp⟩⟩
def completePolicy : PolicyRequirements :=
  { basePolicy with completeness := ⟨[true, true, true, true, true, false], by simp⟩ }

def standingsOf (l : List Slot) : List StandingRecord :=
  l.filterMap (fun x => match x with | .Standing a => some a | _ => none)
def episodesOf (l : List Slot) : List Assessment :=
  l.filterMap (fun x => match x with | .Assessment a => some a | _ => none)
def signAll (l : List Slot) : Table :=
  (standingsOf l).foldl markSP (minted ((episodesOf l).map verified))
def storeOf (l : List Slot) : Store := l.foldl insertP emptyStore
def tableE (s : Store) : Table := iterE s emptyTable 64
def eligibleE (s : Store) (σ : Table) (sl : Nat) (p : PolicyRequirements) : Bool :=
  eligibleAt s tableE σ sl p
def streamOf (a : StandingRecord) : StandingStream := ⟨a.assessor, a.policy, a.reading, a.issue⟩
def standingHeadsE (s : Store) (σ : Table) (q : StandingStream) : List Nat :=
  members (tab (standingHeadP s (tableE s) σ q))

theorem eligible_transfer (s : Store) (σ : Table) (x : U8) (p : PolicyRequirements) :
    eligible s σ x p = ok (eligibleE s σ x.val p) := by
  rw [eligible_eq, eligibleP, eligibleE]
  have e : closureT = tableE := by funext r; rw [closureT, tableE, ← iterE_iter]
  rw [e]

theorem standing_heads_transfer (s : Store) (σ : Table) (q : StandingStream) {h : Table}
    (hh : standing_heads s σ q = ok h) : members h = standingHeadsE s σ q := by
  rw [standing_heads_of_store, Result.ok.injEq] at hh
  subst hh
  rw [standingHeadsE, tableE, closureT, ← iterE_iter]

/-- One isolated case: its account, its episode, and its standing record under
    the strict and the developmental reading, each with the changed-conditions
    gap and no stability witness. -/
def isolated (a e st dv k : U8) (claim : Claim) (aspect : Aspect) (l : Lifted) (src : Source)
    (en : Bool) : List Slot :=
  let ws := [wE (.Coverage 0#u8) e, gapW (.Coverage 1#u8), gapW (.Stability .Continuity),
    gapW (.Stability .TemporalComparison)]
  [.Account (acc a claim k src en), .Assessment (epi e a claim aspect k),
    .Standing (stand st strict (sIssue aspect (.At k)) l ws 4#u8 [e] 1#u8),
    .Standing (stand dv developmental (sIssue aspect (.At k)) l ws 4#u8 [e] 1#u8)]

def twelveSlots : List Slot :=
  isolated 0#u8 1#u8 2#u8 36#u8 0#u8 .AppetiteContrary .Appetite .AppetiteContrary
      (.Key 9#u8) true ++
    isolated 3#u8 4#u8 5#u8 37#u8 1#u8 .AppetiteConcordant .Appetite .AppetiteConcordant
      (.Key 9#u8) true ++
    isolated 6#u8 7#u8 8#u8 38#u8 2#u8 .AppetiteContrary .Appetite .AppetiteContrary
      (.Key 9#u8) true ++
    isolated 9#u8 10#u8 11#u8 39#u8 3#u8 .ReasonGuided .Guidance .ReasonGuided (.Key 9#u8) true ++
    isolated 12#u8 13#u8 14#u8 40#u8 4#u8 .ReasonGuided .Guidance .ReasonGuided
      (.Key 9#u8) true ++
    isolated 15#u8 16#u8 17#u8 41#u8 5#u8 .ReasonGuided .Guidance .ReasonGuided
      (.Key 9#u8) true ++
    isolated 18#u8 19#u8 20#u8 42#u8 6#u8 .AppetiteConcordant .Appetite .AppetiteConcordant
      (.Key 9#u8) true ++
    isolated 21#u8 22#u8 23#u8 43#u8 7#u8 .AppetiteContrary .Appetite .AppetiteContrary
      (.Key 9#u8) true ++
    isolated 24#u8 25#u8 26#u8 44#u8 8#u8 .ReasonGuided .Guidance .ReasonGuided .Unknown false ++
    isolated 27#u8 28#u8 29#u8 45#u8 9#u8 .ReasonNotGuiding .Guidance .ReasonNotGuiding
      (.Key 9#u8) true ++
    isolated 30#u8 31#u8 32#u8 46#u8 10#u8 .ReasonGuided .Guidance .ReasonGuided
      (.Key 9#u8) true ++
    isolated 33#u8 34#u8 35#u8 47#u8 11#u8 .AppetiteConcordant .Appetite .AppetiteConcordant
      (.Key 9#u8) true

/-- The twelve isolated cases (RQ22 §9, F01 to F12), each under the strict and
    the developmental reading: all forty-eight records valid, every one of the
    twenty-four standing records undetermined and ineligible under both
    policies, twelve of them developmental. -/
theorem report_twelve_undetermined :
    members (tableE (storeOf twelveSlots)) = List.range 48 ∧
    (standingsOf twelveSlots).length = 24 ∧
    ((standingsOf twelveSlots).all fun a =>
      decide (standingLabelP a basePolicy = .Undetermined) &&
      decide (standingLabelP a completePolicy = .Undetermined) &&
      !eligibleE (storeOf twelveSlots) (signAll twelveSlots) a.«seal».val basePolicy &&
      !eligibleE (storeOf twelveSlots) (signAll twelveSlots) a.«seal».val completePolicy) = true ∧
    ((standingsOf twelveSlots).filter fun a => decide (a.reading = developmental)).length = 12 := by
  decide +kernel

/-- The seals available at issue. -/
def viewOf (l : List Nat) : Table := tab (fun k => l.contains k)

def s2Rec : StandingRecord :=
  { stand 4#u8 strict (sIssue .Guidance (.Between 1#u8 5#u8)) .ReasonGuided
      [wE (.Coverage 0#u8) 1#u8, wE (.Coverage 1#u8) 3#u8, wE (.Stability .Continuity) 1#u8,
        wE (.Stability .TemporalComparison) 3#u8] 4#u8 [1#u8, 3#u8] 2#u8 with
    view := viewOf [0, 1, 2, 3] }

def early0 : Slot := .Account (acc 0#u8 .ReasonGuided 1#u8 (.Key 9#u8) true)
def early1 : Slot := .Assessment (epi 1#u8 0#u8 .ReasonGuided .Guidance 1#u8)
def later2 : Slot :=
  .Account { (acc 2#u8 .ReasonGuided 5#u8 (.Key 9#u8) true) with context := 4#u8 }
def later3 : Slot := .Assessment (epi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8)

def s2Slots : List Slot := [early0, early1, later2, later3, .Standing s2Rec]

/-- S2 with a duplicate of the early account, a copy of the early act at fresh
    seals, and an irrelevant account (P5). -/
def s2Copies : List Slot :=
  s2Slots ++ [.Account (acc 0#u8 .ReasonGuided 1#u8 (.Key 9#u8) true),
    .Account (acc 5#u8 .ReasonGuided 1#u8 (.Key 9#u8) true),
    .Assessment (epi 6#u8 5#u8 .ReasonGuided .Guidance 1#u8),
    .Account { (acc 7#u8 .AppetiteConcordant 2#u8 (.Key 9#u8) true) with target := 11#u8 }]

/-- S2 (RQ22 §9): two reason-guided episodes at different times, the later
    under changed conditions, with grounded continuity and temporal comparison:
    eligible and supported under the base policy, unchanged by duplicates and
    an irrelevant account, ineligible under the completeness policy, the only
    head of its stream. -/
theorem report_s2_supported :
    eligibleE (storeOf s2Slots) (signAll s2Slots) 4 basePolicy = true ∧
    standingLabelP s2Rec basePolicy = .Supported ∧
    eligibleE (storeOf s2Copies) (signAll s2Copies) 4 basePolicy = true ∧
    eligibleE (storeOf s2Slots) (signAll s2Slots) 4 completePolicy = false ∧
    standingHeadsE (storeOf s2Slots) (signAll s2Slots) (streamOf s2Rec) = [4] := by
  decide +kernel

def s4Rec : StandingRecord :=
  { s2Rec with
    «seal» := 6#u8
    stated := .At 40#u8
    view := viewOf [0, 1, 2, 3, 5]
    evidence := arr4E [1#u8, 3#u8, 5#u8]
    evidence_used := 3#u8
    considerations := arr4C [.Support 0#u8, .Undercut 0#u8]
    considerations_used := 2#u8
    supersedes := ⟨[4#u8, 0#u8], by simp⟩
    supersedes_used := 1#u8 }

def s4Slots : List Slot :=
  s2Slots ++ [.Account (acc 5#u8 .ReasonGuided 1#u8 .Unknown false), .Standing s4Rec]

/-- S4 (RQ22 §11, R4): an undercutter on the provenance premise contests the
    successor, which supersedes S2 in its stream; S2's slot is unchanged and
    still licensed on its own premises. -/
theorem report_s4_contested :
    standingLabelP s4Rec basePolicy = .Contested ∧
    eligibleE (storeOf s4Slots) (signAll s4Slots) 6 basePolicy = false ∧
    cell (storeOf s4Slots).slots 4 = .Standing s2Rec ∧
    standingHeadsE (storeOf s4Slots) (signAll s4Slots) (streamOf s2Rec) = [6] ∧
    eligibleE (storeOf s4Slots) (signAll s4Slots) 4 basePolicy = true := by
  decide +kernel

/-- One understood act, its completeness obligations declared on it, and the
    affective obligation on a concordant episode; no stability witness. -/
def singleRec : StandingRecord :=
  stand 4#u8 strict (sIssue .Guidance (.Between 1#u8 5#u8)) .ReasonGuided
    [wE (.Coverage 0#u8) 1#u8, wE (.Completeness .Knowledge) 1#u8,
      wE (.Completeness .Choice) 1#u8, wE (.Completeness .OwnSake) 1#u8,
      wE (.Completeness .FittingReason) 1#u8, wE (.Completeness .Affective) 3#u8] 6#u8 [1#u8] 1#u8

def singleSlots : List Slot :=
  [early0, early1, .Account (acc 2#u8 .AppetiteConcordant 1#u8 (.Key 9#u8) true),
    .Assessment (epi 3#u8 2#u8 .AppetiteConcordant .Appetite 1#u8), .Standing singleRec]

def completenessKinds : List Completeness :=
  [.Knowledge, .Choice, .OwnSake, .FittingReason, .Affective, .PracticalWisdom]

/-- What the licensing rule reads for a record: the closure of its view. -/
def windowE (s : Store) (σ : Table) (a : StandingRecord) : Window :=
  ⟨tableE (restrictP s a.view), σ⟩

def affectiveOnly : PolicyRequirements :=
  { basePolicy with
    coverage := ⟨[false, false, false, false], by simp⟩
    stability := ⟨[false, false], by simp⟩
    completeness := ⟨[false, false, false, false, true, false], by simp⟩ }

/-- P6, the two separation witnesses: S2's stability is grounded while every
    completeness obligation is missing, licensed under the base policy and not
    under the completeness policy; the one groundable completeness obligation,
    concordant appetite, grounded with no stability witness, is licensed under
    none, and the completeness obligations declared on a reason-guided episode
    are never met. -/
theorem p6_witnesses :
    (heldP s2Rec (.Stability .Continuity) && heldP s2Rec (.Stability .TemporalComparison) &&
      completenessKinds.all (fun c => !heldP s2Rec (.Completeness c)) &&
      eligibleE (storeOf s2Slots) (signAll s2Slots) 4 basePolicy &&
      !eligibleE (storeOf s2Slots) (signAll s2Slots) 4 completePolicy) = true ∧
    (heldInP (storeOf singleSlots) (windowE (storeOf singleSlots) (signAll singleSlots) singleRec)
        singleRec (.Completeness .Affective) &&
      [Completeness.Knowledge, .Choice, .OwnSake, .FittingReason, .PracticalWisdom].all (fun c =>
        !heldInP (storeOf singleSlots)
          (windowE (storeOf singleSlots) (signAll singleSlots) singleRec) singleRec
          (.Completeness c)) &&
      !heldInP (storeOf singleSlots) (windowE (storeOf singleSlots) (signAll singleSlots) singleRec)
        singleRec (.Stability .Continuity) &&
      decide (standingLabelP singleRec basePolicy = .Undetermined) &&
      !eligibleE (storeOf singleSlots) (signAll singleSlots) 4 basePolicy &&
      !eligibleE (storeOf singleSlots) (signAll singleSlots) 4 completePolicy &&
      !eligibleE (storeOf singleSlots) (signAll singleSlots) 4 affectiveOnly) = true := by
  decide +kernel

/-- The supporting episode's own warrant (§7.3): S2 with its earlier episode's
    premise ungrounded, or its later episode undercut. -/
def unwarrantedSlots : List Slot :=
  [early0,
    .Assessment { epi 1#u8 0#u8 .ReasonGuided .Guidance 1#u8 with
      premises := ⟨[⟨.Trust, true⟩, ⟨.Interpretation, false⟩, ⟨.Bridge, true⟩, ⟨.Trust, true⟩],
        by simp⟩ },
    later2, later3, .Standing s2Rec]
def undercutSlots : List Slot :=
  [early0, early1, later2,
    .Assessment { epi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8 with
      considerations := arr4C [.Support 0#u8, .Undercut 0#u8], considerations_used := 2#u8 },
    .Standing s2Rec]

/-- Support inherits no warrant: an ungrounded premise or an undercutter on a
    supporting episode removes the licence, every record still valid. -/
theorem report_support_warrant :
    eligibleE (storeOf unwarrantedSlots) (signAll unwarrantedSlots) 4 basePolicy = false ∧
    members (tableE (storeOf unwarrantedSlots)) = [0, 1, 2, 3, 4] ∧
    eligibleE (storeOf undercutSlots) (signAll undercutSlots) 4 basePolicy = false ∧
    members (tableE (storeOf undercutSlots)) = [0, 1, 2, 3, 4] := by
  decide +kernel

/-- The rivals' fixture: S2's records, a conflict account of the same target at
    the earlier account's time (5), one of another target (6), one at another
    time (7). -/
def rivalBase : List Slot :=
  [early0, early1, later2, later3,
    .Account (acc 5#u8 .AppetiteContrary 1#u8 (.Key 9#u8) true),
    .Account { (acc 6#u8 .AppetiteContrary 1#u8 (.Key 9#u8) true) with target := 8#u8 },
    .Account (acc 7#u8 .AppetiteContrary 3#u8 (.Key 9#u8) true)]

def rivalRec (sl : U8) (extra : List Witness) : StandingRecord :=
  stand sl strict (sIssue .Guidance (.Between 1#u8 5#u8)) .ReasonGuided
    ([wE (.Stability .Continuity) 1#u8, wE (.Stability .TemporalComparison) 3#u8] ++ extra)
    (if extra.length = 1 then 3#u8 else 5#u8) [1#u8, 3#u8] 2#u8

def rivalRecs : List StandingRecord :=
  [rivalRec 10#u8 [⟨.Rival .Mask, .ConflictAccount, 5#u8, true⟩],
    rivalRec 11#u8 [⟨.Rival .Mask, .ConflictAccount, 6#u8, true⟩],
    rivalRec 12#u8 [⟨.Rival .Mask, .ConflictAccount, 7#u8, true⟩],
    rivalRec 13#u8 [⟨.Rival .Mimic, .SanctionAbsent, 1#u8, true⟩],
    rivalRec 14#u8 [⟨.Rival .Fink, .Before, 0#u8, true⟩, ⟨.Rival .Fink, .During, 2#u8, true⟩,
      ⟨.Rival .Fink, .After, 5#u8, true⟩]]

def rivalSlots : List Slot := rivalBase ++ rivalRecs.map Slot.Standing

def rivalPolicy (k : Nat) : PolicyRequirements :=
  { basePolicy with
    coverage := ⟨[false, false, false, false], by simp⟩
    stability := ⟨[false, false], by simp⟩
    rivals := ⟨[k = 0, k = 1, k = 2], by simp⟩ }

/-- Conservative rivals (§8): the mask is discharged only by a conflict
    account of the same target at a supporting episode's time; a policy
    requiring the mimic or the fink is never met, whatever the record names. -/
theorem report_rivals :
    (rivalRecs.map fun a => eligibleE (storeOf rivalSlots) (signAll rivalSlots) a.«seal».val
        (rivalPolicy 0)) = [true, false, false, false, false] ∧
    (rivalRecs.all fun a =>
      !eligibleE (storeOf rivalSlots) (signAll rivalSlots) a.«seal».val (rivalPolicy 1) &&
      !eligibleE (storeOf rivalSlots) (signAll rivalSlots) a.«seal».val (rivalPolicy 2) &&
      eligibleE (storeOf rivalSlots) (signAll rivalSlots) a.«seal».val (rivalPolicy 3)) = true := by
  decide +kernel

/-- S2's record concluding the opposite, and S2 with declaration-only evidence. -/
def oppositeRec : StandingRecord := { s2Rec with conclusion := .Lifted .ReasonNotGuiding }
def declaredRec : StandingRecord :=
  { s2Rec with
    evidence := ⟨[⟨1#u8, .DeclarationMade⟩, ⟨3#u8, .DeclarationMade⟩, ⟨0#u8, .DeclarationMade⟩,
      ⟨0#u8, .DeclarationMade⟩], by simp⟩ }
def oppositeSlots : List Slot := [early0, early1, later2, later3, .Standing oppositeRec]
def declaredSlots : List Slot := [early0, early1, later2, later3, .Standing declaredRec]

/-- Positive support is checked (§7.3): every supporting episode concludes
    reason-guided, so a reason-not-guiding standing record is never licensed,
    though its store-free label is supported; declaration-only evidence
    supplies no support. -/
theorem report_support_checked :
    eligibleE (storeOf oppositeSlots) (signAll oppositeSlots) 4 basePolicy = false ∧
    standingLabelP oppositeRec basePolicy = .Supported ∧
    eligibleE (storeOf declaredSlots) (signAll declaredSlots) 4 basePolicy = false ∧
    members (tableE (storeOf declaredSlots)) = [0, 1, 2, 3, 4] := by
  decide +kernel

/-- S2 issued before the later account arrived: its view lacks seal 2. -/
def narrowRec : StandingRecord := { s2Rec with view := viewOf [0, 1, 3] }
def issuedSlots : List Slot := [early0, early1, later3, .Standing narrowRec]
def lateSlots : List Slot := issuedSlots ++ [later2]
def successorRec : StandingRecord :=
  { s2Rec with
    «seal» := 5#u8
    supersedes := ⟨[4#u8, 0#u8], by simp⟩
    supersedes_used := 1#u8
    view := viewOf [0, 1, 2, 3, 4] }
def revisedSlots : List Slot := lateSlots ++ [.Standing successorRec]

/-- The view is evidence (§10.1): the record waits for its later dependency,
    and once that arrives outside its view it is valid but still not licensed;
    a successor with a view that includes it is licensed and supersedes it in
    the stream, the earlier slot unchanged. -/
theorem report_view_regression :
    cell (tableE (storeOf issuedSlots)) 4 = false ∧
    cell (tableE (storeOf lateSlots)) 4 = true ∧
    eligibleE (storeOf lateSlots) (signAll lateSlots) 4 basePolicy = false ∧
    eligibleE (storeOf revisedSlots) (signAll revisedSlots) 5 basePolicy = true ∧
    eligibleE (storeOf revisedSlots) (signAll revisedSlots) 4 basePolicy = false ∧
    standingHeadsE (storeOf revisedSlots) (signAll revisedSlots) (streamOf s2Rec) = [5] ∧
    cell (storeOf revisedSlots).slots 4 = .Standing narrowRec := by
  decide +kernel

/-- S2's record in an appetite issue: a reason-guided conclusion there. -/
def misaspectRec : StandingRecord :=
  { s2Rec with issue := sIssue .Appetite (.Between 1#u8 5#u8) }
def misaspectSlots : List Slot := [early0, early1, later2, later3, .Standing misaspectRec]

/-- The issue's aspect is checked (§10.1): a reason-guided conclusion in an
    appetite stream is neither licensed nor labelled supported, though its
    episodes and witnesses are S2's. -/
theorem report_aspect_checked :
    eligibleE (storeOf misaspectSlots) (signAll misaspectSlots) 4 basePolicy = false ∧
    standingLabelP misaspectRec basePolicy = .Undetermined ∧
    members (tableE (storeOf misaspectSlots)) = [0, 1, 2, 3, 4] := by
  decide +kernel

/-- One episode named for both coverage and both stability obligations. -/
def oneEpisodeRec : StandingRecord :=
  { stand 2#u8 strict (sIssue .Guidance (.Between 1#u8 5#u8)) .ReasonGuided
      [wE (.Coverage 0#u8) 1#u8, wE (.Coverage 1#u8) 1#u8, wE (.Stability .Continuity) 1#u8,
        wE (.Stability .TemporalComparison) 1#u8] 4#u8 [1#u8] 1#u8 with
    view := viewOf [0, 1] }
def oneEpisodeSlots : List Slot := [early0, early1, .Standing oneEpisodeRec]

/-- S2 with its later episode stated at the earlier episode's time. -/
def sameTimeSlots : List Slot :=
  [early0, early1, later2,
    .Assessment { epi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8 with stated := .At 1#u8 },
    .Standing s2Rec]

/-- S2 with its later episode reassessing the earlier account. -/
def reassessedSlots : List Slot :=
  [early0, early1, later2, .Assessment (epi 3#u8 0#u8 .ReasonGuided .Guidance 5#u8),
    .Standing s2Rec]

/-- S2 with its later account describing the earlier time. -/
def sameDescribedSlots : List Slot :=
  [early0, early1,
    .Account { (acc 2#u8 .ReasonGuided 5#u8 (.Key 9#u8) true) with described := .At 1#u8 },
    later3, .Standing s2Rec]

/-- One episode never suffices (R-45): a record whose every obligation one
    signed, valid, backing episode witnesses is labelled supported and never
    licensed; two assessments of one account are no contrast, nor two accounts
    describing one time; two accounts of different times are one, though both
    assessments are stated at one time; S2 is. -/
theorem report_one_episode :
    standingLabelP oneEpisodeRec basePolicy = .Supported ∧
    members (tableE (storeOf oneEpisodeSlots)) = [0, 1, 2] ∧
    eligibleE (storeOf oneEpisodeSlots) (signAll oneEpisodeSlots) 2 basePolicy = false ∧
    eligibleE (storeOf reassessedSlots) (signAll reassessedSlots) 4 basePolicy = false ∧
    eligibleE (storeOf sameDescribedSlots) (signAll sameDescribedSlots) 4 basePolicy = false ∧
    eligibleE (storeOf sameTimeSlots) (signAll sameTimeSlots) 4 basePolicy = true ∧
    eligibleE (storeOf s2Slots) (signAll s2Slots) 4 basePolicy = true := by
  decide +kernel

/-- S2 with its claim interval set to `t`. -/
def scopeSlots (t : Time) : List Slot :=
  [early0, early1, later2, later3, .Standing { s2Rec with issue := sIssue .Guidance t }]

/-- The claim interval bounds the claim (§10.1): S2 moved to `Between 40 50`,
    left unspecified, made a reversed interval, or narrowed past its earlier
    account is never licensed; S2 is. -/
theorem report_scope :
    eligibleE (storeOf (scopeSlots (.Between 40#u8 50#u8)))
      (signAll (scopeSlots (.Between 40#u8 50#u8))) 4 basePolicy = false ∧
    eligibleE (storeOf (scopeSlots .Unspecified)) (signAll (scopeSlots .Unspecified)) 4
      basePolicy = false ∧
    eligibleE (storeOf (scopeSlots (.Between 5#u8 1#u8))) (signAll (scopeSlots (.Between 5#u8 1#u8)))
      4 basePolicy = false ∧
    eligibleE (storeOf (scopeSlots (.Between 2#u8 5#u8))) (signAll (scopeSlots (.Between 2#u8 5#u8)))
      4 basePolicy = false ∧
    eligibleE (storeOf (scopeSlots (.Between 1#u8 5#u8))) (signAll (scopeSlots (.Between 1#u8 5#u8)))
      4 basePolicy = true := by
  decide +kernel

/-- S2 with its two accounts describing `t0` and `t2`, the later episode
    addressing `t2` itself. -/
def overlapSlots (t0 t2 : Time) : List Slot :=
  [.Account { (acc 0#u8 .ReasonGuided 1#u8 (.Key 9#u8) true) with described := t0 }, early1,
    .Account { (acc 2#u8 .ReasonGuided 5#u8 (.Key 9#u8) true) with
      context := 4#u8, described := t2 },
    .Assessment { epi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8 with
      issue := ⟨9#u8, .Guidance, t2⟩ },
    .Standing s2Rec]

/-- A contrast needs established separation (N4): an unspecified first
    account, or a second account over `Between 1 5` against the first's
    `At 1`, is no contrast; `At 1` against `At 3` within the interval is. -/
theorem report_overlap :
    eligibleE (storeOf (overlapSlots .Unspecified (.At 5#u8)))
      (signAll (overlapSlots .Unspecified (.At 5#u8))) 4 basePolicy = false ∧
    eligibleE (storeOf (overlapSlots (.At 1#u8) (.Between 1#u8 5#u8)))
      (signAll (overlapSlots (.At 1#u8) (.Between 1#u8 5#u8))) 4 basePolicy = false ∧
    eligibleE (storeOf (overlapSlots (.At 1#u8) (.At 3#u8)))
      (signAll (overlapSlots (.At 1#u8) (.At 3#u8))) 4 basePolicy = true := by
  decide +kernel

/-- Malformed intervals establish nothing: a reversed interval is within
    nothing and apart from nothing, and an account described at one leaves S2
    unlicensed. -/
theorem report_malformed :
    withinP (.Between 200#u8 0#u8) (.Between 1#u8 5#u8) = false ∧
    apartTimesP (.Between 200#u8 0#u8) (.At 5#u8) = false ∧
    eligibleE (storeOf (overlapSlots (.At 1#u8) (.Between 200#u8 0#u8)))
      (signAll (overlapSlots (.At 1#u8) (.Between 200#u8 0#u8))) 4 basePolicy = false := by
  decide +kernel

/-- S2 with its two episodes' own intervals set to `t1` and `t3`. -/
def episodeScopeSlots (t1 t3 : Time) : List Slot :=
  [early0, .Assessment { epi 1#u8 0#u8 .ReasonGuided .Guidance 1#u8 with
      issue := ⟨9#u8, .Guidance, t1⟩ },
    later2, .Assessment { epi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8 with
      issue := ⟨9#u8, .Guidance, t3⟩ },
    .Standing s2Rec]

/-- An episode supplies support only within the claim interval (§10.1): both
    episodes at `At 200`, both unspecified, or one unspecified leave S2
    unlicensed; at `At 1` and `At 5` inside `Between 1 5` it is licensed. -/
theorem report_episode_scope :
    eligibleE (storeOf (episodeScopeSlots (.At 200#u8) (.At 200#u8)))
      (signAll (episodeScopeSlots (.At 200#u8) (.At 200#u8))) 4 basePolicy = false ∧
    eligibleE (storeOf (episodeScopeSlots .Unspecified .Unspecified))
      (signAll (episodeScopeSlots .Unspecified .Unspecified)) 4 basePolicy = false ∧
    eligibleE (storeOf (episodeScopeSlots (.At 1#u8) .Unspecified))
      (signAll (episodeScopeSlots (.At 1#u8) .Unspecified)) 4 basePolicy = false ∧
    eligibleE (storeOf (episodeScopeSlots (.At 1#u8) (.At 5#u8)))
      (signAll (episodeScopeSlots (.At 1#u8) (.At 5#u8))) 4 basePolicy = true := by
  decide +kernel

/-- S2's record with the given used premises (padded with grounded trust). -/
def premisedRec (ps : List Premise) (u : U8) : StandingRecord :=
  { s2Rec with
    premises := ⟨(ps ++ List.replicate 4 (⟨.Trust, true⟩ : Premise)).take 4, by simp⟩,
    premises_used := u }
def premisedSlots (ps : List Premise) (u : U8) : List Slot :=
  [early0, early1, later2, later3, .Standing (premisedRec ps u)]

/-- The premises are stated (P-17 N8, R-45): S2 with no used premise, with
    every used premise a trust premise, without its bridge, or with a
    duplicated bridge in place of its trust premise is ineligible, every
    record still valid; the order of the kinds is immaterial. -/
theorem report_premises_stated :
    eligibleE (storeOf (premisedSlots [] 0#u8)) (signAll (premisedSlots [] 0#u8)) 4
      basePolicy = false ∧
    standingLabelP (premisedRec [] 0#u8) basePolicy = .Undetermined ∧
    members (tableE (storeOf (premisedSlots [] 0#u8))) = [0, 1, 2, 3, 4] ∧
    eligibleE (storeOf (premisedSlots [⟨.Trust, true⟩, ⟨.Trust, true⟩, ⟨.Trust, true⟩] 3#u8))
      (signAll (premisedSlots [⟨.Trust, true⟩, ⟨.Trust, true⟩, ⟨.Trust, true⟩] 3#u8)) 4
      basePolicy = false ∧
    eligibleE (storeOf (premisedSlots [⟨.Trust, true⟩, ⟨.Interpretation, true⟩] 2#u8))
      (signAll (premisedSlots [⟨.Trust, true⟩, ⟨.Interpretation, true⟩] 2#u8)) 4
      basePolicy = false ∧
    eligibleE (storeOf (premisedSlots [⟨.Bridge, true⟩, ⟨.Interpretation, true⟩,
        ⟨.Bridge, true⟩] 3#u8))
      (signAll (premisedSlots [⟨.Bridge, true⟩, ⟨.Interpretation, true⟩, ⟨.Bridge, true⟩] 3#u8))
      4 basePolicy = false ∧
    eligibleE (storeOf (premisedSlots [⟨.Bridge, true⟩, ⟨.Trust, true⟩,
        ⟨.Interpretation, true⟩] 3#u8))
      (signAll (premisedSlots [⟨.Bridge, true⟩, ⟨.Trust, true⟩, ⟨.Interpretation, true⟩] 3#u8))
      4 basePolicy = true := by
  decide +kernel

/-- An episode resting on its account as a declaration only. -/
def declaredEpi (sl acct : U8) (claim : Claim) (aspect : Aspect) (t0 : U8) : Assessment :=
  { epi sl acct claim aspect t0 with
    evidence := ⟨[⟨acct, .DeclarationMade⟩, ⟨0#u8, .DeclarationMade⟩, ⟨0#u8, .DeclarationMade⟩,
      ⟨0#u8, .DeclarationMade⟩], by simp⟩ }
def declaredEpisodesSlots : List Slot :=
  [early0, .Assessment (declaredEpi 1#u8 0#u8 .ReasonGuided .Guidance 1#u8), later2,
    .Assessment (declaredEpi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8), .Standing s2Rec]
def oneDeclaredSlots : List Slot :=
  [early0, early1, later2, .Assessment (declaredEpi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8),
    .Standing s2Rec]
def affectiveRec : StandingRecord :=
  stand 4#u8 strict (sIssue .Appetite (.Between 1#u8 5#u8)) .AppetiteConcordant [] 0#u8 [] 0#u8
def concordStore : Store :=
  storeOf [.Account (acc 2#u8 .AppetiteConcordant 1#u8 (.Key 9#u8) true)]

/-- Declaration-only evidence supplies no support through an episode (R-45):
    S2 with both episodes, or its later one, resting on declarations is
    ineligible though every record is valid and each episode is labeled
    supported; such an episode neither backs nor is concordant. -/
theorem report_declared_episodes :
    eligibleE (storeOf declaredEpisodesSlots) (signAll declaredEpisodesSlots) 4 basePolicy = false ∧
    members (tableE (storeOf declaredEpisodesSlots)) = [0, 1, 2, 3, 4] ∧
    eligibleE (storeOf oneDeclaredSlots) (signAll oneDeclaredSlots) 4 basePolicy = false ∧
    labelP (declaredEpi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8) = .Supported ∧
    concordantP concordStore (epi 3#u8 2#u8 .AppetiteConcordant .Appetite 1#u8) affectiveRec = true ∧
    backsP concordStore (epi 3#u8 2#u8 .AppetiteConcordant .Appetite 1#u8) affectiveRec = true ∧
    concordantP concordStore (declaredEpi 3#u8 2#u8 .AppetiteConcordant .Appetite 1#u8)
      affectiveRec = false ∧
    backsP concordStore (declaredEpi 3#u8 2#u8 .AppetiteConcordant .Appetite 1#u8)
      affectiveRec = false := by
  decide +kernel

/-- S2 with its episodes' premises cut to `u`. -/
def barePremisesSlots (u1 u3 : U8) : List Slot :=
  [early0, .Assessment { epi 1#u8 0#u8 .ReasonGuided .Guidance 1#u8 with premises_used := u1 },
    later2, .Assessment { epi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8 with premises_used := u3 },
    .Standing s2Rec]

/-- A supporting episode states its premises too (P-17 N8, R-45): S2 with
    both episodes' premises omitted, or the later one's bridge omitted, is
    ineligible, every record still valid and each episode labeled supported;
    a concordant episode without premises is neither concordant nor backing. -/
theorem report_episode_premises :
    eligibleE (storeOf (barePremisesSlots 0#u8 0#u8)) (signAll (barePremisesSlots 0#u8 0#u8)) 4
      basePolicy = false ∧
    members (tableE (storeOf (barePremisesSlots 0#u8 0#u8))) = [0, 1, 2, 3, 4] ∧
    labelP { epi 1#u8 0#u8 .ReasonGuided .Guidance 1#u8 with premises_used := 0#u8 } =
      .Supported ∧
    eligibleE (storeOf (barePremisesSlots 3#u8 2#u8)) (signAll (barePremisesSlots 3#u8 2#u8)) 4
      basePolicy = false ∧
    eligibleE (storeOf (barePremisesSlots 3#u8 3#u8)) (signAll (barePremisesSlots 3#u8 3#u8)) 4
      basePolicy = true ∧
    concordantP concordStore
      { epi 3#u8 2#u8 .AppetiteConcordant .Appetite 1#u8 with premises_used := 0#u8 }
      affectiveRec = false ∧
    backsP concordStore
      { epi 3#u8 2#u8 .AppetiteConcordant .Appetite 1#u8 with premises_used := 0#u8 }
      affectiveRec = false := by
  decide +kernel

def maskPolicy : PolicyRequirements :=
  { basePolicy with rivals := ⟨[true, false, false], by simp⟩ }

/-- S2 with its early account described over `Between 1 4`, its early
    episode over `ei`, a conflict account at `t`, and S2's record viewing it
    and naming it for the mask. -/
def broadMaskSlots (ei : Time) (t : U8) : List Slot :=
  [.Account { (acc 0#u8 .ReasonGuided 1#u8 (.Key 9#u8) true) with described := .Between 1#u8 4#u8 },
    .Assessment { epi 1#u8 0#u8 .ReasonGuided .Guidance 1#u8 with issue := ⟨9#u8, .Guidance, ei⟩ },
    later2, later3,
    .Standing { s2Rec with
      view := viewOf [0, 1, 2, 3, 5]
      witnesses := arr6 [wE (.Coverage 0#u8) 1#u8, wE (.Coverage 1#u8) 3#u8,
        wE (.Stability .Continuity) 1#u8, wE (.Stability .TemporalComparison) 3#u8,
        ⟨.Rival .Mask, .ConflictAccount, 5#u8, true⟩]
      witnesses_used := 5#u8 },
    .Account (acc 5#u8 .AppetiteContrary t (.Key 9#u8) true)]

/-- The mask lies within its supporting episode (§8): an episode at an
    instant whose account is described over a wider interval supplies no
    support and discharges no conflict at 3; an episode over the account's
    whole interval discharges a conflict anywhere in it. -/
theorem report_mask_within :
    eligibleE (storeOf (broadMaskSlots (.At 1#u8) 1#u8))
      (signAll (broadMaskSlots (.At 1#u8) 1#u8)) 4 basePolicy = false ∧
    eligibleE (storeOf (broadMaskSlots (.At 1#u8) 3#u8))
      (signAll (broadMaskSlots (.At 1#u8) 3#u8)) 4 maskPolicy = false ∧
    eligibleE (storeOf (broadMaskSlots (.Between 1#u8 4#u8) 3#u8))
      (signAll (broadMaskSlots (.Between 1#u8 4#u8) 3#u8)) 4 maskPolicy = true ∧
    eligibleE (storeOf (broadMaskSlots (.Between 1#u8 4#u8) 1#u8))
      (signAll (broadMaskSlots (.Between 1#u8 4#u8) 1#u8)) 4 maskPolicy = true := by
  decide +kernel

/-- S2 with its later assessment addressing the earlier episode's time. -/
def sameEpisodeSlots : List Slot :=
  [early0, early1, later2,
    .Assessment { epi 3#u8 2#u8 .ReasonGuided .Guidance 5#u8 with
      issue := ⟨9#u8, .Guidance, .At 1#u8⟩ },
    .Standing s2Rec]

/-- Two assessments of one episode are no contrast (R-45): with the later
    assessment's own interval at the earlier episode's instant, S2 is
    ineligible though their cited accounts describe different times. -/
theorem report_same_episode :
    eligibleE (storeOf sameEpisodeSlots) (signAll sameEpisodeSlots) 4 basePolicy = false ∧
    members (tableE (storeOf sameEpisodeSlots)) = [0, 1, 2, 3, 4] := by
  decide +kernel

/-- A record continuing S2's record 4 over the interval `t`. -/
def continuedSlots (t : Time) : List Slot :=
  s2Slots ++ [.Standing { s2Rec with
    «seal» := 5#u8
    issue := sIssue .Guidance t
    continuation := some 4#u8 }]

/-- A continuation names an established earlier interval (§10.2): one after
    S2's `Between 1 5` is valid; an unspecified, a malformed, an earlier, an
    overlapping or the same interval is not. -/
theorem report_continuation_order :
    cell (tableE (storeOf (continuedSlots (.Between 6#u8 9#u8)))) 5 = true ∧
    cell (tableE (storeOf (continuedSlots .Unspecified))) 5 = false ∧
    cell (tableE (storeOf (continuedSlots (.Between 9#u8 6#u8)))) 5 = false ∧
    cell (tableE (storeOf (continuedSlots (.Between 0#u8 0#u8)))) 5 = false ∧
    cell (tableE (storeOf (continuedSlots (.Between 5#u8 9#u8)))) 5 = false ∧
    cell (tableE (storeOf (continuedSlots (.Between 1#u8 5#u8)))) 5 = false := by
  decide +kernel

/-- An episode rests on accounts of its own time (§10.1): S2's later episode
    at `At 4`, inside the claim interval, citing its account of `At 5`,
    supplies no support; over `Between 4 5` it does. -/
theorem report_episode_own_time :
    eligibleE (storeOf (episodeScopeSlots (.At 1#u8) (.At 4#u8)))
      (signAll (episodeScopeSlots (.At 1#u8) (.At 4#u8))) 4 basePolicy = false ∧
    eligibleE (storeOf (episodeScopeSlots (.At 1#u8) (.Between 4#u8 5#u8)))
      (signAll (episodeScopeSlots (.At 1#u8) (.Between 4#u8 5#u8))) 4 basePolicy = true := by
  decide +kernel

/-! ### The view's legitimacy, evaluated by the kernel (RQ25 §8) -/

/-- A stamp value below 256. -/
def stampOf (n : Nat) : U8 :=
  UScalar.ofNatCore (n % 256) (by
    have := Nat.mod_lt n (show 256 > 0 by decide)
    simp only [UScalarTy.numBits]; omega)

/-- Seal `k` stamped `k + 1`; and the same with seal 3 stamped after the
    assessment (seal 4 at 5) and seal 6 before every other (0). -/
def stampsBase : Stamps := tab (fun k => stampOf (k + 1))
def stampsShifted : Stamps :=
  tab (fun k => if k = 3 then stampOf 200 else if k = 6 then stampOf 0 else stampOf (k + 1))

theorem stamps_total_of_injective {s : Store} {τ : Stamps}
    (h : ∀ i < 64, ∀ j < 64, cell τ i = cell τ j → i = j) : StampsTotal s τ :=
  fun i hi j hj _ _ e => h i hi j hj e

def defectList (s : Store) (τ : Stamps) (a : StandingRecord) : List Nat :=
  (List.range 8).filter (fun d => cell (defectsP s τ a) d)

/-- A pending record: an assessment at 10 citing seal 50, never held. -/
def pendingE : Assessment :=
  { record 10#u8 1#u8 issueQ 0#u8 0#u8 0#u8 with evidence := arr4E [50#u8], evidence_used := 1#u8 }

/-- A pending standing record: at 11, continuing seal 50, never held. -/
def pendingC : StandingRecord :=
  { stand 11#u8 strict (sIssue .Guidance (.Between 6#u8 9#u8)) .ReasonGuided [] 0#u8 [] 0#u8 with
    continuation := some 50#u8 }

/-- S2 issued in mode `m` with both pending records in its view. -/
def modeRec (m : ViewMode) : StandingRecord :=
  { s2Rec with view := viewOf [0, 1, 2, 3, 10, 11], mode := m }
def modeSlots (m : ViewMode) : List Slot :=
  [early0, early1, later2, later3, .Assessment pendingE, .Standing pendingC,
    .Standing (modeRec m)]

/-- The three modes give three verdicts on one store (RQ25 §1.2): with a
    pending assessment and a pending continuation in the view, raw holdings report the reference outside the
    view and a closure unequal to the view, selected evidence the reference
    only, raw holdings with closure nothing; only the last verifies. -/
theorem report_three_modes :
    defectList (storeOf (modeSlots .RawHoldings)) stampsBase (modeRec .RawHoldings) = [2, 3] ∧
    defectList (storeOf (modeSlots .SelectedEvidence)) stampsBase
      (modeRec .SelectedEvidence) = [2] ∧
    defectList (storeOf (modeSlots .RawPlusClosure)) stampsBase (modeRec .RawPlusClosure) = [] ∧
    verifyP (storeOf (modeSlots .RawHoldings)) stampsBase (signAll (modeSlots .RawHoldings)) 4
      (modeRec .RawHoldings).view basePolicy = false ∧
    verifyP (storeOf (modeSlots .SelectedEvidence)) stampsBase
      (signAll (modeSlots .SelectedEvidence)) 4 (modeRec .SelectedEvidence).view basePolicy = false ∧
    verifyP (storeOf (modeSlots .RawPlusClosure)) stampsBase
      (signAll (modeSlots .RawPlusClosure)) 4 (modeRec .RawPlusClosure).view basePolicy = true ∧
    verifyP (storeOf (modeSlots .RawPlusClosure)) stampsBase
      (signAll (modeSlots .RawPlusClosure)) 4 (viewOf [0, 1, 2, 3]) basePolicy = false := by
  decide +kernel

/-- S2 under the stamp profile or not, with an account at 6 outside the view. -/
def profRec (b : Bool) : StandingRecord := { s2Rec with stamp_profile := b }
def gapSlots (b : Bool) : List Slot :=
  [early0, early1, later2, later3, .Account (acc 6#u8 .ReasonGuided 2#u8 (.Key 9#u8) true),
    .Standing (profRec b)]

theorem stamps_shifted_injective :
    ∀ i < 64, ∀ j < 64, cell stampsShifted i = cell stampsShifted j → i = j := by
  decide +kernel

/-- The stamp witnesses (RQ25 §3.6), under total stamps. The reversal: a held
    record stamped after the assessment itself is a defect under the profile
    though the issuer held it, and nothing without it. The signing gap: an
    account stamped before every other, outside the view, leaves the record
    legitimate and verified, so no stamp bound shows what the issuer lacked. -/
theorem report_stamps :
    StampsTotal (storeOf (gapSlots true)) stampsShifted ∧
    defectList (storeOf (gapSlots true)) stampsShifted (profRec true) = [7] ∧
    verifyP (storeOf (gapSlots true)) stampsShifted (signAll (gapSlots true)) 4
      (profRec true).view basePolicy = false ∧
    defectList (storeOf (gapSlots false)) stampsShifted (profRec false) = [] ∧
    verifyP (storeOf (gapSlots false)) stampsShifted (signAll (gapSlots false)) 4
      (profRec false).view basePolicy = true ∧
    (cell stampsShifted 6).val < (cell stampsShifted 4).val ∧ cell (profRec true).view 6 = false ∧
    presentP (cell (storeOf (gapSlots true)).slots 6) = true := by
  refine ⟨stamps_total_of_injective stamps_shifted_injective, ?_⟩
  decide +kernel

/-- S2 in raw holdings with closure, viewing a continuation pending on the
    absent seal 50 over the interval `t`. -/
def impossibleSlots (t : Time) : List Slot :=
  [early0, early1, later2, later3, .Assessment pendingE,
    .Standing { pendingC with issue := sIssue .Guidance t },
    .Standing (modeRec .RawPlusClosure)]

/-- An impossible continuation is not pending (§10.2): over a reversed or an
    unspecified interval, or one beginning at the first instant, no
    predecessor could satisfy `precedesP`, so the grounding defect is raised
    and the record does not verify; over `Between 6 9` it is pending. -/
theorem report_impossible_continuation :
    defectList (storeOf (impossibleSlots (.Between 9#u8 6#u8))) stampsBase
      (modeRec .RawPlusClosure) = [3] ∧
    defectList (storeOf (impossibleSlots .Unspecified)) stampsBase (modeRec .RawPlusClosure) = [3] ∧
    defectList (storeOf (impossibleSlots (.Between 0#u8 3#u8))) stampsBase
      (modeRec .RawPlusClosure) = [3] ∧
    verifyP (storeOf (impossibleSlots .Unspecified)) stampsBase
      (signAll (impossibleSlots .Unspecified)) 4 (modeRec .RawPlusClosure).view basePolicy = false ∧
    defectList (storeOf (impossibleSlots (.Between 6#u8 9#u8))) stampsBase
      (modeRec .RawPlusClosure) = [] := by
  decide +kernel

/-- S2 viewing a valid assessment at 10, signed or not. -/
def extraE : Assessment := record 10#u8 1#u8 issueQ 0#u8 0#u8 0#u8
def extraRec : StandingRecord := { s2Rec with view := viewOf [0, 1, 2, 3, 10], mode := .RawHoldings }
def extraSlots : List Slot := [early0, early1, later2, later3, .Assessment extraE, .Standing extraRec]

/-- Every viewed body is authenticated (RQ25 L2): with the viewed assessment
    at 10 unsigned the defect table is clear and the record licensed, yet it
    does not verify; signed, it does. -/
theorem report_unsigned_member :
    defectList (storeOf extraSlots) stampsBase extraRec = [] ∧
    verifyP (storeOf extraSlots) stampsBase (signAll extraSlots) 4 extraRec.view basePolicy = true ∧
    eligibleP (storeOf extraSlots) (signAll (early1 :: later3 :: [.Standing extraRec])) 4
      basePolicy = true ∧
    verifyP (storeOf extraSlots) stampsBase (signAll (early1 :: later3 :: [.Standing extraRec])) 4
      extraRec.view basePolicy = false := by
  decide +kernel

/-! ## Axiom footprints -/

/-- info: 'Ethos.Verification.Attribution.merge_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms merge_assoc
/-- info: 'Ethos.Verification.Attribution.merge_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms merge_idem
/-- info: 'Ethos.Verification.Attribution.merge_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms merge_empty
/-- info: 'Ethos.Verification.Attribution.merge_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms merge_comm
/-- info: 'Ethos.Verification.Attribution.insert_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insert_comm
/-- info: 'Ethos.Verification.Attribution.delivery_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delivery_order
/-- info: 'Ethos.Verification.Attribution.conflicts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conflicts_eq
/-- info: 'Ethos.Verification.Attribution.conflict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conflict_eq
/-- info: 'Ethos.Verification.Attribution.merge_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms merge_extends
/-- info: 'Ethos.Verification.Attribution.merge_extends_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms merge_extends_right
/-- info: 'Ethos.Verification.Attribution.insert_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insert_extends
/-- info: 'Ethos.Verification.Attribution.insert_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insert_keeps
/-- info: 'Ethos.Verification.Attribution.closure_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closure_monotone
/-- info: 'Ethos.Verification.Attribution.closure_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closure_least
/-- info: 'Ethos.Verification.Attribution.closure_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closure_fixpoint
/-- info: 'Ethos.Verification.Attribution.valid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_eq
/-- info: 'Ethos.Verification.Attribution.pending_then_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pending_then_valid
/-- info: 'Ethos.Verification.Attribution.self_reference_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms self_reference_invalid
/-- info: 'Ethos.Verification.Attribution.heads_of_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heads_of_store
/-- info: 'Ethos.Verification.Attribution.heads_delivery_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heads_delivery_order
/-- info: 'Ethos.Verification.Attribution.heads_antichain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heads_antichain
/-- info: 'Ethos.Verification.Attribution.concurrent_antichain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_antichain
/-- info: 'Ethos.Verification.Attribution.cross_stream_retires_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cross_stream_retires_nothing
/-- info: 'Ethos.Verification.Attribution.unsigned_retires_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unsigned_retires_nothing
/-- info: 'Ethos.Verification.Attribution.profile_join_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms profile_join_exact
/-- info: 'Ethos.Verification.Attribution.join_comm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms join_comm
/-- info: 'Ethos.Verification.Attribution.join_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms join_assoc
/-- info: 'Ethos.Verification.Attribution.join_idem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms join_idem
/-- info: 'Ethos.Verification.Attribution.join_bottom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms join_bottom
/-- info: 'Ethos.Verification.Attribution.label_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms label_exact
/-- info: 'Ethos.Verification.Attribution.grounded_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms grounded_false
/-- info: 'Ethos.Verification.Attribution.no_stipulation_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_stipulation_constructor
/-- info: 'Ethos.Verification.Attribution.closed_bases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms closed_bases
/-- info: 'Ethos.Verification.Attribution.examine_only_mint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms examine_only_mint
/-- info: 'Ethos.Verification.Attribution.minted_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minted_bits
/-- info: 'Ethos.Verification.Attribution.report_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_heads
/-- info: 'Ethos.Verification.Attribution.report_retire_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_retire_nothing
/-- info: 'Ethos.Verification.Attribution.report_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_closure
/-- info: 'Ethos.Verification.Attribution.report_heads_extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_heads_extracted
/-- info: 'Ethos.Verification.Attribution.report_pending_extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_pending_extracted
/-- info: 'Ethos.Verification.Attribution.admitted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admitted_bounds
/-- info: 'Ethos.Verification.Attribution.valid_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_bounds
/-- info: 'Ethos.Verification.Attribution.retirable_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms retirable_eq
/-- info: 'Ethos.Verification.Attribution.superseded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms superseded_eq
/-- info: 'Ethos.Verification.Attribution.foreign_target_retires_nothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms foreign_target_retires_nothing
/-- info: 'Ethos.Verification.Attribution.account_never_superseded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms account_never_superseded
/-- info: 'Ethos.Verification.Attribution.unsigned_target_retires_nothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unsigned_target_retires_nothing
/-- info: 'Ethos.Verification.Attribution.heads_retirable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heads_retirable
/-- info: 'Ethos.Verification.Attribution.heads_superseded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heads_superseded
/-- info: 'Ethos.Verification.Attribution.concurrent_superseded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concurrent_superseded
/-- info: 'Ethos.Verification.Attribution.usedC_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms usedC_length
/-- info: 'Ethos.Verification.Attribution.superseded_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms superseded_transfer
/-- info: 'Ethos.Verification.Attribution.report_foreign_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_foreign_target
/-- info: 'Ethos.Verification.Attribution.report_malformed_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_malformed_counts

/-- info: 'Ethos.Verification.Attribution.cross_reading_retires_nothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cross_reading_retires_nothing
/-- info: 'Ethos.Verification.Attribution.heads_per_reading_antichain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heads_per_reading_antichain
/-- info: 'Ethos.Verification.Attribution.label_reading_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms label_reading_invariant
/-- info: 'Ethos.Verification.Attribution.reading_in_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reading_in_identity
/-- info: 'Ethos.Verification.Attribution.same_reading_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_reading_eq

/-! ### The standing assessment (RQ22) -/

/-- info: 'Ethos.Verification.Attribution.same_standing_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_standing_eq

/-- info: 'Ethos.Verification.Attribution.standing_admissible_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms standing_admissible_eq

/-- info: 'Ethos.Verification.Attribution.standing_heads_of_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms standing_heads_of_store

/-- info: 'Ethos.Verification.Attribution.standing_superseded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms standing_superseded_eq

/-- info: 'Ethos.Verification.Attribution.standing_label_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms standing_label_exact

/-- info: 'Ethos.Verification.Attribution.eligible_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eligible_eq

/-- info: 'Ethos.Verification.Attribution.standing_extensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms standing_extensional

/-- info: 'Ethos.Verification.Attribution.cross_kind_retires_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cross_kind_retires_nothing

/-- info: 'Ethos.Verification.Attribution.standing_foreign_target_retires_nothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms standing_foreign_target_retires_nothing

/-- info: 'Ethos.Verification.Attribution.standing_cross_stream_retires_nothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms standing_cross_stream_retires_nothing

/-- info: 'Ethos.Verification.Attribution.standing_cross_reading_retires_nothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms standing_cross_reading_retires_nothing

/-- info: 'Ethos.Verification.Attribution.policy_streams_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms policy_streams_separate

/-- info: 'Ethos.Verification.Attribution.eligible_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eligible_closure

/-- info: 'Ethos.Verification.Attribution.eligible_delivery_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eligible_delivery_order

/-- info: 'Ethos.Verification.Attribution.eligible_irrelevant_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eligible_irrelevant_append

/-- info: 'Ethos.Verification.Attribution.continuation_retires_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuation_retires_nothing

/-- info: 'Ethos.Verification.Attribution.examine_standing_only_mint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms examine_standing_only_mint

/-- info: 'Ethos.Verification.Attribution.eligible_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eligible_transfer

/-- info: 'Ethos.Verification.Attribution.standing_heads_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms standing_heads_transfer

/-- info: 'Ethos.Verification.Attribution.report_twelve_undetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_twelve_undetermined

/-- info: 'Ethos.Verification.Attribution.report_s2_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_s2_supported

/-- info: 'Ethos.Verification.Attribution.report_s4_contested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_s4_contested

/-- info: 'Ethos.Verification.Attribution.p6_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p6_witnesses

/-- info: 'Ethos.Verification.Attribution.backs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms backs_eq

/-- info: 'Ethos.Verification.Attribution.restrict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restrict_eq

/-- info: 'Ethos.Verification.Attribution.report_support_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_support_checked

/-- info: 'Ethos.Verification.Attribution.report_view_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_view_regression

/-- info: 'Ethos.Verification.Attribution.contrasted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contrasted_eq

/-- info: 'Ethos.Verification.Attribution.contrasted_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contrasted_congr

/-- info: 'Ethos.Verification.Attribution.report_aspect_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_aspect_checked

/-- info: 'Ethos.Verification.Attribution.report_one_episode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_one_episode

/-- info: 'Ethos.Verification.Attribution.separate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separate_eq

/-- info: 'Ethos.Verification.Attribution.kind_fits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kind_fits_eq

/-- info: 'Ethos.Verification.Attribution.report_support_warrant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_support_warrant

/-- info: 'Ethos.Verification.Attribution.report_rivals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_rivals

/-- info: 'Ethos.Verification.Attribution.within_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms within_eq

/-- info: 'Ethos.Verification.Attribution.apart_times_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms apart_times_eq

/-- info: 'Ethos.Verification.Attribution.report_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_scope

/-- info: 'Ethos.Verification.Attribution.report_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_overlap

/-- info: 'Ethos.Verification.Attribution.well_formed_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms well_formed_eq

/-- info: 'Ethos.Verification.Attribution.report_malformed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_malformed

/-- info: 'Ethos.Verification.Attribution.report_episode_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_episode_scope

/-- info: 'Ethos.Verification.Attribution.rests_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rests_eq

/-- info: 'Ethos.Verification.Attribution.states_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms states_eq

/-- info: 'Ethos.Verification.Attribution.standing_grounded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms standing_grounded_eq

/-- info: 'Ethos.Verification.Attribution.report_premises_stated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_premises_stated

/-- info: 'Ethos.Verification.Attribution.report_declared_episodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_declared_episodes

/-- info: 'Ethos.Verification.Attribution.premised_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms premised_eq

/-- info: 'Ethos.Verification.Attribution.report_episode_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_episode_premises

/-- info: 'Ethos.Verification.Attribution.report_mask_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_mask_within

/-- info: 'Ethos.Verification.Attribution.report_same_episode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_same_episode

/-- info: 'Ethos.Verification.Attribution.report_continuation_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_continuation_order

/-- info: 'Ethos.Verification.Attribution.report_episode_own_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_episode_own_time

/-- info: 'Ethos.Verification.Attribution.masked_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms masked_eq

/-- info: 'Ethos.Verification.Attribution.licensed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms licensed_eq

/-- info: 'Ethos.Verification.Attribution.legitimacy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms legitimacy_eq

/-- info: 'Ethos.Verification.Attribution.verify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_eq

/-- info: 'Ethos.Verification.Attribution.legitimate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms legitimate_iff

/-- info: 'Ethos.Verification.Attribution.eligible_view_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eligible_view_local

/-- info: 'Ethos.Verification.Attribution.defects_view_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms defects_view_local

/-- info: 'Ethos.Verification.Attribution.verify_eq_issuer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_eq_issuer

/-- info: 'Ethos.Verification.Attribution.verify_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_true

/-- info: 'Ethos.Verification.Attribution.eligible_append_outside_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eligible_append_outside_view

/-- info: 'Ethos.Verification.Attribution.stamps_profile_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stamps_profile_only

/-- info: 'Ethos.Verification.Attribution.examine_standing_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms examine_standing_binds

/-- info: 'Ethos.Verification.Attribution.report_three_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_three_modes

/-- info: 'Ethos.Verification.Attribution.report_stamps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_stamps

/-- info: 'Ethos.Verification.Attribution.report_impossible_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms report_impossible_continuation

/-- info: 'Ethos.Verification.Attribution.authenticated_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms authenticated_eq

/-- info: 'Ethos.Verification.Attribution.report_unsigned_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_unsigned_member

end Ethos.Verification.Attribution
