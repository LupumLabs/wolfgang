import Readings.Funs
import Ethos.Verification.TestimonyExchange
import Ethos.Verification.TestimonyCounts
import Ethos.Verification.TestimonyHall
import Ethos.Verification.TestimonyInterval

/-!
A reader is given two lists of occurrences, a relation and a feasible
pairing. Labels may repeat. The extracted checks apply to each
compatibility edge in any enumeration covering the relation.
-/

namespace Ethos.Verification.TestimonyReadings

open Aeneas Aeneas.Std Result readings TestimonyExchange TestimonyCounts

set_option autoImplicit false

variable {A R : Type} {E : A → R → Prop} {p : A ≃ R}

/-- A comparison on one report concerns this occurrence, even if another
report carries the same label. -/
def ExactLink (E : A → R → Prop) (a : A) (r : R) : LinkEvidence → Prop
  | .Excluded => ¬ ∃ q : A ≃ R, Fits E q ∧ q a = r
  | .Established => ∀ q : A ≃ R, Fits E q → q a = r
  | .Open => (∃ q : A ≃ R, Fits E q ∧ q a = r) ∧ (∃ q : A ≃ R, Fits E q ∧ q a ≠ r)

theorem link_exact [Finite A] (hp : Fits E p) (a b : A) (admitted same isolated : Bool)
    (edge : admitted = true ↔ E a (p b))
    (block : same = true ↔ SameBlock E p a b)
    (single : isolated = true ↔ ∀ c, SameBlock E p a c → c = a) :
    ∃ answer, assess_link admitted same isolated = ok answer ∧ ExactLink E a (p b) answer := by
  have hit : (∃ q : A ≃ R, Fits E q ∧ q a = p b) ↔ admitted = true ∧ same = true := by
    rw [possible_iff hp, edge, block]
    exact ⟨fun ⟨e, back⟩ => ⟨e, .single e, back⟩, fun ⟨e, _, back⟩ => ⟨e, back⟩⟩
  by_cases yes : admitted = true ∧ same = true
  · by_cases alone : isolated = true
    · have eq := (single.mp alone) b (block.mp yes.2)
      exact ⟨.Established, by simp [assess_link, yes.1, yes.2, alone],
        eq.symm ▸ (forced_iff hp a).mpr (single.mp alone)⟩
    have alt : ¬ ∀ q : A ≃ R, Fits E q → q a = p b := by
      intro every
      exact alone (single.mpr ((forced_iff hp a).mp
        (fun q hq => (every q hq).trans (every p hp).symm)))
    push Not at alt
    exact ⟨.Open, by simp [assess_link, yes.1, yes.2, alone], hit.mpr yes, alt⟩
  · refine ⟨.Excluded, ?_, mt hit.mp yes⟩
    cases admitted <;> cases same <;> simp_all [assess_link]

private theorem add_bit (x : U32) (b : Bool) :
    ∃ z : U64, UScalar.cast .U64 x + (if b then 1#u64 else 0#u64) = ok z ∧
      z.val = x.val + b.toNat := by
  have hx := x.hBounds
  change x.val < 4294967296 at hx
  have hb : (if b then 1#u64 else 0#u64).val = b.toNat := by cases b <;> rfl
  have small : b.toNat ≤ 1 := by cases b <;> decide
  have bound : (UScalar.cast .U64 x).val + (if b then 1#u64 else 0#u64).val ≤ U64.max := by
    rw [U32.cast_U64_val_eq, hb]
    norm_num [U64.max, U64.numBits]
    omega
  simpa only [U32.cast_U64_val_eq, hb] using WP.spec_imp_exists (U64.add_spec bound)

def changeBy (x : U32) (before after : Bool) : ℤ :=
  x.val + ((after.toNat : ℤ) - before.toNat)

theorem audit_exact (prior : CountAudit) (supported : Bool) (x y : U32) (before after : Bool) :
    audit_exchange prior supported x y before after = ok
      ⟨prior.maximum && decide (changeBy x before after ≤ y.val),
       prior.fixed && (!supported || decide (changeBy x before after = y.val))⟩ := by
  obtain ⟨s, hs, es⟩ := add_bit x after
  obtain ⟨t, ht, et⟩ := add_bit y before
  have run (b : Bool) : (if b then ok 1#u64 else ok 0#u64) = ok (if b then 1#u64 else 0#u64) := by
    cases b <;> rfl
  have le : s ≤ t ↔ changeBy x before after ≤ y.val := by
    rw [UScalar.le_equiv, es, et]
    unfold changeBy
    omega
  have eq : s = t ↔ changeBy x before after = y.val := by
    rw [show s = t ↔ s.val = t.val from ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩, es, et]
    unfold changeBy
    omega
  simp only [audit_exchange, lift, bind_tc_ok, run, hs, ht, le, eq]
  cases supported <;> rfl

/-- The complemented query counts all other pairs. -/
abbrev Selected (claim : LabelPair) (positive : Bool) (action route : U32) : Prop :=
  if positive then claim.action = action ∧ claim.route = route
  else ¬ (claim.action = action ∧ claim.route = route)

theorem count_pair_exact (claim : LabelPair) (positive : Bool) (action route : U32) :
    count_pair claim action route positive = ok (decide (Selected claim positive action route)) := by
  cases positive <;> simp [count_pair, Selected]

/-- Positions in the traversal are action indices. The second index
owns the proposed route in the supplied reference. -/
def visit (p : A ≃ R) (reward : A → R → Result Bool) (same : A → A → Bool)
    (v : A → U32) (s : CountAudit) (e : A × A) : Result CountAudit := do
  let before ← reward e.1 (p e.1)
  let after ← reward e.1 (p e.2)
  audit_exchange s (same e.1 e.2) (v e.1) (v e.2) before after

variable (P : A → R → Prop) [∀ a r, Decidable (P a r)]
  {reward : A → R → Result Bool} {same : A → A → Bool}
  (values : ∀ a r, reward a r = ok (decide (P a r)))

def adjusted (p : A ≃ R) (v : A → U32) (a b : A) : ℤ :=
  ((v a).val : ℤ) + (indicator P a (p b) - indicator P a (p a))

private theorem bit_eq (a : A) (r : R) :
    ((decide (P a r)).toNat : ℤ) = indicator P a r := by
  by_cases yes : P a r <;> simp [yes, indicator]

include values in
private theorem visit_exact (p : A ≃ R) (v : A → U32) (s : CountAudit) (a b : A) :
    visit p reward same v s (a, b) = ok
      ⟨s.maximum && decide (adjusted P p v a b ≤ (v b).val),
       s.fixed && (!same a b || decide (adjusted P p v a b = (v b).val))⟩ := by
  simp only [visit, values, bind_tc_ok, audit_exact, changeBy, bit_eq, adjusted]
  rfl

include values in
private theorem fold_exact (p : A ≃ R) (v : A → U32) (es : List (A × A)) :
    ∃ s, es.foldlM (visit p reward same v) ⟨true, true⟩ = ok s ∧
      (s.maximum = true ↔ ∀ e ∈ es, adjusted P p v e.1 e.2 ≤ (v e.2).val) ∧
      (s.fixed = true ↔ ∀ e ∈ es, same e.1 e.2 = true → adjusted P p v e.1 e.2 = (v e.2).val) := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨_, rfl, by simp⟩
  | append_singleton es e ih =>
    obtain ⟨s, run, ub, eq⟩ := ih
    obtain ⟨a,b⟩ := e
    rw [List.foldlM_append, run, bind_tc_ok, List.foldlM_cons, visit_exact P values,
      bind_tc_ok, List.foldlM_nil]
    refine ⟨_, rfl, ?_⟩
    simp [ub, eq]
    grind

def Dual (E : A → R → Prop) (p : A ≃ R) (v : A → U32) : Prop :=
  ∀ a b, E a (p b) → adjusted P p v a b ≤ (v b).val

def Flat (E : A → R → Prop) (p : A ≃ R) (v : A → U32) : Prop :=
  ∀ a b, (∃ q : A ≃ R, Fits E q ∧ q a = p b) → adjusted P p v a b = (v b).val

variable [Fintype A] (hp : Fits E p) (es : List (A × A))
  (edges : ∀ a b, (a,b) ∈ es ↔ E a (p b))
  (blocks : ∀ a b, same a b = true ↔ SameBlock E p a b)

include values hp edges blocks in
theorem traversal_exact (v : A → U32) :
    ∃ s, es.foldlM (visit p reward same v) ⟨true, true⟩ = ok s ∧
      (s.maximum = true ↔ Dual P E p v) ∧ (s.fixed = true ↔ Flat P E p v) := by
  obtain ⟨s, run, ub, eq⟩ := fold_exact P (same := same) values p v es
  refine ⟨s, run, ub.trans ?_, eq.trans ?_⟩
  · exact ⟨fun h a b f => h _ ((edges a b).mpr f),
      fun h ⟨a,b⟩ f => h a b ((edges a b).mp f)⟩
  · constructor
    · intro h a b possible
      obtain ⟨e, back⟩ := (possible_iff hp a b).mp possible
      exact h (a,b) ((edges _ _).mpr e) ((blocks _ _).mpr ⟨.single e, back⟩)
    · rintro h ⟨a,b⟩ e block
      exact h a b ((possible_iff hp a b).mpr ⟨(edges _ _).mp e, ((blocks a b).mp block).2⟩)

include values hp edges blocks in
/-- Every genuine maximum admits a certificate in the extracted word size. -/
theorem maximum_iff_accepted (size : Fintype.card A ≤ 2^32) :
    (∀ q : A ≃ R, Fits E q → count P q ≤ count P p) ↔
      ∃ v : A → U32, ∃ s, es.foldlM (visit p reward same v) ⟨true, true⟩ = ok s ∧
        s.maximum = true := by
  constructor
  · intro best
    obtain ⟨u, range, dual⟩ := (count_maximum_bounded_iff P hp).mp best
    let v (a : A) : U32 := ⟨BitVec.ofNat 32 (u a).toNat⟩
    have hv (a : A) : ((v a).val : ℤ) = u a := by
      have bounds := range a
      change ((BitVec.ofNat 32 (u a).toNat).toNat : ℤ) = u a
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (u a).toNat < 2^32 by omega)]
      omega
    obtain ⟨s, run, valid, _⟩ := traversal_exact P values hp es edges blocks v
    refine ⟨v, s, run, valid.mpr ?_⟩
    intro a b edge
    simpa only [adjusted, hv] using dual a b edge
  · rintro ⟨v, s, run, yes⟩
    obtain ⟨t, check, valid, _⟩ := traversal_exact P values hp es edges blocks v
    obtain rfl := Result.ok.inj (run.symm.trans check)
    exact (count_maximum_iff P hp).mpr ⟨fun a => ((v a).val : ℤ), valid.mp yes⟩

include hp edges blocks in
theorem minimum_iff_accepted (size : Fintype.card A ≤ 2^32)
    (negative : ∀ a r, reward a r = ok (decide (¬ P a r))) :
    (∀ q : A ≃ R, Fits E q → count P p ≤ count P q) ↔
      ∃ v : A → U32, ∃ s, es.foldlM (visit p reward same v) ⟨true, true⟩ = ok s ∧
        s.maximum = true := by
  rw [← maximum_iff_accepted (fun a r => ¬ P a r) negative hp es edges blocks size]
  exact (count_minimum_iff P hp).trans (count_maximum_iff (fun a r => ¬ P a r) hp).symm

def Supported (E : A → R → Prop) (p : A ≃ R) (a b : A) : Prop :=
  ∃ q : A ≃ R, Fits E q ∧ q a = p b

include values hp edges blocks in
/-- A spanning forest of tight exchanges makes a failed equality
a witness of variability, independent of the chosen roots. -/
theorem fixed_iff (v : A → U32) (root : A → A)
    (component : ∀ a b, Supported E p a b → root a = root b)
    (reached : ∀ a, Relation.ReflTransGen (fun x y =>
      Supported E p x y ∧ adjusted P p v x y = (v y).val) (root a) a) :
    ∃ s, es.foldlM (visit p reward same v) ⟨true, true⟩ = ok s ∧
      (s.fixed = true ↔ ∀ q : A ≃ R, Fits E q → count P q = count P p) := by
  obtain ⟨s, run, _, check⟩ := traversal_exact P values hp es edges blocks v
  refine ⟨s, run, check.trans ?_⟩
  exact (propagation_iff (Supported E p) (fun a b => indicator P a (p b) - indicator P a (p a))
    root (fun a => ((v a).val : ℤ)) component reached).symm.trans (count_constant_iff P hp).symm

omit [Fintype A] in
include values in
private theorem kept_iff (v : A → U32) (a b : A) :
    (∃ s, visit p reward (fun _ _ => true) v ⟨true, true⟩ (a,b) = ok s ∧ s.fixed = true) ↔
      adjusted P p v a b = (v b).val := by
  simp [visit_exact P values]

include values in
/-- Keeping the tight edges retains exactly the pairings attaining this endpoint. -/
theorem given_iff {v : A → U32} (certified : Dual P E p v) {q : A ≃ R} (hq : Fits E q) :
    (∀ a, ∃ s, visit p reward (fun _ _ => true) v ⟨true, true⟩ (a, p.symm (q a)) = ok s ∧
      s.fixed = true) ↔ count P q = count P p := by
  rw [← Int.natCast_inj, ← total_indicator, ← total_indicator,
    tight_iff (p := p) (v := fun a => ((v a).val : ℤ)) hq certified]
  simp only [kept_iff P values, adjusted, Equiv.apply_symm_apply]

include hp in
/-- The lower endpoint is positive exactly when deleting the queried
pairs leaves a finite shortage. -/
theorem positive_iff [Fintype R] (least : ∀ q : A ≃ R, Fits E q → count P p ≤ count P q) :
    0 < count P p ↔ ∃ S T, TestimonyHall.Deficient (fun a r => E a r ∧ ¬ P a r) S T := by
  rw [← TestimonyHall.unavoidable_iff (C := E) ⟨p, hp⟩ P]
  have hit (q : A ≃ R) : 0 < count P q ↔ ∃ a, P a (q a) := by
    simp [count, Finset.card_pos, Finset.Nonempty]
  exact ⟨fun pos q hq => (hit q).mp (pos.trans_le (least q hq)), fun h => (hit p).mpr (h p hp)⟩

section Conditional

variable (claim : LabelPair) (positive : Bool) (action : A → U32) (route : R → U32)

abbrev Query (a : A) (r : R) := Selected claim positive (action a) (route r)

def Retained (E : A → R → Prop) (p : A ≃ R) (v : A → U32) (a : A) (r : R) : Prop :=
  E a r ∧ ∃ s, visit p (fun x y => count_pair claim (action x) (route y) positive)
    (fun _ _ => true) v ⟨true, true⟩ (a, p.symm r) = ok s ∧ s.fixed = true

local notation "Q" => Query claim positive action route
local notation "K" => Retained claim positive action route E p

include hp in
/-- Classifying a link after restricting to an endpoint answers a
conditional question about all the original feasible pairings. -/
theorem conditioned_link_exact {v : A → U32} (certified : Dual Q E p v)
    (a b : A) (admitted sameBlock isolated : Bool)
    (edge : admitted = true ↔ K v a (p b))
    (block : sameBlock = true ↔ SameBlock (K v) p a b)
    (single : isolated = true ↔ ∀ c, SameBlock (K v) p a c → c = a) :
    ∃ answer, assess_link admitted sameBlock isolated = ok answer ∧
      match answer with
      | .Excluded => ¬ ∃ q : A ≃ R, Fits E q ∧ count Q q = count Q p ∧ q a = p b
      | .Established => ∀ q : A ≃ R, Fits E q → count Q q = count Q p → q a = p b
      | .Open => (∃ q : A ≃ R, Fits E q ∧ count Q q = count Q p ∧ q a = p b) ∧
                 (∃ q : A ≃ R, Fits E q ∧ count Q q = count Q p ∧ q a ≠ p b) := by
  have worlds (q : A ≃ R) : Fits (K v) q ↔ Fits E q ∧ count Q q = count Q p := by
    have filter := fun (hq : Fits E q) =>
      given_iff Q (reward := fun x y => count_pair claim (action x) (route y) positive)
        (fun x y => count_pair_exact claim positive (action x) (route y)) certified hq
    constructor
    · intro h
      have hq : Fits E q := fun i => (h i).1
      exact ⟨hq, (filter hq).mp (fun i => (h i).2)⟩
    · rintro ⟨hq, eq⟩ i
      exact ⟨hq i, (filter hq).mpr eq i⟩
  obtain ⟨answer, run, exactness⟩ :=
    link_exact ((worlds p).mpr ⟨hp, rfl⟩) a b _ _ _ edge block single
  refine ⟨answer, run, ?_⟩
  cases answer <;> simpa only [ExactLink, worlds, and_assoc, and_imp] using exactness

/-- The column test in Rust counts each incident selected action once.
Transposing gives the row test. -/
def Uniform (S : A → Prop) (T : R → Prop) (E : A → R → Prop)
    [DecidablePred S] [DecidableRel E] : Prop :=
  ∀ r, T r →
    let xs := Finset.univ.filter S
    let hits := (xs.filter fun a => E a r).card
    hits = 0 ∨ hits = xs.card

variable [Fintype R] [DecidableRel E]

omit [Fintype R] in
private theorem agree {S : A → Prop} {T : R → Prop} [DecidablePred S]
    (uniform : Uniform S T E) (a b : A) (ha : S a) (hb : S b) (r : R) (hr : T r) :
    E a r ↔ E b r := by
  let xs := Finset.univ.filter S
  let ys := xs.filter fun i => E i r
  have atRow (x : A) (hx : S x) : x ∈ ys ↔ E x r := by simp [ys, xs, hx]
  rw [← atRow a ha, ← atRow b hb]
  rcases uniform r hr with none | all
  · rw [show ys = ∅ from Finset.card_eq_zero.mp none]
    simp
  · rw [show ys = xs from Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) all.ge]
    simp [xs, ha, hb]

include hp in
/-- Under either numerical test, two certified endpoints decide every
count. No uniformity outside the selected rectangle is required. -/
theorem interval_iff {q : A ≃ R} (hq : Fits E q) {lo hi : A → U32}
    (lower : Dual (Query claim false action route) E p lo)
    (upper : Dual (Query claim true action route) E q hi)
    (uniform : Uniform (fun a => claim.action = action a) (fun r => claim.route = route r) E ∨
      Uniform (fun r => claim.route = route r) (fun a => claim.action = action a) (fun r a => E a r))
    (k : ℕ) :
    (∃ t : A ≃ R, Fits E t ∧ count (Query claim true action route) t = k) ↔
      count (Query claim true action route) p ≤ k ∧
      k ≤ count (Query claim true action route) q := by
  let S := fun a => claim.action = action a
  let T := fun r => claim.route = route r
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(count_minimum_iff (fun a r => S a ∧ T r) hp).mpr ⟨fun i => ((lo i).val : ℤ), lower⟩ t ht,
           (count_maximum_iff (fun a r => S a ∧ T r) hq).mpr ⟨fun i => ((hi i).val : ℤ), upper⟩ t ht⟩
  · rintro ⟨small, large⟩
    rcases uniform with rows | cols
    · exact TestimonyInterval.count_interval_of_rows S T (agree rows) hp hq small large
    · exact TestimonyInterval.count_interval_of_columns S T (agree cols) hp hq small large

end Conditional

include hp in
/-- When can a count be imposed by deleting edges alone? The edges
appearing at that count must themselves admit an equality certificate. -/
theorem restriction_iff :
    (∃ K : A → R → Prop, (∀ a r, K a r → E a r) ∧
      ∀ q : A ≃ R, Fits K q ↔ Fits E q ∧ count P q = count P p) ↔
      ∃ v : A → ℤ, ∀ a b, (∃ q : A ≃ R, Fits E q ∧ count P q = count P p ∧ q a = p b) →
        v a + (indicator P a (p b) - indicator P a (p a)) = v b := by
  constructor
  · rintro ⟨K, _, retain⟩
    obtain ⟨v, tight⟩ := (count_constant_iff P ((retain p).mpr ⟨hp, rfl⟩)).mp
      (fun q hq => ((retain q).mp hq).2)
    refine ⟨v, ?_⟩
    rintro a b ⟨q, hq, eq, hit⟩
    exact tight a b ⟨q, (retain q).mpr ⟨hq, eq⟩, hit⟩
  · rintro ⟨v, tight⟩
    let K := fun a r => ∃ q : A ≃ R, Fits E q ∧ count P q = count P p ∧ q a = r
    have sub : ∀ a r, K a r → E a r := by rintro a _ ⟨q, hq, _, rfl⟩; exact hq a
    have hk : Fits K p := fun a => ⟨p, hp, rfl, rfl⟩
    have fixed := (count_constant_iff P hk).mpr ⟨v, by
      rintro a b ⟨q, hq, hit⟩
      exact tight a b (hit ▸ (show K a (q a) from hq a))⟩
    exact ⟨K, sub, fun q => ⟨fun hq => ⟨fun a => sub a _ (hq a), fixed q hq⟩,
      fun ⟨hq, eq⟩ a => ⟨q, hq, eq, rfl⟩⟩⟩

/-- Swap one selected and one unselected route in either of two
disjoint ways. Keeping both accounts also keeps the identity. -/
theorem interior_obstruction :
    let hit := fun a r : Fin 4 => a < 2 ∧ r < 2
    ¬ ∃ K : Fin 4 → Fin 4 → Prop, ∀ q : Equiv.Perm (Fin 4), Fits K q ↔ count hit q = 1 := by
  intro hit
  rintro ⟨K, all⟩
  have left := (all (Equiv.swap 0 2)).mpr (by unfold hit; decide)
  have right := (all (Equiv.swap 1 3)).mpr (by unfold hit; decide)
  have keep : Fits K (Equiv.refl _) := by
    intro a
    by_cases h : a = 0 ∨ a = 2
    · simpa only [Equiv.swap_apply_of_ne_of_ne (show a ≠ 1 by omega)
        (show a ≠ 3 by omega), Equiv.refl_apply] using right a
    · simpa only [Equiv.swap_apply_of_ne_of_ne (not_or.mp h).1 (not_or.mp h).2,
        Equiv.refl_apply] using left a
  exact (show count hit (Equiv.refl _) ≠ 1 by unfold hit; decide) ((all _).mp keep)

/-- info: 'Ethos.Verification.TestimonyReadings.link_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms link_exact

/-- info: 'Ethos.Verification.TestimonyReadings.audit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms audit_exact

/-- info: 'Ethos.Verification.TestimonyReadings.count_pair_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms count_pair_exact

/-- info: 'Ethos.Verification.TestimonyReadings.traversal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms traversal_exact

/-- info: 'Ethos.Verification.TestimonyReadings.maximum_iff_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maximum_iff_accepted

/-- info: 'Ethos.Verification.TestimonyReadings.minimum_iff_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimum_iff_accepted

/-- info: 'Ethos.Verification.TestimonyReadings.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixed_iff

/-- info: 'Ethos.Verification.TestimonyReadings.given_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms given_iff

/-- info: 'Ethos.Verification.TestimonyReadings.positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive_iff

/-- info: 'Ethos.Verification.TestimonyReadings.conditioned_link_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conditioned_link_exact

/-- info: 'Ethos.Verification.TestimonyReadings.interval_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interval_iff

/-- info: 'Ethos.Verification.TestimonyReadings.restriction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restriction_iff

/-- info: 'Ethos.Verification.TestimonyReadings.interior_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interior_obstruction
end Ethos.Verification.TestimonyReadings
