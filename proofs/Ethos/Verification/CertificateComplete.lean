import Ethos.Verification.RankPolicy

open Aeneas Aeneas.Std Result

/-!
# Positive completeness of the certificate checker modulo capacity (RQ32)

`Certificate.check_post` derives the obligations of RQ18 §5 from acceptance;
this module proves the converse for the certificates the rank selector
induces, over the extracted checker. RQ32 §11's package, in the checker's
terms:

* `check_accept`: a shaped certificate satisfying the semantic node
  conditions (`Semantic`) and the height equation (`HeightOK`) against
  intended families and heights is accepted in DAG mode at the root's
  intended height; one acceptance lemma per checker loop (`slots_accept`,
  `validate_accept`, `branch_accept`, `forward_accept`, `backward_accept`),
  each the mirror of a `*_post` lemma;
* `Support`, `Enumeration`, `encode`: the selected support of a start
  (`RankPolicy.selectInput` successors, goals not expanded) and its
  serialization by non-increasing rank, start first, 255 in impossible
  slots, blank stops past the active count;
* `rank_support_certificate` (P1): the encoding meets every node condition,
  with the enumerated families and their ranks;
* `serialize_exact_accepts`: the shipped checker accepts the encoding at
  height the start's rank;
* `positive_complete_with_support` (P2): a winning start whose support has
  at most 64 families has an accepted certificate with active count the
  support's cardinality and height its rank; `rank_le_support`: the support
  holds at least rank + 1 families;
* `height_minimal`: every accepted certificate has height at least the
  start's rank. Node count is not minimal (`longer_accepted`);
* kernel fixtures: the rank DAGs of the sixteen contexts' representative
  winning starts and the two height-4 witnesses.

Every checker guard is discharged, none weakened: payload, index bound,
reachability, nonemptiness, exact joins, totality of a round, the height
overflow (from `rank + index + 1 ≤ used`) and padding, which the checker
never reads. Not established here: the uniform statement over all families
(it needs the support of every winning start bounded by 64, a catalogue the
kernel cannot evaluate over 2^27 - 1 families). Source equivalence is proved
over the extracted bodies in `MarginalTransport` (RQ40), which carries these
certificates across the current marginal, so RQ32's reference equations are
not needed.
-/

namespace Ethos.Verification.CertificateComplete

open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence
open Ethos.Verification.RegimeFamily
open Ethos.Verification.Certificate
open Ethos.Verification.RankPolicy

/-! ## Acceptance from the semantic node conditions

The converse of `check_post`, for DAG mode: a certificate whose active nodes
carry an intended family `F` and an intended height `R` satisfying the node
conditions below is accepted at height `R 0`. -/

theorem slots_accept (children : Array U8 18#usize) (used : U8)
    (bounded : ∀ q < 18, children.val.getD q 255#u8 = 255#u8 ∨
      (children.val.getD q 255#u8).val < used.val) :
    ∀ n (slot : U8), slot.val + n = 18 →
      delayed_evidence.slots_bounded children used slot = ok none := by
  intro n
  induction n with
  | zero =>
    intro slot sum
    rw [slots_unfold]; unfold slotsB
    have late : slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp [late]
  | succ n ih =>
    intro slot sum
    rw [slots_unfold]; unfold slotsB
    have early : ¬ slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp only [early, if_false, getF_of_lt (a := children) (k := slot.val)
      (by rw [len18]; omega) 255#u8, bind_tc_ok]
    obtain ⟨i1, added, i1v⟩ := u8_succ slot (by omega)
    rcases bounded slot.val (by omega) with absent | small
    · simp only [absent, bne_self_eq_false, Bool.false_eq_true, if_false, added, bind_tc_ok]
      exact ih i1 (by omega)
    · have big : ¬ children.val.getD slot.val 255#u8 >= used := by rw [u8_ge]; omega
      by_cases present : children.val.getD slot.val 255#u8 = 255#u8
      · simp only [present, bne_self_eq_false, Bool.false_eq_true, if_false, added, bind_tc_ok]
        exact ih i1 (by omega)
      · have ne : (children.val.getD slot.val 255#u8 != 255#u8) = true := by simpa using present
        simp only [ne, if_true, big, if_false, added, bind_tc_ok]
        exact ih i1 (by omega)

theorem absent_accept (children : Array U8 18#usize)
    (absent : ∀ q < 18, children.val.getD q 255#u8 = 255#u8) :
    ∀ n (slot : U8), slot.val + n = 18 → delayed_evidence.all_absent children slot = ok true := by
  intro n
  induction n with
  | zero =>
    intro slot sum
    rw [absent_unfold]; unfold absentB
    have late : slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp [late]
  | succ n ih =>
    intro slot sum
    rw [absent_unfold]; unfold absentB
    have early : ¬ slot >= 18#u8 := by rw [u8_ge]; simp; omega
    obtain ⟨i1, added, i1v⟩ := u8_succ slot (by omega)
    simp only [early, if_false, getF_of_lt (a := children) (k := slot.val)
      (by rw [len18]; omega) 255#u8, bind_tc_ok, absent slot.val (by omega), bne_self_eq_false,
      Bool.false_eq_true, added]
    exact ih i1 (by omega)

/-- The payload and index conditions `validate` checks of one active node. -/
def Shaped (cert : delayed_evidence.Certificate) (k : Nat) : Prop :=
  ((nodeAt cert k).kind = .Stop → (nodeAt cert k).input = none) ∧
  ((nodeAt cert k).kind = .Act → (nodeAt cert k).claim = .Regime .Frozen) ∧
  ∀ q < 18, childAt (nodeAt cert k) q = 255#u8 ∨ (childAt (nodeAt cert k) q).val < cert.used.val

theorem validate_accept (cert : delayed_evidence.Certificate) (cap : cert.used.val ≤ 64)
    (shaped : ∀ k < cert.used.val, Shaped cert k) :
    ∀ n (index : U8), index.val + n = cert.used.val →
      delayed_evidence.validate cert index = ok none := by
  intro n
  induction n with
  | zero =>
    intro index sum
    rw [validate_unfold]; unfold validateB
    have late : index >= cert.used := by rw [u8_ge]; omega
    simp [late]
  | succ n ih =>
    intro index sum
    rw [validate_unfold]; unfold validateB
    have early : ¬ index >= cert.used := by rw [u8_ge]; omega
    obtain ⟨i1, added, i1v⟩ := u8_succ index (by have := u8_bound cert.used; omega)
    simp only [early, if_false, getF_of_lt (a := cert.nodes) (k := index.val)
      (by rw [len64]; omega) blankNode, bind_tc_ok]
    have nodeIs : cert.nodes.val.getD index.val blankNode = nodeAt cert index.val := rfl
    rw [nodeIs]
    obtain ⟨stopIn, actClaim, bounded⟩ := shaped index.val (by omega)
    have slots := slots_accept (nodeAt cert index.val).children cert.used bounded 18 0#u8 (by simp)
    have rest := ih i1 (by omega)
    revert stopIn actClaim slots
    cases (nodeAt cert index.val).kind <;> intro stopIn actClaim slots
    · simp only [stopIn rfl, slots, added, bind_tc_ok, rest]
    · simp only [actClaim rfl, delayed_evidence.canonical_claim, bind_tc_ok, if_true, slots,
        added, rest]

/-- An accepted act node against intended families `F`: an impossible report
    has no child, a possible one a later active child whose intended family is
    its successor, and some report is possible. -/
def ActOK (ctx : Context) (cert : delayed_evidence.Certificate) (F : Nat → Family) (k : Nat) :
    Prop :=
  (∀ q < 18, match succ ctx.row ctx.interface (F k) (nodeAt cert k).input q with
    | none => childAt (nodeAt cert k) q = 255#u8
    | some next => childAt (nodeAt cert k) q ≠ 255#u8 ∧ k < (childAt (nodeAt cert k) q).val ∧
        (childAt (nodeAt cert k) q).val < cert.used.val ∧ F (childAt (nodeAt cert k) q).val = next) ∧
  ∃ q < 18, succ ctx.row ctx.interface (F k) (nodeAt cert k).input q ≠ none

/-- An accepted stop node: no child, and an allowed claim true of its family. -/
def StopOK (ctx : Context) (cert : delayed_evidence.Certificate) (F : Nat → Family) (k : Nat) :
    Prop :=
  (∀ q < 18, childAt (nodeAt cert k) q = 255#u8) ∧ allowedB ctx.goal (nodeAt cert k).claim = true ∧
    holdsB (nodeAt cert k).claim (F k) = true

/-- The semantic node conditions: every active node's intended family is
    nonempty, every stop and act node is accepted against `F`, and every node
    past the root is a child of an earlier act node. -/
structure Semantic (ctx : Context) (cert : delayed_evidence.Certificate) (F : Nat → Family) :
    Prop where
  nonempty : ∀ k < cert.used.val, nonemptyB (F k) = true
  stops : ∀ k < cert.used.val, (nodeAt cert k).kind = .Stop → StopOK ctx cert F k
  acts : ∀ k < cert.used.val, (nodeAt cert k).kind = .Act → ActOK ctx cert F k
  reached : ∀ j < cert.used.val, 0 < j → ∃ p < j, (nodeAt cert p).kind = .Act ∧
    ∃ q < 18, childAt (nodeAt cert p) q ≠ 255#u8 ∧ (childAt (nodeAt cert p) q).val = j

/-- The scratch invariant of exact joins: a seen node is active and its
    scratch is its intended family. -/
def Sound (cert : delayed_evidence.Certificate) (F : Nat → Family) (s : Scratch) : Prop :=
  ∀ j, seenAt s j = true → j < cert.used.val ∧ exactAt s j = F j

theorem branch_accept (ctx : Context) (cert : delayed_evidence.Certificate) (F : Nat → Family)
    (cap : cert.used.val ≤ 64) (index : U8) (act : ActOK ctx cert F index.val) :
    ∀ n (slot : U8) (s : Scratch), slot.val + n = 18 → Sound cert F s →
      ∃ s' p, delayed_evidence.branch ctx .Dag index (F index.val) (nodeAt cert index.val) slot s =
          ok (.Continue s' p) ∧ Sound cert F s' ∧
        (∀ j, seenAt s j = true → seenAt s' j = true) ∧
        (∀ q, slot.val ≤ q → q < 18 → childAt (nodeAt cert index.val) q ≠ 255#u8 →
          seenAt s' (childAt (nodeAt cert index.val) q).val = true) ∧
        ((∃ q, slot.val ≤ q ∧ q < 18 ∧
          succ ctx.row ctx.interface (F index.val) (nodeAt cert index.val).input q ≠ none) →
          p = true) := by
  intro n
  induction n with
  | zero =>
    intro slot s sum sound
    rw [branch_unfold]; unfold branchB
    have late : slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp only [late, if_true]
    exact ⟨s, false, rfl, sound, fun j h => h, fun q l u => by omega,
      fun ⟨q, l, u, _⟩ => by omega⟩
  | succ n ih =>
    intro slot s sum sound
    have small : slot.val < 18 := by omega
    rw [branch_unfold]; unfold branchB
    have early : ¬ slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp only [early, if_false, children_get _ slot.val small, bind_tc_ok]
    obtain ⟨i1, added, i1v⟩ := u8_succ slot (by omega)
    have slotOK := act.1 slot.val small
    generalize hnode : nodeAt cert index.val = node at slotOK ih ⊢
    cases hsucc : succ ctx.row ctx.interface (F index.val) node.input slot.val with
    | none =>
      rw [hsucc] at slotOK
      simp only [slotOK, bne_self_eq_false, Bool.false_eq_true, if_false, added, bind_tc_ok]
      obtain ⟨s1, p1, run, sound1, mono, seen, possible⟩ := ih i1 s (by omega) sound
      simp only [run, bind_tc_ok]
      refine ⟨s1, p1, rfl, sound1, mono, fun q l u ne => ?_, fun ⟨q, l, u, ne⟩ => ?_⟩
      · by_cases e : q = slot.val
        · subst e; exact absurd slotOK ne
        · exact seen q (by omega) u ne
      · by_cases e : q = slot.val
        · subst e; exact absurd hsucc ne
        · exact possible ⟨q, by omega, u, ne⟩
    | some next =>
      rw [hsucc] at slotOK
      obtain ⟨present, later, active, intended⟩ := slotOK
      generalize hc : childAt node slot.val = c at present later active intended
      have notBackward : ¬ c <= index := by rw [u8_le]; omega
      have inside : c.val < 64 := by omega
      simp only [present, if_false, notBackward, getF_of_lt (a := s.seen) (k := c.val)
        (by rw [len64]; exact inside) false, bind_tc_ok]
      by_cases seenC : s.seen.val.getD c.val false = true
      · have same : s.exact.val.getD c.val zeroFamily = next := by
          have := (sound c.val seenC).2; unfold exactAt at this; rw [this, intended]
        simp only [seenC, if_true, getF_of_lt (a := s.exact) (k := c.val)
          (by rw [len64]; exact inside) zeroFamily, bind_tc_ok, same, decide_true, added]
        obtain ⟨s1, p1, run, sound1, mono, seen, _⟩ := ih i1 s (by omega) sound
        simp only [run, bind_tc_ok]
        refine ⟨s1, true, rfl, sound1, mono, fun q l u ne => ?_, fun _ => rfl⟩
        by_cases e : q = slot.val
        · subst e; rw [hc]; exact mono _ seenC
        · exact seen q (by omega) u ne
      · simp only [seenC, Bool.false_eq_true, if_false, setF_of_lt (a := s.exact)
          (by rw [len64]; exact inside), setF_of_lt (a := s.seen) (by rw [len64]; exact inside),
          added, bind_tc_ok]
        generalize hs2 : (⟨⟨s.exact.val.set c.val next, _⟩, ⟨s.seen.val.set c.val true, _⟩⟩ :
          Scratch) = s2
        have seen2 : ∀ j, seenAt s2 j = if j = c.val then true else seenAt s j := by
          intro j; rw [← hs2]; simp only [seenAt]
          exact getD_set _ _ _ _ _ (by rw [len64]; exact inside)
        have exact2 : ∀ j, exactAt s2 j = if j = c.val then next else exactAt s j := by
          intro j; rw [← hs2]; simp only [exactAt]
          exact getD_set _ _ _ _ _ (by rw [len64]; exact inside)
        have sound2 : Sound cert F s2 := by
          intro j hj
          rw [seen2] at hj
          by_cases e : j = c.val
          · subst e; rw [exact2]; simp only [if_true]; exact ⟨active, intended.symm⟩
          · simp only [e, if_false] at hj; rw [exact2]; simp only [e, if_false]; exact sound j hj
        have mono2 : ∀ j, seenAt s j = true → seenAt s2 j = true := by
          intro j hj; rw [seen2]; split <;> simp [hj]
        obtain ⟨s1, p1, run, sound1, mono, seen, _⟩ := ih i1 s2 (by omega) sound2
        simp only [run, bind_tc_ok]
        refine ⟨s1, true, rfl, sound1, fun j hj => mono j (mono2 j hj), fun q l u ne => ?_,
          fun _ => rfl⟩
        by_cases e : q = slot.val
        · subst e; rw [hc]; exact mono _ (by rw [seen2]; simp)
        · exact seen q (by omega) u ne

/-- The reach invariant of the forward pass before `index`: the root is seen,
    and so is every present child of every earlier act node. -/
def Reach (cert : delayed_evidence.Certificate) (index : Nat) (s : Scratch) : Prop :=
  seenAt s 0 = true ∧ ∀ p < index, (nodeAt cert p).kind = .Act → ∀ q < 18,
    childAt (nodeAt cert p) q ≠ 255#u8 → seenAt s (childAt (nodeAt cert p) q).val = true

theorem forward_accept (ctx : Context) (cert : delayed_evidence.Certificate) (F : Nat → Family)
    (cap : cert.used.val ≤ 64) (semantic : Semantic ctx cert F) :
    ∀ n (index : U8) (s : Scratch), index.val + n = cert.used.val → Sound cert F s →
      Reach cert index.val s → delayed_evidence.forward cert none ctx .Dag index s = ok none := by
  intro n
  induction n with
  | zero =>
    intro index s sum _ _
    rw [forward_unfold]; unfold forwardB
    have late : index >= cert.used := by rw [u8_ge]; omega
    simp [late]
  | succ n ih =>
    intro index s sum sound reach
    have small : index.val < cert.used.val := by omega
    obtain ⟨i1, added, i1v⟩ := u8_succ index (by omega)
    rw [forward_unfold]; unfold forwardB
    have early : ¬ index >= cert.used := by rw [u8_ge]; omega
    have seenIndex : seenAt s index.val = true := by
      by_cases zero : index.val = 0
      · rw [zero]; exact reach.1
      · obtain ⟨p, lp, kind, q, hq, ne, eq⟩ := semantic.reached index.val small (by omega)
        rw [← eq]; exact reach.2 p lp kind q hq ne
    have exactIndex : exactAt s index.val = F index.val := (sound _ seenIndex).2
    have seenGet : s.seen.val.getD index.val false = true := seenIndex
    have exactGet : s.exact.val.getD index.val zeroFamily = F index.val := exactIndex
    simp only [early, if_false, getF_of_lt (a := s.seen) (k := index.val) (by rw [len64]; omega)
      false, getF_of_lt (a := s.exact) (k := index.val) (by rw [len64]; omega) zeroFamily,
      bind_tc_ok, seenGet, exactGet, if_true, semantic.nonempty _ small]
    unfold visitB
    simp only [getF_of_lt (a := cert.nodes) (k := index.val) (by rw [len64]; omega) blankNode,
      bind_tc_ok]
    have nodeIs : cert.nodes.val.getD index.val blankNode = nodeAt cert index.val := rfl
    rw [nodeIs]
    cases kind : (nodeAt cert index.val).kind with
    | Stop =>
      obtain ⟨absent, allowed, holds⟩ := semantic.stops _ small kind
      simp only [absent_accept _ absent 18 0#u8 (by simp), allowed, holds, Bool.and_self,
        if_true, added, bind_tc_ok]
      refine ih i1 s (by omega) sound ⟨reach.1, fun p lp pk q hq ne => ?_⟩
      by_cases e : p = index.val
      · subst e; rw [kind] at pk; cases pk
      · exact reach.2 p (by omega) pk q hq ne
    | Act =>
      have act := semantic.acts _ small kind
      obtain ⟨s1, p1, run, sound1, mono, seen, possible⟩ :=
        branch_accept ctx cert F cap index act 18 0#u8 s (by simp) sound
      obtain ⟨q0, hq0, ne0⟩ := act.2
      have p1true := possible ⟨q0, by simp, hq0, ne0⟩
      subst p1true
      simp only [delayed_evidence.permitted, bind_tc_ok, if_true, run, added]
      refine ih i1 s1 (by omega) sound1 ⟨mono _ reach.1, fun p lp pk q hq ne => ?_⟩
      by_cases e : p = index.val
      · subst e; exact seen q (by simp) hq ne
      · exact mono _ (reach.2 p (by omega) pk q hq ne)

private theorem highest_total (node : Node) (height : Array U8 64#usize)
    (bounded : ∀ q < 18, childAt node q ≠ 255#u8 → (childAt node q).val < 64) :
    ∀ n (slot best : U8), slot.val + n = 18 →
      ∃ r, delayed_evidence.highest node.children height slot best = ok r := by
  intro n
  induction n with
  | zero =>
    intro slot best sum
    rw [highest_unfold]; unfold highestB
    have late : slot >= 18#u8 := by rw [u8_ge]; simp; omega
    simp [late]
  | succ n ih =>
    intro slot best sum
    have small : slot.val < 18 := by omega
    rw [highest_unfold]; unfold highestB
    have early : ¬ slot >= 18#u8 := by rw [u8_ge]; simp; omega
    obtain ⟨i1, added, i1v⟩ := u8_succ slot (by omega)
    simp only [early, if_false, children_get node slot.val small, bind_tc_ok, added]
    by_cases present : childAt node slot.val = 255#u8
    · simp only [present, bne_self_eq_false, Bool.false_eq_true, if_false, bind_tc_ok]
      exact ih i1 best (by omega)
    · have ne : (childAt node slot.val != 255#u8) = true := by simpa using present
      have inside := bounded _ small present
      simp only [ne, if_true, getF_of_lt (a := height) (k := (childAt node slot.val).val)
        (by rw [len64]; exact inside) 0#u8, bind_tc_ok]
      split
      · exact ih i1 _ (by omega)
      · exact ih i1 best (by omega)

/-- The intended height equation: a stop at 0, an act at one more than its
    highest child, which some child attains, and below the active count. -/
def HeightOK (cert : delayed_evidence.Certificate) (R : Nat → Nat) (k : Nat) : Prop :=
  match (nodeAt cert k).kind with
  | .Stop => R k = 0
  | .Act => R k < cert.used.val ∧
      (∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 → R (childAt (nodeAt cert k) q).val + 1 ≤ R k) ∧
      ∃ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 ∧ R (childAt (nodeAt cert k) q).val + 1 = R k

theorem backward_accept (cert : delayed_evidence.Certificate) (R : Nat → Nat)
    (cap : cert.used.val ≤ 64) (positive : 0 < cert.used.val)
    (bounded : ∀ k < cert.used.val, ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
      (childAt (nodeAt cert k) q).val < cert.used.val)
    (later : ∀ k < cert.used.val, ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
      k < (childAt (nodeAt cert k) q).val)
    (heights : ∀ k < cert.used.val, HeightOK cert R k) :
    ∀ (remaining : U8) (height : Array U8 64#usize), remaining.val ≤ cert.used.val →
      (∀ j, remaining.val ≤ j → j < cert.used.val → heightAt height j = R j) →
      ∃ v, delayed_evidence.backward cert remaining height = ok (.Accepted v) ∧ v.val = R 0 := by
  intro remaining
  induction hr : remaining.val generalizing remaining with
  | zero =>
    intro height le inv
    rw [backward_unfold]; unfold backwardB
    have zero : remaining = 0#u8 := by rw [u8_eq]; simp [hr]
    simp only [zero, ↓reduceIte, getF_of_lt (a := height) (k := 0) (by rw [len64]; omega) 0#u8,
      bind_tc_ok]
    exact ⟨_, rfl, inv 0 (by omega) positive⟩
  | succ m ih =>
    intro height le inv
    rw [backward_unfold]; unfold backwardB
    have nonzero : ¬ remaining = 0#u8 := by rw [u8_eq]; simp [hr]
    obtain ⟨index, sub, indexv⟩ := u8_pred remaining (by omega)
    have inside : index.val < cert.used.val := by omega
    simp only [nonzero, ↓reduceIte, sub, bind_tc_ok, getF_of_lt (a := cert.nodes) (k := index.val)
      (by rw [len64]; omega) blankNode]
    have nodeIs : cert.nodes.val.getD index.val blankNode = nodeAt cert index.val := rfl
    rw [nodeIs]
    have frame : ∀ (v : U8) k, index.val < k →
        heightAt ⟨height.val.set index.val v, by have := height.property; simp [*]⟩ k =
          heightAt height k := by
      intro v k lk
      unfold heightAt
      rw [getD_set _ _ _ _ _ (by rw [len64]; omega)]
      simp [show k ≠ index.val by omega]
    have atIndex : ∀ (v : U8), heightAt ⟨height.val.set index.val v,
        by have := height.property; simp [*]⟩ index.val = v.val := by
      intro v; unfold heightAt; rw [getD_set _ _ _ _ _ (by rw [len64]; omega)]; simp
    have equation := heights _ inside
    unfold HeightOK at equation
    cases kind : (nodeAt cert index.val).kind with
    | Stop =>
      rw [kind] at equation
      simp only [setF_of_lt (a := height) (k := index.val) (by rw [len64]; omega), bind_tc_ok]
      refine ih index (by omega) _ (by omega) fun j l u => ?_
      by_cases e : j = index.val
      · subst e; rw [atIndex, equation]; rfl
      · rw [frame _ _ (by omega)]; exact inv j (by omega) u
    | Act =>
      rw [kind] at equation
      obtain ⟨below, all, ⟨qt, hqt, net, tight⟩⟩ := equation
      have nodeBound : ∀ q < 18, childAt (nodeAt cert index.val) q ≠ 255#u8 →
          (childAt (nodeAt cert index.val) q).val < 64 := by
        intro q hq ne; have := bounded _ inside q hq ne; omega
      obtain ⟨b, best⟩ := highest_total _ height nodeBound 18 0#u8 0#u8 (by simp)
      obtain ⟨_, allLe, which⟩ :=
        highest_post (nodeAt cert index.val) height nodeBound 18 0#u8 0#u8 b (by simp) best
      have childHeight : ∀ q < 18, childAt (nodeAt cert index.val) q ≠ 255#u8 →
          heightAt height (childAt (nodeAt cert index.val) q).val =
            R (childAt (nodeAt cert index.val) q).val :=
        fun q hq ne => inv _ (by have := later _ inside q hq ne; omega) (bounded _ inside q hq ne)
      have value : b.val + 1 = R index.val := by
        have upper : b.val + 1 ≤ R index.val := by
          rcases which with zero | ⟨q, _, hq, ne, eq⟩
          · subst zero; simp; omega
          · rw [eq, childHeight q hq ne]; exact all q hq ne
        have lower := allLe qt (by simp) hqt net
        rw [childHeight qt hqt net] at lower
        omega
      obtain ⟨top, sub1, topv⟩ := u8_pred cert.used (by omega)
      have notOver : ¬ b >= top := by rw [u8_ge]; omega
      obtain ⟨b1, added, b1v⟩ := u8_succ b (by omega)
      simp only [best, bind_tc_ok, sub1, notOver, ↓reduceIte, added,
        setF_of_lt (a := height) (k := index.val) (by rw [len64]; omega)]
      refine ih index (by omega) _ (by omega) fun j l u => ?_
      by_cases e : j = index.val
      · subst e; rw [atIndex]; omega
      · rw [frame _ _ (by omega)]; exact inv j (by omega) u

/-- **Acceptance from the node conditions**, the converse of `check_post` in
    DAG mode: a shaped certificate whose active nodes satisfy the semantic
    conditions against intended families `F` rooted at the start, and the
    height equation against `R`, is accepted by the shipped checker at height
    `R 0`. -/
theorem check_accept (cert : delayed_evidence.Certificate) (ctx : Context) (start : Family)
    (F : Nat → Family) (R : Nat → Nat) (positive : 0 < cert.used.val) (cap : cert.used.val ≤ 64)
    (shaped : ∀ k < cert.used.val, Shaped cert k) (root : F 0 = start)
    (semantic : Semantic ctx cert F) (heights : ∀ k < cert.used.val, HeightOK cert R k) :
    ∃ v, delayed_evidence.check_positive cert ctx .Dag start = ok (.Accepted v) ∧ v.val = R 0 := by
  simp only [delayed_evidence.check_positive]
  rw [check_unfold]; unfold checkB
  have nonzero : ¬ cert.used = 0#u8 := by rw [u8_eq]; simp; omega
  have small : ¬ cert.used > 64#u8 := by rw [u8_gt]; simp; omega
  have started : nonemptyB start = true := root ▸ semantic.nonempty 0 positive
  simp only [nonzero, small, ↓reduceIte, validate_accept cert cap shaped cert.used.val 0#u8
    (by simp), bind_tc_ok, started, setF_of_lt (a := repeatF false) (k := 0) (by simp [repeatF])]
  generalize hinit : (⟨repeatF start, ⟨(repeatF false).val.set 0 true, _⟩⟩ : Scratch) = init
  have initSeen : ∀ j, seenAt init j = decide (j = 0) := by
    intro j; rw [← hinit]; unfold seenAt
    rw [getD_set _ _ _ _ _ (by simp [repeatF])]
    by_cases e : j = 0
    · simp [e]
    · simp only [e, if_false, decide_false]
      show (List.replicate 64 false).getD j false = false
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  have initExact : exactAt init 0 = start := by
    rw [← hinit]; simp [exactAt, repeatF]
  have sound : Sound cert F init := by
    intro j hj
    rw [initSeen] at hj
    have zero : j = 0 := by simpa using hj
    subst zero
    exact ⟨positive, by rw [initExact, root]⟩
  have reach : Reach cert 0 init := ⟨by rw [initSeen]; simp, fun p lp => by omega⟩
  rw [forward_accept ctx cert F cap semantic cert.used.val 0#u8 init (by simp) sound reach]
  simp only [bind_tc_ok]
  have nodeCases : ∀ k < cert.used.val, ∀ q < 18, childAt (nodeAt cert k) q ≠ 255#u8 →
      k < (childAt (nodeAt cert k) q).val ∧ (childAt (nodeAt cert k) q).val < cert.used.val := by
    intro k hk q hq ne
    cases kind : (nodeAt cert k).kind with
    | Stop => exact absurd ((semantic.stops k hk kind).1 q hq) ne
    | Act =>
      have slot := (semantic.acts k hk kind).1 q hq
      split at slot
      · exact absurd slot ne
      · exact ⟨slot.2.1, slot.2.2.1⟩
  exact backward_accept cert R cap positive (fun k hk q hq ne => (nodeCases k hk q hq ne).2)
    (fun k hk q hq ne => (nodeCases k hk q hq ne).1) heights cert.used (repeatF 0#u8) (le_refl _)
    (fun j l u => by omega)

/-! ## The selected support and its encoding -/

/-- The selected support of a start (RQ32 §3.2): the least set holding the
    start and every possible successor of the selected input at each member
    off the goal set; goals are not expanded. -/
inductive Support (ctx : Context) (start : Family) : Family → Prop
  | root : Support ctx start start
  | step {family next : Family} {q : Nat} : Support ctx start family → ¬ GoalSet ctx family →
      q < 18 → succ ctx.row ctx.interface family (selectInput ctx family) q = some next →
      Support ctx start next

theorem support_ranked {ctx : Context} {start : Family} {n : Nat} (winning : W ctx n start)
    {family : Family} (member : Support ctx start family) : W ctx (rank ctx family) family := by
  induction member with
  | root => exact (rank_spec winning).1
  | step _ open' hq e ih => exact (rank_spec (select_input_decreases ih open' hq e).1).1

/-- Every member but the start has strictly smaller rank. -/
theorem support_below {ctx : Context} {start : Family} {n : Nat} (winning : W ctx n start)
    {family : Family} (member : Support ctx start family) :
    family = start ∨ rank ctx family < rank ctx start := by
  induction member with
  | root => exact Or.inl rfl
  | step prior open' hq e ih =>
    have lower := (select_input_decreases (support_ranked winning prior) open' hq e).2
    right; rcases ih with same | less
    · rw [same] at lower; exact lower
    · omega

/-- A serialization order of the support: duplicate-free, exactly the
    support, the start first, rank non-increasing, within capacity. -/
structure Enumeration (ctx : Context) (start : Family) (L : List Family) : Prop where
  nodup : L.Nodup
  exact : ∀ family, family ∈ L ↔ Support ctx start family
  first : L[0]? = some start
  sorted : L.Pairwise (fun a b => rank ctx b ≤ rank ctx a)
  fits : L.length ≤ 64

/-- A one-byte index; 255 past the byte range. -/
def toU8 (k : Nat) : U8 :=
  if h : k < 256 then UScalar.ofNatCore k (by simp only [UScalarTy.numBits]; omega) else 255#u8

private theorem toU8_val {k : Nat} (h : k < 256) : (toU8 k).val = k := by
  simp [toU8, h]

/-- The child slot `q` of a family's act node: the successor's position in
    the order, or 255 for an impossible report. -/
noncomputable def childSlot (ctx : Context) (L : List Family) (family : Family) (q : Nat) : U8 :=
  match succ ctx.row ctx.interface family (selectInput ctx family) q with
  | none => 255#u8
  | some next => toU8 (L.idxOf next)

open Classical in
/-- A goal family is a stop with the selected claim; any other an act with
    the selected input and the canonical claim. -/
noncomputable def encodeNode (ctx : Context) (L : List Family) (family : Family) : Node :=
  if GoalSet ctx family then ⟨.Stop, none, selectClaim ctx family, ⟨List.replicate 18 255#u8, by simp⟩⟩
  else ⟨.Act, selectInput ctx family, .Regime .Frozen,
    ⟨(List.range 18).map (childSlot ctx L family), by simp⟩⟩

/-- The serialized certificate: one node per family in order, blank stops
    past the active count. -/
noncomputable def encode (ctx : Context) (L : List Family) (fits : L.length ≤ 64) :
    delayed_evidence.Certificate :=
  ⟨⟨L.map (encodeNode ctx L) ++ List.replicate (64 - L.length) blankNode, by simp; omega⟩,
    UScalar.ofNatCore L.length (by simp only [UScalarTy.numBits]; omega)⟩

private theorem encode_used (ctx : Context) (L : List Family) (fits : L.length ≤ 64) :
    (encode ctx L fits).used.val = L.length := by
  simp [encode]

private theorem encode_node (ctx : Context) (L : List Family) (fits : L.length ≤ 64) {k : Nat}
    (hk : k < L.length) :
    nodeAt (encode ctx L fits) k = encodeNode ctx L (L.getD k zeroFamily) := by
  simp [nodeAt, encode, List.getD_eq_getElem?_getD, List.getElem?_append_left, hk]

private theorem encode_goal {ctx : Context} {L : List Family} {family : Family}
    (goal : GoalSet ctx family) :
    (encodeNode ctx L family).kind = .Stop ∧ (encodeNode ctx L family).input = none ∧
      (encodeNode ctx L family).claim = selectClaim ctx family ∧
      ∀ q, childAt (encodeNode ctx L family) q = 255#u8 := by
  classical
  refine ⟨by simp [encodeNode, goal], by simp [encodeNode, goal], by simp [encodeNode, goal],
    fun q => ?_⟩
  simp only [childAt, encodeNode, if_pos goal, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

private theorem encode_act {ctx : Context} {L : List Family} {family : Family}
    (open' : ¬ GoalSet ctx family) :
    (encodeNode ctx L family).kind = .Act ∧
      (encodeNode ctx L family).input = selectInput ctx family ∧
      (encodeNode ctx L family).claim = .Regime .Frozen ∧
      ∀ q < 18, childAt (encodeNode ctx L family) q = childSlot ctx L family q := by
  classical
  refine ⟨by simp [encodeNode, open'], by simp [encodeNode, open'], by simp [encodeNode, open'],
    fun q hq => ?_⟩
  simp [childAt, encodeNode, open', List.getD_eq_getElem?_getD, hq]

/-! ## The order's facts -/

section Order

variable {ctx : Context} {start : Family} {n : Nat} {L : List Family}

private theorem member_getD {k : Nat} (hk : k < L.length) : L.getD k zeroFamily ∈ L := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

private theorem index_getD (nodup : L.Nodup) {k : Nat} (hk : k < L.length) :
    L.idxOf (L.getD k zeroFamily) = k := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.Nodup.idxOf_getElem nodup k hk

private theorem getD_index {family : Family} (member : family ∈ L) :
    L.idxOf family < L.length ∧ L.getD (L.idxOf family) zeroFamily = family := by
  have small := List.idxOf_lt_length_iff.mpr member
  exact ⟨small, by rw [List.getD_eq_getElem _ _ small]; exact List.getElem_idxOf small⟩

/-- A family of strictly higher rank lies strictly earlier. -/
private theorem order_rank (enum : Enumeration ctx start L) {i j : Nat} (hi : i < L.length)
    (hj : j < L.length) (higher : rank ctx (L.getD j zeroFamily) < rank ctx (L.getD i zeroFamily)) :
    i < j := by
  by_contra late
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt late) with less | same
  · have := List.pairwise_iff_getElem.mp enum.sorted j i hj hi less
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at higher
    omega
  · subst same; omega

private theorem order_root (enum : Enumeration ctx start L) :
    0 < L.length ∧ L.getD 0 zeroFamily = start := by
  have first := enum.first
  rw [List.getElem?_eq_some_iff] at first
  obtain ⟨small, e⟩ := first
  exact ⟨small, by rw [List.getD_eq_getElem _ _ small, e]⟩

private theorem order_ranked (winning : W ctx n start) (enum : Enumeration ctx start L) {k : Nat}
    (hk : k < L.length) : W ctx (rank ctx (L.getD k zeroFamily)) (L.getD k zeroFamily) :=
  support_ranked winning ((enum.exact _).mp (member_getD hk))

/-- Every possible successor of a member's selected input is a later member. -/
private theorem order_child (winning : W ctx n start) (enum : Enumeration ctx start L) {k : Nat}
    (hk : k < L.length) (open' : ¬ GoalSet ctx (L.getD k zeroFamily)) {q : Nat} (hq : q < 18)
    {next : Family}
    (e : succ ctx.row ctx.interface (L.getD k zeroFamily)
      (selectInput ctx (L.getD k zeroFamily)) q = some next) :
    L.idxOf next < L.length ∧ L.getD (L.idxOf next) zeroFamily = next ∧ k < L.idxOf next ∧
      rank ctx next < rank ctx (L.getD k zeroFamily) := by
  have support := (enum.exact _).mp (member_getD hk)
  have member := (enum.exact next).mpr (.step support open' hq e)
  obtain ⟨small, back⟩ := getD_index member
  have lower := (select_input_decreases (support_ranked winning support) open' hq e).2
  refine ⟨small, back, order_rank enum hk small (by rw [back]; exact lower), lower⟩

/-- Every member past the start is a successor of an earlier one. -/
private theorem order_parent (winning : W ctx n start) (enum : Enumeration ctx start L) {j : Nat}
    (hj : j < L.length) (positive : 0 < j) :
    ∃ p < j, ¬ GoalSet ctx (L.getD p zeroFamily) ∧ ∃ q < 18,
      succ ctx.row ctx.interface (L.getD p zeroFamily)
        (selectInput ctx (L.getD p zeroFamily)) q = some (L.getD j zeroFamily) := by
  have support := (enum.exact _).mp (member_getD hj)
  generalize hf : L.getD j zeroFamily = f at support
  cases support with
  | root =>
    have := index_getD enum.nodup hj
    rw [hf, ← (order_root enum).2, index_getD enum.nodup (order_root enum).1] at this
    omega
  | @step parent _ q prior open' hq e =>
    obtain ⟨small, back⟩ := getD_index ((enum.exact parent).mpr prior)
    rw [← back] at open' e
    obtain ⟨_, _, later, _⟩ := order_child winning enum small open' hq e
    rw [← hf, index_getD enum.nodup hj] at later
    exact ⟨_, later, open', q, hq, by rw [e]⟩

/-- The rank of a member and its position fit in the order: the chain of
    tight successors below it occupies distinct later positions. -/
private theorem order_chain (winning : W ctx n start) (enum : Enumeration ctx start L) :
    ∀ k < L.length, rank ctx (L.getD k zeroFamily) + k + 1 ≤ L.length := by
  intro k hk
  induction h : L.length - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    have ranked := order_ranked winning enum hk
    by_cases goal : GoalSet ctx (L.getD k zeroFamily)
    · rw [(rank_zero ranked).mpr goal]; omega
    · obtain ⟨q, hq, next, e, tight⟩ := select_input_tight ranked goal
      obtain ⟨small, back, later, _⟩ := order_child winning enum hk goal hq e
      have := ih (L.length - L.idxOf next) (by omega) (L.idxOf next) small rfl
      rw [back] at this
      omega

end Order

/-! ## Completeness modulo capacity -/

/-- **The support certificate** (RQ32 §11, `rank_support_certificate`, P1 in
    the checker's terms): the encoding of an enumeration of a winning start's
    support is shaped, satisfies every semantic node condition against the
    enumerated families, and its height equation against their ranks. -/
theorem rank_support_certificate {ctx : Context} {start : Family} {n : Nat}
    (winning : W ctx n start) {L : List Family} (enum : Enumeration ctx start L) :
    (∀ k < (encode ctx L enum.fits).used.val, Shaped (encode ctx L enum.fits) k) ∧
    Semantic ctx (encode ctx L enum.fits) (fun k => L.getD k zeroFamily) ∧
    ∀ k < (encode ctx L enum.fits).used.val,
      HeightOK (encode ctx L enum.fits) (fun k => rank ctx (L.getD k zeroFamily)) k := by
  rw [encode_used]
  -- The children of an act node, slot by slot.
  have slots : ∀ k < L.length, ¬ GoalSet ctx (L.getD k zeroFamily) → ∀ q < 18,
      match succ ctx.row ctx.interface (L.getD k zeroFamily)
          (selectInput ctx (L.getD k zeroFamily)) q with
      | none => childAt (nodeAt (encode ctx L enum.fits) k) q = 255#u8
      | some next => childAt (nodeAt (encode ctx L enum.fits) k) q ≠ 255#u8 ∧
          k < (childAt (nodeAt (encode ctx L enum.fits) k) q).val ∧
          (childAt (nodeAt (encode ctx L enum.fits) k) q).val < L.length ∧
          L.getD (childAt (nodeAt (encode ctx L enum.fits) k) q).val zeroFamily = next ∧
          rank ctx next < rank ctx (L.getD k zeroFamily) := by
    intro k hk open' q hq
    rw [encode_node ctx L enum.fits hk, (encode_act open').2.2.2 q hq]
    unfold childSlot
    split
    · rfl
    · rename_i next e
      obtain ⟨small, back, later, lower⟩ := order_child winning enum hk open' hq e
      have fits := enum.fits
      rw [toU8_val (by omega)]
      refine ⟨fun h => ?_, later, small, back, lower⟩
      have := congrArg UScalar.val h
      rw [toU8_val (by omega)] at this
      simp at this; omega
  refine ⟨fun k hk => ?_, ⟨fun k hk => ?_, fun k hk kind => ?_, fun k hk kind => ?_,
    fun j hj positive => ?_⟩, fun k hk => ?_⟩
  · unfold Shaped; rw [encode_node ctx L enum.fits hk, encode_used]
    by_cases goal : GoalSet ctx (L.getD k zeroFamily)
    · obtain ⟨kind, input, _, absent⟩ := encode_goal (L := L) goal
      refine ⟨fun _ => input, ?_, fun q _ => Or.inl (absent q)⟩
      intro h; rw [kind] at h; cases h
    · obtain ⟨kind, _, claim, _⟩ := encode_act (L := L) goal
      refine ⟨?_, fun _ => claim, fun q hq => ?_⟩
      · intro h; rw [kind] at h; cases h
      have slot := slots k hk goal q hq
      rw [encode_node ctx L enum.fits hk] at slot
      revert slot; split <;> intro slot
      · exact Or.inl slot
      · exact Or.inr slot.2.2.1
  · rw [encode_used] at hk; exact W_nonempty (order_ranked winning enum hk)
  · rw [encode_used] at hk; unfold StopOK; rw [encode_node ctx L enum.fits hk] at kind ⊢
    by_cases goal : GoalSet ctx (L.getD k zeroFamily)
    · obtain ⟨_, _, claim, absent⟩ := encode_goal (L := L) goal
      rw [claim]
      exact ⟨fun q _ => absent q, select_claim_spec goal⟩
    · rw [(encode_act (L := L) goal).1] at kind; cases kind
  · rw [encode_used] at hk; unfold ActOK
    have goal : ¬ GoalSet ctx (L.getD k zeroFamily) := by
      intro goal; rw [encode_node ctx L enum.fits hk, (encode_goal (L := L) goal).1] at kind
      cases kind
    have input : (nodeAt (encode ctx L enum.fits) k).input =
        selectInput ctx (L.getD k zeroFamily) := by
      rw [encode_node ctx L enum.fits hk]; exact (encode_act goal).2.1
    rw [encode_used]
    refine ⟨fun q hq => ?_, ?_⟩
    · have slot := slots k hk goal q hq
      rw [input]
      split at slot
      · rename_i e; rw [e]; exact slot
      · rename_i next e; rw [e]; exact ⟨slot.1, slot.2.1, slot.2.2.1, slot.2.2.2.1⟩
    · rw [input]; exact (select_input_sound (order_ranked winning enum hk) goal).2.1
  · rw [encode_used] at hj
    obtain ⟨p, lp, open', q, hq, e⟩ := order_parent winning enum hj positive
    have slot := slots p (by omega) open' q hq
    rw [e] at slot
    obtain ⟨present, _, small, back, _⟩ := slot
    refine ⟨p, lp, by rw [encode_node ctx L enum.fits (by omega)]; exact (encode_act open').1,
      q, hq, present, ?_⟩
    rw [← index_getD enum.nodup small, back, index_getD enum.nodup hj]
  · unfold HeightOK; dsimp only
    rw [encode_node ctx L enum.fits hk]
    have ranked := order_ranked winning enum hk
    by_cases goal : GoalSet ctx (L.getD k zeroFamily)
    · rw [(encode_goal (L := L) goal).1]; exact (rank_zero ranked).mpr goal
    · rw [(encode_act (L := L) goal).1, encode_used]
      rw [← encode_node ctx L enum.fits hk]
      refine ⟨by have := order_chain winning enum k hk; omega, fun q hq ne => ?_, ?_⟩
      · have slot := slots k hk goal q hq
        split at slot
        · exact absurd slot ne
        · rw [slot.2.2.2.1]; have := slot.2.2.2.2; omega
      · obtain ⟨q, hq, next, e, tight⟩ := select_input_tight ranked goal
        have slot := slots k hk goal q hq
        rw [e] at slot
        exact ⟨q, hq, slot.1, by rw [slot.2.2.2.1]; exact tight⟩

/-- **Serialization is accepted** (RQ32 §11, `serialize_exact_accepts`, P2's
    premise discharged): the shipped checker accepts the encoding of an
    enumeration of a winning start's support in DAG mode, at height the
    start's rank. -/
theorem serialize_exact_accepts {ctx : Context} {start : Family} {n : Nat}
    (winning : W ctx n start) {L : List Family} (enum : Enumeration ctx start L) :
    ∃ v, delayed_evidence.check_positive (encode ctx L enum.fits) ctx .Dag start =
      ok (.Accepted v) ∧ v.val = rank ctx start := by
  obtain ⟨shaped, semantic, heights⟩ := rank_support_certificate winning enum
  obtain ⟨positive, root⟩ := order_root enum
  obtain ⟨v, accepted, height⟩ := check_accept (encode ctx L enum.fits) ctx start
    (fun k => L.getD k zeroFamily) (fun k => rank ctx (L.getD k zeroFamily))
    (by rw [encode_used]; exact positive) (by rw [encode_used]; exact enum.fits) shaped root
    semantic heights
  exact ⟨v, accepted, by rw [height, root]⟩

/-- The support holds at least rank + 1 families (RQ32 §3.3). -/
theorem rank_le_support {ctx : Context} {start : Family} {n : Nat} (winning : W ctx n start)
    {L : List Family} (enum : Enumeration ctx start L) : rank ctx start + 1 ≤ L.length := by
  have := order_chain winning enum 0 (order_root enum).1
  rw [(order_root enum).2] at this
  omega

/-- Any duplicate-free list of exactly the support within capacity, sorted
    by non-increasing rank, is an enumeration: the start is its unique
    member of greatest rank. -/
theorem sorted_enumeration {ctx : Context} {start : Family} {n : Nat} (winning : W ctx n start)
    {L : List Family} (nodup : L.Nodup) (exact : ∀ family, family ∈ L ↔ Support ctx start family)
    (fits : L.length ≤ 64) :
    Enumeration ctx start (L.mergeSort fun a b => decide (rank ctx b ≤ rank ctx a)) := by
  have perm := List.mergeSort_perm L fun a b => decide (rank ctx b ≤ rank ctx a)
  have sorted := List.pairwise_mergeSort (le := fun a b => decide (rank ctx b ≤ rank ctx a))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  generalize hS : L.mergeSort (fun a b => decide (rank ctx b ≤ rank ctx a)) = S at perm sorted ⊢
  have exactS : ∀ family, family ∈ S ↔ Support ctx start family :=
    fun family => perm.mem_iff.trans (exact family)
  have sortedS : S.Pairwise (fun a b => rank ctx b ≤ rank ctx a) :=
    sorted.imp (fun h => by simpa using h)
  refine ⟨perm.nodup_iff.mpr nodup, exactS, ?_, sortedS, by rw [perm.length_eq]; exact fits⟩
  have member := (exactS start).mpr .root
  obtain ⟨i, hi, at_i⟩ := List.getElem_of_mem member
  have nonempty : 0 < S.length := by omega
  rw [List.getElem?_eq_some_iff]
  refine ⟨nonempty, ?_⟩
  rcases support_below winning ((exactS _).mp (List.getElem_mem nonempty)) with same | less
  · exact same
  · rcases Nat.eq_zero_or_pos i with zero | pos
    · subst zero; rw [at_i] at less; omega
    · have := List.pairwise_iff_getElem.mp sortedS 0 i nonempty hi pos
      rw [at_i] at this; omega

/-- **Positive completeness modulo capacity** (RQ32 §11,
    `positive_complete_with_support`, P2): a winning start whose selected
    support has at most 64 families has a certificate the shipped checker
    accepts in DAG mode, with active node count the support's cardinality
    and height the start's rank. -/
theorem positive_complete_with_support {ctx : Context} {start : Family} {n : Nat}
    (winning : W ctx n start) {L : List Family} (nodup : L.Nodup)
    (exact : ∀ family, family ∈ L ↔ Support ctx start family) (fits : L.length ≤ 64) :
    ∃ (cert : delayed_evidence.Certificate) (v : U8),
      delayed_evidence.check_positive cert ctx .Dag start = ok (.Accepted v) ∧
      v.val = rank ctx start ∧ cert.used.val = L.length := by
  have enum := sorted_enumeration winning nodup exact fits
  obtain ⟨v, accepted, height⟩ := serialize_exact_accepts winning enum
  refine ⟨_, v, accepted, height, ?_⟩
  rw [encode_used, (List.mergeSort_perm L _).length_eq]

/-- **Height minimality** (RQ32 §12.4): every certificate the shipped
    checker accepts from a start, in either mode, has height at least the
    start's rank. Node count is not minimal. -/
theorem height_minimal (cert : delayed_evidence.Certificate) (ctx : Context) (sharing : Sharing)
    (start : Family) (h : U8)
    (accepted : delayed_evidence.check_positive cert ctx sharing start = ok (.Accepted h)) :
    rank ctx start ≤ h.val := by
  obtain ⟨E, S, H, valid, top⟩ := check_post cert none ctx sharing start h accepted
  have inside := (height_bound valid 0 valid.positive).2.2
  rw [valid.root, top] at inside
  exact (rank_spec inside).2

section Fixtures

open Ethos.Verification.CertificateBundle

/-! ## Kernel fixtures at the model size

The rank DAG of each of the sixteen contexts' representative winning starts
(the generator's `*Rank*` fixtures: the pair for both identifications, the
matching singleton for each law assertion, the Assimilation singleton for
each lean assertion) is accepted in DAG mode at its stated height on every
triad row; with `height_minimal` each height bounds the start's rank. The two
non-rank witnesses are accepted at height 4 with 12 and 14 nodes, below the
rank DAG's 15: node count is not minimal. -/

/-- The rich rank DAGs of the law's identification and its three assertions. -/
theorem rank_rich_law_accepted (row : Triad) :
    delayed_evidence.check_positive richRankIdentifyRegime ⟨row, .Rich, .IdentifyRegime⟩ .Dag
      richRankIdentifyRegimeStart = ok (.Accepted 3#u8) ∧
    delayed_evidence.check_positive richRankAssertFrozen ⟨row, .Rich, (.AssertRegime .Frozen)⟩ .Dag
      richRankAssertFrozenStart = ok (.Accepted 0#u8) ∧
    delayed_evidence.check_positive richRankAssertAssimilation ⟨row, .Rich, (.AssertRegime .Assimilation)⟩ .Dag
      richRankAssertAssimilationStart = ok (.Accepted 0#u8) ∧
    delayed_evidence.check_positive richRankAssertDisturbed ⟨row, .Rich, (.AssertRegime .Disturbed)⟩ .Dag
      richRankAssertDisturbedStart = ok (.Accepted 0#u8) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases row <;> exact positive_of_N (by decide +kernel)

/-- The rich rank DAGs of the lean's identification and its three assertions. -/
theorem rank_rich_lean_accepted (row : Triad) :
    delayed_evidence.check_positive richRankIdentifyLean ⟨row, .Rich, .IdentifyLean⟩ .Dag
      richRankIdentifyLeanStart = ok (.Accepted 1#u8) ∧
    delayed_evidence.check_positive richRankAssertDeficiency ⟨row, .Rich, (.AssertLean .«Ἔλλειψις»)⟩ .Dag
      richRankAssertDeficiencyStart = ok (.Accepted 2#u8) ∧
    delayed_evidence.check_positive richRankAssertMean ⟨row, .Rich, (.AssertLean .«Μέσον»)⟩ .Dag
      richRankAssertMeanStart = ok (.Accepted 2#u8) ∧
    delayed_evidence.check_positive richRankAssertExcess ⟨row, .Rich, (.AssertLean .«Ὑπερβολή»)⟩ .Dag
      richRankAssertExcessStart = ok (.Accepted 2#u8) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases row <;> exact positive_of_N (by decide +kernel)

/-- The coarse rank DAGs of the law's identification and its three assertions. -/
theorem rank_coarse_law_accepted (row : Triad) :
    delayed_evidence.check_positive coarseRankIdentifyRegime ⟨row, .Coarse, .IdentifyRegime⟩ .Dag
      coarseRankIdentifyRegimeStart = ok (.Accepted 3#u8) ∧
    delayed_evidence.check_positive coarseRankAssertFrozen ⟨row, .Coarse, (.AssertRegime .Frozen)⟩ .Dag
      coarseRankAssertFrozenStart = ok (.Accepted 0#u8) ∧
    delayed_evidence.check_positive coarseRankAssertAssimilation ⟨row, .Coarse, (.AssertRegime .Assimilation)⟩ .Dag
      coarseRankAssertAssimilationStart = ok (.Accepted 0#u8) ∧
    delayed_evidence.check_positive coarseRankAssertDisturbed ⟨row, .Coarse, (.AssertRegime .Disturbed)⟩ .Dag
      coarseRankAssertDisturbedStart = ok (.Accepted 0#u8) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases row <;> exact positive_of_N (by decide +kernel)

/-- The coarse rank DAGs of the lean's identification and its three assertions. -/
theorem rank_coarse_lean_accepted (row : Triad) :
    delayed_evidence.check_positive coarseRankIdentifyLean ⟨row, .Coarse, .IdentifyLean⟩ .Dag
      coarseRankIdentifyLeanStart = ok (.Accepted 1#u8) ∧
    delayed_evidence.check_positive coarseRankAssertDeficiency ⟨row, .Coarse, (.AssertLean .«Ἔλλειψις»)⟩ .Dag
      coarseRankAssertDeficiencyStart = ok (.Accepted 2#u8) ∧
    delayed_evidence.check_positive coarseRankAssertMean ⟨row, .Coarse, (.AssertLean .«Μέσον»)⟩ .Dag
      coarseRankAssertMeanStart = ok (.Accepted 2#u8) ∧
    delayed_evidence.check_positive coarseRankAssertExcess ⟨row, .Coarse, (.AssertLean .«Ὑπερβολή»)⟩ .Dag
      coarseRankAssertExcessStart = ok (.Accepted 2#u8) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases row <;> exact positive_of_N (by decide +kernel)

/-- The height-4 non-rank witnesses from the pair (RQ32 §10). -/
theorem longer_accepted (row : Triad) :
    delayed_evidence.check_positive richLonger ⟨row, .Rich, .IdentifyRegime⟩ .Dag pairStart =
      ok (.Accepted 4#u8) ∧ richLonger.used.val = 12 ∧
    delayed_evidence.check_positive coarseLonger ⟨row, .Coarse, .IdentifyRegime⟩ .Dag pairStart =
      ok (.Accepted 4#u8) ∧ coarseLonger.used.val = 14 := by
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel⟩ <;> cases row <;>
    exact positive_of_N (by decide +kernel)

end Fixtures

/-- info: 'Ethos.Verification.CertificateComplete.slots_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slots_accept

/-- info: 'Ethos.Verification.CertificateComplete.absent_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms absent_accept

/-- info: 'Ethos.Verification.CertificateComplete.validate_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms validate_accept

/-- info: 'Ethos.Verification.CertificateComplete.branch_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms branch_accept

/-- info: 'Ethos.Verification.CertificateComplete.forward_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forward_accept

/-- info: 'Ethos.Verification.CertificateComplete.backward_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms backward_accept

/-- info: 'Ethos.Verification.CertificateComplete.check_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_accept

/-- info: 'Ethos.Verification.CertificateComplete.support_ranked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms support_ranked

/-- info: 'Ethos.Verification.CertificateComplete.support_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms support_below

/-- info: 'Ethos.Verification.CertificateComplete.rank_support_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rank_support_certificate

/-- info: 'Ethos.Verification.CertificateComplete.serialize_exact_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms serialize_exact_accepts

/-- info: 'Ethos.Verification.CertificateComplete.rank_le_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_le_support

/-- info: 'Ethos.Verification.CertificateComplete.sorted_enumeration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sorted_enumeration

/-- info: 'Ethos.Verification.CertificateComplete.positive_complete_with_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms positive_complete_with_support

/-- info: 'Ethos.Verification.CertificateComplete.height_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms height_minimal

/-- info: 'Ethos.Verification.CertificateComplete.rank_rich_law_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rank_rich_law_accepted

/-- info: 'Ethos.Verification.CertificateComplete.rank_rich_lean_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rank_rich_lean_accepted

/-- info: 'Ethos.Verification.CertificateComplete.rank_coarse_law_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rank_coarse_law_accepted

/-- info: 'Ethos.Verification.CertificateComplete.rank_coarse_lean_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rank_coarse_lean_accepted

/-- info: 'Ethos.Verification.CertificateComplete.longer_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms longer_accepted

end Ethos.Verification.CertificateComplete
