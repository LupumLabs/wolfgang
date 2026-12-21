import Ethos.Verification.TrapComplete

open Aeneas Aeneas.Std Result

/-!
# Transport across the current marginal (RQ40)

The extracted successor reads a belief only through `current_possible`, the
leans some old lean admits now; so does every claim, the goal set and
nonemptiness. Families that agree there (`Equiv`, the current marginal) are
indistinguishable to the game and to every selector, and an accepted
certificate or trap from one transports to the other. The theorems below are
about the extracted functions:

* `Equiv`, `canonical`: the marginal as a relation and its section at the mean
  old lean; `canonical_equiv`, `canonical_congr`, the equivalence laws;
* `succ_congr`, `nonempty_congr`, `holds_congr`, `reached_congr`,
  `goal_congr`: source equivalence, by rewriting the extracted bodies;
* `W_congr`, `rank_congr`, `win_congr`, `losing_congr`: the layers, rank,
  winning and losing are invariant;
* `select_input_congr`, `select_claim_congr`, `chosen_slot_congr`,
  `chosen_next_congr`: the classical selectors agree on equivalent families;
* `support_transport`, `positive_complete_transport`: the positive support of
  an equivalent start replaces the root and keeps the rest (Route B);
* `TrapTail`, `trap_support_transport`, `trap_complete_transport`: the trap
  support of an equivalent start is the start and the canonical tail, which
  may contain the canonical source;
* `positive_transport`: the same certificate is accepted at the same height
  from every equivalent start in DAG mode (Route A);
* `trap_prepend`: an accepted trap gains the equivalent start as a new row 0;
* kernel regressions: the Frozen singleton gap and a rank DAG accepted from
  an alternative start.

The canonical section is not a successor-preserving embedding: a canonical
family's successors need not be canonical. Not established here: tree mode
for `positive_transport`, a same-count reroot of a trap, and any catalog.
-/

namespace Ethos.Verification.MarginalTransport

open Ethos.Verification.Correction (State)
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.DelayedEvidence
open Ethos.Verification.RegimeFamily
open Ethos.Verification.Certificate
open Ethos.Verification.RankPolicy
open Ethos.Verification.CertificateComplete
open Ethos.Verification.TrapComplete

/-! ## The current marginal and its canonical section -/

/-- Two families with the same current marginal: every law admits the same
    current leans. -/
def Equiv (F G : Family) : Prop :=
  ∀ m c, delayed_evidence.current_possible (part F m) c =
    delayed_evidence.current_possible (part G m) c

/-- A lean set's flag at one lean. -/
def flag (set : LeanSet) : State → Bool
  | .«Ἔλλειψις» => set.deficiency
  | .«Μέσον» => set.mean
  | .«Ὑπερβολή» => set.excess

/-- The current leans a belief admits, under any old lean. -/
def marginalOf (belief : Belief) : LeanSet :=
  ⟨belief.old_deficiency.deficiency || belief.old_mean.deficiency || belief.old_excess.deficiency,
    belief.old_deficiency.mean || belief.old_mean.mean || belief.old_excess.mean,
    belief.old_deficiency.excess || belief.old_mean.excess || belief.old_excess.excess⟩

/-- The belief with the same current marginal, every state at the mean old
    lean. -/
def canonicalBelief (belief : Belief) : Belief :=
  ⟨⟨false, false, false⟩, marginalOf belief, ⟨false, false, false⟩⟩

/-- The canonical section: the family at the mean old lean with the same
    current marginal. -/
def canonical (family : Family) : Family :=
  ⟨canonicalBelief family.frozen, canonicalBelief family.assimilation,
    canonicalBelief family.disturbed⟩

private theorem member_flag (set : LeanSet) (lean : State) :
    delayed_evidence.member set lean = ok (flag set lean) := by
  cases lean <;> rfl

private theorem current_flag (belief : Belief) (lean : State) :
    delayed_evidence.current_possible belief lean =
      ok (flag belief.old_deficiency lean || flag belief.old_mean lean ||
        flag belief.old_excess lean) := by
  simp only [delayed_evidence.current_possible, member_flag, bind_tc_ok]
  cases flag belief.old_deficiency lean <;> cases flag belief.old_mean lean <;> simp

private theorem marginal_flag (belief : Belief) (lean : State) :
    flag (marginalOf belief) lean =
      (flag belief.old_deficiency lean || flag belief.old_mean lean ||
        flag belief.old_excess lean) := by
  cases lean <;> rfl

private theorem canonical_current (belief : Belief) (lean : State) :
    delayed_evidence.current_possible (canonicalBelief belief) lean =
      delayed_evidence.current_possible belief lean := by
  rw [current_flag, current_flag]
  simp only [canonicalBelief, marginal_flag]
  cases lean <;> simp [flag]

private theorem part_canonical (family : Family) (m : Model) :
    part (canonical family) m = canonicalBelief (part family m) := by
  cases m <;> rfl

theorem equiv_refl (F : Family) : Equiv F F := fun _ _ => rfl

theorem equiv_symm {F G : Family} (h : Equiv F G) : Equiv G F := fun m c => (h m c).symm

theorem equiv_trans {F G H : Family} (h : Equiv F G) (k : Equiv G H) : Equiv F H :=
  fun m c => (h m c).trans (k m c)

/-- Every family has the marginal of its canonical section. -/
theorem canonical_equiv (F : Family) : Equiv F (canonical F) := by
  intro m c
  rw [part_canonical, canonical_current]

/-- The section is constant exactly on the fibers: equivalent families have
    one canonical family, and only they. -/
theorem canonical_congr {F G : Family} : Equiv F G ↔ canonical F = canonical G := by
  constructor
  · intro h
    have marginal : ∀ m, marginalOf (part F m) = marginalOf (part G m) := by
      intro m
      have e := fun c => h m c
      simp only [current_flag, Result.ok.injEq] at e
      have d := e .«Ἔλλειψις»; have n := e .«Μέσον»; have x := e .«Ὑπερβολή»
      simp only [flag] at d n x
      simp only [marginalOf, d, n, x]
    have f := marginal .Frozen; have a := marginal .Assimilation; have d := marginal .Disturbed
    simp only [part] at f a d
    simp only [canonical, canonicalBelief, f, a, d]
  · intro e
    exact equiv_trans (canonical_equiv F) (e ▸ equiv_symm (canonical_equiv G))

/-! ## Source equivalence over the extracted bodies -/

private theorem frozen_eq {F G : Family} (h : Equiv F G) :
    delayed_evidence.current_possible F.frozen = delayed_evidence.current_possible G.frozen :=
  funext (h .Frozen)

private theorem assimilation_eq {F G : Family} (h : Equiv F G) :
    delayed_evidence.current_possible F.assimilation =
      delayed_evidence.current_possible G.assimilation :=
  funext (h .Assimilation)

private theorem disturbed_eq {F G : Family} (h : Equiv F G) :
    delayed_evidence.current_possible F.disturbed = delayed_evidence.current_possible G.disturbed :=
  funext (h .Disturbed)

private theorem update_eq {b b' : Belief}
    (h : delayed_evidence.current_possible b = delayed_evidence.current_possible b')
    (model : Model) (row : Triad) : updateF model row b = updateF model row b' := by
  funext u report
  simp only [updateF, updateRowF, successorF, h]

private theorem update_sample_eq {b b' : Belief}
    (h : delayed_evidence.current_possible b = delayed_evidence.current_possible b')
    (model : Model) (row : Triad) : updateSampleF model row b = updateSampleF model row b' := by
  funext u sample
  simp only [updateSampleF, update_eq h]

private theorem family_update_eq {F G : Family} (h : Equiv F G) (row : Triad) :
    familyUpdateF row F = familyUpdateF row G := by
  funext u report
  simp only [familyUpdateF, update_eq (frozen_eq h), update_eq (assimilation_eq h),
    update_eq (disturbed_eq h)]

private theorem family_update_sample_eq {F G : Family} (h : Equiv F G) (row : Triad) :
    familyUpdateSampleF row F = familyUpdateSampleF row G := by
  funext u sample
  simp only [familyUpdateSampleF, update_sample_eq (frozen_eq h),
    update_sample_eq (assimilation_eq h), update_sample_eq (disturbed_eq h)]

/-- **Source equivalence**: equivalent families have one successor at every
    input and slot. -/
theorem succ_congr {F G : Family} (h : Equiv F G) (row : Triad) (interface : Interface) :
    succ row interface F = succ row interface G := by
  funext u q
  cases interface <;> simp only [succ, family_update_eq h, family_update_sample_eq h]

private theorem nonempty_eq {b b' : Belief}
    (h : delayed_evidence.current_possible b = delayed_evidence.current_possible b') :
    delayed_evidence.nonempty b = delayed_evidence.nonempty b' := by
  simp only [delayed_evidence.nonempty, h]

private theorem family_nonempty_eq {F G : Family} (h : Equiv F G) :
    delayed_evidence.family_nonempty F = delayed_evidence.family_nonempty G := by
  simp only [delayed_evidence.family_nonempty, nonempty_eq (frozen_eq h),
    nonempty_eq (assimilation_eq h), nonempty_eq (disturbed_eq h)]

private theorem identify_eq {F G : Family} (h : Equiv F G) :
    delayed_evidence.identify F = delayed_evidence.identify G := by
  simp only [delayed_evidence.identify, nonempty_eq (frozen_eq h),
    nonempty_eq (assimilation_eq h), nonempty_eq (disturbed_eq h)]

private theorem family_current_eq {F G : Family} (h : Equiv F G) :
    delayed_evidence.family_current F = delayed_evidence.family_current G := by
  simp only [delayed_evidence.family_current, delayed_evidence.family_current_possible,
    frozen_eq h, assimilation_eq h, disturbed_eq h]

private theorem claim_holds_eq {F G : Family} (h : Equiv F G) (claim : Claim) :
    delayed_evidence.claim_holds claim F = delayed_evidence.claim_holds claim G := by
  cases claim <;> simp only [delayed_evidence.claim_holds, identify_eq h, family_current_eq h]

private theorem terminal_eq {F G : Family} (h : Equiv F G) (goal : Goal) (claim : Claim) :
    delayed_evidence.terminal goal claim F = delayed_evidence.terminal goal claim G := by
  simp only [delayed_evidence.terminal, claim_holds_eq h]

theorem nonempty_congr {F G : Family} (h : Equiv F G) : nonemptyB F = nonemptyB G := by
  have e := family_nonempty_eq h
  rw [nonempty_value, nonempty_value] at e
  exact Result.ok.inj e

theorem holds_congr {F G : Family} (h : Equiv F G) (claim : Claim) :
    holdsB claim F = holdsB claim G := by
  have e := claim_holds_eq h claim
  rw [holds_value, holds_value] at e
  exact Result.ok.inj e

theorem reached_congr {F G : Family} (h : Equiv F G) (goal : Goal) :
    reachedB goal F = reachedB goal G := by
  have e : delayed_evidence.reached goal F = delayed_evidence.reached goal G := by
    cases goal <;>
      simp only [delayed_evidence.reached, identify_eq h, family_current_eq h, terminal_eq h]
  rw [reached_value, reached_value] at e
  exact Result.ok.inj e

theorem goal_congr {F G : Family} (h : Equiv F G) (ctx : Context) :
    GoalSet ctx F ↔ GoalSet ctx G := by
  simp only [GoalSet, nonempty_congr h, holds_congr h]

/-! ## Quotient invariance -/

/-- Equivalent families lie in the same attractor layers. -/
theorem W_congr {F G : Family} (h : Equiv F G) (ctx : Context) :
    ∀ n, W ctx n F ↔ W ctx n G
  | 0 => goal_congr h ctx
  | n + 1 => by simp only [W, W_congr h ctx n, nonempty_congr h, succ_congr h]

theorem rank_congr {F G : Family} (h : Equiv F G) (ctx : Context) : rank ctx F = rank ctx G := by
  classical
  by_cases ranked : ∃ m, W ctx m F
  · obtain ⟨m, hm⟩ := ranked
    have a := rank_spec hm
    have b := rank_spec ((W_congr h ctx m).mp hm)
    have c := (rank_spec ((W_congr h ctx _).mpr b.1)).2
    have d := (rank_spec ((W_congr h ctx _).mp a.1)).2
    omega
  · have rankedG : ¬ ∃ m, W ctx m G := fun ⟨m, hm⟩ => ranked ⟨m, (W_congr h ctx m).mpr hm⟩
    simp only [rank, dif_neg ranked, dif_neg rankedG]

theorem win_congr {F G : Family} (h : Equiv F G) (ctx : Context) : Win ctx F ↔ Win ctx G := by
  simp only [Win, W_congr h ctx]

theorem losing_congr {F G : Family} (h : Equiv F G) (ctx : Context) :
    Losing ctx F ↔ Losing ctx G := by
  simp only [Losing, nonempty_congr h, win_congr h ctx]

/-! ## Selector congruence

Each selector is one `Classical.choose` over a predicate that reads the
family only through `succ`, `W`, `nonemptyB` and `holdsB`. The predicates are
equal by extensionality, and one choice over equal predicates is one value. -/

private theorem choose_congr {α : Sort _} {p q : α → Prop} (e : p = q) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : Classical.choose hp = Classical.choose hq := by
  subst e; rfl

theorem select_input_congr {F G : Family} (h : Equiv F G) (ctx : Context) :
    selectInput ctx F = selectInput ctx G := by
  classical
  have safe : Safe ctx F = Safe ctx G := by
    funext m u; simp only [Safe, succ_congr h]
  have pred : (fun u => Safe ctx F (rank ctx F - 1) u) = (fun u => Safe ctx G (rank ctx G - 1) u) := by
    rw [safe, rank_congr h ctx]
  have ranked : (∃ m, W ctx m F) ↔ ∃ m, W ctx m G := by simp only [W_congr h ctx]
  have chosen : (∃ u, Safe ctx F (rank ctx F - 1) u) ↔ ∃ u, Safe ctx G (rank ctx G - 1) u := by
    rw [safe, rank_congr h ctx]
  by_cases r : ∃ m, W ctx m F
  · by_cases s : ∃ u, Safe ctx F (rank ctx F - 1) u
    · simp only [selectInput, dif_pos r, dif_pos (ranked.mp r), dif_pos s, dif_pos (chosen.mp s)]
      exact choose_congr pred s (chosen.mp s)
    · simp only [selectInput, dif_pos r, dif_pos (ranked.mp r), dif_neg s,
        dif_neg (fun t => s (chosen.mpr t))]
  · simp only [selectInput, dif_neg r, dif_neg (fun t => r (ranked.mpr t))]

theorem select_claim_congr {F G : Family} (h : Equiv F G) (ctx : Context) :
    selectClaim ctx F = selectClaim ctx G := by
  classical
  have pred : (fun claim => allowedB ctx.goal claim = true ∧ holdsB claim F = true) =
      (fun claim => allowedB ctx.goal claim = true ∧ holdsB claim G = true) := by
    funext claim; rw [holds_congr h]
  by_cases goal : GoalSet ctx F
  · have goalG := (goal_congr h ctx).mp goal
    simp only [selectClaim, dif_pos goal, dif_pos goalG]
    exact choose_congr pred goal.2 goalG.2
  · simp only [selectClaim, dif_neg goal, dif_neg (fun t => goal ((goal_congr h ctx).mpr t))]

theorem chosen_slot_congr {F G : Family} (h : Equiv F G) (ctx : Context) (u : Option Pull) :
    chosenSlot ctx F u = chosenSlot ctx G u := by
  unfold chosenSlot
  rw [succ_congr h]

theorem chosen_next_congr {F G : Family} (h : Equiv F G) (ctx : Context) (u : Option Pull) :
    chosenNext ctx F u = chosenNext ctx G u := by
  simp only [chosenNext, chosen_slot_congr h, succ_congr h]

/-! ## Support transport (Route B) -/

/-- **The positive support of an equivalent start** (RQ40 B1): the start, and
    the canonical support without its root. Rank strictly decreases along the
    support, so the canonical source never recurs. -/
theorem support_transport {ctx : Context} {F C : Family} (h : Equiv F C) {n : Nat}
    (winning : W ctx n C) {x : Family} :
    Support ctx F x ↔ x = F ∨ (x ≠ C ∧ Support ctx C x) := by
  have winningF := (W_congr h ctx n).mpr winning
  constructor
  · intro member
    induction member with
    | root => exact Or.inl rfl
    | @step family next q prior open' hq e ih =>
      right
      have lower := (select_input_decreases (support_ranked winningF prior) open' hq e).2
      have above := support_below winningF prior
      have ne : next ≠ C := by
        rintro rfl
        rw [← rank_congr h ctx] at lower
        rcases above with same | less
        · rw [same] at lower; omega
        · omega
      refine ⟨ne, ?_⟩
      rcases ih with same | ⟨_, inside⟩
      · subst same
        rw [select_input_congr h, succ_congr h] at e
        exact .step .root (fun goal => open' ((goal_congr h ctx).mpr goal)) hq e
      · exact .step inside open' hq e
  · have back : ∀ y, Support ctx C y → y = C ∨ Support ctx F y := by
      intro y member
      induction member with
      | root => exact Or.inl rfl
      | step prior open' hq e ih =>
        right
        rcases ih with same | inside
        · subst same
          rw [← select_input_congr h, ← succ_congr h] at e
          exact .step .root (fun goal => open' ((goal_congr h ctx).mp goal)) hq e
        · exact .step inside open' hq e
    rintro (same | ⟨ne, inside⟩)
    · rw [same]; exact .root
    · exact (back x inside).resolve_left ne

/-- **Positive completeness transported** (RQ40 B2): an enumeration of the
    canonical support becomes one of an equivalent start's by replacing its
    root; the existing completeness theorem then gives an accepted DAG with
    as many nodes, at the canonical rank. -/
theorem positive_complete_transport {ctx : Context} {F C : Family} (h : Equiv F C) {n : Nat}
    (winning : W ctx n C) {L : List Family} (nodup : L.Nodup)
    (exact : ∀ family, family ∈ L ↔ Support ctx C family) (fits : L.length ≤ 64) :
    ∃ (cert : delayed_evidence.Certificate) (v : U8),
      delayed_evidence.check_positive cert ctx .Dag F = ok (.Accepted v) ∧
      v.val = rank ctx C ∧ cert.used.val = L.length := by
  have root := (exact C).mpr .root
  have fresh : F ∉ L.erase C := by
    intro inside
    obtain ⟨ne, member⟩ := nodup.mem_erase_iff.mp inside
    rcases support_below winning ((exact F).mp member) with same | less
    · exact ne same
    · rw [rank_congr h ctx] at less; omega
  have length : (F :: L.erase C).length = L.length := by
    rw [List.length_cons, List.length_erase_of_mem root]
    have := List.length_pos_of_mem root
    omega
  have exactM : ∀ family, family ∈ F :: L.erase C ↔ Support ctx F family := by
    intro family
    rw [support_transport h winning, List.mem_cons, nodup.mem_erase_iff, exact]
  obtain ⟨cert, v, accepted, height, used⟩ := positive_complete_with_support
    ((W_congr h ctx n).mpr winning) (List.nodup_cons.mpr ⟨fresh, nodup.erase C⟩) exactM
    (by rw [length]; exact fits)
  exact ⟨cert, v, accepted, by rw [height, rank_congr h ctx], by rw [used, length]⟩

/-- The positive-length closure of a start under the chosen losing
    successors: the trap support without its root, which it may contain. -/
inductive TrapTail (ctx : Context) (start : Family) : Family → Prop
  | first (u : Option Pull) : TrapTail ctx start (chosenNext ctx start u)
  | step {family : Family} (u : Option Pull) : TrapTail ctx start family →
      TrapTail ctx start (chosenNext ctx family u)

/-- **The trap support of an equivalent start** (RQ40 N1): the start and the
    canonical tail, not the canonical support renamed. -/
theorem trap_support_transport {ctx : Context} {F C : Family} (h : Equiv F C) {x : Family} :
    TrapSupport ctx F x ↔ x = F ∨ TrapTail ctx C x := by
  constructor
  · intro member
    induction member with
    | root => exact Or.inl rfl
    | step u _ ih =>
      right
      rcases ih with same | tail
      · subst same; rw [chosen_next_congr h]; exact .first u
      · exact .step u tail
  · rintro (same | tail)
    · rw [same]; exact .root
    · induction tail with
      | first u => rw [← chosen_next_congr h]; exact .step u .root
      | step u _ ih => exact .step u ih

/-- **Trap completeness transported** (RQ40 N2): a listed canonical tail gives
    an equivalent start an accepted trap of one row more than the tail, or as
    many when the start is already in it. -/
theorem trap_complete_transport {ctx : Context} {F C : Family} (h : Equiv F C)
    (losing : Losing ctx C) {T : List Family} (exact : ∀ family, family ∈ T ↔ TrapTail ctx C family)
    (fits : T.length + 1 - (if F ∈ T then 1 else 0) ≤ 64) :
    ∃ trap : Trap, delayed_evidence.check_trap trap ctx F = ok .Accepted ∧
      trap.used.val = T.length + 1 - (if F ∈ T then 1 else 0) := by
  have losingF := (losing_congr h ctx).mpr losing
  by_cases inside : F ∈ T
  · have exactL : ∀ family, family ∈ T ↔ TrapSupport ctx F family := by
      intro family
      rw [trap_support_transport h, exact]
      constructor
      · exact Or.inr
      · rintro (same | tail)
        · rw [same]; exact (exact F).mp inside
        · exact tail
    simp only [inside, if_true] at fits ⊢
    obtain ⟨trap, accepted, used⟩ := trap_complete_with_support losingF exactL (by omega)
    exact ⟨trap, accepted, by rw [used]; omega⟩
  · have exactL : ∀ family, family ∈ F :: T ↔ TrapSupport ctx F family := by
      intro family
      rw [trap_support_transport h, List.mem_cons, exact]
    simp only [inside, if_false] at fits ⊢
    obtain ⟨trap, accepted, used⟩ := trap_complete_with_support losingF exactL
      (by simp only [List.length_cons]; omega)
    exact ⟨trap, accepted, by rw [used, List.length_cons]; omega⟩

/-! ## Checked-object transport (Route A)

A positive certificate carries no family: the checker computes every node's
family from the caller's start, and no edge enters node 0. Acceptance from
one start therefore gives acceptance of the same certificate, at the same
height, from every equivalent start; the node conditions hold against the
families with the start replaced. -/

private theorem validate_shape (cert : delayed_evidence.Certificate) :
    ∀ n (index : U8), index.val + n = cert.used.val →
      delayed_evidence.validate cert index = ok none → cert.used.val ≤ 64 →
      ∀ k, index.val ≤ k → k < cert.used.val →
        ((nodeAt cert k).kind = .Stop → (nodeAt cert k).input = none) ∧
        ((nodeAt cert k).kind = .Act → (nodeAt cert k).claim = .Regime .Frozen) := by
  intro n
  induction n with
  | zero => intro index sum _ _ k l u; omega
  | succ n ih =>
    intro index sum h cap k l u
    rw [validate_unfold] at h; unfold validateB at h
    have early : ¬ index >= cert.used := by rw [u8_ge]; omega
    simp only [early, if_false, getF_of_lt (a := cert.nodes) (k := index.val)
      (by rw [len64]; omega) blankNode, bind_tc_ok] at h
    obtain ⟨i1, added, i1v⟩ := u8_succ index (by have := u8_bound cert.used; omega)
    have both : (((nodeAt cert index.val).kind = .Stop → (nodeAt cert index.val).input = none) ∧
        ((nodeAt cert index.val).kind = .Act →
          (nodeAt cert index.val).claim = .Regime .Frozen)) ∧
        delayed_evidence.validate cert i1 = ok none := by
      unfold nodeAt
      revert h
      obtain ⟨kind, input, claim, children⟩ := cert.nodes.val.getD index.val blankNode
      cases kind <;> simp only [reduceCtorEq, false_implies, true_and, and_true, forall_const]
      · cases input <;> simp only [true_and, reduceCtorEq, false_and, imp_false]
        · cases delayed_evidence.slots_bounded children cert.used 0#u8 with
          | ok o => cases o <;> simp [added]
          | fail _ => simp
          | div => simp
        · simp
      · cases claim with
        | Regime model =>
          cases model <;> simp only [delayed_evidence.canonical_claim, bind_tc_ok,
            Bool.false_eq_true, if_false, if_true, true_and]
          · cases delayed_evidence.slots_bounded children cert.used 0#u8 with
            | ok o => cases o <;> simp [added]
            | fail _ => simp
            | div => simp
          all_goals simp
        | Current _ => simp [delayed_evidence.canonical_claim]
    by_cases at_index : k = index.val
    · subst at_index; exact both.1
    · exact ih i1 (by omega) both.2 cap k (by omega) u

private theorem accepted_validated {cert : delayed_evidence.Certificate} {ctx : Context}
    {sharing : Sharing} {start : Family} {h : U8}
    (accepted : delayed_evidence.check_positive cert ctx sharing start = ok (.Accepted h)) :
    delayed_evidence.validate cert 0#u8 = ok none := by
  simp only [delayed_evidence.check_positive] at accepted
  rw [check_unfold] at accepted; unfold checkB at accepted
  by_cases zero : cert.used = 0#u8
  · simp [zero] at accepted
  by_cases large : cert.used > 64#u8
  · simp [zero, large] at accepted
  simp only [zero, large, ↓reduceIte] at accepted
  obtain ⟨o, validated, rest⟩ := bind_eq_ok.mp accepted
  cases o with
  | none => exact validated
  | some v =>
    simp only [Result.ok.injEq] at rest; subst rest
    exact (validate_rejects cert 256 0#u8 _ (by simp) validated).elim

/-- **Positive transport** (RQ40, Route A): a certificate accepted in DAG mode
    from a start is accepted, at the same height, from every equivalent
    start. -/
theorem positive_transport {cert : delayed_evidence.Certificate} {ctx : Context} {F G : Family}
    {h : U8} (equiv : Equiv F G)
    (accepted : delayed_evidence.check_positive cert ctx .Dag G = ok (.Accepted h)) :
    delayed_evidence.check_positive cert ctx .Dag F = ok (.Accepted h) := by
  obtain ⟨E, S, H, valid, top⟩ := check_post cert none ctx .Dag G h accepted
  have validated := accepted_validated accepted
  let E' := Function.update E 0 F
  have far : ∀ j, j ≠ 0 → E' j = E j := fun j ne => Function.update_of_ne ne _ _
  have equivE : ∀ k, Equiv (E' k) (E k) := by
    intro k
    by_cases zero : k = 0
    · subst zero
      simp only [E', Function.update_self, valid.root]
      exact equiv
    · rw [far k zero]; exact equiv_refl _
  have payload := validate_shape cert cert.used.val 0#u8 (by simp) validated valid.cap
  have shaped : ∀ k < cert.used.val, Shaped cert k := by
    intro k hk
    obtain ⟨stopIn, actClaim⟩ := payload k (by simp) hk
    refine ⟨stopIn, actClaim, fun q hq => ?_⟩
    by_cases absent : childAt (nodeAt cert k) q = 255#u8
    · exact Or.inl absent
    · exact Or.inr (valid.bounded k hk q hq absent)
  have semantic : Semantic ctx cert E' := {
    nonempty := fun k hk => by
      rw [nonempty_congr (equivE k)]; exact (valid.nodes k hk).2.1
    stops := fun k hk kind => by
      obtain ⟨_, _, rest⟩ := valid.nodes k hk
      rw [kind] at rest
      obtain ⟨absent, allowed, holds⟩ := rest
      exact ⟨absent, allowed, by rw [holds_congr (equivE k)]; exact holds⟩
    acts := fun k hk kind => by
      obtain ⟨_, _, rest⟩ := valid.nodes k hk
      rw [kind] at rest
      obtain ⟨slots, possible⟩ := rest
      unfold ActOK
      rw [succ_congr (equivE k)]
      refine ⟨fun q hq => ?_, possible⟩
      have slot := slots q hq
      unfold SlotOK at slot
      revert slot
      cases succ ctx.row ctx.interface (E k) (nodeAt cert k).input q with
      | none => exact id
      | some next =>
        rintro ⟨ne, later, exact, _⟩
        exact ⟨ne, later, valid.bounded k hk q hq ne, by rw [far _ (by omega)]; exact exact⟩
    reached := fun j hj positive => by
      rcases valid.covered j hj with zero | ⟨p, q, lt, hq, act, ne, at'⟩
      · omega
      · exact ⟨p, lt, act, q, hq, ne, at'⟩ }
  have heights : ∀ k < cert.used.val, HeightOK cert H k := by
    intro k hk
    obtain ⟨below, equation⟩ := valid.heights k hk
    unfold HeightOK
    revert equation
    cases kind : (nodeAt cert k).kind with
    | Stop => exact id
    | Act =>
      rintro ⟨all, one | attained⟩
      · obtain ⟨_, _, rest⟩ := valid.nodes k hk
        rw [kind] at rest
        obtain ⟨slots, q, hq, possible⟩ := rest
        have slot := slots q hq
        unfold SlotOK at slot
        cases e : succ ctx.row ctx.interface (E k) (nodeAt cert k).input q with
        | none => exact absurd e possible
        | some next =>
          rw [e] at slot
          obtain ⟨ne, _, _, _⟩ := slot
          have lower := all q hq ne
          refine ⟨below, fun q' hq' ne' => ?_, q, hq, ne, by omega⟩
          have := all q' hq' ne'; omega
      · obtain ⟨q, hq, ne, eq⟩ := attained
        exact ⟨below, fun q' hq' ne' => by have := all q' hq' ne'; omega, q, hq, ne, by omega⟩
  obtain ⟨v, accepted', height⟩ := check_accept cert ctx F E' H valid.positive valid.cap shaped
    (Function.update_self _ _ _) semantic heights
  have same : v = h := by rw [u8_eq]; omega
  rw [accepted', same]

/-- A family's slot under an input whose successor is in the list; 0 where
    none is. -/
noncomputable def memberSlot (ctx : Context) (L : List Family) (family : Family)
    (u : Option Pull) : Nat :=
  open Classical in
  if hx : ∃ q next, next ∈ L ∧ succ ctx.row ctx.interface family u q = some next then
    Classical.choose hx
  else 0

private theorem member_slot_spec {ctx : Context} {L : List Family} {family : Family}
    {u : Option Pull} (hx : ∃ q next, next ∈ L ∧ succ ctx.row ctx.interface family u q = some next) :
    ∃ next, next ∈ L ∧ succ ctx.row ctx.interface family u (memberSlot ctx L family u) = some next := by
  classical
  simp only [memberSlot, dif_pos hx]
  exact Classical.choose_spec hx

/-- **Trap prepend** (RQ40, Route A): an accepted trap from a start gives every
    equivalent family an accepted trap with that family as a new first row,
    within capacity. The canonical rows, recurrent ones included, are kept. -/
theorem trap_prepend {trap : Trap} {ctx : Context} {C F : Family}
    (accepted : delayed_evidence.check_trap trap ctx C = ok .Accepted) (equiv : Equiv F C)
    (room : trap.used.val + 1 ≤ 64) :
    ∃ t : Trap, delayed_evidence.check_trap t ctx F = ok .Accepted ∧
      t.used.val = trap.used.val + 1 := by
  obtain ⟨positive, _, root, rows⟩ := trap_post trap ctx C accepted
  let R := (List.range trap.used.val).map (trapRowAt trap)
  let L := F :: R
  have inR : ∀ r < trap.used.val, trapRowAt trap r ∈ L := fun r hr =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
  have cover : ∀ family ∈ L, ∃ r < trap.used.val, Equiv family (trapRowAt trap r) := by
    intro family member
    rcases List.mem_cons.mp member with same | inside
    · exact ⟨0, positive, by rw [same, root]; exact equiv⟩
    · obtain ⟨r, hr, at'⟩ := List.mem_map.mp inside
      exact ⟨r, List.mem_range.mp hr, by rw [← at']; exact equiv_refl _⟩
  have step : ∀ family ∈ L, ∀ u, ∃ next, next ∈ L ∧
      succ ctx.row ctx.interface family u (memberSlot ctx L family u) = some next := by
    intro family member u
    obtain ⟨r, hr, e⟩ := cover family member
    obtain ⟨_, _, cells⟩ := rows r hr
    obtain ⟨q, d, _, hd, found⟩ := cells u
    exact member_slot_spec ⟨q, _, inR d hd, by rw [succ_congr e]; exact found⟩
  have length : L.length = trap.used.val + 1 := by simp [L, R]
  have closed : Closed ctx F L (memberSlot ctx L) := {
    first := rfl
    fits := by rw [length]; exact room
    full := fun family member => by
      obtain ⟨r, hr, e⟩ := cover family member
      rw [nonempty_congr e]; exact (rows r hr).1
    open' := fun family member => by
      obtain ⟨r, hr, e⟩ := cover family member
      rw [goal_congr e]
      exact (reached_goal_set (rows r hr).1).mp (rows r hr).2.1
    narrow := fun family member u w hw => by
      obtain ⟨_, _, e⟩ := step family member u
      exact succ_lt_width e hw
    closed := fun family member u => step family member u }
  obtain ⟨accepted', used⟩ := trap_encode_accepts closed
  exact ⟨_, accepted', by rw [used, length]⟩

section Fixtures

open Ethos.Verification.CertificateBundle

/-! ## Kernel regressions

The Frozen singleton gap (RQ40 §13.2): the canonical family `family 16 0 0`
(the mean at the mean old lean) and `family 2 0 0` (the mean at the
deficiency old lean) share one marginal. Under a false law assertion the
canonical source's one-row self-loop is accepted; the same row rooted at the
alternative family is rejected, since its every successor is the canonical
family; the alternative needs the canonical row as well, two rows. Cells are
in the harness order (zero pull, toward deficiency, toward excess). -/

/-- The canonical family of the alternative start is the canonical source. -/
theorem frozen_pair_canonical : canonical (family 2 0 0) = family 16 0 0 := by decide +kernel

/-- One row, every input reporting the mean and returning to row 0. -/
def frozenLoop (root : Nat) (interface : Interface) : Trap :=
  match interface with
  | .Rich => trap [trapRow root 0 0 (7#u8, 0#u8) (1#u8, 0#u8) (13#u8, 0#u8)] (by simp)
  | .Coarse => trap [trapRow root 0 0 (1#u8, 0#u8) (1#u8, 0#u8) (1#u8, 0#u8)] (by simp)

/-- The alternative start, then the canonical source's self-loop. -/
def frozenPair (interface : Interface) : Trap :=
  match interface with
  | .Rich => trap [trapRow 2 0 0 (7#u8, 1#u8) (1#u8, 1#u8) (13#u8, 1#u8),
      trapRow 16 0 0 (7#u8, 1#u8) (1#u8, 1#u8) (13#u8, 1#u8)] (by simp)
  | .Coarse => trap [trapRow 2 0 0 (1#u8, 1#u8) (1#u8, 1#u8) (1#u8, 1#u8),
      trapRow 16 0 0 (1#u8, 1#u8) (1#u8, 1#u8) (1#u8, 1#u8)] (by simp)

theorem frozen_gap (row : Triad) (interface : Interface) :
    delayed_evidence.check_trap (frozenLoop 16 interface)
        ⟨row, interface, .AssertRegime .Assimilation⟩ (family 16 0 0) = ok .Accepted ∧
    delayed_evidence.check_trap (frozenLoop 2 interface)
        ⟨row, interface, .AssertRegime .Assimilation⟩ (family 2 0 0) =
      ok (.DestinationMismatch 0#u8 0#u8) ∧
    delayed_evidence.check_trap (frozenPair interface)
        ⟨row, interface, .AssertRegime .Assimilation⟩ (family 2 0 0) = ok .Accepted := by
  refine ⟨?_, ?_, ?_⟩ <;> cases interface <;> cases row <;>
    exact check_trap_of_N _ _ _ _ (by decide +kernel)

/-! The rank DAG of the lean's identification from the pair (`family 56 56
0`, the mean old lean) is accepted at height 1 from the alternative start at
the deficiency old lean, by evaluation and by `positive_transport`. -/

/-- The pair at the deficiency old lean. -/
def pairBelow : Family := family 7 7 0

theorem pair_below_equiv : Equiv pairBelow richRankIdentifyLeanStart :=
  canonical_congr.mpr (by decide +kernel)

theorem rank_alternative_accepted (row : Triad) :
    delayed_evidence.check_positive richRankIdentifyLean ⟨row, .Rich, .IdentifyLean⟩ .Dag
      pairBelow = ok (.Accepted 1#u8) ∧
    delayed_evidence.check_positive coarseRankIdentifyLean ⟨row, .Coarse, .IdentifyLean⟩ .Dag
      pairBelow = ok (.Accepted 1#u8) := by
  refine ⟨?_, ?_⟩ <;> cases row <;> exact positive_of_N (by decide +kernel)

theorem rank_alternative_transported (row : Triad) :
    delayed_evidence.check_positive richRankIdentifyLean ⟨row, .Rich, .IdentifyLean⟩ .Dag
      pairBelow = ok (.Accepted 1#u8) :=
  positive_transport pair_below_equiv (rank_rich_lean_accepted row).1

end Fixtures

/-- info: 'Ethos.Verification.MarginalTransport.equiv_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms equiv_refl

/-- info: 'Ethos.Verification.MarginalTransport.equiv_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms equiv_symm

/-- info: 'Ethos.Verification.MarginalTransport.equiv_trans' does not depend on any axioms -/
#guard_msgs in
#print axioms equiv_trans

/-- info: 'Ethos.Verification.MarginalTransport.canonical_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms canonical_equiv

/-- info: 'Ethos.Verification.MarginalTransport.canonical_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms canonical_congr

/-- info: 'Ethos.Verification.MarginalTransport.succ_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms succ_congr

/-- info: 'Ethos.Verification.MarginalTransport.nonempty_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nonempty_congr

/-- info: 'Ethos.Verification.MarginalTransport.holds_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms holds_congr

/-- info: 'Ethos.Verification.MarginalTransport.reached_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reached_congr

/-- info: 'Ethos.Verification.MarginalTransport.goal_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goal_congr

/-- info: 'Ethos.Verification.MarginalTransport.W_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms W_congr

/-- info: 'Ethos.Verification.MarginalTransport.rank_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_congr

/-- info: 'Ethos.Verification.MarginalTransport.win_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms win_congr

/-- info: 'Ethos.Verification.MarginalTransport.losing_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms losing_congr

/-- info: 'Ethos.Verification.MarginalTransport.select_input_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_input_congr

/-- info: 'Ethos.Verification.MarginalTransport.select_claim_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_claim_congr

/-- info: 'Ethos.Verification.MarginalTransport.chosen_slot_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chosen_slot_congr

/-- info: 'Ethos.Verification.MarginalTransport.chosen_next_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chosen_next_congr

/-- info: 'Ethos.Verification.MarginalTransport.support_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms support_transport

/-- info: 'Ethos.Verification.MarginalTransport.positive_complete_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms positive_complete_transport

/-- info: 'Ethos.Verification.MarginalTransport.trap_support_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_support_transport

/-- info: 'Ethos.Verification.MarginalTransport.trap_complete_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms trap_complete_transport

/-- info: 'Ethos.Verification.MarginalTransport.positive_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive_transport

/-- info: 'Ethos.Verification.MarginalTransport.trap_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap_prepend

/-- info: 'Ethos.Verification.MarginalTransport.frozen_pair_canonical' depends on axioms: [propext] -/
#guard_msgs in
#print axioms frozen_pair_canonical

/-- info: 'Ethos.Verification.MarginalTransport.frozen_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frozen_gap

/-- info: 'Ethos.Verification.MarginalTransport.pair_below_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pair_below_equiv

/-- info: 'Ethos.Verification.MarginalTransport.rank_alternative_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rank_alternative_accepted

/-- info: 'Ethos.Verification.MarginalTransport.rank_alternative_transported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rank_alternative_transported

end Ethos.Verification.MarginalTransport
