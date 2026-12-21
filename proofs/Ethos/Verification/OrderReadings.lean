import Ethos.Verification.OrderCuts
import Ethos.Verification.OrderSweep

/-!
Read each column of the emitted mask operations as an independent
question. Distinguish a forced comparison in the chronology from
an implication about which reports preceded acquisition.
-/

namespace Ethos.Verification.OrderReadings

open Aeneas Aeneas.Std Result readings OrderSweep OrderExtensions Relation

set_option autoImplicit false

variable {E : Type}

def Exact (pre : E → E → Prop) (B A : Set E) (x y : E) (answer : OrderAnswer) : Prop :=
  let possible := ∃ lin, Compatible pre B A lin
  let earlier := ∀ lin, Compatible pre B A lin → lin x y
  let implied := ∀ s, Cut pre B A s → y ∈ s → x ∈ s
  match answer with
  | .Inconsistent => ¬possible
  | .PrecedesOrEquals => possible ∧ earlier ∧ implied
  | .PrefixOnly => possible ∧ ¬earlier ∧ implied
  | .Unforced => possible ∧ ¬earlier ∧ ¬implied

theorem observe_exact {pre : E → E → Prop} {B A : Set E} {x y : E}
    (order : IsPartialOrder E pre) {conflict related before after : Bool}
    (bad : conflict = true ↔ ¬Consistent pre B A) (edge : related = true ↔ pre x y)
    (left : before = true ↔ ∃ b ∈ B, pre x b) (right : after = true ↔ ∃ a ∈ A, pre a y) :
    ∃ ans, observe_order conflict related before after = ok ans ∧ Exact pre B A x y ans := by
  by_cases clear : Consistent pre B A
  · have clean : conflict = false := Bool.eq_false_iff.mpr (mt bad.mp (not_not.mpr clear))
    simp only [observe_order, clean, Bool.false_eq_true, if_false, Bool.or_eq_true,
      Bool.and_eq_true, Exact, compatible_iff order, forced_iff order clear,
      OrderCuts.implication_iff order clear, edge, left, right]
    split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> grind
  · refine ⟨.Inconsistent, by rw [bad.mpr clear]; rfl, ?_⟩
    exact mt (compatible_iff order _ _).mp clear

private theorem shared_bit {g : E → E → Prop} {B A : Set E}
    {f b : E → U64} {i : Fin 64}
    (before : ∀ x, On (b x) i ↔ ∃ y ∈ B, ReflTransGen g x y)
    (after : ∀ x, On (f x) i ↔ ∃ y ∈ A, ReflTransGen g y x) :
    (∃ x, On (b x) i ∧ On (f x) i) ↔ ¬Consistent (ReflTransGen g) B A := by
  constructor
  · rintro ⟨x, lo, hi⟩ clear
    obtain ⟨z, hz, xz⟩ := (before x).mp lo
    obtain ⟨y, hy, yx⟩ := (after x).mp hi
    exact clear y hy z hz (yx.trans xz)
  · intro bad
    by_contra none
    exact bad fun y hy z hz yz => none ⟨y, (before y).mpr ⟨z, hz, yz⟩,
      (after y).mpr ⟨y, hy, .refl⟩⟩

/-- Rust visits edges grouped by source, reversing that source order for the reverse pass. -/
theorem scheduled_of_rank {forward backward : List (E × E)} (rank : E → Nat)
    (strict : ∀ x y, Edge forward x y → rank x < rank y)
    (same : Edge backward = Function.swap (Edge forward))
    (asc : forward.Pairwise fun a b => rank a.1 ≤ rank b.1)
    (desc : backward.Pairwise fun a b => rank b.2 ≤ rank a.2) :
    Acyclic (Edge forward) ∧ Scheduled forward ∧ Scheduled backward := by
  have increases {x y : E} (p : TransGen (Edge forward) x y) : rank x < rank y := by
    induction p with
    | single edge => exact strict _ _ edge
    | tail _ edge ih => exact ih.trans (strict _ _ edge)
  refine ⟨fun x loop => (lt_irrefl _ (increases loop)), ?_, ?_⟩
  · refine asc.imp_of_mem ?_
    intro a b _ hb le sameVertex
    have lt : rank b.1 < rank b.2 := strict _ _ hb
    rw [sameVertex] at le
    exact lt.not_ge le
  · refine desc.imp_of_mem ?_
    intro a b ha _ le sameVertex
    have rev : Edge backward a.1 a.2 := ha
    rw [same] at rev
    have lt : rank a.2 < rank a.1 := strict _ _ rev
    rw [← sameVertex] at le
    exact lt.not_ge le

variable [DecidableEq E] {Q : Type}

def batch (forward backward : List (E × E)) (vertices : List E)
    (before after source : E → U64) (lane : Q → Fin 64) (x y : Q → E) :
    Result (Q → Result OrderAnswer) := do
  let reached ← forward.foldlM pass source
  let later ← forward.foldlM pass after
  let earlier ← backward.foldlM pass before
  let bad ← conflicts earlier later vertices
  ok fun i =>
    let bit := (lane i).val
    observe_order (bad.bv.getLsbD bit) ((reached (y i)).bv.getLsbD bit)
      ((earlier (x i)).bv.getLsbD bit) ((later (y i)).bv.getLsbD bit)

/-- Only active lanes require seeds. Unused bits have no effect on the answers. -/
theorem batch_exact {forward backward : List (E × E)} {vertices : List E}
    (dag : Acyclic (Edge forward)) (fwd : Scheduled forward) (back : Scheduled backward)
    (same : Edge backward = Function.swap (Edge forward)) (all : ∀ x, x ∈ vertices)
    (before after source : E → U64) (lane : Q → Fin 64) (x y : Q → E)
    (seed : ∀ i v, On (source v) (lane i) ↔ v = x i) :
    ∃ answers, batch forward backward vertices before after source lane x y = ok answers ∧
      ∀ i, ∃ ans, answers i = ok ans ∧
        Exact (ReflTransGen (Edge forward)) {e | On (before e) (lane i)} {e | On (after e) (lane i)}
          (x i) (y i) ans := by
  obtain ⟨reached, reachRun, reach⟩ := exact_sweep fwd source
  obtain ⟨later, laterRun, hi⟩ := exact_sweep fwd after
  obtain ⟨earlier, earlierRun, lo⟩ := exact_sweep back before
  obtain ⟨blocked, blockRun, bad⟩ := conflict_exact earlier later vertices all
  unfold batch
  rw [reachRun, laterRun, earlierRun]
  simp only [bind_tc_ok, blockRun]
  refine ⟨_, rfl, fun i => ?_⟩
  have lower (v : E) : On (earlier v) (lane i) ↔
      ∃ z, On (before z) (lane i) ∧ ReflTransGen (Edge forward) v z := by
    rw [lo, same]
    exact exists_congr fun z => and_congr_right fun _ => ⟨fun p => p.swap, fun p => p.swap⟩
  apply observe_exact dag.partialOrder
  · exact (bad (lane i)).trans (shared_bit lower (hi (lane i)))
  · change On (reached (y i)) (lane i) ↔ _
    simp only [reach, seed, exists_eq_left]
  · exact lower _
  · exact hi (lane i) _

/-- info: 'Ethos.Verification.OrderReadings.observe_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms observe_exact

/-- info: 'Ethos.Verification.OrderReadings.scheduled_of_rank' does not depend on any axioms -/
#guard_msgs in
#print axioms scheduled_of_rank

/-- info: 'Ethos.Verification.OrderReadings.batch_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms batch_exact

end Ethos.Verification.OrderReadings
