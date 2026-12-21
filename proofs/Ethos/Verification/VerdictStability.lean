import Readings.Funs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Logic.Relation

/-!
# When equal verdict totals exclude individual changes

The appeal is directed to the judge (Ῥητ. Α.1 1354a15-25), and passions can
alter judgments (Ῥητ. Β.1 1378a19-22). The two columns here are supplied
potential verdicts for the same judges, case and evidence. Every judge counts
once. Equalities concern exact population histograms. A fixed verdict is
always permitted. A changed verdict must follow a supplied directed edge.
-/

namespace Ethos.Verification.VerdictStability

open Relation

variable {Verdict : Type}


/-- Each row records one judge's two potential verdicts. -/
def SameTally (rows : List (Verdict × Verdict)) : Prop :=
  (rows.map Prod.fst).Perm (rows.map Prod.snd)

theorem same_tally_iff_counts [BEq Verdict] [LawfulBEq Verdict] (rows : List (Verdict × Verdict)) :
    SameTally rows ↔ ∀ v, (rows.map Prod.fst).count v = (rows.map Prod.snd).count v :=
  List.perm_iff_count

private theorem sums_equal_of_perm {before after : List Nat} (h : before.Perm after) :
    before.sum = after.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sum_ranks (rank : Verdict → Nat) (rows : List (Verdict × Verdict))
    (upward : ∀ row ∈ rows, row.1 = row.2 ∨ rank row.1 < rank row.2) :
    let before := (rows.map (rank ∘ Prod.fst)).sum
    let after := (rows.map (rank ∘ Prod.snd)).sum
    before ≤ after ∧ (before = after → ∀ row ∈ rows, row.1 = row.2) := by
  induction rows with
  | nil => simp
  | cons first rest ih =>
    have allowed := upward first (by simp)
    obtain ⟨rest_le, rest_eq⟩ := ih (fun row member => upward row (List.mem_cons_of_mem _ member))
    have first_le : rank first.1 ≤ rank first.2 := by
      rcases allowed with same | increased
      · simp [same]
      · exact Nat.le_of_lt increased
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    constructor
    · omega
    · intro sums row member
      rcases List.mem_cons.1 member with rfl | member
      · rcases allowed with same | increased
        · exact same
        · omega
      · exact rest_eq (by omega) row member

/-- A common strict rank on all genuine changes rules out cancellation. -/
theorem unchanged_of_balanced_ranked (rank : Verdict → Nat) (rows : List (Verdict × Verdict))
    (upward : ∀ row ∈ rows, row.1 = row.2 ∨ rank row.1 < rank row.2)
    (balanced : SameTally rows) : ∀ row ∈ rows, row.1 = row.2 := by
  have sums := sums_equal_of_perm (balanced.map rank)
  simp only [List.map_map] at sums
  exact (sum_ranks rank rows upward).2 sums

/-- Close a supplied path by returning to its first verdict. -/
def closeWalk (start : Verdict) : Verdict → List Verdict → List (Verdict × Verdict)
  | current, [] => [(current, start)]
  | current, next :: rest => (current, next) :: closeWalk start next rest

private theorem before_walk (start current : Verdict) (rest : List Verdict) :
    (closeWalk start current rest).map Prod.fst = current :: rest := by
  induction rest generalizing current with
  | nil => rfl
  | cons _ _ ih => simp [closeWalk, ih]

private theorem after_walk (start current : Verdict) (rest : List Verdict) :
    (closeWalk start current rest).map Prod.snd = rest ++ [start] := by
  induction rest generalizing current with
  | nil => rfl
  | cons _ _ ih => simp [closeWalk, ih]

theorem cycle_keeps_tally (start : Verdict) (rest : List Verdict) :
    SameTally (closeWalk start start rest) := by
  change ((closeWalk start start rest).map Prod.fst).Perm ((closeWalk start start rest).map Prod.snd)
  rw [before_walk, after_walk]
  exact List.perm_append_comm (l₁ := [start]) (l₂ := rest)

/-- A cycle of permitted genuine changes preserves the marginal tally. -/
theorem allowed_cycle_hides_changes (change : Verdict → Verdict → Prop)
    (irreflexive : ∀ v, ¬ change v v) (start : Verdict) (rest : List Verdict)
    (allowed : ∀ row ∈ closeWalk start start rest, change row.1 row.2) :
    SameTally (closeWalk start start rest) ∧
      ∀ row ∈ closeWalk start start rest, row.1 ≠ row.2 := by
  refine ⟨cycle_keeps_tally start rest, ?_⟩
  intro row member same
  have witnessed := allowed row member
  rw [same] at witnessed
  exact irreflexive _ witnessed

/-- A move between different labels; flags on the diagonal have no effect. -/
def Genuine (change : Verdict → Verdict → Prop) (x y : Verdict) : Prop := x ≠ y ∧ change x y

/-- Only labels with positive multiplicity in the given histogram can change. -/
def Supported (hist : List Verdict) (change : Verdict → Verdict → Prop) (x y : Verdict) : Prop :=
  x ∈ hist ∧ y ∈ hist ∧ Genuine change x y

def Acyclic (edge : Verdict → Verdict → Prop) : Prop := ∀ x, ¬TransGen edge x x

def Profile (hist : List Verdict) (change : Verdict → Verdict → Prop)
    (rows : List (Verdict × Verdict)) : Prop :=
  (rows.map Prod.fst).Perm hist ∧ (rows.map Prod.snd).Perm hist ∧
    ∀ p ∈ rows, p.1 = p.2 ∨ change p.1 p.2

/-- Every histogram has an all-fixed profile, independently of the supplied change flags. -/
theorem diagonal_profile (hist : List Verdict) (change : Verdict → Verdict → Prop) :
    Profile hist change (hist.map (fun v => (v, v))) ∧
      ∀ p ∈ hist.map (fun v => (v, v)), p.1 = p.2 := by
  have fixedRows : ∀ p ∈ hist.map (fun v => (v, v)), p.1 = p.2 := by
    intro p member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl
  refine ⟨⟨?_, ?_, fun p hp => .inl (fixedRows p hp)⟩, fixedRows⟩ <;>
    simp [List.map_map, Function.comp_def]

def RigidAt (hist : List Verdict) (change : Verdict → Verdict → Prop) : Prop :=
  ∀ rows, Profile hist change rows → ∀ p ∈ rows, p.1 = p.2

def SimpleCycle (edge : Verdict → Verdict → Prop) (first : Verdict) (rest : List Verdict) : Prop :=
  (first :: rest).Nodup ∧ List.IsChain edge (first :: (rest ++ [first]))

private theorem walk_edges (edge : Verdict → Verdict → Prop) (first current : Verdict)
    (rest : List Verdict) :
    (∀ p ∈ closeWalk first current rest, edge p.1 p.2) ↔
    List.IsChain edge (current :: (rest ++ [first])) := by
  induction rest generalizing current with
  | nil => simp [closeWalk]
  | cons next tail ih =>
    simp only [closeWalk, List.cons_append, List.forall_mem_cons, List.isChain_cons_cons, ih]

/-- Ancestors drawn from the histogram suffice even when the ambient label type is infinite. -/
theorem rigidity_of_acyclic (hist : List Verdict) (change : Verdict → Verdict → Prop)
    (noCycle : Acyclic (Supported hist change)) : RigidAt hist change := by
  classical
  let ancestors (y : Verdict) := hist.toFinset.filter (fun x => TransGen (Supported hist change) x y)
  have mem (x y : Verdict) : x ∈ ancestors y ↔ x ∈ hist ∧ TransGen (Supported hist change) x y := by
    simp [ancestors]
  have increases {x y : Verdict} (e : Supported hist change x y) :
      (ancestors x).card < (ancestors y).card := by
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (fun z hz => (mem z y).2
      ⟨((mem z x).1 hz).1, ((mem z x).1 hz).2.tail e⟩)).2
    exact ⟨x, (mem x y).2 ⟨e.1, .single e⟩, fun hx => noCycle x ((mem x x).1 hx).2⟩
  rintro rows ⟨before, after, legal⟩
  apply unchanged_of_balanced_ranked (fun x => (ancestors x).card) rows _ (before.trans after.symm)
  intro p hp
  by_cases same : p.1 = p.2
  · exact .inl same
  · apply Or.inr
    exact increases ⟨before.mem_iff.mp (List.mem_map.mpr ⟨p, hp, rfl⟩),
      after.mem_iff.mp (List.mem_map.mpr ⟨p, hp, rfl⟩), same, (legal p hp).resolve_left same⟩

/-- Use one judge of each cycle label and pad all remaining histogram occurrences with fixed rows. -/
theorem realize_supported_cycle (hist : List Verdict) (change : Verdict → Verdict → Prop)
    (first : Verdict) (rest : List Verdict) (cyc : SimpleCycle (Supported hist change) first rest) :
    ∃ rows, Profile hist change rows ∧ ∃ p ∈ rows, p.1 ≠ p.2 := by
  let walk := closeWalk first first rest
  have edges : ∀ p ∈ walk, Supported hist change p.1 p.2 := (walk_edges ..).mpr cyc.2
  have b : walk.map Prod.fst = first :: rest := before_walk ..
  have nodes : first :: rest ⊆ hist := by
    intro x hx
    rw [← b] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (edges _ hp).1
  obtain ⟨intermediate, perm, sub⟩ := List.subperm_iff.mp (cyc.1.subperm nodes)
  obtain ⟨leftover, pad⟩ := sub.exists_perm_append
  have padded : ((first :: rest) ++ leftover).Perm hist := pad.symm.trans perm
  let fixedRows := leftover.map (fun x => (x, x))
  have fb : fixedRows.map Prod.fst = leftover := by simp [fixedRows, List.map_map, Function.comp_def]
  have fa : fixedRows.map Prod.snd = leftover := by simp [fixedRows, List.map_map, Function.comp_def]
  refine ⟨walk ++ fixedRows, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [List.map_append, b, fb] using padded
  · rw [List.map_append, fa]
    have rotated : (walk.map Prod.snd).Perm (first :: rest) := b ▸ (cycle_keeps_tally first rest).symm
    exact (rotated.append_right _).trans padded
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact .inr (edges _ hp).2.2.2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      exact .inl rfl
  · have firstMem : first ∈ walk.map Prod.fst := b ▸ List.mem_cons_self
    obtain ⟨p, hp, _⟩ := List.mem_map.mp firstMem
    exact ⟨p, List.mem_append_left _ hp, (edges _ hp).2.2.1⟩

section ClosedWalk

variable {α : Type} {r : α → α → Prop}

private theorem duplicate_split {vertices : List α} (h : ¬ vertices.Nodup) :
    ∃ leading x middle trailing, vertices = leading ++ x :: (middle ++ x :: trailing) := by
  induction vertices with
  | nil => exact False.elim (h List.nodup_nil)
  | cons a rest ih =>
    by_cases present : a ∈ rest
    · obtain ⟨mid, trailing, eq⟩ := List.append_of_mem present
      exact ⟨[], a, mid, trailing, congrArg (a :: ·) eq⟩
    · obtain ⟨leading, x, mid, trailing, eq⟩ :=
        ih (fun nd => h (List.nodup_cons.2 ⟨present, nd⟩))
      exact ⟨a :: leading, x, mid, trailing, congrArg (a :: ·) eq⟩

private theorem chain_of_path {a b : α} (path : Relation.TransGen r a b) :
    ∃ inside, List.IsChain r (a :: (inside ++ [b])) := by
  induction path using Relation.TransGen.head_induction_on with
  | single edge => exact ⟨[], List.isChain_pair.2 edge⟩
  | head edge _ ih =>
    obtain ⟨inside, walk⟩ := ih
    exact ⟨_ :: inside, .cons_cons edge walk⟩

/-- A closed walk with at least one edge contains a closed walk with no repeated
vertices apart from its two endpoints. The basepoint may change. -/
theorem simple_cycle_of_closed_path {v : α} (path : Relation.TransGen r v v) :
    ∃ a inside, (a :: inside).Nodup ∧ List.IsChain r (a :: (inside ++ [a])) := by
  obtain ⟨inside, walk⟩ := chain_of_path path
  clear path
  generalize lenEq : inside.length = n
  induction n using Nat.strong_induction_on generalizing v inside with
  | h n prev =>
    by_cases distinct : (v :: inside).Nodup
    · exact ⟨v, inside, distinct, walk⟩
    · obtain ⟨leading, x, mid, trailing, split⟩ := duplicate_split distinct
      have all : List.IsChain r ((leading ++ x :: (mid ++ x :: trailing)) ++ [v]) := by
        rw [← split, List.cons_append]
        exact walk
      rw [List.append_assoc] at all
      have right : List.IsChain r ((x :: (mid ++ x :: trailing)) ++ [v]) :=
        all.right_of_append
      have segment : List.IsChain r (x :: (mid ++ [x])) := by
        have eq :
            (x :: (mid ++ x :: trailing)) ++ [v] =
              (x :: (mid ++ [x])) ++ (trailing ++ [v]) := by
          simp [List.append_assoc]
        rw [eq] at right
        exact right.left_of_append
      have sizes := congrArg List.length split
      simp only [List.length_cons, List.length_append] at sizes
      have shorter : mid.length < n := by omega
      exact prev mid.length shorter mid segment rfl

end ClosedWalk

/-- The exact common histogram is rigid precisely on its own positive support. -/
theorem fixed_histogram_iff_acyclic (hist : List Verdict) (change : Verdict → Verdict → Prop) :
    RigidAt hist change ↔ Acyclic (Supported hist change) := by
  constructor
  · intro rigid v closed
    obtain ⟨a, rest, simple⟩ := simple_cycle_of_closed_path closed
    obtain ⟨rows, profile, p, member, moved⟩ := realize_supported_cycle hist change a rest simple
    exact moved (rigid rows profile p member)
  · exact rigidity_of_acyclic hist change

/-- Over all finite panels the relevant graph consists of every permitted genuine change. -/
theorem every_panel_iff_acyclic (change : Verdict → Verdict → Prop) :
    (∀ rows : List (Verdict × Verdict), SameTally rows →
      (∀ p ∈ rows, p.1 = p.2 ∨ change p.1 p.2) → ∀ p ∈ rows, p.1 = p.2) ↔
      Acyclic (Genuine change) := by
  constructor
  · intro rigid v closed
    obtain ⟨a, rest, _, chain⟩ := simple_cycle_of_closed_path closed
    let rows := closeWalk a a rest
    have edges : ∀ p ∈ rows, Genuine change p.1 p.2 := (walk_edges ..).mpr chain
    have fixedRows := rigid rows (cycle_keeps_tally a rest) (fun p hp => .inr (edges p hp).2)
    have firstMem : a ∈ rows.map Prod.fst := by rw [show rows.map Prod.fst = a :: rest from before_walk ..]; simp
    obtain ⟨p, hp, _⟩ := List.mem_map.mp firstMem
    exact (edges p hp).1 (fixedRows p hp)
  · intro ac rows balanced legal
    let hist := rows.map Prod.fst
    have cut : Acyclic (Supported hist change) := fun x h =>
      ac x (TransGen.mono (fun _ _ e => e.2.2) h)
    exact rigidity_of_acyclic hist change cut rows ⟨.refl _, balanced.symm, legal⟩

/-! ## The three-verdict extracted fixture -/

open Aeneas Aeneas.Std Result readings

inductive Label where
  | first | second | third
  deriving DecidableEq

private instance (P : Label → Prop) [DecidablePred P] : Decidable (∀ l, P l) :=
  decidable_of_iff (P .first ∧ P .second ∧ P .third) ⟨
    fun ⟨ha, hb, hc⟩ l => by cases l <;> assumption,
    fun h => ⟨h _, h _, h _⟩⟩

def field (g : VerdictChanges) : Label → Label → Bool
  | .first, .second => g.first_to_second
  | .first, .third => g.first_to_third
  | .second, .first => g.second_to_first
  | .second, .third => g.second_to_third
  | .third, .first => g.third_to_first
  | .third, .second => g.third_to_second
  | _, _ => false

abbrev Edge (g : VerdictChanges) (x y : Label) : Prop := field g x y = true

def histogram (t : VerdictTotals) : List Label :=
  List.replicate t.first.val .first ++ List.replicate t.second.val .second ++
    List.replicate t.third.val .third

def countAt (t : VerdictTotals) : Label → Nat
  | .first => t.first.val
  | .second => t.second.val
  | .third => t.third.val

theorem histogram_count_exact (t : VerdictTotals) (x : Label) :
    (histogram t).count x = countAt t x := by
  cases x <;> simp [histogram, countAt, List.count_replicate]

theorem profile_iff_exact_counts (g : VerdictChanges) (t : VerdictTotals)
    (rows : List (Label × Label)) :
    Profile (histogram t) (Edge g) rows ↔
      (∀ x, (rows.map Prod.fst).count x = countAt t x) ∧
      (∀ x, (rows.map Prod.snd).count x = countAt t x) ∧
      ∀ p ∈ rows, p.1 = p.2 ∨ Edge g p.1 p.2 := by
  simp only [Profile, List.perm_iff_count, histogram_count_exact]

def restricted (g : VerdictChanges) (t : VerdictTotals) : VerdictChanges :=
  let a := decide (0 < t.first.val)
  let b := decide (0 < t.second.val)
  let c := decide (0 < t.third.val)
  ⟨g.first_to_second && a && b, g.first_to_third && a && c,
   g.second_to_first && b && a, g.second_to_third && b && c,
   g.third_to_first && c && a, g.third_to_second && c && b⟩

/-- Both endpoints must have a positive count. The six fields denote genuine changes. -/
theorem restricted_edge_iff (g : VerdictChanges) (t : VerdictTotals) (x y : Label) :
    Edge (restricted g t) x y ↔ Supported (histogram t) (Edge g) x y := by
  cases x <;> cases y <;>
    simp [Edge, field, restricted, Supported, Genuine, histogram, Nat.pos_iff_ne_zero] <;> tauto

def itinerary : VerdictCycle → Label × List Label
  | .FirstSecond => (.first, [.second])
  | .FirstThird => (.first, [.third])
  | .SecondThird => (.second, [.third])
  | .FirstSecondThird => (.first, [.second, .third])
  | .FirstThirdSecond => (.first, [.third, .second])

private def firstTwo : VerdictOrder → Label × Label
  | .FirstSecondThird => (.first, .second)
  | .FirstThirdSecond => (.first, .third)
  | .SecondFirstThird => (.second, .first)
  | .SecondThirdFirst => (.second, .third)
  | .ThirdFirstSecond => (.third, .first)
  | .ThirdSecondFirst => (.third, .second)

def rank (o : VerdictOrder) (x : Label) : Nat :=
  if x = (firstTwo o).1 then 0 else if x = (firstTwo o).2 then 1 else 2

def cycleChoice (g : VerdictChanges) : Option VerdictCycle :=
  if g.first_to_second && g.second_to_first then some .FirstSecond
  else if g.first_to_third && g.third_to_first then some .FirstThird
  else if g.second_to_third && g.third_to_second then some .SecondThird
  else if g.first_to_second && g.second_to_third && g.third_to_first then some .FirstSecondThird
  else if g.first_to_third && g.third_to_second && g.second_to_first then some .FirstThirdSecond
  else none

def orderChoice (g : VerdictChanges) : VerdictOrder :=
  if g.second_to_first || g.third_to_first then
    if g.first_to_second || g.third_to_second then
      if g.second_to_first then .ThirdSecondFirst else .ThirdFirstSecond
    else if g.third_to_first then .SecondThirdFirst else .SecondFirstThird
  else if g.third_to_second then .FirstThirdSecond else .FirstSecondThird

def Ordered (edge : Label → Label → Prop) (o : VerdictOrder) : Prop :=
  ∀ x y, edge x y → rank o x < rank o y

private def ValidChoice (g : VerdictChanges) : Option VerdictCycle → Prop
  | none => Ordered (Edge g) (orderChoice g)
  | some c => SimpleCycle (Edge g) (itinerary c).1 (itinerary c).2

private instance (g : VerdictChanges) (c : Option VerdictCycle) : Decidable (ValidChoice g c) := by
  cases c
  · unfold ValidChoice Ordered Edge
    infer_instance
  · unfold ValidChoice SimpleCycle Edge
    infer_instance

/-- Exhaustion of the six Boolean flags verifies each ordered certificate or simple cycle. -/
private theorem choice_valid (g : VerdictChanges) : ValidChoice g (cycleChoice g) := by
  obtain ⟨a, b, c, d, e, f⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem acyclic_of_rank {edge : Label → Label → Prop} {o : VerdictOrder}
    (h : Ordered edge o) : Acyclic edge := by
  have climb {x y} (path : TransGen edge x y) : rank o x < rank o y := by
    induction path with
    | single e => exact h _ _ e
    | tail _ e ih => exact ih.trans (h _ _ e)
  exact fun _ path => (Nat.lt_irrefl _) (climb path)

private theorem path_of_chain {edge : Verdict → Verdict → Prop} {a b : Verdict}
    (inside : List Verdict) (chain : List.IsChain edge (a :: (inside ++ [b]))) :
    TransGen edge a b := by
  induction inside generalizing a with
  | nil => exact .single (List.isChain_pair.mp chain)
  | cons v rest ih =>
    obtain ⟨first, remaining⟩ := List.isChain_cons_cons.mp chain
    exact (ih remaining).head first

theorem restrict_verdict_changes_exact (g : VerdictChanges) (t : VerdictTotals) :
    restrict_verdict_changes g t = ok (restricted g t) := by
  simp [restrict_verdict_changes, restricted, UScalar.lt_equiv]

theorem find_verdict_cycle_exact (g : VerdictChanges) : find_verdict_cycle g = ok (cycleChoice g) := by
  simp only [find_verdict_cycle, cycleChoice, apply_ite Result.ok]

/-- The order and cycle priorities retain the branch order of the emitted checker. -/
def classification (g : VerdictChanges) : VerdictChangeAssessment :=
  match cycleChoice g with
  | some c => .Cancellation c
  | none => .Stable (orderChoice g)

theorem assess_verdict_changes_exact (g : VerdictChanges) (t : VerdictTotals) :
    assess_verdict_changes g t = ok (classification (restricted g t)) := by
  simp only [assess_verdict_changes, restrict_verdict_changes_exact, find_verdict_cycle_exact,
    bind_tc_ok, classification]
  cases cycleChoice (restricted g t) <;>
    simp only [orderChoice, apply_ite VerdictChangeAssessment.Stable, apply_ite Result.ok]

private theorem no_choice_iff (g : VerdictChanges) : cycleChoice g = none ↔ Acyclic (Edge g) := by
  have good := choice_valid g
  cases choice : cycleChoice g with
  | none =>
    rw [choice] at good
    exact ⟨fun _ => acyclic_of_rank (o := orderChoice g) good, fun _ => rfl⟩
  | some c =>
    rw [choice] at good
    have simple : SimpleCycle (Edge g) (itinerary c).1 (itinerary c).2 := good
    exact ⟨fun h => by contradiction, fun ac => (ac _ (path_of_chain _ simple.2)).elim⟩

theorem find_none_iff_acyclic (g : VerdictChanges) :
    find_verdict_cycle g = ok none ↔ Acyclic (Edge g) := by
  rw [find_verdict_cycle_exact, Result.ok.injEq, no_choice_iff]

private theorem stable_result_iff (g : VerdictChanges) (t : VerdictTotals) (o : VerdictOrder) :
    assess_verdict_changes g t = ok (.Stable o) ↔
      cycleChoice (restricted g t) = none ∧ orderChoice (restricted g t) = o := by
  rw [assess_verdict_changes_exact, Result.ok.injEq]
  unfold classification
  cases cycleChoice (restricted g t) <;> simp

private theorem cancellation_result_iff (g : VerdictChanges) (t : VerdictTotals) (c : VerdictCycle) :
    assess_verdict_changes g t = ok (.Cancellation c) ↔ cycleChoice (restricted g t) = some c := by
  rw [assess_verdict_changes_exact, Result.ok.injEq]
  unfold classification
  cases cycleChoice (restricted g t) <;> simp

private theorem restricted_relation (g : VerdictChanges) (t : VerdictTotals) :
    Edge (restricted g t) = Supported (histogram t) (Edge g) :=
  funext fun x => funext fun y => propext (restricted_edge_iff g t x y)

/-- A returned order strictly increases on every permitted supported change and
rules out individual changes for all profiles of the supplied exact histogram. -/
theorem stable_certificate (g : VerdictChanges) (t : VerdictTotals) (o : VerdictOrder)
    (reported : assess_verdict_changes g t = ok (.Stable o)) :
    Ordered (Supported (histogram t) (Edge g)) o ∧ RigidAt (histogram t) (Edge g) := by
  obtain ⟨empty, rfl⟩ := (stable_result_iff g t o).mp reported
  have good := choice_valid (restricted g t)
  rw [empty] at good
  have order : Ordered (Edge (restricted g t)) (orderChoice (restricted g t)) := good
  rw [restricted_relation] at order
  exact ⟨order, rigidity_of_acyclic _ _ (acyclic_of_rank order)⟩

/-- A returned cycle has distinct labels and produces an actual paired profile
with the exact supplied count of each verdict in both columns. -/
theorem cancellation_certificate (g : VerdictChanges) (t : VerdictTotals) (c : VerdictCycle)
    (reported : assess_verdict_changes g t = ok (.Cancellation c)) :
    SimpleCycle (Supported (histogram t) (Edge g)) (itinerary c).1 (itinerary c).2 ∧
      ∃ rows, Profile (histogram t) (Edge g) rows ∧ ∃ p ∈ rows, p.1 ≠ p.2 := by
  have chosen := (cancellation_result_iff g t c).mp reported
  have good := choice_valid (restricted g t)
  rw [chosen] at good
  have cycle : SimpleCycle (Edge (restricted g t)) (itinerary c).1 (itinerary c).2 := good
  rw [restricted_relation] at cycle
  exact ⟨cycle, realize_supported_cycle _ _ _ _ cycle⟩

theorem stable_iff_acyclic (g : VerdictChanges) (t : VerdictTotals) :
    (∃ o, assess_verdict_changes g t = ok (.Stable o)) ↔ Acyclic (Supported (histogram t) (Edge g)) := by
  constructor
  · rintro ⟨o, h⟩
    exact acyclic_of_rank (stable_certificate g t o h).1
  · intro ac
    rw [← restricted_relation, ← no_choice_iff] at ac
    exact ⟨_, (stable_result_iff g t _).mpr ⟨ac, rfl⟩⟩

theorem cancellation_iff_changed_profile (g : VerdictChanges) (t : VerdictTotals) :
    (∃ c, assess_verdict_changes g t = ok (.Cancellation c)) ↔
      ∃ rows, Profile (histogram t) (Edge g) rows ∧ ∃ p ∈ rows, p.1 ≠ p.2 := by
  constructor
  · rintro ⟨c, h⟩
    exact (cancellation_certificate g t c h).2
  · rintro ⟨rows, profile, p, member, moved⟩
    cases chosen : cycleChoice (restricted g t) with
    | some c => exact ⟨c, (cancellation_result_iff g t c).mpr chosen⟩
    | none =>
      have stable := (stable_result_iff g t _).mpr ⟨chosen, rfl⟩
      exact (moved ((stable_certificate g t _ stable).2 rows profile p member)).elim

/-- info: 'Ethos.Verification.VerdictStability.same_tally_iff_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_tally_iff_counts

/-- info: 'Ethos.Verification.VerdictStability.unchanged_of_balanced_ranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms unchanged_of_balanced_ranked

/-- info: 'Ethos.Verification.VerdictStability.cycle_keeps_tally' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cycle_keeps_tally

/-- info: 'Ethos.Verification.VerdictStability.allowed_cycle_hides_changes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms allowed_cycle_hides_changes

/-- info: 'Ethos.Verification.VerdictStability.diagonal_profile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms diagonal_profile

/-- info: 'Ethos.Verification.VerdictStability.rigidity_of_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rigidity_of_acyclic

/-- info: 'Ethos.Verification.VerdictStability.realize_supported_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms realize_supported_cycle

/-- info: 'Ethos.Verification.VerdictStability.simple_cycle_of_closed_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms simple_cycle_of_closed_path

/-- info: 'Ethos.Verification.VerdictStability.fixed_histogram_iff_acyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixed_histogram_iff_acyclic

/-- info: 'Ethos.Verification.VerdictStability.every_panel_iff_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms every_panel_iff_acyclic

/-- info: 'Ethos.Verification.VerdictStability.histogram_count_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms histogram_count_exact

/-- info: 'Ethos.Verification.VerdictStability.profile_iff_exact_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms profile_iff_exact_counts

/-- info: 'Ethos.Verification.VerdictStability.restricted_edge_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms restricted_edge_iff

/-- info: 'Ethos.Verification.VerdictStability.restrict_verdict_changes_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms restrict_verdict_changes_exact

/-- info: 'Ethos.Verification.VerdictStability.find_verdict_cycle_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms find_verdict_cycle_exact

/-- info: 'Ethos.Verification.VerdictStability.assess_verdict_changes_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms assess_verdict_changes_exact

/-- info: 'Ethos.Verification.VerdictStability.find_none_iff_acyclic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms find_none_iff_acyclic

/-- info: 'Ethos.Verification.VerdictStability.stable_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stable_certificate

/-- info: 'Ethos.Verification.VerdictStability.cancellation_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cancellation_certificate

/-- info: 'Ethos.Verification.VerdictStability.stable_iff_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stable_iff_acyclic

/-- info: 'Ethos.Verification.VerdictStability.cancellation_iff_changed_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cancellation_iff_changed_profile

end Ethos.Verification.VerdictStability
