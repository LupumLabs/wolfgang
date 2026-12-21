import Readings.Funs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# A common ranking across occasions

The displays and judgments of fit are supplied (Δ.2 1123a20-27).
This experiment tests one modelling hypothesis: each occasion accepts
displays above a cutoff in a common ranking, including the cutoff itself.
Rejection requires a lower rank. A cell may supply either judgment, both
or neither. The theorem concerns compatibility with those reports.
-/

namespace Ethos.Verification.DisplayRanking

open Relation

structure Judgments (O D : Type*) where
  accepts : O → D → Prop
  rejects : O → D → Prop

variable {O D : Type*}

def Edge (j : Judgments O D) (d e : D) : Prop :=
  ∃ o, j.rejects o d ∧ j.accepts o e

def Fits (j : Judgments O D) (rank : D → Nat) (threshold : O → Nat) : Prop :=
  ∀ o d, (j.rejects o d → rank d < threshold o) ∧
         (j.accepts o d → threshold o ≤ rank d)

def Acyclic (j : Judgments O D) : Prop := ∀ d, ¬ TransGen (Edge j) d d

theorem rank_increases {j : Judgments O D} {r : D → Nat} {t : O → Nat} (h : Fits j r t)
    {d e : D} (path : TransGen (Edge j) d e) : r d < r e := by
  have step {x y : D} (edge : Edge j x y) : r x < r y := by
    obtain ⟨o, hx, hy⟩ := edge
    exact lt_of_lt_of_le ((h o x).1 hx) ((h o y).2 hy)
  induction path with
  | single edge => exact step edge
  | tail _ edge ih => exact ih.trans (step edge)

theorem fits_acyclic {j : Judgments O D} {r : D → Nat} {t : O → Nat} (h : Fits j r t) :
    Acyclic j := fun _ loop => (Nat.lt_irrefl _) (rank_increases h loop)

/-- Strict ancestors give bounded ranks. A threshold is one above the
largest rejected rank at its occasion, or zero if it has no rejection. -/
theorem bounded_fit_of_acyclic [Fintype D] (j : Judgments O D) (acyc : Acyclic j) :
    ∃ (r : D → Nat) (t : O → Nat), Fits j r t ∧
      (∀ d, r d < Fintype.card D) ∧ (∀ o, t o ≤ Fintype.card D) := by
  classical
  let ancestors (d : D) := Finset.univ.filter (fun e => TransGen (Edge j) e d)
  have mem (x d : D) : x ∈ ancestors d ↔ TransGen (Edge j) x d := by simp [ancestors]
  let r (d : D) := (ancestors d).card
  have step {d e : D} (de : Edge j d e) : r d < r e := by
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (fun x hx => (mem x e).2 (((mem x d).1 hx).tail de))).2
    exact ⟨d, (mem d e).2 (.single de), fun hd => acyc d ((mem d d).1 hd)⟩
  have rank_bound (d : D) : r d < Fintype.card D := by
    change (ancestors d).card < Finset.univ.card
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
    exact ⟨d, Finset.mem_univ d, fun hd => acyc d ((mem d d).1 hd)⟩
  let rejected (o : O) := Finset.univ.filter (j.rejects o)
  have rej (o : O) (x : D) : x ∈ rejected o ↔ j.rejects o x := by simp [rejected]
  let t (o : O) := (rejected o).sup (fun d => r d + 1)
  refine ⟨r, t, ?_, rank_bound, ?_⟩
  · intro o d
    constructor
    · intro hd
      exact Finset.le_sup (f := fun x => r x + 1) ((rej o d).2 hd)
    · intro hd
      apply Finset.sup_le
      intro x hx
      exact step ⟨o, (rej o x).1 hx, hd⟩
  · intro o
    exact Finset.sup_le (fun x _ => rank_bound x)

theorem fit_iff_acyclic [Fintype D] (j : Judgments O D) :
    (∃ r t, Fits j r t) ↔ Acyclic j := by
  constructor
  · rintro ⟨r, t, h⟩
    exact fits_acyclic h
  · intro h
    obtain ⟨r, t, fit, _, _⟩ := bounded_fit_of_acyclic j h
    exact ⟨r, t, fit⟩

/-! ## The extracted three-display, three-occasion fixture -/

open Aeneas Aeneas.Std Result readings

deriving instance DecidableEq for readings.Display, readings.Occasion

instance : Fintype Display where
  elems := {.First, .Second, .Third}
  complete d := by cases d <;> simp

instance : Fintype Occasion where
  elems := {.First, .Second, .Third}
  complete o := by cases o <;> simp

private theorem card_displays : Fintype.card Display = 3 := by decide

def rowAt (j : DisplayJudgments) : Occasion → OccasionJudgments
  | .First => j.first | .Second => j.second | .Third => j.third

def cellAt (row : OccasionJudgments) : Display → FitJudgment
  | .First => row.first | .Second => row.second | .Third => row.third

def rankAt (r : DisplayRanks) : Display → U8
  | .First => r.first | .Second => r.second | .Third => r.third

def thresholdAt (t : OccasionThresholds) : Occasion → U8
  | .First => t.first | .Second => t.second | .Third => t.third

def supplied (j : DisplayJudgments) : Judgments Occasion Display where
  accepts o d := (cellAt (rowAt j o) d).accepts = true
  rejects o d := (cellAt (rowAt j o) d).rejects = true

theorem display_row_exact (j : DisplayJudgments) (o : Occasion) :
    display_row j o = ok (rowAt j o) := by cases o <;> rfl

theorem display_cell_exact (row : OccasionJudgments) (d : Display) :
    display_cell row d = ok (cellAt row d) := by cases d <;> rfl

def EdgeAt (j : DisplayJudgments) (o : Occasion) (d e : Display) : Prop :=
  (supplied j).rejects o d ∧ (supplied j).accepts o e

private instance (j : DisplayJudgments) (o : Occasion) (d e : Display) :
    Decidable (EdgeAt j o d e) := by unfold EdgeAt supplied; infer_instance

theorem display_edge_exact (j : DisplayJudgments) (d e : Display) (o : Occasion) :
    display_edge j d e o = ok (decide (EdgeAt j o d e)) := by
  by_cases h : (cellAt (rowAt j o) d).rejects = true <;>
    simp [display_edge, display_row_exact, display_cell_exact, EdgeAt, supplied, bind_tc_ok, h]

def FitsCell (cell : FitJudgment) (r t : U8) : Prop :=
  (cell.rejects = true → r.val < t.val) ∧ (cell.accepts = true → t.val ≤ r.val)

private instance (cell : FitJudgment) (r t : U8) : Decidable (FitsCell cell r t) := by
  unfold FitsCell; infer_instance

theorem display_cell_fits_exact (cell : FitJudgment) (r t : U8) :
    display_cell_fits cell r t = ok (decide (FitsCell cell r t)) := by
  rcases cell with ⟨a, b⟩
  cases a <;> cases b <;> by_cases h : r.val < t.val <;>
    simp [display_cell_fits, FitsCell, UScalar.lt_equiv, Nat.le_of_not_gt, *]

def FitsRow (row : OccasionJudgments) (r : DisplayRanks) (t : U8) : Prop :=
  ∀ d, FitsCell (cellAt row d) (rankAt r d) t

private instance (row : OccasionJudgments) (r : DisplayRanks) (t : U8) :
    Decidable (FitsRow row r t) := by unfold FitsRow; infer_instance

private theorem row_columns (row : OccasionJudgments) (r : DisplayRanks) (t : U8) :
    FitsRow row r t ↔ FitsCell row.first r.first t ∧ FitsCell row.second r.second t ∧
      FitsCell row.third r.third t := by
  constructor
  · intro h; exact ⟨h .First, h .Second, h .Third⟩
  · rintro ⟨f, s, l⟩ d
    cases d <;> assumption

theorem display_row_fits_exact (row : OccasionJudgments) (r : DisplayRanks) (t : U8) :
    display_row_fits row r t = ok (decide (FitsRow row r t)) := by
  by_cases f : FitsCell row.first r.first t <;> by_cases s : FitsCell row.second r.second t <;>
    simp [display_row_fits, display_cell_fits_exact, bind_tc_ok, row_columns, f, s]

def FitsBytes (j : DisplayJudgments) (r : DisplayRanks) (t : OccasionThresholds) : Prop :=
  Fits (supplied j) (fun d => (rankAt r d).val) (fun o => (thresholdAt t o).val)

private instance (j : DisplayJudgments) (r : DisplayRanks) (t : OccasionThresholds) :
    Decidable (FitsBytes j r t) := by unfold FitsBytes Fits supplied; infer_instance

private theorem ranking_rows (j : DisplayJudgments) (r : DisplayRanks) (t : OccasionThresholds) :
    FitsBytes j r t ↔ FitsRow j.first r t.first ∧ FitsRow j.second r t.second ∧
      FitsRow j.third r t.third := by
  constructor
  · intro h; exact ⟨h .First, h .Second, h .Third⟩
  · rintro ⟨f, s, l⟩ o
    cases o <;> assumption

/-- The Rust checker terminates on every byte ranking and returns precisely
the two implications at every supplied cell, including cells with both flags. -/
theorem display_ranking_fits_exact (j : DisplayJudgments) (r : DisplayRanks) (t : OccasionThresholds) :
    display_ranking_fits j r t = ok (decide (FitsBytes j r t)) := by
  by_cases f : FitsRow j.first r t.first <;> by_cases s : FitsRow j.second r t.second <;>
    simp [display_ranking_fits, display_row_fits_exact, bind_tc_ok, ranking_rows, f, s]

theorem ranking_accepted_iff (j : DisplayJudgments) (r : DisplayRanks) (t : OccasionThresholds) :
    display_ranking_fits j r t = ok true ↔ FitsBytes j r t := by simp [display_ranking_fits_exact]

private def smallByte (n : Nat) (h : n ≤ 3) : U8 :=
  U8.ofNatCore n (by change n < 256; omega)

private theorem smallByte_val (n : Nat) (h : n ≤ 3) : (smallByte n h).val = n :=
  U8.ofNatCore_val_eq _

private def packRanks (r : Display → Nat) (h : ∀ d, r d < 3) : DisplayRanks :=
  ⟨smallByte _ (h .First).le, smallByte _ (h .Second).le, smallByte _ (h .Third).le⟩

private def packThresholds (t : Occasion → Nat) (h : ∀ o, t o ≤ 3) : OccasionThresholds :=
  ⟨smallByte _ (h .First), smallByte _ (h .Second), smallByte _ (h .Third)⟩

private theorem packed_rank (r : Display → Nat) (h : ∀ d, r d < 3) (d : Display) :
    (rankAt (packRanks r h) d).val = r d := by
  cases d with
  | First => exact smallByte_val _ (h .First).le
  | Second => exact smallByte_val _ (h .Second).le
  | Third => exact smallByte_val _ (h .Third).le

private theorem packed_threshold (t : Occasion → Nat) (h : ∀ o, t o ≤ 3) (o : Occasion) :
    (thresholdAt (packThresholds t h) o).val = t o := by
  cases o with
  | First => exact smallByte_val _ (h .First)
  | Second => exact smallByte_val _ (h .Second)
  | Third => exact smallByte_val _ (h .Third)

theorem bounded_ranking_accepted_iff (j : DisplayJudgments) :
    (∃ r t, display_ranking_fits j r t = ok true ∧
      (∀ d, (rankAt r d).val < 3) ∧ (∀ o, (thresholdAt t o).val ≤ 3)) ↔ Acyclic (supplied j) := by
  constructor
  · rintro ⟨r, t, h, _, _⟩
    exact fits_acyclic ((ranking_accepted_iff ..).1 h)
  · intro h
    obtain ⟨r, t, fit, rb, tb⟩ := bounded_fit_of_acyclic (supplied j) h
    rw [card_displays] at rb tb
    refine ⟨packRanks r rb, packThresholds t tb, (ranking_accepted_iff ..).2 ?_, ?_, ?_⟩
    · simpa only [FitsBytes, Fits, packed_rank, packed_threshold] using fit
    · simpa only [packed_rank] using rb
    · simpa only [packed_threshold] using tb

/-! ## Source occasions in a cycle certificate -/

def WitnessedCycle (j : DisplayJudgments) : DisplayCycle → Prop
  | .Loop x o => EdgeAt j o x x
  | .Pair x y o p => EdgeAt j o x y ∧ EdgeAt j p y x
  | .Triple x y z o p q => EdgeAt j o x y ∧ EdgeAt j p y z ∧ EdgeAt j q z x

private instance (j : DisplayJudgments) (c : DisplayCycle) : Decidable (WitnessedCycle j c) := by
  cases c <;> unfold WitnessedCycle <;> infer_instance

theorem display_cycle_valid_exact (j : DisplayJudgments) (c : DisplayCycle) :
    display_cycle_valid j c = ok (decide (WitnessedCycle j c)) := by
  cases c with
  | Loop x o => exact display_edge_exact j x x o
  | Pair x y o p =>
    by_cases h : EdgeAt j o x y <;>
      simp [display_cycle_valid, display_edge_exact, WitnessedCycle, bind_tc_ok, h]
  | Triple x y z o p q =>
    by_cases h : EdgeAt j o x y <;> by_cases s : EdgeAt j p y z <;>
      simp [display_cycle_valid, display_edge_exact, WitnessedCycle, bind_tc_ok, h, s]

theorem cycle_accepted_iff (j : DisplayJudgments) (c : DisplayCycle) :
    display_cycle_valid j c = ok true ↔ WitnessedCycle j c := by simp [display_cycle_valid_exact]

def start : DisplayCycle → Display
  | .Loop x _ | .Pair x _ _ _ | .Triple x _ _ _ _ _ => x

theorem accepted_cycle_closes {j : DisplayJudgments} {c : DisplayCycle}
    (h : display_cycle_valid j c = ok true) : TransGen (Edge (supplied j)) (start c) (start c) := by
  have hc := (cycle_accepted_iff j c).1 h
  cases c with
  | Loop x o => exact .single ⟨o, hc⟩
  | Pair x y o p => exact TransGen.tail (TransGen.single ⟨o, hc.1⟩) ⟨p, hc.2⟩
  | Triple x y z o p q =>
    exact TransGen.tail (TransGen.tail (TransGen.single ⟨o, hc.1⟩) ⟨p, hc.2.1⟩) ⟨q, hc.2.2⟩

theorem accepted_cycle_excludes_fit {j : DisplayJudgments} {c : DisplayCycle}
    (h : display_cycle_valid j c = ok true) : ¬ ∃ r t, Fits (supplied j) r t := by
  rintro ⟨r, t, fit⟩
  exact fits_acyclic fit (start c) (accepted_cycle_closes h)

private def Certified (j : DisplayJudgments) : Prop := ∃ c, display_cycle_valid j c = ok true

private theorem certify_loop {j : DisplayJudgments} {a : Display} (aa : Edge (supplied j) a a) :
    Certified j := by
  obtain ⟨o, h⟩ := aa
  exact ⟨.Loop a o, (cycle_accepted_iff ..).2 h⟩

private theorem certify_pair {j : DisplayJudgments} {a b : Display}
    (ab : Edge (supplied j) a b) (ba : Edge (supplied j) b a) : Certified j := by
  obtain ⟨o, h⟩ := ab
  obtain ⟨p, k⟩ := ba
  exact ⟨.Pair a b o p, (cycle_accepted_iff ..).2 ⟨h, k⟩⟩

private theorem certify_triple {j : DisplayJudgments} {a b c : Display}
    (ab : Edge (supplied j) a b) (bc : Edge (supplied j) b c) (ca : Edge (supplied j) c a) :
    Certified j := by
  obtain ⟨o, h⟩ := ab
  obtain ⟨p, k⟩ := bc
  obtain ⟨q, l⟩ := ca
  exact ⟨.Triple a b c o p q, (cycle_accepted_iff ..).2 ⟨h, k, l⟩⟩

private theorem four_repeat (a b c d : Display) :
    a = b ∨ b = c ∨ c = d ∨ a = c ∨ b = d ∨ a = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem three_steps_certify {j : DisplayJudgments} {a b c d : Display}
    (ab : Edge (supplied j) a b) (bc : Edge (supplied j) b c) (cd : Edge (supplied j) c d) :
    Certified j := by
  rcases four_repeat a b c d with h | h | h | h | h | h
  · subst b; exact certify_loop ab
  · subst c; exact certify_loop bc
  · subst d; exact certify_loop cd
  · subst c; exact certify_pair ab bc
  · subst d; exact certify_pair bc cd
  · subst d; exact certify_triple ab bc cd

private theorem short_or_certified {j : DisplayJudgments} {a b : Display}
    (path : TransGen (Edge (supplied j)) a b) :
    (Edge (supplied j) a b ∨ ∃ x, Edge (supplied j) a x ∧ Edge (supplied j) x b) ∨
    Certified j := by
  induction path with
  | single ab => exact Or.inl (Or.inl ab)
  | tail _ bc ih =>
    rcases ih with (ab | ⟨x, ax, xb⟩) | cert
    · exact Or.inl (Or.inr ⟨_, ab, bc⟩)
    · exact Or.inr (three_steps_certify ax xb bc)
    · exact Or.inr cert

/-- A closed walk of arbitrary length yields an accepted loop, pair, or
triple carrying the actual reporting occasion of each edge. -/
theorem certificate_of_closed_walk {j : DisplayJudgments} {d : Display}
    (closed : TransGen (Edge (supplied j)) d d) : ∃ c, display_cycle_valid j c = ok true := by
  rcases short_or_certified closed with (loop | ⟨x, dx, xd⟩) | cert
  · exact certify_loop loop
  · exact certify_pair dx xd
  · exact cert

theorem accepted_cycle_iff_cyclic (j : DisplayJudgments) :
    (∃ c, display_cycle_valid j c = ok true) ↔ ¬ Acyclic (supplied j) := by
  constructor
  · rintro ⟨c, hc⟩ acyc
    exact acyc (start c) (accepted_cycle_closes hc)
  · intro nonacyc
    by_contra none
    exact nonacyc (fun _ closed => none (certificate_of_closed_walk closed))

/-- info: 'Ethos.Verification.DisplayRanking.rank_increases' does not depend on any axioms -/
#guard_msgs in
#print axioms rank_increases

/-- info: 'Ethos.Verification.DisplayRanking.fits_acyclic' does not depend on any axioms -/
#guard_msgs in
#print axioms fits_acyclic

/-- info: 'Ethos.Verification.DisplayRanking.bounded_fit_of_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bounded_fit_of_acyclic

/-- info: 'Ethos.Verification.DisplayRanking.fit_iff_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fit_iff_acyclic

/-- info: 'Ethos.Verification.DisplayRanking.display_row_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms display_row_exact

/-- info: 'Ethos.Verification.DisplayRanking.display_cell_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms display_cell_exact

/-- info: 'Ethos.Verification.DisplayRanking.display_edge_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms display_edge_exact

/-- info: 'Ethos.Verification.DisplayRanking.display_cell_fits_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms display_cell_fits_exact

/-- info: 'Ethos.Verification.DisplayRanking.display_row_fits_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms display_row_fits_exact

/-- info: 'Ethos.Verification.DisplayRanking.display_ranking_fits_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms display_ranking_fits_exact

/-- info: 'Ethos.Verification.DisplayRanking.ranking_accepted_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ranking_accepted_iff

/-- info: 'Ethos.Verification.DisplayRanking.bounded_ranking_accepted_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bounded_ranking_accepted_iff

/-- info: 'Ethos.Verification.DisplayRanking.display_cycle_valid_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms display_cycle_valid_exact

/-- info: 'Ethos.Verification.DisplayRanking.cycle_accepted_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cycle_accepted_iff

/-- info: 'Ethos.Verification.DisplayRanking.accepted_cycle_closes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms accepted_cycle_closes

/-- info: 'Ethos.Verification.DisplayRanking.accepted_cycle_excludes_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms accepted_cycle_excludes_fit

/-- info: 'Ethos.Verification.DisplayRanking.certificate_of_closed_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms certificate_of_closed_walk

/-- info: 'Ethos.Verification.DisplayRanking.accepted_cycle_iff_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepted_cycle_iff_cyclic

end Ethos.Verification.DisplayRanking
