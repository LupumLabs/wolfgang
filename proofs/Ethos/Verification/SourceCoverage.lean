import Readings.Funs

/-!
# Reconstruction with shared sources

Arbitrators transmit the parties’ materials (Ἀθ. Πολ. 53.2). The court uses
that record (Ἀθ. Πολ. 53.3). Witnesses face different exposure to danger
(Ῥητ. Α.15 1375b25-28).
Here a fixed supplied relation names the sources of each labelled report.
A report touched by an unreliable source can vary arbitrarily and independently
of every other touched report. The comparison does not identify actual sources.
-/

namespace Ethos.Verification.SourceCoverage


variable {Report Source Value : Type}

def Touched (uses : Report → Source → Prop) (bad : List Source) (r : Report) : Prop :=
  ∃ s ∈ bad, uses r s

def Fits (uses : Report → Source → Prop) (ideal seen : Report → Value)
    (bad : List Source) : Prop :=
  ∀ r, ¬Touched uses bad r → seen r = ideal r

def Possible (uses : Report → Source → Prop) (ideal seen : Report → Value) (budget : Nat) : Prop :=
  ∃ bad : List Source, bad.length ≤ budget ∧ Fits uses ideal seen bad

theorem touched_append (uses : Report → Source → Prop) (bad₁ bad₂ : List Source) (r : Report) :
    Touched uses (bad₁ ++ bad₂) r ↔ Touched uses bad₁ r ∨ Touched uses bad₂ r := by
  constructor
  · rintro ⟨s, incl, use⟩
    rcases List.mem_append.mp incl with h | h
    · exact .inl ⟨s, h, use⟩
    · exact .inr ⟨s, h, use⟩
  · rintro (⟨s, h, use⟩ | ⟨s, h, use⟩)
    · exact ⟨s, List.mem_append.mpr (.inl h), use⟩
    · exact ⟨s, List.mem_append.mpr (.inr h), use⟩

theorem joint_for_fixed_sources (uses : Report → Source → Prop) (a b : Report → Value)
    (badA badB : List Source) :
    (∃ seen, Fits uses a seen badA ∧ Fits uses b seen badB) ↔
      ∀ r, a r ≠ b r → Touched uses (badA ++ badB) r := by
  classical
  constructor
  · rintro ⟨seen, first, second⟩ r differ
    by_cases hx : Touched uses badA r
    · exact (touched_append ..).mpr (.inl hx)
    · by_cases hy : Touched uses badB r
      · exact (touched_append ..).mpr (.inr hy)
      · exact (differ ((first r hx).symm.trans (second r hy))).elim
  · intro covered
    refine ⟨fun r => if Touched uses badA r then b r else a r, ?_, ?_⟩
    · intro r good
      simp [good]
    · intro r good
      by_cases first : Touched uses badA r
      · simp [first]
      · simp only [if_neg first]
        by_cases eq : a r = b r
        · exact eq
        · exact (((touched_append ..).mp (covered r eq)).elim first good).elim

/-- Each hypothesis may explain the observation with its own unreliable sources. -/
theorem overlap_iff_cover (uses : Report → Source → Prop) (a b : Report → Value) (f g : Nat) :
    (∃ seen, Possible uses a seen f ∧ Possible uses b seen g) ↔
      ∃ bad : List Source, bad.length ≤ f + g ∧ ∀ r, a r ≠ b r → Touched uses bad r := by
  constructor
  · rintro ⟨seen, ⟨xs, hx, ax⟩, ⟨ys, hy, bys⟩⟩
    refine ⟨xs ++ ys, ?_, (joint_for_fixed_sources uses a b xs ys).mp ⟨seen, ax, bys⟩⟩
    simp only [List.length_append]
    omega
  · rintro ⟨bad, bounded, covered⟩
    have splitCovered : ∀ r, a r ≠ b r → Touched uses (bad.take f ++ bad.drop f) r := by
      simpa only [List.take_append_drop] using covered
    obtain ⟨seen, first, second⟩ :=
      (joint_for_fixed_sources uses a b (bad.take f) (bad.drop f)).mpr splitCovered
    refine ⟨seen, ⟨bad.take f, ?_, first⟩, ⟨bad.drop f, ?_, second⟩⟩
    · simp only [List.length_take]
      omega
    · simp only [List.length_drop]
      omega


/-- Distinguishability concerns every prospective observation. Compatibility
at a particular observation is expressed by `Possible`. -/
def Distinguishable (uses : Report → Source → Prop) (a b : Report → Value) (f g : Nat) : Prop :=
  ¬∃ seen, Possible uses a seen f ∧ Possible uses b seen g

theorem distinguishable_iff_uncovered (uses : Report → Source → Prop) (a b : Report → Value)
    (f g : Nat) :
    Distinguishable uses a b f g ↔
      ∀ bad : List Source, bad.length ≤ f + g →
        ∃ r, a r ≠ b r ∧ ¬Touched uses bad r := by
  classical
  unfold Distinguishable
  rw [overlap_iff_cover]
  push Not
  rfl

/-! ## Six reports, one for each pair of four sources -/

namespace FourSources

/-- The six pairs of four stipulated sources. -/
def pairAt (r : Fin 6) : Fin 4 × Fin 4 :=
  match r.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

def incident (r : Fin 6) (s : Fin 4) : Bool :=
  (pairAt r).1 == s || (pairAt r).2 == s

theorem every_two_sources_miss_a_report :
    ∀ s t : Fin 4, ∃ r : Fin 6, incident r s = false ∧ incident r t = false := by decide

theorem removing_any_report_allows_a_cover :
    ∀ removed : Fin 6, ∃ s t : Fin 4, ∀ r : Fin 6, r ≠ removed →
      incident r s = true ∨ incident r t = true := by decide

def uses (r : Fin 6) (s : Fin 4) : Prop := incident r s = true

private theorem touched_two (bad : List (Fin 4)) (bounded : bad.length ≤ 2) :
    ∃ a b : Fin 4, ∀ r, Touched uses bad r → uses r a ∨ uses r b := by
  cases bad with
  | nil => exact ⟨0, 0, fun _ ⟨_, h, _⟩ => by simp at h⟩
  | cons a bad =>
    cases bad with
    | nil => exact ⟨a, a, fun _ ⟨s, member, h⟩ => .inl (by simpa [List.mem_singleton.mp member] using h)⟩
    | cons b tail =>
      have ht : tail.length = 0 := by simp only [List.length_cons] at bounded; omega
      have empty := List.length_eq_zero_iff.mp ht
      subst tail
      refine ⟨a, b, ?_⟩
      rintro r ⟨s, hs, use⟩
      rcases List.mem_cons.mp hs with rfl | h
      · exact .inl use
      · exact .inr (List.mem_singleton.mp h ▸ use)

theorem k4_distinguishable : Distinguishable uses (fun _ => false) (fun _ => true) 1 1 := by
  apply (distinguishable_iff_uncovered ..).mpr
  intro bad bounded
  obtain ⟨a, b, bound⟩ := touched_two bad bounded
  obtain ⟨r, ha, hb⟩ := every_two_sources_miss_a_report a b
  refine ⟨r, by decide, ?_⟩
  intro hit
  rcases bound r hit with xa | xb
  · exact Bool.noConfusion (ha.symm.trans xa)
  · exact Bool.noConfusion (hb.symm.trans xb)

def star (r : Fin 6) : Bool := incident r 0

/-- The labelled star and its complement have the same tally. They fit opposite hypotheses. -/
theorem k4_labelled_tie :
    (List.ofFn star).count true = 3 ∧ (List.ofFn (fun r => !star r)).count true = 3 ∧
    Possible uses (fun _ => false) star 1 ∧ ¬Possible uses (fun _ => true) star 1 ∧
    Possible uses (fun _ => true) (fun r => !star r) 1 ∧
      ¬Possible uses (fun _ => false) (fun r => !star r) 1 := by
  have hfalse : Possible uses (fun _ => false) star 1 := by
    refine ⟨[0], by decide, ?_⟩
    intro r reliable
    have no : ¬incident r 0 = true := fun hit => reliable ⟨0, by simp, hit⟩
    simpa [star] using no
  have htrue : Possible uses (fun _ => true) (fun r => !star r) 1 := by
    refine ⟨[0], by decide, ?_⟩
    intro r reliable
    have no : ¬incident r 0 = true := fun hit => reliable ⟨0, by simp, hit⟩
    simpa [star] using no
  exact ⟨by decide, by decide, hfalse, fun h => k4_distinguishable ⟨_, hfalse, h⟩,
    htrue, fun h => k4_distinguishable ⟨_, h, htrue⟩⟩

theorem k4_omission_admits_joint (missing : Fin 6) :
    ∃ seen, Possible (fun r : {r : Fin 6 // r ≠ missing} => uses r.val)
        (fun _ => false) seen 1 ∧
      Possible (fun r : {r : Fin 6 // r ≠ missing} => uses r.val) (fun _ => true) seen 1 := by
  apply (overlap_iff_cover ..).mpr
  obtain ⟨s, t, covers⟩ := removing_any_report_allows_a_cover missing
  refine ⟨[s,t], by simp, ?_⟩
  intro r _
  rcases covers r.val r.property with a | b
  · exact ⟨s, by simp, a⟩
  · exact ⟨t, by simp, b⟩

end FourSources

/-! ## Eight labelled report slots and four supplied source masks -/

open Aeneas Aeneas.Std Result readings

def bitAt (m : U8) (i : Fin 8) : Bool := m.bv.getLsbD i.val

abbrev On (m : U8) (i : Fin 8) : Prop := bitAt m i = true

private theorem on_zero (i : Fin 8) : ¬On 0#u8 i := by simp [On, bitAt]

private theorem on_and (x y : U8) (i : Fin 8) : On (x &&& y) i ↔ On x i ∧ On y i := by
  simp [On, bitAt]

private theorem on_or (x y : U8) (i : Fin 8) : On (x ||| y) i ↔ On x i ∨ On y i := by
  simp [On, bitAt]

private theorem on_not (x : U8) (i : Fin 8) : On (~~~x) i ↔ ¬On x i := by simp [On, bitAt]

private theorem mask_ext {x y : U8} (h : ∀ i, On x i ↔ On y i) : x = y := by
  apply (U8.eq_equiv_bv_eq ..).mpr
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have eq := h ⟨k, hk⟩
  unfold On bitAt at eq
  simpa only [Bool.coe_iff_coe] using eq

private theorem zero_iff_empty (x : U8) : x = 0#u8 ↔ ∀ i, ¬On x i := by
  constructor
  · rintro rfl
    exact on_zero
  · intro none
    exact mask_ext (fun i => ⟨fun h => (none i h).elim, fun h => (on_zero i h).elim⟩)

def Differences (active a b : U8) : U8 := active &&& ((a &&& ~~~b) ||| (b &&& ~~~a))

private theorem on_differences (active a b : U8) (i : Fin 8) :
    On (Differences active a b) i ↔ On active i ∧ bitAt a i ≠ bitAt b i := by
  simp only [Differences, on_and, on_or, on_not, On]
  cases bitAt a i <;> cases bitAt b i <;> simp

def Covered (d mask : U8) : Prop := ∀ i, On d i → On mask i

private theorem remainder_empty_iff (d mask : U8) :
    (d &&& ~~~mask) = 0#u8 ↔ Covered d mask := by
  rw [zero_iff_empty]
  simp only [on_and, on_not, Covered]
  constructor
  · intro n i h
    exact Classical.byContradiction fun bad => n i ⟨h, bad⟩
  · intro h i ⟨hit, n⟩
    exact n (h i hit)

private theorem empty_fault (d : U8) : (d &&& ~~~(0#u8)) = d := by
  apply mask_ext
  intro i
  simp only [on_and, on_not, on_zero, not_false_eq_true, and_true]

private theorem remaining_iff (d a b : U8) :
    Covered (d &&& ~~~a) b ↔ ∀ i, On d i → On a i ∨ On b i := by
  classical
  unfold Covered
  simp only [on_and, on_not]
  constructor
  · intro h i inc
    by_cases x : On a i
    · exact .inl x
    · exact .inr (h i ⟨inc,x⟩)
  · intro h i ⟨inc, n⟩
    exact (h i inc).resolve_left n

/-- Inactive bits of both predictions are irrelevant to their discrepancy. -/
theorem differences_normalized (active a b : U8) :
    Differences active (active &&& a) (active &&& b) = Differences active a b := by
  apply mask_ext
  intro i
  simp only [Differences, on_and, on_or, on_not]
  tauto

inductive SourceKey where
  | first | second | third | fourth

def sourceMask (s : ReportSources) : SourceKey → U8
  | .first => s.first
  | .second => s.second
  | .third => s.third
  | .fourth => s.fourth

def faultMask (s : ReportSources) : ReportFault → U8
  | .NoFault => 0#u8
  | .First => s.first
  | .Second => s.second
  | .Third => s.third
  | .Fourth => s.fourth

def badSources : ReportFault → List SourceKey
  | .NoFault => []
  | .First => [.first]
  | .Second => [.second]
  | .Third => [.third]
  | .Fourth => [.fourth]

def ActiveSlot (active : U8) := { i : Fin 8 // On active i }

def dependsOn (s : ReportSources) {active : U8} (i : ActiveSlot active) (k : SourceKey) : Prop :=
  On (sourceMask s k) i.val

def table (active byte : U8) (i : ActiveSlot active) : Bool := bitAt byte i.val

abbrev Explains (s : ReportSources) (active ideal seen : U8) (f : ReportFault) : Prop :=
  Fits (dependsOn s) (table active ideal) (table active seen) (badSources f)

abbrev Compatible (s : ReportSources) (active ideal seen : U8) : Prop :=
  Possible (dependsOn s) (table active ideal) (table active seen) 1

private theorem supplied_touched (s : ReportSources) {active : U8} (i : ActiveSlot active)
    (f : ReportFault) : Touched (dependsOn s) (badSources f) i ↔ On (faultMask s f) i.val := by
  cases f <;> simp [Touched, badSources, dependsOn, faultMask, sourceMask, on_zero]

private theorem possible_one_iff {R V : Type} (uses : R → SourceKey → Prop) (ideal seen : R → V) :
    Possible uses ideal seen 1 ↔ ∃ f, Fits uses ideal seen (badSources f) := by
  constructor
  · rintro ⟨bad, size, fit⟩
    cases bad with
    | nil => exact ⟨.NoFault, fit⟩
    | cons k tail =>
      have h : tail = [] := List.length_eq_zero_iff.mp (by simpa using size)
      subst tail
      cases k
      · exact ⟨.First, fit⟩
      · exact ⟨.Second, fit⟩
      · exact ⟨.Third, fit⟩
      · exact ⟨.Fourth, fit⟩
  · rintro ⟨f, fit⟩
    exact ⟨badSources f, by cases f <;> decide, fit⟩

theorem explains_iff_covered (s : ReportSources) (active ideal seen : U8) (f : ReportFault) :
    Explains s active ideal seen f ↔ Covered (Differences active ideal seen) (faultMask s f) := by
  constructor
  · intro fit i diff
    obtain ⟨a, ne⟩ := (on_differences ..).mp diff
    apply Classical.byContradiction
    intro untouched
    exact ne ((fit ⟨i,a⟩ (fun t => untouched ((supplied_touched ..).mp t))).symm)
  · intro cover i untouched
    apply Classical.byContradiction
    intro ne
    apply untouched
    apply (supplied_touched ..).mpr
    exact cover i.val ((on_differences ..).mpr ⟨i.property, Ne.symm ne⟩)

/-- The choice of an unreliable source and its affected reports is kept separate
from compatibility of the two hypotheses with a common transcript. -/
private theorem pair_cover_iff_joint (s : ReportSources) (c : ReportCase) (a b : ReportFault) :
    Covered (Differences c.active c.first c.second &&& ~~~faultMask s a) (faultMask s b) ↔
      ∃ seen : ActiveSlot c.active → Bool,
        Fits (dependsOn s) (table c.active c.first) seen (badSources a) ∧
        Fits (dependsOn s) (table c.active c.second) seen (badSources b) := by
  rw [remaining_iff, joint_for_fixed_sources]
  constructor
  · intro h i ne
    rcases h i.val ((on_differences ..).mpr ⟨i.property, ne⟩) with left | right
    · exact (touched_append ..).mpr (.inl ((supplied_touched ..).mpr left))
    · exact (touched_append ..).mpr (.inr ((supplied_touched ..).mpr right))
  · intro h i diff
    obtain ⟨active, ne⟩ := (on_differences ..).mp diff
    rcases (touched_append ..).mp (h ⟨i,active⟩ ne) with ha | hb
    · exact .inl ((supplied_touched ..).mp ha)
    · exact .inr ((supplied_touched ..).mp hb)

private def candidates : List ReportFault := [.NoFault, .First, .Second, .Third, .Fourth]

private theorem listed (f : ReportFault) : f ∈ candidates := by cases f <;> simp [candidates]

/-- The first covering fault in the Rust search order. An empty discrepancy selects NoFault. -/
def chooseFault (s : ReportSources) (d : U8) : Option ReportFault :=
  candidates.find? (fun f => decide ((d &&& ~~~faultMask s f) = 0#u8))

private theorem choose_sound (s : ReportSources) (d : U8) {f : ReportFault}
    (h : chooseFault s d = some f) : Covered d (faultMask s f) :=
  (remainder_empty_iff ..).mp (of_decide_eq_true (List.find?_some
    (p := fun q => decide ((d &&& ~~~faultMask s q) = 0#u8)) (l := candidates) h))

private theorem choose_none_iff (s : ReportSources) (d : U8) :
    chooseFault s d = none ↔ ∀ f, ¬Covered d (faultMask s f) := by
  simp only [chooseFault, List.find?_eq_none, listed, true_implies, decide_eq_true_eq, remainder_empty_iff]

/-- A present tag explains the observed active reports. Absence rules out every allowed tag. -/
def Diagnosis (s : ReportSources) (active ideal seen : U8) (result : Option ReportFault) : Prop :=
  (∀ f, result = some f → Explains s active ideal seen f) ∧
    (result = none ↔ ¬Compatible s active ideal seen)

private theorem choice_diagnosis (s : ReportSources) (active ideal seen : U8) :
    Diagnosis s active ideal seen (chooseFault s (Differences active ideal seen)) := by
  refine ⟨fun f h => (explains_iff_covered ..).mpr (choose_sound s _ h), ?_⟩
  rw [choose_none_iff]
  constructor
  · intro none has
    obtain ⟨f, fit⟩ := (possible_one_iff ..).mp has
    exact none f ((explains_iff_covered ..).mp fit)
  · intro no f cover
    exact no ((possible_one_iff ..).mpr ⟨f, (explains_iff_covered ..).mpr cover⟩)

def assessed (s : ReportSources) (c : ReportCase) (seen : U8) : ReportAssessment :=
  ⟨chooseFault s (Differences c.active c.first seen), chooseFault s (Differences c.active c.second seen)⟩

theorem report_differences_exact (active a b : U8) :
    report_differences active a b = ok (Differences active a b) := rfl

theorem report_fault_mask_exact (s : ReportSources) (f : ReportFault) :
    report_fault_mask s f = ok (faultMask s f) := by cases f <;> rfl

private theorem find_cons_if {X : Type} (p : X → Bool) (x : X) (rest : List X) :
    (x :: rest).find? p = if p x then some x else rest.find? p := by
  cases h : p x <;> simp [h]

theorem find_report_fault_exact (s : ReportSources) (d : U8) :
    find_report_fault s d = ok (chooseFault s d) := by
  simp only [find_report_fault, report_fault_mask_exact, lift, bind_tc_ok, chooseFault, candidates,
    find_cons_if, List.find?_nil, faultMask, empty_fault, apply_ite Result.ok, decide_eq_true_eq]

/-- NoFault is a positive witness that every observed active value equals the prediction. -/
theorem no_fault_iff_agreement (s : ReportSources) (active ideal seen : U8) :
    chooseFault s (Differences active ideal seen) = some .NoFault ↔
      ∀ i : ActiveSlot active, table active seen i = table active ideal i := by
  have first (d : U8) : chooseFault s d = some .NoFault ↔ d = 0#u8 := by
    unfold chooseFault candidates
    simp only [find_cons_if, List.find?_nil, faultMask, empty_fault, decide_eq_true_eq]
    split_ifs <;> simp_all
  rw [first, zero_iff_empty]
  constructor
  · intro none i
    exact Classical.byContradiction fun ne =>
      none i.val ((on_differences ..).mpr ⟨i.property, Ne.symm ne⟩)
  · intro agrees i h
    obtain ⟨a, ne⟩ := (on_differences ..).mp h
    exact ne (agrees ⟨i,a⟩).symm

theorem assess_reports_exact (s : ReportSources) (c : ReportCase) (seen : U8) :
    assess_reports s c seen = ok (assessed s c seen) := by
  simp only [assess_reports, report_differences_exact, find_report_fault_exact, bind_tc_ok, assessed]

theorem assessed_reports_certified (s : ReportSources) (c : ReportCase) (seen : U8)
    (result : ReportAssessment) (h : assess_reports s c seen = ok result) :
    Diagnosis s c.active c.first seen result.first ∧ Diagnosis s c.active c.second seen result.second := by
  rw [assess_reports_exact, Result.ok.injEq] at h
  subst result
  exact ⟨choice_diagnosis .., choice_diagnosis ..⟩

def assembled (c : ReportCase) (mask : U8) : U8 :=
  c.active &&& ((c.first &&& ~~~mask) ||| (c.second &&& mask))

private theorem assembled_at (c : ReportCase) (mask : U8) (i : Fin 8) (active : On c.active i) :
    bitAt (assembled c mask) i = if On mask i then bitAt c.second i else bitAt c.first i := by
  by_cases hit : On mask i
  · rw [if_pos hit]
    apply Bool.coe_iff_coe.mp
    change On (assembled c mask) i ↔ On c.second i
    simp only [assembled, on_and, on_or, on_not]
    tauto
  · rw [if_neg hit]
    apply Bool.coe_iff_coe.mp
    change On (assembled c mask) i ↔ On c.first i
    simp only [assembled, on_and, on_or, on_not]
    tauto


private theorem assembled_active (c : ReportCase) (mask : U8) :
    c.active &&& assembled c mask = assembled c mask := by
  apply mask_ext
  intro i
  simp only [assembled, on_and, on_or, on_not]
  tauto

/-- Fix the first hypothesis's fault and search for a covering fault on the second. -/
def jointWith (s : ReportSources) (c : ReportCase) (d : U8) (a : ReportFault) :
    Option JointObservation :=
  (chooseFault s (d &&& ~~~faultMask s a)).map fun b => ⟨a, b, assembled c (faultMask s a)⟩

/-- The outer search chooses one first-hypothesis fault, then searches the remaining differences. -/
def jointChoice (s : ReportSources) (c : ReportCase) : Option JointObservation :=
  candidates.findSome? (jointWith s c (Differences c.active c.first c.second))

private theorem jointWith_fits (s : ReportSources) (c : ReportCase) (a : ReportFault)
    (out : JointObservation)
    (found : jointWith s c (Differences c.active c.first c.second) a = some out) :
    c.active &&& out.observed = out.observed ∧ Explains s c.active c.first out.observed out.first ∧
      Explains s c.active c.second out.observed out.second := by
  unfold jointWith at found
  cases chosen : chooseFault s (Differences c.active c.first c.second &&& ~~~faultMask s a) with
  | none => simp [chosen] at found
  | some b =>
    simp only [chosen, Option.map_some, Option.some.injEq] at found
    subst out
    have cover := (remaining_iff ..).mp (choose_sound s _ chosen)
    refine ⟨assembled_active .., ?_, ?_⟩
    · intro i clear
      have no : ¬On (faultMask s a) i.val := fun h => clear ((supplied_touched ..).mpr h)
      exact (assembled_at c _ i.val i.property).trans (if_neg no)
    · intro i clear
      have no : ¬On (faultMask s b) i.val := fun h => clear ((supplied_touched ..).mpr h)
      rw [show table c.active (assembled c (faultMask s a)) i = _ from assembled_at c _ i.val i.property]
      by_cases hit : On (faultMask s a) i.val
      · exact if_pos hit
      · rw [if_neg hit]
        exact Classical.byContradiction fun ne => (cover i.val ((on_differences ..).mpr
          ⟨i.property,ne⟩)).elim hit no

private theorem jointWith_none (s : ReportSources) (c : ReportCase) (a : ReportFault) :
    jointWith s c (Differences c.active c.first c.second) a = none ↔
      ∀ b, ¬∃ seen : ActiveSlot c.active → Bool,
        Fits (dependsOn s) (table c.active c.first) seen (badSources a) ∧
        Fits (dependsOn s) (table c.active c.second) seen (badSources b) := by
  simp only [jointWith, Option.map_eq_none_iff, choose_none_iff, pair_cover_iff_joint]

private theorem jointChoice_none (s : ReportSources) (c : ReportCase) :
    jointChoice s c = none ↔
      Distinguishable (dependsOn s) (table c.active c.first) (table c.active c.second) 1 1 := by
  simp only [jointChoice, List.findSome?_eq_none_iff, listed, true_implies, jointWith_none, Distinguishable]
  constructor
  · rintro no ⟨seen, left, right⟩
    obtain ⟨a,ha⟩ := (possible_one_iff ..).mp left
    obtain ⟨b,hb⟩ := (possible_one_iff ..).mp right
    exact no a b ⟨seen,ha,hb⟩
  · rintro no a b ⟨seen,ha,hb⟩
    exact no ⟨seen, (possible_one_iff ..).mpr ⟨a,ha⟩, (possible_one_iff ..).mpr ⟨b,hb⟩⟩

theorem joint_observation_with_exact (s : ReportSources) (c : ReportCase) (d : U8) (f : ReportFault) :
    joint_observation_with s c d f = ok (jointWith s c d f) := by
  simp only [joint_observation_with, report_fault_mask_exact, find_report_fault_exact, lift, bind_tc_ok,
    jointWith, assembled]
  cases chooseFault s (d &&& ~~~faultMask s f) <;> rfl

theorem find_joint_observation_exact (s : ReportSources) (c : ReportCase) :
    find_joint_observation s c = ok (jointChoice s c) := by
  simp only [find_joint_observation, report_differences_exact, joint_observation_with_exact, bind_tc_ok,
    jointChoice, candidates, List.findSome?_cons, List.findSome?_nil]
  generalize jointWith s c (Differences c.active c.first c.second) = visit
  cases visit .NoFault <;> try rfl
  cases visit .First <;> try rfl
  cases visit .Second <;> try rfl
  cases visit .Third <;> try rfl
  cases visit .Fourth <;> rfl

/-- An actual witness names an allowed explanation on each side and clears every inactive bit. -/
theorem returned_joint_valid (s : ReportSources) (c : ReportCase) (out : JointObservation)
    (h : find_joint_observation s c = ok (some out)) :
    c.active &&& out.observed = out.observed ∧ Explains s c.active c.first out.observed out.first ∧
      Explains s c.active c.second out.observed out.second := by
  rw [find_joint_observation_exact, Result.ok.injEq] at h
  obtain ⟨f, _, found⟩ := List.exists_of_findSome?_eq_some (l := candidates)
    (f := jointWith s c (Differences c.active c.first c.second)) h
  exact jointWith_fits s c f out found

/-- Absence excludes every Boolean observation on all active labels,
including observations supplied as arbitrary functions. -/
theorem returned_none_iff_distinguishable (s : ReportSources) (c : ReportCase) :
    find_joint_observation s c = ok none ↔
      Distinguishable (dependsOn s) (table c.active c.first) (table c.active c.second) 1 1 := by
  rw [find_joint_observation_exact, Result.ok.injEq, jointChoice_none]

/-- The binary query is also complete for packed observations at the classifier's own input type. -/
theorem returned_some_iff_joint_byte (s : ReportSources) (c : ReportCase) :
    (∃ out, find_joint_observation s c = ok (some out)) ↔
      ∃ seen : U8, Compatible s c.active c.first seen ∧ Compatible s c.active c.second seen := by
  constructor
  · rintro ⟨out, found⟩
    obtain ⟨_, a, b⟩ := returned_joint_valid s c out found
    exact ⟨out.observed, (possible_one_iff ..).mpr ⟨out.first,a⟩,
      (possible_one_iff ..).mpr ⟨out.second,b⟩⟩
  · rintro ⟨seen, a, b⟩
    rw [find_joint_observation_exact]
    cases h : jointChoice s c with
    | some out => exact ⟨out,rfl⟩
    | none => exact ((jointChoice_none s c).mp h ⟨table c.active seen,a,b⟩).elim

/-! ## Normalization of inactive input slots -/

def restrictSources (s : ReportSources) (active : U8) : ReportSources :=
  ⟨active &&& s.first, active &&& s.second, active &&& s.third, active &&& s.fourth⟩

def restrictCase (c : ReportCase) : ReportCase :=
  ⟨c.active, c.active &&& c.first, c.active &&& c.second⟩

private theorem restricted_fault (s : ReportSources) (active : U8) (f : ReportFault) :
    faultMask (restrictSources s active) f = active &&& faultMask s f := by
  cases f <;> try rfl
  apply mask_ext
  intro i
  simp only [faultMask, on_and, on_zero, and_false]

private theorem difference_scope (a x y : U8) : Covered (Differences a x y) a :=
  fun _ h => ((on_differences ..).mp h).1

private theorem remainder_restricted (d a m : U8) (scope : Covered d a) :
    (d &&& ~~~(a &&& m)) = (d &&& ~~~m) := by
  apply mask_ext
  intro i
  have h := scope i
  simp only [on_and, on_not]
  tauto

private theorem choose_restricted (s : ReportSources) (a d : U8) (scope : Covered d a) :
    chooseFault (restrictSources s a) d = chooseFault s d := by
  unfold chooseFault
  apply congrArg (fun p : ReportFault → Bool => candidates.find? p)
  funext f
  rw [restricted_fault, remainder_restricted _ _ _ scope]

private theorem assembled_restricted (c : ReportCase) (m : U8) :
    assembled (restrictCase c) (c.active &&& m) = assembled c m := by
  apply mask_ext
  intro i
  simp only [assembled, restrictCase, on_and, on_or, on_not]
  tauto

private theorem jointWith_restricted (s : ReportSources) (c : ReportCase) (d : U8) (f : ReportFault)
    (scope : Covered d c.active) :
    jointWith (restrictSources s c.active) (restrictCase c) d f = jointWith s c d f := by
  unfold jointWith
  rw [restricted_fault, remainder_restricted _ _ _ scope, assembled_restricted, choose_restricted]
  exact fun i h => scope i ((on_and ..).mp h).1

/-- Clearing all inactive dependency, prediction and observation bits preserves the reported faults. -/
theorem assess_ignores_inactive (s : ReportSources) (c : ReportCase) (seen : U8) :
    assess_reports (restrictSources s c.active) (restrictCase c) (c.active &&& seen) =
      assess_reports s c seen := by
  rw [assess_reports_exact, assess_reports_exact]
  simp only [assessed, restrictCase, differences_normalized]
  rw [choose_restricted _ _ _ (difference_scope c.active c.first seen),
    choose_restricted _ _ _ (difference_scope c.active c.second seen)]

/-- Clearing all inactive dependency and prediction bits preserves the entire joint witness. -/
theorem joint_ignores_inactive (s : ReportSources) (c : ReportCase) :
    find_joint_observation (restrictSources s c.active) (restrictCase c) = find_joint_observation s c := by
  rw [find_joint_observation_exact, find_joint_observation_exact]
  apply congrArg Result.ok
  unfold jointChoice
  rw [show Differences (restrictCase c).active (restrictCase c).first (restrictCase c).second =
    Differences c.active c.first c.second from differences_normalized ..]
  apply congrArg (fun f : ReportFault → Option JointObservation => candidates.findSome? f)
  funext f
  exact jointWith_restricted _ _ _ _ (difference_scope c.active c.first c.second)

namespace FourSources

/-- The bit order is AB, AC, AD, BC, BD, CD. -/
def fixtureSources : ReportSources := ⟨7#u8, 25#u8, 42#u8, 52#u8⟩

def fixtureCase : ReportCase := ⟨63#u8, 0#u8, 63#u8⟩

/-- The labelled star and complementary triangle select opposite hypotheses. The three-edge path fits neither. -/
theorem k4_extracted_controls :
    assess_reports fixtureSources fixtureCase 7#u8 = ok ⟨some .First, none⟩ ∧
    assess_reports fixtureSources fixtureCase 56#u8 = ok ⟨none, some .First⟩ ∧
    assess_reports fixtureSources fixtureCase 41#u8 = ok ⟨none, none⟩ ∧
    find_joint_observation fixtureSources fixtureCase = ok none := ⟨rfl,rfl,rfl,rfl⟩

private def omissionMask (r : Fin 6) : U8 :=
  match r.val with
  | 0 => 62#u8
  | 1 => 61#u8
  | 2 => 59#u8
  | 3 => 55#u8
  | 4 => 47#u8
  | _ => 31#u8

theorem k4_extracted_omissions (r : Fin 6) :
    ∃ out, find_joint_observation fixtureSources {fixtureCase with active := omissionMask r} =
      ok (some out) := by
  have slots : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases slots r with h | h | h | h | h | h <;> subst r <;> exact ⟨_, rfl⟩

end FourSources

/-- info: 'Ethos.Verification.SourceCoverage.touched_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms touched_append

/-- info: 'Ethos.Verification.SourceCoverage.joint_for_fixed_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_for_fixed_sources

/-- info: 'Ethos.Verification.SourceCoverage.overlap_iff_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms overlap_iff_cover

/-- info: 'Ethos.Verification.SourceCoverage.distinguishable_iff_uncovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms distinguishable_iff_uncovered

/-- info: 'Ethos.Verification.SourceCoverage.FourSources.every_two_sources_miss_a_report' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FourSources.every_two_sources_miss_a_report

/-- info: 'Ethos.Verification.SourceCoverage.FourSources.removing_any_report_allows_a_cover' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms FourSources.removing_any_report_allows_a_cover

/-- info: 'Ethos.Verification.SourceCoverage.FourSources.k4_distinguishable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FourSources.k4_distinguishable

/-- info: 'Ethos.Verification.SourceCoverage.FourSources.k4_labelled_tie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FourSources.k4_labelled_tie

/-- info: 'Ethos.Verification.SourceCoverage.FourSources.k4_omission_admits_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FourSources.k4_omission_admits_joint

/-- info: 'Ethos.Verification.SourceCoverage.differences_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differences_normalized

/-- info: 'Ethos.Verification.SourceCoverage.explains_iff_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms explains_iff_covered

/-- info: 'Ethos.Verification.SourceCoverage.report_differences_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms report_differences_exact

/-- info: 'Ethos.Verification.SourceCoverage.report_fault_mask_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_fault_mask_exact

/-- info: 'Ethos.Verification.SourceCoverage.find_report_fault_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms find_report_fault_exact

/-- info: 'Ethos.Verification.SourceCoverage.no_fault_iff_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_fault_iff_agreement

/-- info: 'Ethos.Verification.SourceCoverage.assess_reports_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assess_reports_exact

/-- info: 'Ethos.Verification.SourceCoverage.assessed_reports_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms assessed_reports_certified

/-- info: 'Ethos.Verification.SourceCoverage.joint_observation_with_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms joint_observation_with_exact

/-- info: 'Ethos.Verification.SourceCoverage.find_joint_observation_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms find_joint_observation_exact

/-- info: 'Ethos.Verification.SourceCoverage.returned_joint_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_joint_valid

/-- info: 'Ethos.Verification.SourceCoverage.returned_none_iff_distinguishable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms returned_none_iff_distinguishable

/-- info: 'Ethos.Verification.SourceCoverage.returned_some_iff_joint_byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms returned_some_iff_joint_byte

/-- info: 'Ethos.Verification.SourceCoverage.assess_ignores_inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assess_ignores_inactive

/-- info: 'Ethos.Verification.SourceCoverage.joint_ignores_inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_ignores_inactive

/-- info: 'Ethos.Verification.SourceCoverage.FourSources.k4_extracted_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FourSources.k4_extracted_controls

/-- info: 'Ethos.Verification.SourceCoverage.FourSources.k4_extracted_omissions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FourSources.k4_extracted_omissions

end Ethos.Verification.SourceCoverage
