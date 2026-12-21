import Mathlib.Order.Extension.Linear

/-!
An observer is given a partial order on reports. An alternative specifies
sets B and A required before and after acquisition respectively (Ι.1 1164b20-21).
Can one linear extension preserve a whole family of alternatives,
each with its own cut? Which comparisons then hold in every such extension?

The sets, order and single acquisition per alternative are hypotheses.
The report and alternative types can be empty or infinite.
-/

set_option autoImplicit false

namespace OrderExtensions

open Relation

variable {E I : Type*} {pre lin : E → E → Prop}

/-- The supplied order is weak. A linear extension retains all its comparisons. -/
def Extends (pre lin : E → E → Prop) : Prop :=
  IsLinearOrder E lin ∧ ∀ x y, pre x y → lin x y

/-- In a linear order this puts every member of B strictly before every member of A. -/
def Consistent (pre : E → E → Prop) (B A : Set E) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ pre a b

def Compatible (pre : E → E → Prop) (B A : Set E) (lin : E → E → Prop) : Prop :=
  Extends pre lin ∧ Consistent lin B A

def Common (pre : E → E → Prop) (B A : I → Set E) (lin : E → E → Prop) : Prop :=
  Extends pre lin ∧ ∀ i, Consistent lin (B i) (A i)

/-- A report after cut i is no later than a report before cut j.
The two reports can be the same. -/
def Earlier (pre : E → E → Prop) (B A : I → Set E) (i j : I) : Prop :=
  ∃ a ∈ A i, ∃ b ∈ B j, pre a b

def Acyclic (g : E → E → Prop) : Prop :=
  ∀ x, ¬ TransGen g x x

/-- Reach cut j from x by reaching some B and then following zero or more cut edges. -/
def ToCut (pre : E → E → Prop) (B A : I → Set E) (x : E) (j : I) : Prop :=
  ∃ i, (∃ b ∈ B i, pre x b) ∧ ReflTransGen (Earlier pre B A) i j

/-- Either the reports were already comparable in this direction, or a chain
of cuts connects them. The first and last cut may coincide. -/
def Consequence (pre : E → E → Prop) (B A : I → Set E) (x y : E) : Prop :=
  pre x y ∨ ∃ j, ToCut pre B A x j ∧ ∃ a ∈ A j, pre a y

section Family

variable {B A : I → Set E} {i j : I}

/-- Along a chain of cuts, everything required before the first is strictly
earlier than everything required after the last. -/
theorem Common.separates (h : Common pre B A lin) (path : ReflTransGen (Earlier pre B A) i j) :
    Consistent lin (B i) (A j) := by
  induction path with
  | refl => exact h.2 i
  | tail _ edge ih =>
    obtain ⟨a, ha, b, hb, ab⟩ := edge
    intro y hy x hx yx
    have xa := (h.1.1.total x a).resolve_right (ih a ha x hx)
    exact h.2 _ y hy b hb (h.1.1.trans _ _ _ yx (h.1.1.trans _ _ _ xa (h.1.2 _ _ ab)))

theorem Common.acyclic (h : Common pre B A lin) : Acyclic (Earlier pre B A) := by
  intro i cycle
  obtain ⟨j, path, a, ha, b, hb, ab⟩ := TransGen.tail'_iff.mp cycle
  exact h.separates path a ha b hb (h.1.2 _ _ ab)

/-- Closing the report order under these chains preserves antisymmetry
when the alternative graph admits no cycle. -/
theorem consequence_order (hpre : IsPartialOrder E pre) (dag : Acyclic (Earlier pre B A)) :
    IsPartialOrder E (Consequence pre B A) := by
  have close {x y : E} {j : I} (left : ToCut pre B A x j)
      (right : ∃ a ∈ A j, pre a y) (back : pre y x) : False := by
    obtain ⟨i, ⟨b, hb, xb⟩, path⟩ := left
    obtain ⟨a, ha, ay⟩ := right
    exact dag i (.tail' path ⟨a, ha, b, hb, hpre.trans _ _ _ ay (hpre.trans _ _ _ back xb)⟩)
  refine { refl := fun x => .inl (hpre.refl x), trans := ?_, antisymm := ?_ }
  · rintro x y z (xy | ⟨j, left, a, ha, ay⟩) (yz | ⟨k, ⟨i, ⟨b, hb, yb⟩, path⟩, right⟩)
    · exact .inl (hpre.trans _ _ _ xy yz)
    · exact .inr ⟨k, ⟨i, ⟨b, hb, hpre.trans _ _ _ xy yb⟩, path⟩, right⟩
    · exact .inr ⟨j, left, a, ha, hpre.trans _ _ _ ay yz⟩
    · obtain ⟨l, first, p⟩ := left
      exact .inr ⟨k, ⟨l, first, (p.tail ⟨a, ha, b, hb, hpre.trans _ _ _ ay yb⟩).trans path⟩, right⟩
  · rintro x y (xy | ⟨j, left, right⟩) (yx | ⟨k, left', right'⟩)
    · exact hpre.antisymm _ _ xy yx
    · exact (close left' right' xy).elim
    · exact (close left right yx).elim
    · obtain ⟨i, ⟨b, hb, xb⟩, p⟩ := left
      obtain ⟨a, ha, ay⟩ := right
      obtain ⟨l, ⟨d, hd, yd⟩, q⟩ := left'
      obtain ⟨c, hc, cx⟩ := right'
      have path := (p.tail (c := l) ⟨a, ha, d, hd, hpre.trans _ _ _ ay yd⟩).trans q
      exact (dag i (.tail' path ⟨c, hc, b, hb, hpre.trans _ _ _ cx xb⟩)).elim

theorem common_extension_iff (hpre : IsPartialOrder E pre) (dag : Acyclic (Earlier pre B A))
    (lin : E → E → Prop) : Common pre B A lin ↔ Extends (Consequence pre B A) lin := by
  constructor
  · intro h
    refine ⟨h.1.1, ?_⟩
    rintro x y (xy | ⟨j, ⟨i, ⟨b, hb, xb⟩, path⟩, a, ha, ay⟩)
    · exact h.1.2 _ _ xy
    · have ba := (h.1.1.total b a).resolve_right (h.separates path a ha b hb)
      exact h.1.1.trans _ _ _ (h.1.2 _ _ xb) (h.1.1.trans _ _ _ ba (h.1.2 _ _ ay))
  · rintro ⟨order, keep⟩
    refine ⟨⟨order, fun _ _ xy => keep _ _ (.inl xy)⟩, ?_⟩
    intro i a ha b hb ab
    have ba := keep b a (.inr ⟨i, ⟨i, ⟨b, hb, hpre.refl _⟩, .refl⟩, a, ha, hpre.refl _⟩)
    obtain rfl := order.antisymm _ _ ab ba
    exact dag i (.single ⟨a, ha, a, hb, hpre.refl _⟩)

/-- One order preserves all the alternatives, with a separate cut for each,
exactly when the strict constraints on their cuts have no finite cycle. -/
theorem family_iff (hpre : IsPartialOrder E pre) (B A : I → Set E) :
    (∃ lin, Common pre B A lin) ↔ Acyclic (Earlier pre B A) := by
  refine ⟨fun ⟨_, h⟩ => h.acyclic, fun dag => ?_⟩
  haveI := consequence_order hpre dag
  obtain ⟨lin, hlin⟩ := extend_partialOrder (Consequence pre B A)
  exact ⟨lin, (common_extension_iff hpre dag lin).mpr hlin⟩

end Family

theorem compatible_iff (hpre : IsPartialOrder E pre) (B A : Set E) :
    (∃ lin, Compatible pre B A lin) ↔ Consistent pre B A := by
  constructor
  · rintro ⟨_, h, clear⟩ a ha b hb ab
    exact clear a ha b hb (h.2 _ _ ab)
  · intro clear
    have dag : Acyclic (Earlier pre (fun _ : Unit => B) (fun _ => A)) := by
      intro i cycle
      obtain ⟨_, _, a, ha, b, hb, ab⟩ := TransGen.tail'_iff.mp cycle
      exact clear a ha b hb ab
    obtain ⟨lin, ext, all⟩ := (family_iff hpre _ _).mpr dag
    exact ⟨lin, ext, all ()⟩

/-- The original evidence is the intersection of all linear extensions.
A missing comparison has an extension witnessing the strict reverse. -/
theorem intersection_iff (hpre : IsPartialOrder E pre) (x y : E) :
    (∀ lin, Extends pre lin → lin x y) ↔ pre x y := by
  refine ⟨fun all => ?_, fun xy _ ext => ext.2 _ _ xy⟩
  by_contra miss
  have clear : Consistent pre {y} {x} := by
    rintro a (rfl : a = x) b (rfl : b = y)
    exact miss
  obtain ⟨lin, ext, cut⟩ := (compatible_iff hpre _ _).mpr clear
  exact cut _ rfl _ rfl (all lin ext)

/-- Every linear extension retains this alternative precisely when all
required comparisons are already strict in the supplied partial order. -/
theorem every_iff (hpre : IsPartialOrder E pre) (B A : Set E) :
    (∀ lin, Extends pre lin → Consistent lin B A) ↔ ∀ b ∈ B, ∀ a ∈ A, pre b a ∧ b ≠ a := by
  constructor
  · intro all b hb a ha
    have ba := (intersection_iff hpre b a).mp fun lin ext =>
      (ext.1.total _ _).resolve_right (all lin ext a ha b hb)
    obtain ⟨lin, ext⟩ := extend_partialOrder pre
    exact ⟨ba, fun eq => all lin ext a ha b hb (eq ▸ ext.1.refl b)⟩
  · intro all _lin ext a ha b hb ab
    obtain ⟨ba, ne⟩ := all b hb a ha
    exact ne (ext.1.antisymm _ _ (ext.2 _ _ ba) ab)

/-- A chain of cuts accounts for every new forced comparison. -/
theorem family_forced_iff {B A : I → Set E} (hpre : IsPartialOrder E pre)
    (dag : Acyclic (Earlier pre B A)) (x y : E) :
    (∀ lin, Common pre B A lin → lin x y) ↔ Consequence pre B A x y := by
  simp only [common_extension_iff hpre dag, intersection_iff (consequence_order hpre dag)]

/-- One cut adds the product of two sets to the supplied comparisons. -/
theorem forced_iff {B A : Set E} (hpre : IsPartialOrder E pre)
    (clear : Consistent pre B A) (x y : E) :
    (∀ lin, Compatible pre B A lin → lin x y) ↔
      pre x y ∨ ((∃ b ∈ B, pre x b) ∧ (∃ a ∈ A, pre a y)) := by
  obtain ⟨_, ext, fit⟩ := (compatible_iff hpre _ _).mpr clear
  have h : Common pre (fun _ : Unit => B) (fun _ => A) _ := ⟨ext, fun _ => fit⟩
  constructor
  · intro all
    rcases (family_forced_iff hpre h.acyclic x y).mp
        (fun _ ok => all _ ⟨ok.1, ok.2 ()⟩) with xy | ⟨_, ⟨_, left, _⟩, right⟩
    · exact .inl xy
    · exact .inr ⟨left, right⟩
  · intro xy lin ok
    apply (family_forced_iff hpre h.acyclic x y).mpr _ lin ⟨ok.1, fun _ => ok.2⟩
    exact xy.imp_right fun ⟨left, right⟩ => ⟨(), ⟨(), left, .refl⟩, right⟩

/-- An initial segment can be empty or contain all the reports. -/
def Prefix (pre : E → E → Prop) (s : Set E) : Prop :=
  ∀ i j, pre i j → j ∈ s → i ∈ s

def Cut (pre : E → E → Prop) (B A s : Set E) : Prop :=
  Prefix pre s ∧ B ⊆ s ∧ ∀ i ∈ A, i ∉ s

theorem Cut.consistent {B A s : Set E} (cut : Cut pre B A s) : Consistent pre B A :=
  fun a ha b hb ab => cut.2.2 a ha (cut.1 a b ab (cut.2.1 hb))

/-- Put the whole chosen prefix before its complement. This realizes the
prescribed set of reports, including every decision about an optional report. -/
theorem represents_iff (hpre : IsPartialOrder E pre) (B A s : Set E) :
    (∃ lin, Compatible pre B A lin ∧ Cut lin B A s) ↔ Cut pre B A s := by
  constructor
  · rintro ⟨_, ⟨⟨_, keep⟩, _⟩, closed, rest⟩
    exact ⟨fun i j ij => closed i j (keep i j ij), rest⟩
  · rintro ⟨closed, rest⟩
    have clear : Consistent pre s sᶜ := fun a ha b hb ab => ha (closed a b ab hb)
    obtain ⟨lin, ext, separate⟩ := (compatible_iff hpre _ _).mpr clear
    have fit : Cut lin B A s :=
      ⟨fun i j ij hj => Classical.byContradiction fun hi => separate i hi j hj ij, rest⟩
    exact ⟨lin, ⟨ext, fit.consistent⟩, fit⟩

section Sparse

variable {g : E → E → Prop} {B A : I → Set E} {x y : E} {i j : I}

/-- A generating graph uses strict edges. Its reflexive transitive closure
is the supplied weak order. -/
theorem Acyclic.partialOrder (dag : Acyclic g) : IsPartialOrder E (ReflTransGen g) where
  refl _ := .refl
  trans _ _ _ := ReflTransGen.trans
  antisymm x _ xy yx := by
    rcases reflTransGen_iff_eq_or_transGen.mp yx with eq | path
    · exact eq
    · exact (dag x (path.trans_right xy)).elim

/-- Expand a sparse report graph with a marker for each alternative.
There is no direct edge between markers. -/
inductive Step (g : E → E → Prop) (B A : I → Set E) : E ⊕ I → E ⊕ I → Prop where
  | report {x y : E} : g x y → Step g B A (.inl x) (.inl y)
  | before {x : E} {i : I} : x ∈ B i → Step g B A (.inl x) (.inr i)
  | after {i : I} {y : E} : y ∈ A i → Step g B A (.inr i) (.inl y)

theorem report_path (path : ReflTransGen g x y) :
    ReflTransGen (Step g B A) (.inl x) (.inl y) :=
  path.lift Sum.inl fun _ _ edge => .report edge

theorem marker_step (edge : Earlier (ReflTransGen g) B A i j) :
    TransGen (Step g B A) (.inr i) (.inr j) := by
  obtain ⟨a, ha, b, hb, ab⟩ := edge
  exact .head' (.after ha) ((report_path ab).tail (.before hb))

/-- Eliminate the markers from every path starting at a report.
At a marker we have reached that cut. At a report we may also have
followed just the original graph. -/
theorem project_path {v : E ⊕ I} (path : ReflTransGen (Step g B A) (.inl x) v) :
    Sum.elim (Consequence (ReflTransGen g) B A x) (ToCut (ReflTransGen g) B A x) v := by
  induction path with
  | refl => exact Or.inl ReflTransGen.refl
  | tail _ edge ih =>
    cases edge with
    | report yz =>
      rcases ih with xy | ⟨i, left, a, ha, ay⟩
      · exact Or.inl (xy.tail yz)
      · exact Or.inr ⟨i, left, a, ha, ay.tail yz⟩
    | before hy =>
      rcases ih with xy | ⟨j, ⟨i, left, p⟩, a, ha, ay⟩
      · exact ⟨_, ⟨_, hy, xy⟩, .refl⟩
      · exact ⟨i, left, p.tail ⟨a, ha, _, hy, ay⟩⟩
    | after hy => exact Or.inr ⟨_, ih, _, hy, .refl⟩

/-- Reachability in the expanded graph computes the chain formula exactly. -/
theorem path_iff (g : E → E → Prop) (B A : I → Set E) (x y : E) :
    ReflTransGen (Step g B A) (.inl x) (.inl y) ↔ Consequence (ReflTransGen g) B A x y := by
  refine ⟨fun p => project_path p, ?_⟩
  rintro (xy | ⟨j, ⟨i, ⟨b, hb, xb⟩, path⟩, a, ha, ay⟩)
  · exact report_path xy
  · have p : ReflTransGen (Step g B A) (.inr i) (.inr j) :=
      path.lift' Sum.inr fun _ _ h => (marker_step h).to_reflTransGen
    exact (((report_path xb).tail (.before hb)).trans p).trans ((report_path ay).head (.after ha))

/-- Positive length matters. A path leaving a marker and returning to it
witnesses a contradiction even if it visits just one report. -/
theorem marker_path_iff (g : E → E → Prop) (B A : I → Set E) (i j : I) :
    TransGen (Step g B A) (.inr i) (.inr j) ↔ TransGen (Earlier (ReflTransGen g) B A) i j := by
  refine ⟨fun path => ?_, fun path => path.lift' Sum.inr fun _ _ edge => marker_step edge⟩
  obtain ⟨_, edge, tail⟩ := TransGen.head'_iff.mp path
  cases edge with
  | after ha =>
    obtain ⟨k, ⟨b, hb, ab⟩, rest⟩ := project_path tail
    exact .head' ⟨_, ha, b, hb, ab⟩ rest

/-- Checking the expanded graph for cycles tests the original order and the joint
constraints. This test requires no transitive closure as input. -/
theorem acyclic_iff (g : E → E → Prop) (B A : I → Set E) :
    Acyclic (Step g B A) ↔ Acyclic g ∧ Acyclic (Earlier (ReflTransGen g) B A) := by
  constructor
  · intro dag
    exact ⟨fun _ p => dag _ (p.lift Sum.inl fun _ _ h => .report h),
      fun _ p => dag _ ((marker_path_iff _ _ _ _ _).mpr p)⟩
  · rintro ⟨base, cuts⟩
    have marker (i : I) : ¬ TransGen (Step g B A) (.inr i) (.inr i) :=
      fun path => cuts i ((marker_path_iff _ _ _ _ _).mp path)
    rintro (x | i) cycle
    · obtain ⟨_, edge, rest⟩ := TransGen.head'_iff.mp cycle
      cases edge with
      | before hx => exact marker _ (.tail' rest (.before hx))
      | report xy =>
        rcases project_path rest with yx | ⟨j, ⟨i, ⟨b, hb, yb⟩, p⟩, a, ha, ax⟩
        · exact base x (.head' xy yx)
        · exact cuts i (.tail' p ⟨a, ha, b, hb, (ax.tail xy).trans yb⟩)
    · exact marker i cycle

/-- The strict sparse graph criterion for retaining all the alternatives. -/
theorem common_iff (dag : Acyclic g) (B A : I → Set E) :
    (∃ lin, Common (ReflTransGen g) B A lin) ↔ Acyclic (Step g B A) := by
  rw [family_iff dag.partialOrder, acyclic_iff, and_iff_right dag]

/-- A report comparison survives every common order exactly when the
expanded graph has a path, allowing the empty path at a report itself. -/
theorem common_forced_iff (dag : Acyclic (Step g B A)) (x y : E) :
    (∀ lin, Common (ReflTransGen g) B A lin → lin x y) ↔
      ReflTransGen (Step g B A) (.inl x) (.inl y) := by
  obtain ⟨base, cuts⟩ := (acyclic_iff _ _ _).mp dag
  rw [family_forced_iff base.partialOrder cuts, path_iff]

end Sparse

section Projection

variable {g : E → E → Prop} {B A : I → Set E}

def reports (full : E ⊕ I → E ⊕ I → Prop) (x y : E) : Prop :=
  full (.inl x) (.inl y)

def atMarker (full : E ⊕ I → E ⊕ I → Prop) (i : I) : Set E :=
  {x | full (.inl x) (.inr i)}

/-- Read off the report order and each marker's preceding reports.
Distinct markers can have equal prefixes. -/
theorem projection {full : E ⊕ I → E ⊕ I → Prop}
    (h : Extends (ReflTransGen (Step g B A)) full) :
    Common (ReflTransGen g) B A (reports full) ∧
      ∀ i, Cut (reports full) (B i) (A i) (atMarker full i) := by
  have order : IsLinearOrder E (reports full) :=
    { refl := fun _ => h.1.refl _
      trans := fun _ _ _ => h.1.trans _ _ _
      antisymm := fun _ _ xy yx => Sum.inl.inj (h.1.antisymm _ _ xy yx)
      total := fun _ _ => h.1.total _ _ }
  have cuts (i : I) : Cut (reports full) (B i) (A i) (atMarker full i) := by
    refine ⟨fun _ _ xy hy => h.1.trans _ _ _ xy hy, fun _ hb => h.2 _ _ (.single (.before hb)), ?_⟩
    intro a ha inside
    cases h.1.antisymm _ _ inside (h.2 _ _ (.single (.after ha)))
  exact ⟨⟨⟨order, fun _ _ p => h.2 _ _ (report_path p)⟩, fun i => (cuts i).consistent⟩, cuts⟩

/-- Every compatible report order arises by projecting an order of the
expanded graph. To realize a particular one, first impose all its strict
report comparisons and then insert the markers. -/
theorem projection_iff (dag : Acyclic g) (B A : I → Set E) (lin : E → E → Prop) :
    Common (ReflTransGen g) B A lin ↔
      ∃ full, Extends (ReflTransGen (Step g B A)) full ∧ reports full = lin := by
  constructor
  · intro h
    have order := h.1.1
    let strict x y := ¬ lin y x
    have reach : ReflTransGen strict = lin := by
      funext x y
      apply propext
      constructor
      · intro path
        induction path with
        | refl => exact order.refl _
        | tail _ edge ih => exact order.trans _ _ _ ih ((order.total _ _).resolve_right edge)
      · intro xy
        by_cases yx : lin y x
        · obtain rfl := order.antisymm _ _ xy yx
          exact .refl
        · exact .single yx
    have base : Acyclic strict := by
      intro x cycle
      obtain ⟨y, edge, path⟩ := TransGen.head'_iff.mp cycle
      rw [reach] at path
      exact edge path
    have sorted : Acyclic (Step strict B A) := by
      apply (common_iff base B A).mp
      rw [reach]
      exact ⟨lin, ⟨order, fun _ _ xy => xy⟩, h.2⟩
    haveI := sorted.partialOrder
    obtain ⟨full, total, keep⟩ := extend_partialOrder (ReflTransGen (Step strict B A))
    refine ⟨full, ⟨total, ?_⟩, ?_⟩
    · intro u v path
      apply keep
      refine ReflTransGen.mono ?_ path
      intro a b edge
      cases edge with
      | report xy =>
        apply Step.report
        intro yx
        obtain rfl := order.antisymm _ _ (h.1.2 _ _ (.single xy)) yx
        exact dag _ (.single xy)
      | before hb => exact .before hb
      | after ha => exact .after ha
    · have retain (x y : E) (xy : lin x y) : reports full x y := by
        rw [← reach] at xy
        exact keep _ _ (report_path xy)
      funext x y
      refine propext ⟨fun xy => ?_, retain x y⟩
      rcases order.total x y with le | ge
      · exact le
      · obtain rfl := Sum.inl.inj (total.antisymm _ _ xy (retain _ _ ge))
        exact order.refl _
  · rintro ⟨full, ext, rfl⟩
    exact (projection ext).1

end Projection

/-- info: 'OrderExtensions.Common.separates' does not depend on any axioms -/
#guard_msgs in
#print axioms Common.separates

/-- info: 'OrderExtensions.Common.acyclic' does not depend on any axioms -/
#guard_msgs in
#print axioms Common.acyclic

/-- info: 'OrderExtensions.consequence_order' does not depend on any axioms -/
#guard_msgs in
#print axioms consequence_order

/-- info: 'OrderExtensions.common_extension_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms common_extension_iff

/-- info: 'OrderExtensions.family_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_iff

/-- info: 'OrderExtensions.compatible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compatible_iff

/-- info: 'OrderExtensions.intersection_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intersection_iff

/-- info: 'OrderExtensions.every_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms every_iff

/-- info: 'OrderExtensions.family_forced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms family_forced_iff

/-- info: 'OrderExtensions.forced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forced_iff

/-- info: 'OrderExtensions.Cut.consistent' does not depend on any axioms -/
#guard_msgs in
#print axioms Cut.consistent

/-- info: 'OrderExtensions.represents_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms represents_iff

/-- info: 'OrderExtensions.Acyclic.partialOrder' does not depend on any axioms -/
#guard_msgs in
#print axioms Acyclic.partialOrder

/-- info: 'OrderExtensions.report_path' does not depend on any axioms -/
#guard_msgs in
#print axioms report_path

/-- info: 'OrderExtensions.marker_step' does not depend on any axioms -/
#guard_msgs in
#print axioms marker_step

/-- info: 'OrderExtensions.project_path' does not depend on any axioms -/
#guard_msgs in
#print axioms project_path

/-- info: 'OrderExtensions.path_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms path_iff

/-- info: 'OrderExtensions.marker_path_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms marker_path_iff

/-- info: 'OrderExtensions.acyclic_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms acyclic_iff

/-- info: 'OrderExtensions.common_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms common_iff

/-- info: 'OrderExtensions.common_forced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms common_forced_iff

/-- info: 'OrderExtensions.projection' does not depend on any axioms -/
#guard_msgs in
#print axioms projection

/-- info: 'OrderExtensions.projection_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms projection_iff

end OrderExtensions
