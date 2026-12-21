import Readings.Funs

/-!
# Transfer within a supplied scope of analogy

The bowl of Dionysus and shield of Ares illustrate an analogy between two
pairs (Ποιητ. 21 1457b19-22). Calling a shield a wine-less bowl can expressly
deny a familiar association (Ποιητ. 21 1457b30-33). The model checks supplied
positive facts in a shared vocabulary and keeps designated endpoints fixed
under the map. Establishing an explicit denial needs separate evidence.
-/

namespace Ethos.Verification.ScopedAnalogy

/-- A relation symbol has a declared finite arity. Arguments in an atom may
repeat. The two-object fixture below uses arities one and two. -/
structure Atom {L : Type} (arity : L → Nat) (X : Type) where
  symbol : L
  args : Fin (arity symbol) → X

def Atom.rename {L X Y : Type} {arity : L → Nat} (f : X → Y) (a : Atom arity X) : Atom arity Y :=
  ⟨a.symbol, f ∘ a.args⟩

private theorem rename_twice {L X Y Z : Type} {arity : L → Nat} (f : X → Y) (g : Y → Z)
    (a : Atom arity X) : (a.rename f).rename g = a.rename (g ∘ f) := rfl

/-- The listed facts are the positive data used by the model. The marked
objects supply the interpretations of the names, which may coincide. -/
structure Table {L : Type} (arity : L → Nat) (k : Nat) (X : Type) where
  marked : Fin k → X
  facts : List (Atom arity X)

/-- Query parameters represent the names. The same variable can occur in
multiple atoms, name positions, or positive equality tests. -/
structure Query {L : Type} (arity : L → Nat) (k : Nat) (V : Type) where
  parameters : Fin k → V
  conjuncts : List (Atom arity V)
  equalities : List (V × V)

variable {L X Y V : Type} {arity : L → Nat} {k : Nat}

def Matches (q : Query arity k V) (t : Table arity k X) : Prop :=
  ∃ v : V → X, (∀ i, v (q.parameters i) = t.marked i) ∧
    (∀ a ∈ q.conjuncts, a.rename v ∈ t.facts) ∧ ∀ xy ∈ q.equalities, v xy.1 = v xy.2

def Preserves (s : Table arity k X) (t : Table arity k Y) (f : X → Y) : Prop :=
  (∀ i, f (s.marked i) = t.marked i) ∧ ∀ a ∈ s.facts, a.rename f ∈ t.facts

def Transfers (s : Table arity k X) (t : Table arity k Y) : Prop :=
  ∀ (W : Type) [Finite W] (q : Query arity k W), Matches q s → Matches q t

def diagram (s : Table arity k X) : Query arity k X := ⟨s.marked, s.facts, []⟩

/-- Equality between two named endpoints is observable even when the
supplied vocabulary contains no relation facts. -/
def nameEquality (arity : L → Nat) (i j : Fin k) : Query arity k (Fin k) :=
  ⟨id, [], [(i, j)]⟩

theorem matches_name_equality_iff (t : Table arity k X) (i j : Fin k) :
    Matches (nameEquality arity i j) t ↔ t.marked i = t.marked j := by
  constructor
  · rintro ⟨v, names, _, eqs⟩
    exact (names i).symm.trans ((eqs (i, j) (by simp [nameEquality])).trans (names j))
  · intro same
    exact ⟨t.marked, fun _ => rfl, by simp [nameEquality], by simpa [nameEquality] using same⟩

theorem diagram_matches_iff (s : Table arity k X) (t : Table arity k Y) :
    Matches (diagram s) t ↔ ∃ f, Preserves s t f := by
  constructor
  · rintro ⟨f, marks, facts, _⟩; exact ⟨f, marks, facts⟩
  · rintro ⟨f, marks, facts⟩; exact ⟨f, marks, facts, by simp [diagram]⟩

theorem diagram_self (s : Table arity k X) : Matches (diagram s) s := by
  refine (diagram_matches_iff ..).2 ⟨id, fun _ => rfl, ?_⟩
  intro a ha
  exact ha

/-- A finite source gives its own finite separating query. The forward
preservation of queries uses only composition and congruence for equality. -/
theorem positive_queries_transfer_iff [Finite X] (s : Table arity k X) (t : Table arity k Y) :
    Transfers s t ↔ ∃ f, Preserves s t f := by
  constructor
  · intro tr
    exact (diagram_matches_iff ..).1 (tr X (diagram s) (diagram_self s))
  · rintro ⟨f, names, facts⟩ W _ q ⟨v, qm, qf, qe⟩
    refine ⟨f ∘ v, ?_, ?_, ?_⟩
    · intro i
      change f (v (q.parameters i)) = _
      rw [qm, names]
    · intro a ha
      simpa only [rename_twice] using facts _ (qf a ha)
    · intro xy he
      exact congrArg f (qe xy he)

theorem diagram_refutes_iff [Finite X] (s : Table arity k X) (t : Table arity k Y) :
    (Matches (diagram s) s ∧ ¬ Matches (diagram s) t) ↔ ¬ Transfers s t := by
  rw [positive_queries_transfer_iff, diagram_matches_iff s t]
  exact ⟨And.right, fun h => ⟨diagram_self s, h⟩⟩

/-! ## The two-object extracted checker -/

open Aeneas Aeneas.Std Result readings

deriving instance DecidableEq for readings.AnalogyObject, readings.AnalogyMap

instance : Fintype AnalogyObject where
  elems := {.First, .Second}
  complete x := by cases x <;> simp

def rowAt (r : AnalogyPair) : AnalogyObject → Bool
  | .First => r.first
  | .Second => r.second

def relatedAt (d : AnalogyDescription) : AnalogyObject → AnalogyObject → Bool
  | .First => rowAt d.binary_first
  | .Second => rowAt d.binary_second

def imageAt (m : AnalogyMap) : AnalogyObject → AnalogyObject
  | .First => m.first
  | .Second => m.second

def packedMap (f : AnalogyObject → AnalogyObject) : AnalogyMap := ⟨f .First, f .Second⟩

private theorem image_packed (f : AnalogyObject → AnalogyObject) : imageAt (packedMap f) = f := by
  funext x; cases x <;> rfl

def namedAt (d : AnalogyDescription) (i : Fin 2) : AnalogyObject :=
  if i = 0 then d.first_name else d.second_name

inductive Symbol where | unary | binary

abbrev symbolArity : Symbol → Nat
  | .unary => 1
  | .binary => 2

def unaryAtom (x : AnalogyObject) : Atom symbolArity AnalogyObject :=
  ⟨.unary, fun _ => x⟩

def binaryAtom (x y : AnalogyObject) : Atom symbolArity AnalogyObject :=
  ⟨.binary, fun i => if i = 0 then x else y⟩

private def allAtoms : List (Atom symbolArity AnalogyObject) :=
  [unaryAtom .First, unaryAtom .Second,
   binaryAtom .First .First, binaryAtom .First .Second,
   binaryAtom .Second .First, binaryAtom .Second .Second]

def holds (sc : AnalogyScope) (d : AnalogyDescription) (a : Atom symbolArity AnalogyObject) : Bool :=
  match a with
  | ⟨.unary, args⟩ => sc.unary && rowAt d.unary (args 0)
  | ⟨.binary, args⟩ => sc.binary && relatedAt d (args 0) (args 1)

def scopedTable (sc : AnalogyScope) (d : AnalogyDescription) : Table symbolArity 2 AnalogyObject :=
  ⟨namedAt d, allAtoms.filter (holds sc d)⟩

private theorem unary_listed (x : AnalogyObject) : unaryAtom x ∈ allAtoms := by
  cases x <;> simp [allAtoms]

private theorem binary_listed (x y : AnalogyObject) : binaryAtom x y ∈ allAtoms := by
  cases x <;> cases y <;> simp [allAtoms]

private theorem unary_mem (sc : AnalogyScope) (d : AnalogyDescription) (x : AnalogyObject) :
    unaryAtom x ∈ (scopedTable sc d).facts ↔ sc.unary = true ∧ rowAt d.unary x = true := by
  change _ ∈ allAtoms.filter _ ↔ _
  rw [List.mem_filter, and_iff_right (unary_listed _)]
  simp [holds, unaryAtom]

private theorem binary_mem (sc : AnalogyScope) (d : AnalogyDescription) (x y : AnalogyObject) :
    binaryAtom x y ∈ (scopedTable sc d).facts ↔ sc.binary = true ∧ relatedAt d x y = true := by
  change _ ∈ allAtoms.filter _ ↔ _
  rw [List.mem_filter, and_iff_right (binary_listed ..)]
  simp [holds, binaryAtom]

private theorem rename_unary (f : AnalogyObject → AnalogyObject) (x : AnalogyObject) :
    (unaryAtom x).rename f = unaryAtom (f x) := rfl

private theorem rename_binary (f : AnalogyObject → AnalogyObject) (x y : AnalogyObject) :
    (binaryAtom x y).rename f = binaryAtom (f x) (f y) := by
  unfold Atom.rename binaryAtom
  apply congrArg (fun args => (⟨.binary, args⟩ : Atom symbolArity AnalogyObject))
  funext i
  change f (if i = 0 then x else y) = _
  by_cases h : i = 0 <;> simp [h]

/-- Both named pairs must be respected. Every positive row of each included
relation is carried forward by the same map, including repeated arguments. -/
def MapRespects (sc : AnalogyScope) (s t : AnalogyDescription) (f : AnalogyObject → AnalogyObject) : Prop :=
  (f s.first_name = t.first_name ∧ f s.second_name = t.second_name) ∧
  (∀ x, sc.unary = true → rowAt s.unary x = true → rowAt t.unary (f x) = true) ∧
  (∀ x y, sc.binary = true → relatedAt s x y = true → relatedAt t (f x) (f y) = true)

private instance (sc : AnalogyScope) (s t : AnalogyDescription) (f : AnalogyObject → AnalogyObject) :
    Decidable (MapRespects sc s t f) := by unfold MapRespects; infer_instance

theorem scoped_preserves_iff (sc : AnalogyScope) (s t : AnalogyDescription) (f : AnalogyObject → AnalogyObject) :
    Preserves (scopedTable sc s) (scopedTable sc t) f ↔ MapRespects sc s t f := by
  constructor
  · rintro ⟨h, facts⟩
    refine ⟨⟨h 0, h 1⟩, ?_, ?_⟩
    · intro x active seen
      have sent := facts (unaryAtom x) ((unary_mem ..).2 ⟨active, seen⟩)
      rw [rename_unary] at sent
      exact ((unary_mem ..).1 sent).2
    · intro x y active seen
      have sent := facts (binaryAtom x y) ((binary_mem ..).2 ⟨active, seen⟩)
      rw [rename_binary] at sent
      exact ((binary_mem ..).1 sent).2
  · rintro ⟨names, unary, binary⟩
    constructor
    · intro i
      change f (if i = 0 then s.first_name else s.second_name) = if i = 0 then t.first_name else t.second_name
      by_cases h : i = 0 <;> simp [h, names]
    · have uni (x : AnalogyObject) (hx : unaryAtom x ∈ (scopedTable sc s).facts) :
          (unaryAtom x).rename f ∈ (scopedTable sc t).facts := by
        obtain ⟨active, seen⟩ := (unary_mem ..).1 hx
        exact (unary_mem ..).2 ⟨active, unary _ active seen⟩
      have bin (x y : AnalogyObject) (hx : binaryAtom x y ∈ (scopedTable sc s).facts) :
          (binaryAtom x y).rename f ∈ (scopedTable sc t).facts := by
        obtain ⟨active, seen⟩ := (binary_mem ..).1 hx
        rw [rename_binary]
        exact (binary_mem ..).2 ⟨active, binary _ _ active seen⟩
      intro a ha
      have listed := (List.mem_filter.1 ha).1
      simp only [allAtoms, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with h | h | h | h | h | h <;> subst a <;> first | apply uni _ ha | apply bin _ _ ha

theorem analogy_object_eq_exact (x y : AnalogyObject) :
    analogy_object_eq x y = ok (decide (x = y)) := by cases x <;> cases y <;> rfl

theorem analogy_row_contains_exact (r : AnalogyPair) (x : AnalogyObject) :
    analogy_row_contains r x = ok (rowAt r x) := by cases x <;> rfl

theorem analogy_related_exact (d : AnalogyDescription) (x y : AnalogyObject) :
    analogy_related d x y = ok (relatedAt d x y) := by
  cases x <;> cases y <;> rfl

theorem analogy_image_exact (m : AnalogyMap) (x : AnalogyObject) :
    analogy_image m x = ok (imageAt m x) := by cases x <;> rfl

private theorem twoObjects (p : AnalogyObject → Prop) : (∀ x, p x) ↔ p .First ∧ p .Second :=
  ⟨fun h => ⟨h _, h _⟩, fun ⟨h₁, h₂⟩ x => by cases x <;> assumption⟩

private theorem implication_of_negative_or (p q : Prop) [Decidable p] :
    (¬p ∨ q) ↔ (p → q) := by by_cases h : p <;> simp [h]

theorem analogy_map_preserves_exact (sc : AnalogyScope) (s t : AnalogyDescription) (m : AnalogyMap) :
    analogy_map_preserves sc s t m = ok (decide (MapRespects sc s t (imageAt m))) := by
  simp only [analogy_map_preserves, analogy_object_eq_exact, analogy_image_exact,
    analogy_row_contains_exact, analogy_related_exact, bind_tc_ok, Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, implication_of_negative_or,
    MapRespects, twoObjects, rowAt, relatedAt, imageAt]
  tauto

def candidateMaps : List AnalogyMap :=
  [⟨.First, .First⟩, ⟨.First, .Second⟩, ⟨.Second, .First⟩, ⟨.Second, .Second⟩]

theorem supplied_map_accepted_iff (sc : AnalogyScope) (s t : AnalogyDescription) (m : AnalogyMap) :
    analogy_map_preserves sc s t m = ok true ↔
      Preserves (scopedTable sc s) (scopedTable sc t) (imageAt m) := by
  simp [analogy_map_preserves_exact, scoped_preserves_iff]

private theorem candidate_listed (m : AnalogyMap) : m ∈ candidateMaps := by
  rcases m with ⟨x, y⟩; cases x <;> cases y <;> simp [candidateMaps]

def FirstMap (sc : AnalogyScope) (s t : AnalogyDescription) (m : AnalogyMap) : Prop :=
  MapRespects sc s t (imageAt m) ∧ ∃ before after, candidateMaps = before ++ m :: after ∧
    ∀ prev ∈ before, ¬ MapRespects sc s t (imageAt prev)

theorem find_analogy_map_exact (sc : AnalogyScope) (s t : AnalogyDescription) :
    find_analogy_map sc s t =
      ok (candidateMaps.find? (fun m => decide (MapRespects sc s t (imageAt m)))) := by
  simp only [find_analogy_map, analogy_map_preserves_exact, bind_tc_ok, candidateMaps,
    List.find?_cons, List.find?_nil, decide_eq_true_eq]
  by_cases a : MapRespects sc s t (imageAt ⟨.First, .First⟩) <;> simp [a]
  by_cases b : MapRespects sc s t (imageAt ⟨.First, .Second⟩) <;> simp [b]
  by_cases c : MapRespects sc s t (imageAt ⟨.Second, .First⟩) <;> simp [c]
  by_cases d : MapRespects sc s t (imageAt ⟨.Second, .Second⟩) <;> simp [d]

theorem returned_some_iff_first (sc : AnalogyScope) (s t : AnalogyDescription) (m : AnalogyMap) :
    find_analogy_map sc s t = ok (some m) ↔ FirstMap sc s t m := by
  simp [find_analogy_map_exact, FirstMap, List.find?_eq_some_iff_append]

theorem returned_map_preserves {sc : AnalogyScope} {s t : AnalogyDescription} {m : AnalogyMap}
    (h : find_analogy_map sc s t = ok (some m)) :
    Preserves (scopedTable sc s) (scopedTable sc t) (imageAt m) :=
  (scoped_preserves_iff ..).2 (((returned_some_iff_first ..).1 h).1)

private theorem checked_exists_iff (sc : AnalogyScope) (s t : AnalogyDescription) :
    (∃ m, MapRespects sc s t (imageAt m)) ↔ Transfers (scopedTable sc s) (scopedTable sc t) := by
  rw [positive_queries_transfer_iff]
  constructor
  · rintro ⟨m, h⟩; exact ⟨imageAt m, (scoped_preserves_iff ..).2 h⟩
  · rintro ⟨f, h⟩
    exact ⟨packedMap f, by rw [image_packed]; exact (scoped_preserves_iff ..).1 h⟩

theorem returned_none_iff_no_transfer (sc : AnalogyScope) (s t : AnalogyDescription) :
    find_analogy_map sc s t = ok none ↔ ¬ Transfers (scopedTable sc s) (scopedTable sc t) := by
  rw [find_analogy_map_exact, Result.ok.injEq, ← checked_exists_iff]
  simp only [List.find?_eq_none, decide_eq_true_eq]
  exact ⟨fun h ⟨m, hm⟩ => h m (candidate_listed m) hm, fun h m _ hm => h ⟨m, hm⟩⟩

theorem returned_some_iff_transfer (sc : AnalogyScope) (s t : AnalogyDescription) :
    (∃ m, find_analogy_map sc s t = ok (some m)) ↔ Transfers (scopedTable sc s) (scopedTable sc t) := by
  constructor
  · rintro ⟨m, hm⟩; exact (positive_queries_transfer_iff ..).2 ⟨_, returned_map_preserves hm⟩
  · intro tr
    have notNone := fun h => ((returned_none_iff_no_transfer sc s t).1 h) tr
    rw [find_analogy_map_exact] at notNone ⊢
    cases e : candidateMaps.find? (fun m => decide (MapRespects sc s t (imageAt m))) with
    | none => exact False.elim (notNone (congrArg ok e))
    | some m => exact ⟨m, rfl⟩

theorem returned_none_iff_diagram_counterexample (sc : AnalogyScope) (s t : AnalogyDescription) :
    find_analogy_map sc s t = ok none ↔
      Matches (diagram (scopedTable sc s)) (scopedTable sc s) ∧
      ¬ Matches (diagram (scopedTable sc s)) (scopedTable sc t) := by
  rw [returned_none_iff_no_transfer, diagram_refutes_iff]

private def exampleSource : AnalogyDescription :=
  ⟨.First, .First, ⟨false, true⟩, ⟨false, false⟩, ⟨true, false⟩⟩

private def exampleSplit : AnalogyDescription :=
  ⟨.First, .First, ⟨true, false⟩, ⟨false, false⟩, ⟨true, false⟩⟩

private def exampleJoined : AnalogyDescription :=
  { exampleSplit with unary := ⟨false, true⟩ }

private def sharedQuery : Query symbolArity 2 AnalogyObject :=
  ⟨fun _ => .First, [unaryAtom .Second, binaryAtom .Second .First], []⟩

/-- Each target fact has a witness, but the two witnesses for the shared
variable are different. Moving the unary fact onto the binary witness restores transfer. -/
theorem shared_witness_control :
    let sc : AnalogyScope := ⟨true, true⟩
    (∃ x, rowAt exampleSplit.unary x = true) ∧
    (∃ x, relatedAt exampleSplit x .First = true) ∧
    Matches sharedQuery (scopedTable sc exampleSource) ∧
    ¬ Matches sharedQuery (scopedTable sc exampleSplit) ∧
    find_analogy_map sc exampleSource exampleSplit = ok none ∧
    find_analogy_map sc exampleSource exampleJoined = ok (some ⟨.First, .Second⟩) := by
  dsimp only
  refine ⟨⟨.First, rfl⟩, ⟨.Second, rfl⟩, ?_, ?_, rfl, rfl⟩
  · refine ⟨id, (fun i => by simp [sharedQuery, scopedTable, namedAt, exampleSource]), ?_, by simp [sharedQuery]⟩
    intro a ha
    simp only [sharedQuery, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (unary_mem ..).2 ⟨rfl, rfl⟩
    · exact (binary_mem ..).2 ⟨rfl, rfl⟩
  · rintro ⟨v, names, facts, _⟩
    have pin : v .First = .First := names 0
    have unary := facts (unaryAtom .Second) (by simp [sharedQuery])
    have binary := facts (binaryAtom .Second .First) (by simp [sharedQuery])
    rw [rename_unary, unary_mem] at unary
    rw [rename_binary, binary_mem, pin] at binary
    cases e : v .Second <;> simp [e, exampleSplit, rowAt, relatedAt] at unary binary

/-- info: 'Ethos.Verification.ScopedAnalogy.matches_name_equality_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms matches_name_equality_iff

/-- info: 'Ethos.Verification.ScopedAnalogy.diagram_matches_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms diagram_matches_iff

/-- info: 'Ethos.Verification.ScopedAnalogy.diagram_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms diagram_self

/-- info: 'Ethos.Verification.ScopedAnalogy.positive_queries_transfer_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms positive_queries_transfer_iff

/-- info: 'Ethos.Verification.ScopedAnalogy.diagram_refutes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms diagram_refutes_iff

/-- info: 'Ethos.Verification.ScopedAnalogy.scoped_preserves_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scoped_preserves_iff

/-- info: 'Ethos.Verification.ScopedAnalogy.analogy_object_eq_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms analogy_object_eq_exact

/-- info: 'Ethos.Verification.ScopedAnalogy.analogy_row_contains_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms analogy_row_contains_exact

/-- info: 'Ethos.Verification.ScopedAnalogy.analogy_related_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms analogy_related_exact

/-- info: 'Ethos.Verification.ScopedAnalogy.analogy_image_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms analogy_image_exact

/-- info: 'Ethos.Verification.ScopedAnalogy.analogy_map_preserves_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms analogy_map_preserves_exact

/-- info: 'Ethos.Verification.ScopedAnalogy.supplied_map_accepted_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms supplied_map_accepted_iff

/-- info: 'Ethos.Verification.ScopedAnalogy.find_analogy_map_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms find_analogy_map_exact

/-- info: 'Ethos.Verification.ScopedAnalogy.returned_some_iff_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms returned_some_iff_first

/-- info: 'Ethos.Verification.ScopedAnalogy.returned_map_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms returned_map_preserves

/-- info: 'Ethos.Verification.ScopedAnalogy.returned_none_iff_no_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms returned_none_iff_no_transfer

/-- info: 'Ethos.Verification.ScopedAnalogy.returned_some_iff_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_some_iff_transfer

/-- info: 'Ethos.Verification.ScopedAnalogy.returned_none_iff_diagram_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms returned_none_iff_diagram_counterexample

/-- info: 'Ethos.Verification.ScopedAnalogy.shared_witness_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shared_witness_control

end Ethos.Verification.ScopedAnalogy
