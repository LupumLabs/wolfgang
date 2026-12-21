import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range

/-!
IX.1 1164b15-21 distinguishes an appraisal before possession from one
afterwards. We supply a model for an unknown acquisition date. Each of n
ordered reports supplies one set of allowed appraisals for each phase.
The pair of appraisals stays fixed. We ask which pairs can fit at some
cut, without comparing their values or making any claim about requital.
-/

set_option autoImplicit false

namespace AppraisalCut

variable {U V : Type*} {n : Nat}

/-- Events numbered strictly below t precede possession. Both end cuts are valid. -/
def AtCut (before : Fin n → Set U) (after : Fin n → Set V) (u : U) (v : V) (t : Nat) : Prop :=
  t ≤ n ∧ (∀ i : Fin n, i.val < t → u ∈ before i) ∧
    (∀ i : Fin n, t ≤ i.val → v ∈ after i)

/-- Each pair may use a different cut of the same report sequence. -/
def Realizable (R : U → Set V) (n : Nat) : Prop :=
  ∃ (before : Fin n → Set U) (after : Fin n → Set V),
    ∀ u v, v ∈ R u ↔ ∃ t, AtCut before after u v t

/-- Last permissible cut for the first appraisal, first for the second. -/
def Thresholds (R : U → Set V) (n : Nat) : Prop :=
  ∃ (a : U → Nat) (b : V → Nat), (∀ u, a u ≤ n) ∧ (∀ v, b v ≤ n) ∧
    ∀ u v, v ∈ R u ↔ b v ≤ a u

/-- Every feasible cut lies between two endpoints obtained separately.
All intermediate cuts work too. -/
theorem interval (before : Fin n → Set U) (after : Fin n → Set V) :
    ∃ (a : U → Nat) (b : V → Nat), (∀ u, a u ≤ n) ∧ (∀ v, b v ≤ n) ∧
      ∀ u v t, AtCut before after u v t ↔ b v ≤ t ∧ t ≤ a u := by
  classical
  let left (u : U) := (Finset.range (n + 1)).filter fun t =>
    ∀ i : Fin n, i.val < t → u ∈ before i
  let right (v : V) := (Finset.range (n + 1)).filter fun t =>
    ∀ i : Fin n, t ≤ i.val → v ∈ after i
  have zero (u : U) : (left u).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun _ h => by omega⟩⟩
  have last (v : V) : (right v).Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun i h => by omega⟩⟩
  let a (u : U) := (left u).max' (zero u)
  let b (v : V) := (right v).min' (last v)
  have ha (u : U) := Finset.mem_filter.mp ((left u).max'_mem (zero u))
  have hb (v : V) := Finset.mem_filter.mp ((right v).min'_mem (last v))
  have bound (u : U) : a u ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (ha u).1)
  refine ⟨a, b, bound, fun v => Nat.le_of_lt_succ (Finset.mem_range.mp (hb v).1), ?_⟩
  intro u v t
  constructor
  · rintro ⟨ht, pre, post⟩
    have h := Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
    exact ⟨(right v).min'_le t (Finset.mem_filter.mpr ⟨h, post⟩),
           (left u).le_max' t (Finset.mem_filter.mpr ⟨h, pre⟩)⟩
  · rintro ⟨lo, hi⟩
    exact ⟨hi.trans (bound u), fun i h => (ha u).2 i (h.trans_le hi),
      fun i h => (hb v).2 i (lo.trans h)⟩

/-- A canonical report sequence realizes the whole interval at once. -/
theorem threshold_interval {a : U → Nat} {b : V → Nat}
    (ha : ∀ u, a u ≤ n) (hb : ∀ v, b v ≤ n) (u : U) (v : V) (t : Nat) :
    AtCut (n := n) (fun i => {w | i.val < a w}) (fun i => {z | b z ≤ i.val}) u v t ↔
      b v ≤ t ∧ t ≤ a u := by
  constructor
  · rintro ⟨ht, pre, post⟩
    constructor
    · by_cases h : t < n
      · exact post ⟨t, h⟩ le_rfl
      · exact (hb v).trans (Nat.le_of_not_gt h)
    · by_contra! h
      exact lt_irrefl (a u) (pre ⟨a u, h.trans_le ht⟩ h)
  · rintro ⟨lo, hi⟩
    exact ⟨hi.trans (ha u), fun _ h => h.trans_le hi, fun _ h => lo.trans h⟩

theorem cut_iff_thresholds (R : U → Set V) (n : Nat) :
    Realizable R n ↔ Thresholds R n := by
  constructor
  · rintro ⟨before, after, spec⟩
    obtain ⟨a, b, ha, hb, cuts⟩ := interval before after
    refine ⟨a, b, ha, hb, fun u v => ?_⟩
    rw [spec]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨lo, hi⟩ := (cuts u v t).mp ht
      exact lo.trans hi
    · exact fun le => ⟨a u, (cuts _ _ _).mpr ⟨le, le_rfl⟩⟩
  · rintro ⟨a, b, ha, hb, spec⟩
    refine ⟨fun i => {u | i.val < a u}, fun i => {v | b v ≤ i.val}, fun u v => ?_⟩
    rw [spec]
    constructor
    · exact fun le => ⟨a u, (threshold_interval ha hb _ _ _).mpr ⟨le, le_rfl⟩⟩
    · rintro ⟨t, ht⟩
      obtain ⟨lo, hi⟩ := (threshold_interval ha hb _ _ _).mp ht
      exact lo.trans hi

def Nested (R : U → Set V) : Prop :=
  ∀ u w, R u ⊆ R w ∨ R w ⊆ R u

def Alternating (R : U → Set V) : Prop :=
  ∃ u w v z, v ∈ R u ∧ z ∈ R w ∧ v ∉ R w ∧ z ∉ R u

theorem nested_iff (R : U → Set V) : Nested R ↔ ¬ Alternating R := by
  constructor
  · rintro h ⟨u, w, v, z, p, q, np, nq⟩
    exact (h u w).elim (fun sub => np (sub p)) (fun sub => nq (sub q))
  · intro h u w
    by_contra! bad
    obtain ⟨v, p, np⟩ := Set.not_subset.mp bad.1
    obtain ⟨z, q, nq⟩ := Set.not_subset.mp bad.2
    exact h ⟨u, w, v, z, p, q, np, nq⟩

/-- Distinct neighborhoods that omit at least one later valuation. -/
def properRows (R : U → Set V) := Set.range R \ {Set.univ}

private theorem necessary {R : U → Set V} (fits : Thresholds R n) :
    Nested R ∧ (properRows R).Finite ∧ (properRows R).ncard ≤ n := by
  obtain ⟨a, b, ha, hb, spec⟩ := fits
  have step (u w : U) (le : a u ≤ a w) : R u ⊆ R w :=
    fun v p => (spec w v).mpr (((spec u v).mp p).trans le)
  let level (i : Fin n) := {v : V | b v ≤ i.val}
  have cover : properRows R ⊆ Set.range level := by
    rintro _ ⟨⟨u, rfl⟩, proper⟩
    have lt : a u < n := by
      by_contra! ge
      apply proper
      exact Set.eq_univ_of_forall (fun v => (spec u v).mpr ((hb v).trans ge))
    exact ⟨⟨a u, lt⟩, Set.ext fun v => (spec u v).symm⟩
  have finite := Set.finite_range level
  refine ⟨fun u w => (le_total (a u) (a w)).imp (step u w) (step w u),
    finite.subset cover, (Set.ncard_le_ncard cover finite).trans ?_⟩
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ : (Set.univ : Set (Fin n)).Finite)).trans
    (by simp)

private theorem sufficient {R : U → Set V} (nested : Nested R)
    (finite : (properRows R).Finite) (size : (properRows R).ncard ≤ n) : Thresholds R n := by
  let lower (u : U) := {s ∈ properRows R | s ⊂ R u}
  let absent (v : V) := {s ∈ properRows R | v ∉ s}
  have bound {s : Set (Set V)} (sub : s ⊆ properRows R) : s.ncard ≤ n :=
    (Set.ncard_le_ncard sub finite).trans size
  refine ⟨fun u => (lower u).ncard, fun v => (absent v).ncard,
    fun _ => bound (fun _ h => h.1), fun _ => bound (fun _ h => h.1), ?_⟩
  intro u v
  constructor
  · intro hit
    apply Set.ncard_le_ncard _ (finite.sep _)
    rintro s ⟨hs, miss⟩
    refine ⟨hs, ?_⟩
    obtain ⟨w, rfl⟩ := hs.1
    have notAbove : ¬ R u ⊆ R w := fun sub => miss (sub hit)
    exact ⟨(nested w u).resolve_right notAbove, notAbove⟩
  · intro le
    by_contra miss
    have sub : lower u ⊆ absent v := fun s h => ⟨h.1, fun hv => miss (h.2.1 hv)⟩
    have strict : lower u ⊂ absent v := by
      apply (Set.ssubset_iff_of_subset sub).mpr
      refine ⟨R u, ⟨⟨⟨u, rfl⟩, ?_⟩, miss⟩, fun h => h.2.2 (Set.Subset.rfl)⟩
      intro eq
      change R u = Set.univ at eq
      exact miss (eq.symm ▸ Set.mem_univ v)
    exact (Set.ncard_lt_ncard strict (finite.sep _)).not_ge le

/-- Exact budget criterion, even for infinite appraisal types or empty domains. -/
theorem realizable_iff (R : U → Set V) (n : Nat) :
    Realizable R n ↔ Nested R ∧ (properRows R).Finite ∧ (properRows R).ncard ≤ n := by
  rw [cut_iff_thresholds]
  exact ⟨necessary, fun h => sufficient h.1 h.2.1 h.2.2⟩

theorem least_events {R : U → Set V} (nested : Nested R) (finite : (properRows R).Finite) :
    IsLeast {n | Realizable R n} (properRows R).ncard :=
  ⟨(realizable_iff _ _).mpr ⟨nested, finite, le_rfl⟩,
    fun _ h => ((realizable_iff _ _).mp h).2.2⟩

theorem finite_iff [Finite U] (R : U → Set V) :
    (∃ n, Realizable R n) ↔ ¬ Alternating R := by
  rw [← nested_iff]
  exact ⟨fun ⟨_, h⟩ => ((realizable_iff _ _).mp h).1,
    fun nested => ⟨_, (least_events nested (Set.finite_range R).sdiff).1⟩⟩

/-- A finite nonempty chain has a largest row. Its omissions occur nowhere. -/
theorem missing_iff [Nonempty U] {R : U → Set V} (nested : Nested R)
    (finite : (Set.range R).Finite) :
    Set.univ ∉ Set.range R ↔ ∃ v, ∀ u, v ∉ R u := by
  constructor
  · intro proper
    obtain ⟨s, ⟨w, rfl⟩, maximal⟩ := finite.exists_maximal (Set.range_nonempty R)
    have miss : ¬ Set.univ ⊆ R w :=
      fun sub => proper ⟨w, Set.Subset.antisymm (Set.subset_univ _) sub⟩
    obtain ⟨v, _, hv⟩ := Set.not_subset.mp miss
    exact ⟨v, fun u hu => hv (((nested u w).elim id (maximal (Set.mem_range_self u))) hu)⟩
  · rintro ⟨v, miss⟩ ⟨u, full⟩
    exact miss u (full.symm ▸ Set.mem_univ v)

open scoped Classical in
theorem finite_cost [Nonempty U] {R : U → Set V} (nested : Nested R)
    (finite : (Set.range R).Finite) :
    (properRows R).ncard = (Set.range R).ncard - 1 + if ∃ v, ∀ u, v ∉ R u then 1 else 0 := by
  rw [← missing_iff nested finite, properRows]
  by_cases full : Set.univ ∈ Set.range R
  · simp only [Set.ncard_sdiff_singleton_of_mem full, full, not_true_eq_false, if_false,
      Nat.add_zero]
  · rw [Set.sdiff_singleton_eq_self full, if_pos full]
    exact (Nat.sub_add_cancel ((Set.ncard_pos finite).mpr (Set.range_nonempty R))).symm

theorem zero_events (R : U → Set V) : Realizable R 0 ↔ ∀ u v, v ∈ R u := by
  rw [cut_iff_thresholds]
  constructor
  · rintro ⟨a, b, _, hb, spec⟩ u v
    exact (spec u v).mpr ((hb v).trans (Nat.zero_le _))
  · intro full
    exact ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl,
      fun u v => iff_of_true (full u v) le_rfl⟩

theorem all_empty [Nonempty U] [Nonempty V] (n : Nat) :
    Realizable (fun _ : U => (∅ : Set V)) n ↔ 1 ≤ n := by
  rw [cut_iff_thresholds]
  constructor
  · rintro ⟨a, b, _, hb, spec⟩
    obtain ⟨u⟩ := ‹Nonempty U›
    obtain ⟨v⟩ := ‹Nonempty V›
    have bad : ¬ b v ≤ a u := fun le => (spec u v).mpr le
    exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) ((Nat.lt_of_not_ge bad).trans_le (hb v))
  · intro pos
    exact ⟨fun _ => 0, fun _ => 1, fun _ => Nat.zero_le _, fun _ => pos, fun _ _ => by simp⟩

def transpose (R : U → Set V) (v : V) := {u | v ∈ R u}

private theorem reverse_thresholds {R : U → Set V} (h : Thresholds R n) :
    Thresholds (transpose R) n := by
  obtain ⟨a, b, ha, hb, spec⟩ := h
  refine ⟨fun v => n - b v, fun u => n - a u, fun _ => Nat.sub_le _ _, fun _ => Nat.sub_le _ _,
    fun v u => ?_⟩
  change v ∈ R u ↔ n - a u ≤ n - b v
  rw [spec]
  have left := ha u
  have right := hb v
  omega

/-- Swapping the two phases and reversing time preserves the event budget. -/
theorem reverse_iff (R : U → Set V) (n : Nat) :
    Realizable R n ↔ Realizable (transpose R) n := by
  rw [cut_iff_thresholds, cut_iff_thresholds]
  exact ⟨reverse_thresholds, fun h => reverse_thresholds h⟩

theorem dual_cost {R : U → Set V} (nested : Nested R) (finite : (properRows R).Finite) :
    (properRows (transpose R)).Finite ∧ (properRows (transpose R)).ncard = (properRows R).ncard := by
  obtain ⟨chain, fin, le⟩ := (realizable_iff _ _).mp
    ((reverse_iff _ _).mp (least_events nested finite).1)
  exact ⟨fin, le.antisymm ((least_events nested finite).2
    ((reverse_iff _ _).mpr (least_events chain fin).1))⟩

private theorem band {S : Set (Set V)} (b : V → Nat) (lo width : Nat)
    (cover : ∀ s ∈ S, ∃ i, lo ≤ i ∧ i < lo + width ∧ {v | b v ≤ i} = s) :
    S.ncard ≤ width := by
  let level (i : Fin width) := {v | b v ≤ lo + i.val}
  have sub : S ⊆ Set.range level := by
    intro s hs
    obtain ⟨i, left, right, rfl⟩ := cover s hs
    refine ⟨⟨i - lo, by omega⟩, ?_⟩
    simp only [level, Nat.add_sub_cancel' left]
  apply (Set.ncard_le_ncard sub (Set.finite_range level)).trans
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ : (Set.univ : Set (Fin width)).Finite)).trans
    (by simp)

/-- At minimum length each side of a cut must fill all its available levels. -/
private theorem forced {S : Set (Set V)} (finite : S.Finite) (size : S.ncard = n)
    (b : V → Nat) (P : Set V → Prop) (c : Nat) (bound : c ≤ n)
    (levels : ∀ s ∈ S, ∃ i < n, {v | b v ≤ i} = s ∧ (P s ↔ i < c)) :
    {s ∈ S | P s}.ncard = c := by
  let part := {s ∈ S | P s}
  have earlier : part.ncard ≤ c := by
    apply band b 0
    rintro s ⟨hs, yes⟩
    obtain ⟨i, _, rep, side⟩ := levels s hs
    exact ⟨i, Nat.zero_le _, by simpa only [Nat.zero_add] using side.mp yes, rep⟩
  have later : (S \ part).ncard ≤ n - c := by
    apply band b c
    rintro s ⟨hs, no⟩
    obtain ⟨i, hi, rep, side⟩ := levels s hs
    have left : c ≤ i := Nat.le_of_not_gt fun h => no ⟨hs, side.mpr h⟩
    exact ⟨i, left, by omega, rep⟩
  have total := Set.ncard_sdiff_add_ncard_of_subset
    (show part ⊆ S from fun _ h => h.1) finite
  change part.ncard = c
  omega

/-- Even if the event tests are lost, a shortest record fixes every feasible cut. -/
theorem minimum_interval {R : U → Set V} {before : Fin n → Set U} {after : Fin n → Set V}
    (spec : ∀ u v, v ∈ R u ↔ ∃ t, AtCut before after u v t)
    (size : (properRows R).ncard = n) (u : U) (v : V) (t : Nat) :
    AtCut before after u v t ↔
      {s ∈ properRows R | v ∉ s}.ncard ≤ t ∧ t ≤ {s ∈ properRows R | s ⊂ R u}.ncard := by
  obtain ⟨a, b, ha, hb, cuts⟩ := interval before after
  have finite := ((realizable_iff R n).mp ⟨before, after, spec⟩).2.1
  have row (w : U) : {z | b z ≤ a w} = R w := by
    apply Set.ext
    intro z
    rw [spec]
    constructor
    · exact fun h => ⟨a w, (cuts _ _ _).mpr ⟨h, le_rfl⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨lo, up⟩ := (cuts _ _ _).mp hi
      exact lo.trans up
  have lt (w : U) (proper : R w ≠ Set.univ) : a w < n := by
    by_contra! ge
    apply proper
    rw [← row]
    exact Set.eq_univ_of_forall fun z => (hb z).trans ge
  have mono (w y : U) (le : a w ≤ a y) : R w ⊆ R y := by
    rw [← row, ← row]
    exact fun _ h => Nat.le_trans h le
  have lo := forced finite size b (fun s => v ∉ s) (b v) (hb v) (by
    rintro _ ⟨⟨w, rfl⟩, proper⟩
    refine ⟨a w, lt w proper, row w, ?_⟩
    rw [← row]
    exact Nat.not_le)
  have hi := forced finite size b (fun s => s ⊂ R u) (a u) (ha u) (by
    rintro _ ⟨⟨w, rfl⟩, proper⟩
    by_cases eq : R w = R u
    · rw [eq] at proper ⊢
      exact ⟨a u, lt u proper, row u, by simp [Set.ssubset_def]⟩
    refine ⟨a w, lt w proper, row w, ?_⟩
    exact ⟨fun h => Nat.lt_of_not_ge fun le => h.2 (mono u w le),
      fun h => Set.ssubset_iff_subset_ne.mpr ⟨mono w u h.le, eq⟩⟩)
  rw [cuts, lo, hi]

/-- info: 'AppraisalCut.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interval

/-- info: 'AppraisalCut.threshold_interval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms threshold_interval

/-- info: 'AppraisalCut.cut_iff_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_iff_thresholds

/-- info: 'AppraisalCut.nested_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nested_iff

/-- info: 'AppraisalCut.realizable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realizable_iff

/-- info: 'AppraisalCut.least_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms least_events

/-- info: 'AppraisalCut.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_iff

/-- info: 'AppraisalCut.missing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms missing_iff

/-- info: 'AppraisalCut.finite_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_cost

/-- info: 'AppraisalCut.zero_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_events

/-- info: 'AppraisalCut.all_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_empty

/-- info: 'AppraisalCut.reverse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reverse_iff

/-- info: 'AppraisalCut.dual_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dual_cost

/-- info: 'AppraisalCut.minimum_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimum_interval

end AppraisalCut
