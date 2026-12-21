import Readings.Funs

/-!
# Attainable overlap in a finite population

Using finite counts for “for the most part” (Α.3 1094b19-22) is a
modelling assumption. All counts refer to the same population. Individuals
are positions in two lists, one for B and one for its complement. Each
position records its A and C memberships. The construction requires no
assumptions about sampling or independence.
-/

namespace Ethos.Verification.CohortOverlap

/-- Six counts retained after the three memberships in each case are erased. -/
structure Margins where
  population : Nat
  a : Nat
  b : Nat
  c : Nat
  ab : Nat
  bc : Nat
  deriving DecidableEq

def Feasible (m : Margins) : Prop :=
  m.b ≤ m.population ∧ m.ab ≤ m.a ∧ m.bc ≤ m.c ∧ m.ab ≤ m.b ∧ m.bc ≤ m.b ∧
  m.a - m.ab ≤ m.population - m.b ∧ m.c - m.bc ≤ m.population - m.b

/-- Natural subtraction gives zero whenever the two sets can be disjoint. -/
def lower (m : Margins) : Nat :=
  (m.ab + m.bc - m.b) + ((m.a - m.ab) + (m.c - m.bc) - (m.population - m.b))

def upper (m : Margins) : Nat :=
  min m.ab m.bc + min (m.a - m.ab) (m.c - m.bc)

inductive Membership
  | neither | onlyA | onlyC | both
  deriving DecidableEq

/-- One list position is one individual. Indices in the two lists are disjoint. -/
structure Population where
  inside : List Membership
  outside : List Membership

private def countA (xs : List Membership) : Nat := xs.count .onlyA + xs.count .both
private def countC (xs : List Membership) : Nat := xs.count .onlyC + xs.count .both

def Population.margins (p : Population) : Margins :=
  ⟨p.inside.length + p.outside.length, countA p.inside + countA p.outside,
    p.inside.length, countC p.inside + countC p.outside, countA p.inside, countC p.inside⟩

def Population.overlap (p : Population) : Nat := p.inside.count .both + p.outside.count .both

private theorem count_total (xs : List Membership) :
    xs.count .neither + xs.count .onlyA + xs.count .onlyC + xs.count .both = xs.length := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    cases h <;> simp <;> omega

private theorem region_bounds (xs : List Membership) :
    countA xs ≤ xs.length ∧ countC xs ≤ xs.length ∧
    countA xs + countC xs - xs.length ≤ xs.count .both ∧
    xs.count .both ≤ min (countA xs) (countC xs) := by
  have := count_total xs
  unfold countA countC
  omega

theorem population_bounds (p : Population) :
    Feasible p.margins ∧ lower p.margins ≤ p.overlap ∧ p.overlap ≤ upper p.margins := by
  obtain ⟨ain, cin, lin, hin⟩ := region_bounds p.inside
  obtain ⟨aout, cout, lout, hout⟩ := region_bounds p.outside
  simp only [Feasible, Population.margins, Population.overlap, lower, upper,
    Nat.add_sub_cancel_left]
  omega

private def regionRows (n a c t : Nat) : List Membership :=
  List.replicate t .both ++ List.replicate (a - t) .onlyA ++ List.replicate (c - t) .onlyC ++
    List.replicate (n - (t + (a - t) + (c - t))) .neither

private theorem regionRows_counts (n a c t : Nat)
    (lo : a + c - n ≤ t) (hi : t ≤ min a c) :
    (regionRows n a c t).length = n ∧ countA (regionRows n a c t) = a ∧
    countC (regionRows n a c t) = c ∧ (regionRows n a c t).count .both = t := by
  simp [regionRows, countA, countC, List.count_replicate]
  omega

private theorem split_interval (l₁ u₁ l₂ u₂ k : Nat) (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂)
    (lo : l₁ + l₂ ≤ k) (hi : k ≤ u₁ + u₂) :
    ∃ x y, l₁ ≤ x ∧ x ≤ u₁ ∧ l₂ ≤ y ∧ y ≤ u₂ ∧ x + y = k := by
  refine ⟨max l₁ (k - u₂), k - max l₁ (k - u₂), ?_⟩
  omega

theorem interval_realized (m : Margins) (k : Nat) (f : Feasible m)
    (lo : lower m ≤ k) (hi : k ≤ upper m) :
    ∃ p : Population, p.margins = m ∧ p.overlap = k := by
  rcases m with ⟨n, a, b, c, u, v⟩
  simp only [Feasible, lower, upper] at f lo hi
  obtain ⟨hb, hua, hvc, hub, hvb, hao, hco⟩ := f
  obtain ⟨i, o, il, iu, ol, ou, hk⟩ := split_interval
    (u + v - b) (min u v) ((a - u) + (c - v) - (n - b)) (min (a - u) (c - v)) k
    (by omega) (by omega) lo hi
  refine ⟨⟨regionRows b u v i, regionRows (n - b) (a - u) (c - v) o⟩, ?_⟩
  obtain ⟨lin, ain, cin, kin⟩ := regionRows_counts b u v i il iu
  obtain ⟨lout, aout, cout, kout⟩ := regionRows_counts (n - b) (a - u) (c - v) o ol ou
  simp only [Population.margins, Population.overlap, lin, ain, cin, kin, lout, aout, cout,
    kout, Margins.mk.injEq]
  simp [hk, Nat.add_sub_of_le hb, Nat.add_sub_of_le hua, Nat.add_sub_of_le hvc]

/-- The attainable integers, including every interior point and the empty population. -/
theorem attainable_iff (m : Margins) (k : Nat) :
    (∃ p : Population, p.margins = m ∧ p.overlap = k) ↔
      Feasible m ∧ lower m ≤ k ∧ k ≤ upper m := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    exact population_bounds p
  · rintro ⟨f, lo, hi⟩
    exact interval_realized m k f lo hi

theorem feasible_iff (m : Margins) : Feasible m ↔ ∃ p : Population, p.margins = m := by
  constructor
  · intro h
    have bounds : lower m ≤ upper m := by
      rcases h with ⟨_, _, _, _, _, _, _⟩
      unfold lower upper
      omega
    obtain ⟨p, hp, _⟩ := interval_realized m (lower m) h (Nat.le_refl _) bounds
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    exact (population_bounds p).1

/-! ## The extracted fixed-width implementation -/

open Aeneas Aeneas.Std Result readings

def naturalMargins (q : MarginalCounts) : Margins :=
  ⟨q.population.val, q.a.val, q.b.val, q.c.val, q.ab.val, q.bc.val⟩

private theorem scalar_gt (a b : U32) : a > b ↔ b.val < a.val := by
  simp [GT.gt, UScalar.lt_equiv]

private theorem scalar_lt (a b : U32) : a < b ↔ a.val < b.val := UScalar.lt_equiv a b

private theorem checked_sub (a b : U32) (h : b.val ≤ a.val) :
    ∃ z : U32, a - b = ok z ∧ z.val = a.val - b.val := by
  have d := UScalar.sub_equiv a b
  split at d <;> simp_all
  omega

private theorem checked_add (a b : U32) (h : a.val + b.val < 2 ^ 32) :
    ∃ z : U32, a + b = ok z ∧ z.val = a.val + b.val := by
  have d := UScalar.add_equiv a b
  split at d <;> simp_all

theorem cohort_overlap_valid (n a c : U32) (ha : a.val ≤ n.val) (hc : c.val ≤ n.val) :
    ∃ i : OverlapInterval, cohort_overlap n a c = ok (some i) ∧
      i.lower.val = a.val + c.val - n.val ∧ i.upper.val = min a.val c.val := by
  obtain ⟨outside, hsub, hval⟩ := checked_sub n c hc
  have hl : ∃ l : U32, (if a > outside then a - outside else ok 0#u32) = ok l ∧
      l.val = a.val + c.val - n.val := by
    by_cases h : a > outside
    · have lt := (scalar_gt ..).1 h
      obtain ⟨l, hs, hv⟩ := checked_sub a outside (by omega)
      exact ⟨l, by simp [h, hs], by omega⟩
    · refine ⟨0#u32, by simp [h], ?_⟩
      have le : a.val ≤ outside.val := by simpa only [scalar_gt, Nat.not_lt] using h
      change 0 = a.val + c.val - n.val
      omega
  obtain ⟨l, hl, lv⟩ := hl
  have an : ¬ a > n := (scalar_gt ..).not.mpr (Nat.not_lt_of_ge ha)
  have cn : ¬ c > n := (scalar_gt ..).not.mpr (Nat.not_lt_of_ge hc)
  simp only [cohort_overlap, an, cn, if_false, hsub, bind_tc_ok, hl]
  by_cases h : a < c
  · exact ⟨⟨l, a⟩, by simp [h], lv, (Nat.min_eq_left ((scalar_lt ..).1 h).le).symm⟩
  · have ca : c.val ≤ a.val := by simpa only [scalar_lt, Nat.not_lt] using h
    exact ⟨⟨l, c⟩, by simp [h], lv, (Nat.min_eq_right ca).symm⟩

theorem cohort_overlap_invalid (n a c : U32) (bad : ¬ (a.val ≤ n.val ∧ c.val ≤ n.val)) :
    cohort_overlap n a c = ok none := by
  by_cases ha : n.val < a.val
  · simp [cohort_overlap, ha]
  · have hc : n.val < c.val := by omega
    simp [cohort_overlap, ha, hc]

private def Answer (m : Margins) (r : Result (Option OverlapInterval)) : Prop :=
  (¬ Feasible m → r = ok none) ∧
  (Feasible m → ∃ i, r = ok (some i) ∧ i.lower.val = lower m ∧ i.upper.val = upper m)

private theorem answer_none (m : Margins) (h : ¬ Feasible m) : Answer m (ok none) :=
  ⟨fun _ => rfl, fun hf => False.elim (h hf)⟩

private theorem answer_some (m : Margins) (i : OverlapInterval) (f : Feasible m)
    (lo : i.lower.val = lower m) (hi : i.upper.val = upper m) : Answer m (ok (some i)) :=
  ⟨fun hn => False.elim (hn f), fun _ => ⟨i, rfl, lo, hi⟩⟩

private theorem extracted_answer (q : MarginalCounts) :
    Answer (naturalMargins q) (attainable_overlap q) := by
  unfold attainable_overlap
  simp only [scalar_gt]
  split
  · apply answer_none; dsimp only [Feasible, naturalMargins]; omega
  split
  · apply answer_none; dsimp only [Feasible, naturalMargins]; omega
  split
  · apply answer_none; dsimp only [Feasible, naturalMargins]; omega
  obtain ⟨n, hn, nv⟩ := checked_sub q.population q.b (by omega)
  obtain ⟨a, ha, av⟩ := checked_sub q.a q.ab (by omega)
  obtain ⟨c, hc, cv⟩ := checked_sub q.c q.bc (by omega)
  simp only [hn, ha, hc, bind_tc_ok]
  by_cases inside : q.ab.val ≤ q.b.val ∧ q.bc.val ≤ q.b.val
  · obtain ⟨i, hit, il, iu⟩ := cohort_overlap_valid q.b q.ab q.bc inside.1 inside.2
    simp only [hit, bind_tc_ok]
    by_cases outside : a.val ≤ n.val ∧ c.val ≤ n.val
    · obtain ⟨o, hot, ol, ou⟩ := cohort_overlap_valid n a c outside.1 outside.2
      simp only [hot, bind_tc_ok]
      -- The regions partition the population, so adding either pair of
      -- endpoints stays in U32 even at the maximum population size.
      have bound : q.population.val < 2 ^ 32 := q.population.hBounds
      have ilb : i.lower.val ≤ q.b.val := by omega
      have iub : i.upper.val ≤ q.b.val := by omega
      have olb : o.lower.val ≤ n.val := by omega
      have oub : o.upper.val ≤ n.val := by omega
      obtain ⟨l, hl, lv⟩ := checked_add i.lower o.lower (by omega)
      obtain ⟨u, hu, uv⟩ := checked_add i.upper o.upper (by omega)
      simp only [hl, hu, bind_tc_ok]
      apply answer_some
      · dsimp only [Feasible, naturalMargins]; omega
      · simp only [lower, naturalMargins, lv, il, ol, nv, av, cv]
      · simp only [upper, naturalMargins, uv, iu, ou, av, cv]
    · simp only [cohort_overlap_invalid n a c outside, bind_tc_ok]
      apply answer_none; dsimp only [Feasible, naturalMargins]; omega
  · simp only [cohort_overlap_invalid q.b q.ab q.bc inside, bind_tc_ok]
    apply answer_none; dsimp only [Feasible, naturalMargins]; omega

theorem attainable_overlap_valid (q : MarginalCounts) (h : Feasible (naturalMargins q)) :
    ∃ i : OverlapInterval, attainable_overlap q = ok (some i) ∧
      i.lower.val = lower (naturalMargins q) ∧ i.upper.val = upper (naturalMargins q) :=
  (extracted_answer q).2 h

theorem attainable_overlap_none_iff (q : MarginalCounts) :
    attainable_overlap q = ok none ↔ ¬ Feasible (naturalMargins q) := by
  constructor
  · intro hn hf
    obtain ⟨i, hi, _, _⟩ := attainable_overlap_valid q hf
    rw [hn] at hi
    cases hi
  · exact (extracted_answer q).1

theorem returned_none_iff_no_population (q : MarginalCounts) :
    attainable_overlap q = ok none ↔ ¬ ∃ p : Population, p.margins = naturalMargins q :=
  (attainable_overlap_none_iff q).trans (feasible_iff (naturalMargins q)).not

theorem empty_population_result :
    attainable_overlap ⟨0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32⟩ =
      ok (some ⟨0#u32, 0#u32⟩) := by rfl

/-- Membership in the actual Rust result is equivalent to existence of a
population with the supplied six counts and exactly k common A/C members. -/
theorem returned_membership_iff (q : MarginalCounts) (k : Nat) :
    (∃ i : OverlapInterval, attainable_overlap q = ok (some i) ∧
      i.lower.val ≤ k ∧ k ≤ i.upper.val) ↔
    ∃ p : Population, p.margins = naturalMargins q ∧ p.overlap = k := by
  rw [attainable_iff]
  constructor
  · rintro ⟨i, hi, il, iu⟩
    by_cases h : Feasible (naturalMargins q)
    · obtain ⟨j, hj, jl, ju⟩ := attainable_overlap_valid q h
      rw [hi] at hj
      cases hj
      exact ⟨h, jl ▸ il, ju ▸ iu⟩
    · rw [(attainable_overlap_none_iff q).2 h] at hi
      cases hi
  · rintro ⟨hf, hl, hu⟩
    obtain ⟨i, hi, il, iu⟩ := attainable_overlap_valid q hf
    exact ⟨i, hi, il ▸ hl, iu ▸ hu⟩

/-- info: 'Ethos.Verification.CohortOverlap.population_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms population_bounds

/-- info: 'Ethos.Verification.CohortOverlap.interval_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interval_realized

/-- info: 'Ethos.Verification.CohortOverlap.attainable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms attainable_iff

/-- info: 'Ethos.Verification.CohortOverlap.feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feasible_iff

/-- info: 'Ethos.Verification.CohortOverlap.cohort_overlap_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cohort_overlap_valid

/-- info: 'Ethos.Verification.CohortOverlap.cohort_overlap_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cohort_overlap_invalid

/-- info: 'Ethos.Verification.CohortOverlap.attainable_overlap_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms attainable_overlap_valid

/-- info: 'Ethos.Verification.CohortOverlap.attainable_overlap_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms attainable_overlap_none_iff

/-- info: 'Ethos.Verification.CohortOverlap.returned_none_iff_no_population' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms returned_none_iff_no_population

/-- info: 'Ethos.Verification.CohortOverlap.empty_population_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_population_result

/-- info: 'Ethos.Verification.CohortOverlap.returned_membership_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_membership_iff

end Ethos.Verification.CohortOverlap
