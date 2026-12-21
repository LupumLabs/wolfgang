import Ethos.Verification.PartialCut

/-!
What a missing cell can say under a report budget. The earliest level of a
vertex is the longest incoming weight L. Its latest is the budget less the
longest outgoing weight D. Joint requests must also respect the walks between
their endpoints. All conclusions concern supplied compatibility sets.
-/

set_option autoImplicit false

namespace AppraisalCut

variable {U V : Type*} {yes no : U → Set V} {n : Nat} {level L D : U ⊕ V → Nat}

theorem Fits.range (fit : Fits yes no n level) (h : Heights yes no L D) (x : U ⊕ V) :
    L x ≤ level x ∧ level x ≤ n - D x := by
  obtain ⟨y, p⟩ := (h.outgoing x).1
  exact ⟨fit.trace (h.incoming x).1, Nat.le_sub_of_add_le ((fit.walk p).trans (fit.bound y))⟩

/-- Simultaneously impose lower and upper bounds, allowing repetitions and
infinite families. Each lower bound travels along every walk from its vertex. -/
theorem simultaneous_bounds (h : Heights yes no L D) (budget : ∀ x, L x ≤ n)
    {ι κ : Type*} (x : ι → U ⊕ V) (lo : ι → Nat) (y : κ → U ⊕ V) (hi : κ → Nat) :
    (∃ level, Fits yes no n level ∧ (∀ i, lo i ≤ level (x i)) ∧ ∀ j, level (y j) ≤ hi j) ↔
      (∀ i, lo i ≤ n - D (x i)) ∧ (∀ j, L (y j) ≤ hi j) ∧
      ∀ i j k, Walk yes no (x i) (y j) k → lo i + k ≤ hi j := by
  constructor
  · rintro ⟨_, fit, lower, upper⟩
    exact ⟨fun i => (lower i).trans (fit.range h _).2,
      fun j => (fit.range h _).1.trans (upper j),
      fun i j _ p => (Nat.add_le_add_right (lower i) _).trans ((fit.walk p).trans (upper j))⟩
  rintro ⟨space, early, across⟩
  classical
  let forced (z : U ⊕ V) (w : Nat) := Trace yes no z w ∨ ∃ i k, Walk yes no (x i) z k ∧ w = lo i + k
  let level (z) := Nat.findGreatest (forced z) n
  have occurs (z) : forced z (level z) :=
    Nat.findGreatest_spec (Nat.zero_le _) (Or.inl (.start z))
  have greatest (z w) (hw : forced z w) : w ≤ level z := by
    refine Nat.le_findGreatest ?_ hw
    rcases hw with p | ⟨i, k, p, rfl⟩
    · exact ((h.incoming z).2 p).trans (budget z)
    · have le : k ≤ D (x i) := (h.outgoing _).2 ⟨z, p⟩
      have := h.bound budget (x i)
      specialize space i
      omega
  refine ⟨level, ⟨fun _ => Nat.findGreatest_le _, ?_, ?_⟩,
    fun i => greatest _ _ (.inr ⟨i, 0, .start, rfl⟩), ?_⟩
  · intro u v edge
    apply greatest
    rcases occurs (.inr v) with p | ⟨i, k, p, eq⟩
    · exact .inl (.required edge p)
    · exact .inr ⟨i, k, .required edge p, eq⟩
  · intro u v edge
    apply Nat.lt_of_succ_le
    apply greatest
    rcases occurs (.inl u) with p | ⟨i, k, p, eq⟩
    · exact .inl (.forbidden edge p)
    · exact .inr ⟨i, k + 1, .forbidden edge p, congrArg Nat.succ eq⟩
  · intro j
    rcases occurs (y j) with p | ⟨i, k, p, eq⟩
    · exact ((h.incoming _).2 p).trans (early j)
    · exact eq.trans_le (across i j k p)

/-- Without a walk from x to y their opposite extremes coexist. -/
theorem opposite_extremes (h : Heights yes no L D) (budget : ∀ x, L x ≤ n)
    {x y : U ⊕ V} (apart : ¬ ∃ k, Walk yes no x y k) :
    ∃ level, Fits yes no n level ∧ level x = n - D x ∧ level y = L y := by
  obtain ⟨level, fit, lo, hi⟩ := (simultaneous_bounds h budget (fun _ : Unit => x)
    (fun _ => n - D x) (fun _ : Unit => y) (fun _ => L y)).mpr
      ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ k p => (apart ⟨k, p⟩).elim⟩
  exact ⟨level, fit, (fit.range h x).2.antisymm (lo ()), (hi ()).antisymm (fit.range h y).1⟩

private theorem no_return (fit : Fits yes no n level) {u : U} {v : V}
    (ok : level (.inr v) ≤ level (.inl u)) :
    ¬ ∃ k, Walk yes no (.inl u) (.inr v) k := by
  rintro ⟨_, p⟩
  cases p with
  | forbidden edge tail =>
    exact (fit.forbidden edge).not_ge (ok.trans ((Nat.le_add_right _ _).trans (fit.walk tail)))

/-- Reachability can forbid a pair outright. The remaining obstruction is budget. -/
theorem accepts_iff (h : Heights yes no L D) (budget : ∀ x, L x ≤ n) (u : U) (v : V) :
    (∃ R, Completion yes no R n ∧ v ∈ R u) ↔
      (¬ ∃ k, Walk yes no (.inl u) (.inr v) k) ∧ L (.inr v) ≤ n - D (.inl u) := by
  constructor
  · rintro ⟨R, model, hit⟩
    obtain ⟨_, fit, pairs⟩ := (completion_levels_iff _ _ _ _).mp model
    have le := (pairs u v).mp hit
    exact ⟨no_return fit le, (fit.range h _).1.trans (le.trans (fit.range h _).2)⟩
  · rintro ⟨apart, le⟩
    obtain ⟨level, fit, top, bottom⟩ := opposite_extremes h budget apart
    refine ⟨fun w => {z | level (.inr z) ≤ level (.inl w)},
      (completion_levels_iff _ _ _ _).mpr ⟨level, fit, fun _ _ => Iff.rfl⟩, ?_⟩
    exact bottom.trans_le (le.trans top.ge)

/-- Rejecting a pair requires one strict step in the opposite direction. -/
theorem rejects_iff (h : Heights yes no L D) (budget : ∀ x, L x ≤ n) (u : U) (v : V) :
    (∃ R, Completion yes no R n ∧ v ∉ R u) ↔
      (¬ ∃ k, Walk yes no (.inr v) (.inl u) k) ∧ L (.inl u) < n - D (.inr v) := by
  constructor
  · rintro ⟨R, model, miss⟩
    obtain ⟨_, fit, pairs⟩ := (completion_levels_iff _ _ _ _).mp model
    have lt := Nat.lt_of_not_ge (mt (pairs u v).mpr miss)
    refine ⟨?_, (fit.range h _).1.trans_lt (lt.trans_le (fit.range h _).2)⟩
    rintro ⟨k, p⟩
    exact lt.not_ge ((Nat.le_add_right _ k).trans (fit.walk p))
  · rintro ⟨apart, lt⟩
    obtain ⟨level, fit, top, bottom⟩ := opposite_extremes h budget apart
    refine ⟨fun w => {z | level (.inr z) ≤ level (.inl w)},
      (completion_levels_iff _ _ _ _).mpr ⟨level, fit, fun _ _ => Iff.rfl⟩, ?_⟩
    exact (bottom.trans_lt (lt.trans_le top.ge)).not_ge

/-- The reports must admit each required pair at some cut, and exclude
each forbidden pair at every cut. -/
def Explains (yes no : U → Set V) (before : Fin n → Set U) (after : Fin n → Set V) : Prop :=
  (∀ u v, v ∈ yes u → ∃ t, AtCut before after u v t) ∧
    ∀ u v, v ∈ no u → ∀ t, ¬ AtCut before after u v t

/-- The thresholds retain every cut of every pair. -/
theorem levels_of_reports {before : Fin n → Set U} {after : Fin n → Set V}
    (model : Explains yes no before after) :
    ∃ level, Fits yes no n level ∧ ∀ u v t, AtCut before after u v t ↔
      level (.inr v) ≤ t ∧ t ≤ level (.inl u) := by
  obtain ⟨a, b, ha, hb, cuts⟩ := interval before after
  refine ⟨Sum.elim a b, ⟨Sum.rec ha hb, ?_, ?_⟩, cuts⟩
  · intro u v hit
    obtain ⟨t, ok⟩ := model.1 u v hit
    obtain ⟨lo, hi⟩ := (cuts u v t).mp ok
    exact lo.trans hi
  · intro u v miss
    exact Nat.lt_of_not_ge fun le => model.2 u v miss (a u) ((cuts _ _ _).mpr ⟨le, le_rfl⟩)

/-- Every assignment satisfying the evidence gives actual reports. -/
theorem reports_of_levels (fit : Fits yes no n level) :
    ∃ (before : Fin n → Set U) (after : Fin n → Set V), Explains yes no before after ∧
      ∀ u v t, AtCut before after u v t ↔ level (.inr v) ≤ t ∧ t ≤ level (.inl u) := by
  have cuts := threshold_interval (fun u => fit.bound (.inl u)) (fun v => fit.bound (.inr v))
  refine ⟨_, _, ⟨?_, ?_⟩, cuts⟩
  · exact fun u v hit => ⟨_, (cuts u v _).mpr ⟨fit.required hit, le_rfl⟩⟩
  · intro u v miss t ok
    obtain ⟨lo, hi⟩ := (cuts u v t).mp ok
    exact (fit.forbidden miss).not_ge (lo.trans hi)

/-- A single history realizes the whole range of possible dates for this pair.
The choice of history may depend on the pair. -/
theorem widest_interval (h : Heights yes no L D) (budget : ∀ x, L x ≤ n) (u : U) (v : V) :
    ∃ (before : Fin n → Set U) (after : Fin n → Set V), Explains yes no before after ∧
      ∀ t, AtCut before after u v t ↔
        (¬ ∃ k, Walk yes no (.inl u) (.inr v) k) ∧ L (.inr v) ≤ t ∧ t ≤ n - D (.inl u) := by
  by_cases apart : ¬ ∃ k, Walk yes no (.inl u) (.inr v) k
  · obtain ⟨_, fit, top, bottom⟩ := opposite_extremes h budget apart
    obtain ⟨before, after, model, cuts⟩ := reports_of_levels fit
    exact ⟨before, after, model, fun t => by rw [cuts, top, bottom, and_iff_right apart]⟩
  · have fit := h.fits budget
    obtain ⟨before, after, model, cuts⟩ := reports_of_levels fit
    refine ⟨before, after, model, fun t => ⟨?_, fun p => (apart p.1).elim⟩⟩
    intro ok
    obtain ⟨lo, hi⟩ := (cuts u v t).mp ok
    exact (apart (no_return fit (lo.trans hi))).elim

theorem date_iff (h : Heights yes no L D) (budget : ∀ x, L x ≤ n) (u : U) (v : V) (t : Nat) :
    (∃ (before : Fin n → Set U) (after : Fin n → Set V),
      Explains yes no before after ∧ AtCut before after u v t) ↔
      (¬ ∃ k, Walk yes no (.inl u) (.inr v) k) ∧ L (.inr v) ≤ t ∧ t ≤ n - D (.inl u) := by
  constructor
  · rintro ⟨_, _, model, ok⟩
    obtain ⟨_, fit, cuts⟩ := levels_of_reports model
    obtain ⟨lo, hi⟩ := (cuts u v t).mp ok
    exact ⟨no_return fit (lo.trans hi), (fit.range h _).1.trans lo, hi.trans (fit.range h _).2⟩
  · obtain ⟨before, after, model, cuts⟩ := widest_interval h budget u v
    exact fun p => ⟨before, after, model, (cuts t).mpr p⟩

/-- A date survives all histories exactly when even the latest lower endpoint
and the earliest upper endpoint leave it available. -/
theorem forced_date_iff (h : Heights yes no L D) (budget : ∀ x, L x ≤ n)
    (u : U) (v : V) (t : Nat) :
    (∀ (before : Fin n → Set U) (after : Fin n → Set V),
      Explains yes no before after → AtCut before after u v t) ↔
      n - D (.inr v) ≤ t ∧ t ≤ L (.inl u) := by
  constructor
  · intro all
    obtain ⟨_, fit, latest, _⟩ := (simultaneous_bounds h budget id (fun x => n - D x)
      (Empty.elim : Empty → U ⊕ V) Empty.elim).mpr
        ⟨fun _ => le_rfl, fun j => j.elim, fun _ j => j.elim⟩
    obtain ⟨b, a, model, cuts⟩ := reports_of_levels fit
    obtain ⟨b', a', model', cuts'⟩ := reports_of_levels (h.fits budget)
    exact ⟨(latest _).trans ((cuts u v t).mp (all b a model)).1,
      ((cuts' u v t).mp (all b' a' model')).2⟩
  · rintro ⟨lo, hi⟩ _ _ model
    obtain ⟨_, fit, cuts⟩ := levels_of_reports model
    exact (cuts u v t).mpr ⟨(fit.range h _).2.trans lo, hi.trans (fit.range h _).1⟩

variable {ι : Type*}

/-- A request gives a pair and an exact cut. Requests need not be distinct. -/
theorem dates_iff (h : Heights yes no L D) (budget : ∀ x, L x ≤ n)
    (u : ι → U) (v : ι → V) (t : ι → Nat) :
    (∃ (before : Fin n → Set U) (after : Fin n → Set V), Explains yes no before after ∧
      ∀ i, AtCut before after (u i) (v i) (t i)) ↔
      (∀ i, t i ≤ n - D (.inl (u i))) ∧ (∀ j, L (.inr (v j)) ≤ t j) ∧
      ∀ i j k, Walk yes no (.inl (u i)) (.inr (v j)) k → t i + k ≤ t j := by
  rw [← simultaneous_bounds h budget (fun i => .inl (u i)) t (fun j => .inr (v j)) t]
  constructor
  · rintro ⟨_, _, model, ok⟩
    obtain ⟨level, fit, cuts⟩ := levels_of_reports model
    exact ⟨level, fit, fun i => ((cuts _ _ _).mp (ok i)).2, fun j => ((cuts _ _ _).mp (ok j)).1⟩
  · rintro ⟨_, fit, lower, upper⟩
    obtain ⟨before, after, model, cuts⟩ := reports_of_levels fit
    exact ⟨before, after, model, fun i => (cuts _ _ _).mpr ⟨upper i, lower i⟩⟩

/-- If every two dated requests fit together, one history meets them all,
even for an infinite family. Taking i = j tests a single request. -/
theorem pairwise_dates_iff (h : Heights yes no L D) (budget : ∀ x, L x ≤ n)
    (u : ι → U) (v : ι → V) (t : ι → Nat) :
    (∃ (before : Fin n → Set U) (after : Fin n → Set V), Explains yes no before after ∧
      ∀ i, AtCut before after (u i) (v i) (t i)) ↔
    ∀ i j, ∃ (before : Fin n → Set U) (after : Fin n → Set V), Explains yes no before after ∧
      AtCut before after (u i) (v i) (t i) ∧ AtCut before after (u j) (v j) (t j) := by
  constructor
  · rintro ⟨before, after, model, ok⟩ i j
    exact ⟨before, after, model, ok i, ok j⟩
  · intro each
    have single (i) : L (.inr (v i)) ≤ t i ∧ t i ≤ n - D (.inl (u i)) := by
      obtain ⟨before, after, model, ok, _⟩ := each i i
      exact ((date_iff h budget (u i) (v i) (t i)).mp ⟨before, after, model, ok⟩).2
    refine (dates_iff h budget u v t).mpr ⟨fun i => (single i).2, fun j => (single j).1, ?_⟩
    intro i j k p
    obtain ⟨_, _, model, left, right⟩ := each i j
    obtain ⟨_, fit, cuts⟩ := levels_of_reports model
    exact (Nat.add_le_add_right ((cuts _ _ _).mp left).2 k).trans
      ((fit.walk p).trans ((cuts _ _ _).mp right).1)

/-- Two requests really can be needed. Forbid (0, 0). At cut 1 the two
off-diagonal pairs fit separately, but together they would admit (0, 0). -/
theorem separate_dates (n : Nat) (space : 2 ≤ n) :
    let no (a : Fin 2) := {b : Fin 2 | a = 0 ∧ b = 0}
    (∀ i j : Fin 2, i ≠ j → ∃ (before after : Fin n → Set (Fin 2)),
      Explains (fun _ => ∅) no before after ∧ AtCut before after i j 1) ∧
    ¬ ∃ (before after : Fin n → Set (Fin 2)), Explains (fun _ => ∅) no before after ∧
      AtCut before after 0 1 1 ∧ AtCut before after 1 0 1 := by
  intro no
  constructor
  · intro i j ne
    let level := Sum.elim (fun a => if a = i then 1 else 0) (fun b => if b = j then 1 else 2)
    have fit : Fits (fun _ => ∅) no n level := by
      refine ⟨?_, fun {_ _} hit => False.elim hit, ?_⟩
      · intro x
        cases x <;> simp only [level, Sum.elim_inl, Sum.elim_inr] <;> split <;> omega
      · rintro a b ⟨rfl, rfl⟩
        change (if 0 = i then 1 else 0) < (if 0 = j then 1 else 2)
        split_ifs <;> omega
    obtain ⟨before, after, model, cuts⟩ := reports_of_levels fit
    exact ⟨before, after, model, (cuts i j 1).mpr (by simp [level])⟩
  · rintro ⟨_, _, model, left, right⟩
    exact model.2 0 0 ⟨rfl, rfl⟩ 1 ⟨left.1, left.2.1, right.2.2⟩

/-- With n reports it suffices to test every set of at most n undated
requests. A trace exceeding the budget first reaches n + 1 at a column.
Only the n gaps between strict steps can need requests. -/
theorem undated_iff (yes no : U → Set V) (n : Nat) (u : ι → U) (v : ι → V) :
    (∃ R, Completion yes no R n ∧ ∀ i, v i ∈ R (u i)) ↔
      ∀ s : Finset ι, s.card ≤ n → ∃ R, Completion yes no R n ∧ ∀ i ∈ s, v i ∈ R (u i) := by
  constructor
  · rintro ⟨R, model, ok⟩ _ _
    exact ⟨R, model, fun i _ => ok i⟩
  intro test
  classical
  let marked (a : U) := yes a ∪ {b | ∃ i, u i = a ∧ v i = b}
  let obeys (s : Finset ι) (f : U ⊕ V → Nat) := ∀ i ∈ s, f (.inr (v i)) ≤ f (.inl (u i))
  have small {x k} (p : Trace marked no x k) :
      k ≤ n ∧ ∃ s : Finset ι, s.card ≤ Sum.elim (fun _ => k) (fun _ => k - 1) x ∧
        ∀ f, Fits yes no n f → obeys s f → k ≤ f x := by
    induction p with
    | start => exact ⟨Nat.zero_le _, ∅, Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
    | @required a b k edge _ ih =>
      obtain ⟨bound, s, size, path⟩ := ih
      change s.card ≤ k - 1 at size
      refine ⟨bound, ?_⟩
      rcases edge with hit | ⟨i, rfl, rfl⟩
      · exact ⟨s, size.trans (Nat.sub_le _ _), fun f fit ok =>
          (path f fit ok).trans (fit.required hit)⟩
      · by_cases zero : k = 0
        · subst k
          exact ⟨∅, Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
        refine ⟨insert i s, (Finset.card_insert_le i s).trans ?_, ?_⟩
        · change s.card + 1 ≤ k
          omega
        · intro f fit ok
          exact (path f fit (fun j hj => ok j (Finset.mem_insert_of_mem hj))).trans
            (ok i (Finset.mem_insert_self i s))
    | @forbidden a b k edge _ ih =>
      obtain ⟨bound, s, size, path⟩ := ih
      change s.card ≤ k at size
      have step (f) (fit : Fits yes no n f) (ok : obeys s f) : k + 1 ≤ f (.inr b) :=
        Nat.succ_le_of_lt ((path f fit ok).trans_lt (fit.forbidden edge))
      obtain ⟨R, model, ok⟩ := test s (size.trans bound)
      obtain ⟨f, fit, pairs⟩ := (completion_levels_iff _ _ _ _).mp model
      exact ⟨(step f fit fun i hi => (pairs _ _).mp (ok i hi)).trans (fit.bound _), s, size, step⟩
  obtain ⟨R, real, allow, deny⟩ := (completion_iff marked no n).mpr fun _ _ p => (small p).1
  exact ⟨R, ⟨real, fun _ _ hit => allow _ (.inl hit), deny⟩,
    fun i => allow _ (.inr ⟨i, rfl, rfl⟩)⟩

/-- The bound is sharp. For m open diagonal cells, forbidding
each cyclic successor lets any m - 1 diagonals fit in m reports. Requiring
all m would force a strict increase around the entire cycle. -/
theorem undated_cycle (m : Nat) (size : 2 ≤ m) :
    ∃ no : Fin m → Set (Fin m), (∀ i, i ∉ no i) ∧
      (∀ s : Finset (Fin m), s.card < m →
        ∃ R, Completion (fun _ => ∅) no R m ∧ ∀ i ∈ s, i ∈ R i) ∧
      ∀ n, ¬ ∃ R, Completion (fun _ => ∅) no R n ∧ ∀ i, i ∈ R i := by
  let no (i : Fin m) := {j : Fin m | j.val = i.val + 1 ∨ (i.val + 1 = m ∧ j.val = 0)}
  refine ⟨no, ?_, ?_, ?_⟩
  · intro i p
    change i.val = i.val + 1 ∨ (i.val + 1 = m ∧ i.val = 0) at p
    omega
  · intro s small
    obtain ⟨gap, _, missing⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < (Finset.univ : Finset (Fin m)).card by simpa)
    let a (i : Fin m) := if i.val < gap.val then m + i.val - gap.val else i.val - gap.val
    let b (i : Fin m) := if i.val = gap.val then m else a i
    have ha (i) : a i ≤ m := by
      unfold a
      split <;> omega
    have hb (i) : b i ≤ m := by
      unfold b
      split
      · exact le_rfl
      · exact ha i
    let R (i : Fin m) := {j : Fin m | b j ≤ a i}
    refine ⟨R, ⟨(cut_iff_thresholds R m).mpr ⟨a, b, ha, hb, fun _ _ => Iff.rfl⟩,
      fun _ => Set.empty_subset _, ?_⟩, ?_⟩
    · intro i j edge
      change j.val = i.val + 1 ∨ (i.val + 1 = m ∧ j.val = 0) at edge
      change ¬ b j ≤ a i
      unfold b a
      split_ifs <;> omega
    · intro i mem
      have ne : i ≠ gap := fun eq => missing (eq ▸ mem)
      change b i ≤ a i
      exact (if_neg (mt Fin.ext ne)).le
  · rintro n ⟨R, model, diagonal⟩
    obtain ⟨level, fit, pairs⟩ := (completion_levels_iff _ _ _ _).mp model
    obtain ⟨i, _, maximal⟩ := Finset.exists_max_image Finset.univ
      (fun i => level (.inl i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j, edge⟩ : ∃ j, j ∈ no i := by
      by_cases h : i.val + 1 < m
      · exact ⟨⟨i.val + 1, h⟩, Or.inl rfl⟩
      · exact ⟨⟨0, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
    exact ((fit.forbidden edge).trans_le ((pairs j j).mp (diagonal j))).not_ge
      (maximal j (Finset.mem_univ _))

/-- info: 'AppraisalCut.Fits.range' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Fits.range

/-- info: 'AppraisalCut.simultaneous_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms simultaneous_bounds

/-- info: 'AppraisalCut.opposite_extremes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opposite_extremes

/-- info: 'AppraisalCut.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepts_iff

/-- info: 'AppraisalCut.rejects_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rejects_iff

/-- info: 'AppraisalCut.levels_of_reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms levels_of_reports

/-- info: 'AppraisalCut.reports_of_levels' depends on axioms: [propext] -/
#guard_msgs in
#print axioms reports_of_levels

/-- info: 'AppraisalCut.widest_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widest_interval

/-- info: 'AppraisalCut.date_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms date_iff

/-- info: 'AppraisalCut.forced_date_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forced_date_iff

/-- info: 'AppraisalCut.dates_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dates_iff

/-- info: 'AppraisalCut.pairwise_dates_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairwise_dates_iff

/-- info: 'AppraisalCut.separate_dates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms separate_dates

/-- info: 'AppraisalCut.undated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms undated_iff

/-- info: 'AppraisalCut.undated_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms undated_cycle

end AppraisalCut
