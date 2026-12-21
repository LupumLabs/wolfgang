import Ethos.Verification.AppraisalBounds

/-!
Each requested pair needs some cut in a supplied closed window. All requests
share one report sequence. Each can choose its own cut. Even uncertainty
between adjacent cuts changes the size of a possible obstruction.
-/

set_option autoImplicit false

namespace AppraisalCut

variable {U V ι : Type*}

/-- The window need only intersect the interval of feasible cuts. -/
def Windows (yes no : U → Set V) (n : Nat) (u : ι → U) (v : ι → V)
    (first last : ι → Nat) : Prop :=
  ∃ (before : Fin n → Set U) (after : Fin n → Set V), Explains yes no before after ∧
    ∀ i, ∃ t, first i ≤ t ∧ t ≤ last i ∧ AtCut before after (u i) (v i) t

/-- A feasible pair whose interval meets the window admits the later
of the two lower endpoints. -/
theorem windows_iff (yes no : U → Set V) (n : Nat) (u : ι → U) (v : ι → V)
    (first last : ι → Nat) (ordered : ∀ i, first i ≤ last i) :
    Windows yes no n u v first last ↔
      ∃ level, Fits yes no n level ∧ ∀ i, level (.inr (v i)) ≤ level (.inl (u i)) ∧
        level (.inr (v i)) ≤ last i ∧ first i ≤ level (.inl (u i)) := by
  constructor
  · rintro ⟨_, _, model, ok⟩
    obtain ⟨level, fit, cuts⟩ := levels_of_reports model
    refine ⟨level, fit, fun i => ?_⟩
    obtain ⟨t, early, late, date⟩ := ok i
    obtain ⟨lo, hi⟩ := (cuts _ _ t).mp date
    exact ⟨lo.trans hi, lo.trans late, early.trans hi⟩
  · rintro ⟨level, fit, ok⟩
    obtain ⟨before, after, model, cuts⟩ := reports_of_levels fit
    refine ⟨before, after, model, fun i => ?_⟩
    obtain ⟨pair, late, early⟩ := ok i
    exact ⟨max (first i) (level (.inr (v i))), le_max_left _ _, max_le (ordered i) late,
      (cuts _ _ _).mpr ⟨le_max_right _ _, max_le early pair⟩⟩

/-- At budget n it suffices to test every set of at most n requests.
Forcing a row up to level k can take k requests. A column reaches a positive
level by a strict step, so k - 1 suffice. This leaves room to test its
upper bound. -/
theorem windows_local_iff (yes no : U → Set V) (n : Nat) (u : ι → U) (v : ι → V)
    (first last : ι → Nat) (ordered : ∀ i, first i ≤ last i) (within : ∀ i, first i ≤ n) :
    Windows yes no n u v first last ↔
      ∀ s : Finset ι, s.card ≤ n →
        Windows yes no n (fun i : s => u i.val) (fun i => v i.val)
          (fun i => first i.val) (fun i => last i.val) := by
  constructor
  · rintro ⟨before, after, model, dates⟩ s _
    exact ⟨before, after, model, fun i => dates i.val⟩
  intro test
  classical
  let obeys (s : Finset ι) (f : U ⊕ V → Nat) :=
    ∀ i ∈ s, f (.inr (v i)) ≤ f (.inl (u i)) ∧
      f (.inr (v i)) ≤ last i ∧ first i ≤ f (.inl (u i))
  have localFit (s : Finset ι) (size : s.card ≤ n) : ∃ f, Fits yes no n f ∧ obeys s f := by
    obtain ⟨f, fit, ok⟩ := (windows_iff _ _ _ _ _ _ _ (fun i : s => ordered i.val)).mp (test s size)
    exact ⟨f, fit, fun i hi => ok ⟨i, hi⟩⟩
  -- A small set of requests certifies a lower bound in every model meeting it.
  let forced (x : U ⊕ V) (k : Nat) := ∃ s : Finset ι,
    s.card ≤ Sum.elim (fun _ => k) (fun _ => k - 1) x ∧
    ∀ f, Fits yes no n f → obeys s f → k ≤ f x
  let level (x) := Nat.findGreatest (forced x) n
  have bound (x) : level x ≤ n := Nat.findGreatest_le _
  have attained (x) : forced x (level x) :=
    Nat.findGreatest_spec (Nat.zero_le _) ⟨∅, Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
  have greatest (x k) (le : k ≤ n) (p : forced x k) : k ≤ level x := Nat.le_findGreatest le p
  have fits : Fits yes no n level := by
    refine ⟨bound, ?_, ?_⟩
    · intro a b edge
      obtain ⟨s, size, cert⟩ := attained (.inr b)
      exact greatest _ _ (bound _) ⟨s, size.trans (Nat.sub_le _ _),
        fun f fit ok => (cert f fit ok).trans (fit.required edge)⟩
    · intro a b edge
      obtain ⟨s, size, cert⟩ := attained (.inl a)
      have step (f) (fit : Fits yes no n f) (ok : obeys s f) : level (.inl a) + 1 ≤ f (.inr b) :=
        Nat.succ_le_of_lt ((cert f fit ok).trans_lt (fit.forbidden edge))
      obtain ⟨f, fit, ok⟩ := localFit s (size.trans (bound _))
      exact Nat.lt_of_succ_le (greatest _ _ ((step f fit ok).trans (fit.bound _)) ⟨s, size, step⟩)
  refine (windows_iff _ _ _ _ _ _ _ ordered).mpr ⟨level, fits, fun i => ?_⟩
  have lo : first i ≤ level (.inl (u i)) := by
    by_cases zero : first i = 0
    · exact zero.trans_le (Nat.zero_le _)
    refine greatest _ _ (within i) ⟨{i}, ?_, fun _ _ ok => (ok i (Finset.mem_singleton_self _)).2.2⟩
    exact (Finset.card_singleton i).trans_le (Nat.pos_of_ne_zero zero)
  by_cases zero : level (.inr (v i)) = 0
  · exact ⟨zero.trans_le (Nat.zero_le _), zero.trans_le (Nat.zero_le _), lo⟩
  obtain ⟨s, size, cert⟩ := attained (.inr (v i))
  have count : (insert i s).card ≤ level (.inr (v i)) := by
    change s.card ≤ level (.inr (v i)) - 1 at size
    exact (Finset.card_insert_le i s).trans (by omega)
  have both (f) (fit : Fits yes no n f) (ok : obeys (insert i s) f) :
      level (.inr (v i)) ≤ f (.inl (u i)) ∧ level (.inr (v i)) ≤ last i := by
    have le := cert f fit (fun j hj => ok j (Finset.mem_insert_of_mem hj))
    obtain ⟨pair, late, _⟩ := ok i (Finset.mem_insert_self i s)
    exact ⟨le.trans pair, le.trans late⟩
  obtain ⟨f, fit, ok⟩ := localFit _ (count.trans (bound _))
  exact ⟨greatest _ _ (bound _) ⟨_, count, fun g h p => (both g h p).1⟩, (both f fit ok).2, lo⟩

/-- Number the diagonal from 0 to m - 1. Fix its first cut at 1 and its last
at m - 1. Each interior request allows i or i + 1. Forbidding each successor
forces strictly increasing cuts, but omitting any request breaks the chain. -/
theorem adjacent_windows (m : Nat) (size : 2 ≤ m) :
    let no (i : Fin m) := {j : Fin m | j.val = i.val + 1}
    let first (i : Fin m) := max 1 i.val
    let last (i : Fin m) := min (i.val + 1) (m - 1)
    (∀ i, first i ≤ last i ∧ last i ≤ first i + 1 ∧ last i ≤ m) ∧
    (∀ s : Finset (Fin m), s.card < m →
      Windows (fun _ => ∅) no m (fun i : s => i.val) (fun i => i.val)
        (fun i => first i.val) (fun i => last i.val)) ∧
    ∀ n, ¬ Windows (fun _ => ∅) no n id id first last := by
  intro no first last
  have valid (i) : first i ≤ last i ∧ last i ≤ first i + 1 ∧ last i ≤ m := by
    unfold first last
    omega
  refine ⟨valid, ?_, ?_⟩
  · intro s small
    obtain ⟨gap, _, missing⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < (Finset.univ : Finset (Fin m)).card by simpa)
    -- Before the gap use i + 1, after it use i. Split just the omitted pair.
    let a (i : Fin m) := if i.val < gap.val then i.val + 1 else i.val
    let b (i : Fin m) := if i.val ≤ gap.val then i.val + 1 else i.val
    have fit : Fits (fun _ => ∅) no m (Sum.elim a b) := by
      refine ⟨?_, fun {_ _} hit => False.elim hit, ?_⟩
      · intro x
        cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, a, b] <;> split <;> omega
      · intro i j edge
        change j.val = i.val + 1 at edge
        change a i < b j
        unfold a b
        split_ifs <;> omega
    refine (windows_iff _ _ _ _ _ _ _ (fun i : s => (valid i.val).1)).mpr ⟨_, fit, ?_⟩
    intro i
    have ne : i.val ≠ gap := fun eq => missing (eq ▸ i.property)
    change b i.val ≤ a i.val ∧ b i.val ≤ last i.val ∧ first i.val ≤ a i.val
    unfold a b first last
    split_ifs <;> omega
  · rintro _ ⟨_, _, model, dates⟩
    let t (i) := (dates i).choose
    have ok (i) := (dates i).choose_spec
    have step (i j : Fin m) (next : j.val = i.val + 1) : t i < t j := by
      by_contra! rev
      have left := (ok i).2.2
      have right := (ok j).2.2
      exact model.2 i j next (t j)
        ⟨right.1, fun k hk => left.2.1 k (hk.trans_le rev), right.2.2⟩
    have rise (k : Nat) (hk : k < m) : k + 1 ≤ t ⟨k, hk⟩ := by
      induction k with
      | zero => exact (le_max_left _ _).trans (ok _).1
      | succ k ih =>
        have h : k < m := by omega
        exact Nat.succ_le_of_lt ((ih h).trans_lt (step ⟨k, h⟩ ⟨k + 1, hk⟩ rfl))
    let endIndex : Fin m := ⟨m - 1, by omega⟩
    have upper : t endIndex ≤ m - 1 := (ok _).2.1.trans (min_le_right _ _)
    exact (Nat.lt_succ_self _).not_ge ((rise (m - 1) endIndex.isLt).trans upper)

/-- info: 'AppraisalCut.windows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms windows_iff

/-- info: 'AppraisalCut.windows_local_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms windows_local_iff

/-- info: 'AppraisalCut.adjacent_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adjacent_windows

end AppraisalCut
