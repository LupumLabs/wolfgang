import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Ethos.Verification.PassageCounts

/-!
Two ways of forgetting which passages answered. Positive existence queries
retain the downward closure of the supports. Counting can recover more when
the possible readings are fixed in advance.
-/

set_option autoImplicit false

namespace Ethos.Verification.PassageRecovery

open Passages PassageCounts

variable {α : Type*}

def Seen (rows : List (List α)) (q : List α) : Prop :=
  ∃ p ∈ rows, q ⊆ p

/-- Testing each row as a request suffices for every positive conjunction. -/
theorem transfer_iff (a b : List (List α)) :
    (∀ q, Seen a q → Seen b q) ↔ ∀ p ∈ a, Seen b p := by
  constructor
  · exact fun h p hp => h p ⟨p, hp, List.Subset.refl _⟩
  · rintro h q ⟨p, hp, hq⟩
    obtain ⟨r, hr, sub⟩ := h p hp
    exact ⟨r, hr, hq.trans sub⟩

/-- A lost reading can be invisible even when no two readings are equal. -/
theorem removal_iff (p : List α) (rest : List (List α)) :
    (∀ q, Seen (p :: rest) q ↔ Seen rest q) ↔ Seen rest p := by
  constructor
  · exact fun h => (h p).mp ⟨p, .head _, List.Subset.refl _⟩
  · intro h q
    constructor
    · apply (transfer_iff (p :: rest) rest).mpr _ q
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h
      · exact ⟨r, hr, List.Subset.refl _⟩
    · rintro ⟨r, hr, hq⟩
      exact ⟨r, .tail _ hr, hq⟩

/-- A separator can use one missing distinction from each rival. -/
private theorem shorten (q : List α) (b : List (List α)) (miss : ¬ Seen b q) :
    ∃ r, r ⊆ q ∧ r.length ≤ b.length ∧ ¬ Seen b r := by
  induction b with
  | nil => exact ⟨[], by simp, le_rfl, by simp [Seen]⟩
  | cons p ps ih =>
    have absent : ¬ q ⊆ p := fun sub => miss ⟨p, .head _, sub⟩
    simp only [List.subset_def, not_forall] at absent
    obtain ⟨x, hx, missing⟩ := absent
    obtain ⟨r, hr, len, rest⟩ := ih (by
      rintro ⟨s, hs, hq⟩
      exact miss ⟨s, .tail _ hs, hq⟩)
    refine ⟨x :: r, List.cons_subset.mpr ⟨hx, hr⟩, Nat.succ_le_succ len, ?_⟩
    rintro ⟨s, hs, sub⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact missing (List.cons_subset.mp sub).1
    · exact rest ⟨s, hs, (List.cons_subset.mp sub).2⟩

/-- Agreement through width k forces at least k+1 rows on the side
that fails a longer request. The other side can have just one row. -/
theorem rival_bound {k : Nat} {a b : List (List α)}
    (agree : ∀ q, q.length ≤ k → (Seen a q ↔ Seen b q))
    (q : List α) (hit : Seen a q) (miss : ¬ Seen b q) : k < b.length := by
  obtain ⟨r, sub, len, absent⟩ := shorten q b miss
  obtain ⟨p, hp, incl⟩ := hit
  exact Nat.lt_of_not_ge fun le =>
    absent ((agree r (len.trans le)).mp ⟨p, hp, sub.trans incl⟩)

variable [DecidableEq α]

/-- Removing each coordinate in turn attains the bound. A disjoint common
prefix allows every row to be nonempty, even at width zero. -/
theorem rival_tight (base xs : List α) (unique : xs.Nodup)
    (separate : ∀ x ∈ xs, x ∉ base) :
    ∃ b : List (List α), b.length = xs.length ∧ (∀ p ∈ b, base ⊆ p) ∧
      (∀ q, q.length < xs.length → (Seen [base ++ xs] q ↔ Seen b q)) ∧
      Seen [base ++ xs] xs ∧ ¬ Seen b xs := by
  let without (x : α) := base ++ xs.filter (· != x)
  have member (x y : α) : y ∈ without x ↔ y ∈ base ∨ y ∈ xs ∧ y ≠ x := by
    simp [without]
  refine ⟨xs.map without, List.length_map _, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact fun {y} hy => (member x y).mpr (.inl hy)
  · intro q len
    constructor
    · rintro ⟨p, hp, sub⟩
      obtain rfl := List.mem_singleton.mp hp
      have missing : ¬ xs ⊆ q := fun h => (unique.subperm h).length_le.not_gt len
      simp only [List.subset_def, not_forall] at missing
      obtain ⟨x, hx, absent⟩ := missing
      refine ⟨without x, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
      intro y hy
      apply (member x y).mpr
      exact (List.mem_append.mp (sub hy)).imp_right fun h =>
        ⟨h, fun eq => absent (eq ▸ hy)⟩
    · rintro ⟨p, hp, sub⟩
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨_, .head _, fun {y} hy =>
        List.mem_append.mpr (((member x y).mp (sub hy)).imp_right And.left)⟩
  · exact ⟨_, .head _, fun {_} h => List.mem_append.mpr (.inr h)⟩
  · rintro ⟨p, hp, sub⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact ((member x x).mp (sub hx)).elim (separate x hx) (fun h => h.2 rfl)

open Aeneas.Std Result

private theorem seen_iff (rows : List (Slice Respect)) (q : Slice Respect) :
    Seen (rows.map (·.val)) q.val ↔
      rows.anyM (fun p => matchesPassage p q) = ok true := by
  simp [Seen, common_witness]

/-- A shorter request always fits if a separating slice does. -/
theorem extracted_rival_bound {k : Nat} {a b : List (Slice Respect)}
    (agree : ∀ q : Slice Respect, q.val.length ≤ k →
      (a.anyM (fun p => matchesPassage p q) = ok true ↔
       b.anyM (fun p => matchesPassage p q) = ok true))
    (q : Slice Respect) (hit : a.anyM (fun p => matchesPassage p q) = ok true)
    (miss : ¬ b.anyM (fun p => matchesPassage p q) = ok true) : k < b.length := by
  have small : k < q.val.length := Nat.lt_of_not_ge fun le => miss ((agree q le).mp hit)
  have result := rival_bound (k := k) (a := a.map (·.val)) (b := b.map (·.val))
    (fun r hr => by
      let s : Slice Respect := ⟨r, hr.trans (small.le.trans q.property)⟩
      exact (seen_iff a s).trans ((agree s hr).trans (seen_iff b s).symm))
    q.val ((seen_iff a q).mpr hit) (mt (seen_iff b q).mp miss)
  simpa using result

/-- The same deletion criterion for the existential fold of the Rust query.
The distinguishing request can be the deleted slice itself. -/
theorem extracted_removal_iff (p : Slice Respect) (rest : List (Slice Respect)) :
    (∀ q, ((p :: rest).anyM (fun r => matchesPassage r q) = ok true ↔
      rest.anyM (fun r => matchesPassage r q) = ok true)) ↔
      ∃ r ∈ rest, p.val ⊆ r.val := by
  constructor
  · intro h
    exact (common_witness rest p).mp <| (h p).mp <|
      (common_witness (p :: rest) p).mpr ⟨p, .head _, List.Subset.refl _⟩
  · intro h q
    rw [← seen_iff, ← seen_iff, List.map_cons]
    exact (removal_iff _ _).mpr ((seen_iff rest p).mpr ((common_witness rest p).mpr h)) _

variable {ι : Type*}

/-- The first test returns the target and precisely the matches of the second.
An everywhere-false second test permits an already isolated target. -/
def Isolates (describe : ι → List α) (target : ι) (q r : List α) : Prop :=
  ¬ r ⊆ describe target ∧ ∀ i, q ⊆ describe i ↔ i = target ∨ r ⊆ describe i

/-- The difference counts occurrences of one identity, including repetitions. -/
theorem split_identity [DecidableEq ι] (describe : ι → List α) (target : ι)
    (q r : List α) (cert : Isolates describe target q r) (sample : List ι) :
    count (sample.map describe) q = sample.count target + count (sample.map describe) r := by
  induction sample with
  | nil => rfl
  | cons i sample ih =>
    have step (t : List α) : count ((i :: sample).map describe) t =
        count (sample.map describe) t + if t ⊆ describe i then 1 else 0 := by
      simp [count, List.countP_cons, List.all_eq_true, List.subset_def]
    rw [step, step, List.count_cons, ih]
    by_cases same : i = target
    · subst i
      simp [cert.2, cert.1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [cert.2, same, Nat.add_assoc]

/-- Equal measurements on a chosen panel recover the sample up to
permutation. An identically empty answer is known without asking. -/
theorem reconstruction (describe : ι → List α) (panel : List α → Prop)
    (cert : ∀ i, ∃ q r, panel q ∧ (panel r ∨ ∀ j, ¬ r ⊆ describe j) ∧ Isolates describe i q r)
    (a b : List ι) (same : ∀ q, panel q → count (a.map describe) q = count (b.map describe) q) :
    a.Perm b := by
  classical
  apply List.perm_iff_count.mpr
  intro i
  obtain ⟨q, r, hq, hr, iso⟩ := cert i
  have aux : count (a.map describe) r = count (b.map describe) r := by
    rcases hr with measured | empty
    · exact same r measured
    · have zero (sample : List ι) : count (sample.map describe) r = 0 := by
        apply List.countP_eq_zero.mpr
        intro row hrow hit
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrow
        exact empty j fun {_} h => of_decide_eq_true (List.all_eq_true.mp hit _ h)
      rw [zero, zero]
  have h := same q hq
  rw [split_identity describe i q r iso a, split_identity describe i q r iso b, aux] at h
  exact Nat.add_right_cancel h

/-- The finite vocabulary supplies the identity of each possible reading.
Only counts are observed. All queries passed to the extracted test must fit. -/
theorem extracted_reconstruction (describe : ι → Slice Respect) {k : Nat}
    (cert : ∀ i, ∃ q r : Slice Respect, q.val.length ≤ k ∧ r.val.length ≤ k ∧
      Isolates (fun j => (describe j).val) i q.val r.val)
    (a b : List ι)
    (same : ∀ q : Slice Respect, q.val.length ≤ k →
      countM (a.map describe) q = countM (b.map describe) q) :
    a.Perm b := by
  apply reconstruction (fun i => (describe i).val) (fun q => q.length ≤ min k Usize.max)
  · intro i
    obtain ⟨q, r, hq, hr, iso⟩ := cert i
    exact ⟨q.val, r.val, le_min hq q.property, Or.inl (le_min hr r.property), iso⟩
  · intro q len
    obtain ⟨hk, hfit⟩ := le_min_iff.mp len
    have h := same ⟨q, hfit⟩ hk
    simpa only [extracted_count, Result.ok.injEq, List.map_map, Function.comp_def] using h

/-- A fixed budget of natural-number observations bounded by the sample size.
The transcript may depend adaptively on earlier answers. Multiplicities
are unbounded and the size is not supplied for free. -/
theorem tally_budget {n d : Nat} (read : (Fin n → Nat) → Fin d → Nat)
    (bounded : ∀ bag i, read bag i ≤ ∑ j, bag j)
    (recovers : Function.Injective read) : n ≤ d := by
  by_contra! short
  -- Restrict each multiplicity to a box wider than the output overhead.
  let B := (n + 1) ^ d + 1
  have pos : 0 < B := Nat.succ_pos _
  let bag (x : Fin n → Fin B) (j : Fin n) := (x j).val
  have limit (x : Fin n → Fin B) (i : Fin d) : read (bag x) i < (n + 1) * B := by
    apply Nat.lt_of_le_of_lt (bounded _ _)
    have total : ∑ j, bag x j ≤ n * B := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (bag x) B (fun j _ => (x j).isLt.le)
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt total (Nat.lt_add_of_pos_right pos)
  let encode (x : Fin n → Fin B) (i : Fin d) : Fin ((n + 1) * B) :=
    ⟨read (bag x) i, limit x i⟩
  have inj : Function.Injective encode := by
    intro x y eq
    have h : bag x = bag y := recovers (funext fun i => congrArg Fin.val (congrFun eq i))
    exact funext fun i => Fin.ext (congrFun h i)
  have le := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.mul_pow] at le
  refine Nat.not_lt_of_ge le ?_
  calc
    (n + 1) ^ d * B ^ d < B * B ^ d :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos pos)
    _ = B ^ (d + 1) := Nat.pow_succ'.symm
    _ ≤ B ^ n := Nat.pow_le_pow_right pos short

/-- info: 'Ethos.Verification.PassageRecovery.tally_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_budget

/-- info: 'Ethos.Verification.PassageRecovery.transfer_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms transfer_iff

/-- info: 'Ethos.Verification.PassageRecovery.removal_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms removal_iff

/-- info: 'Ethos.Verification.PassageRecovery.rival_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rival_bound

/-- info: 'Ethos.Verification.PassageRecovery.rival_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rival_tight

/-- info: 'Ethos.Verification.PassageRecovery.extracted_rival_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extracted_rival_bound

/-- info: 'Ethos.Verification.PassageRecovery.extracted_removal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extracted_removal_iff

/-- info: 'Ethos.Verification.PassageRecovery.split_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms split_identity

/-- info: 'Ethos.Verification.PassageRecovery.reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reconstruction

/-- info: 'Ethos.Verification.PassageRecovery.extracted_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extracted_reconstruction

end Ethos.Verification.PassageRecovery
