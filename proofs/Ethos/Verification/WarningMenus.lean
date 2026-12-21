import Readings.Funs
import Mathlib.Data.Fintype.Powerset

/-!
# Timely observations and the size of a decision menu

Merope illustrates a mistake about the person concerned (Γ.1 1111a10-12).
The Poetics discusses recognition before the act (Ποιητ. 14 1453b34-36)
and names Merope in the Cresphontes (Ποιητ. 14 1454a4-6).
Here the observations and the acceptable actions in each world are supplied.
A policy must give an action for every declared message. Several messages may
be compatible with the same world.
-/

namespace Ethos.Verification.WarningMenus

variable {World Action Old New : Type}

/-- A policy's action must be acceptable in every world compatible with its message. -/
def Solves (cell : Old → World → Prop) (safe : World → Action → Prop) : Prop :=
  ∃ policy : Old → Action, ∀ s w, cell s w → safe w (policy s)

def Transfers (Action : Type) (old : Old → World → Prop) (new : New → World → Prop) : Prop :=
  ∀ safe : World → Action → Prop, Solves old safe → Solves new safe

/-- One world per action suffices to test transfer, even when a tuple repeats worlds. -/
theorem transfer_iff (old : Old → World → Prop) (new : New → World → Prop) :
    Transfers Action old new ↔
      ∀ s (tuple : Action → World), (∀ a, new s (tuple a)) →
        ∃ t, ∀ a, old t (tuple a) := by
  classical
  constructor
  · intro transfer s tuple hnew
    by_contra missing
    have chooseOld (t : Old) : ∃ a, ¬old t (tuple a) := by
      apply Classical.not_forall.mp
      exact fun h => missing ⟨t, h⟩
    let pickOld (t : Old) : Action := Classical.choose (chooseOld t)
    have solvesOld : Solves old (fun w a => w ≠ tuple a) := by
      refine ⟨pickOld, ?_⟩
      intro t w hw eq
      exact Classical.choose_spec (chooseOld t) (eq ▸ hw)
    obtain ⟨pickNew, valid⟩ := transfer _ solvesOld
    exact valid s (tuple (pickNew s)) (hnew _) rfl
  · intro lift safe h
    obtain ⟨pickOld, hold⟩ := h
    have chooseNew (s : New) : ∃ a, ∀ w, new s w → safe w a := by
      by_contra noAction
      have bad (a : Action) : ∃ w, new s w ∧ ¬safe w a := by
        by_contra noWitness
        apply noAction
        refine ⟨a, ?_⟩
        intro w hw
        by_contra fails
        exact noWitness ⟨w, hw, fails⟩
      let tuple (a : Action) : World := Classical.choose (bad a)
      obtain ⟨t, hall⟩ := lift s tuple (fun a => (Classical.choose_spec (bad a)).1)
      exact (Classical.choose_spec (bad (pickOld t))).2 (hold t _ (hall _))
    exact ⟨fun s => Classical.choose (chooseNew s), fun s => Classical.choose_spec (chooseNew s)⟩

/-- One message admits every world in the named set. -/
def Joint (cell : Old → World → Prop) (worlds : Finset World) : Prop :=
  ∃ s, ∀ w ∈ worlds, cell s w

def Separates (old : Old → World → Prop) (new : New → World → Prop) (worlds : Finset World) : Prop :=
  Joint new worlds ∧ ¬Joint old worlds

/-- On any nonempty finite menu, the tuple criterion tests exactly the nonempty
sets of at most as many worlds. Unused actions can repeat a world. -/
theorem finite_transfer_iff [Fintype Action] [Nonempty Action]
    (old : Old → World → Prop) (new : New → World → Prop) :
    Transfers Action old new ↔ ∀ worlds : Finset World, worlds.Nonempty →
      worlds.card ≤ Fintype.card Action → ¬Separates old new worlds := by
  classical
  rw [transfer_iff]
  constructor
  · intro lift worlds nonempty size bad
    obtain ⟨⟨s, together⟩, missing⟩ := bad
    letI : Nonempty (↥worlds) := nonempty.coe_sort
    obtain ⟨embed⟩ : Nonempty (↥worlds ↪ Action) :=
      Function.Embedding.nonempty_of_card_le (by simpa using size)
    let pick := Function.invFun embed
    obtain ⟨t, ht⟩ := lift s (fun a => (pick a).val) (fun a => together _ (pick a).property)
    apply missing
    refine ⟨t, fun w hw => ?_⟩
    obtain ⟨a, ha⟩ := Function.invFun_surjective embed.injective (⟨w, hw⟩ : ↥worlds)
    simpa only [pick, ha] using ht a
  · intro small s tuple together
    let worlds := Finset.univ.image tuple
    have hnew : Joint new worlds := by
      refine ⟨s, fun w hw => ?_⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
      exact together a
    have nonempty : worlds.Nonempty := Finset.univ_nonempty.image tuple
    have size : worlds.card ≤ Fintype.card Action := Finset.card_image_le
    have hold : Joint old worlds := by_contra fun missing =>
      small worlds nonempty size ⟨hnew, missing⟩
    obtain ⟨t, ht⟩ := hold
    exact ⟨t, fun a => ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩

/-- Each member supplies an action forbidden only at that world. This task
replays the failure using the members themselves as actions. -/
theorem separating_task (old : Old → World → Prop) (new : New → World → Prop)
    (worlds : Finset World) (bad : Separates old new worlds) :
    Solves old (fun w (a : ↥worlds) => w ≠ a.val) ∧
      ¬Solves new (fun w (a : ↥worlds) => w ≠ a.val) := by
  classical
  obtain ⟨⟨s, together⟩, missing⟩ := bad
  have absent (t : Old) : ∃ a : ↥worlds, ¬old t a.val := by
    by_contra! all
    exact missing ⟨t, fun w hw => all ⟨w, hw⟩⟩
  constructor
  · refine ⟨fun t => (absent t).choose, ?_⟩
    intro t w hw eq
    exact (absent t).choose_spec (eq ▸ hw)
  · rintro ⟨policy, good⟩
    exact good s _ (together _ (policy s).property) rfl

def excludes {n : Nat} (i w : Fin n) : Prop := w ≠ i
def blank {n : Nat} (_ : Unit) (_ : Fin n) : Prop := True

/-- A warning can name any identity other than the true one. For at least two
identities the cells are nonempty and cover the worlds. -/
theorem exclusion_is_observation (n : Nat) (two : 2 ≤ n) :
    (∀ i : Fin n, ∃ w, excludes i w) ∧ (∀ w : Fin n, ∃ i, excludes i w) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr two
  exact ⟨fun i => exists_ne i, fun w => (exists_ne w).imp (fun _ h => Ne.symm h)⟩

/-- The first menu that separates these two valid observation schemes has
exactly one action per identity. -/
theorem exclusion_cutoff (n k : Nat) (two : 2 ≤ n) :
    Transfers (Fin k) (@excludes n) (@blank n) ↔ k < n := by
  rw [transfer_iff]
  constructor
  · intro lift
    by_contra! size
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let embed := Fin.castLEEmb size
    let tuple := Function.invFun embed
    obtain ⟨i, hi⟩ := lift () tuple (fun _ => trivial)
    obtain ⟨a, ha⟩ := Function.invFun_surjective embed.injective i
    exact hi a ha
  · intro less _ tuple _
    have misses : ¬Function.Surjective tuple := by
      intro onto
      have size := Fintype.card_le_of_surjective tuple onto
      simp at size
      exact Nat.not_le_of_lt less size
    obtain ⟨i, absent⟩ := Classical.not_forall.mp misses
    exact ⟨i, fun a eq => absent ⟨a, eq⟩⟩

/-- A nonconstant deterministic observation admits a binary task that fails in silence. -/
theorem deterministic_control {S : Type} (observe : World → S) (u v : World)
    (diff : observe u ≠ observe v) :
    ¬Transfers Bool (fun s w => observe w = s) (fun (_ : Unit) (_ : World) => True) := by
  intro h
  let tuple : Bool → World := fun b => if b then u else v
  obtain ⟨s, hs⟩ := (transfer_iff ..).mp h () tuple (fun _ => trivial)
  have uEq : observe u = s := hs true
  have vEq : observe v = s := hs false
  exact diff (uEq.trans vEq.symm)

/-! ## The private three-world fixture -/

open Aeneas Aeneas.Std Result readings

/-- Each declared message selects one of the three supplied rows. -/
def row (obs : DecisionObservations) (s : Fin 3) : U8 :=
  if s = 0 then obs.first else if s = 1 then obs.second else obs.third

def cell (obs : DecisionObservations) (s w : Fin 3) : Prop :=
  (row obs s).bv.getLsbD w.val = true

def witnessMask : DecisionWitness → U8
  | .First => 1#u8
  | .Second => 2#u8
  | .Third => 4#u8
  | .FirstSecond => 3#u8
  | .FirstThird => 5#u8
  | .SecondThird => 6#u8
  | .All => 7#u8

def witnessWorlds (tag : DecisionWitness) : Finset (Fin 3) :=
  Finset.univ.filter fun w => (witnessMask tag).bv.getLsbD w.val = true

def candidateOrder : List DecisionWitness :=
  [.First, .Second, .Third, .FirstSecond, .FirstThird, .SecondThird, .All]

private theorem witness_nonempty (tag : DecisionWitness) : (witnessWorlds tag).Nonempty := by
  cases tag <;> decide

private theorem all_worlds (worlds : Finset (Fin 3)) :
    worlds.Nonempty → worlds ∈ candidateOrder.map witnessWorlds := by decide +revert

private theorem size_order :
    candidateOrder.Pairwise (fun a b => (witnessWorlds a).card ≤ (witnessWorlds b).card) := by decide

private theorem mask_low (tag : DecisionWitness) (i : Fin 8) :
    (witnessMask tag).bv.getLsbD i.val = true → i.val < 3 := by
  cases tag <;> decide +revert

/-- The containment helper accepts an arbitrary byte query, including high bits. -/
def AdmitsMask (obs : DecisionObservations) (mask : U8) : Prop :=
  ∃ s : Fin 3, row obs s &&& mask = mask

private instance (obs : DecisionObservations) (mask : U8) : Decidable (AdmitsMask obs mask) := by
  unfold AdmitsMask
  infer_instance

theorem warning_contains_exact (obs : DecisionObservations) (mask : U8) :
    warning_contains obs mask = ok (decide (AdmitsMask obs mask)) := by
  apply congrArg Result.ok
  apply Bool.coe_iff_coe.mp
  simp only [Bool.or_eq_true, decide_eq_true_eq, AdmitsMask, Fin.exists_fin_succ, Fin.exists_fin_zero,
    or_false, or_assoc]
  rfl

theorem warning_distinguishes_exact (original replacement : DecisionObservations) (mask : U8) :
    warning_distinguishes original replacement mask =
      ok (decide (AdmitsMask replacement mask ∧ ¬AdmitsMask original mask)) := by
  simp [warning_distinguishes, warning_contains_exact]

private theorem and_mask_iff (row mask : U8) :
    row &&& mask = mask ↔ ∀ i : Fin 8, mask.bv.getLsbD i.val = true → row.bv.getLsbD i.val = true := by
  constructor
  · intro eq i bit
    have same := congrArg (fun m : U8 => m.bv.getLsbD i.val) eq
    simpa [bit] using same
  · intro contains
    apply (U8.eq_equiv_bv_eq ..).mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases bit : mask.bv.getLsbD i with
    | false => simp [bit]
    | true => simp [bit, contains ⟨i, hi⟩ bit]

private theorem admits_witness_iff (obs : DecisionObservations) (tag : DecisionWitness) :
    AdmitsMask obs (witnessMask tag) ↔ Joint (cell obs) (witnessWorlds tag) := by
  apply exists_congr
  intro s
  rw [and_mask_iff]
  constructor
  · intro contains w hw
    exact contains ⟨w.val, by omega⟩ (Finset.mem_filter.mp hw).2
  · intro contains i bit
    exact contains ⟨i.val, mask_low tag i bit⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit⟩)

private instance (obs : DecisionObservations) (worlds : Finset (Fin 3)) :
    Decidable (Joint (cell obs) worlds) := by unfold Joint cell; infer_instance

private instance (original replacement : DecisionObservations) (worlds : Finset (Fin 3)) :
    Decidable (Separates (cell original) (cell replacement) worlds) := by
  unfold Separates
  infer_instance

/-- At a search mask the actual Boolean is the failure of joint containment. -/
theorem warning_distinguishes_witness (original replacement : DecisionObservations)
    (tag : DecisionWitness) :
    warning_distinguishes original replacement (witnessMask tag) =
      ok (decide (Separates (cell original) (cell replacement) (witnessWorlds tag))) := by
  rw [warning_distinguishes_exact]
  apply congrArg Result.ok
  apply Bool.coe_iff_coe.mp
  simp only [decide_eq_true_eq, Separates, admits_witness_iff]

def firstWitness (original replacement : DecisionObservations) : Option DecisionWitness :=
  candidateOrder.find? fun tag =>
    decide (Separates (cell original) (cell replacement) (witnessWorlds tag))

private theorem find_cons_if {X : Type} (p : X → Bool) (x : X) (rest : List X) :
    (x :: rest).find? p = if p x then some x else rest.find? p := by
  cases h : p x <;> simp [h]

/-- The search always returns the first separating set in the specified order. -/
theorem smallest_warning_witness_exact (original replacement : DecisionObservations) :
    smallest_warning_witness original replacement = ok (firstWitness original replacement) := by
  simp only [smallest_warning_witness, warning_distinguishes_exact, bind_tc_ok, firstWitness,
    candidateOrder, find_cons_if, List.find?_nil, decide_eq_true_eq, Separates,
    ← admits_witness_iff, witnessMask, apply_ite Result.ok]

private theorem find_minimum {X : Type} (p : X → Bool) (size : X → Nat)
    {xs : List X} {found other : X}
    (ordered : xs.Pairwise (fun a b => size a ≤ size b))
    (chosen : xs.find? p = some found) (member : other ∈ xs) (hit : p other = true) :
    size found ≤ size other := by
  induction xs with
  | nil => simp at chosen
  | cons a xs ih =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
    rcases List.find?_cons_eq_some.mp chosen with ⟨_, rfl⟩ | ⟨no, tail⟩
    · rcases List.mem_cons.mp member with rfl | mem
      · exact Nat.le_refl _
      · exact before _ mem
    · rcases List.mem_cons.mp member with rfl | mem
      · simp [hit] at no
      · exact ih rest tail mem

/-- A returned set fits in a replacement cell and in no original cell.
Every nonempty set with this property has at least as many worlds. -/
theorem returned_minimum (original replacement : DecisionObservations) (tag : DecisionWitness)
    (reported : smallest_warning_witness original replacement = ok (some tag)) :
    Separates (cell original) (cell replacement) (witnessWorlds tag) ∧
      ∀ worlds : Finset (Fin 3), worlds.Nonempty → Separates (cell original) (cell replacement) worlds →
        (witnessWorlds tag).card ≤ worlds.card := by
  rw [smallest_warning_witness_exact] at reported
  have found := Result.ok.inj reported
  unfold firstWitness at found
  have hit := List.find?_some found
  refine ⟨of_decide_eq_true hit, ?_⟩
  intro worlds nonempty separates
  obtain ⟨other, member, rfl⟩ := List.mem_map.mp (all_worlds worlds nonempty)
  exact find_minimum _ (fun w => (witnessWorlds w).card) size_order found member
    (decide_eq_true separates)

/-- Each member of the returned tag supplies an action acceptable in every
world except its own. These actions form a separating menu. -/
theorem returned_separating_task (original replacement : DecisionObservations) (tag : DecisionWitness)
    (reported : smallest_warning_witness original replacement = ok (some tag)) :
    Solves (cell original) (fun w (a : ↥(witnessWorlds tag)) => w ≠ a.val) ∧
      ¬Solves (cell replacement) (fun w (a : ↥(witnessWorlds tag)) => w ≠ a.val) :=
  separating_task _ _ _ (returned_minimum _ _ _ reported).1

/-- For every finite nonempty action type, transfer holds exactly below the
cardinality of the returned witness. At the cutoff and above it a task fails. -/
theorem returned_menu_cutoff [Fintype Action] [Nonempty Action]
    (original replacement : DecisionObservations) (tag : DecisionWitness)
    (reported : smallest_warning_witness original replacement = ok (some tag)) :
    Transfers Action (cell original) (cell replacement) ↔
      Fintype.card Action < (witnessWorlds tag).card := by
  obtain ⟨bad, least⟩ := returned_minimum _ _ _ reported
  rw [finite_transfer_iff]
  constructor
  · intro transfer
    exact lt_of_not_ge (fun size => transfer _ (witness_nonempty tag) size bad)
  · intro below worlds nonempty size distinguishes
    exact (Nat.not_le_of_lt below) ((least worlds nonempty distinguishes).trans size)

/-- No witness is returned exactly when every positive finite menu transfers. -/
theorem returned_none_iff_all_menus (original replacement : DecisionObservations) :
    smallest_warning_witness original replacement = ok none ↔
      ∀ (Menu : Type) [Fintype Menu] [Nonempty Menu],
        Transfers Menu (cell original) (cell replacement) := by
  rw [smallest_warning_witness_exact]
  cases found : firstWitness original replacement with
  | none =>
    refine ⟨fun _ Menu _ _ => ?_, fun _ => rfl⟩
    apply (finite_transfer_iff ..).mpr
    intro worlds nonempty _ bad
    obtain ⟨tag, member, rfl⟩ := List.mem_map.mp (all_worlds worlds nonempty)
    exact List.find?_eq_none.mp (show candidateOrder.find? _ = none from found) tag member
      (decide_eq_true bad)
  | some tag =>
    refine ⟨(fun h => by cases h), fun transfer => ?_⟩
    letI : Nonempty (↥(witnessWorlds tag)) := (witness_nonempty tag).coe_sort
    have reported := (smallest_warning_witness_exact original replacement).trans
      (congrArg Result.ok found)
    obtain ⟨solved, fails⟩ := returned_separating_task _ _ _ reported
    exact (fails (transfer (↥(witnessWorlds tag)) _ solved)).elim

def lowRows (obs : DecisionObservations) : DecisionObservations :=
  ⟨obs.first &&& 7#u8, obs.second &&& 7#u8, obs.third &&& 7#u8⟩

private theorem low_cell (obs : DecisionObservations) (s w : Fin 3) :
    cell (lowRows obs) s w ↔ cell obs s w := by
  have low : (7#8).getLsbD w.val = true := by decide +revert
  have eq : row (lowRows obs) s = row obs s &&& 7#u8 := by
    unfold row lowRows
    split <;> first | rfl | split <;> rfl
  simp [cell, eq, low]

/-- Clearing every unmodelled bit in either scheme preserves the exact returned tag. -/
theorem smallest_witness_low_bits (original replacement : DecisionObservations) :
    smallest_warning_witness (lowRows original) (lowRows replacement) =
      smallest_warning_witness original replacement := by
  simp only [smallest_warning_witness_exact]
  apply congrArg Result.ok
  unfold firstWitness
  apply congrArg (fun p : DecisionWitness → Bool => candidateOrder.find? p)
  funext tag
  apply Bool.coe_iff_coe.mp
  simp only [decide_eq_true_eq, Separates, Joint, low_cell]

/-- The warning excludes the named identity. Silence has one full cell and
two empty slots. The actual checker returns all three identities. -/
theorem three_identity_fixture (k : Nat) (pos : 0 < k) :
    let warning : DecisionObservations := ⟨6#u8, 5#u8, 3#u8⟩
    let silent : DecisionObservations := ⟨7#u8, 0#u8, 0#u8⟩
    smallest_warning_witness warning silent = ok (some .All) ∧
      (Transfers (Fin k) (cell warning) (cell silent) ↔ k < 3) := by
  dsimp only
  have run : smallest_warning_witness ⟨6#u8, 5#u8, 3#u8⟩ ⟨7#u8, 0#u8, 0#u8⟩ = ok (some .All) := rfl
  letI : Nonempty (Fin k) := ⟨⟨0, pos⟩⟩
  exact ⟨run, by simpa only [Fintype.card_fin, show (witnessWorlds .All).card = 3 by decide]
    using returned_menu_cutoff (Action := Fin k) _ _ _ run⟩

/-- info: 'Ethos.Verification.WarningMenus.transfer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transfer_iff

/-- info: 'Ethos.Verification.WarningMenus.finite_transfer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_transfer_iff

/-- info: 'Ethos.Verification.WarningMenus.separating_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separating_task

/-- info: 'Ethos.Verification.WarningMenus.exclusion_is_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exclusion_is_observation

/-- info: 'Ethos.Verification.WarningMenus.exclusion_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exclusion_cutoff

/-- info: 'Ethos.Verification.WarningMenus.deterministic_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deterministic_control

/-- info: 'Ethos.Verification.WarningMenus.warning_contains_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms warning_contains_exact

/-- info: 'Ethos.Verification.WarningMenus.warning_distinguishes_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms warning_distinguishes_exact

/-- info: 'Ethos.Verification.WarningMenus.warning_distinguishes_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms warning_distinguishes_witness

/-- info: 'Ethos.Verification.WarningMenus.smallest_warning_witness_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms smallest_warning_witness_exact

/-- info: 'Ethos.Verification.WarningMenus.returned_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_minimum

/-- info: 'Ethos.Verification.WarningMenus.returned_separating_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_separating_task

/-- info: 'Ethos.Verification.WarningMenus.returned_menu_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_menu_cutoff

/-- info: 'Ethos.Verification.WarningMenus.returned_none_iff_all_menus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returned_none_iff_all_menus

/-- info: 'Ethos.Verification.WarningMenus.smallest_witness_low_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smallest_witness_low_bits

/-- info: 'Ethos.Verification.WarningMenus.three_identity_fixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms three_identity_fixture

end Ethos.Verification.WarningMenus
