import Ethos.Verification.GateEligibility
import Ideal.Funs

open Aeneas Aeneas.Std Result WP ControlFlow
open Ethos.Verification.Gate

namespace Ethos.Verification.Release

abbrev Brand := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως»
private abbrev extractedGate := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως».Insts.«MinervaMetisGateGateΕἰσφερόμενονΠρόοδοςΚυρώσεως»

abbrev gate := extractedGate.toMinerva

abbrev Event := minerva.metis.event.Event Unit Input
abbrev State := minerva.metis.ideal.Ideal Unit Brand Input Progress
abbrev Witness := minerva.metis.ideal.released.Released Unit Brand Input Progress
abbrev sourceRelease := minerva.metis.ideal.Ideal.pop_ready_event (T := Unit) gate

theorem gate_deliverable (state : Progress) (station : U32) (input : Input) :
    gate.deliverable state station input = sourceDeliverable state station input := rfl

theorem gate_advance (state : Progress) (station : U32) (input : Input) :
    gate.advance state station input = sourceAdvance state station input := rfl

theorem gate_stale (state : Progress) (station : U32) (input : Input) :
    gate.stale state station input = sourceStale state station input := rfl

def stationOf (stamp : U128) : U32 :=
  UScalar.cast .U32 (stamp &&& 4294967295#u128)

private theorem station_id_eq (stamp : U128) :
    minerva.kairos.stamp.Kairos.station_id stamp = ok (stationOf stamp) := rfl

def Admitted (state : Progress) (event : Event) : Prop :=
  sourceDeliverable state (stationOf event.stamp) event.deps = ok true

def AdmittedIndex (state : State) (index : Usize) : Prop :=
  ∃ bound : index.val < state.pending.val.length, Admitted state.progress state.pending.val[index.val]

private theorem is_deliverable_eq (state : State) (event : Event) :
    minerva.metis.ideal.Ideal.is_deliverable gate state event =
      sourceDeliverable state.progress (stationOf event.stamp) event.deps := by
  unfold minerva.metis.ideal.Ideal.is_deliverable
  rw [station_id_eq, bind_tc_ok, gate_deliverable]

theorem stamp_le_exact (left right : U128) :
    core.cmp.PartialOrd.le.default
      minerva.kairos.stamp.Kairos.Insts.CoreCmpPartialOrdKairos.partial_cmp left right =
      ok (decide (left.val ≤ right.val)) := by
  unfold core.cmp.PartialOrd.le.default core.cmp.PartialOrd.le_body
    minerva.kairos.stamp.Kairos.Insts.CoreCmpPartialOrdKairos.partial_cmp
    minerva.kairos.stamp.Kairos.Insts.CoreCmpOrd.cmp
  simp only [bind_tc_ok]
  rcases Nat.lt_trichotomy left.val right.val with less | equal | greater
  · have compared := Nat.compare_eq_lt.mpr less
    simp [core.cmp.impls.OrdU128.cmp, compared]
    omega
  · have compared := Nat.compare_eq_eq.mpr equal
    simp [core.cmp.impls.OrdU128.cmp, compared]
    omega
  · have compared := Nat.compare_eq_gt.mpr greater
    simp [core.cmp.impls.OrdU128.cmp, compared]
    omega

-- Ἡ τῶν χρόνων τάξις, οὐχ ἡ τῶν αἰτίων· ἐπὶ ἴσῳ χρόνῳ ἡ προτέρα θέσις.
structure MinimumThrough (state : State) (stop : Nat) (chosen : Usize) : Prop where
  bound : chosen.val < state.pending.val.length
  scanned : chosen.val < stop
  admitted : Admitted state.progress state.pending.val[chosen.val]
  minimum : ∀ index : Nat, index < stop → ∀ bound : index < state.pending.val.length,
    Admitted state.progress state.pending.val[index] →
      state.pending.val[chosen.val].stamp.val ≤ state.pending.val[index].stamp.val
  first : ∀ index : Nat, index < chosen.val → ∀ bound : index < state.pending.val.length,
    Admitted state.progress state.pending.val[index] →
      state.pending.val[chosen.val].stamp.val < state.pending.val[index].stamp.val

abbrev FirstMinimum (state : State) (chosen : Usize) :=
  MinimumThrough state state.pending.val.length chosen

private def Scan (state : State) (start : Usize) (best : Option Usize) : Prop :=
  (∀ index ∈ best, MinimumThrough state start.val index) ∧
    (best = none → ∀ index : Nat, index < start.val →
      ∀ bound : index < state.pending.val.length, ¬ Admitted state.progress state.pending.val[index])

private def ScanPost (state : State) :
    ControlFlow (core.ops.range.Range Usize × Option Usize) (Option Usize) → Prop
  | .cont (iter, best) =>
    iter.«end» = state.pending.len ∧ iter.start.val ≤ state.pending.val.length ∧ Scan state iter.start best
  | .done chosen =>
    (∀ index ∈ chosen, FirstMinimum state index) ∧
      (chosen = none → ∀ event ∈ state.pending.val, ¬ Admitted state.progress event)

private theorem scan_body (state : State) (valid : GateInvariant state.progress)
    (iter : core.ops.range.Range Usize) (best : Option Usize)
    (last : iter.«end» = state.pending.len) (start : iter.start.val ≤ state.pending.val.length)
    (scan : Scan state iter.start best) :
    minerva.metis.ideal.Ideal.next_deliverable_loop.body gate state.progress state.pending iter best
      ⦃ result => ScanPost state result ∧ match result with
        | .cont (next, _) => next.«end».val - next.start.val < iter.«end».val - iter.start.val
        | .done _ => True ⦄ := by
  unfold minerva.metis.ideal.Ideal.next_deliverable_loop.body
  step
  by_cases more : iter.start.val < iter.«end».val
  · simp only [more, if_pos] at o_post1
    obtain ⟨selected, increment⟩ := o_post1
    have bound : iter.start.val < state.pending.val.length := by
      rw [last] at more
      simpa using more
    have nextEnd : iter1.«end».val = iter.«end».val := by rw [o_post2]
    have nextStart : iter1.start.val = iter.start.val + 1 := by omega
    simp only [selected]
    step
    simp only [event_post]
    rw [is_deliverable_eq]
    obtain ⟨ready, run, _⟩ := spec_imp_exists
      (deliverable_total state.progress state.pending.val[iter.start.val].deps
        (stationOf state.pending.val[iter.start.val].stamp) valid)
    rw [run, bind_tc_ok]
    cases ready with
    | false =>
      have blocked : ¬ Admitted state.progress state.pending.val[iter.start.val] := by
        intro admitted
        unfold Admitted at admitted
        rw [run] at admitted
        cases admitted
      simp only [Bool.false_eq_true, if_false, spec_ok, ScanPost]
      refine ⟨⟨o_post2.trans last, by omega, ?_, ?_⟩, by omega⟩
      · intro chosen member
        have prior := scan.1 chosen member
        refine ⟨prior.bound, by have := prior.scanned; omega, prior.admitted, ?_, prior.first⟩
        intro index before inBounds admitted
        by_cases earlier : index < iter.start.val
        · exact prior.minimum index earlier inBounds admitted
        · have same : index = iter.start.val := by omega
          subst index
          exact False.elim (blocked admitted)
      · intro absent index before inBounds
        by_cases earlier : index < iter.start.val
        · exact scan.2 absent index earlier inBounds
        · have same : index = iter.start.val := by omega
          subst index
          exact blocked
    | true =>
      simp only [reduceIte]
      cases best with
      | none =>
        simp only [spec_ok, ScanPost]
        refine ⟨⟨o_post2.trans last, by omega, ?_, ?_⟩, by omega⟩
        · intro chosen member
          have same : iter.start = chosen := by simpa using member
          subst chosen
          refine ⟨bound, by omega, run, ?_, ?_⟩
          · intro index before inBounds admitted
            by_cases earlier : index < iter.start.val
            · exact False.elim (scan.2 rfl index earlier inBounds admitted)
            · have same : index = iter.start.val := by omega
              subst index
              exact Nat.le_refl _
          · intro index earlier inBounds admitted
            exact False.elim (scan.2 rfl index earlier inBounds admitted)
        · intro absent
          cases absent
      | some current =>
        have prior := scan.1 current (by simp)
        have currentBound := prior.bound
        step
        simp only [result_post]
        rw [stamp_le_exact, bind_tc_ok]
        simp only [decide_eq_true_eq]
        split
        · rename_i keep
          simp only [spec_ok, ScanPost]
          refine ⟨⟨o_post2.trans last, by omega, ?_, ?_⟩, by omega⟩
          · intro chosen member
            have same : current = chosen := by simpa using member
            subst chosen
            refine ⟨prior.bound, by have := prior.scanned; omega, prior.admitted, ?_, prior.first⟩
            intro index before inBounds admitted
            by_cases earlier : index < iter.start.val
            · exact prior.minimum index earlier inBounds admitted
            · have same : index = iter.start.val := by omega
              subst index
              exact keep
          · intro absent
            cases absent
        · rename_i replace
          have smaller : state.pending.val[iter.start.val].stamp.val < state.pending.val[current.val].stamp.val :=
            Nat.lt_of_not_ge replace
          simp only [spec_ok, ScanPost]
          refine ⟨⟨o_post2.trans last, by omega, ?_, ?_⟩, by omega⟩
          · intro chosen member
            have same : iter.start = chosen := by simpa using member
            subst chosen
            refine ⟨bound, by omega, run, ?_, ?_⟩
            · intro index before inBounds admitted
              by_cases earlier : index < iter.start.val
              · exact Nat.le_of_lt (lt_of_lt_of_le smaller (prior.minimum index earlier inBounds admitted))
              · have same : index = iter.start.val := by omega
                subst index
                exact Nat.le_refl _
            · intro index earlier inBounds admitted
              exact lt_of_lt_of_le smaller (prior.minimum index earlier inBounds admitted)
          · intro absent
            cases absent
  · simp only [more, if_false] at o_post1
    obtain ⟨selected, _⟩ := o_post1
    simp only [selected, spec_ok, ScanPost]
    have endValue : state.pending.len.val = state.pending.val.length := by simp
    have atEnd : iter.start.val = state.pending.val.length := by
      rw [last] at more
      omega
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · intro chosen member
      simpa only [atEnd] using scan.1 chosen member
    · intro absent event member
      obtain ⟨index, bound, same⟩ := List.mem_iff_getElem.mp member
      rw [← same]
      exact scan.2 absent index (by omega) bound

theorem selection_priority (state : State) (valid : GateInvariant state.progress) :
    minerva.metis.ideal.Ideal.next_deliverable gate state ⦃ chosen =>
      (∀ index ∈ chosen, FirstMinimum state index) ∧
      (chosen = none → ∀ event ∈ state.pending.val, ¬ Admitted state.progress event) ⦄ := by
  unfold minerva.metis.ideal.Ideal.next_deliverable minerva.metis.ideal.Ideal.next_deliverable_loop
  apply loop.spec_decr_nat
    (measure := fun (state : core.ops.range.Range Usize × Option Usize) =>
      state.1.«end».val - state.1.start.val)
    (inv := fun cursor => cursor.1.«end» = state.pending.len ∧
      cursor.1.start.val ≤ state.pending.val.length ∧ Scan state cursor.1.start cursor.2)
  · rintro ⟨iter, best⟩ ⟨last, start, scan⟩
    apply spec_mono (scan_body state valid iter best last start scan)
    rintro (⟨next, best⟩ | chosen) ⟨post, decreased⟩
    · exact ⟨post, decreased⟩
    · exact post
  · exact ⟨rfl, by simp, by simp [Scan]⟩

theorem selection_admitted (state : State) (valid : GateInvariant state.progress) :
    minerva.metis.ideal.Ideal.next_deliverable gate state ⦃ chosen =>
      (∀ index ∈ chosen, AdmittedIndex state index) ∧
      (chosen = none → ∀ event ∈ state.pending.val, ¬ Admitted state.progress event) ⦄ := by
  apply spec_mono (selection_priority state valid)
  rintro chosen ⟨minimum, quiet⟩
  exact ⟨fun index member => ⟨(minimum index member).bound, (minimum index member).admitted⟩, quiet⟩

/-- info: 'Ethos.Verification.Release.gate_deliverable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_deliverable

/-- info: 'Ethos.Verification.Release.gate_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_advance

/-- info: 'Ethos.Verification.Release.gate_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_stale

/-- info: 'Ethos.Verification.Release.stamp_le_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stamp_le_exact

/-- info: 'Ethos.Verification.Release.selection_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selection_priority

/-- info: 'Ethos.Verification.Release.selection_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selection_admitted

end Ethos.Verification.Release
