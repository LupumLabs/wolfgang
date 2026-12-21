import Ethos.Verification.GateAdvance

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

noncomputable section
open Classical

theorem queried_growth (before after : Progress)
    (beforeUnique : (before.«ψῆφοι».val.map bucketContext).Nodup)
    (afterUnique : (after.«ψῆφοι».val.map bucketContext).Nodup)
    (growth : InformationLE before after) (context : Context) :
    ∀ evidence ∈ ballotsAt before context, evidence ∈ ballotsAt after context := by
  intro evidence member
  exact (queried_iff_recorded after context evidence afterUnique).mpr
    (growth.2 context evidence ((queried_iff_recorded before context evidence beforeUnique).mp member))

theorem stale_upward (before after : Progress) (input : Input)
    (beforeUnique : (before.«ψῆφοι».val.map bucketContext).Nodup)
    (afterUnique : (after.«ψῆφοι».val.map bucketContext).Nodup)
    (growth : InformationLE before after) (stale : Stale before input) : Stale after input := by
  cases input with
  | «Ἔνδοξον» evidence =>
    obtain ⟨other, member, same⟩ := stale
    exact ⟨other, queried_growth before after beforeUnique afterUnique growth _ other member, same⟩
  | «Πρότασις» catalogue proposal rule => exact growth.1 (catalogue, proposal) stale

theorem stale_not_deliverable (state : Progress) (input : Input) (station : U32)
    (stale : Stale state input) : sourceDeliverable state station input = ok false := by
  cases input with
  | «Ἔνδοξον» evidence =>
    rw [vote_deliverable]
    simp only [Stale] at stale
    simp only [stale, not_true_eq_false, decide_false]
  | «Πρότασις» catalogue proposal rule =>
    exact completed_not_deliverable state (catalogue, proposal) rule station stale

theorem selected_keys_growth (catalogue : Catalogue) (proposal : Proposal)
    (before after : List Evidence) (growth : ∀ evidence ∈ before, evidence ∈ after) :
    selectedKeys catalogue proposal before ⊆ selectedKeys catalogue proposal after := by
  intro key member
  simp only [selectedKeys, partyKeys, List.mem_toFinset, List.mem_map, selected, List.mem_filter] at member ⊢
  obtain ⟨evidence, ⟨member, chosen⟩, same⟩ := member
  exact ⟨evidence, ⟨growth evidence member, chosen⟩, same⟩

theorem deliverable_persists (before after : Progress) (input : Input) (station : U32)
    (beforeValid : GateInvariant before) (afterValid : GateInvariant after)
    (growth : InformationLE before after) (live : ¬ Stale after input)
    (ready : sourceDeliverable before station input = ok true) :
    sourceDeliverable after station input = ok true := by
  cases input with
  | «Ἔνδοξον» evidence =>
    rw [vote_deliverable]
    simp only [Stale] at live
    simp only [live, not_false_eq_true, decide_true]
  | «Πρότασις» catalogue proposal rule =>
    have afterFresh : (catalogue, proposal) ∉ after.«ἐπιτετελεσμέναι».val := live
    have beforeFresh : (catalogue, proposal) ∉ before.«ἐπιτετελεσμέναι».val :=
      fun member => afterFresh (growth.1 _ member)
    have keys := selected_keys_growth catalogue proposal _ _
      (queried_growth before after beforeValid.contexts afterValid.contexts growth (catalogue, proposal))
    have wiseGrowth : (selectedKeys catalogue proposal (ballotsAt before (catalogue, proposal))).sum (wiseUnit catalogue) ≤
        (selectedKeys catalogue proposal (ballotsAt after (catalogue, proposal))).sum (wiseUnit catalogue) :=
      Finset.sum_le_sum_of_subset_of_nonneg keys (by intros; omega)
    have weightGrowth : (selectedKeys catalogue proposal (ballotsAt before (catalogue, proposal))).sum (weightUnit catalogue rule) ≤
        (selectedKeys catalogue proposal (ballotsAt after (catalogue, proposal))).sum (weightUnit catalogue rule) :=
      Finset.sum_le_sum_of_subset_of_nonneg keys (by intros; omega)
    have beforeSpec := proposal_deliverable before (catalogue, proposal) rule station beforeFresh
      (queried_issued before (catalogue, proposal) beforeValid)
    rw [ready] at beforeSpec
    have thresholds := beforeSpec.mp rfl
    obtain ⟨result, run, afterSpec⟩ := spec_imp_exists
      (proposal_deliverable after (catalogue, proposal) rule station afterFresh
        (queried_issued after (catalogue, proposal) afterValid))
    have accepted : result = true := afterSpec.mpr
      ⟨thresholds.1.trans (min_le_min_left _ weightGrowth), thresholds.2.trans wiseGrowth⟩
    rw [run, accepted]

theorem stable_upward (before after : Progress) (input : Input) (station : U32)
    (beforeValid : GateInvariant before) (afterValid : GateInvariant after)
    (growth : InformationLE before after)
    (stable : sourceDeliverable before station input = ok true ∨ sourceStale before station input = ok true) :
    sourceDeliverable after station input = ok true ∨ sourceStale after station input = ok true := by
  by_cases stale : Stale after input
  · exact Or.inr (by simp only [stale_exact, stale, decide_true])
  · rcases stable with ready | oldStale
    · exact Or.inl (deliverable_persists before after input station beforeValid afterValid growth stale ready)
    · have old : Stale before input := by simpa only [stale_exact, ok.injEq, decide_eq_true_eq] using oldStale
      exact False.elim (stale (stale_upward before after input beforeValid.contexts afterValid.contexts growth old))

theorem deliverable_total (state : Progress) (input : Input) (station : U32)
    (valid : GateInvariant state) : sourceDeliverable state station input ⦃ _ => True ⦄ := by
  cases kind : input with
  | «Ἔνδοξον» evidence =>
    rw [vote_deliverable]
    trivial
  | «Πρότασις» catalogue proposal rule =>
    by_cases completed : (catalogue, proposal) ∈ state.«ἐπιτετελεσμέναι».val
    · rw [completed_not_deliverable state (catalogue, proposal) rule station completed]
      trivial
    · apply spec_mono (proposal_deliverable state (catalogue, proposal) rule station completed
        (queried_issued state (catalogue, proposal) valid))
      intros
      trivial

theorem gate_regions (before after : Progress) (input : Input) (station : U32)
    (beforeValid : GateInvariant before) (afterValid : GateInvariant after)
    (ascending : sourceCompare before after = ok (some Ordering.lt) ∨
      sourceCompare before after = ok (some Ordering.eq)) :
    (do let lowerReady ← sourceDeliverable before station input
        let lowerStale ← sourceStale before station input
        let upperReady ← sourceDeliverable after station input
        let upperStale ← sourceStale after station input
        ok (lowerReady, lowerStale, upperReady, upperStale)) ⦃ lowerReady lowerStale upperReady upperStale =>
          ¬ (lowerReady = true ∧ lowerStale = true) ∧
          ¬ (upperReady = true ∧ upperStale = true) ∧
          (lowerStale = true → upperStale = true) ∧
          (lowerReady = true ∨ lowerStale = true → upperReady = true ∨ upperStale = true) ⦄ := by
  have growth : InformationLE before after := by
    by_contra absent
    simp only [compare_information before after beforeValid.contexts afterValid.contexts, absent, ↓reduceIte] at ascending
    by_cases reverse : InformationLE after before <;> simp_all
  obtain ⟨lowerReady, lowerRun, _⟩ := spec_imp_exists (deliverable_total before input station beforeValid)
  obtain ⟨upperReady, upperRun, _⟩ := spec_imp_exists (deliverable_total after input station afterValid)
  rw [lowerRun, bind_tc_ok, stale_exact, bind_tc_ok, upperRun, bind_tc_ok, stale_exact, bind_tc_ok]
  simp only [spec_ok, uncurry'_pair, decide_eq_true_eq]
  refine ⟨?_, ?_, stale_upward before after input beforeValid.contexts afterValid.contexts growth, ?_⟩
  · rintro ⟨ready, stale⟩
    have excluded := stale_not_deliverable before input station stale
    rw [lowerRun, ready] at excluded
    cases excluded
  · rintro ⟨ready, stale⟩
    have excluded := stale_not_deliverable after input station stale
    rw [upperRun, ready] at excluded
    cases excluded
  · have stable := stable_upward before after input station beforeValid afterValid growth
    simpa only [lowerRun, upperRun, stale_exact, ok.injEq, decide_eq_true_eq] using stable

end

/-- info: 'Ethos.Verification.Gate.queried_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms queried_growth

/-- info: 'Ethos.Verification.Gate.stale_upward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stale_upward

/-- info: 'Ethos.Verification.Gate.stale_not_deliverable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stale_not_deliverable

/-- info: 'Ethos.Verification.Gate.selected_keys_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selected_keys_growth

/-- info: 'Ethos.Verification.Gate.deliverable_persists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deliverable_persists

/-- info: 'Ethos.Verification.Gate.stable_upward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stable_upward

/-- info: 'Ethos.Verification.Gate.deliverable_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deliverable_total

/-- info: 'Ethos.Verification.Gate.gate_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_regions

end Ethos.Verification.Gate
