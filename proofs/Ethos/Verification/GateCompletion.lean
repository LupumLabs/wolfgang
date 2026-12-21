import Ethos.Verification.GateQueries

open Aeneas Aeneas.Std Result ControlFlow WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

noncomputable section
open Classical

def Completion (before after : Progress) (context : Context) : Prop :=
  after.«ψῆφοι» = before.«ψῆφοι» ∧
    after.«ἐπιτετελεσμέναι».val =
      if context ∈ before.«ἐπιτετελεσμέναι».val then before.«ἐπιτετελεσμέναι».val
      else before.«ἐπιτετελεσμέναι».val ++ [context]

theorem completed_noop (state : Progress) (catalogue : Catalogue) (proposal : Proposal)
    (seen : (catalogue, proposal) ∈ state.«ἐπιτετελεσμέναι».val) :
    sourceComplete state catalogue proposal = ok state := by
  unfold sourceComplete ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ἐπιτέλεσις».«ΠρόοδοςΚυρώσεως».«ἐπιτελεῖν»
  simp [completion_query, seen, bind_tc_ok]

theorem complete_exact (state : Progress) (catalogue : Catalogue) (proposal : Proposal)
    (capacity : state.«ἐπιτετελεσμέναι».val.length < Usize.max) :
    sourceComplete state catalogue proposal ⦃ next => Completion state next (catalogue, proposal) ⦄ := by
  by_cases seen : (catalogue, proposal) ∈ state.«ἐπιτετελεσμέναι».val
  · rw [completed_noop state catalogue proposal seen]
    simp [spec_ok, Completion, seen]
  · unfold sourceComplete ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ἐπιτέλεσις».«ΠρόοδοςΚυρώσεως».«ἐπιτελεῖν»
    simp only [completion_query, seen, decide_false, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
      catalogue_clone]
    step as ⟨completed, appended⟩
    simp [Completion, seen, appended]

theorem completion_membership (before after : Progress) (context query : Context)
    (updated : Completion before after context) :
    query ∈ after.«ἐπιτετελεσμέναι».val ↔ query = context ∨ query ∈ before.«ἐπιτετελεσμέναι».val := by
  rw [updated.2]
  split <;> simp_all [or_comm]

theorem completion_replay (state : Progress) (catalogue : Catalogue) (proposal : Proposal)
    (capacity : state.«ἐπιτετελεσμέναι».val.length < Usize.max) :
    (do let next ← sourceComplete state catalogue proposal
        sourceComplete next catalogue proposal) = sourceComplete state catalogue proposal := by
  obtain ⟨next, run, exact⟩ := spec_imp_exists (complete_exact state catalogue proposal capacity)
  have present := (completion_membership state next (catalogue, proposal) (catalogue, proposal) exact).mpr (Or.inl rfl)
  rw [run, bind_tc_ok, completed_noop next catalogue proposal present]

theorem advance_completion (state : Progress) (catalogue : Catalogue) (proposal : Proposal)
    (rule : Rule) (station : U32) (capacity : state.«ἐπιτετελεσμέναι».val.length < Usize.max) :
    sourceAdvance state station (.«Πρότασις» catalogue proposal rule)
      ⦃ next => Completion state next (catalogue, proposal) ⦄ :=
  complete_exact state catalogue proposal capacity

theorem advance_station_independent (state : Progress) (input : Input) (left right : U32) :
    sourceAdvance state left input = sourceAdvance state right input := rfl

end

/-- info: 'Ethos.Verification.Gate.completed_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completed_noop

/-- info: 'Ethos.Verification.Gate.complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms complete_exact

/-- info: 'Ethos.Verification.Gate.completion_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_membership

/-- info: 'Ethos.Verification.Gate.completion_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_replay

/-- info: 'Ethos.Verification.Gate.advance_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_completion

/-- info: 'Ethos.Verification.Gate.advance_station_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_station_independent

end Ethos.Verification.Gate
