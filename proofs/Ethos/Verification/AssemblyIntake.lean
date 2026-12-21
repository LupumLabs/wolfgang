import Ethos.Verification.AssemblyScope
import Ethos.Verification.Examination

open Aeneas Aeneas.Std Result WP
open Ethos.Verification.Gate Ethos.Verification.Ratification

namespace Ethos.Verification.Release

abbrev ExaminationResult := core.result.Result Evidence Examination.Error
abbrev sourceCheckedIntake := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«εἰσφορά».«Ἐκκλησία».«ἐντιθέναι_ἐξετασθέν»

def evidenceEvent (stamp : U128) (evidence : Evidence) : Event :=
  { stamp, deps := .«Ἔνδοξον» evidence, payload := () }

structure IntakeEffect (before after : Assembly) : Prop where
  catalogue : after.«κατάλογος» = before.«κατάλογος»
  rule : after.«κανών» = before.«κανών»
  progress : after.«ὑποδοχή».progress = before.«ὑποδοχή».progress
  issued : PendingIssued after.«ὑποδοχή»
  scope : PendingScope after.«κατάλογος» after.«κανών» after.«ὑποδοχή»

noncomputable section
open Classical

theorem checked_intake_exact (assembly : Assembly) (stamp : U128) (checked : ExaminationResult) :
    sourceCheckedIntake assembly stamp checked = (match checked with
      | .Err error => ok (.Err error, assembly)
      | .Ok evidence =>
          if Stale assembly.«ὑποδοχή».progress (.«Ἔνδοξον» evidence)
          then ok (.Ok (), assembly)
          else do
            let pending ← alloc.vec.Vec.push assembly.«ὑποδοχή».pending (evidenceEvent stamp evidence)
            ok (.Ok (), { assembly with «ὑποδοχή» := { assembly.«ὑποδοχή» with pending } })) := by
  cases checked with
  | Err error => rfl
  | Ok evidence =>
    unfold sourceCheckedIntake ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«εἰσφορά».«Ἐκκλησία».«ἐντιθέναι_ἐξετασθέν»
    change (do
      let next ← ethos.minerva.metis.ideal.Ideal.insert _ assembly.«ὑποδοχή» (evidenceEvent stamp evidence)
      ok ((core.result.Result.Ok () : core.result.Result Unit Examination.Error), { assembly with «ὑποδοχή» := next })) = _
    unfold ethos.minerva.metis.ideal.Ideal.insert
    change (do
      let next ← (do
        let stale ← sourceStale assembly.«ὑποδοχή».progress (stationOf stamp) (.«Ἔνδοξον» evidence)
        if stale then ok assembly.«ὑποδοχή» else do
          let pending ← alloc.vec.Vec.push assembly.«ὑποδοχή».pending (evidenceEvent stamp evidence)
          ok { assembly.«ὑποδοχή» with pending })
      ok ((core.result.Result.Ok () : core.result.Result Unit Examination.Error), { assembly with «ὑποδοχή» := next })) = _
    simp only [stale_exact, bind_tc_ok, decide_eq_true_eq]
    split
    · rfl
    · cases alloc.vec.Vec.push assembly.«ὑποδοχή».pending (evidenceEvent stamp evidence) <;> rfl

theorem checked_rejection_noop (assembly : Assembly) (stamp : U128) (error : Examination.Error) :
    sourceCheckedIntake assembly stamp (.Err error) = ok (.Err error, assembly) := by
  simp only [checked_intake_exact]

theorem checked_vote_replay (assembly : Assembly) (stamp : U128) (evidence : Evidence)
    (seen : Stale assembly.«ὑποδοχή».progress (.«Ἔνδοξον» evidence)) :
    sourceCheckedIntake assembly stamp (.Ok evidence) = ok (.Ok (), assembly) := by
  simp only [checked_intake_exact, seen, if_pos]

theorem checked_intake_preserves (assembly : Assembly) (stamp : U128) (checked : ExaminationResult)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (scope : PendingScope assembly.«κατάλογος» assembly.«κανών» assembly.«ὑποδοχή»)
    (classified : ∀ evidence, checked = .Ok evidence → Issued evidence)
    (capacity : ∀ evidence, checked = .Ok evidence →
      ¬ Stale assembly.«ὑποδοχή».progress (.«Ἔνδοξον» evidence) → assembly.«ὑποδοχή».pending.val.length < Usize.max) :
    sourceCheckedIntake assembly stamp checked ⦃ _ next => IntakeEffect assembly next ⦄ := by
  cases checked with
  | Err error =>
    rw [checked_rejection_noop]
    exact ⟨rfl, rfl, rfl, issued, scope⟩
  | Ok evidence =>
    simp only [checked_intake_exact]
    split
    · exact ⟨rfl, rfl, rfl, issued, scope⟩
    · rename_i fresh
      apply spec_bind (alloc.vec.Vec.push_spec _ _ (capacity evidence rfl fresh))
      intro pending contents
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · intro event member
        simp only [contents, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · exact issued event old
        · exact classified evidence rfl
      · intro event member
        simp only [contents, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · exact scope event old
        · trivial

-- Ἡ σύνθεσις τῶν δύο λειτουργιῶν· ἡ αὐθεντικότης τῆς μαρτυρίας οὐκ ἀποδείκνυται.
theorem classified_intake_preserves (assembly : Assembly) (stamp : U128) (receipt : Examination.Receipt)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (scope : PendingScope assembly.«κατάλογος» assembly.«κανών» assembly.«ὑποδοχή»)
    (capacity : assembly.«ὑποδοχή».pending.val.length < Usize.max) :
    (do let checked ← Examination.sourceIssue assembly.«κατάλογος» receipt
        sourceCheckedIntake assembly stamp checked) ⦃ _ next => IntakeEffect assembly next ⦄ := by
  apply spec_bind (Examination.issue_classified assembly.«κατάλογος» receipt)
  intro checked classified
  apply checked_intake_preserves assembly stamp checked issued scope ?_ (by intros; exact capacity)
  intro evidence equal
  subst checked
  exact classified.1

end

/-- info: 'Ethos.Verification.Release.checked_intake_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_intake_exact

/-- info: 'Ethos.Verification.Release.checked_rejection_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_rejection_noop

/-- info: 'Ethos.Verification.Release.checked_vote_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_vote_replay

/-- info: 'Ethos.Verification.Release.checked_intake_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_intake_preserves

/-- info: 'Ethos.Verification.Release.classified_intake_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classified_intake_preserves

end Ethos.Verification.Release
