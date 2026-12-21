import Ethos.Verification.AssemblyCollect

open Aeneas Aeneas.Std Result WP ControlFlow
open Ethos.Verification.Gate Ethos.Verification.Ratification

namespace Ethos.Verification.Release

abbrev TalliedProposal := Proposal × U128 × Verdict
abbrev sourceAssemblyTally := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«ὄψις».«Ἐκκλησία».«κύρωσις»
abbrev sourceTallies := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«κυρώσεις_ἀφεθεισῶν»
abbrev sourceTalliesLoop := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«κυρώσεις_ἀφεθεισῶν_loop»
abbrev sourceBulk := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«λύειν»

noncomputable section
open Classical

def AssemblyTally (assembly : Assembly) (proposal : Proposal) (verdict : Verdict) : Prop :=
  Tallies assembly.«κατάλογος» assembly.«κανών»
    (selectedKeys assembly.«κατάλογος» proposal
      (ballotsAt assembly.«ὑποδοχή».progress (assembly.«κατάλογος», proposal))) proposal verdict

def TalliedAt (assembly : Assembly) (proposal : TimedProposal) (row : TalliedProposal) : Prop :=
  row.1 = proposal.1 ∧ row.2.1 = proposal.2 ∧ AssemblyTally assembly proposal.1 row.2.2

theorem assembly_tally (assembly : Assembly) (proposal : Proposal)
    (valid : GateInvariant assembly.«ὑποδοχή».progress) :
    sourceAssemblyTally assembly proposal ⦃ verdict => AssemblyTally assembly proposal verdict ⦄ := by
  obtain ⟨entries, queried, contents⟩ := spec_imp_exists
    (ballots_query assembly.«ὑποδοχή».progress (assembly.«κατάλογος», proposal))
  unfold sourceAssemblyTally ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«ὄψις».«Ἐκκλησία».«κύρωσις»
  simp only [ethos.minerva.metis.ideal.Ideal.progress, bind_tc_ok]
  unfold sourceBallots at queried
  rw [queried, bind_tc_ok]
  have issued := queried_issued assembly.«ὑποδοχή».progress (assembly.«κατάλογος», proposal) valid
  rw [← contents] at issued
  simpa only [AssemblyTally, contents] using slice_tally assembly.«κατάλογος» assembly.«κανών» proposal entries issued

private theorem tallies_nil (assembly : Assembly) (rows : alloc.vec.Vec TalliedProposal)
    (empty : alloc.vec.into_iter.IntoIter TimedProposal) (contents : empty.val = []) :
    sourceTalliesLoop empty assembly rows = ok rows := by
  obtain ⟨values, bound⟩ := empty
  dsimp only at contents
  subst values
  unfold sourceTalliesLoop ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«κυρώσεις_ἀφεθεισῶν_loop»
  rw [loop]
  simp [ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«κυρώσεις_ἀφεθεισῶν_loop».body,
    alloc.vec.into_iter.IteratorIntoIter.next]

private theorem tallies_cons (assembly : Assembly) (rows : alloc.vec.Vec TalliedProposal)
    (proposal : TimedProposal) (rest : List TimedProposal) (capacity : (proposal :: rest).length ≤ Usize.max) :
    sourceTalliesLoop ⟨proposal :: rest, capacity⟩ assembly rows = (do
      let verdict ← sourceAssemblyTally assembly proposal.1
      let extended ← alloc.vec.Vec.push rows (proposal.1, proposal.2, verdict)
      sourceTalliesLoop ⟨rest, by simp only [List.length_cons] at capacity; omega⟩ assembly extended) := by
  unfold sourceTalliesLoop ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«κυρώσεις_ἀφεθεισῶν_loop»
  rw [loop]
  simp only [ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«κυρώσεις_ἀφεθεισῶν_loop».body,
    alloc.vec.into_iter.IteratorIntoIter.next, bind_tc_ok]
  obtain ⟨proposalKey, stamp⟩ := proposal
  dsimp only
  unfold sourceAssemblyTally
  cases queried : ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«ὄψις».«Ἐκκλησία».«κύρωσις» assembly proposalKey with
  | fail error => simp [queried]
  | div => simp [queried]
  | ok verdict => cases pushed : alloc.vec.Vec.push rows (proposalKey, stamp, verdict) <;> simp [queried, pushed]

private theorem tallies_loop (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (proposals : alloc.vec.into_iter.IntoIter TimedProposal) (rows : alloc.vec.Vec TalliedProposal)
    (capacity : rows.val.length + proposals.val.length ≤ Usize.max) :
    sourceTalliesLoop proposals assembly rows ⦃ result => ∃ suffix,
      result.val = rows.val ++ suffix ∧ List.Forall₂ (TalliedAt assembly) proposals.val suffix ⦄ := by
  obtain ⟨proposals, bound⟩ := proposals
  induction proposals generalizing rows with
  | nil =>
    rw [tallies_nil assembly rows _ rfl]
    exact ⟨[], by simp, .nil⟩
  | cons proposal rest ih =>
    rw [tallies_cons]
    obtain ⟨verdict, queried, tally⟩ := spec_imp_exists (assembly_tally assembly proposal.1 valid)
    rw [queried, bind_tc_ok]
    obtain ⟨extended, pushed, contents⟩ := spec_imp_exists
      (alloc.vec.Vec.push_spec rows (proposal.1, proposal.2, verdict)
        (by simp only [List.length_cons] at capacity; omega))
    rw [pushed, bind_tc_ok]
    have space : extended.val.length + rest.length ≤ Usize.max := by
      rw [contents, List.length_append, List.length_singleton]
      simp only [List.length_cons] at capacity
      omega
    apply spec_mono (ih extended _ space)
    rintro result ⟨suffix, same, tallied⟩
    exact ⟨(proposal.1, proposal.2, verdict) :: suffix,
      by simpa [contents, List.append_assoc] using same, .cons ⟨rfl, rfl, tally⟩ tallied⟩

theorem final_tallies (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (proposals : alloc.vec.Vec TimedProposal) :
    sourceTallies assembly proposals ⦃ rows => List.Forall₂ (TalliedAt assembly) proposals.val rows.val ⦄ := by
  unfold sourceTallies ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«κυρώσεις_ἀφεθεισῶν»
  simp only [alloc.vec.IntoIteratorVec.into_iter, bind_tc_ok, alloc.vec.Vec.with_capacity]
  apply spec_mono (tallies_loop assembly valid proposals (alloc.vec.Vec.new _) (by simpa using proposals.property))
  rintro rows ⟨suffix, contents, tallied⟩
  simpa [contents] using tallied

theorem bulk_final (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1)) :
    sourceBulk assembly ⦃ rows next =>
      next.«κατάλογος» = assembly.«κατάλογος» ∧ next.«κανών» = assembly.«κανών» ∧
      ∃ witnesses, Trace assembly.«ὑποδοχή» witnesses next.«ὑποδοχή» ∧
        sourceRelease next.«ὑποδοχή» = ok (none, next.«ὑποδοχή») ∧
        TraceEffect assembly.«ὑποδοχή» next.«ὑποδοχή» witnesses 1 ∧
        List.Forall₂ (TalliedAt next) (witnesses.filterMap proposalOf) rows.val ∧
        ∀ event ∈ next.«ὑποδοχή».pending.val, ¬ Admitted next.«ὑποδοχή».progress event ⦄ := by
  unfold sourceBulk ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«λύειν»
  apply spec_bind (collect_releases assembly.«ὑποδοχή» valid issued room)
  rintro ⟨proposals, next⟩ ⟨witnesses, trace, stopped, contents, effect, quiet⟩
  apply spec_bind (final_tallies {assembly with «ὑποδοχή» := next} effect.valid proposals)
  intro rows tallied
  exact ⟨rfl, rfl, witnesses, trace, stopped, effect, by simpa [contents] using tallied, quiet⟩

theorem bulk_quiet (assembly : Assembly)
    (stopped : sourceRelease assembly.«ὑποδοχή» = ok (none, assembly.«ὑποδοχή»)) :
    sourceBulk assembly = ok (alloc.vec.Vec.new TalliedProposal, assembly) := by
  unfold sourceBulk ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«λύειν»
  have collected := collect_quiet assembly.«ὑποδοχή» stopped
  unfold sourceCollect at collected
  rw [collected, bind_tc_ok]
  have tallied : sourceTallies assembly (alloc.vec.Vec.new TimedProposal) =
      ok (alloc.vec.Vec.new TalliedProposal) := by
    unfold sourceTallies ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«Ἐκκλησία».«κυρώσεις_ἀφεθεισῶν»
    simp only [alloc.vec.IntoIteratorVec.into_iter, bind_tc_ok, alloc.vec.Vec.with_capacity]
    exact tallies_nil assembly _ _ rfl
  change (do
    let rows ← sourceTallies assembly (alloc.vec.Vec.new TimedProposal)
    ok (rows, assembly)) = _
  rw [tallied]
  rfl

theorem bulk_repeat (assembly : Assembly) (valid : GateInvariant assembly.«ὑποδοχή».progress)
    (issued : PendingIssued assembly.«ὑποδοχή»)
    (room : Room assembly.«ὑποδοχή».progress (assembly.«ὑποδοχή».pending.val.length + 1)) :
    sourceBulk assembly ⦃ _ next => sourceBulk next = ok (alloc.vec.Vec.new TalliedProposal, next) ⦄ := by
  apply spec_mono (bulk_final assembly valid issued room)
  rintro ⟨rows, next⟩ ⟨_, _, witnesses, _, stopped, _⟩
  exact bulk_quiet next stopped

end

/-- info: 'Ethos.Verification.Release.assembly_tally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assembly_tally

/-- info: 'Ethos.Verification.Release.final_tallies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms final_tallies

/-- info: 'Ethos.Verification.Release.bulk_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bulk_final

/-- info: 'Ethos.Verification.Release.bulk_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bulk_quiet

/-- info: 'Ethos.Verification.Release.bulk_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bulk_repeat

end Ethos.Verification.Release
