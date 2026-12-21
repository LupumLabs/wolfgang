import Ethos.Verification.AssemblyNext

open Aeneas Aeneas.Std Result WP ControlFlow
open Ethos.Verification.Gate Ethos.Verification.Ratification

namespace Ethos.Verification.Release

abbrev TimedProposal := Proposal × U128
abbrev sourceCollect := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἀφεθεῖσαι_προτάσεις»
abbrev sourceCollectLoop := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἀφεθεῖσαι_προτάσεις_loop»

inductive ProposalTrace : State → List TimedProposal → State → Prop
  | quiet {before after : State} (run : NextTrace before none after) : ProposalTrace before [] after
  | step {before middle after : State} {proposal : TimedProposal} {rest : List TimedProposal}
      (run : NextTrace before (some proposal) middle) (tail : ProposalTrace middle rest after) :
      ProposalTrace before (proposal :: rest) after

private theorem prepend_vote {before middle after : State} {witness : Witness} {proposals : List TimedProposal}
    (run : sourceRelease before = ok (some witness, middle)) (vote : proposalOf witness = none)
    (tail : ProposalTrace middle proposals after) : ProposalTrace before proposals after := by
  cases tail with
  | quiet next => exact .quiet (.vote run vote next)
  | step next rest => exact .step (.vote run vote next) rest

theorem trace_projects (before after : State) (witnesses : List Witness)
    (trace : Trace before witnesses after) (stopped : sourceRelease after = ok (none, after)) :
    ProposalTrace before (witnesses.filterMap proposalOf) after := by
  induction trace with
  | empty state => exact .quiet (.quiet stopped)
  | @step before middle after witness rest run tail ih =>
    cases projected : proposalOf witness with
    | none => simpa [projected] using prepend_vote run projected (ih stopped)
    | some proposal => simpa [projected] using ProposalTrace.step (.proposal run projected) (ih stopped)

private theorem collect_unroll (state : State) (collected : alloc.vec.Vec TimedProposal) :
    sourceCollectLoop state collected = (do
      let (result, next) ← sourceNext state
      match result with
      | none => ok (collected, next)
      | some proposal =>
        let extended ← alloc.vec.Vec.push collected proposal
        sourceCollectLoop next extended) := by
  unfold sourceCollectLoop ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἀφεθεῖσαι_προτάσεις_loop»
  rw [loop]
  unfold ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἀφεθεῖσαι_προτάσεις_loop».body
  dsimp only
  unfold sourceNext
  cases run : ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«λύσις».«ἑπομένη_πρότασις» state with
  | fail error => rfl
  | div => rfl
  | ok pair =>
    obtain ⟨result, next⟩ := pair
    cases result with
    | none => rfl
    | some proposal => cases pushed : alloc.vec.Vec.push collected proposal <;> simp [pushed]

theorem collect_from_trace (before after : State) (proposals : List TimedProposal)
    (trace : ProposalTrace before proposals after) (collected : alloc.vec.Vec TimedProposal)
    (capacity : collected.val.length + proposals.length ≤ Usize.max) :
    sourceCollectLoop before collected ⦃ result next => result.val = collected.val ++ proposals ∧ next = after ⦄ := by
  induction trace generalizing collected with
  | quiet run =>
    rw [collect_unroll, next_from_trace _ _ _ run]
    simp
  | @step before middle after proposal rest run tail ih =>
    rw [collect_unroll, next_from_trace _ _ _ run]
    simp only [bind_tc_ok]
    change (do
      let extended ← alloc.vec.Vec.push collected proposal
      sourceCollectLoop middle extended) ⦃ result next =>
        result.val = collected.val ++ proposal :: rest ∧ next = after ⦄
    obtain ⟨extended, pushed, contents⟩ := spec_imp_exists
      (alloc.vec.Vec.push_spec collected proposal (by simp only [List.length_cons] at capacity; omega))
    rw [pushed, bind_tc_ok]
    have space : extended.val.length + rest.length ≤ Usize.max := by
      rw [contents, List.length_append, List.length_singleton]
      simp only [List.length_cons] at capacity
      omega
    apply spec_mono (ih extended space)
    rintro result ⟨same, final⟩
    exact ⟨by simpa [contents, List.append_assoc] using same, final⟩

theorem collect_releases (state : State) (valid : GateInvariant state.progress) (issued : PendingIssued state)
    (room : Room state.progress (state.pending.val.length + 1)) :
    sourceCollect state ⦃ proposals next => ∃ witnesses,
      Trace state witnesses next ∧ sourceRelease next = ok (none, next) ∧
      proposals.val = witnesses.filterMap proposalOf ∧ TraceEffect state next witnesses 1 ∧
      ∀ event ∈ next.pending.val, ¬ Admitted next.progress event ⦄ := by
  obtain ⟨witnesses, after, trace, stopped, bound, effect, quiet⟩ := drain_exists state valid issued room
  have projected := trace_projects state after witnesses trace stopped
  have capacity : (alloc.vec.Vec.new TimedProposal).val.length +
      (witnesses.filterMap proposalOf).length ≤ Usize.max := by
    have filtered := List.length_filterMap_le proposalOf witnesses
    have pending := state.pending.property
    simp only [List.length_nil, Nat.zero_add]
    omega
  apply spec_mono (collect_from_trace state after _ projected (alloc.vec.Vec.new _) capacity)
  rintro ⟨proposals, next⟩ ⟨contents, same⟩
  subst next
  exact ⟨witnesses, trace, stopped, by simpa [alloc.vec.Vec.new] using contents, effect, quiet⟩

theorem collect_quiet (state : State) (stopped : sourceRelease state = ok (none, state)) :
    sourceCollect state = ok (alloc.vec.Vec.new TimedProposal, state) := by
  obtain ⟨⟨proposals, next⟩, run, contents, same⟩ := spec_imp_exists
    (collect_from_trace state state [] (.quiet (.quiet stopped)) (alloc.vec.Vec.new TimedProposal)
      (by simp))
  have empty : proposals = alloc.vec.Vec.new TimedProposal := Subtype.ext (by simpa using contents)
  subst next
  subst proposals
  exact run

/-- info: 'Ethos.Verification.Release.trace_projects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trace_projects

/-- info: 'Ethos.Verification.Release.collect_from_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms collect_from_trace

/-- info: 'Ethos.Verification.Release.collect_releases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms collect_releases

/-- info: 'Ethos.Verification.Release.collect_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms collect_quiet

end Ethos.Verification.Release
