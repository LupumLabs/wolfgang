import Ethos.Verification.GateLookup
import Ethos.Verification.GateCompletion

open Aeneas Aeneas.Std Result ControlFlow WP
open Ethos.Verification.Ratification

namespace Ethos.Verification.Gate

abbrev voteBody := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ἔχει_ψῆφον_loop».body
abbrev sourceVoted := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ἔχει_ψῆφον»
abbrev sourceVote := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ψηφίζειν»
abbrev sourceStale := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως».Insts.«MinervaMetisGateGateΕἰσφερόμενονΠρόοδοςΚυρώσεως».stale
abbrev sourceDeliverable := ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως».Insts.«MinervaMetisGateGateΕἰσφερόμενονΠρόοδοςΚυρώσεως».deliverable

def evidenceContext (evidence : Evidence) : Context := (evidence.«κατάλογος», evidence.«πρότασις»)
def HasVote (state : Progress) (context : Context) (key : Key) : Prop :=
  ∃ evidence ∈ ballotsAt state context, evidence.«μερίς» = key

def Stale (state : Progress) : Input → Prop
  | .«Ἔνδοξον» evidence => HasVote state (evidenceContext evidence) evidence.«μερίς»
  | .«Πρότασις» catalogue proposal _ => (catalogue, proposal) ∈ state.«ἐπιτετελεσμέναι».val

noncomputable section
open Classical

theorem empty_queries : sourceEmpty ⦃ state => ∀ context,
    ballotsAt state context = [] ∧ context ∉ state.«ἐπιτετελεσμέναι».val ⦄ := by
  intro context
  exact ⟨rfl, List.not_mem_nil⟩

theorem vote_query (state : Progress) (context : Context) (key : Key) :
    sourceVoted state context.1 context.2 key = ok (decide (HasVote state context key)) := by
  have keys (a b : Key) : keyEq a b = ok (decide (a = b)) := by
    change ok (a == b) = _
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp)
  have body : ∀ (entries : Slice Evidence) index, voteBody key ⟨entries, index⟩ =
      if h : index < entries.val.length then
        ok (if entries.val[index].«μερίς» = key then done true else cont ⟨entries, index + 1⟩)
      else ok (done false) := by
    intro entries index
    unfold voteBody ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ἔχει_ψῆφον_loop».body
    by_cases remains : index < entries.val.length
    · have read : core.slice.iter.IteratorSliceIter.next ⟨entries, index⟩ =
          ok (some entries.val[index], ⟨entries, index + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next, remains]
        rfl
      rw [read, bind_tc_ok]
      simp only [ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«μερίς», keys, remains, ↓reduceDIte, bind_tc_ok, decide_eq_true_eq]
      split <;> simp_all
    · simp [core.slice.iter.IteratorSliceIter.next, remains]
  obtain ⟨entries, lookup, contents⟩ := spec_imp_exists (ballots_query state context)
  unfold sourceVoted ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ἔχει_ψῆφον»
  unfold sourceBallots at lookup
  rw [lookup, bind_tc_ok]
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok]
  unfold ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ἔχει_ψῆφον_loop»
  have run := slice_any (voteBody key) (fun evidence => decide (evidence.«μερίς» = key))
    (fun entries index => by simpa only [decide_eq_true_eq] using body entries index) entries 0
  rw [run]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [List.any_eq_true, contents, HasVote])

theorem stale_exact (state : Progress) (station : U32) (input : Input) :
    sourceStale state station input = ok (decide (Stale state input)) := by
  cases input with
  | «Ἔνδοξον» evidence =>
    change sourceVoted state evidence.«κατάλογος» evidence.«πρότασις» evidence.«μερίς» = _
    exact vote_query state (evidenceContext evidence) evidence.«μερίς»
  | «Πρότασις» catalogue proposal rule =>
    simp [sourceStale, ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως».Insts.«MinervaMetisGateGateΕἰσφερόμενονΠρόοδοςΚυρώσεως».stale, completion_query, Stale]

theorem duplicate_vote_noop (state : Progress) (evidence : Evidence)
    (seen : HasVote state (evidenceContext evidence) evidence.«μερίς») :
    sourceVote state evidence = ok state := by
  have query := vote_query state (evidenceContext evidence) evidence.«μερίς»
  unfold evidenceContext at seen
  unfold sourceVoted evidenceContext at query
  unfold sourceVote ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«πρόοδος».«ψῆφοι».«ΠρόοδοςΚυρώσεως».«ψηφίζειν»
  simp only [ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«κατάλογος»,
    ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«πρότασις»,
    ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«μερίς», bind_tc_ok,
    query, seen, decide_true, ↓reduceIte]

theorem stale_advance_noop (state : Progress) (station : U32) (input : Input)
    (seen : Stale state input) : sourceAdvance state station input = ok state := by
  cases input with
  | «Ἔνδοξον» evidence => exact duplicate_vote_noop state evidence seen
  | «Πρότασις» catalogue proposal rule => exact completed_noop state catalogue proposal seen

theorem completion_preserves_ballots (before after : Progress) (context query : Context)
    (updated : Completion before after context) : ballotsAt after query = ballotsAt before query := by
  simp [ballotsAt, bucketAt, updated.1]

theorem completed_not_deliverable (state : Progress) (context : Context) (rule : Rule) (station : U32)
    (seen : context ∈ state.«ἐπιτετελεσμέναι».val) :
    sourceDeliverable state station (.«Πρότασις» context.1 context.2 rule) = ok false := by
  unfold sourceDeliverable ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως».Insts.«MinervaMetisGateGateΕἰσφερόμενονΠρόοδοςΚυρώσεως».deliverable
  simp [completion_query, seen, bind_tc_ok]

theorem vote_deliverable (state : Progress) (station : U32) (evidence : Evidence) :
    sourceDeliverable state station (.«Ἔνδοξον» evidence) =
      ok (decide (¬ HasVote state (evidenceContext evidence) evidence.«μερίς»)) := by
  have query := vote_query state (evidenceContext evidence) evidence.«μερίς»
  unfold sourceVoted evidenceContext at query
  unfold sourceDeliverable ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως».Insts.«MinervaMetisGateGateΕἰσφερόμενονΠρόοδοςΚυρώσεως».deliverable
  simp [ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«κατάλογος»,
    ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«πρότασις»,
    ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«μερίς»,
    query, evidenceContext, bind_tc_ok]

theorem proposal_deliverable (state : Progress) (context : Context) (rule : Rule) (station : U32)
    (fresh : context ∉ state.«ἐπιτετελεσμέναι».val)
    (issued : IssuedAt context.1 context.2 (ballotsAt state context)) :
    sourceDeliverable state station (.«Πρότασις» context.1 context.2 rule) ⦃ ready => ready ↔
      rule.«κατώφλιον».val ≤ min U32.max
        ((selectedKeys context.1 context.2 (ballotsAt state context)).sum (weightUnit context.1 rule)) ∧
      rule.«ἐλάχιστοι_σοφοί».val ≤
        (selectedKeys context.1 context.2 (ballotsAt state context)).sum (wiseUnit context.1) ⦄ := by
  obtain ⟨entries, lookup, contents⟩ := spec_imp_exists (ballots_query state context)
  obtain ⟨verdict, counted, tally⟩ := spec_imp_exists
    (slice_tally context.1 rule context.2 entries (by simpa only [contents] using issued))
  unfold sourceDeliverable ethos.«ἦθος».«ἐπικύρωσις».«ἐκκλησία».«πύλη».«ΠύληΚυρώσεως».Insts.«MinervaMetisGateGateΕἰσφερόμενονΠρόοδοςΚυρώσεως».deliverable
  simp only [completion_query, fresh, decide_false, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  unfold sourceBallots at lookup
  unfold ratify sliceInput at counted
  rw [lookup, bind_tc_ok, counted, bind_tc_ok]
  simpa only [ethos.«ἦθος».«ἐπικύρωσις».«κανών».«κύρωσις».«Κύρωσις».impl.«κυρία», spec_ok, contents]
    using tally.accepted

end

/-- info: 'Ethos.Verification.Gate.empty_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_queries

/-- info: 'Ethos.Verification.Gate.vote_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_query

/-- info: 'Ethos.Verification.Gate.stale_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stale_exact

/-- info: 'Ethos.Verification.Gate.duplicate_vote_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms duplicate_vote_noop

/-- info: 'Ethos.Verification.Gate.stale_advance_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stale_advance_noop

/-- info: 'Ethos.Verification.Gate.completion_preserves_ballots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_preserves_ballots

/-- info: 'Ethos.Verification.Gate.completed_not_deliverable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completed_not_deliverable

/-- info: 'Ethos.Verification.Gate.vote_deliverable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_deliverable

/-- info: 'Ethos.Verification.Gate.proposal_deliverable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposal_deliverable

end Ethos.Verification.Gate
