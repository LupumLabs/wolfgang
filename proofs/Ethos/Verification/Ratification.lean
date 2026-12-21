import Count.Funs

open Aeneas Aeneas.Std Result

namespace Ethos.Verification.Ratification

abbrev Key := ethos.«ἦθος».«σφραγίς».«κλεῖδες».«δημοσία».«ΔημοσίαΚλείς»
abbrev Evidence := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον»
abbrev Rule := ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«ΚανὼνΚυρώσεως»
abbrev Count := ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως»
abbrev step := ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως».«προσάγειν»

private theorem contains_eq (keys : Slice Key) (key : Key) :
    core.slice.Slice.contains
      ethos.«ἦθος».«σφραγίς».«κλεῖδες».«δημοσία».«ΔημοσίαΚλείς».Insts.«CoreCmpPartialEqΔημοσίαΚλείς»
      keys key = ok (keys.val.contains key) := by
  change List.anyM (fun k => ok (key == k)) keys.val = _
  induction keys.val with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.anyM_cons, bind_tc_ok, List.contains_cons]
    rw [ih]
    by_cases h : key = k
    · simp [h]
      rfl
    · simp [h]

theorem duplicate_noop (state : Count) (rule : Rule) (evidence : Evidence)
    (seen : evidence.«μερίς» ∈ state.«μερίδες».val) :
    step state rule evidence = ok state := by
  unfold step ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως».«προσάγειν»
  simp only [ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«μερίς»,
    bind_tc_ok, contains_eq]
  simp [alloc.vec.Vec.deref, seen]

abbrev Tier := ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Τάξις»
abbrev empty := ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως».«κενή»
abbrev verdict := ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως».«κύρωσις»

def Invariant (state : Count) : Prop :=
  state.«μερίδες».val.Nodup ∧
    state.«σοφοί».val + state.«πολλοί».val = state.«μερίδες».val.length

private theorem saturating_add_val (left right : Std.U32) :
    (core.num.U32.saturating_add left right).val =
      min Std.U32.max (left.val + right.val) := by
  have leftBound := left.hBounds
  have rightBound := right.hBounds
  change (UScalar.saturating_add left right).val = _
  simp only [UScalar.saturating_add, UScalar.max_def, UScalar.val] at *
  rw [BitVec.toNat_ofNat]
  simp only [UScalarTy.numBits, Std.U32.max, Std.U32.numBits] at *
  omega

theorem empty_invariant : empty ⦃ state => Invariant state ∧ state.«βάρος».val = 0 ⦄ := by
  simp [empty, ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως».«κενή»,
    Invariant, alloc.vec.Vec.new, WP.spec_ok]

def Fresh (state : Count) (rule : Rule) (evidence : Evidence) (next : Count) : Prop :=
  next.«μερίδες».val = state.«μερίδες».val ++ [evidence.«μερίς»] ∧
    match evidence.«τάξις» with
    | .«Σοφός» => next.«σοφοί».val = state.«σοφοί».val + 1 ∧
        next.«πολλοί» = state.«πολλοί» ∧
        next.«βάρος».val = min Std.U32.max (state.«βάρος».val + rule.«βάρος_σοφοῦ».val)
    | .«ΕἷςΤῶνΠολλῶν» => next.«πολλοί».val = state.«πολλοί».val + 1 ∧
        next.«σοφοί» = state.«σοφοί» ∧
        next.«βάρος».val = min Std.U32.max (state.«βάρος».val + rule.«βάρος_πολλῶν».val)

theorem fresh_step (state : Count) (rule : Rule) (evidence : Evidence)
    (fresh : evidence.«μερίς» ∉ state.«μερίδες».val)
    (capacity : state.«μερίδες».val.length < Std.Usize.max)
    (counted : state.«σοφοί».val + state.«πολλοί».val = state.«μερίδες».val.length) :
    step state rule evidence ⦃ next => Fresh state rule evidence next ⦄ := by
  have wiseBound : state.«σοφοί».val + 1 ≤ Std.Usize.max := by omega
  have manyBound : state.«πολλοί».val + 1 ≤ Std.Usize.max := by omega
  have absent : state.«μερίδες».val.contains evidence.«μερίς» = false := by simp [fresh]
  unfold step ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως».«προσάγειν»
  simp only [ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«μερίς»,
    bind_tc_ok, contains_eq, alloc.vec.Vec.deref]
  simp only [absent, Bool.false_eq_true, ite_false]
  step as ⟨keys, keys_eq⟩
  simp only [ethos.«ἦθος».«ἐπικύρωσις».«κατάλογος».«ἔνδοξον».«Ἔνδοξον».impl.«τάξις», bind_tc_ok]
  cases tier : evidence.«τάξις»
  all_goals
    step as ⟨count, count_eq⟩
    simp [lift, bind_tc_ok, WP.spec_ok, Fresh, tier, keys_eq, count_eq, saturating_add_val]

theorem fresh_invariant (state next : Count) (rule : Rule) (evidence : Evidence)
    (valid : Invariant state) (fresh : evidence.«μερίς» ∉ state.«μερίδες».val)
    (added : Fresh state rule evidence next) : Invariant next := by
  obtain ⟨keys, counted⟩ := valid
  obtain ⟨members, counts⟩ := added
  constructor
  · rw [members]
    apply List.nodup_append.mpr
    refine ⟨keys, by simp, ?_⟩
    intro key member other singleton equal
    have same : other = evidence.«μερίς» := List.mem_singleton.mp singleton
    exact fresh (same ▸ equal ▸ member)
  · rw [members, List.length_append, List.length_singleton]
    cases tier : evidence.«τάξις» <;> simp only [tier] at counts
    all_goals obtain ⟨increased, unchanged, _⟩ := counts
    all_goals rw [increased, unchanged]; omega

def Advances (state next : Count) : Prop :=
  (∀ key ∈ state.«μερίδες».val, key ∈ next.«μερίδες».val) ∧
    state.«σοφοί».val ≤ next.«σοφοί».val ∧
    state.«πολλοί».val ≤ next.«πολλοί».val ∧
    state.«βάρος».val ≤ next.«βάρος».val

theorem step_preserves (state : Count) (rule : Rule) (evidence : Evidence)
    (valid : Invariant state) (capacity : state.«μερίδες».val.length < Std.Usize.max) :
    step state rule evidence ⦃ next => Invariant next ∧ Advances state next ⦄ := by
  by_cases seen : evidence.«μερίς» ∈ state.«μερίδες».val
  · rw [duplicate_noop state rule evidence seen]
    simpa [WP.spec_ok, Advances] using valid
  · apply WP.spec_mono (fresh_step state rule evidence seen capacity valid.2)
    intro next added
    refine ⟨fresh_invariant state next rule evidence valid seen added, ?_⟩
    obtain ⟨members, counts⟩ := added
    refine ⟨?_, ?_⟩
    · intro key member
      rw [members]
      exact List.mem_append_left _ member
    · have bound : state.«βάρος».val ≤ Std.U32.max := by
        have bounds := state.«βάρος».hBounds
        simp only [Std.U32.max, Std.U32.numBits, UScalarTy.numBits] at *
        omega
      cases tier : evidence.«τάξις» <;> simp only [tier] at counts
      all_goals obtain ⟨increased, unchanged, weight⟩ := counts
      all_goals simp [increased, unchanged, weight, bound]

theorem replay_idempotent (state : Count) (rule : Rule) (evidence : Evidence)
    (valid : Invariant state) (capacity : state.«μερίδες».val.length < Std.Usize.max) :
    (do let next ← step state rule evidence; step next rule evidence) =
      step state rule evidence := by
  by_cases seen : evidence.«μερίς» ∈ state.«μερίδες».val
  · simp [duplicate_noop state rule evidence seen, bind_tc_ok]
  · obtain ⟨next, run, added⟩ :=
      WP.spec_imp_exists (fresh_step state rule evidence seen capacity valid.2)
    have member : evidence.«μερίς» ∈ next.«μερίδες».val := by simp [added.1]
    rw [run]
    simp [bind_tc_ok, duplicate_noop next rule evidence member]

abbrev Proposal := ethos.«ἦθος».«σφραγίς».«σημεῖον».«Σφραγίς»
abbrev Verdict := ethos.«ἦθος».«ἐπικύρωσις».«κανών».«κύρωσις».«Κύρωσις»

def Projects (state : Count) (rule : Rule) (proposal : Proposal) (result : Verdict) : Prop :=
  result.«πρότασις» = proposal ∧ result.«βάρος» = state.«βάρος» ∧
    result.«σοφοί» = state.«σοφοί» ∧ result.«πολλοί» = state.«πολλοί» ∧
    (result.«κυρία» = true ↔ rule.«κατώφλιον».val ≤ state.«βάρος».val ∧
      rule.«ἐλάχιστοι_σοφοί».val ≤ state.«σοφοί».val)

theorem verdict_exact (state : Count) (rule : Rule) (proposal : Proposal) :
    verdict state rule proposal ⦃ result => Projects state rule proposal result ⦄ := by
  unfold verdict ethos.«ἦθος».«ἐπικύρωσις».«κανών».«πυρήν».«μέτρησις».«ΜέτρησιςΚυρώσεως».«κύρωσις»
  split <;> simp_all [bind_tc_ok, ethos.«ἦθος».«ἐπικύρωσις».«κανών».«κύρωσις».«Κύρωσις».«νέα»,
    WP.spec_ok, Projects]

theorem accepted_stays_accepted (state : Count) (rule : Rule) (evidence : Evidence)
    (proposal : Proposal) (valid : Invariant state)
    (capacity : state.«μερίδες».val.length < Std.Usize.max)
    (weight : rule.«κατώφλιον».val ≤ state.«βάρος».val)
    (wise : rule.«ἐλάχιστοι_σοφοί».val ≤ state.«σοφοί».val) :
    (do let next ← step state rule evidence; verdict next rule proposal)
      ⦃ result => result.«κυρία» = true ⦄ := by
  obtain ⟨next, run, _, advance⟩ :=
    WP.spec_imp_exists (step_preserves state rule evidence valid capacity)
  rw [run, bind_tc_ok]
  apply WP.spec_mono (verdict_exact next rule proposal)
  intro result projection
  apply projection.2.2.2.2.mpr
  exact ⟨Nat.le_trans weight advance.2.2.2, Nat.le_trans wise advance.2.1⟩

/-- info: 'Ethos.Verification.Ratification.duplicate_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms duplicate_noop

/-- info: 'Ethos.Verification.Ratification.empty_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_invariant

/-- info: 'Ethos.Verification.Ratification.fresh_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fresh_step

/-- info: 'Ethos.Verification.Ratification.fresh_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fresh_invariant

/-- info: 'Ethos.Verification.Ratification.step_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_preserves

/-- info: 'Ethos.Verification.Ratification.replay_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_idempotent

/-- info: 'Ethos.Verification.Ratification.verdict_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verdict_exact

/-- info: 'Ethos.Verification.Ratification.accepted_stays_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepted_stays_accepted

end Ethos.Verification.Ratification
