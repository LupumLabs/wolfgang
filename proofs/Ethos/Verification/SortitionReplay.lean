import Std

/-!
Pure replay of a draw by lot. The input list is chronological, first bit first.
A position is an index in one fixed, precommitted roster. The results below
hold for every transcript. They do not require a probability distribution.
Interpreting winner counts as chances requires independent fair bits conditional
on the committed draw and ordered roster. Publication must account for pending
draws and for outcomes without selective suppression or replacement. Replay
checks the supplied transcript. Entropy provenance and publication coverage are
external premises.
-/

namespace Ethos.Verification.SortitionReplay

inductive State where
  | pending (width code : Nat)
  | won (index : Nat)
  deriving DecidableEq, Repr

def Valid (m : Nat) : State → Prop
  | .pending width code => code < width ∧ width < m
  | .won index => index < m

def initial (m : Nat) : State :=
  if m = 1 then .won 0 else .pending 1 0

def step (m : Nat) (s : State) (bit : Bool) : State :=
  match s with
  | .won i => .won i
  | .pending width code =>
    let v := width + width
    let c := code + code + bit.toNat
    if v < m then .pending v c
    else if c < m then .won c
    else .pending (v - m) (c - m)

theorem initial_valid {m : Nat} (positive : 0 < m) : Valid m (initial m) := by
  by_cases h : m = 1 <;> simp [initial, Valid, h] <;> omega

theorem step_valid {m : Nat} {s : State} (h : Valid m s) (b : Bool) :
    Valid m (step m s b) := by
  cases s with
  | won i => exact h
  | pending width code =>
    obtain ⟨hc, hw⟩ := h
    have bound : code + code + b.toNat < width + width := by
      cases b <;> simp <;> omega
    simp only [step]
    split
    · exact ⟨bound, by omega⟩
    · split
      · assumption
      · show _ < _ ∧ _ < _
        omega

def replayFrom (m : Nat) : State → List Bool → State
  | s, [] => s
  | s, b :: bs => replayFrom m (step m s b) bs

def consumedFrom (m : Nat) : State → List Bool → Nat
  | _, [] => 0
  | .won _, _ :: _ => 0
  | .pending w c, b :: bs =>
    consumedFrom m (step m (.pending w c) b) bs + 1

@[simp] theorem replay_won (m i : Nat) (bs : List Bool) :
    replayFrom m (.won i) bs = .won i := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

@[simp] theorem consumed_won (m i : Nat) (bs : List Bool) :
    consumedFrom m (.won i) bs = 0 := by cases bs <;> rfl

theorem replay_valid {m : Nat} {s : State} (h : Valid m s) (bits : List Bool) :
    Valid m (replayFrom m s bits) := by
  induction bits generalizing s with
  | nil => exact h
  | cons b bs ih => exact ih (step_valid h b)

theorem replay_append (m : Nat) (s : State) (xs ys : List Bool) :
    replayFrom m s (xs ++ ys) = replayFrom m (replayFrom m s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih => exact ih (step m s b)

theorem consumed_append (m : Nat) (s : State) (xs ys : List Bool) :
    consumedFrom m s (xs ++ ys) =
      consumedFrom m s xs + consumedFrom m (replayFrom m s xs) ys := by
  induction xs generalizing s with
  | nil => simp [consumedFrom, replayFrom]
  | cons b xs ih =>
    cases s with
    | won i => simp
    | pending w c =>
      simp only [List.cons_append, consumedFrom, replayFrom]
      rw [ih]
      omega

theorem consumed_le_length (m : Nat) (s : State) (bs : List Bool) :
    consumedFrom m s bs ≤ bs.length := by
  induction bs generalizing s with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    cases s with
    | won i => simp
    | pending w c => exact Nat.succ_le_succ (ih (step m (.pending w c) b))

theorem replay_take_consumed (m : Nat) (s : State) (bs : List Bool) :
    replayFrom m s (bs.take (consumedFrom m s bs)) = replayFrom m s bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases s with
    | won i => simp
    | pending w c => exact ih (step m (.pending w c) b)

theorem consumed_take_consumed (m : Nat) (s : State) (bs : List Bool) :
    consumedFrom m s (bs.take (consumedFrom m s bs)) = consumedFrom m s bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases s with
    | won i => simp
    | pending w c => exact congrArg (· + 1) (ih (step m (.pending w c) b))

/-- Each prefix strictly shorter than the consumed count still has a pending state. -/
theorem shorter_pending (m : Nat) (s : State) (bs : List Bool) {k : Nat}
    (shorter : k < consumedFrom m s bs) :
    ∃ width code, replayFrom m s (bs.take k) = .pending width code := by
  induction bs generalizing s k with
  | nil => simp [consumedFrom] at shorter
  | cons b bs ih =>
    cases s with
    | won i => simp at shorter
    | pending w c =>
      cases k with
      | zero => exact ⟨w,c,rfl⟩
      | succ k =>
        exact ih (step m (.pending w c) b) (Nat.lt_of_succ_lt_succ shorter)

theorem pending_consumes_all (m : Nat) (s : State) (bs : List Bool) {width code : Nat}
    (pending : replayFrom m s bs = .pending width code) : consumedFrom m s bs = bs.length := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases s with
    | won i => simp at pending
    | pending w c => exact congrArg (· + 1) (ih (step m (.pending w c) b) pending)

theorem winner_suffix {m i : Nat} {s : State} {xs : List Bool}
    (h : replayFrom m s xs = .won i) (ys : List Bool) :
    replayFrom m s (xs ++ ys) = .won i ∧ consumedFrom m s (xs ++ ys) = consumedFrom m s xs := by
  simp [replay_append,consumed_append,h]

/-- A winner appears on exactly the prefixes at least as long as the
    consumed transcript. The consumed count is its first occurrence. -/
theorem winner_on_prefix_iff {m i : Nat} {s : State} {bs : List Bool}
    (won : replayFrom m s bs = .won i) (k : Nat) :
    replayFrom m s (bs.take k) = .won i ↔ consumedFrom m s bs ≤ k := by
  constructor
  · intro hk
    by_cases h : consumedFrom m s bs ≤ k
    · exact h
    · have lt : k < consumedFrom m s bs := by omega
      obtain ⟨_,_,pending⟩ := shorter_pending m s bs lt
      rw [hk] at pending
      contradiction
  · intro hk
    have first := (replay_take_consumed m s bs).trans won
    have add : consumedFrom m s bs + (k - consumedFrom m s bs) = k := by omega
    rw [← add, List.take_add]
    exact (winner_suffix first _).1

/-- Concatenation of input chunks concatenates precisely their consumed parts. -/
theorem consumed_prefix_append (m : Nat) (s : State) (xs ys : List Bool) :
    (xs ++ ys).take (consumedFrom m s (xs ++ ys)) =
    xs.take (consumedFrom m s xs) ++ ys.take (consumedFrom m (replayFrom m s xs) ys) := by
  rw [consumed_append]
  cases h : replayFrom m s xs with
  | pending w c =>
    rw [pending_consumes_all m s xs h, List.take_length_add_append, List.take_length]
  | won i =>
    simp [List.take_append_of_le_length (consumed_le_length m s xs)]

/-- Pure verification of an exact consumed transcript against its claimed end.
    A caller separately binds the start to its expected draw and roster. -/
def checkFrom (m : Nat) (s : State) (bits : List Bool) (claimed : State) : Bool :=
  decide (replayFrom m s bits = claimed ∧ consumedFrom m s bits = bits.length)

theorem check_iff (m : Nat) (s : State) (bs : List Bool) (claimed : State) :
    checkFrom m s bs claimed = true ↔
      replayFrom m s bs = claimed ∧ consumedFrom m s bs = bs.length := by simp [checkFrom]

theorem check_consumed (m : Nat) (s : State) (bs : List Bool) :
    checkFrom m s (bs.take (consumedFrom m s bs)) (replayFrom m s bs) = true := by
  apply (check_iff ..).2
  exact ⟨replay_take_consumed .., by
    rw [consumed_take_consumed, List.length_take, Nat.min_eq_left (consumed_le_length m s bs)]⟩

/-- A suffix after a win leaves the decoded index alone, but cannot be
    presented to the verifier as part of the consumed transcript. -/
theorem check_rejects_suffix {m i : Nat} {s : State} {xs : List Bool}
    (won : replayFrom m s xs = .won i) (b : Bool) (ys : List Bool) (claimed : State) :
    checkFrom m s (xs ++ b :: ys) claimed = false := by
  have e := (winner_suffix won (b :: ys)).2
  have bound := consumed_le_length m s xs
  have bad : consumedFrom m s (xs ++ b :: ys) ≠ (xs ++ b :: ys).length := by
    simp only [e, List.length_append, List.length_cons]
    omega
  apply decide_eq_false
  intro eqs
  exact bad eqs.2

/-- The order is part of this draw's meaning. Distinct entries grant one
    position to each listed identity. Eligibility and how the draw identifier
    was assigned are inputs to this model. -/
structure Draw (δ : Type u) (α : Type v) where
  id : δ
  roster : List α
  nonempty : 0 < roster.length
  distinct : roster.Nodup

/-- The index binds the complete draw value. The field proofs witness an
    exact replay from its own start. -/
structure Checkpoint {δ : Type u} {α : Type v} (d : Draw δ α) where
  private mk ::
  state : State
  consumed : List Bool
  replayed : replayFrom d.roster.length (initial d.roster.length) consumed = state
  canonical : consumedFrom d.roster.length (initial d.roster.length) consumed = consumed.length

namespace Checkpoint

variable {δ : Type u} {α : Type v} {d : Draw δ α}

def start (d : Draw δ α) : Checkpoint d :=
  ⟨initial d.roster.length, [], rfl, rfl⟩

def resume (cp : Checkpoint d) (bits : List Bool) : Checkpoint d :=
  let m := d.roster.length
  let k := consumedFrom m cp.state bits
  ⟨replayFrom m cp.state bits, cp.consumed ++ bits.take k, by
    rw [replay_append, cp.replayed, replay_take_consumed], by
    rw [consumed_append, cp.replayed, cp.canonical, consumed_take_consumed, List.length_append,
      List.length_take, Nat.min_eq_left (consumed_le_length m cp.state bits)]⟩

theorem valid (cp : Checkpoint d) : Valid d.roster.length cp.state := by
  rw [← cp.replayed]
  exact replay_valid (initial_valid d.nonempty) cp.consumed

private theorem same_fields {a b : Checkpoint d}
    (hs : a.state = b.state) (hp : a.consumed = b.consumed) : a = b := by
  cases a; cases b; congr

/-- Equality covers the precise archived bit prefix as well as the state. -/
theorem resume_append (cp : Checkpoint d) (xs ys : List Bool) :
    (cp.resume xs).resume ys = cp.resume (xs ++ ys) := by
  apply same_fields
  · exact (replay_append d.roster.length cp.state xs ys).symm
  · change (cp.consumed ++ _) ++ _ = cp.consumed ++ _
    rw [List.append_assoc,consumed_prefix_append]
    rfl

/-- The archived prefix reconstructs the entire checkpoint from its own draw. -/
theorem reconstruct (cp : Checkpoint d) : (start d).resume cp.consumed = cp := by
  apply same_fields
  · exact cp.replayed
  · change [] ++ cp.consumed.take (consumedFrom _ (initial _) cp.consumed) = cp.consumed
    simp [cp.canonical]

def winner? (cp : Checkpoint d) : Option α :=
  match cp.state with
  | .pending .. => none
  | .won i => d.roster[i]?

theorem winner_lookup {cp : Checkpoint d} {i : Nat} (h : cp.state = .won i) :
    ∃ hi : i < d.roster.length, cp.winner? = some (d.roster[i]'hi) := by
  have hi := cp.valid
  rw [h] at hi
  exact ⟨hi, by simp [winner?,h,List.getElem?_eq_getElem hi]⟩

end Checkpoint

/-- The checker receives an expected draw independently of the submission.
    Equality checks the supplied identity and exact ordered roster. The
    provenance and prior commitment of the expected draw are external. -/
def accepts {δ : Type u} {α : Type v} [DecidableEq δ] [DecidableEq α]
    (expected : Draw δ α) (claimedId : δ) (claimedRoster : List α)
    (bits : List Bool) (claimed : State) : Bool :=
  decide (claimedId = expected.id ∧ claimedRoster = expected.roster) &&
    checkFrom expected.roster.length (initial expected.roster.length) bits claimed

theorem accepts_iff {δ : Type u} {α : Type v} [DecidableEq δ] [DecidableEq α]
    (expected : Draw δ α) (claimedId : δ) (claimedRoster : List α)
    (bits : List Bool) (claimed : State) :
    accepts expected claimedId claimedRoster bits claimed = true ↔
      claimedId = expected.id ∧ claimedRoster = expected.roster ∧
      replayFrom expected.roster.length (initial expected.roster.length) bits = claimed ∧
      consumedFrom expected.roster.length (initial expected.roster.length) bits = bits.length := by
  simp [accepts,check_iff,and_assoc]

theorem checkpoint_accepted {δ : Type u} {α : Type v} [DecidableEq δ] [DecidableEq α]
    {d : Draw δ α} (cp : Checkpoint d) :
    accepts d d.id d.roster cp.consumed cp.state = true :=
  (accepts_iff ..).2 ⟨rfl,rfl,cp.replayed,cp.canonical⟩

/-- The test records every transition, including the recycled all-ones prefix. -/
theorem three_way_trace :
    initial 3 = .pending 1 0 ∧
    replayFrom 3 (initial 3) [true] = .pending 2 1 ∧
    replayFrom 3 (initial 3) [true,true] = .pending 1 0 ∧
    replayFrom 3 (initial 3) [true,true,false] = .pending 2 0 ∧
    replayFrom 3 (initial 3) [true,true,false,true] = .won 1 ∧
    consumedFrom 3 (initial 3) [true,true,false,true,false] = 4 := by decide

theorem singleton_trace (bs : List Bool) :
    replayFrom 1 (initial 1) bs = .won 0 ∧ consumedFrom 1 (initial 1) bs = 0 := by
  simp [initial]

private def fixtureDraw : Draw Nat Nat := ⟨7,[10,20,30],by decide,by decide⟩

theorem admission_controls :
    accepts fixtureDraw 7 [10,20,30] [true,true,false,true] (.won 1) = true ∧
    accepts fixtureDraw 7 [10,20,30] [true,true] (.pending 1 0) = true ∧
    accepts fixtureDraw 7 [10,20,30] [true,true,false,true,false] (.won 1) = false ∧
    accepts fixtureDraw 8 [10,20,30] [true,true,false,true] (.won 1) = false ∧
    accepts fixtureDraw 7 [30,20,10] [true,true,false,true] (.won 1) = false ∧
    accepts fixtureDraw 7 [10,20,30] [true,true,false,true] (.won 0) = false := by decide

/-- info: 'Ethos.Verification.SortitionReplay.initial_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms initial_valid
/-- info: 'Ethos.Verification.SortitionReplay.step_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_valid
/-- info: 'Ethos.Verification.SortitionReplay.replay_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_valid
/-- info: 'Ethos.Verification.SortitionReplay.replay_append' does not depend on any axioms -/
#guard_msgs in
#print axioms replay_append
/-- info: 'Ethos.Verification.SortitionReplay.consumed_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms consumed_append
/-- info: 'Ethos.Verification.SortitionReplay.consumed_le_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms consumed_le_length
/-- info: 'Ethos.Verification.SortitionReplay.replay_take_consumed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms replay_take_consumed
/-- info: 'Ethos.Verification.SortitionReplay.consumed_take_consumed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms consumed_take_consumed
/-- info: 'Ethos.Verification.SortitionReplay.shorter_pending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms shorter_pending
/-- info: 'Ethos.Verification.SortitionReplay.pending_consumes_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pending_consumes_all
/-- info: 'Ethos.Verification.SortitionReplay.winner_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms winner_suffix
/-- info: 'Ethos.Verification.SortitionReplay.winner_on_prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms winner_on_prefix_iff
/-- info: 'Ethos.Verification.SortitionReplay.consumed_prefix_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms consumed_prefix_append
/-- info: 'Ethos.Verification.SortitionReplay.check_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms check_iff
/-- info: 'Ethos.Verification.SortitionReplay.check_consumed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms check_consumed
/-- info: 'Ethos.Verification.SortitionReplay.check_rejects_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check_rejects_suffix
/-- info: 'Ethos.Verification.SortitionReplay.Checkpoint.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Checkpoint.valid
/-- info: 'Ethos.Verification.SortitionReplay.Checkpoint.resume_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Checkpoint.resume_append
/-- info: 'Ethos.Verification.SortitionReplay.Checkpoint.reconstruct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Checkpoint.reconstruct
/-- info: 'Ethos.Verification.SortitionReplay.Checkpoint.winner_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Checkpoint.winner_lookup
/-- info: 'Ethos.Verification.SortitionReplay.accepts_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms accepts_iff
/-- info: 'Ethos.Verification.SortitionReplay.checkpoint_accepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms checkpoint_accepted
/-- info: 'Ethos.Verification.SortitionReplay.three_way_trace' does not depend on any axioms -/
#guard_msgs in
#print axioms three_way_trace
/-- info: 'Ethos.Verification.SortitionReplay.singleton_trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms singleton_trace
/-- info: 'Ethos.Verification.SortitionReplay.admission_controls' does not depend on any axioms -/
#guard_msgs in
#print axioms admission_controls

end Ethos.Verification.SortitionReplay

/-! Arithmetic characterization of the actual replay machine.
    The complemented binary value counts a word's distance from the largest
    bit word of its length. All terminal and pending words are covered. -/
namespace Ethos.Verification.SortitionReplay
namespace Residual

def gapStep (gap : Nat) (b : Bool) := gap + gap + (!b).toNat
def residualStep (m r : Nat) := if r+r < m then r+r else r+r-m

def Matches (r gap : Nat) : State → Prop
  | .pending w c => w = r ∧ c + gap + 1 = r
  | .won _ => r ≤ gap

theorem residual_mod (m r : Nat) (hr : r < m) :
    residualStep m r = (r+r)%m := by
  unfold residualStep
  split <;> rename_i h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (by omega : r+r ≥ m),Nat.mod_eq_of_lt (by omega : r+r-m < m)]

theorem step_matches {m r gap : Nat} {s : State} (h : Matches r gap s) (b : Bool) :
    Matches (residualStep m r) (gapStep gap b) (step m s b) := by
  cases s with
  | won i =>
    change r ≤ gap at h
    cases b <;> simp [Matches,step,gapStep,residualStep] <;> split <;> omega
  | pending w c =>
    obtain ⟨rfl,hc⟩ := h
    by_cases hv : w+w < m
    · simp only [step,residualStep,if_pos hv,Matches,true_and]
      cases b <;> simp [gapStep] <;> omega
    · by_cases hn : c+c+b.toNat < m
      · simp only [step,residualStep,if_neg hv,if_pos hn,Matches]
        cases b <;> simp [gapStep] at * <;> omega
      · simp only [step,residualStep,if_neg hv,if_neg hn,Matches,true_and]
        cases b <;> simp [gapStep] at * <;> omega

theorem track {m k gap : Nat} {s : State} (hm : 0 < m)
    (h : Matches ((2^k)%m) gap s) (bs : List Bool) :
    Matches ((2^(k+bs.length))%m) (bs.foldl gapStep gap) (replayFrom m s bs) := by
  induction bs generalizing k gap s with
  | nil => simpa [replayFrom] using h
  | cons b bs ih =>
    have hstep := step_matches (m := m) h b
    have next : (2^(k+1))%m = residualStep m ((2^k)%m) := by
      rw [residual_mod _ _ (Nat.mod_lt _ hm),Nat.pow_succ,Nat.mul_two]
      exact Nat.add_mod _ _ _
    rw [← next] at hstep
    have nextBits := ih hstep
    change Matches (2 ^ (k + (bs.length + 1)) % m) (bs.foldl gapStep (gapStep gap b)) _
    rw [show k + (bs.length + 1) = (k+1)+bs.length by omega]
    exact nextBits

theorem initial_matches {m : Nat} (hm : 0 < m) : Matches ((2^0)%m) 0 (initial m) := by
  by_cases h : m = 1
  · simp [h, Matches, initial]
  · simp [h, Matches, initial, Nat.mod_eq_of_lt (by omega : 1 < m)]

/-- A pending word is exactly one of the final (2^length % m) binary
    values. It carries its width and unique surviving code. -/
theorem pending_exact {m : Nat} (hm : 0 < m) (bs : List Bool) :
    let r := (2^bs.length)%m
    let g := bs.foldl gapStep 0
    (∃ w c, replayFrom m (initial m) bs = .pending w c) ↔ g < r := by
  have hh := track (m := m) (k := 0) (gap := 0) hm (initial_matches hm) bs
  simp only [Nat.zero_add] at hh
  cases hs : replayFrom m (initial m) bs with
  | won i =>
    rw [hs] at hh
    simp only [Matches] at hh
    simp only [reduceCtorEq,exists_false, false_iff]
    omega
  | pending w c =>
    rw [hs] at hh
    obtain ⟨_,eq⟩ := hh
    constructor
    · intro _; omega
    · intro _; exact ⟨w,c,rfl⟩

/-- info: 'Ethos.Verification.SortitionReplay.Residual.step_matches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_matches
/-- info: 'Ethos.Verification.SortitionReplay.Residual.track' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms track
/-- info: 'Ethos.Verification.SortitionReplay.Residual.pending_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pending_exact
end Residual
end Ethos.Verification.SortitionReplay

namespace Ethos.Verification.SortitionReplay
namespace Residual

def valueStep (v : Nat) (b : Bool) := v + v + b.toNat
def binaryValue (bits : List Bool) := bits.foldl valueStep 0

private theorem binaryValue_append_bit (xs : List Bool) (b : Bool) :
    binaryValue (xs ++ [b]) = valueStep (binaryValue xs) b := by
  simp [binaryValue, List.foldl_append]

private theorem value_gap_from {k v g : Nat} (h : v + g + 1 = 2^k) (bs : List Bool) :
    bs.foldl valueStep v + bs.foldl gapStep g + 1 = 2^(k + bs.length) := by
  induction bs generalizing k v g with
  | nil => simpa using h
  | cons b bs ih =>
    have hn : valueStep v b + gapStep g b + 1 = 2^(k+1) := by
      rw [Nat.pow_succ,Nat.mul_two]
      cases b <;> simp [valueStep,gapStep] <;> omega
    have eq := ih hn
    exact eq.trans (congrArg (fun n => 2^n) (by simp [Nat.add_assoc,Nat.add_comm 1]))

theorem value_gap (bs : List Bool) :
    binaryValue bs + bs.foldl gapStep 0 + 1 = 2^bs.length := by
  simpa [binaryValue] using value_gap_from (k := 0) (v := 0) (g := 0) (by decide) bs

/-- A purely arithmetic cutoff for a pending word in chronological binary order. -/
def cutoff (m : Nat) (bits : List Bool) := 2^bits.length - (2^bits.length)%m

theorem pending_iff_cutoff {m : Nat} (hm : 0 < m) (bs : List Bool) :
    (∃ w c, replayFrom m (initial m) bs = .pending w c) ↔ cutoff m bs ≤ binaryValue bs := by
  have h : (∃ w c, replayFrom m (initial m) bs = .pending w c) ↔
      bs.foldl gapStep 0 < (2^bs.length) % m := pending_exact hm bs
  rw [h]
  have hv := value_gap bs
  have hr := Nat.mod_le (2^bs.length) m
  unfold cutoff
  omega

private theorem pending_value {m w c : Nat} (hm : 0 < m) {xs : List Bool}
    (hp : replayFrom m (initial m) xs = .pending w c) :
    w = 2^xs.length % m ∧ binaryValue xs = m * (2^xs.length / m) + c := by
  have ht := track (m := m) (k := 0) (gap := 0) hm (initial_matches hm) xs
  simp only [Nat.zero_add,hp,Matches] at ht
  have hv := value_gap xs
  have hd := Nat.div_add_mod (2^xs.length) m
  exact ⟨ht.1,by omega⟩

private theorem step_wins {m w c index : Nat} (b : Bool) :
    step m (.pending w c) b = .won index ↔
      m ≤ w + w ∧ index = valueStep c b ∧ valueStep c b < m := by
  simp only [step, valueStep]
  split <;> rename_i width
  · simp [Nat.not_le_of_lt width]
  · simp only [Nat.le_of_not_gt width, true_and]
    split <;> rename_i code
    · simp [code, eq_comm]
    · simp [code]

/-- This equality is specific to the first winning bit. Appending later bits
    preserves the winner while changing the numerical value of the word. -/
theorem first_winner_index {m w c i : Nat} (hm : 0 < m) {xs : List Bool} {b : Bool}
    (hp : replayFrom m (initial m) xs = .pending w c)
    (hw : replayFrom m (initial m) (xs ++ [b]) = .won i) :
    i = binaryValue (xs ++ [b]) % m := by
  have stepWon : step m (.pending w c) b = .won i := by
    simpa only [replay_append,hp,replayFrom] using hw
  obtain ⟨_,hi,small⟩ := (step_wins b).1 stepWon
  have hv := (pending_value hm hp).2
  have newValue : binaryValue (xs ++ [b]) =
      m * ((2^xs.length / m) + (2^xs.length / m)) + valueStep c b := by
    rw [binaryValue_append_bit, hv, Nat.mul_add]
    unfold valueStep
    omega
  rw [newValue, Nat.mul_add_mod, Nat.mod_eq_of_lt small, hi]

/-- Two consecutive arithmetic prefix values witness the first winner and
    the exact consumed length, without calling the operational transition. -/
theorem first_crossing {m : Nat} (hm : 0 < m) (xs : List Bool) (b : Bool)
    (above : cutoff m xs ≤ binaryValue xs)
    (below : binaryValue (xs ++ [b]) < cutoff m (xs ++ [b])) :
    replayFrom m (initial m) (xs ++ [b]) = .won (binaryValue (xs ++ [b]) % m) ∧
    consumedFrom m (initial m) (xs ++ [b]) = (xs ++ [b]).length := by
  obtain ⟨w,c,hp⟩ := (pending_iff_cutoff hm xs).2 above
  constructor
  · cases h : replayFrom m (initial m) (xs ++ [b]) with
    | pending w' c' =>
      have bad := (pending_iff_cutoff hm (xs ++ [b])).1 ⟨w',c',h⟩
      omega
    | won i => rw [first_winner_index hm hp h]
  · rw [consumed_append,pending_consumes_all m (initial m) xs hp,hp]
    simp [consumedFrom]

/-- Binary value is injective on words of any fixed length. -/
theorem binaryValue_injective_of_length {n : Nat} {xs ys : List Bool}
    (hx : xs.length = n) (hy : ys.length = n)
    (equal : binaryValue xs = binaryValue ys) : xs = ys := by
  induction n generalizing xs ys with
  | zero => simp_all
  | succ n ih =>
    rcases xs.eq_nil_or_concat with rfl | ⟨xs,b,rfl⟩
    · simp at hx
    rcases ys.eq_nil_or_concat with rfl | ⟨ys,c,rfl⟩
    · simp at hy
    simp only [List.length_concat, Nat.add_right_cancel_iff] at hx hy
    simp only [List.concat_eq_append, binaryValue_append_bit] at equal
    have recovered : binaryValue xs = binaryValue ys ∧ b = c := by
      cases b <;> cases c <;> simp [valueStep] at equal ⊢ <;> omega
    obtain ⟨hp,rfl⟩ := recovered
    rw [ih hx hy hp]

/-- The doubled residue and binary value characterize a positive-length winning word. -/
theorem checked_winner_iff_value {m B i : Nat} (hm : 0 < m) {bits : List Bool}
    (length : bits.length = B + 1) :
    checkFrom m (initial m) bits (.won i) = true ↔
      m ≤ 2 * (2^B % m) ∧ i < m ∧ binaryValue bits = 2 * (2^B - 2^B % m) + i := by
  rcases bits.eq_nil_or_concat with rfl | ⟨xs,b,rfl⟩
  · simp at length
  simp only [List.length_concat, Nat.add_right_cancel_iff] at length
  subst B
  rw [List.concat_eq_append, check_iff]
  have divMod := Nat.div_add_mod (2 ^ xs.length) m
  constructor
  · rintro ⟨won,consumed⟩
    have short : xs.length < consumedFrom m (initial m) (xs ++ [b]) := by
      rw [consumed, List.length_append, List.length_singleton]
      exact Nat.lt_succ_self _
    obtain ⟨w,c,pending⟩ := shorter_pending m (initial m) (xs ++ [b]) short
    rw [List.take_left] at pending
    have winStep : step m (.pending w c) b = .won i := by
      simpa only [replay_append,pending,replayFrom] using won
    obtain ⟨wide,index,small⟩ := (step_wins b).1 winStep
    obtain ⟨width,value⟩ := pending_value hm pending
    refine ⟨by omega, index.symm ▸ small, ?_⟩
    rw [binaryValue_append_bit, value]
    unfold valueStep at index ⊢
    omega
  · rintro ⟨wide,small,value⟩
    rw [binaryValue_append_bit] at value
    have above : cutoff m xs ≤ binaryValue xs := by
      have bit : b.toNat ≤ 1 := by cases b <;> decide
      unfold cutoff
      unfold valueStep at value
      omega
    obtain ⟨w,c,pending⟩ := (pending_iff_cutoff hm xs).2 above
    obtain ⟨width,prefixValue⟩ := pending_value hm pending
    rw [prefixValue] at value
    have index : i = valueStep c b := by
      unfold valueStep at value ⊢
      omega
    constructor
    · rw [replay_append,pending]
      exact (step_wins b).2 ⟨by omega, index, index ▸ small⟩
    · rw [consumed_append, pending_consumes_all m (initial m) xs pending,pending]
      simp [consumedFrom]

/-- Given the exact positive length, the winning index fixes the binary value. -/
theorem checked_winner_value {m B i : Nat} (hm : 0 < m) {bits : List Bool}
    (length : bits.length = B + 1)
    (checked : checkFrom m (initial m) bits (.won i) = true) :
    binaryValue bits = 2 * (2^B - 2^B % m) + i :=
  ((checked_winner_iff_value hm length).1 checked).2.2

theorem checked_winner_bits_unique {m i : Nat} (hm : 0 < m) {xs ys : List Bool}
    (sameLength : xs.length = ys.length)
    (hx : checkFrom m (initial m) xs (.won i) = true)
    (hy : checkFrom m (initial m) ys (.won i) = true) : xs = ys := by
  cases length : xs.length with
  | zero =>
    rw [List.length_eq_zero_iff.mp length, List.length_eq_zero_iff.mp (sameLength.symm.trans length)]
  | succ n =>
    have length' := sameLength.symm.trans length
    exact binaryValue_injective_of_length length length'
      ((checked_winner_value hm length hx).trans (checked_winner_value hm length' hy).symm)

/-- For one ordered draw, the winning entry and consumed length determine the word. -/
theorem accepted_winner_bits_unique {δ : Type u} {α : Type v} [DecidableEq δ] [DecidableEq α]
    {expected : Draw δ α} {idX idY : δ} {rosterX rosterY : List α} {xs ys : List Bool} {i j : Nat}
    (hx : accepts expected idX rosterX xs (.won i) = true)
    (hy : accepts expected idY rosterY ys (.won j) = true)
    (sameWinner : expected.roster[i]? = expected.roster[j]?)
    (sameLength : xs.length = ys.length) : xs = ys := by
  have replayed := ((accepts_iff ..).1 hx).2.2.1
  have valid := replay_valid (initial_valid expected.nonempty) xs
  rw [replayed] at valid
  have indices := (List.getElem?_inj valid expected.distinct).1 sameWinner
  subst j
  simp only [accepts, Bool.and_eq_true] at hx hy
  exact checked_winner_bits_unique expected.nonempty sameLength hx.2 hy.2

/-- The index-three receipt of length four in a five-entry draw is the word 1101. -/
theorem five_way_receipt {bits : List Bool} (length : bits.length = 4) :
    checkFrom 5 (initial 5) bits (.won 3) = true ↔ bits = [true,true,false,true] := by
  have checked : checkFrom 5 (initial 5) [true,true,false,true] (.won 3) = true := by decide
  constructor
  · intro h
    exact checked_winner_bits_unique (by decide) length h checked
  · rintro rfl
    exact checked

/-- info: 'Ethos.Verification.SortitionReplay.Residual.value_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms value_gap
/-- info: 'Ethos.Verification.SortitionReplay.Residual.pending_iff_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pending_iff_cutoff
/-- info: 'Ethos.Verification.SortitionReplay.Residual.first_winner_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms first_winner_index
/-- info: 'Ethos.Verification.SortitionReplay.Residual.first_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_crossing
/-- info: 'Ethos.Verification.SortitionReplay.Residual.binaryValue_injective_of_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms binaryValue_injective_of_length
/-- info: 'Ethos.Verification.SortitionReplay.Residual.checked_winner_iff_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checked_winner_iff_value
/-- info: 'Ethos.Verification.SortitionReplay.Residual.checked_winner_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checked_winner_value
/-- info: 'Ethos.Verification.SortitionReplay.Residual.checked_winner_bits_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checked_winner_bits_unique
/-- info: 'Ethos.Verification.SortitionReplay.Residual.accepted_winner_bits_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms accepted_winner_bits_unique
/-- info: 'Ethos.Verification.SortitionReplay.Residual.five_way_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms five_way_receipt

end Residual
end Ethos.Verification.SortitionReplay
