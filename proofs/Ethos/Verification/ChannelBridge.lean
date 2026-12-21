import Ethos.Verification.Certificate
import Ethos.Verification.Channel
import Ethos.Verification.PairRegulation

open Aeneas Aeneas.Std Result

/-!
# The certificate check lifted to stop-and-wait (RQ23, "lift the check")

The baseline checker is reused unchanged. This module adds, as Lean
definitions over the functions `Certificate` and `Channel` already use, a
channel policy type (`ChannelDecision`, `ChannelPolicy`, the classes `Legal`
and `Boundary`), finite channel runs (`ChannelRun`) and infinite ones
(`InfiniteRun`), the lifted certificate policy (`liftPolicy`, through the
certificate cursor `cursor`), and the lift of a baseline regulation policy
(`liftRich`). The theorems:

* `idle_normal_form`: every admitted word from idle that ends idle is the
  expansion of its own erasure under its own waits, with a cleared ledger
  (RQ23 §4.1);
* `boundary_exact_complete`: on every such word from startup the quiescent
  channel belief equals the baseline belief of the erasure, both inclusions
  (§4.2), closing the complete half that `Channel.boundary_sound` left open;
* `walk_transit`, `completion_bound`: the phase potential; each transaction
  has at most five microevents (§10.4);
* `cursor_follows`, `lift_forward_consistent`: every admitted run of the
  lifted policy erases to a `Follows` run of the certificate, simulated by
  the baseline at idle (§5.3);
* `checked_certificate_channel_sound`: acceptance at height `h` gives a stop
  at idle within `h` receipts and `5 k` microevents, with an allowed claim
  true of the law and the idle plant, and no run longer than `5 h` (§6.1);
  `run_extends` and `maximal_run_stops` close the gap of runs that end
  early: every non-stopped lifted run has an admitted one-step extension, so
  every maximal run has stopped, at idle with the allowed true claim;
  `bundle_channel_identifies` instantiates the theorem for the bundle's rich
  tree;
* `clock`, `clock_admitted`, `clock_three`: transaction `j` applies by
  microevent `5 j - 2` and receives by `5 j` under every admitted wait
  pattern, exactly then under both waits (§8.1);
* `lifted_regulation`, `known_lifted_regulation`, `pair_lifted_regulation`:
  the baseline cutoff `c` holds at the sampled applications of every admitted
  infinite lifted run after `c` completed transactions, from transaction
  `c + 1` on: transaction two (event 8 at worst-case waits) for a known law,
  transaction four (event 18) for the pair (§8.5), through the erased
  baseline run `baseRun`;
* `disturbed_lifted_obstruction`: for every lifted regulation policy an
  admitted infinite Disturbed channel run fails at every application after
  the first, the worst-case expansion of the baseline witness (lifted
  policies only);
* `coarse_obstruction`: the kernel witness against coarse reverse recovery
  (§5.4);
* `bundle_rows_homogeneous`: the executable terminal-row homogeneity test
  holds at the six deepest pre-application rows of the bundle's rich tree;
  the semantic early-readout theorem (identification at application 13) is
  not proved here.

Conventions bound, not decided: startup is idle with no pending stage and the
cleared ledger; the stage is chosen at application and revealed at receipt;
the certificate's context row is the channel's row; waits are environment
microevents, at most one each way (D = M = 1).

Not in this slice: the negative direction (lowering a channel policy,
`trap_bounded_sound` on the lowered policy and expansion of the
counterexecution), stop normalization for general legal policies, the
lowering translation and reverse consistency for arbitrary channel policies,
and any executable adapter.
-/

namespace Ethos.Verification.ChannelBridge

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)

abbrev Law := Ethos.Verification.Channel.Law
abbrev Config := Ethos.Verification.Channel.Config
abbrev Microevent := Ethos.Verification.Channel.Microevent
abbrev Ledger := Ethos.Verification.Channel.Ledger
abbrev BaseEvent := Ethos.Verification.Channel.BaseEvent
abbrev Triad := Ethos.Verification.DelayedEvidence.Triad

/-! ## The public phase of a word -/

def isReceive : Microevent → Bool
  | .Receive _ => true
  | _ => false

/-- A word ends idle when it is empty or its last microevent is a receipt. -/
def endsIdle (w : List Microevent) : Bool :=
  match w.getLast? with
  | none => true
  | some e => isReceive e

/-- The number of receipts in a word. -/
def receipts (w : List Microevent) : Nat := (w.filter isReceive).length

theorem step_target_idle {law : Law} {row : Triad} {s t : Config} {e : Microevent}
    (step : Ethos.Verification.Channel.ChannelStep law row s e t) :
    t.phase = .Idle ↔ isReceive e = true := by
  obtain ⟨phase, hidden⟩ := s
  cases phase <;> cases e <;> simp only [Ethos.Verification.Channel.ChannelStep] at step
  all_goals simp only [isReceive]
  · simp [step.1]
  · simp [step.2.1]
  · simp [step.1]
  · simp [step.2.1]
  · obtain ⟨_, _, phased, _⟩ := step; simp [phased]


theorem ends_idle_snoc (w : List Microevent) (e : Microevent) :
    endsIdle (w ++ [e]) = isReceive e := by
  simp [endsIdle]

theorem receipts_snoc (w : List Microevent) (e : Microevent) :
    receipts (w ++ [e]) = receipts w + if isReceive e then 1 else 0 := by
  cases h : isReceive e <;> simp [receipts, List.filter_append, h]

theorem receipts_cons (e : Microevent) (w : List Microevent) :
    receipts (e :: w) = (if isReceive e then 1 else 0) + receipts w := by
  cases h : isReceive e <;> simp [receipts, h]; omega

/-- On a nonempty admitted word the last microevent alone decides whether the
    channel is idle: exactly a receipt returns it there. -/
theorem walk_phase_nonempty {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    (walk : Ethos.Verification.Channel.Walk law row s w t) (nonempty : w ≠ []) :
    t.phase = .Idle ↔ endsIdle w = true := by
  induction walk with
  | nil => exact absurd rfl nonempty
  | @cons source middle target e rest step restWalk ih =>
    cases rest with
    | nil => cases restWalk; simpa [endsIdle] using step_target_idle step
    | cons e' rest' =>
      have same : endsIdle (e :: e' :: rest') = endsIdle (e' :: rest') := by
        simp [endsIdle, List.getLast?_cons_cons]
      rw [same]; exact ih (by simp)

/-- From an idle start the public phase is read off the word. -/
theorem walk_phase {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    (walk : Ethos.Verification.Channel.Walk law row s w t) (start : s.phase = .Idle) :
    t.phase = .Idle ↔ endsIdle w = true := by
  cases w with
  | nil => cases walk; simp [endsIdle, start]
  | cons e rest => exact walk_phase_nonempty walk (by simp)

/-! ## Local step facts -/

theorem idle_step {law : Law} {row : Triad} {s m : Config} {e : Microevent}
    (phase : s.phase = .Idle) (step : Ethos.Verification.Channel.ChannelStep law row s e m) :
    ∃ u, e = .Send u ∧ m.phase = .Command u 0#u8 := by
  obtain ⟨sp, hidden⟩ := s
  simp only at phase; subst phase
  cases e <;> simp only [Ethos.Verification.Channel.ChannelStep] at step
  exact ⟨_, rfl, step.1⟩

theorem command_step {law : Law} {row : Triad} {s m : Config} {e : Microevent}
    {u : Option Pull} {k : U8} (phase : s.phase = .Command u k)
    (step : Ethos.Verification.Channel.ChannelStep law row s e m) :
    (e = .Wait ∧ k = 0#u8 ∧ m.phase = .Command u 1#u8) ∨
      (∃ o, e = .Apply o ∧ m.phase = .Report 0#u8) := by
  obtain ⟨sp, hidden⟩ := s
  simp only at phase; subst phase
  cases e <;> simp only [Ethos.Verification.Channel.ChannelStep] at step
  · exact Or.inl ⟨rfl, step.1, step.2.1⟩
  · exact Or.inr ⟨_, rfl, step.1⟩

theorem report_step {law : Law} {row : Triad} {s m : Config} {e : Microevent} {k : U8}
    (phase : s.phase = .Report k) (step : Ethos.Verification.Channel.ChannelStep law row s e m) :
    (e = .Wait ∧ k = 0#u8 ∧ m.phase = .Report 1#u8) ∨
      (∃ sample, e = .Receive sample ∧ m.phase = .Idle ∧ m.hidden.pending = none) := by
  obtain ⟨sp, hidden⟩ := s
  simp only at phase; subst phase
  cases e <;> simp only [Ethos.Verification.Channel.ChannelStep] at step
  · exact Or.inl ⟨rfl, step.1, step.2.1⟩
  · obtain ⟨_, _, phased, _, _, _, quiet⟩ := step
    exact Or.inr ⟨_, rfl, phased, quiet⟩

theorem send_from_idle {law : Law} {row : Triad} {s m : Config} {u : Option Pull}
    (step : Ethos.Verification.Channel.ChannelStep law row s (.Send u) m) : s.phase = .Idle := by
  obtain ⟨sp, hidden⟩ := s
  cases sp <;> simp only [Ethos.Verification.Channel.ChannelStep] at step
  rfl

theorem receive_from_report {law : Law} {row : Triad} {s m : Config} {sample : channel.Sample}
    (step : Ethos.Verification.Channel.ChannelStep law row s (.Receive sample) m) :
    ∃ k, s.phase = .Report k := by
  obtain ⟨sp, hidden⟩ := s
  cases sp <;> simp only [Ethos.Verification.Channel.ChannelStep] at step
  exact ⟨_, rfl⟩

theorem receive_step {law : Law} {row : Triad} {s m : Config} {sample : channel.Sample}
    (step : Ethos.Verification.Channel.ChannelStep law row s (.Receive sample) m) :
    m.phase = .Idle ∧ m.hidden.pending = none := by
  obtain ⟨sp, hidden⟩ := s
  cases sp <;> simp only [Ethos.Verification.Channel.ChannelStep] at step
  obtain ⟨_, _, phased, _, _, _, quiet⟩ := step
  exact ⟨phased, quiet⟩

theorem sim_idle {law : Law} {row : Triad} {c : Config} {ledger : Ledger}
    {base : Ethos.Verification.DelayedEvidence.AugmentedState} (phase : c.phase = .Idle)
    (related : Ethos.Verification.Channel.Sim law row c ledger base) :
    c.hidden.pending = none ∧ base = Ethos.Verification.Channel.toAugmented c.hidden.plant ∧
      ledger.output = none := by
  obtain ⟨cp, hidden⟩ := c
  simp only at phase; subst phase
  simpa [Ethos.Verification.Channel.Sim] using related

theorem sim_report {law : Law} {row : Triad} {c : Config} {ledger : Ledger}
    {base : Ethos.Verification.DelayedEvidence.AugmentedState} {k : U8} (phase : c.phase = .Report k)
    (related : Ethos.Verification.Channel.Sim law row c ledger base) :
    ∃ output, ledger.output = some output := by
  obtain ⟨cp, hidden⟩ := c
  simp only at phase; subst phase
  simp only [Ethos.Verification.Channel.Sim] at related
  obtain ⟨_, output, _, held, _⟩ := related
  exact ⟨output, held⟩

/-! ## The erasure as a pure fold -/

/-- The baseline events one microevent emits from a ledger. -/
def emitted (ledger : Ledger) (e : Microevent) : List BaseEvent :=
  ((Ethos.Verification.Channel.eraseF ledger e).2.map fun completed =>
    (completed.1, Ethos.Verification.Channel.toReport completed.2)).toList

/-- The fold of the extracted erasure transducer, without the `Result`. -/
def erasePure (ledger : Ledger) : List Microevent → Ledger × List BaseEvent
  | [] => (ledger, [])
  | e :: rest =>
    let tail := erasePure (Ethos.Verification.Channel.eraseF ledger e).1 rest
    (tail.1, emitted ledger e ++ tail.2)

theorem erase_word_pure (ledger : Ledger) (w : List Microevent) :
    Ethos.Verification.Channel.eraseWord ledger w = ok (erasePure ledger w) := by
  induction w generalizing ledger with
  | nil => rfl
  | cons e rest ih =>
    simp only [Ethos.Verification.Channel.eraseWord, Ethos.Verification.Channel.erase_value,
      bind_tc_ok, ih, erasePure, emitted]
    generalize Ethos.Verification.Channel.eraseF ledger e = p
    obtain ⟨next, em⟩ := p
    rfl

theorem erase_pure_snoc (ledger : Ledger) (w : List Microevent) (e : Microevent) :
    erasePure ledger (w ++ [e]) =
      ((Ethos.Verification.Channel.eraseF (erasePure ledger w).1 e).1,
        (erasePure ledger w).2 ++ emitted (erasePure ledger w).1 e) := by
  induction w generalizing ledger with
  | nil => simp [erasePure]
  | cons e' rest ih => simp [erasePure, ih]

private theorem to_from (stage : Ethos.Verification.DelayedEvidence.Stage) :
    Ethos.Verification.Channel.toStage (Ethos.Verification.Channel.fromStage stage) = stage := by
  cases stage <;> rfl

private theorem from_to (stage : channel.Sampling) :
    Ethos.Verification.Channel.fromStage (Ethos.Verification.Channel.toStage stage) = stage := by
  cases stage <;> rfl

/-- One expanded transaction erases to its baseline event, whatever follows. -/
theorem erase_expand_cons (waits : Bool × Bool) (event : BaseEvent) (rest : List Microevent) :
    erasePure ⟨none, none⟩ (Ethos.Verification.Channel.expand waits event ++ rest) =
      ((erasePure ⟨none, none⟩ rest).1, event :: (erasePure ⟨none, none⟩ rest).2) := by
  obtain ⟨commandWait, reportWait⟩ := waits
  obtain ⟨drawn, output, stage, lean⟩ := event
  cases commandWait <;> cases reportWait <;>
    simp [Ethos.Verification.Channel.expand, erasePure, emitted,
      Ethos.Verification.Channel.eraseF, Ethos.Verification.Channel.toReport, to_from]


/-! ## Idle normal form (RQ23 §4.1) -/

private theorem report_tail {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    (walk : Ethos.Verification.Channel.Walk law row s w t) (phase : s.phase = .Report 0#u8)
    (ends : t.phase = .Idle) :
    ∃ (late : Bool) (sample : channel.Sample) (rest : List Microevent) (m : Config),
      w = (if late then [.Wait] else []) ++ .Receive sample :: rest ∧ m.phase = .Idle ∧
        m.hidden.pending = none ∧ Ethos.Verification.Channel.Walk law row m rest t := by
  cases walk with
  | nil => rw [phase] at ends; cases ends
  | cons step walk =>
    rcases report_step phase step with ⟨rfl, -, phased⟩ | ⟨sample, rfl, idle, quiet⟩
    · cases walk with
      | nil => rw [phased] at ends; cases ends
      | cons step' walk' =>
        rcases report_step phased step' with ⟨-, bad, -⟩ | ⟨sample, rfl, idle, quiet⟩
        · exact absurd bad (by decide)
        · exact ⟨true, sample, _, _, rfl, idle, quiet, walk'⟩
    · exact ⟨false, sample, _, _, rfl, idle, quiet, walk⟩

/-- An admitted word from idle that ends idle and is nonempty opens with one
    whole transaction: a send, an optional command wait, an application, an
    optional report wait and a receipt, after which the channel is idle with no
    pending stage. -/
theorem peel {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    (walk : Ethos.Verification.Channel.Walk law row s w t) (start : s.phase = .Idle)
    (ends : t.phase = .Idle) (nonempty : w ≠ []) :
    ∃ (waits : Bool × Bool) (event : BaseEvent) (rest : List Microevent) (m : Config),
      w = Ethos.Verification.Channel.expand waits event ++ rest ∧ m.phase = .Idle ∧
        m.hidden.pending = none ∧ Ethos.Verification.Channel.Walk law row m rest t := by
  cases walk with
  | nil => exact absurd rfl nonempty
  | cons step walk =>
    obtain ⟨u, rfl, commanded⟩ := idle_step start step
    have finish : ∀ (early : Bool) (o : Spectrum) (m : Config) (rest : List Microevent),
        m.phase = .Report 0#u8 → Ethos.Verification.Channel.Walk law row m rest t →
        ∃ (waits : Bool × Bool) (event : BaseEvent) (rest' : List Microevent) (m' : Config),
          channel.Microevent.Send u :: ((if early then [channel.Microevent.Wait] else []) ++ channel.Microevent.Apply o :: rest) =
            Ethos.Verification.Channel.expand waits event ++ rest' ∧ m'.phase = .Idle ∧
            m'.hidden.pending = none ∧ Ethos.Verification.Channel.Walk law row m' rest' t := by
      intro early o m rest reported tail
      obtain ⟨late, sample, rest', m', rfl, idle, quiet, walk'⟩ := report_tail tail reported ends
      refine ⟨(early, late), (u, ⟨o, Ethos.Verification.Channel.toStage sample.stage, sample.lean⟩),
        rest', m', ?_, idle, quiet, walk'⟩
      cases early <;> cases late <;> simp [Ethos.Verification.Channel.expand, from_to]
    cases walk with
    | nil => rw [commanded] at ends; cases ends
    | cons step' walk' =>
      rcases command_step commanded step' with ⟨rfl, -, waited⟩ | ⟨o, rfl, reported⟩
      · cases walk' with
        | nil => rw [waited] at ends; cases ends
        | cons step'' walk'' =>
          rcases command_step waited step'' with ⟨-, bad, -⟩ | ⟨o, rfl, reported⟩
          · exact absurd bad (by decide)
          · exact finish true o _ _ reported walk''
      · exact finish false o _ _ reported walk'

/-- **Idle normal form** (RQ23 §4.1). Every admitted word from an idle
    configuration that ends idle is the expansion of its own erasure from the
    cleared ledger, for the waits read off the word, and the erasure ends with
    the cleared ledger. -/
theorem idle_normal_form {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    (walk : Ethos.Verification.Channel.Walk law row s w t) (start : s.phase = .Idle)
    (ends : t.phase = .Idle) :
    ∃ (erased : List BaseEvent) (waits : List (Bool × Bool)),
      Ethos.Verification.Channel.eraseWord ⟨none, none⟩ w = ok (⟨none, none⟩, erased) ∧
        waits.length = erased.length ∧
        w = Ethos.Verification.Channel.expandAll (waits.zip erased) := by
  induction hn : w.length using Nat.strong_induction_on generalizing s w with
  | _ n ih =>
    by_cases empty : w = []
    · subst empty; exact ⟨[], [], rfl, rfl, rfl⟩
    · obtain ⟨waits, event, rest, m, rfl, idle, _, walk'⟩ := peel walk start ends empty
      have shorter : rest.length < n := by
        rw [← hn, List.length_append]
        have : 0 < (Ethos.Verification.Channel.expand waits event).length := by
          simp [Ethos.Verification.Channel.expand]
        omega
      obtain ⟨erased, waits', erasedRun, sized, rfl⟩ := ih _ shorter walk' idle rfl
      refine ⟨event :: erased, waits :: waits', ?_, by simp [sized], ?_⟩
      · rw [erase_word_pure] at erasedRun ⊢
        rw [erase_expand_cons, Result.ok.inj erasedRun]
      · simp [Ethos.Verification.Channel.expandAll]

/-- **Complete boundary exactness** (RQ23 §4.2). For every word admitted from
    an idle startup that ends idle, the actual stop-and-wait filter is idle and
    retains exactly the plants the baseline relational filter retains after the
    erased word, from the same startup sample. The sound half is
    `Channel.boundary_sound`; the complete half is idle normal form followed by
    `Channel.boundary_exact` on the expansion. -/
theorem boundary_exact_complete (law : Law) (row : Triad) (sample : State)
    (events : List Microevent)
    (admitted : ∃ s t, Ethos.Verification.Channel.Start sample s ∧
      Ethos.Verification.Channel.Walk law row s events t ∧ t.phase = .Idle) :
    ∃ final erased,
      (do let session ← channel.initial law row sample
          Ethos.Verification.Channel.follow session events) = ok final ∧
      Ethos.Verification.Channel.eraseWord ⟨none, none⟩ events = ok (⟨none, none⟩, erased) ∧
      final.phase = .Idle ∧
      ∀ plant, Ethos.Verification.Channel.Contains final.belief ⟨plant, none⟩ ↔
        Ethos.Verification.DelayedEvidence.Paths (Ethos.Verification.Channel.toModel law) row
          (fun start => start.old = sample) erased (Ethos.Verification.Channel.toAugmented plant) := by
  obtain ⟨s, t, started, walk, ends⟩ := admitted
  obtain ⟨erased, waits, erasedRun, sized, normal⟩ := idle_normal_form walk started.1 ends
  obtain ⟨final, run, exact⟩ :=
    Ethos.Verification.Channel.boundary_exact law row sample erased waits sized
  obtain ⟨final', run', _, _, represented⟩ :=
    Ethos.Verification.Channel.prefix_exact law row sample events
  rw [← normal] at run
  have same : final' = final := Result.ok.inj (run'.symm.trans run)
  subst same
  have reached := (represented t).mpr
    ((Ethos.Verification.Channel.paths_iff_walk law row _ events t).mpr ⟨s, started, walk⟩)
  refine ⟨final', erased, run', erasedRun, reached.1 ▸ ends, exact⟩

/-! ## The phase potential and bounded completion (RQ23 §10.4) -/

/-- Microevents already spent in the open transaction, at most. -/
def transit : channel.Phase → Nat
  | .Idle => 0
  | .Command _ waited => 1 + min waited.val 1
  | .Report waited => 3 + min waited.val 1

theorem transit_le (phase : channel.Phase) : transit phase ≤ 4 := by
  cases phase <;> simp only [transit] <;> omega

theorem step_transit {law : Law} {row : Triad} {s t : Config} {e : Microevent}
    (step : Ethos.Verification.Channel.ChannelStep law row s e t) :
    transit s.phase + 1 ≤ transit t.phase + if isReceive e then 5 else 0 := by
  obtain ⟨phase, hidden⟩ := s
  cases phase <;> cases e <;> simp only [Ethos.Verification.Channel.ChannelStep] at step
  · simp [transit, isReceive, step.1]
  · obtain ⟨zero, phased, _⟩ := step
    subst zero; simp [transit, isReceive, phased]
  · simp only [transit, isReceive, step.1]; omega
  · obtain ⟨zero, phased, _⟩ := step
    subst zero; simp [transit, isReceive, phased]
  · obtain ⟨_, _, phased, _⟩ := step
    simp only [transit, isReceive, phased, if_true]; omega

/-- The phase potential: along an admitted word, the length plus the potential
    at the source is at most five per receipt plus the potential at the end. -/
theorem walk_transit {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    (walk : Ethos.Verification.Channel.Walk law row s w t) :
    w.length + transit s.phase ≤ 5 * receipts w + transit t.phase := by
  induction walk with
  | nil => simp [receipts]
  | @cons source middle target e rest step _ ih =>
    have here := step_transit step
    rw [receipts_cons, List.length_cons]
    cases hr : isReceive e <;> simp only [hr, if_true, if_false, Bool.false_eq_true] at here ⊢ <;>
      omega

/-- **Bounded completion.** Each transaction has at most five microevents: an
    admitted word from idle has at most five per receipt and four more for the
    open transaction, at most five per receipt when it ends idle, and a word of
    five microevents or more contains a receipt. -/
theorem completion_bound {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    (walk : Ethos.Verification.Channel.Walk law row s w t) (start : s.phase = .Idle) :
    w.length ≤ 5 * receipts w + 4 ∧ (t.phase = .Idle → w.length ≤ 5 * receipts w) ∧
      (5 ≤ w.length → 0 < receipts w) := by
  have potential := walk_transit walk
  have bounded := transit_le t.phase
  have zero : transit .Idle = 0 := rfl
  rw [start, zero] at potential
  refine ⟨by omega, fun idle => ?_, fun long => by omega⟩
  rw [idle, zero] at potential; omega


/-! ## Channel policies and channel runs (RQ23 §2.4) -/

/-- At a public prefix a channel controller sends a pull, lets the forced
    transport protocol continue, or stops with a claim. -/
inductive ChannelDecision where
  | send (u : Option Pull)
  | continue
  | stop (claim : Ethos.Verification.Certificate.Claim)

/-- A channel policy reads the public microevent prefix only. -/
abbrev ChannelPolicy := List Microevent → ChannelDecision

/-- A general legal policy issues a new command only at idle and continues
    only in transport; it may stop anywhere. -/
def Legal (policy : ChannelPolicy) : Prop :=
  ∀ w, (∀ u, policy w = .send u → endsIdle w = true) ∧
    (policy w = .continue → endsIdle w = false)

/-- A boundary policy is legal and stops only at idle. -/
def Boundary (policy : ChannelPolicy) : Prop :=
  Legal policy ∧ ∀ w claim, policy w = .stop claim → endsIdle w = true

/-- A finite admitted channel run from `origin` whose every microevent the
    policy authorizes on its public prefix: at idle only the send the policy
    selects, in transport any admitted environment microevent while the policy
    continues. A stop authorizes nothing; the run has stopped at `(w, c)` when
    the policy selects a stop at `w`. -/
inductive ChannelRun (law : Law) (row : Triad) (policy : ChannelPolicy) (origin : Config) :
    List Microevent → Config → Prop
  | start : ChannelRun law row policy origin [] origin
  | send {w : List Microevent} {c c' : Config} {u : Option Pull} :
      ChannelRun law row policy origin w c → c.phase = .Idle → policy w = .send u →
      Ethos.Verification.Channel.ChannelStep law row c (.Send u) c' →
      ChannelRun law row policy origin (w ++ [.Send u]) c'
  | environment {w : List Microevent} {c c' : Config} {e : Microevent} :
      ChannelRun law row policy origin w c → c.phase ≠ .Idle → policy w = .continue →
      Ethos.Verification.Channel.ChannelStep law row c e c' →
      ChannelRun law row policy origin (w ++ [e]) c'

theorem ChannelRun.walk {law : Law} {row : Triad} {policy : ChannelPolicy} {origin : Config}
    {w : List Microevent} {c : Config} (run : ChannelRun law row policy origin w c) :
    Ethos.Verification.Channel.Walk law row origin w c := by
  induction run with
  | start => exact .nil _
  | send _ _ _ step ih => exact ih.append (.cons step (.nil _))
  | environment _ _ _ step ih => exact ih.append (.cons step (.nil _))

/-! ## The lifted certificate policy (RQ23 §5.2) -/

section Lift

variable (cert : delayed_evidence.Certificate) (ctx : Ethos.Verification.Certificate.Context)

/-- One interpreter move on a completed report: at an act node, to the child
    at the report's slot; a harmless default stays put on impossible
    histories. -/
def advance (k : Nat) (report : Ethos.Verification.DelayedEvidence.Report) : Nat :=
  match (Ethos.Verification.Certificate.nodeAt cert k).kind,
      Ethos.Verification.Certificate.slotOf ctx.interface report with
  | .Act, ok slot =>
    if Ethos.Verification.Certificate.childAt (Ethos.Verification.Certificate.nodeAt cert k) slot.val =
        255#u8 then k
    else (Ethos.Verification.Certificate.childAt (Ethos.Verification.Certificate.nodeAt cert k) slot.val).val
  | _, _ => k

/-- The certificate's cursor after a list of completed reports. -/
def cursor : Nat → List Ethos.Verification.DelayedEvidence.Report → Nat
  | k, [] => k
  | k, report :: rest => cursor (advance cert ctx k report) rest

/-- A node's decision: an act sends its input, a stop stops with its claim. -/
def nodeDecision (node : delayed_evidence.Node) : ChannelDecision :=
  match node.kind with
  | .Act => .send node.input
  | .Stop => .stop node.claim

/-- The lifted policy: at an idle-ending word, erase it from the cleared
    ledger, run the cursor from node 0 along the erased reports, and send the
    reached node's input or stop with its claim; otherwise continue. -/
def liftPolicy : ChannelPolicy := fun w =>
  if endsIdle w then
    match Ethos.Verification.Channel.eraseWord ⟨none, none⟩ w with
    | ok (_, erased) =>
      nodeDecision (Ethos.Verification.Certificate.nodeAt cert (cursor cert ctx 0 (erased.map Prod.snd)))
    | _ => .continue
  else .continue

end Lift

theorem lift_value (cert : delayed_evidence.Certificate) (ctx : Ethos.Verification.Certificate.Context)
    (w : List Microevent) :
    liftPolicy cert ctx w = if endsIdle w then
      nodeDecision (Ethos.Verification.Certificate.nodeAt cert
        (cursor cert ctx 0 ((erasePure ⟨none, none⟩ w).2.map Prod.snd))) else .continue := by
  simp only [liftPolicy, erase_word_pure]

/-- The cursor agrees with `Follows`: an admitted run of the interpreter ends
    on the node the cursor reaches along its reports. -/
theorem cursor_follows {cert : delayed_evidence.Certificate}
    {ctx : Ethos.Verification.Certificate.Context} {model : Ethos.Verification.DelayedEvidence.Model}
    {k : Nat} {state : Ethos.Verification.DelayedEvidence.AugmentedState}
    {reports : List Ethos.Verification.DelayedEvidence.Report} {last : Nat}
    {final : Ethos.Verification.DelayedEvidence.AugmentedState}
    (run : Ethos.Verification.Certificate.Follows cert ctx model k state reports last final) :
    cursor cert ctx k reports = last := by
  induction run with
  | stop => rfl
  | step kind _ slotted present _ ih =>
    simp only [cursor, advance, kind, slotted, if_neg present]
    exact ih

theorem node_decision_send {node : delayed_evidence.Node} {u : Option Pull}
    (sends : nodeDecision node = .send u) : node.kind = .Act ∧ node.input = u := by
  unfold nodeDecision at sends
  split at sends <;> cases sends
  exact ⟨by assumption, rfl⟩

theorem node_decision_stop {node : delayed_evidence.Node} {claim : Ethos.Verification.Certificate.Claim}
    (stops : nodeDecision node = .stop claim) : node.kind = .Stop ∧ node.claim = claim := by
  unfold nodeDecision at stops
  split at stops <;> cases stops
  exact ⟨by assumption, rfl⟩

theorem node_decision_ne_continue (node : delayed_evidence.Node) : nodeDecision node ≠ .continue := by
  unfold nodeDecision; split <;> simp

/-- The lifted policy is a boundary policy. -/
theorem lift_boundary (cert : delayed_evidence.Certificate) (ctx : Ethos.Verification.Certificate.Context) :
    Boundary (liftPolicy cert ctx) := by
  refine ⟨fun w => ⟨fun u sends => ?_, fun continues => ?_⟩, fun w claim stops => ?_⟩
  · rw [lift_value] at sends; split at sends
    · assumption
    · cases sends
  · rw [lift_value] at continues; split at continues
    · exact absurd continues (node_decision_ne_continue _)
    · simp_all
  · rw [lift_value] at stops; split at stops
    · assumption
    · cases stops

/-! ## Forward consistency (RQ23 §5.3) -/

/-- **Forward consistency.** Fix an accepted certificate, its context, a law
    and an idle origin whose plant the start admits. Every admitted channel run
    of the lifted policy over the context's row erases, through the actual
    transducer from the cleared ledger, to a run of the certificate's
    interpreter (`Follows`) from node 0 at the origin's plant; one baseline
    event per receipt; the channel stands simulated (`Sim`) by the baseline
    final state, which at idle is the channel's own plant; in transport the
    reached node is an act whose input the ledger holds. -/
theorem lift_forward_consistent (cert : delayed_evidence.Certificate)
    (ctx : Ethos.Verification.Certificate.Context) (sharing : delayed_evidence.Sharing)
    (start : delayed_evidence.Family) (h : U8)
    (accepted : delayed_evidence.check_positive cert ctx sharing start = ok (.Accepted h))
    (law : Law) (origin : Config) (idle : origin.phase = .Idle)
    (cleared : origin.hidden.pending = none)
    (admitted : Ethos.Verification.DelayedEvidence.Contains
      (Ethos.Verification.RegimeFamily.part start (Ethos.Verification.Channel.toModel law))
      (Ethos.Verification.Channel.toAugmented origin.hidden.plant))
    {w : List Microevent} {c : Config}
    (run : ChannelRun law ctx.row (liftPolicy cert ctx) origin w c) :
    ∃ (ledger : Ledger) (erased : List BaseEvent)
      (base : Ethos.Verification.DelayedEvidence.AugmentedState) (last : Nat),
      Ethos.Verification.Channel.eraseWord ⟨none, none⟩ w = ok (ledger, erased) ∧
      erased.length = receipts w ∧
      Ethos.Verification.Certificate.Follows cert ctx (Ethos.Verification.Channel.toModel law) 0
        (Ethos.Verification.Channel.toAugmented origin.hidden.plant) (erased.map Prod.snd) last base ∧
      Ethos.Verification.Channel.Sim law ctx.row c ledger base ∧
      (c.phase = .Idle → base = Ethos.Verification.Channel.toAugmented c.hidden.plant) ∧
      (c.phase ≠ .Idle → (Ethos.Verification.Certificate.nodeAt cert last).kind = .Act ∧
        ledger.pull = (Ethos.Verification.Certificate.nodeAt cert last).input) := by
  have sound := Ethos.Verification.Certificate.check_positive_sound cert ctx sharing start h accepted
    (Ethos.Verification.Channel.toModel law) _ admitted
  simp only [erase_word_pure, Result.ok.injEq]
  induction run with
  | start =>
    refine ⟨_, _, _, 0, rfl, rfl, .stop _ _, ?_, fun _ => rfl, fun busy => absurd idle busy⟩
    simp [Ethos.Verification.Channel.Sim, idle, cleared]
  | @send w c c' u prior phase sends step ih =>
    obtain ⟨ledger, erased, base, last, erasedRun, counted, follows, related, atIdle, _⟩ := ih
    have ends : endsIdle w = true := (walk_phase prior.walk idle).mp phase
    rw [lift_value, if_pos ends, erasedRun] at sends
    simp only at sends
    rw [cursor_follows follows] at sends
    obtain ⟨kind, input⟩ := node_decision_send sends
    obtain ⟨next, base', stepRun, advanced, related', _⟩ :=
      Ethos.Verification.Channel.erase_step law ctx.row step ledger base related
    rw [Ethos.Verification.Channel.erase_value] at stepRun
    obtain rfl := Result.ok.inj stepRun
    simp only [Ethos.Verification.Channel.eraseF] at advanced related'
    subst advanced
    refine ⟨⟨u, none⟩, erased, _, last, ?_, ?_, follows, related', fun busy => ?_,
      fun _ => ⟨kind, input.symm⟩⟩
    · rw [erase_pure_snoc, erasedRun]; simp [Ethos.Verification.Channel.eraseF, emitted]
    · rw [receipts_snoc]; simp [isReceive, counted]
    · have := (step_target_idle step).mp busy; simp [isReceive] at this
  | @environment w c c' e prior phase continues step ih =>
    obtain ⟨ledger, erased, base, last, erasedRun, counted, follows, related, atIdle, busy⟩ := ih
    obtain ⟨kind, pulled⟩ := busy phase
    obtain ⟨next, base', stepRun, advanced, related', _⟩ :=
      Ethos.Verification.Channel.erase_step law ctx.row step ledger base related
    rw [Ethos.Verification.Channel.erase_value] at stepRun
    obtain rfl := Result.ok.inj stepRun
    have targetIdle := step_target_idle step
    cases e with
    | Send u => exact absurd (send_from_idle step) phase
    | Wait =>
      simp only [Ethos.Verification.Channel.eraseF] at advanced related'
      subst advanced
      refine ⟨_, erased, _, last, ?_, ?_, follows, related', fun idle' => ?_,
        fun _ => ⟨kind, pulled⟩⟩
      · rw [erase_pure_snoc, erasedRun]; simp [Ethos.Verification.Channel.eraseF, emitted]
      · rw [receipts_snoc]; simp [isReceive, counted]
      · have := targetIdle.mp idle'; simp [isReceive] at this
    | Apply o =>
      simp only [Ethos.Verification.Channel.eraseF] at advanced related'
      subst advanced
      refine ⟨_, erased, _, last, ?_, ?_, follows, related', fun idle' => ?_,
        fun _ => ⟨kind, pulled⟩⟩
      · rw [erase_pure_snoc, erasedRun]; simp [Ethos.Verification.Channel.eraseF, emitted]
      · rw [receipts_snoc]; simp [isReceive, counted]
      · have := targetIdle.mp idle'; simp [isReceive] at this
    | Receive sample =>
      obtain ⟨k, reported⟩ := receive_from_report step
      obtain ⟨output, held⟩ := sim_report reported related
      simp only [Ethos.Verification.Channel.eraseF, held] at advanced related'
      rw [pulled] at advanced
      have idle' : c'.phase = .Idle := targetIdle.mpr rfl
      obtain ⟨-, -, -, continuing⟩ := sound _ _ _ follows
      obtain ⟨-, extend⟩ := continuing kind
      obtain ⟨slot, _, _, follows'⟩ := extend _ _ advanced
      refine ⟨_, erased ++ [((Ethos.Verification.Certificate.nodeAt cert last).input,
          Ethos.Verification.Channel.toReport ⟨output, sample.stage, sample.lean⟩)], base', _,
        ?_, ?_, by simpa using follows', related', fun _ => (sim_idle idle' related').2.1,
        fun busy' => absurd idle' busy'⟩
      · rw [erase_pure_snoc, erasedRun]
        simp [Ethos.Verification.Channel.eraseF, emitted, held, pulled]
      · rw [receipts_snoc]; simp [isReceive, counted]


/-! ## The lifted check (RQ23 §6.1) -/

/-- The receipt deadline at D = M = 1: five microevents per transaction. -/
def receiptBound (h : Nat) : Nat := 5 * h

/-- The application time of transaction `j` under both waits, for `j > 0`. -/
def applicationTime (j : Nat) : Nat := 5 * j - 2

/-- **The lifted check** (RQ23 §6.1). If `check_positive` accepts a
    certificate at height `h` for a start admitting the idle origin's plant
    under the law, then every admitted channel run of the lifted policy over
    the context's row (i) stops, if at all, at idle after at most `h`
    receipts and at most `receiptBound` of its receipts in microevents, with
    a claim the goal allows and true of the actual law and the actual idle
    plant; and (ii) has at most `receiptBound h` microevents, and at exactly
    that length has stopped (bounded progress). -/
theorem checked_certificate_channel_sound (cert : delayed_evidence.Certificate)
    (ctx : Ethos.Verification.Certificate.Context) (sharing : delayed_evidence.Sharing)
    (start : delayed_evidence.Family) (h : U8)
    (accepted : delayed_evidence.check_positive cert ctx sharing start = ok (.Accepted h))
    (law : Law) (origin : Config) (idle : origin.phase = .Idle)
    (cleared : origin.hidden.pending = none)
    (admitted : Ethos.Verification.DelayedEvidence.Contains
      (Ethos.Verification.RegimeFamily.part start (Ethos.Verification.Channel.toModel law))
      (Ethos.Verification.Channel.toAugmented origin.hidden.plant)) :
    (∀ w c claim, ChannelRun law ctx.row (liftPolicy cert ctx) origin w c →
      liftPolicy cert ctx w = .stop claim →
        c.phase = .Idle ∧ receipts w ≤ h.val ∧ w.length ≤ receiptBound (receipts w) ∧
        Ethos.Verification.Certificate.allowedB ctx.goal claim = true ∧
        Ethos.Verification.Certificate.ClaimTrue claim (Ethos.Verification.Channel.toModel law)
          (Ethos.Verification.Channel.toAugmented c.hidden.plant)) ∧
    (∀ w c, ChannelRun law ctx.row (liftPolicy cert ctx) origin w c →
      w.length ≤ receiptBound h.val ∧
        (w.length = receiptBound h.val → ∃ claim, liftPolicy cert ctx w = .stop claim)) := by
  have sound := Ethos.Verification.Certificate.check_positive_sound cert ctx sharing start h accepted
    (Ethos.Verification.Channel.toModel law) _ admitted
  have reached : ∀ w, endsIdle w = true → liftPolicy cert ctx w = nodeDecision (Ethos.Verification.Certificate.nodeAt cert
        (cursor cert ctx 0 ((erasePure ⟨none, none⟩ w).2.map Prod.snd))) := by
    intro w ends; rw [lift_value, if_pos ends]
  refine ⟨fun w c claim run stops => ?_, fun w c run => ?_⟩
  · obtain ⟨ledger, erased, base, last, erasedRun, counted, follows, related, atIdle, _⟩ :=
      lift_forward_consistent cert ctx sharing start h accepted law origin idle cleared admitted run
    have ends : endsIdle w = true := (lift_boundary cert ctx).2 w claim stops
    have idle' : c.phase = .Idle := (walk_phase run.walk idle).mpr ends
    rw [reached w ends] at stops
    rw [erase_word_pure, Result.ok.injEq] at erasedRun
    rw [erasedRun, cursor_follows follows] at stops
    obtain ⟨kind, rfl⟩ := node_decision_stop stops
    obtain ⟨short, _, stopped, _⟩ := sound _ _ _ follows
    obtain ⟨allowed, holds⟩ := stopped kind
    simp only [List.length_map] at short
    refine ⟨idle', by omega, (completion_bound run.walk idle).2.1 idle', allowed, ?_⟩
    rw [← atIdle idle']; exact holds
  · obtain ⟨ledger, erased, base, last, erasedRun, counted, follows, related, atIdle, busy⟩ :=
      lift_forward_consistent cert ctx sharing start h accepted law origin idle cleared admitted run
    obtain ⟨short, _, _, continuing⟩ := sound _ _ _ follows
    simp only [List.length_map] at short
    have bound := completion_bound run.walk idle
    rw [erase_word_pure, Result.ok.injEq] at erasedRun
    by_cases idle' : c.phase = .Idle
    · have ends : endsIdle w = true := (walk_phase run.walk idle).mp idle'
      have within := bound.2.1 idle'
      have decided := reached w ends
      rw [erasedRun, cursor_follows follows] at decided
      cases kind : (Ethos.Verification.Certificate.nodeAt cert last).kind with
      | Stop =>
        refine ⟨by simp only [receiptBound]; omega,
          fun _ => ⟨(Ethos.Verification.Certificate.nodeAt cert last).claim, ?_⟩⟩
        rw [decided]; simp [nodeDecision, kind]
      | Act =>
        have fewer := (continuing kind).1
        simp only [List.length_map] at fewer
        refine ⟨by simp only [receiptBound]; omega, fun equal => ?_⟩
        simp only [receiptBound] at equal; omega
    · obtain ⟨kind, _⟩ := busy idle'
      have fewer := (continuing kind).1
      simp only [List.length_map] at fewer
      refine ⟨by simp only [receiptBound]; omega, fun equal => ?_⟩
      simp only [receiptBound] at equal; omega


/-- Some successor lean is admitted by every law. -/
theorem evolves_total (law : Law) (current output : State) :
    ∃ next, Ethos.Verification.DelayedEvidence.Evolves (Ethos.Verification.Channel.toModel law)
      current output next := by
  cases law
  · exact ⟨current, rfl⟩
  · exact ⟨output, rfl⟩
  · exact ⟨output, .«Μέσον», by cases output <;> rfl⟩

/-- In transport the environment always has an admitted microevent: in the
    command phase the application with the realized output, in the report
    phase the receipt of the pending stage. -/
theorem transport_step {law : Law} {row : Triad} {c : Config} {ledger : Ledger}
    {base : Ethos.Verification.DelayedEvidence.AugmentedState} (busy : c.phase ≠ .Idle)
    (related : Ethos.Verification.Channel.Sim law row c ledger base) :
    ∃ e c', Ethos.Verification.Channel.ChannelStep law row c e c' := by
  obtain ⟨cp, ⟨plant, pending⟩⟩ := c
  cases cp with
  | Idle => exact absurd rfl busy
  | Command u k =>
    simp only [Ethos.Verification.Channel.Sim] at related
    obtain ⟨quiet, _⟩ := related
    obtain ⟨output, realized⟩ := Ethos.Verification.Channel.realization_total row plant.current u
    obtain ⟨outputLean, positioned⟩ := Ethos.Verification.Channel.position_total output
    obtain ⟨next, evolves⟩ := evolves_total law plant.current outputLean
    refine ⟨.Apply output, ⟨.Report 0#u8, ⟨⟨plant.current, next⟩, some .Now⟩⟩, ?_⟩
    simp only [Ethos.Verification.Channel.ChannelStep]
    refine ⟨trivial, quiet, by simp, ?_⟩
    simp only [Ethos.Verification.Channel.Applies]
    exact ⟨trivial, realized, outputLean, positioned, evolves⟩
  | Report k =>
    simp only [Ethos.Verification.Channel.Sim] at related
    obtain ⟨stage, _, staged, _⟩ := related
    refine ⟨.Receive ⟨stage, Ethos.Verification.Channel.sampledLean stage plant⟩,
      ⟨.Idle, ⟨plant, none⟩⟩, ?_⟩
    simp only [Ethos.Verification.Channel.ChannelStep]
    refine ⟨stage, staged, ?_⟩
    and_intros <;> trivial

/-- **Every non-stopped lifted run extends.** Under acceptance and an admitted
    idle origin, an admitted run of the lifted policy at which the policy does
    not stop has an admitted one-step extension: at idle the policy sends the
    reached act's input, which is always admitted; in transport the
    environment can always apply or receive. -/
theorem run_extends (cert : delayed_evidence.Certificate)
    (ctx : Ethos.Verification.Certificate.Context) (sharing : delayed_evidence.Sharing)
    (start : delayed_evidence.Family) (h : U8)
    (accepted : delayed_evidence.check_positive cert ctx sharing start = ok (.Accepted h))
    (law : Law) (origin : Config) (idle : origin.phase = .Idle)
    (cleared : origin.hidden.pending = none)
    (admitted : Ethos.Verification.DelayedEvidence.Contains
      (Ethos.Verification.RegimeFamily.part start (Ethos.Verification.Channel.toModel law))
      (Ethos.Verification.Channel.toAugmented origin.hidden.plant))
    {w : List Microevent} {c : Config}
    (run : ChannelRun law ctx.row (liftPolicy cert ctx) origin w c)
    (live : ∀ claim, liftPolicy cert ctx w ≠ .stop claim) :
    ∃ e c', ChannelRun law ctx.row (liftPolicy cert ctx) origin (w ++ [e]) c' := by
  obtain ⟨ledger, erased, base, last, erasedRun, _, follows, related, _, _⟩ :=
    lift_forward_consistent cert ctx sharing start h accepted law origin idle cleared admitted run
  rw [erase_word_pure, Result.ok.injEq] at erasedRun
  by_cases idle' : c.phase = .Idle
  · have ends : endsIdle w = true := (walk_phase run.walk idle).mp idle'
    have decided := lift_value cert ctx w
    rw [if_pos ends, erasedRun, cursor_follows follows] at decided
    cases kind : (Ethos.Verification.Certificate.nodeAt cert last).kind with
    | Stop =>
      exact absurd (show liftPolicy cert ctx w = .stop (Ethos.Verification.Certificate.nodeAt cert last).claim by
        rw [decided]; simp [nodeDecision, kind]) (live _)
    | Act =>
      have sends : liftPolicy cert ctx w =
          .send (Ethos.Verification.Certificate.nodeAt cert last).input := by
        rw [decided]; simp [nodeDecision, kind]
      have quiet := (sim_idle idle' related).1
      obtain ⟨cp, hidden⟩ := c
      simp only at idle'; subst idle'
      refine ⟨_, ⟨.Command (Ethos.Verification.Certificate.nodeAt cert last).input 0#u8, hidden⟩,
        .send run rfl sends ?_⟩
      simp only [Ethos.Verification.Channel.ChannelStep]
      exact ⟨trivial, quiet, trivial⟩
  · have ends : endsIdle w = false := by
      cases e : endsIdle w
      · rfl
      · exact absurd ((walk_phase run.walk idle).mpr e) idle'
    have continues : liftPolicy cert ctx w = .continue := by
      rw [lift_value, if_neg (by simp [ends])]
    obtain ⟨e, c', step⟩ := transport_step idle' related
    exact ⟨e, c', .environment run idle' continues step⟩

/-- A run with no admitted one-step extension. -/
def Maximal (law : Law) (row : Triad) (policy : ChannelPolicy) (origin : Config)
    (w : List Microevent) (c : Config) : Prop :=
  ChannelRun law row policy origin w c ∧ ∀ e c', ¬ ChannelRun law row policy origin (w ++ [e]) c'

/-- **Every maximal lifted run has stopped**, at idle, within `h` receipts and
    `receiptBound h` microevents, with a claim the goal allows and true of the
    actual law and idle plant. -/
theorem maximal_run_stops (cert : delayed_evidence.Certificate)
    (ctx : Ethos.Verification.Certificate.Context) (sharing : delayed_evidence.Sharing)
    (start : delayed_evidence.Family) (h : U8)
    (accepted : delayed_evidence.check_positive cert ctx sharing start = ok (.Accepted h))
    (law : Law) (origin : Config) (idle : origin.phase = .Idle)
    (cleared : origin.hidden.pending = none)
    (admitted : Ethos.Verification.DelayedEvidence.Contains
      (Ethos.Verification.RegimeFamily.part start (Ethos.Verification.Channel.toModel law))
      (Ethos.Verification.Channel.toAugmented origin.hidden.plant))
    {w : List Microevent} {c : Config}
    (maximal : Maximal law ctx.row (liftPolicy cert ctx) origin w c) :
    ∃ claim, liftPolicy cert ctx w = .stop claim ∧ c.phase = .Idle ∧ receipts w ≤ h.val ∧
      w.length ≤ receiptBound (receipts w) ∧ w.length ≤ receiptBound h.val ∧
      Ethos.Verification.Certificate.allowedB ctx.goal claim = true ∧
      Ethos.Verification.Certificate.ClaimTrue claim (Ethos.Verification.Channel.toModel law)
        (Ethos.Verification.Channel.toAugmented c.hidden.plant) := by
  obtain ⟨run, final⟩ := maximal
  have stopped : ∃ claim, liftPolicy cert ctx w = .stop claim := by
    by_contra none
    have live : ∀ claim, liftPolicy cert ctx w ≠ .stop claim := fun claim stops => none ⟨claim, stops⟩
    obtain ⟨e, c', extended⟩ :=
      run_extends cert ctx sharing start h accepted law origin idle cleared admitted run live
    exact final e c' extended
  obtain ⟨claim, stops⟩ := stopped
  obtain ⟨sound, progress⟩ :=
    checked_certificate_channel_sound cert ctx sharing start h accepted law origin idle cleared admitted
  obtain ⟨idle', few, short, allowed, holds⟩ := sound w c claim run stops
  exact ⟨claim, stops, idle', few, short, (progress w c run).1, allowed, holds⟩

/-- The lifted check for the bundle's rich pair tree: from an idle origin
    with the mean startup sample, under either undisturbed law, every lifted
    channel run stops, if at all, at idle within three receipts with a true
    regime claim, has at most 15 microevents, and at 15 has stopped. -/
theorem bundle_channel_identifies (row : Triad) (law : Law) (notDisturbed : law ≠ .Disturbed)
    (origin : Config) (idle : origin.phase = .Idle) (cleared : origin.hidden.pending = none)
    (sampled : origin.hidden.plant.old = .«Μέσον») :
    let ctx := Ethos.Verification.Certificate.regimeContext row .Rich
    let cert := Ethos.Verification.CertificateBundle.richCertificate
    (∀ w c claim, ChannelRun law row (liftPolicy cert ctx) origin w c →
      liftPolicy cert ctx w = .stop claim →
        c.phase = .Idle ∧ receipts w ≤ 3 ∧ w.length ≤ receiptBound (receipts w) ∧
        Ethos.Verification.Certificate.ClaimTrue claim (Ethos.Verification.Channel.toModel law)
          (Ethos.Verification.Channel.toAugmented c.hidden.plant)) ∧
    (∀ w c, ChannelRun law row (liftPolicy cert ctx) origin w c →
      w.length ≤ 15 ∧ (w.length = 15 → ∃ claim, liftPolicy cert ctx w = .stop claim)) := by
  intro ctx cert
  have admitted := (Ethos.Verification.Certificate.pair_start_exact (Ethos.Verification.Channel.toModel law)
    (Ethos.Verification.Channel.toAugmented origin.hidden.plant)).mpr
    ⟨by cases law <;> first | exact absurd rfl notDisturbed | decide, sampled⟩
  obtain ⟨stops, progress⟩ := checked_certificate_channel_sound cert ctx .Tree
    Ethos.Verification.Certificate.pairStart 3#u8 (Ethos.Verification.Certificate.bundle_rich_accepted row)
    law origin idle cleared admitted
  exact ⟨fun w c claim run stop => by
      obtain ⟨a, b, c', _, e⟩ := stops w c claim run stop
      exact ⟨a, by simpa using b, c', e⟩,
    fun w c run => by simpa [receiptBound] using progress w c run⟩

/-! ## The clock (RQ23 §8.1) -/

theorem expand_length (waits : Bool × Bool) (event : BaseEvent) :
    (Ethos.Verification.Channel.expand waits event).length ≤ 5 ∧
      (waits = (true, true) → (Ethos.Verification.Channel.expand waits event).length = 5) := by
  obtain ⟨commandWait, reportWait⟩ := waits
  cases commandWait <;> cases reportWait <;> simp [Ethos.Verification.Channel.expand]

/-- **The clock** (RQ23 §8.1, D = M = 1). In the expansion of a baseline word
    under any admitted wait pattern, transaction `j + 1` applies its output by
    microevent `applicationTime (j + 1) = 5 (j + 1) - 2` and delivers its
    receipt by microevent `receiptBound (j + 1) = 5 (j + 1)`, counting from
    one; under both waits in every transaction, exactly then. -/
theorem clock (events : List BaseEvent) (waits : List (Bool × Bool))
    (sized : waits.length = events.length) (j : Nat) (hj : j < events.length) :
    ∃ a r, 0 < a ∧ a < r ∧ a ≤ applicationTime (j + 1) ∧ r ≤ receiptBound (j + 1) ∧
      (Ethos.Verification.Channel.expandAll (waits.zip events))[a - 1]? =
        some (.Apply events[j].2.output) ∧
      (Ethos.Verification.Channel.expandAll (waits.zip events))[r - 1]? =
        some (.Receive ⟨Ethos.Verification.Channel.fromStage events[j].2.stage, events[j].2.lean⟩) ∧
      (waits = List.replicate events.length (true, true) →
        a = applicationTime (j + 1) ∧ r = receiptBound (j + 1)) := by
  induction events generalizing waits j with
  | nil => simp at hj
  | cons event rest ih =>
    cases waits with
    | nil => simp at sized
    | cons first others =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at sized
      cases j with
      | zero =>
        obtain ⟨commandWait, reportWait⟩ := first
        cases commandWait <;> cases reportWait
        · exact ⟨2, 3, by omega, by omega, by simp [applicationTime], by simp [receiptBound],
            by simp [Ethos.Verification.Channel.expandAll, Ethos.Verification.Channel.expand],
            by simp [Ethos.Verification.Channel.expandAll, Ethos.Verification.Channel.expand],
            by simp [List.replicate_succ]⟩
        · exact ⟨2, 4, by omega, by omega, by simp [applicationTime], by simp [receiptBound],
            by simp [Ethos.Verification.Channel.expandAll, Ethos.Verification.Channel.expand],
            by simp [Ethos.Verification.Channel.expandAll, Ethos.Verification.Channel.expand],
            by simp [List.replicate_succ]⟩
        · exact ⟨3, 4, by omega, by omega, by simp [applicationTime], by simp [receiptBound],
            by simp [Ethos.Verification.Channel.expandAll, Ethos.Verification.Channel.expand],
            by simp [Ethos.Verification.Channel.expandAll, Ethos.Verification.Channel.expand],
            by simp [List.replicate_succ]⟩
        · exact ⟨3, 5, by omega, by omega, by simp [applicationTime], by simp [receiptBound],
            by simp [Ethos.Verification.Channel.expandAll, Ethos.Verification.Channel.expand],
            by simp [Ethos.Verification.Channel.expandAll, Ethos.Verification.Channel.expand],
            fun _ => ⟨by simp [applicationTime], by simp [receiptBound]⟩⟩
      | succ j =>
        obtain ⟨a, r, pos, before, aBound, rBound, applied, received, worst⟩ :=
          ih others sized j (by simpa using hj)
        obtain ⟨short, five⟩ := expand_length first event
        let L := (Ethos.Verification.Channel.expand first event).length
        refine ⟨L + a, L + r, by omega, by omega, ?_, ?_, ?_, ?_, fun all => ?_⟩
        · simp only [applicationTime] at aBound ⊢; omega
        · simp only [receiptBound] at rBound ⊢; omega
        · simp only [List.zip_cons_cons, Ethos.Verification.Channel.expandAll]
          rw [show L + a - 1 = L + (a - 1) by omega, List.getElem?_append_right (by omega)]
          simpa [L] using applied
        · simp only [List.zip_cons_cons, Ethos.Verification.Channel.expandAll]
          rw [show L + r - 1 = L + (r - 1) by omega, List.getElem?_append_right (by omega)]
          simpa [L] using received
        · simp only [List.length_cons, List.replicate_succ, List.cons.injEq] at all
          obtain ⟨head, tail⟩ := all
          have full : L = 5 := five head
          obtain ⟨ea, er⟩ := worst tail
          simp only [applicationTime, receiptBound] at ea er ⊢
          omega

/-- The clock on every admitted word: an admitted word from idle that ends
    idle is the expansion of its erasure under its own waits, so transaction
    `j + 1` of it applies by microevent `5 (j + 1) - 2` and receives by
    `5 (j + 1)`. -/
theorem clock_admitted {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    (walk : Ethos.Verification.Channel.Walk law row s w t) (start : s.phase = .Idle)
    (ends : t.phase = .Idle) :
    ∃ erased : List BaseEvent,
      Ethos.Verification.Channel.eraseWord ⟨none, none⟩ w = ok (⟨none, none⟩, erased) ∧
      ∀ j (hj : j < erased.length), ∃ a r, 0 < a ∧ a < r ∧ a ≤ applicationTime (j + 1) ∧
        r ≤ receiptBound (j + 1) ∧ w[a - 1]? = some (.Apply erased[j].2.output) ∧
        w[r - 1]? = some (.Receive ⟨Ethos.Verification.Channel.fromStage erased[j].2.stage,
          erased[j].2.lean⟩) := by
  obtain ⟨erased, waits, erasedRun, sized, normal⟩ := idle_normal_form walk start ends
  refine ⟨erased, erasedRun, fun j hj => ?_⟩
  obtain ⟨a, r, h1, h2, h3, h4, h5, h6, _⟩ := clock erased waits sized j hj
  exact ⟨a, r, h1, h2, h3, h4, normal ▸ h5, normal ▸ h6⟩

/-- The chronology at D = M = 1: the third application at microevent 13 and
    the third receipt at microevent 15. -/
theorem clock_three : applicationTime 3 = 13 ∧ receiptBound 3 = 15 := ⟨rfl, rfl⟩


/-! ## The coarse obstruction (RQ23 §5.4) -/

/-- The coarse projection of a baseline word: pulls, stages and sampled
    leans, the application outputs dropped. -/
def coarseOf (events : List BaseEvent) :
    List (Option Pull × Ethos.Verification.DelayedEvidence.Stage × State) :=
  events.map fun event => (event.1, event.2.stage, event.2.lean)

/-- The pull toward excess, `+1`. -/
abbrev up : Option Pull := some .«ΠρὸςὙπερβολήν»

/-- **The coarse obstruction** (RQ23 §5.4). On every row, under the send
    `+1`, a Frozen plant at current mean and an Assimilation plant at current
    deficiency, both idle, complete one admitted transaction each with the
    same receipt `(Now, mean)`: their erased words have the same coarse
    projection and differ in the application output, so the full channel
    words differ. A channel policy may choose differently after the two; no
    coarse baseline policy can. -/
theorem coarse_obstruction (row : Triad) (old : State) :
    let frozen : Config := ⟨.Idle, ⟨⟨old, .«Μέσον»⟩, none⟩⟩
    let assimilation : Config := ⟨.Idle, ⟨⟨old, .«Ἔλλειψις»⟩, none⟩⟩
    let wF : List Microevent := [.Send up, .Apply (Ethos.Verification.Regulation.completedOutput row .«Μέσον» up),
      .Receive ⟨.Now, .«Μέσον»⟩]
    let wA : List Microevent := [.Send up, .Apply (Ethos.Verification.Regulation.completedOutput row .«Ἔλλειψις» up),
      .Receive ⟨.Now, .«Μέσον»⟩]
    Ethos.Verification.Channel.Walk .Frozen row frozen wF ⟨.Idle, ⟨⟨.«Μέσον», .«Μέσον»⟩, none⟩⟩ ∧
      Ethos.Verification.Channel.Walk .Assimilation row assimilation wA
        ⟨.Idle, ⟨⟨.«Ἔλλειψις», .«Μέσον»⟩, none⟩⟩ ∧
      coarseOf (erasePure ⟨none, none⟩ wF).2 = coarseOf (erasePure ⟨none, none⟩ wA).2 ∧
      (erasePure ⟨none, none⟩ wF).2 ≠ (erasePure ⟨none, none⟩ wA).2 ∧ wF ≠ wA := by
  intro frozen assimilation wF wA
  obtain ⟨realizedF, positionF⟩ := Ethos.Verification.Regulation.source_realization row .«Μέσον» up
  obtain ⟨realizedA, positionA⟩ := Ethos.Verification.Regulation.source_realization row .«Ἔλλειψις» up
  have leanF : Ethos.Verification.Regulation.appliedLean .«Μέσον» up = .«Ὑπερβολή» := rfl
  have leanA : Ethos.Verification.Regulation.appliedLean .«Ἔλλειψις» up = .«Μέσον» := rfl
  rw [leanF] at positionF
  rw [leanA] at positionA
  have differ : Ethos.Verification.Regulation.completedOutput row .«Μέσον» up ≠
      Ethos.Verification.Regulation.completedOutput row .«Ἔλλειψις» up := by
    intro same; rw [same, positionA] at positionF; cases positionF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine .cons (middle := ⟨.Command up 0#u8, ⟨⟨old, .«Μέσον»⟩, none⟩⟩) ?_
      (.cons (middle := ⟨.Report 0#u8, ⟨⟨.«Μέσον», .«Μέσον»⟩, some .Now⟩⟩) ?_
        (.cons ?_ (.nil _)))
    · simp [Ethos.Verification.Channel.ChannelStep, frozen]
    · simp only [Ethos.Verification.Channel.ChannelStep, Ethos.Verification.Channel.Applies]
      and_intros
      all_goals first | trivial | rfl | simp | exact realizedF | exact ⟨_, positionF, rfl⟩
    · simp [Ethos.Verification.Channel.ChannelStep, Ethos.Verification.Channel.sampledLean]
  · refine .cons (middle := ⟨.Command up 0#u8, ⟨⟨old, .«Ἔλλειψις»⟩, none⟩⟩) ?_
      (.cons (middle := ⟨.Report 0#u8, ⟨⟨.«Ἔλλειψις», .«Μέσον»⟩, some .Now⟩⟩) ?_
        (.cons ?_ (.nil _)))
    · simp [Ethos.Verification.Channel.ChannelStep, assimilation]
    · simp only [Ethos.Verification.Channel.ChannelStep, Ethos.Verification.Channel.Applies]
      and_intros
      all_goals first | trivial | rfl | simp | exact realizedA | exact ⟨_, positionA, rfl⟩
    · simp [Ethos.Verification.Channel.ChannelStep, Ethos.Verification.Channel.sampledLean]
  · simp [wF, wA, erasePure, emitted, Ethos.Verification.Channel.eraseF, coarseOf,
      Ethos.Verification.Channel.toReport]
  · simp [wF, wA, erasePure, emitted, Ethos.Verification.Channel.eraseF,
      Ethos.Verification.Channel.toReport, differ]
  · simp [wF, wA, differ]


/-! ## Infinite channel runs and lifted regulation (RQ23 §8.5) -/

/-- The first `n` microevents of an infinite sequence. -/
def prefixOf (events : Nat → Microevent) (n : Nat) : List Microevent := (List.range n).map events

theorem prefix_succ (events : Nat → Microevent) (n : Nat) :
    prefixOf events (n + 1) = prefixOf events n ++ [events n] := by
  simp [prefixOf, List.range_succ]

/-- An admitted infinite channel run without a stop: every microevent is an
    admitted step and is authorized by the policy on its public prefix. -/
structure InfiniteRun (law : Law) (row : Triad) (policy : ChannelPolicy) (origin : Config) where
  events : Nat → Microevent
  configs : Nat → Config
  initial : configs 0 = origin
  step : ∀ n, Ethos.Verification.Channel.ChannelStep law row (configs n) (events n) (configs (n + 1))
  authorized : ∀ n,
    ((configs n).phase = .Idle ∧ ∃ u, events n = .Send u ∧ policy (prefixOf events n) = .send u) ∨
      ((configs n).phase ≠ .Idle ∧ policy (prefixOf events n) = .continue)

/-- Every finite prefix of an infinite run is a channel run. -/
theorem InfiniteRun.prefix_run {law : Law} {row : Triad} {policy : ChannelPolicy} {origin : Config}
    (run : InfiniteRun law row policy origin) (n : Nat) :
    ChannelRun law row policy origin (prefixOf run.events n) (run.configs n) := by
  induction n with
  | zero => rw [run.initial]; exact .start
  | succ n ih =>
    rw [prefix_succ]
    rcases run.authorized n with ⟨idle, u, sent, sends⟩ | ⟨busy, continues⟩
    · have step := run.step n
      rw [sent] at step ⊢
      exact .send ih idle sends step
    · exact .environment ih busy continues (run.step n)

/-- The lift of a baseline regulation policy: at an idle-ending word, send the
    pull the policy selects on the erased history; otherwise continue. -/
def liftRich (policy : Ethos.Verification.Regulation.RichPolicy) (startup : State) : ChannelPolicy :=
  fun w =>
    if endsIdle w then
      match Ethos.Verification.Channel.eraseWord ⟨none, none⟩ w with
      | ok (_, erased) => .send (policy startup erased)
      | _ => .continue
    else .continue

theorem lift_rich_value (policy : Ethos.Verification.Regulation.RichPolicy) (startup : State)
    (w : List Microevent) :
    liftRich policy startup w =
      if endsIdle w then .send (policy startup (erasePure ⟨none, none⟩ w).2) else .continue := by
  simp only [liftRich, erase_word_pure]

/-- One expanded transaction erases to its event from any ledger: the send
    resets it. -/
theorem erase_expand_any (ledger : Ledger) (waits : Bool × Bool) (event : BaseEvent)
    (rest : List Microevent) :
    erasePure ledger (Ethos.Verification.Channel.expand waits event ++ rest) =
      ((erasePure ⟨none, none⟩ rest).1, event :: (erasePure ⟨none, none⟩ rest).2) := by
  obtain ⟨commandWait, reportWait⟩ := waits
  obtain ⟨drawn, output, stage, lean⟩ := event
  cases commandWait <;> cases reportWait <;>
    simp [Ethos.Verification.Channel.expand, erasePure, emitted,
      Ethos.Verification.Channel.eraseF, Ethos.Verification.Channel.toReport, to_from]

theorem erase_expand_all (blocks : List ((Bool × Bool) × BaseEvent)) :
    erasePure ⟨none, none⟩ (Ethos.Verification.Channel.expandAll blocks) =
      (⟨none, none⟩, blocks.map Prod.snd) := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨waits, event⟩ := block
    simp only [Ethos.Verification.Channel.expandAll]
    rw [erase_expand_cons, ih]; rfl

theorem expand_all_append (left right : List ((Bool × Bool) × BaseEvent)) :
    Ethos.Verification.Channel.expandAll (left ++ right) =
      Ethos.Verification.Channel.expandAll left ++ Ethos.Verification.Channel.expandAll right := by
  induction left with
  | nil => rfl
  | cons block rest ih => simp [Ethos.Verification.Channel.expandAll, ih]

theorem ends_idle_expand (waits : Bool × Bool) (event : BaseEvent) :
    endsIdle (Ethos.Verification.Channel.expand waits event) = true := by
  obtain ⟨commandWait, reportWait⟩ := waits
  cases commandWait <;> cases reportWait <;>
    simp [Ethos.Verification.Channel.expand, endsIdle, isReceive]

theorem ends_idle_append (left right : List Microevent) (nonempty : right ≠ []) :
    endsIdle (left ++ right) = endsIdle right := by
  simp only [endsIdle, List.getLast?_append]
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr nonempty)
  simp [hx]

theorem ends_idle_expand_all (blocks : List ((Bool × Bool) × BaseEvent)) :
    endsIdle (Ethos.Verification.Channel.expandAll blocks) = true := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    simp only [Ethos.Verification.Channel.expandAll]
    by_cases empty : Ethos.Verification.Channel.expandAll rest = []
    · rw [empty, List.append_nil]; exact ends_idle_expand _ _
    · rw [ends_idle_append _ _ empty]; exact ih

section Disturbed

variable {row : Triad} {policy : Ethos.Verification.Regulation.RichPolicy} {startup : State}

/-- The worst-case expansion of a baseline run: microevent `5 k + i` is the
    `i`-th microevent of transaction `k` under both waits. -/
def expandedEvent (run : Ethos.Verification.Regulation.Run .Disturbed row policy startup) (t : Nat) :
    Microevent :=
  let k := t / 5
  match t % 5 with
  | 0 => .Send (policy startup (run.history k))
  | 1 => .Wait
  | 2 => .Apply (run.reports k).output
  | 3 => .Wait
  | _ => .Receive ⟨Ethos.Verification.Channel.fromStage (run.reports k).stage, (run.reports k).lean⟩

def expandedConfig (run : Ethos.Verification.Regulation.Run .Disturbed row policy startup) (t : Nat) :
    Config :=
  let k := t / 5
  let pending := some (Ethos.Verification.Channel.fromStage (run.reports k).stage)
  match t % 5 with
  | 0 => ⟨.Idle, ⟨Ethos.Verification.Channel.ofAugmented (run.states k), none⟩⟩
  | 1 => ⟨.Command (policy startup (run.history k)) 0#u8,
      ⟨Ethos.Verification.Channel.ofAugmented (run.states k), none⟩⟩
  | 2 => ⟨.Command (policy startup (run.history k)) 1#u8,
      ⟨Ethos.Verification.Channel.ofAugmented (run.states k), none⟩⟩
  | 3 => ⟨.Report 0#u8, ⟨Ethos.Verification.Channel.ofAugmented (run.states (k + 1)), pending⟩⟩
  | _ => ⟨.Report 1#u8, ⟨Ethos.Verification.Channel.ofAugmented (run.states (k + 1)), pending⟩⟩

private theorem block_index (t : Nat) : ∃ k i, i < 5 ∧ t = 5 * k + i :=
  ⟨t / 5, t % 5, Nat.mod_lt _ (by decide), (Nat.div_add_mod t 5).symm⟩

theorem expanded_step (run : Ethos.Verification.Regulation.Run .Disturbed row policy startup)
    (t : Nat) :
    Ethos.Verification.Channel.ChannelStep .Disturbed row (expandedConfig run t) (expandedEvent run t)
      (expandedConfig run (t + 1)) := by
  obtain ⟨k, i, small, rfl⟩ := block_index t
  have step := (Ethos.Verification.Channel.step_iff_applies .Disturbed row
    (policy startup (run.history k)) (run.reports k)
    (Ethos.Verification.Channel.ofAugmented (run.states k))
    (Ethos.Verification.Channel.ofAugmented (run.states (k + 1)))).mp (run.step k)
  obtain ⟨applied, observed⟩ := step
  unfold expandedEvent expandedConfig
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · rw [show (5 * k + 0) / 5 = k by omega, show (5 * k + 0) % 5 = 0 by omega,
      show (5 * k + 0 + 1) / 5 = k by omega, show (5 * k + 0 + 1) % 5 = 1 by omega]
    simp [Ethos.Verification.Channel.ChannelStep]
  · rw [show (5 * k + 1) / 5 = k by omega, show (5 * k + 1) % 5 = 1 by omega,
      show (5 * k + 1 + 1) / 5 = k by omega, show (5 * k + 1 + 1) % 5 = 2 by omega]
    simp [Ethos.Verification.Channel.ChannelStep]
  · rw [show (5 * k + 2) / 5 = k by omega, show (5 * k + 2) % 5 = 2 by omega,
      show (5 * k + 2 + 1) / 5 = k by omega, show (5 * k + 2 + 1) % 5 = 3 by omega]
    simp only [Ethos.Verification.Channel.ChannelStep]
    exact ⟨trivial, trivial, by simp, applied⟩
  · rw [show (5 * k + 3) / 5 = k by omega, show (5 * k + 3) % 5 = 3 by omega,
      show (5 * k + 3 + 1) / 5 = k by omega, show (5 * k + 3 + 1) % 5 = 4 by omega]
    simp [Ethos.Verification.Channel.ChannelStep]
  · rw [show (5 * k + 4) / 5 = k by omega, show (5 * k + 4) % 5 = 4 by omega,
      show (5 * k + 4 + 1) / 5 = k + 1 by omega, show (5 * k + 4 + 1) % 5 = 0 by omega]
    simp only [Ethos.Verification.Channel.ChannelStep]
    refine ⟨_, rfl, ?_⟩
    and_intros
    all_goals first | trivial | rfl | skip
    rw [observed]
    generalize run.reports k = report
    obtain ⟨_, stage, _⟩ := report
    cases stage <;> rfl

/-- The completed baseline event of round `k`. -/
def roundEvent (run : Ethos.Verification.Regulation.Run .Disturbed row policy startup) (k : Nat) :
    BaseEvent :=
  (policy startup (run.history k), run.reports k)

theorem history_rounds (run : Ethos.Verification.Regulation.Run .Disturbed row policy startup)
    (k : Nat) : run.history k = (List.range k).map (roundEvent run) := by
  induction k with
  | zero => rw [run.initial_history]; rfl
  | succ k ih =>
    rw [run.next_history, List.range_succ, List.map_append]
    simp [roundEvent, ih]

theorem expanded_block (run : Ethos.Verification.Regulation.Run .Disturbed row policy startup)
    (k : Nat) :
    [expandedEvent run (5 * k), expandedEvent run (5 * k + 1), expandedEvent run (5 * k + 2),
      expandedEvent run (5 * k + 3), expandedEvent run (5 * k + 4)] =
      Ethos.Verification.Channel.expand (true, true) (roundEvent run k) := by
  unfold expandedEvent
  rw [show 5 * k / 5 = k by omega, show 5 * k % 5 = 0 by omega,
    show (5 * k + 1) / 5 = k by omega, show (5 * k + 1) % 5 = 1 by omega,
    show (5 * k + 2) / 5 = k by omega, show (5 * k + 2) % 5 = 2 by omega,
    show (5 * k + 3) / 5 = k by omega, show (5 * k + 3) % 5 = 3 by omega,
    show (5 * k + 4) / 5 = k by omega, show (5 * k + 4) % 5 = 4 by omega]
  simp [Ethos.Verification.Channel.expand, roundEvent]

theorem expanded_prefix (run : Ethos.Verification.Regulation.Run .Disturbed row policy startup)
    (k : Nat) :
    prefixOf (expandedEvent run) (5 * k) =
      Ethos.Verification.Channel.expandAll ((List.range k).map fun i => ((true, true), roundEvent run i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 5 * (k + 1) = 5 * k + 4 + 1 by omega, prefix_succ, prefix_succ, prefix_succ, prefix_succ,
      prefix_succ, ih, List.range_succ, List.map_append, expand_all_append]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [show (List.map (fun i => ((true, true), roundEvent run i)) [k]) = [((true, true), roundEvent run k)]
      from rfl]
    simp only [Ethos.Verification.Channel.expandAll, List.append_nil, ← expanded_block run k]

theorem expanded_erasure (run : Ethos.Verification.Regulation.Run .Disturbed row policy startup)
    (k : Nat) : (erasePure ⟨none, none⟩ (prefixOf (expandedEvent run) (5 * k))).2 = run.history k := by
  rw [expanded_prefix, erase_expand_all, history_rounds, List.map_map]; rfl

theorem expanded_authorized (run : Ethos.Verification.Regulation.Run .Disturbed row policy startup)
    (t : Nat) :
    ((expandedConfig run t).phase = .Idle ∧ ∃ u, expandedEvent run t = .Send u ∧
        liftRich policy startup (prefixOf (expandedEvent run) t) = .send u) ∨
      ((expandedConfig run t).phase ≠ .Idle ∧
        liftRich policy startup (prefixOf (expandedEvent run) t) = .continue) := by
  obtain ⟨k, i, small, rfl⟩ := block_index t
  have before : ∀ j, j < 4 → endsIdle (prefixOf (expandedEvent run) (5 * k + j + 1)) = false := by
    intro j hj
    rw [prefix_succ, ends_idle_snoc]
    unfold expandedEvent
    rw [show (5 * k + j) % 5 = j by omega]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  by_cases zero : i = 0
  · subst zero
    left
    refine ⟨?_, policy startup (run.history k), ?_, ?_⟩
    · unfold expandedConfig; rw [show (5 * k + 0) % 5 = 0 by omega]; rfl
    · unfold expandedEvent; rw [show (5 * k + 0) % 5 = 0 by omega, show (5 * k + 0) / 5 = k by omega]; rfl
    · rw [lift_rich_value, Nat.add_zero, expanded_prefix, if_pos (ends_idle_expand_all _),
        ← expanded_prefix, expanded_erasure]
  · right
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine ⟨?_, ?_⟩
    · unfold expandedConfig
      rw [show (5 * k + (j + 1)) % 5 = j + 1 by omega]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp
    · rw [lift_rich_value, ← Nat.add_assoc, before j (by omega)]; rfl

end Disturbed

/-- **The Disturbed obstruction on lifted runs** (RQ23 §8.5). For every
    baseline regulation policy, startup sample and initial current lean, some
    admitted infinite Disturbed channel run of the lifted policy has a
    nonmiddle application output at every application after the first, the
    application of transaction `k + 1` at microevent `applicationTime (k + 1)`
    (counting from one). It is the worst-case expansion of
    `disturbed_every_round_after_first`. Lifted policies only: an arbitrary
    channel policy needs the lowering direction. -/
theorem disturbed_lifted_obstruction (row : Triad) (policy : Ethos.Verification.Regulation.RichPolicy)
    (startup current : State) :
    ∃ run : InfiniteRun .Disturbed row (liftRich policy startup) ⟨.Idle, ⟨⟨startup, current⟩, none⟩⟩,
      ∀ k, 1 ≤ k → ∃ o, run.events (applicationTime (k + 1) - 1) = .Apply o ∧
        ok o ≠ Ethos.Verification.DelayedEvidence.atState row .«Μέσον» := by
  obtain ⟨base, initialCurrent, _, bad⟩ :=
    Ethos.Verification.DisturbedRegulation.disturbed_every_round_after_first row policy startup current
  have origin : expandedConfig base 0 = ⟨.Idle, ⟨⟨startup, current⟩, none⟩⟩ := by
    show (⟨.Idle, ⟨Ethos.Verification.Channel.ofAugmented (base.states 0), none⟩⟩ : Config) = _
    simp only [Ethos.Verification.Channel.ofAugmented, base.initial_old, initialCurrent]
  refine ⟨InfiniteRun.mk (expandedEvent base) (expandedConfig base) origin (expanded_step base)
      (expanded_authorized base),
    fun k later => ⟨(base.reports k).output, ?_, bad k later⟩⟩
  have time : applicationTime (k + 1) - 1 = 5 * k + 2 := by simp only [applicationTime]; omega
  rw [time]
  show expandedEvent base (5 * k + 2) = _
  unfold expandedEvent
  rw [show (5 * k + 2) % 5 = 2 by omega, show (5 * k + 2) / 5 = k by omega]
  rfl


/-! ### Forward: every infinite lifted run erases to a baseline run -/

/-- The microevents `n, n + 1, ..., n + d - 1`. -/
def segment (events : Nat → Microevent) (n d : Nat) : List Microevent :=
  (List.range d).map fun i => events (n + i)

theorem segment_succ (events : Nat → Microevent) (n d : Nat) :
    segment events n (d + 1) = segment events n d ++ [events (n + d)] := by
  simp [segment, List.range_succ]

theorem prefix_add (events : Nat → Microevent) (n d : Nat) :
    prefixOf events (n + d) = prefixOf events n ++ segment events n d := by
  induction d with
  | zero => simp [segment]
  | succ d ih => rw [← Nat.add_assoc, prefix_succ, ih, segment_succ, List.append_assoc]

theorem erase_pure_append (ledger : Ledger) (left right : List Microevent) :
    erasePure ledger (left ++ right) =
      ((erasePure (erasePure ledger left).1 right).1,
        (erasePure ledger left).2 ++ (erasePure (erasePure ledger left).1 right).2) := by
  induction left generalizing ledger with
  | nil => rfl
  | cons e rest ih => simp [erasePure, ih]

theorem receipts_append (left right : List Microevent) :
    receipts (left ++ right) = receipts left + receipts right := by
  simp [receipts, List.filter_append]

theorem receipts_expand (waits : Bool × Bool) (event : BaseEvent) :
    receipts (Ethos.Verification.Channel.expand waits event) = 1 := by
  obtain ⟨commandWait, reportWait⟩ := waits
  cases commandWait <;> cases reportWait <;>
    simp [Ethos.Verification.Channel.expand, receipts, isReceive]

theorem receipts_expand_all (blocks : List ((Bool × Bool) × BaseEvent)) :
    receipts (Ethos.Verification.Channel.expandAll blocks) = blocks.length := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    simp only [Ethos.Verification.Channel.expandAll, receipts_append, receipts_expand, ih,
      List.length_cons]; omega

/-- Before its receipt, a transaction has no receipt. -/
theorem receipts_take_expand (waits : Bool × Bool) (event : BaseEvent) (i : Nat)
    (short : i < (Ethos.Verification.Channel.expand waits event).length) :
    receipts ((Ethos.Verification.Channel.expand waits event).take i) = 0 := by
  obtain ⟨commandWait, reportWait⟩ := waits
  cases commandWait <;> cases reportWait <;>
    simp [Ethos.Verification.Channel.expand] at short <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i) with
      rfl | rfl | rfl | rfl | rfl | big <;>
    first | omega | simp [Ethos.Verification.Channel.expand, receipts, isReceive]

/-- The only application of a transaction carries its event's output. -/
theorem expand_apply (waits : Bool × Bool) (event : BaseEvent) (i : Nat) (o : Spectrum)
    (at_i : (Ethos.Verification.Channel.expand waits event)[i]? = some (.Apply o)) :
    o = event.2.output := by
  obtain ⟨commandWait, reportWait⟩ := waits
  cases commandWait <;> cases reportWait <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i) with
      rfl | rfl | rfl | rfl | rfl | big <;>
    simp [Ethos.Verification.Channel.expand] at at_i <;>
    first | exact at_i.symm | (rw [List.getElem?_eq_none (by simp; omega)] at at_i; cases at_i)

section Forward

variable {law : Law} {row : Triad} {policy : Ethos.Verification.Regulation.RichPolicy}
  {startup : State} {origin : Config}

theorem segment_walk (R : InfiniteRun law row (liftRich policy startup) origin) (n d : Nat) :
    Ethos.Verification.Channel.Walk law row (R.configs n) (segment R.events n d) (R.configs (n + d)) := by
  induction d with
  | zero => exact .nil _
  | succ d ih =>
    rw [segment_succ, ← Nat.add_assoc]
    exact ih.append (.cons (R.step (n + d)) (.nil _))

theorem exists_receipt (R : InfiniteRun law row (liftRich policy startup) origin) (n : Nat) :
    ∃ m, n ≤ m ∧ isReceive (R.events m) = true := by
  have potential := walk_transit (segment_walk R n 5)
  have bounded := transit_le (R.configs (n + 5)).phase
  have positive : 0 < receipts (segment R.events n 5) := by
    simp only [segment, List.length_map, List.length_range] at potential ⊢; omega
  simp only [receipts, List.length_pos_iff, ne_eq, List.filter_eq_nil_iff, not_forall,
    Bool.not_eq_true] at positive
  obtain ⟨x, member, receipt⟩ := positive
  simp only [segment, List.mem_map, List.mem_range] at member
  obtain ⟨i, _, rfl⟩ := member
  exact ⟨n + i, by omega, by simpa using receipt⟩

/-- The receipt that closes the transaction open at `n`. -/
noncomputable def nextReceipt (R : InfiniteRun law row (liftRich policy startup) origin) (n : Nat) :
    Nat := by
  classical exact Nat.find (exists_receipt R n)

/-- The `k`-th idle boundary: `0`, then one past each receipt. -/
noncomputable def boundary (R : InfiniteRun law row (liftRich policy startup) origin) : Nat → Nat
  | 0 => 0
  | k + 1 => nextReceipt R (boundary R k) + 1

theorem next_receipt_spec (R : InfiniteRun law row (liftRich policy startup) origin) (n : Nat) :
    n ≤ nextReceipt R n ∧ isReceive (R.events (nextReceipt R n)) = true ∧
      ∀ m, n ≤ m → m < nextReceipt R n → isReceive (R.events m) = false := by
  classical
  have spec := Nat.find_spec (exists_receipt R n)
  refine ⟨?_, ?_, fun m low high => ?_⟩
  · unfold nextReceipt; convert spec.1
  · unfold nextReceipt; convert spec.2
  · have := Nat.find_min (exists_receipt R n) (m := m) (by unfold nextReceipt at high; convert high)
    simp only [not_and, Bool.not_eq_true] at this
    exact this low

theorem boundary_lt (R : InfiniteRun law row (liftRich policy startup) origin) (k : Nat) :
    boundary R k < boundary R (k + 1) := by
  have := (next_receipt_spec R (boundary R k)).1
  show boundary R k < nextReceipt R (boundary R k) + 1; omega

theorem boundary_ge (R : InfiniteRun law row (liftRich policy startup) origin) (k : Nat) :
    k ≤ boundary R k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := boundary_lt R k; omega

/-- The history erased at the `k`-th idle boundary. -/
def erasedAt (R : InfiniteRun law row (liftRich policy startup) origin) (n : Nat) : List BaseEvent :=
  (erasePure ⟨none, none⟩ (prefixOf R.events n)).2

theorem boundary_idle (R : InfiniteRun law row (liftRich policy startup) origin)
    (idle : origin.phase = .Idle) (cleared : origin.hidden.pending = none) (k : Nat) :
    (R.configs (boundary R k)).phase = .Idle ∧ (R.configs (boundary R k)).hidden.pending = none := by
  cases k with
  | zero =>
    show (R.configs 0).phase = .Idle ∧ (R.configs 0).hidden.pending = none
    rw [R.initial]; exact ⟨idle, cleared⟩
  | succ k =>
    have receipt := (next_receipt_spec R (boundary R k)).2.1
    have step := R.step (nextReceipt R (boundary R k))
    show (R.configs (nextReceipt R (boundary R k) + 1)).phase = .Idle ∧ _
    generalize R.events (nextReceipt R (boundary R k)) = e at step receipt
    cases e with
    | Receive sample => exact receive_step step
    | _ => simp [isReceive] at receipt

/-- Between consecutive idle boundaries lies exactly one transaction. -/
theorem boundary_transaction (R : InfiniteRun law row (liftRich policy startup) origin)
    (idle : origin.phase = .Idle) (cleared : origin.hidden.pending = none) (k : Nat) :
    ∃ (waits : Bool × Bool) (event : BaseEvent),
      segment R.events (boundary R k) (boundary R (k + 1) - boundary R k) =
        Ethos.Verification.Channel.expand waits event := by
  have walk := segment_walk R (boundary R k) (boundary R (k + 1) - boundary R k)
  rw [show boundary R k + (boundary R (k + 1) - boundary R k) = boundary R (k + 1) by
    have := boundary_lt R k; omega] at walk
  obtain ⟨erased, waits, _, sized, normal⟩ :=
    idle_normal_form walk (boundary_idle R idle cleared k).1 (boundary_idle R idle cleared (k + 1)).1
  have once : receipts (segment R.events (boundary R k) (boundary R (k + 1) - boundary R k)) = 1 := by
    have spec := next_receipt_spec R (boundary R k)
    have width : boundary R (k + 1) - boundary R k =
        (nextReceipt R (boundary R k) - boundary R k) + 1 := by
      show nextReceipt R (boundary R k) + 1 - boundary R k = _; omega
    rw [width, segment_succ, receipts_append]
    have quiet : receipts (segment R.events (boundary R k) (nextReceipt R (boundary R k) - boundary R k)) = 0 := by
      simp only [receipts, List.length_eq_zero_iff, List.filter_eq_nil_iff, segment, List.mem_map,
        List.mem_range]
      rintro _ ⟨i, small, rfl⟩
      simp [spec.2.2 (boundary R k + i) (by omega) (by omega)]
    rw [quiet, show boundary R k + (nextReceipt R (boundary R k) - boundary R k) =
      nextReceipt R (boundary R k) by omega]
    simp [receipts, spec.2.1]
  rw [normal, receipts_expand_all, List.length_zip, sized, Nat.min_self] at once
  match erased, waits, sized, once with
  | [event], [waits], _, _ =>
    exact ⟨waits, event, by rw [normal]; simp [Ethos.Verification.Channel.expandAll]⟩

theorem boundary_width (R : InfiniteRun law row (liftRich policy startup) origin) (k : Nat) :
    boundary R k + (boundary R (k + 1) - boundary R k) = boundary R (k + 1) := by
  have := boundary_lt R k; omega

theorem boundary_ends_idle (R : InfiniteRun law row (liftRich policy startup) origin)
    (idle : origin.phase = .Idle) (cleared : origin.hidden.pending = none) (k : Nat) :
    endsIdle (prefixOf R.events (boundary R k)) = true :=
  (walk_phase (R.prefix_run _).walk idle).mp (boundary_idle R idle cleared k).1

section Transaction

variable (R : InfiniteRun law row (liftRich policy startup) origin)
  (idle : origin.phase = .Idle) (cleared : origin.hidden.pending = none)

include idle cleared

/-- The wait pattern and baseline event of transaction `k`. -/
noncomputable def txWaits (k : Nat) : Bool × Bool :=
  Classical.choose (boundary_transaction R idle cleared k)

noncomputable def txEvent (k : Nat) : BaseEvent :=
  Classical.choose (Classical.choose_spec (boundary_transaction R idle cleared k))

theorem tx_spec (k : Nat) :
    segment R.events (boundary R k) (boundary R (k + 1) - boundary R k) =
      Ethos.Verification.Channel.expand (txWaits R idle cleared k) (txEvent R idle cleared k) :=
  Classical.choose_spec (Classical.choose_spec (boundary_transaction R idle cleared k))

theorem prefix_boundary_succ (k : Nat) :
    prefixOf R.events (boundary R (k + 1)) = prefixOf R.events (boundary R k) ++
      Ethos.Verification.Channel.expand (txWaits R idle cleared k) (txEvent R idle cleared k) := by
  rw [← tx_spec R idle cleared k, ← prefix_add, boundary_width]

theorem erased_boundary_succ (k : Nat) :
    erasedAt R (boundary R (k + 1)) = erasedAt R (boundary R k) ++ [txEvent R idle cleared k] := by
  unfold erasedAt
  rw [prefix_boundary_succ R idle cleared k, erase_pure_append,
    show Ethos.Verification.Channel.expand (txWaits R idle cleared k) (txEvent R idle cleared k) =
      Ethos.Verification.Channel.expand (txWaits R idle cleared k) (txEvent R idle cleared k) ++ [] by simp,
    erase_expand_any]
  rfl

theorem receipts_boundary (k : Nat) : receipts (prefixOf R.events (boundary R k)) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefix_boundary_succ R idle cleared k, receipts_append, ih, receipts_expand]

/-- The pull of transaction `k` is the policy's choice on the history erased
    at its idle boundary. -/
theorem tx_pull (k : Nat) :
    (txEvent R idle cleared k).1 = policy startup (erasedAt R (boundary R k)) := by
  have head : (segment R.events (boundary R k) (boundary R (k + 1) - boundary R k)).head? =
      some (R.events (boundary R k)) := by
    have := boundary_lt R k
    obtain ⟨d, hd⟩ : ∃ d, boundary R (k + 1) - boundary R k = d + 1 :=
      ⟨boundary R (k + 1) - boundary R k - 1, by omega⟩
    rw [hd]; simp [segment, List.range_succ_eq_map]
  rw [tx_spec R idle cleared k] at head
  have sent : R.events (boundary R k) = .Send (txEvent R idle cleared k).1 := by
    obtain ⟨commandWait, reportWait⟩ := txWaits R idle cleared k
    simp [Ethos.Verification.Channel.expand] at head
    exact head.symm
  rcases R.authorized (boundary R k) with ⟨_, u, event, sends⟩ | ⟨busy, _⟩
  · rw [sent] at event
    rw [channel.Microevent.Send.inj event]
    rw [lift_rich_value, if_pos (boundary_ends_idle R idle cleared k)] at sends
    exact (ChannelDecision.send.inj sends).symm
  · exact absurd (boundary_idle R idle cleared k).1 busy

/-- Transaction `k` is one baseline step between the plants at its idle
    boundaries. -/
theorem tx_step (k : Nat) :
    Ethos.Verification.DelayedEvidence.Step (Ethos.Verification.Channel.toModel law) row
      (txEvent R idle cleared k).1 (txEvent R idle cleared k).2
      (Ethos.Verification.Channel.toAugmented (R.configs (boundary R k)).hidden.plant)
      (Ethos.Verification.Channel.toAugmented (R.configs (boundary R (k + 1))).hidden.plant) := by
  have walk := segment_walk R (boundary R k) (boundary R (k + 1) - boundary R k)
  rw [boundary_width, tx_spec R idle cleared k] at walk
  obtain ⟨idleK, quietK⟩ := boundary_idle R idle cleared k
  have related : Ethos.Verification.Channel.Sim law row (R.configs (boundary R k)) ⟨none, none⟩
      (Ethos.Verification.Channel.toAugmented (R.configs (boundary R k)).hidden.plant) := by
    unfold Ethos.Verification.Channel.Sim; rw [idleK]; exact ⟨quietK, rfl, rfl⟩
  obtain ⟨final, emitted', base', erasedRun, chain, related', _⟩ :=
    Ethos.Verification.Channel.erase_sound law row walk ⟨none, none⟩ _ related
  rw [erase_word_pure,
    show Ethos.Verification.Channel.expand (txWaits R idle cleared k) (txEvent R idle cleared k) =
      Ethos.Verification.Channel.expand (txWaits R idle cleared k) (txEvent R idle cleared k) ++ [] by simp,
    erase_expand_any] at erasedRun
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok.inj erasedRun)
  have endpoint := (sim_idle (boundary_idle R idle cleared (k + 1)).1 related').2.1
  subst endpoint
  generalize txEvent R idle cleared k = ev at chain ⊢
  obtain ⟨drawn, report⟩ := ev
  cases chain with
  | cons step rest => cases rest; exact step

/-- **Forward consistency for lifted regulation policies**: the erased
    transactions of an infinite lifted run form an admitted baseline run of
    the same policy from the same startup. -/
noncomputable def baseRun (sampled : origin.hidden.plant.old = startup) :
    Ethos.Verification.Regulation.Run (Ethos.Verification.Channel.toModel law) row policy startup where
  states k := Ethos.Verification.Channel.toAugmented (R.configs (boundary R k)).hidden.plant
  reports k := (txEvent R idle cleared k).2
  history k := erasedAt R (boundary R k)
  initial_old := by
    show (R.configs 0).hidden.plant.old = startup
    rw [R.initial]; exact sampled
  initial_history := rfl
  next_history k := by
    rw [erased_boundary_succ R idle cleared k, ← tx_pull R idle cleared k]
  step k := by
    rw [← tx_pull R idle cleared k]; exact tx_step R idle cleared k

end Transaction

end Forward


theorem segment_get (events : Nat → Microevent) (n d i : Nat) (small : i < d) :
    (segment events n d)[i]? = some (events (n + i)) := by
  simp [segment, small]

theorem segment_take (events : Nat → Microevent) (n d i : Nat) (small : i ≤ d) :
    (segment events n d).take i = segment events n i := by
  simp only [segment, ← List.map_take, List.take_range, Nat.min_eq_left small]

/-- **Lifted regulation** (RQ23 §8.5). If every baseline run of a regulation
    policy from a startup is good from round `cutoff` on (`GoodAt run n` for
    `n ≥ cutoff`, rounds counted from zero), then in every admitted infinite
    channel run of its lift from an idle origin with that startup sample,
    every application after `cutoff` completed transactions, that is from
    transaction `cutoff + 1` on (counted from one), publishes the row's
    middle, under every admitted wait pattern. -/
theorem lifted_regulation (law : Law) (row : Triad) (policy : Ethos.Verification.Regulation.RichPolicy)
    (startup : State) (cutoff : Nat)
    (good : ∀ (base : Ethos.Verification.Regulation.Run (Ethos.Verification.Channel.toModel law) row
      policy startup) n, cutoff ≤ n → Ethos.Verification.Regulation.GoodAt base n)
    (origin : Config) (idle : origin.phase = .Idle) (cleared : origin.hidden.pending = none)
    (sampled : origin.hidden.plant.old = startup)
    (R : InfiniteRun law row (liftRich policy startup) origin) (t : Nat) (o : Spectrum)
    (applied : R.events t = .Apply o) (late : cutoff ≤ receipts (prefixOf R.events t)) :
    ok o = Ethos.Verification.DelayedEvidence.atState row .«Μέσον» := by
  classical
  have ex : ∃ k, t < boundary R (k + 1) := ⟨t, by have := boundary_ge R (t + 1); omega⟩
  obtain ⟨k, hk, lo⟩ : ∃ k, t < boundary R (k + 1) ∧ boundary R k ≤ t := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases h : Nat.find ex with _ | j
    · exact Nat.zero_le _
    · have := Nat.find_min ex (show j < Nat.find ex by omega)
      simp only [not_lt] at this; exact this
  obtain ⟨i, rfl⟩ : ∃ i, t = boundary R k + i := ⟨t - boundary R k, by omega⟩
  have small : i < boundary R (k + 1) - boundary R k := by omega
  have spec := tx_spec R idle cleared k
  have at_i := segment_get R.events (boundary R k) _ i small
  rw [spec, applied] at at_i
  have output := expand_apply _ _ i o at_i
  have counted : receipts (prefixOf R.events (boundary R k + i)) = k := by
    rw [prefix_add, receipts_append, receipts_boundary R idle cleared k,
      ← segment_take R.events (boundary R k) _ i small.le, spec,
      receipts_take_expand _ _ i (by rw [← spec]; simpa [segment] using small), Nat.add_zero]
  rw [counted] at late
  have := good (baseRun R idle cleared sampled) k late
  rw [output]; exact this

private theorem known_law (law : Law) (notDisturbed : law ≠ .Disturbed) :
    Ethos.Verification.Regulation.KnownLaw (Ethos.Verification.Channel.toModel law) := by
  cases law
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl notDisturbed

/-- The known-law cutoff on lifted runs: one regulation policy for a known
    law and cutoff 1. After one completed transaction, from transaction two
    on, every application of every admitted infinite lifted run publishes the
    middle; transaction two applies at microevent `applicationTime 2 = 8`
    under worst-case waits. -/
theorem known_lifted_regulation (observer : Ethos.Verification.Regulation.Observer) (law : Law)
    (notDisturbed : law ≠ .Disturbed) (row : Triad) :
    ∃ policy : Ethos.Verification.Regulation.RichPolicy, ∀ (startup : State) (origin : Config),
      origin.phase = .Idle → origin.hidden.pending = none → origin.hidden.plant.old = startup →
      ∀ (R : InfiniteRun law row (liftRich policy startup) origin) t o, R.events t = .Apply o →
        1 ≤ receipts (prefixOf R.events t) →
        ok o = Ethos.Verification.DelayedEvidence.atState row .«Μέσον» := by
  obtain ⟨policy, cutoff, rfl, _, good⟩ := Ethos.Verification.Regulation.known_uniform_regulation
    observer (Ethos.Verification.Channel.toModel law) (known_law law notDisturbed) row
  exact ⟨policy, fun startup origin idle cleared sampled R t o applied late =>
    lifted_regulation law row policy startup 1 (good startup) origin idle cleared sampled R t o
      applied late⟩

/-- The pair cutoff on lifted runs: one policy for every row and both
    undisturbed laws, cutoff 3. After three completed transactions, from
    transaction four on, every application publishes the middle; transaction
    four applies at microevent `applicationTime 4 = 18` under worst-case
    waits. -/
theorem pair_lifted_regulation :
    ∃ policy : Ethos.Verification.Regulation.RichPolicy, ∀ (row : Triad) (law : Law),
      law ≠ .Disturbed → ∀ (startup : State) (origin : Config),
      origin.phase = .Idle → origin.hidden.pending = none → origin.hidden.plant.old = startup →
      ∀ (R : InfiniteRun law row (liftRich policy startup) origin) t o, R.events t = .Apply o →
        3 ≤ receipts (prefixOf R.events t) →
        ok o = Ethos.Verification.DelayedEvidence.atState row .«Μέσον» := by
  obtain ⟨policy, cutoff, rfl, uniform⟩ := Ethos.Verification.PairRegulation.pair_uniform_regulation
  exact ⟨policy, fun row law notDisturbed startup origin idle cleared sampled R t o applied late =>
    lifted_regulation law row policy startup 3
      ((uniform row).2 _ (known_law law notDisturbed) startup) origin idle cleared sampled R t o
      applied late⟩


/-! ## Terminal-row homogeneity of the bundle's pair tree (RQ23 §8.3, stretch)

The executable sufficient test for early readout: at an act node, for each
application output (the rich slots `6 y, ..., 6 y + 5` share output `y`),
every non-sentinel slot points to a stop, all with one claim. Only the test
is checked here; the semantic early-readout theorem (the claim true at the
application, before the receipt) is not proved in this module. -/

/-- The non-sentinel children of a node among the six slots of output `y`. -/
def outputChildren (cert : delayed_evidence.Certificate) (k y : Nat) : List U8 :=
  ((List.range 6).map fun j =>
    Ethos.Verification.Certificate.childAt (Ethos.Verification.Certificate.nodeAt cert k) (6 * y + j)).filter
    (· != 255#u8)

def isStop (cert : delayed_evidence.Certificate) (child : U8) : Bool :=
  decide ((Ethos.Verification.Certificate.nodeAt cert child.val).kind = .Stop)

/-- Every output's children are stops with one claim. -/
def homogeneousB (cert : delayed_evidence.Certificate) (k : Nat) : Bool :=
  (List.range 3).all fun y =>
    match outputChildren cert k y with
    | [] => true
    | first :: rest => isStop cert first && rest.all fun child => isStop cert child &&
        decide ((Ethos.Verification.Certificate.nodeAt cert child.val).claim =
          (Ethos.Verification.Certificate.nodeAt cert first.val).claim)

/-- A deepest pre-application row: an act node all of whose children stop. -/
def deepestB (cert : delayed_evidence.Certificate) (k : Nat) : Bool :=
  decide ((Ethos.Verification.Certificate.nodeAt cert k).kind = .Act) &&
    (List.range 3).all fun y => (outputChildren cert k y).all (isStop cert)

/-- The bundle's rich pair tree has six deepest pre-application rows, nodes
    4, 12, 20, 28, 36 and 44, and every one is terminal-row homogeneous. -/
theorem bundle_rows_homogeneous :
    (List.range 49).filter (deepestB Ethos.Verification.CertificateBundle.richCertificate) =
        [4, 12, 20, 28, 36, 44] ∧
      [4, 12, 20, 28, 36, 44].all (homogeneousB Ethos.Verification.CertificateBundle.richCertificate) =
        true := by
  decide +kernel


/-- info: 'Ethos.Verification.ChannelBridge.step_target_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_target_idle

/-- info: 'Ethos.Verification.ChannelBridge.ends_idle_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ends_idle_snoc

/-- info: 'Ethos.Verification.ChannelBridge.receipts_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms receipts_snoc

/-- info: 'Ethos.Verification.ChannelBridge.receipts_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receipts_cons

/-- info: 'Ethos.Verification.ChannelBridge.walk_phase_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_phase_nonempty

/-- info: 'Ethos.Verification.ChannelBridge.walk_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_phase

/-- info: 'Ethos.Verification.ChannelBridge.idle_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idle_step

/-- info: 'Ethos.Verification.ChannelBridge.command_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms command_step

/-- info: 'Ethos.Verification.ChannelBridge.report_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_step

/-- info: 'Ethos.Verification.ChannelBridge.send_from_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms send_from_idle

/-- info: 'Ethos.Verification.ChannelBridge.receive_from_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms receive_from_report

/-- info: 'Ethos.Verification.ChannelBridge.receive_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms receive_step

/-- info: 'Ethos.Verification.ChannelBridge.sim_idle' does not depend on any axioms -/
#guard_msgs in
#print axioms sim_idle

/-- info: 'Ethos.Verification.ChannelBridge.sim_report' does not depend on any axioms -/
#guard_msgs in
#print axioms sim_report

/-- info: 'Ethos.Verification.ChannelBridge.erase_word_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms erase_word_pure

/-- info: 'Ethos.Verification.ChannelBridge.erase_pure_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_pure_snoc

/-- info: 'Ethos.Verification.ChannelBridge.erase_expand_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_expand_cons

/-- info: 'Ethos.Verification.ChannelBridge.peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms peel

/-- info: 'Ethos.Verification.ChannelBridge.idle_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idle_normal_form

/-- info: 'Ethos.Verification.ChannelBridge.boundary_exact_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_exact_complete

/-- info: 'Ethos.Verification.ChannelBridge.transit_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms transit_le

/-- info: 'Ethos.Verification.ChannelBridge.step_transit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_transit

/-- info: 'Ethos.Verification.ChannelBridge.walk_transit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_transit

/-- info: 'Ethos.Verification.ChannelBridge.completion_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_bound

/-- info: 'Ethos.Verification.ChannelBridge.ChannelRun.walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ChannelRun.walk

/-- info: 'Ethos.Verification.ChannelBridge.lift_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_value

/-- info: 'Ethos.Verification.ChannelBridge.cursor_follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cursor_follows

/-- info: 'Ethos.Verification.ChannelBridge.node_decision_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms node_decision_send

/-- info: 'Ethos.Verification.ChannelBridge.node_decision_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms node_decision_stop

/-- info: 'Ethos.Verification.ChannelBridge.node_decision_ne_continue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms node_decision_ne_continue

/-- info: 'Ethos.Verification.ChannelBridge.lift_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_boundary

/-- info: 'Ethos.Verification.ChannelBridge.lift_forward_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_forward_consistent

/-- info: 'Ethos.Verification.ChannelBridge.checked_certificate_channel_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checked_certificate_channel_sound

/-- info: 'Ethos.Verification.ChannelBridge.bundle_channel_identifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bundle_channel_identifies

/-- info: 'Ethos.Verification.ChannelBridge.expand_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms expand_length

/-- info: 'Ethos.Verification.ChannelBridge.clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clock

/-- info: 'Ethos.Verification.ChannelBridge.clock_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clock_admitted

/-- info: 'Ethos.Verification.ChannelBridge.clock_three' does not depend on any axioms -/
#guard_msgs in
#print axioms clock_three

/-- info: 'Ethos.Verification.ChannelBridge.coarse_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coarse_obstruction

/-- info: 'Ethos.Verification.ChannelBridge.prefix_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms prefix_succ

/-- info: 'Ethos.Verification.ChannelBridge.InfiniteRun.prefix_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms InfiniteRun.prefix_run

/-- info: 'Ethos.Verification.ChannelBridge.lift_rich_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lift_rich_value

/-- info: 'Ethos.Verification.ChannelBridge.erase_expand_any' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_expand_any

/-- info: 'Ethos.Verification.ChannelBridge.erase_expand_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_expand_all

/-- info: 'Ethos.Verification.ChannelBridge.expand_all_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms expand_all_append

/-- info: 'Ethos.Verification.ChannelBridge.ends_idle_expand' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ends_idle_expand

/-- info: 'Ethos.Verification.ChannelBridge.ends_idle_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ends_idle_append

/-- info: 'Ethos.Verification.ChannelBridge.ends_idle_expand_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ends_idle_expand_all

/-- info: 'Ethos.Verification.ChannelBridge.expanded_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expanded_step

/-- info: 'Ethos.Verification.ChannelBridge.history_rounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms history_rounds

/-- info: 'Ethos.Verification.ChannelBridge.expanded_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms expanded_block

/-- info: 'Ethos.Verification.ChannelBridge.expanded_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms expanded_prefix

/-- info: 'Ethos.Verification.ChannelBridge.expanded_erasure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms expanded_erasure

/-- info: 'Ethos.Verification.ChannelBridge.expanded_authorized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expanded_authorized

/-- info: 'Ethos.Verification.ChannelBridge.disturbed_lifted_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disturbed_lifted_obstruction

/-- info: 'Ethos.Verification.ChannelBridge.segment_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms segment_succ

/-- info: 'Ethos.Verification.ChannelBridge.prefix_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms prefix_add

/-- info: 'Ethos.Verification.ChannelBridge.erase_pure_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms erase_pure_append

/-- info: 'Ethos.Verification.ChannelBridge.receipts_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms receipts_append

/-- info: 'Ethos.Verification.ChannelBridge.receipts_expand' depends on axioms: [propext] -/
#guard_msgs in
#print axioms receipts_expand

/-- info: 'Ethos.Verification.ChannelBridge.receipts_expand_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receipts_expand_all

/-- info: 'Ethos.Verification.ChannelBridge.receipts_take_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receipts_take_expand

/-- info: 'Ethos.Verification.ChannelBridge.expand_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_apply

/-- info: 'Ethos.Verification.ChannelBridge.segment_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms segment_walk

/-- info: 'Ethos.Verification.ChannelBridge.exists_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_receipt

/-- info: 'Ethos.Verification.ChannelBridge.next_receipt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_receipt_spec

/-- info: 'Ethos.Verification.ChannelBridge.boundary_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_lt

/-- info: 'Ethos.Verification.ChannelBridge.boundary_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_ge

/-- info: 'Ethos.Verification.ChannelBridge.boundary_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_idle

/-- info: 'Ethos.Verification.ChannelBridge.boundary_transaction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_transaction

/-- info: 'Ethos.Verification.ChannelBridge.boundary_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_width

/-- info: 'Ethos.Verification.ChannelBridge.boundary_ends_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_ends_idle

/-- info: 'Ethos.Verification.ChannelBridge.tx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tx_spec

/-- info: 'Ethos.Verification.ChannelBridge.prefix_boundary_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_boundary_succ

/-- info: 'Ethos.Verification.ChannelBridge.erased_boundary_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erased_boundary_succ

/-- info: 'Ethos.Verification.ChannelBridge.receipts_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms receipts_boundary

/-- info: 'Ethos.Verification.ChannelBridge.tx_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tx_pull

/-- info: 'Ethos.Verification.ChannelBridge.tx_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tx_step

/-- info: 'Ethos.Verification.ChannelBridge.segment_get' depends on axioms: [propext] -/
#guard_msgs in
#print axioms segment_get

/-- info: 'Ethos.Verification.ChannelBridge.segment_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms segment_take

/-- info: 'Ethos.Verification.ChannelBridge.lifted_regulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lifted_regulation

/-- info: 'Ethos.Verification.ChannelBridge.known_lifted_regulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms known_lifted_regulation

/-- info: 'Ethos.Verification.ChannelBridge.pair_lifted_regulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_lifted_regulation

/-- info: 'Ethos.Verification.ChannelBridge.bundle_rows_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bundle_rows_homogeneous

/-- info: 'Ethos.Verification.ChannelBridge.evolves_total' does not depend on any axioms -/
#guard_msgs in
#print axioms evolves_total

/-- info: 'Ethos.Verification.ChannelBridge.transport_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transport_step

/-- info: 'Ethos.Verification.ChannelBridge.run_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_extends

/-- info: 'Ethos.Verification.ChannelBridge.maximal_run_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maximal_run_stops


end Ethos.Verification.ChannelBridge
