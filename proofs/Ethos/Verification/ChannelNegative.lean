import Ethos.Verification.Certificate
import Ethos.Verification.RankPolicy
import Ethos.Verification.Channel
import Ethos.Verification.ChannelBridge

open Aeneas Aeneas.Std Result

/-!
# The negative bridge: lowering channel policies (RQ31, rich interface)

`ChannelBridge` lifts certificates and baseline regulation policies into the
stop-and-wait channel and lists the negative direction as not in its slice.
This module adds it, as Lean definitions over the proofs that exist: no
extracted function, checker or root changes. Everything is for the rich
interface: `ChannelBridge.coarse_obstruction` shows arbitrary channel policies
cannot be lowered to the coarse one.

Definitions: the lowering `lower` of a channel policy to a policy on rich slot
histories, over the canonical expansion without waits (`canon`, `idleWord`,
`reportWord`, the remembered report-phase stop `late`); the cut record `Cut`;
the channel's reached belief as a family (`Knows`, `knownFamily`) and the
actual filter's family at a sampled start (`filterFamily`); the lift of any
baseline policy (`liftBase`); the rank policy (`rankPolicy`); and the two
sure-winning predicates `BaseWins` and `ChannelWins`. The theorems:

* `command_reflection`, `quiescent_fiber`, `report_forward`: the T1
  obligations for this channel, proved from `ChannelStep` and
  `Channel.prefix_exact` (RQ31 §6.2, §6.3, §7.3): the send and the command
  wait leave the filter's belief exactly as at the preceding idle word,
  reachable idle and command beliefs lie in the quiescent fiber, and after
  any receipt the next idle plant belief lies inside the report-phase one;
* `lower_value`, `lower_act`, `lower_stop`: the lowering's two-way stop
  normalization (§7.2);
* `exec_chain`: an execution on the rich interface is a concrete baseline
  chain over the decoded reports (§7.4);
* `expand_idle`, `expand_stop`, `expand_run`: every execution of the lowered
  policy expands to a channel run of the original policy, to its first
  actual stop, with no tail at an idle stop, one microevent for a
  command-phase stop and two past the previous idle word for a report-phase
  stop (§7.4, T2);
* `channel_trap_bounded_sound` (T3): an accepted rich trap gives, for every
  legal channel policy and every horizon `n`, a law, an admitted idle origin
  and a run with at most `n` receipts and `3 n + 2` microevents that reaches
  `n` receipts without a stop at a reached belief outside the goal, or stops
  on a claim the channel's reached belief does not establish (§8.1);
  `channel_trap_refuting` chooses the law against the claim (§8.3, through
  `claim_refuted`, the converse of `Certificate.claim_sound`);
  `full_start_channel_negative` states T3 at the full start on the actual
  filter's family;
* `lift_base_forward`, `lower_wins`, `lift_base_wins`, `idle_region`: some
  channel policy wins surely from a start's idle origins iff some baseline
  policy wins surely from the start (Claim C at idle starts, §10.4); the
  lowering and the lift keep the bound;
* `rank_policy_sound`, `rank_channel_wins`: from a start in attractor layer
  `n` the rank policy, and its lift, win surely within `n` (T5, §10.1);
* kernel witnesses: `command_stop_lowered`, `report_stop_lowered`.

Conventions bound, not decided: the canonical expansion has no waits, so a
lowered run spends three microevents per round, and the command-wait and
report-wait words are never visited; the trap premise stays (§8.1), and the
transferred object is the baseline whole-region obstruction, not a channel
trap.

Not in this slice: N3 in the channel (it waits on the baseline's own N3),
non-idle starts (§11), the coarse interface, the microevent horizon T4
(§8.2) and any executable adapter.
-/

namespace Ethos.Verification.ChannelNegative

open Ethos.Verification.Correction (State Spectrum)
open Ethos.Verification.AcceptedPulls (Pull)
open Ethos.Verification.ChannelBridge (ChannelDecision ChannelPolicy Legal ChannelRun endsIdle receipts
  isReceive erasePure)

abbrev Law := Channel.Law
abbrev Config := Channel.Config
abbrev Microevent := Channel.Microevent
abbrev BaseEvent := Channel.BaseEvent
abbrev Triad := DelayedEvidence.Triad
abbrev Report := DelayedEvidence.Report
abbrev AugmentedState := DelayedEvidence.AugmentedState
abbrev Model := DelayedEvidence.Model
abbrev Family := RegimeFamily.Family
abbrev History := Certificate.History
abbrev Claim := Certificate.Claim
abbrev Policy := Certificate.Policy

/-! ## Backward reflection and forward stability (RQ31 T1) -/

/-- The actual stop-and-wait filter after a microevent word, from startup. -/
def filterAfter (law : Law) (row : Triad) (sample : State) (w : List Microevent) :
    Result Channel.Session := do
  let session ← channel.initial law row sample
  Channel.follow session w

theorem walk_snoc_iff {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    {e : Microevent} :
    Channel.Walk law row s (w ++ [e]) t ↔
      ∃ m, Channel.Walk law row s w m ∧ Channel.ChannelStep law row m e t := by
  induction w generalizing s with
  | nil =>
    constructor
    · intro walk
      cases walk with
      | cons step rest => cases rest; exact ⟨s, .nil _, step⟩
    · rintro ⟨m, walk, step⟩
      cases walk
      exact .cons step (.nil _)
  | cons e' rest ih =>
    constructor
    · intro walk
      cases walk with
      | cons step rest' =>
        obtain ⟨m, walk', last⟩ := ih.mp rest'
        exact ⟨m, .cons step walk', last⟩
    · rintro ⟨m, walk, last⟩
      cases walk with
      | cons step rest' => exact .cons step (ih.mpr ⟨m, rest', last⟩)

/-- Every admitted microevent that ends idle or in command transport leaves no
    pending stage, whatever its source. -/
theorem step_quiescent {law : Law} {row : Triad} {s t : Config} {e : Microevent}
    (step : Channel.ChannelStep law row s e t)
    (phase : t.phase = .Idle ∨ ∃ u k, t.phase = .Command u k) : t.hidden.pending = none := by
  obtain ⟨sp, hidden⟩ := s
  cases sp <;> cases e <;> simp only [Channel.ChannelStep] at step
  · obtain ⟨_, quiet, same⟩ := step; rw [← same]; exact quiet
  · obtain ⟨_, _, quiet, same⟩ := step; rw [← same]; exact quiet
  · obtain ⟨phased, _⟩ := step
    rcases phase with h | ⟨_, _, h⟩ <;> rw [phased] at h <;> cases h
  · obtain ⟨_, phased, _⟩ := step
    rcases phase with h | ⟨_, _, h⟩ <;> rw [phased] at h <;> cases h
  · obtain ⟨_, _, _, _, _, _, quiet⟩ := step; exact quiet

/-- Waits, in either transport phase, leave the hidden state. -/
theorem wait_hidden {law : Law} {row : Triad} {s t : Config}
    (step : Channel.ChannelStep law row s .Wait t) : s.hidden = t.hidden := by
  obtain ⟨sp, hidden⟩ := s
  cases sp <;> simp only [Channel.ChannelStep] at step
  · exact step.2.2.2
  · exact step.2.2.2

/-- The send leaves the hidden state and needs an idle source with no pending
    stage. -/
theorem send_iff {law : Law} {row : Triad} {s t : Config} {u : Option Pull} :
    Channel.ChannelStep law row s (.Send u) t ↔
      s.phase = .Idle ∧ s.hidden.pending = none ∧ t = ⟨.Command u 0#u8, s.hidden⟩ := by
  obtain ⟨sp, hidden⟩ := s
  obtain ⟨tp, thidden⟩ := t
  cases sp <;> simp only [Channel.ChannelStep] <;> simp
  constructor
  · rintro ⟨rfl, quiet, rfl⟩; exact ⟨quiet, rfl, rfl⟩
  · rintro ⟨quiet, rfl, rfl⟩; exact ⟨rfl, quiet, rfl⟩

/-- A receipt leaves the plant and needs a pending stage. -/
theorem receive_plant {law : Law} {row : Triad} {s t : Config} {received : Channel.Sample}
    (step : Channel.ChannelStep law row s (.Receive received) t) :
    ∃ stage, s.hidden.pending = some stage ∧ s.hidden.plant = t.hidden.plant := by
  obtain ⟨sp, hidden⟩ := s
  cases sp <;> simp only [Channel.ChannelStep] at step
  obtain ⟨stage, staged, _, _, _, same, _⟩ := step
  exact ⟨stage, staged, same⟩

/-- A reachable configuration that is idle or in command transport has no
    pending stage. -/
theorem walk_quiescent {law : Law} {row : Triad} {s t : Config} {w : List Microevent}
    (walk : Channel.Walk law row s w t) (quiet : s.hidden.pending = none)
    (phase : t.phase = .Idle ∨ ∃ u k, t.phase = .Command u k) : t.hidden.pending = none := by
  rcases List.eq_nil_or_concat w with rfl | ⟨v, e, rfl⟩
  · cases walk; exact quiet
  · rw [List.concat_eq_append] at walk
    obtain ⟨_, _, step⟩ := walk_snoc_iff.mp walk
    exact step_quiescent step phase

private theorem represented_walk {law : Law} {row : Triad} {sample : State} {w : List Microevent}
    {final : Channel.Session}
    (represented : ∀ config : Config, (config.phase = final.phase ∧
      Channel.Contains final.belief config.hidden) ↔ Channel.Paths law row (Channel.Start sample) w config)
    (hidden : Channel.Hidden) :
    Channel.Contains final.belief hidden ↔
      ∃ s, Channel.Start sample s ∧ Channel.Walk law row s w ⟨final.phase, hidden⟩ := by
  rw [← Channel.paths_iff_walk, ← represented]
  simp

/-- **Quiescent fiber.** Whenever the filter is idle or in command transport,
    every hidden state it retains has no pending stage: reachable idle and
    command beliefs lie in the quiescent fiber. -/
theorem quiescent_fiber (law : Law) (row : Triad) (sample : State) (w : List Microevent) :
    ∃ final, filterAfter law row sample w = ok final ∧
      ((final.phase = .Idle ∨ ∃ u k, final.phase = .Command u k) →
        ∀ hidden, Channel.Contains final.belief hidden → hidden.pending = none) := by
  obtain ⟨final, run, _, _, represented⟩ := Channel.prefix_exact law row sample w
  refine ⟨final, run, fun phase hidden present => ?_⟩
  obtain ⟨s, started, walk⟩ := (represented_walk represented hidden).mp present
  exact walk_quiescent walk started.2.1 phase

/-- **Backward reflection for pre-application stops** (RQ31 T1, "backward
    reflection for selected pre-application stops", discharged for this
    channel). After an idle-ending word `v`, the send and the optional command
    wait leave the filter's belief exactly where it was: a hidden state is
    retained after `v ++ Send u (++ Wait)` iff it is retained after `v`, and
    every retained state is quiescent. The send publishes only the
    controller's own pull and the wait is admitted for every hidden state, so
    nothing about the plant is learned before the application. -/
theorem command_reflection (law : Law) (row : Triad) (sample : State) (v : List Microevent)
    (ends : endsIdle v = true) (u : Option Pull) (waited : Bool) :
    ∃ before after, filterAfter law row sample v = ok before ∧
      filterAfter law row sample (v ++ .Send u :: if waited then [.Wait] else []) = ok after ∧
      (∀ hidden, Channel.Contains before.belief hidden → hidden.pending = none) ∧
      ∀ hidden, Channel.Contains after.belief hidden ↔ Channel.Contains before.belief hidden := by
  obtain ⟨before, run, _, _, represented⟩ := Channel.prefix_exact law row sample v
  obtain ⟨after, run', _, _, represented'⟩ :=
    Channel.prefix_exact law row sample (v ++ .Send u :: if waited then [.Wait] else [])
  have reached : ∀ hidden, Channel.Contains before.belief hidden →
      ∃ s, Channel.Start sample s ∧ Channel.Walk law row s v ⟨.Idle, hidden⟩ ∧
        hidden.pending = none := by
    intro hidden present
    obtain ⟨s, started, walk⟩ := (represented_walk represented hidden).mp present
    have idle := (ChannelBridge.walk_phase walk started.1).mpr ends
    simp only at idle
    rw [idle] at walk
    exact ⟨s, started, walk, walk_quiescent walk started.2.1 (Or.inl rfl)⟩
  refine ⟨before, after, run, run', fun hidden present => by obtain ⟨_, _, _, quiet⟩ := reached hidden present; exact quiet,
    fun hidden => ?_⟩
  rw [represented_walk represented' hidden]
  constructor
  · rintro ⟨s, started, walk⟩
    have shape : v ++ .Send u :: (if waited then [.Wait] else []) =
        (v ++ [.Send u]) ++ (if waited then [.Wait] else []) := by simp
    rw [shape] at walk
    have toSend : ∃ m, Channel.Walk law row s (v ++ [.Send u]) m ∧ m.hidden = hidden := by
      cases waited with
      | false =>
        simp only [Bool.false_eq_true, if_false, List.append_nil] at walk
        exact ⟨_, walk, rfl⟩
      | true =>
        simp only [if_true] at walk
        obtain ⟨m, walk', step⟩ := walk_snoc_iff.mp walk
        exact ⟨m, walk', wait_hidden step⟩
    obtain ⟨m, walk', same⟩ := toSend
    obtain ⟨m0, walk0, step⟩ := walk_snoc_iff.mp walk'
    obtain ⟨idle, _, rfl⟩ := send_iff.mp step
    have phased : before.phase = m0.phase := by
      have := (represented m0).mpr ((Channel.paths_iff_walk law row _ v m0).mpr ⟨s, started, walk0⟩)
      exact this.1.symm
    have := ((represented m0).mpr ((Channel.paths_iff_walk law row _ v m0).mpr ⟨s, started, walk0⟩)).2
    simp only at same
    rw [← same]; exact this
  · intro present
    obtain ⟨s, started, walk, quiet⟩ := reached hidden present
    have sent : Channel.Walk law row s (v ++ [.Send u]) ⟨.Command u 0#u8, hidden⟩ :=
      walk_snoc_iff.mpr ⟨_, walk, send_iff.mpr ⟨rfl, quiet, rfl⟩⟩
    have phaseAfter : ∀ c, Channel.Paths law row (Channel.Start sample)
        (v ++ .Send u :: if waited then [.Wait] else []) c → c.phase = after.phase :=
      fun c reach => ((represented' c).mpr reach).1
    cases waited with
    | false =>
      refine ⟨s, started, ?_⟩
      have reach : Channel.Paths law row (Channel.Start sample) (v ++ [.Send u])
          ⟨.Command u 0#u8, hidden⟩ := (Channel.paths_iff_walk law row _ _ _).mpr ⟨s, started, sent⟩
      have := phaseAfter _ (by simpa using reach)
      simp only at this
      rw [← this]; simpa using sent
    | true =>
      have waitedWalk : Channel.Walk law row s (v ++ [.Send u] ++ [.Wait]) ⟨.Command u 1#u8, hidden⟩ :=
        walk_snoc_iff.mpr ⟨_, sent, by simp [Channel.ChannelStep, quiet]⟩
      have reach : Channel.Paths law row (Channel.Start sample) (v ++ .Send u :: [.Wait])
          ⟨.Command u 1#u8, hidden⟩ :=
        (Channel.paths_iff_walk law row _ _ _).mpr ⟨s, started, by simpa using waitedWalk⟩
      have := phaseAfter _ (by simpa using reach)
      simp only at this
      refine ⟨s, started, ?_⟩
      rw [← this]; simpa using waitedWalk

/-- **Forward stability for post-application stops** (RQ31 T1, the
    post-application half). After any word, an optional wait and an admitted
    receipt, every plant the next idle filter retains was retained, with some
    pending stage, before them: the receipt reveals and refines but never
    moves the plant, and the wait changes nothing hidden. -/
theorem report_forward (law : Law) (row : Triad) (sample : State) (w : List Microevent)
    (late : Bool) (received : Channel.Sample) :
    ∃ before after, filterAfter law row sample w = ok before ∧
      filterAfter law row sample (w ++ (if late then [.Wait] else []) ++ [.Receive received]) =
        ok after ∧
      ∀ plant, Channel.Contains after.belief ⟨plant, none⟩ →
        ∃ stage, Channel.Contains before.belief ⟨plant, some stage⟩ := by
  obtain ⟨before, run, _, _, represented⟩ := Channel.prefix_exact law row sample w
  obtain ⟨after, run', _, _, represented'⟩ :=
    Channel.prefix_exact law row sample (w ++ (if late then [.Wait] else []) ++ [.Receive received])
  refine ⟨before, after, run, run', fun plant present => ?_⟩
  obtain ⟨s, started, walk⟩ := (represented_walk represented' _).mp present
  obtain ⟨m, walk', step⟩ := walk_snoc_iff.mp walk
  obtain ⟨stage, staged, samePlant⟩ := receive_plant step
  have back : ∃ m', Channel.Walk law row s w m' ∧ m'.hidden = m.hidden := by
    cases late with
    | false => simp only [Bool.false_eq_true, if_false, List.append_nil] at walk'; exact ⟨_, walk', rfl⟩
    | true =>
      simp only [if_true] at walk'
      obtain ⟨m', walk'', wstep⟩ := walk_snoc_iff.mp walk'
      exact ⟨m', walk'', wait_hidden wstep⟩
  obtain ⟨m', walk'', same⟩ := back
  have := (represented m').mpr ((Channel.paths_iff_walk law row _ w m').mpr ⟨s, started, walk''⟩)
  refine ⟨stage, ?_⟩
  obtain ⟨mp, mplant, mpending⟩ := m
  obtain ⟨mp', mh'⟩ := m'
  simp only at same this staged samePlant
  subst same staged samePlant
  exact this.2

/-! ## Lowering a channel policy to the rich baseline (RQ31 T1) -/

/-- The report that decodes an index outside the rich alphabet; never read on
    an admitted history. -/
def blankReport : Report := ⟨.«Ἀνδρεία», .Now, .«Μέσον»⟩

/-- The report at a rich slot, `blankReport` past the alphabet. -/
def decode (row : Triad) (q : Nat) : Report :=
  match Certificate.reportAtN row q with
  | ok (some report) => report
  | _ => blankReport

/-- The baseline events of a rich slot history. -/
def decodeAll (row : Triad) (history : History) : List BaseEvent :=
  history.map fun entry => (entry.1, decode row entry.2)

/-- The canonical expansion: no waits, three microevents per round (send,
    application, receipt). -/
def canon (events : List BaseEvent) : List Microevent :=
  Channel.expandAll (events.map fun event => ((false, false), event))

/-- The canonical idle word of a rich slot history. -/
def idleWord (row : Triad) (history : History) : List Microevent := canon (decodeAll row history)

/-- The canonical report-phase word of the round `(u, q)` after `history`:
    sent and applied, not yet received. -/
def reportWord (row : Triad) (history : History) (u : Option Pull) (q : Nat) : List Microevent :=
  idleWord row history ++ [.Send u, .Apply (decode row q).output]

def stopOf : ChannelDecision → Option Claim
  | .stop claim => some claim
  | _ => none

/-- The remembered post-application stop: the claim, if any, on which the
    channel policy stopped in the report phase of the history's last round. -/
def late (row : Triad) (cp : ChannelPolicy) (history : History) : Option Claim :=
  match history.getLast? with
  | none => none
  | some (u, q) => stopOf (cp (reportWord row history.dropLast u q))

/-- **The lowering** (RQ31 T1) of a channel policy to a policy on rich slot
    histories. The history is decoded to reports (`decode`, `blankReport` past
    the alphabet) and expanded canonically with no waits (`canon`: three
    microevents per round). Stops are normalized both ways: a stop after the
    application of the last round, remembered by `late`, becomes the baseline
    stop at this history, the next one after the round it fell in; otherwise
    a stop at the idle word or after its send becomes the baseline stop at
    this history, before the round is played. Without waits the command-wait
    and report-wait words are never visited, so the policy's decisions there
    are never read. A `continue` at the idle word, or a send in transport, is
    junk that `Legal` excludes; it lowers to an input with a default. -/
def lower (row : Triad) (cp : ChannelPolicy) : Policy := fun history =>
  match late row cp history with
  | some claim => .stop claim
  | none =>
    match cp (idleWord row history) with
    | .stop claim => .stop claim
    | .continue => .act none
    | .send u =>
      match cp (idleWord row history ++ [.Send u]) with
      | .stop claim => .stop claim
      | _ => .act u

/-- The lowering's equation, in the style of `ChannelBridge.lift_value`: the
    remembered report-phase stop first, then the idle word, then its send. -/
theorem lower_value (row : Triad) (cp : ChannelPolicy) (history : History) :
    lower row cp history =
      match late row cp history, cp (idleWord row history) with
      | some claim, _ => .stop claim
      | none, .stop claim => .stop claim
      | none, .continue => .act none
      | none, .send u =>
        match cp (idleWord row history ++ [.Send u]) with
        | .stop claim => .stop claim
        | _ => .act u := by
  unfold lower
  cases late row cp history <;> cases cp (idleWord row history) <;> rfl

theorem canon_append (left right : List BaseEvent) :
    canon (left ++ right) = canon left ++ canon right := by
  simp [canon, ChannelBridge.expand_all_append]

theorem canon_single (event : BaseEvent) :
    canon [event] = [.Send event.1, .Apply event.2.output,
      .Receive ⟨Channel.fromStage event.2.stage, event.2.lean⟩] := by
  simp [canon, Channel.expandAll, Channel.expand]

theorem idle_word_nil (row : Triad) : idleWord row [] = [] := rfl

theorem idle_word_snoc (row : Triad) (history : History) (u : Option Pull) (q : Nat) :
    idleWord row (history ++ [(u, q)]) = reportWord row history u q ++
      [.Receive ⟨Channel.fromStage (decode row q).stage, (decode row q).lean⟩] := by
  simp [idleWord, reportWord, decodeAll, canon_append, canon_single]

theorem late_nil (row : Triad) (cp : ChannelPolicy) : late row cp [] = none := rfl

theorem late_snoc (row : Triad) (cp : ChannelPolicy) (history : History) (u : Option Pull)
    (q : Nat) : late row cp (history ++ [(u, q)]) = stopOf (cp (reportWord row history u q)) := by
  simp [late]

theorem ends_idle_canon (events : List BaseEvent) : endsIdle (canon events) = true :=
  ChannelBridge.ends_idle_expand_all _

theorem ends_idle_word (row : Triad) (history : History) :
    endsIdle (idleWord row history) = true := ends_idle_canon _

theorem receipts_canon (events : List BaseEvent) : receipts (canon events) = events.length := by
  simp [canon, ChannelBridge.receipts_expand_all]

theorem length_canon (events : List BaseEvent) : (canon events).length = 3 * events.length := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    rw [show event :: rest = [event] ++ rest from rfl, canon_append, List.length_append, ih,
      canon_single]
    simp; omega

theorem erase_canon (events : List BaseEvent) :
    erasePure ⟨none, none⟩ (canon events) = (⟨none, none⟩, events) := by
  rw [canon, ChannelBridge.erase_expand_all, List.map_map]
  simp

theorem stop_of_none {d : ChannelDecision} (h : stopOf d = none) : ∀ claim, d ≠ .stop claim := by
  intro claim e; subst e; simp [stopOf] at h

theorem stop_of_some {d : ChannelDecision} {claim : Claim} (h : stopOf d = some claim) :
    d = .stop claim := by
  cases d <;> simp [stopOf] at h; subst h; rfl

/-- Under `Legal`, a policy that does not stop at a transport word continues. -/
theorem legal_continue {cp : ChannelPolicy} (legal : Legal cp) {w : List Microevent}
    (ends : endsIdle w = false) (live : ∀ claim, cp w ≠ .stop claim) : cp w = .continue := by
  cases decided : cp w with
  | send u => have := (legal w).1 u decided; rw [ends] at this; cases this
  | «continue» => rfl
  | stop claim => exact absurd decided (live claim)

/-- Under `Legal`, the lowered policy applies `u` exactly when nothing stopped
    in the last round's report phase, the policy sends `u` at the idle word,
    and continues after the send. -/
theorem lower_act {cp : ChannelPolicy} (legal : Legal cp) (row : Triad) (history : History)
    (u : Option Pull) :
    lower row cp history = .act u ↔ late row cp history = none ∧
      cp (idleWord row history) = .send u ∧ cp (idleWord row history ++ [.Send u]) = .continue := by
  constructor
  · intro acts
    unfold lower at acts
    cases lateCase : late row cp history with
    | some claim => rw [lateCase] at acts; cases acts
    | none =>
      rw [lateCase] at acts
      simp only at acts
      cases idle : cp (idleWord row history) with
      | stop claim => rw [idle] at acts; cases acts
      | «continue» =>
        have := (legal _).2 idle
        rw [ends_idle_word] at this; cases this
      | send u' =>
        rw [idle] at acts
        simp only at acts
        cases sent : cp (idleWord row history ++ [.Send u']) with
        | stop claim => rw [sent] at acts; cases acts
        | «continue» =>
          rw [sent] at acts
          cases acts
          exact ⟨rfl, rfl, sent⟩
        | send u'' =>
          have := (legal _).1 u'' sent
          rw [ChannelBridge.ends_idle_snoc] at this; cases this
  · rintro ⟨lateCase, idle, sent⟩
    simp [lower, lateCase, idle, sent]

/-- The lowered policy stops with `claim` exactly when the last round's report
    phase stopped on it, or else the policy stops on it at the idle word or
    after the send there. -/
theorem lower_stop (row : Triad) (cp : ChannelPolicy) (history : History) (claim : Claim) :
    lower row cp history = .stop claim ↔ late row cp history = some claim ∨
      (late row cp history = none ∧ (cp (idleWord row history) = .stop claim ∨
        ∃ u, cp (idleWord row history) = .send u ∧
          cp (idleWord row history ++ [.Send u]) = .stop claim)) := by
  unfold lower
  cases lateCase : late row cp history with
  | some claim' => simp
  | none =>
    simp only [reduceCtorEq, false_or, true_and]
    cases idle : cp (idleWord row history) with
    | stop claim' => simp
    | «continue» => simp
    | send u =>
      simp only [reduceCtorEq, false_or, ChannelDecision.send.injEq, exists_eq_left']
      cases sent : cp (idleWord row history ++ [.Send u]) <;> simp

/-! ## Executions are concrete baseline chains -/

theorem decode_report_in {row : Triad} {q : Nat} {report : Report}
    (inside : Certificate.ReportIn row .Rich q report) : decode row q = report := by
  simp only [Certificate.ReportIn] at inside
  simp [decode, inside]

theorem exec_snoc_inv {ctx : Certificate.Context} {π : Policy} {model : Model}
    {origin next : AugmentedState} {history : History} {u : Option Pull} {q : Nat}
    (exec : Certificate.Exec ctx π model origin (history ++ [(u, q)]) next) :
    ∃ state report, Certificate.Exec ctx π model origin history state ∧ π history = .act u ∧
      DelayedEvidence.Step model ctx.row u report state next ∧
      Certificate.ReportIn ctx.row ctx.interface q report := by
  generalize e : history ++ [(u, q)] = whole at exec
  cases exec with
  | nil => simp at e
  | snoc exec' acts step inside =>
    obtain ⟨rfl, same⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨_, _, exec', acts, step, inside⟩

theorem exec_run {ctx : Certificate.Context} {π : Policy} {model : Model}
    {origin state : AugmentedState} {history : History}
    (exec : Certificate.Exec ctx π model origin history state) :
    Certificate.Run ctx model origin history state := by
  induction exec with
  | nil => exact .nil _
  | snoc _ _ step inside ih => exact .snoc ih step inside

theorem chain_snoc {model : Model} {row : Triad} {a b c : AugmentedState} {events : List BaseEvent}
    {u : Option Pull} {report : Report} (chain : Channel.Chain model row a events b)
    (step : DelayedEvidence.Step model row u report b c) :
    Channel.Chain model row a (events ++ [(u, report)]) c := by
  induction chain with
  | nil => exact .cons step (.nil _)
  | cons step' _ ih => exact .cons step' (ih step)

/-- The rich slot of a report: its index in the row's alphabet. -/
def slotN (report : Report) : Nat :=
  match delayed_evidence.report_index report with
  | ok index => index.val
  | _ => 18

/-- The rich slot history of baseline events. -/
def encodeAll (events : List BaseEvent) : History :=
  events.map fun event => (event.1, slotN event.2)

theorem slot_report_in {model : Model} {row : Triad} {u : Option Pull} {report : Report}
    {source target : AugmentedState} (step : DelayedEvidence.Step model row u report source target) :
    Certificate.ReportIn row .Rich (slotN report) report := by
  obtain ⟨index, indexed, _, found⟩ :=
    (Certificate.report_index_bijective row).1 report (Certificate.step_in_alphabet step)
  rw [Certificate.report_at_value] at found
  simp only [Certificate.ReportIn, slotN, indexed]
  exact found

theorem slot_eq {model : Model} {row : Triad} {u : Option Pull} {report : Report}
    {source target : AugmentedState} {q : Nat}
    (step : DelayedEvidence.Step model row u report source target)
    (inside : Certificate.ReportIn row .Rich q report) : slotN report = q := by
  obtain ⟨index, indexed, _, _⟩ :=
    (Certificate.report_index_bijective row).1 report (Certificate.step_in_alphabet step)
  have := Certificate.slot_unique .Rich index q (by simpa [Certificate.slotOf] using indexed) inside
  simp [slotN, indexed, this]

theorem encode_append (left right : List BaseEvent) :
    encodeAll (left ++ right) = encodeAll left ++ encodeAll right := by
  simp [encodeAll]

/-- **Executions are chains** (RQ31 T2, recovery). On the rich interface a
    run realizing a slot history, in particular any execution of any policy,
    is a concrete baseline chain over the decoded reports, and the decoded
    events encode back to the history. -/
theorem exec_chain {ctx : Certificate.Context} (rich : ctx.interface = .Rich) {π : Policy}
    {model : Model} {origin state : AugmentedState} {history : History}
    (exec : Certificate.Exec ctx π model origin history state) :
    Channel.Chain model ctx.row origin (decodeAll ctx.row history) state ∧
      encodeAll (decodeAll ctx.row history) = history := by
  have run := exec_run exec
  clear exec
  induction run with
  | nil => exact ⟨.nil _, rfl⟩
  | @snoc state' next history' u q report _ step inside ih =>
    rw [rich] at inside
    obtain ⟨chain, encoded⟩ := ih
    have decoded := decode_report_in inside
    have extended : decodeAll ctx.row (history' ++ [(u, q)]) =
        decodeAll ctx.row history' ++ [(u, report)] := by
      simp [decodeAll, decoded]
    rw [extended, encode_append, encoded]
    refine ⟨chain_snoc chain step, ?_⟩
    simp [encodeAll, slot_eq step inside]

/-! ## Canonical configurations and rounds -/

def idleOf (state : AugmentedState) : Config := ⟨.Idle, ⟨Channel.ofAugmented state, none⟩⟩

def commandOf (u : Option Pull) (state : AugmentedState) : Config :=
  ⟨.Command u 0#u8, ⟨Channel.ofAugmented state, none⟩⟩

def reportOf (state : AugmentedState) (report : Report) : Config :=
  ⟨.Report 0#u8, ⟨Channel.ofAugmented state, some (Channel.fromStage report.stage)⟩⟩

private theorem sampled_from (stage : DelayedEvidence.Stage) (plant : Channel.Plant) :
    Channel.sampledLean (Channel.fromStage stage) plant =
      DelayedEvidence.sampled stage (Channel.toAugmented plant) := by
  cases stage <;> rfl

/-- One baseline round is three admitted microevents without waits. -/
theorem round_steps {law : Law} {row : Triad} {u : Option Pull} {report : Report}
    {source target : AugmentedState}
    (step : DelayedEvidence.Step (Channel.toModel law) row u report source target) :
    Channel.ChannelStep law row (idleOf source) (.Send u) (commandOf u source) ∧
      Channel.ChannelStep law row (commandOf u source) (.Apply report.output) (reportOf target report) ∧
      Channel.ChannelStep law row (reportOf target report)
        (.Receive ⟨Channel.fromStage report.stage, report.lean⟩) (idleOf target) := by
  obtain ⟨applied, observed⟩ := (Channel.step_iff_applies law row u report
    (Channel.ofAugmented source) (Channel.ofAugmented target)).mp step
  refine ⟨by simp [Channel.ChannelStep, idleOf, commandOf], ?_, ?_⟩
  · simpa [Channel.ChannelStep, commandOf, reportOf] using applied
  · simp [Channel.ChannelStep, reportOf, idleOf, observed, sampled_from, Channel.toAugmented]

/-- A run realizing a rich history walks the canonical idle word between the
    idle images of its endpoints. -/
theorem run_walk {ctx : Certificate.Context} (rich : ctx.interface = .Rich) {law : Law}
    {origin state : AugmentedState} {history : History}
    (run : Certificate.Run ctx (Channel.toModel law) origin history state) :
    Channel.Walk law ctx.row (idleOf origin) (idleWord ctx.row history) (idleOf state) := by
  induction run with
  | nil => exact .nil _
  | @snoc state' next history' u q report _ step inside ih =>
    rw [rich] at inside
    obtain ⟨s1, s2, s3⟩ := round_steps step
    rw [idle_word_snoc, reportWord, decode_report_in inside]
    have tail := ih.append (.cons s1 (.cons s2 (.cons s3 (.nil _))))
    simpa using tail

/-! ## Expansion of a lowered execution to its first stop (RQ31 T2) -/

theorem ends_report_word (row : Triad) (history : History) (u : Option Pull) (q : Nat) :
    endsIdle (reportWord row history u q) = false := by
  simp [reportWord, endsIdle, isReceive]

theorem receipts_idle_word (row : Triad) (history : History) :
    receipts (idleWord row history) = history.length := by
  simp [idleWord, receipts_canon, decodeAll]

theorem length_idle_word (row : Triad) (history : History) :
    (idleWord row history).length = 3 * history.length := by
  simp [idleWord, length_canon, decodeAll]

theorem receipts_report_word (row : Triad) (history : History) (u : Option Pull) (q : Nat) :
    receipts (reportWord row history u q) = history.length := by
  rw [reportWord, ChannelBridge.receipts_append, receipts_idle_word]
  simp [receipts, isReceive]

theorem length_report_word (row : Triad) (history : History) (u : Option Pull) (q : Nat) :
    (reportWord row history u q).length = 3 * history.length + 2 := by
  simp [reportWord, length_idle_word]

theorem send_idle (law : Law) (row : Triad) (u : Option Pull) (state : AugmentedState) :
    Channel.ChannelStep law row (idleOf state) (.Send u) (commandOf u state) := by
  simp [Channel.ChannelStep, idleOf, commandOf]

/-- **Expansion to idle** (RQ31 T2). Under `Legal`, an execution of the
    lowered policy whose last round did not stop in its report phase is
    followed, microevent by microevent, by a channel run of the policy itself
    over the canonical idle word, from the idle image of the execution's
    origin to the idle image of its state: at each idle word the policy sends
    the lowered input, after the send and after the application it continues.
    This is the authorization of `ChannelBridge.expanded_authorized`,
    generalized from one law and the lifted policy to any law and any legal
    policy against its own lowering. -/
theorem expand_idle {ctx : Certificate.Context} (rich : ctx.interface = .Rich)
    {cp : ChannelPolicy} (legal : Legal cp) {law : Law} {origin state : AugmentedState}
    {history : History}
    (exec : Certificate.Exec ctx (lower ctx.row cp) (Channel.toModel law) origin history state)
    (quiet : late ctx.row cp history = none) :
    ChannelRun law ctx.row cp (idleOf origin) (idleWord ctx.row history) (idleOf state) := by
  induction exec with
  | nil => exact .start
  | @snoc state' next history' u q report prior acts step inside ih =>
    rw [rich] at inside
    obtain ⟨quiet', sends, continues⟩ := (lower_act legal ctx.row history' u).mp acts
    obtain ⟨s1, s2, s3⟩ := round_steps step
    have decoded := decode_report_in inside
    have reportContinues : cp ((idleWord ctx.row history' ++ [.Send u]) ++ [.Apply report.output]) =
        .continue := by
      rw [late_snoc] at quiet
      have := legal_continue legal (ends_report_word ctx.row history' u q) (stop_of_none quiet)
      rw [reportWord, decoded] at this
      simpa using this
    have shape : idleWord ctx.row (history' ++ [(u, q)]) =
        ((idleWord ctx.row history' ++ [.Send u]) ++ [.Apply report.output]) ++
          [.Receive ⟨Channel.fromStage report.stage, report.lean⟩] := by
      rw [idle_word_snoc, reportWord, decoded]; simp
    rw [shape]
    exact .environment (.environment (.send (ih quiet') rfl sends s1) (by simp [commandOf]) continues s2)
      (by simp [reportOf]) reportContinues s3

/-- Where a lowered stop cuts the canonical expansion of its history: at the
    idle word, after its send (the command phase), or after the application
    of the history's last round (the report phase). -/
inductive Cut (row : Triad) (history : History) : List Microevent → Prop
  | idle : Cut row history (idleWord row history)
  | command (u : Option Pull) : Cut row history (idleWord row history ++ [.Send u])
  | report (prior : History) (u : Option Pull) (q : Nat) :
      history = prior ++ [(u, q)] → Cut row history (reportWord row prior u q)

/-- **Expansion to the first stop** (RQ31 T2). Under `Legal`, an execution of
    the lowered policy at whose history the lowering stops with `claim` is
    followed by a channel run of the policy to the word where it first
    actually stops with `claim`: the canonical idle word (no tail), one
    microevent past it for a command-phase stop, or two past the previous
    idle word for a report-phase stop, where the plant is already the
    post-application one. The run ends at the execution's plant, has at most
    as many receipts as the execution has rounds, and at most three
    microevents per receipt plus two. -/
theorem expand_stop {ctx : Certificate.Context} (rich : ctx.interface = .Rich)
    {cp : ChannelPolicy} (legal : Legal cp) {law : Law} {origin state : AugmentedState}
    {history : History} {claim : Claim}
    (exec : Certificate.Exec ctx (lower ctx.row cp) (Channel.toModel law) origin history state)
    (stops : lower ctx.row cp history = .stop claim) :
    ∃ w c, ChannelRun law ctx.row cp (idleOf origin) w c ∧ cp w = .stop claim ∧
      Cut ctx.row history w ∧ c.hidden.plant = Channel.ofAugmented state ∧
      receipts w ≤ history.length ∧ w.length ≤ 3 * receipts w + 2 := by
  rcases (lower_stop ctx.row cp history claim).mp stops with
    lateStop | ⟨quiet, idleStop | ⟨u, sends, sentStop⟩⟩
  · rcases List.eq_nil_or_concat history with rfl | ⟨prior, ⟨u, q⟩, rfl⟩
    · rw [late_nil] at lateStop; cases lateStop
    · rw [List.concat_eq_append] at exec lateStop ⊢
      obtain ⟨state0, report, prior', acts, step, inside⟩ := exec_snoc_inv exec
      rw [rich] at inside
      obtain ⟨quiet', sends, continues⟩ := (lower_act legal ctx.row prior u).mp acts
      obtain ⟨s1, s2, _⟩ := round_steps step
      have decoded := decode_report_in inside
      have run := expand_idle rich legal prior' quiet'
      refine ⟨reportWord ctx.row prior u q, reportOf state report, ?_, ?_,
        .report prior u q rfl, rfl, ?_, ?_⟩
      · have extended :=
          ChannelRun.environment (ChannelRun.send run rfl sends s1) (by simp [commandOf]) continues s2
        rw [reportWord, decoded]; simpa using extended
      · rw [late_snoc] at lateStop; exact stop_of_some lateStop
      · rw [receipts_report_word]; simp
      · rw [receipts_report_word, length_report_word]
  · refine ⟨_, _, expand_idle rich legal exec quiet, idleStop, .idle, rfl, ?_, ?_⟩
    · rw [receipts_idle_word]
    · rw [receipts_idle_word, length_idle_word]; omega
  · refine ⟨_, _, .send (expand_idle rich legal exec quiet) rfl sends (send_idle law ctx.row u state),
      sentStop, .command u, rfl, ?_, ?_⟩
    · rw [ChannelBridge.receipts_snoc, receipts_idle_word]; simp [isReceive]
    · rw [ChannelBridge.receipts_snoc, receipts_idle_word]; simp [isReceive, length_idle_word]

/-- Every run realizing the history walks to the cut word, ending at its
    plant. -/
theorem cut_walk {ctx : Certificate.Context} (rich : ctx.interface = .Rich) {history : History}
    {w : List Microevent} (cut : Cut ctx.row history w) {law : Law} {origin state : AugmentedState}
    (run : Certificate.Run ctx (Channel.toModel law) origin history state) :
    ∃ c, Channel.Walk law ctx.row (idleOf origin) w c ∧ c.hidden.plant = Channel.ofAugmented state := by
  cases cut with
  | idle => exact ⟨_, run_walk rich run, rfl⟩
  | command u =>
    exact ⟨commandOf u state, (run_walk rich run).append (.cons (send_idle law ctx.row u state) (.nil _)),
      rfl⟩
  | report prior u q e =>
    subst e
    obtain ⟨state0, report, prior', step, inside⟩ := Certificate.run_snoc_inv run
    rw [rich] at inside
    obtain ⟨s1, s2, _⟩ := round_steps step
    refine ⟨reportOf state report, ?_, rfl⟩
    rw [reportWord, decode_report_in inside]
    exact (run_walk rich prior').append (.cons s1 (.cons s2 (.nil _)))

/-- **Expansion** (RQ31 T2), both outcomes. Under `Legal`, every execution of
    the lowered policy expands to a channel run of the policy itself: if the
    lowering does not stop at the execution's history, over the whole
    canonical idle word to the idle image of the execution's state, where the
    policy does not stop either; if it stops, to the policy's first actual
    stop (`expand_stop`). -/
theorem expand_run {ctx : Certificate.Context} (rich : ctx.interface = .Rich)
    {cp : ChannelPolicy} (legal : Legal cp) {law : Law} {origin state : AugmentedState}
    {history : History}
    (exec : Certificate.Exec ctx (lower ctx.row cp) (Channel.toModel law) origin history state) :
    ((∀ claim, lower ctx.row cp history ≠ .stop claim) →
      ChannelRun law ctx.row cp (idleOf origin) (idleWord ctx.row history) (idleOf state) ∧
        ∀ claim, cp (idleWord ctx.row history) ≠ .stop claim) ∧
    (∀ claim, lower ctx.row cp history = .stop claim →
      ∃ w c, ChannelRun law ctx.row cp (idleOf origin) w c ∧ cp w = .stop claim ∧
        Cut ctx.row history w ∧ c.hidden.plant = Channel.ofAugmented state ∧
        receipts w ≤ history.length ∧ w.length ≤ 3 * receipts w + 2) := by
  refine ⟨fun live => ?_, fun claim stops => expand_stop rich legal exec stops⟩
  cases acts : lower ctx.row cp history with
  | stop claim => exact absurd acts (live claim)
  | act u =>
    obtain ⟨quiet, sends, _⟩ := (lower_act legal ctx.row history u).mp acts
    exact ⟨expand_idle rich legal exec quiet, fun claim e => by rw [sends] at e; cases e⟩

/-! ## The channel's knowledge as a family -/

/-- The channel law of a baseline model. -/
def ofModel : Model → Law
  | .Frozen => .Frozen
  | .Assimilation => .Assimilation
  | .Disturbed => .Disturbed

theorem to_of_model (model : Model) : Channel.toModel (ofModel model) = model := by
  cases model <;> rfl

theorem of_to_model (law : Law) : ofModel (Channel.toModel law) = law := by
  cases law <;> rfl

/-- An admitted channel origin for a start: idle, no pending stage, a plant
    the start's component of the law admits. -/
def Admitted (start : Family) (law : Law) (origin : Config) : Prop :=
  origin.phase = .Idle ∧ origin.hidden.pending = none ∧
    DelayedEvidence.Contains (RegimeFamily.part start (Channel.toModel law))
      (Channel.toAugmented origin.hidden.plant)

theorem admitted_idle {start : Family} {law : Law} {origin : AugmentedState}
    (member : DelayedEvidence.Contains (RegimeFamily.part start (Channel.toModel law)) origin) :
    Admitted start law (idleOf origin) := ⟨rfl, rfl, member⟩

/-- The channel knows `(model, state)` after a word: some admitted origin of
    that law walks the word to a configuration whose plant is `state`. The
    phase and the pending stage are projected out. -/
def Knows (row : Triad) (start : Family) (w : List Microevent) (model : Model)
    (state : AugmentedState) : Prop :=
  ∃ origin c, Admitted start (ofModel model) origin ∧ Channel.Walk (ofModel model) row origin w c ∧
    Channel.toAugmented c.hidden.plant = state

/-- A belief from a predicate on plants, by classical decision. -/
noncomputable def beliefOf (P : AugmentedState → Prop) : DelayedEvidence.Belief := by
  classical
  exact ⟨⟨decide (P ⟨.«Ἔλλειψις», .«Ἔλλειψις»⟩), decide (P ⟨.«Ἔλλειψις», .«Μέσον»⟩),
      decide (P ⟨.«Ἔλλειψις», .«Ὑπερβολή»⟩)⟩,
    ⟨decide (P ⟨.«Μέσον», .«Ἔλλειψις»⟩), decide (P ⟨.«Μέσον», .«Μέσον»⟩),
      decide (P ⟨.«Μέσον», .«Ὑπερβολή»⟩)⟩,
    ⟨decide (P ⟨.«Ὑπερβολή», .«Ἔλλειψις»⟩), decide (P ⟨.«Ὑπερβολή», .«Μέσον»⟩),
      decide (P ⟨.«Ὑπερβολή», .«Ὑπερβολή»⟩)⟩⟩

theorem contains_belief_of (P : AugmentedState → Prop) (state : AugmentedState) :
    DelayedEvidence.Contains (beliefOf P) state ↔ P state := by
  obtain ⟨old, current⟩ := state
  cases old <;> cases current <;>
    simp [beliefOf, DelayedEvidence.Contains, DelayedEvidence.oldRow, DelayedEvidence.slot]

/-- **The channel's reached belief**, as a family: per law, the plants the
    channel knows after the word from the start. The belief form `N2` reads
    (`allowedB`, `holdsB`); for a sampled start it is the actual filter's
    family (`known_filter`). -/
noncomputable def knownFamily (row : Triad) (start : Family) (w : List Microevent) : Family :=
  ⟨beliefOf (Knows row start w .Frozen), beliefOf (Knows row start w .Assimilation),
    beliefOf (Knows row start w .Disturbed)⟩

theorem known_contains (row : Triad) (start : Family) (w : List Microevent) (model : Model)
    (state : AugmentedState) :
    DelayedEvidence.Contains (RegimeFamily.part (knownFamily row start w) model) state ↔
      Knows row start w model state := by
  cases model <;> exact contains_belief_of _ _

/-- A claim established by a family is established by every nonempty family
    inside it: knowing less never establishes more. -/
theorem holds_mono {claim : Claim} {small large : Family}
    (inside : ∀ model state, DelayedEvidence.Contains (RegimeFamily.part small model) state →
      DelayedEvidence.Contains (RegimeFamily.part large model) state)
    (full : RegimeFamily.FamilyNonempty small) (holds : Certificate.holdsB claim large = true) :
    Certificate.holdsB claim small = true := by
  have large' : delayed_evidence.claim_holds claim large = ok true := by
    rw [Certificate.holds_value, holds]
  have meaning := (Certificate.claim_holds_exact claim large).2.mp large'
  have goal : delayed_evidence.claim_holds claim small = ok true := by
    apply (Certificate.claim_holds_exact claim small).2.mpr
    cases claim with
    | Regime named =>
      obtain ⟨_, others⟩ := ((RegimeFamily.identify_exact large).2.1 named).mp meaning
      apply ((RegimeFamily.identify_exact small).2.1 named).mpr
      obtain ⟨model, state, member⟩ := full
      have same : model = named := by
        by_contra different
        exact others model different ⟨state, inside model state member⟩
      subst same
      refine ⟨⟨state, member⟩, fun other different ⟨s, m⟩ => others other different ⟨s, inside _ _ m⟩⟩
    | Current lean =>
      obtain ⟨_, all⟩ := (RegimeFamily.family_current_exact large lean).mp meaning
      exact (RegimeFamily.family_current_exact small lean).mpr
        ⟨full, fun model state member => all model state (inside model state member)⟩
  rw [Certificate.holds_value, Result.ok.injEq] at goal
  exact goal

/-- The baseline belief of a history lies inside the channel's knowledge at
    any cut of that history. -/
theorem cut_known {ctx : Certificate.Context} (rich : ctx.interface = .Rich) {start : Family}
    {history : History} {w : List Microevent} (cut : Cut ctx.row history w) {family : Family}
    (here : Certificate.along ctx start history = some family) :
    ∀ model state, DelayedEvidence.Contains (RegimeFamily.part family model) state →
      DelayedEvidence.Contains (RegimeFamily.part (knownFamily ctx.row start w) model) state := by
  intro model state member
  obtain ⟨origin, admitted, run⟩ :=
    ((Certificate.along_exact ctx start model history).1 family here state).mp member
  rw [← to_of_model model] at run
  obtain ⟨c, walk, plant⟩ := cut_walk rich cut run
  refine (known_contains _ _ _ _ _).mpr ⟨idleOf origin, c, ?_, walk, ?_⟩
  · exact admitted_idle (by rw [to_of_model]; exact admitted)
  · rw [plant]; rfl

/-! ## The bounded negative across the bridge (RQ31 T3) -/

/-- **The channel bounded negative** (RQ31 T3, rich interface). If a rich trap
    is accepted for a start, then for every legal channel policy and every
    horizon `n` there are a law, an admitted idle origin and a channel run of
    that policy with at most `n` receipts and at most three microevents per
    receipt plus two, that either has `n` receipts without the policy having
    stopped, its reached belief outside the goal set, or ends where the
    policy stops on a claim that the channel's reached belief does not
    establish. The trap premise stays (RQ31 §8.1): a
    whole-region obstruction is what the bridge transfers, never a channel
    trap. The law is fixed along the run; the run is the canonical expansion
    without waits, an admitted environment's choice. -/
theorem channel_trap_bounded_sound (trap : Certificate.Trap) (ctx : Certificate.Context)
    (start : Family) (rich : ctx.interface = .Rich)
    (accepted : delayed_evidence.check_trap trap ctx start = ok .Accepted) (cp : ChannelPolicy)
    (legal : Legal cp) (n : Nat) :
    ∃ law origin w c, Admitted start law origin ∧ ChannelRun law ctx.row cp origin w c ∧
      receipts w ≤ n ∧ w.length ≤ 3 * receipts w + 2 ∧
      ((receipts w = n ∧ (∀ claim, cp w ≠ .stop claim) ∧
          ¬ Certificate.GoalSet ctx (knownFamily ctx.row start w)) ∨
        ∃ claim, cp w = .stop claim ∧ ¬ (Certificate.allowedB ctx.goal claim = true ∧
          Certificate.holdsB claim (knownFamily ctx.row start w) = true)) := by
  obtain ⟨model, origin, history, state, admitted, exec, short, prefixes, ended⟩ :=
    Certificate.trap_bounded_sound trap ctx start accepted n (lower ctx.row cp)
  obtain ⟨family, here, outside⟩ := prefixes history.length (le_refl _)
  rw [List.take_length] at here
  have member := ((Certificate.along_exact ctx start model history).1 family here state).mpr
    ⟨origin, admitted, exec_run exec⟩
  rw [← to_of_model model] at exec admitted
  have expanded := expand_run rich legal exec
  have nonempty : RegimeFamily.FamilyNonempty family := ⟨model, state, member⟩
  cases decided : lower ctx.row cp history with
  | act u =>
    have live : ∀ claim, lower ctx.row cp history ≠ .stop claim := by
      intro claim e; rw [decided] at e; cases e
    obtain ⟨run, notStopped⟩ := expanded.1 live
    have full : history.length = n := by
      rcases ended with e | ⟨claim, _, e, _⟩
      · exact e
      · exact absurd e (live claim)
    refine ⟨_, _, _, _, admitted_idle admitted, run, ?_, ?_, Or.inl ⟨?_, notStopped, ?_⟩⟩
    · rw [receipts_idle_word]; omega
    · rw [receipts_idle_word, length_idle_word]; omega
    · rw [receipts_idle_word, full]
    · rintro ⟨_, claim, allowed, holds⟩
      exact outside ⟨(Certificate.nonemptyB_iff family).mpr nonempty, claim, allowed,
        holds_mono (cut_known rich .idle here) nonempty holds⟩
  | stop claim =>
    obtain ⟨w, c, run, stops, cut, _, few, short'⟩ := expanded.2 claim decided
    refine ⟨_, _, w, c, admitted_idle admitted, run, by omega, short', Or.inr ⟨claim, stops, ?_⟩⟩
    rintro ⟨allowed, holds⟩
    exact outside ⟨(Certificate.nonemptyB_iff family).mpr nonempty, claim, allowed,
      holds_mono (cut_known rich cut here) nonempty holds⟩

/-! ## Lifting any baseline policy (RQ31 T5) -/

/-- The lift of a baseline policy on rich slot histories: at an idle-ending
    word, erase it, encode the erased reports by their rich slots, and send
    the policy's input or stop with its claim; otherwise continue. -/
def liftBase (π : Policy) : ChannelPolicy := fun w =>
  if endsIdle w then
    match π (encodeAll (erasePure ⟨none, none⟩ w).2) with
    | .stop claim => .stop claim
    | .act u => .send u
  else .continue

/-- The lifted baseline policy is a boundary policy, in particular legal. -/
theorem lift_base_boundary (π : Policy) : ChannelBridge.Boundary (liftBase π) := by
  refine ⟨fun w => ⟨fun u sends => ?_, fun continues => ?_⟩, fun w claim stops => ?_⟩
  · unfold liftBase at sends; split at sends
    · assumption
    · cases sends
  · unfold liftBase at continues; split at continues
    · split at continues <;> cases continues
    · simp_all
  · unfold liftBase at stops; split at stops
    · assumption
    · cases stops

theorem run_cons {ctx : Certificate.Context} {model : Model} {a b c : AugmentedState}
    {u : Option Pull} {report : Report} {q : Nat} {history : History}
    (step : DelayedEvidence.Step model ctx.row u report a b)
    (inside : Certificate.ReportIn ctx.row ctx.interface q report)
    (run : Certificate.Run ctx model b history c) :
    Certificate.Run ctx model a ((u, q) :: history) c := by
  induction run with
  | nil => exact .snoc (.nil _) step inside
  | snoc _ step' inside' ih => exact .snoc ih step' inside'

/-- A baseline chain is a run of its rich slot history. -/
theorem chain_run {ctx : Certificate.Context} (rich : ctx.interface = .Rich) {model : Model}
    {a b : AugmentedState} {events : List BaseEvent}
    (chain : Channel.Chain model ctx.row a events b) :
    Certificate.Run ctx model a (encodeAll events) b := by
  induction chain with
  | nil => exact .nil _
  | cons step _ ih => exact run_cons step (by rw [rich]; exact slot_report_in step) ih

/-- **Forward consistency of the lifted baseline policy** (RQ31 T5, by the
    induction of `ChannelBridge.lift_forward_consistent`). From an idle origin
    with no pending stage, every channel run of `liftBase π` erases, through
    the actual transducer, to an execution of `π` from the origin's plant
    whose history is the erased reports' rich slots, one round per receipt;
    the baseline simulates the channel (`Sim`), at idle at the channel's own
    plant, and in transport the ledger holds the input `π` applies. -/
theorem lift_base_forward (π : Policy) (ctx : Certificate.Context) (rich : ctx.interface = .Rich)
    (law : Law) (origin : Config) (idle : origin.phase = .Idle)
    (cleared : origin.hidden.pending = none) {w : List Microevent} {c : Config}
    (run : ChannelRun law ctx.row (liftBase π) origin w c) :
    ∃ (ledger : Channel.Ledger) (erased : List BaseEvent) (base : AugmentedState),
      erasePure ⟨none, none⟩ w = (ledger, erased) ∧ erased.length = receipts w ∧
      Certificate.Exec ctx π (Channel.toModel law) (Channel.toAugmented origin.hidden.plant)
        (encodeAll erased) base ∧
      Channel.Sim law ctx.row c ledger base ∧
      (c.phase = .Idle → base = Channel.toAugmented c.hidden.plant) ∧
      (c.phase ≠ .Idle → π (encodeAll erased) = .act ledger.pull) := by
  induction run with
  | start =>
    refine ⟨_, _, _, rfl, rfl, .nil _, ?_, fun _ => rfl, fun busy => absurd idle busy⟩
    simp [Channel.Sim, idle, cleared]
  | @send w c c' u prior phase sends step ih =>
    obtain ⟨ledger, erased, base, erasedRun, counted, exec, related, _, _⟩ := ih
    have ends : endsIdle w = true := (ChannelBridge.walk_phase prior.walk idle).mp phase
    have acts : π (encodeAll erased) = .act u := by
      unfold liftBase at sends
      rw [if_pos ends, erasedRun] at sends
      simp only at sends
      split at sends
      · cases sends
      · cases sends; assumption
    obtain ⟨next, base', stepRun, advanced, related', _⟩ :=
      Channel.erase_step law ctx.row step ledger base related
    rw [Channel.erase_value] at stepRun
    obtain rfl := Result.ok.inj stepRun
    simp only [Channel.eraseF] at advanced related'
    subst advanced
    refine ⟨⟨u, none⟩, erased, _, ?_, ?_, exec, related', fun busy => ?_, fun _ => acts⟩
    · rw [ChannelBridge.erase_pure_snoc, erasedRun]; simp [Channel.eraseF, ChannelBridge.emitted]
    · rw [ChannelBridge.receipts_snoc]; simp [isReceive, counted]
    · have := (ChannelBridge.step_target_idle step).mp busy; simp [isReceive] at this
  | @environment w c c' e prior phase continues step ih =>
    obtain ⟨ledger, erased, base, erasedRun, counted, exec, related, _, busy⟩ := ih
    have pulled := busy phase
    obtain ⟨next, base', stepRun, advanced, related', _⟩ :=
      Channel.erase_step law ctx.row step ledger base related
    rw [Channel.erase_value] at stepRun
    obtain rfl := Result.ok.inj stepRun
    have targetIdle := ChannelBridge.step_target_idle step
    cases e with
    | Send u => exact absurd (ChannelBridge.send_from_idle step) phase
    | Wait =>
      simp only [Channel.eraseF] at advanced related'
      subst advanced
      refine ⟨_, erased, _, ?_, ?_, exec, related', fun idle' => ?_, fun _ => pulled⟩
      · rw [ChannelBridge.erase_pure_snoc, erasedRun]; simp [Channel.eraseF, ChannelBridge.emitted]
      · rw [ChannelBridge.receipts_snoc]; simp [isReceive, counted]
      · have := targetIdle.mp idle'; simp [isReceive] at this
    | Apply o =>
      simp only [Channel.eraseF] at advanced related'
      subst advanced
      refine ⟨_, erased, _, ?_, ?_, exec, related', fun idle' => ?_, fun _ => pulled⟩
      · rw [ChannelBridge.erase_pure_snoc, erasedRun]; simp [Channel.eraseF, ChannelBridge.emitted]
      · rw [ChannelBridge.receipts_snoc]; simp [isReceive, counted]
      · have := targetIdle.mp idle'; simp [isReceive] at this
    | Receive sample =>
      obtain ⟨k, reported⟩ := ChannelBridge.receive_from_report step
      obtain ⟨output, held⟩ := ChannelBridge.sim_report reported related
      simp only [Channel.eraseF, held] at advanced related'
      have idle' : c'.phase = .Idle := targetIdle.mpr rfl
      refine ⟨_, erased ++ [(ledger.pull, Channel.toReport ⟨output, sample.stage, sample.lean⟩)], base',
        ?_, ?_, ?_, related', fun _ => (ChannelBridge.sim_idle idle' related').2.1,
        fun busy' => absurd idle' busy'⟩
      · rw [ChannelBridge.erase_pure_snoc, erasedRun]
        simp [Channel.eraseF, ChannelBridge.emitted, held]
      · rw [ChannelBridge.receipts_snoc]; simp [isReceive, counted]
      · rw [encode_append]
        exact .snoc exec pulled advanced (by rw [rich]; exact slot_report_in advanced)

/-! ## Sure winning at idle starts, both ways (RQ31 Claim C) -/

/-- A baseline policy wins surely within `n` rounds from a start: every
    execution of every law from an admitted state has at most `n` rounds, has
    stopped at `n`, and stops only on a claim the goal allows and the exact
    belief of its history establishes. -/
def BaseWins (ctx : Certificate.Context) (start : Family) (π : Policy) (n : Nat) : Prop :=
  ∀ model origin history state,
    DelayedEvidence.Contains (RegimeFamily.part start model) origin →
    Certificate.Exec ctx π model origin history state →
      history.length ≤ n ∧ (history.length = n → ∃ claim, π history = .stop claim) ∧
      ∀ claim, π history = .stop claim → ∃ family, Certificate.along ctx start history = some family ∧
        Certificate.allowedB ctx.goal claim = true ∧ Certificate.holdsB claim family = true

/-- A channel policy wins surely within `n` receipts from a start: it is
    legal, and every channel run of every law from an admitted idle origin
    has at most `n` receipts, has stopped when it is idle after `n`, and stops
    only on a claim the goal allows and the channel's reached belief
    establishes. -/
def ChannelWins (row : Triad) (goal : Certificate.Goal) (start : Family) (cp : ChannelPolicy)
    (n : Nat) : Prop :=
  Legal cp ∧ ∀ law origin w c, Admitted start law origin → ChannelRun law row cp origin w c →
    receipts w ≤ n ∧ (receipts w = n → endsIdle w = true → ∃ claim, cp w = .stop claim) ∧
    ∀ claim, cp w = .stop claim → Certificate.allowedB goal claim = true ∧
      Certificate.holdsB claim (knownFamily row start w) = true

/-- **A winning channel policy lowers to a winning baseline policy** (RQ31,
    the first strategy statement, rich interface). Every execution of the
    lowered policy expands to a run of the channel policy (`expand_idle`,
    `expand_stop`); its stops are valid because the baseline belief of the
    history lies inside the channel's knowledge at the cut (`cut_known`). -/
theorem lower_wins {ctx : Certificate.Context} (rich : ctx.interface = .Rich) {start : Family}
    {cp : ChannelPolicy} {n : Nat} (wins : ChannelWins ctx.row ctx.goal start cp n) :
    BaseWins ctx start (lower ctx.row cp) n := by
  obtain ⟨legal, sure⟩ := wins
  intro model origin history state member exec
  have run := exec_run exec
  have member0 := member
  rw [← to_of_model model] at exec member
  have admitted := admitted_idle member
  have bounded : history.length ≤ n := by
    rcases List.eq_nil_or_concat history with rfl | ⟨prior, ⟨u, q⟩, rfl⟩
    · simp
    · rw [List.concat_eq_append] at exec ⊢
      obtain ⟨_, _, prior', acts, _, _⟩ := exec_snoc_inv exec
      obtain ⟨quiet, sends, _⟩ := (lower_act legal ctx.row prior u).mp acts
      obtain ⟨few, final, _⟩ := sure _ _ _ _ admitted (expand_idle rich legal prior' quiet)
      rw [receipts_idle_word] at few final
      have : prior.length ≠ n := fun e => by
        obtain ⟨claim, e'⟩ := final e (ends_idle_word _ _)
        rw [sends] at e'; cases e'
      simp; omega
  refine ⟨bounded, fun full => ?_, fun claim stops => ?_⟩
  · cases lateCase : late ctx.row cp history with
    | some claim => exact ⟨claim, (lower_stop _ _ _ _).mpr (Or.inl lateCase)⟩
    | none =>
      obtain ⟨_, final, _⟩ := sure _ _ _ _ admitted (expand_idle rich legal exec lateCase)
      rw [receipts_idle_word] at final
      obtain ⟨claim, e⟩ := final full (ends_idle_word _ _)
      exact ⟨claim, (lower_stop _ _ _ _).mpr (Or.inr ⟨lateCase, Or.inl e⟩)⟩
  · obtain ⟨w, c, channelRun, cpStops, cut, _, _, _⟩ := expand_stop rich legal exec stops
    obtain ⟨_, _, valid⟩ := sure _ _ _ _ admitted channelRun
    obtain ⟨allowed, holds⟩ := valid claim cpStops
    cases here : Certificate.along ctx start history with
    | none => exact absurd run ((Certificate.along_exact ctx start model history).2 here origin state member0)
    | some family =>
      have reached := ((Certificate.along_exact ctx start model history).1 family here state).mpr
        ⟨origin, member0, run⟩
      exact ⟨family, rfl, allowed, holds_mono (cut_known rich cut here) ⟨model, state, reached⟩ holds⟩

/-- **A winning baseline policy lifts to a winning channel policy** (RQ31 T5,
    rich interface, any baseline policy). The lifted policy stops only at idle;
    there the channel's knowledge is nonempty and lies inside the baseline
    belief of the erased history (`Channel.erase_sound_start`), so a claim
    that belief establishes the channel's knowledge establishes too. -/
theorem lift_base_wins {ctx : Certificate.Context} (rich : ctx.interface = .Rich) {start : Family}
    {π : Policy} {n : Nat} (wins : BaseWins ctx start π n) :
    ChannelWins ctx.row ctx.goal start (liftBase π) n := by
  refine ⟨(lift_base_boundary π).1, fun law origin w c admitted run => ?_⟩
  obtain ⟨idle, cleared, member⟩ := admitted
  obtain ⟨ledger, erased, base, erasedRun, counted, exec, _, _, _⟩ :=
    lift_base_forward π ctx rich law origin idle cleared run
  obtain ⟨bounded, final, valid⟩ := wins _ _ _ _ member exec
  have lengthEq : (encodeAll erased).length = receipts w := by simp [encodeAll, counted]
  have decided : endsIdle w = true → liftBase π w = match π (encodeAll erased) with
      | .stop claim => .stop claim
      | .act u => .send u := by
    intro ends; simp only [liftBase, if_pos ends, erasedRun]
  refine ⟨by omega, fun full ends => ?_, fun claim stops => ?_⟩
  · obtain ⟨claim, e⟩ := final (by omega)
    exact ⟨claim, by rw [decided ends, e]⟩
  · have ends : endsIdle w = true := (lift_base_boundary π).2 w claim stops
    rw [decided ends] at stops
    have chosen : π (encodeAll erased) = .stop claim := by
      split at stops
      · cases stops; assumption
      · cases stops
    obtain ⟨family, here, allowed, holds⟩ := valid claim chosen
    refine ⟨allowed, holds_mono (fun model s known => ?_) ?_ holds⟩
    · obtain ⟨origin1, c1, ⟨idle1, cleared1, member1⟩, walk1, plant1⟩ :=
        (known_contains _ _ _ _ _).mp known
      obtain ⟨final1, emitted, base1, erased1, chain, related1, _⟩ :=
        Channel.erase_sound_start (ofModel model) ctx.row walk1 ⟨idle1, cleared1⟩
      rw [ChannelBridge.erase_word_pure, erasedRun] at erased1
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok.inj erased1)
      have idleEnd : c1.phase = .Idle := (ChannelBridge.walk_phase walk1 idle1).mpr ends
      have based := (ChannelBridge.sim_idle idleEnd related1).2.1
      rw [to_of_model] at chain member1
      have realized := chain_run rich chain
      rw [based, plant1] at realized
      exact ((Certificate.along_exact ctx start model _).1 family here s).mpr ⟨_, member1, realized⟩
    · refine ⟨Channel.toModel law, Channel.toAugmented c.hidden.plant,
        (known_contains _ _ _ _ _).mpr ⟨origin, c, ?_, ?_, rfl⟩⟩
      · rw [of_to_model]; exact ⟨idle, cleared, member⟩
      · rw [of_to_model]; exact run.walk

/-- **Region equality at idle starts** (RQ31 Claim C, rich interface): some
    channel policy wins surely from the start's idle origins exactly when some
    baseline policy wins surely from the start, within the same bound. -/
theorem idle_region {ctx : Certificate.Context} (rich : ctx.interface = .Rich) (start : Family) :
    (∃ cp n, ChannelWins ctx.row ctx.goal start cp n) ↔ ∃ π n, BaseWins ctx start π n :=
  ⟨fun ⟨_, n, wins⟩ => ⟨_, n, lower_wins rich wins⟩,
    fun ⟨_, n, wins⟩ => ⟨_, n, lift_base_wins rich wins⟩⟩

/-! ## The rank policy (RQ31 T5) -/

open Classical in
/-- The rank policy: at a history whose exact belief is in the goal set, stop
    with the selected goal claim; otherwise apply the family-level selector
    `RankPolicy.selectInput`, a chosen input into the layer below the belief's
    least attractor layer; on an impossible or unranked history, a default
    input. -/
noncomputable def rankPolicy (ctx : Certificate.Context) (start : Family) : Policy := fun history =>
  match Certificate.along ctx start history with
  | none => .act none
  | some family =>
    if Certificate.GoalSet ctx family then .stop (RankPolicy.selectClaim ctx family)
    else .act (RankPolicy.selectInput ctx family)

theorem rank_stop {ctx : Certificate.Context} {start : Family} {history : History} {claim : Claim}
    (stops : rankPolicy ctx start history = .stop claim) :
    ∃ family, Certificate.along ctx start history = some family ∧
      Certificate.allowedB ctx.goal claim = true ∧ Certificate.holdsB claim family = true := by
  unfold rankPolicy at stops
  split at stops
  · cases stops
  · rename_i family _
    split at stops
    · rename_i goal
      cases stops
      exact ⟨family, by assumption, RankPolicy.select_claim_spec goal⟩
    · cases stops

theorem rank_goal {ctx : Certificate.Context} {start : Family} {history : History} {family : Family}
    (here : Certificate.along ctx start history = some family) (goal : Certificate.GoalSet ctx family) :
    ∃ claim, rankPolicy ctx start history = .stop claim := by
  classical
  refine ⟨RankPolicy.selectClaim ctx family, ?_⟩
  unfold rankPolicy
  simp only [here, if_pos goal]

theorem rank_act {ctx : Certificate.Context} {start : Family} {history : History} {family : Family}
    {k : Nat} {u : Option Pull} (here : Certificate.along ctx start history = some family)
    (ranked : Certificate.W ctx k family) (acts : rankPolicy ctx start history = .act u) :
    ∀ q < 18, ∀ next, Certificate.succ ctx.row ctx.interface family u q = some next →
      Certificate.W ctx (k - 1) next := by
  classical
  have notGoal : ¬ Certificate.GoalSet ctx family := fun goal => by
    obtain ⟨claim, e⟩ := rank_goal here goal; rw [e] at acts; cases acts
  unfold rankPolicy at acts
  simp only [here, if_neg notGoal] at acts
  cases acts
  intro q hq next e
  have below := (RankPolicy.rank_spec ranked).2
  exact Certificate.W_mono ctx (by omega)
    ((RankPolicy.select_input_sound ranked notGoal).2.2 q hq next e)

theorem report_in_small {row : Triad} {interface : Certificate.Interface} {q : Nat}
    {report : Report} (inside : Certificate.ReportIn row interface q report) : q < 18 := by
  cases interface with
  | Rich =>
    by_contra large
    simp only [Certificate.ReportIn, Certificate.reportAtN] at inside
    split at inside <;> first | omega | cases inside
  | Coarse =>
    by_contra large
    simp only [Certificate.ReportIn, Certificate.sampleAtN] at inside
    split at inside <;> first | omega | cases inside

/-- Along every execution of the rank policy from a layer-`n` start, the exact
    belief of the history holds the state and lies in layer `n - length`. -/
theorem rank_invariant {ctx : Certificate.Context} {start : Family} {n : Nat}
    (ranked : Certificate.W ctx n start) {model : Model} {origin state : AugmentedState}
    {history : History} (member : DelayedEvidence.Contains (RegimeFamily.part start model) origin)
    (exec : Certificate.Exec ctx (rankPolicy ctx start) model origin history state) :
    ∃ family, Certificate.along ctx start history = some family ∧
      DelayedEvidence.Contains (RegimeFamily.part family model) state ∧ history.length ≤ n ∧
      Certificate.W ctx (n - history.length) family := by
  induction exec with
  | nil => exact ⟨start, rfl, member, by simp, by simpa using ranked⟩
  | @snoc state' next history' u q report prior acts step inside ih =>
    obtain ⟨family, here, present, short, layer⟩ := ih
    have notGoal : ¬ Certificate.GoalSet ctx family := fun goal => by
      obtain ⟨claim, e⟩ := rank_goal here goal; rw [e] at acts; cases acts
    have notFull : history'.length ≠ n := fun e => by
      rw [e, Nat.sub_self] at layer; exact notGoal layer
    obtain ⟨successor, found, member'⟩ :=
      (Certificate.succ_exact ctx.row ctx.interface family u q model next).mpr
        ⟨state', report, present, step, inside⟩
    have layer' := rank_act here layer acts q (report_in_small inside) successor found
    refine ⟨successor, ?_, member', by simp; omega, ?_⟩
    · rw [Certificate.along_snoc, here]; simpa using found
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rwa [show n - (history'.length + 1) = n - history'.length - 1 by omega]

/-- **The rank policy is sound** (RQ31 T5): from a start in attractor layer
    `n`, every execution of every law stops validly within `n` rounds. -/
theorem rank_policy_sound {ctx : Certificate.Context} {start : Family} {n : Nat}
    (ranked : Certificate.W ctx n start) : BaseWins ctx start (rankPolicy ctx start) n := by
  intro model origin history state member exec
  obtain ⟨family, here, _, short, layer⟩ := rank_invariant ranked member exec
  refine ⟨short, fun full => ?_, fun claim stops => rank_stop stops⟩
  rw [full, Nat.sub_self] at layer
  exact rank_goal here layer

/-- From a start in attractor layer `n`, the lifted rank policy wins surely in
    the channel within `n` receipts. -/
theorem rank_channel_wins {ctx : Certificate.Context} (rich : ctx.interface = .Rich)
    {start : Family} {n : Nat} (ranked : Certificate.W ctx n start) :
    ChannelWins ctx.row ctx.goal start (liftBase (rankPolicy ctx start)) n :=
  lift_base_wins rich (rank_policy_sound ranked)

/-! ## The refuting stop (the converse of `claim_sound`) -/

/-- **A claim that fails on a nonempty family is refuted by one of its
    members**, the converse of `Certificate.claim_sound`, from the exact
    identification and current-lean projections. -/
theorem claim_refuted {claim : Claim} {family : Family}
    (full : RegimeFamily.FamilyNonempty family) (fails : Certificate.holdsB claim family = false) :
    ∃ model state, DelayedEvidence.Contains (RegimeFamily.part family model) state ∧
      ¬ Certificate.ClaimTrue claim model state := by
  have notHolds : delayed_evidence.claim_holds claim family ≠ ok true := by
    rw [Certificate.holds_value, fails]; simp
  have meaning := fun h => notHolds ((Certificate.claim_holds_exact claim family).2.mpr h)
  cases claim with
  | Regime named =>
    by_contra none
    simp only [not_exists, not_and, not_not, Certificate.ClaimTrue] at none
    apply meaning
    apply ((RegimeFamily.identify_exact family).2.1 named).mpr
    obtain ⟨model, state, member⟩ := full
    have same := none model state member
    subst same
    exact ⟨⟨state, member⟩, fun other different ⟨s, m⟩ => different (none other s m).symm⟩
  | Current lean =>
    by_contra none
    simp only [not_exists, not_and, not_not, Certificate.ClaimTrue] at none
    exact meaning ((RegimeFamily.family_current_exact family lean).mpr ⟨full, none⟩)

/-- An execution's decisions depend on the history alone: any run of another
    law realizing the same history is an execution of the same policy. -/
theorem exec_transfer {ctx : Certificate.Context} {π : Policy} {model model' : Model}
    {origin origin' state state' : AugmentedState} {history : History}
    (exec : Certificate.Exec ctx π model origin history state)
    (run : Certificate.Run ctx model' origin' history state') :
    Certificate.Exec ctx π model' origin' history state' := by
  induction run generalizing state with
  | nil => exact .nil _
  | @snoc s n h u q report _ step inside ih =>
    obtain ⟨_, _, prior, acts, _, _⟩ := exec_snoc_inv exec
    exact .snoc (ih prior) acts step inside

/-- **The refuting channel negative** (RQ31 T3 with the law chosen against the
    claim). Under an accepted rich trap, for every legal channel policy and
    every horizon there are a law, an admitted idle origin and a channel run
    of the policy with at most `n` receipts that either has `n` receipts
    without a stop, or ends where the policy stops on a claim that the goal
    does not allow or that is false of that law and the run's actual plant. -/
theorem channel_trap_refuting (trap : Certificate.Trap) (ctx : Certificate.Context)
    (start : Family) (rich : ctx.interface = .Rich)
    (accepted : delayed_evidence.check_trap trap ctx start = ok .Accepted) (cp : ChannelPolicy)
    (legal : Legal cp) (n : Nat) :
    ∃ law origin w c, Admitted start law origin ∧ ChannelRun law ctx.row cp origin w c ∧
      receipts w ≤ n ∧ w.length ≤ 3 * receipts w + 2 ∧
      ((receipts w = n ∧ ∀ claim, cp w ≠ .stop claim) ∨
        ∃ claim, cp w = .stop claim ∧ ¬ (Certificate.allowedB ctx.goal claim = true ∧
          Certificate.ClaimTrue claim (Channel.toModel law) (Channel.toAugmented c.hidden.plant))) := by
  obtain ⟨model, origin, history, state, admitted, exec, short, prefixes, ended⟩ :=
    Certificate.trap_bounded_sound trap ctx start accepted n (lower ctx.row cp)
  obtain ⟨family, here, outside⟩ := prefixes history.length (le_refl _)
  rw [List.take_length] at here
  have member := ((Certificate.along_exact ctx start model history).1 family here state).mpr
    ⟨origin, admitted, exec_run exec⟩
  have nonempty : RegimeFamily.FamilyNonempty family := ⟨model, state, member⟩
  cases decided : lower ctx.row cp history with
  | act u =>
    rw [← to_of_model model] at exec admitted
    have live : ∀ claim, lower ctx.row cp history ≠ .stop claim := by
      intro claim e; rw [decided] at e; cases e
    obtain ⟨run, notStopped⟩ := (expand_run rich legal exec).1 live
    have full : history.length = n := by
      rcases ended with e | ⟨claim, _, e, _⟩
      · exact e
      · exact absurd e (live claim)
    refine ⟨_, _, _, _, admitted_idle admitted, run, ?_, ?_, Or.inl ⟨?_, notStopped⟩⟩
    · rw [receipts_idle_word]; omega
    · rw [receipts_idle_word, length_idle_word]; omega
    · rw [receipts_idle_word, full]
  | stop claim =>
    by_cases allowed : Certificate.allowedB ctx.goal claim = true
    · have fails : Certificate.holdsB claim family = false := by
        cases h : Certificate.holdsB claim family
        · rfl
        · exact absurd ⟨(Certificate.nonemptyB_iff family).mpr nonempty, claim, allowed, h⟩ outside
      obtain ⟨model', state', member', wrong⟩ := claim_refuted nonempty fails
      obtain ⟨origin', admitted', run'⟩ :=
        ((Certificate.along_exact ctx start model' history).1 family here state').mp member'
      have exec' := exec_transfer exec run'
      rw [← to_of_model model'] at exec' admitted'
      obtain ⟨w, c, run, stops, _, plant, few, short'⟩ := expand_stop rich legal exec' decided
      refine ⟨_, _, w, c, admitted_idle admitted', run, by omega, short',
        Or.inr ⟨claim, stops, fun ⟨_, true'⟩ => wrong ?_⟩⟩
      rw [plant, to_of_model] at true'
      exact true'
    · rw [← to_of_model model] at exec admitted
      obtain ⟨w, c, run, stops, _, _, few, short'⟩ := expand_stop rich legal exec decided
      exact ⟨_, _, w, c, admitted_idle admitted, run, by omega, short',
        Or.inr ⟨claim, stops, fun ⟨yes, _⟩ => allowed yes⟩⟩

/-! ## The actual filter's family at a sampled start -/

def unionSet (a b c : channel.LeanSet) : delayed_evidence.LeanSet :=
  ⟨a.deficiency || b.deficiency || c.deficiency, a.mean || b.mean || c.mean,
    a.excess || b.excess || c.excess⟩

/-- The plant belief of a channel belief: its three pending fibers united, the
    pending stage projected out. -/
def plantBelief (belief : Channel.Belief) : DelayedEvidence.Belief :=
  ⟨unionSet belief.quiescent.old_deficiency belief.now.old_deficiency belief.one_back.old_deficiency,
    unionSet belief.quiescent.old_mean belief.now.old_mean belief.one_back.old_mean,
    unionSet belief.quiescent.old_excess belief.now.old_excess belief.one_back.old_excess⟩

private theorem exists_pending (p : Option Channel.Stage → Prop) :
    (∃ pending, p pending) ↔ p none ∨ p (some .Now) ∨ p (some .OneBack) := by
  constructor
  · rintro ⟨pending, h⟩
    rcases pending with _ | ⟨_ | _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h) <;> exact ⟨_, h⟩

theorem plant_belief_contains (belief : Channel.Belief) (state : AugmentedState) :
    DelayedEvidence.Contains (plantBelief belief) state ↔
      ∃ pending, Channel.Contains belief ⟨Channel.ofAugmented state, pending⟩ := by
  rw [exists_pending]
  obtain ⟨old, current⟩ := state
  cases old <;> cases current <;>
    simp [plantBelief, unionSet, DelayedEvidence.Contains, DelayedEvidence.oldRow,
      DelayedEvidence.slot, Channel.Contains, Channel.fiberOf, Channel.oldRow, Channel.slot,
      Channel.ofAugmented, or_assoc]

/-- The actual filter's plant belief under one law; empty if it fails, which
    it never does (`Channel.prefix_exact`). -/
def filterBelief (law : Law) (row : Triad) (sample : State) (w : List Microevent) :
    DelayedEvidence.Belief :=
  match filterAfter law row sample w with
  | ok session => plantBelief session.belief
  | _ => Certificate.zeroFamily.frozen

/-- **The filter's family**: the actual stop-and-wait filter run under each
    law from the startup sample, its plant belief per law. -/
def filterFamily (row : Triad) (sample : State) (w : List Microevent) : Family :=
  ⟨filterBelief .Frozen row sample w, filterBelief .Assimilation row sample w,
    filterBelief .Disturbed row sample w⟩

theorem filter_family_contains (row : Triad) (sample : State) (w : List Microevent) (model : Model)
    (state : AugmentedState) :
    DelayedEvidence.Contains (RegimeFamily.part (filterFamily row sample w) model) state ↔
      ∃ c, Channel.Paths (ofModel model) row (Channel.Start sample) w c ∧
        Channel.toAugmented c.hidden.plant = state := by
  have component : RegimeFamily.part (filterFamily row sample w) model =
      filterBelief (ofModel model) row sample w := by cases model <;> rfl
  obtain ⟨final, run, _, _, represented⟩ := Channel.prefix_exact (ofModel model) row sample w
  have filtered : filterBelief (ofModel model) row sample w = plantBelief final.belief := by
    simp only [filterBelief, filterAfter, run]
  rw [component, filtered, plant_belief_contains]
  constructor
  · rintro ⟨pending, present⟩
    exact ⟨_, (represented ⟨final.phase, _⟩).mp ⟨rfl, present⟩, rfl⟩
  · rintro ⟨⟨phase, plant, pending⟩, reach, rfl⟩
    exact ⟨pending, ((represented _).mpr reach).2⟩

theorem belief_ext {a b : DelayedEvidence.Belief}
    (h : ∀ state, DelayedEvidence.Contains a state ↔ DelayedEvidence.Contains b state) : a = b := by
  have k : ∀ old current, DelayedEvidence.slot (DelayedEvidence.oldRow a old) current =
      DelayedEvidence.slot (DelayedEvidence.oldRow b old) current :=
    fun old current => Bool.eq_iff_iff.mpr (h ⟨old, current⟩)
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, ⟨a7, a8, a9⟩⟩ := a
  obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, ⟨b7, b8, b9⟩⟩ := b
  have e1 := k .«Ἔλλειψις» .«Ἔλλειψις»
  have e2 := k .«Ἔλλειψις» .«Μέσον»
  have e3 := k .«Ἔλλειψις» .«Ὑπερβολή»
  have e4 := k .«Μέσον» .«Ἔλλειψις»
  have e5 := k .«Μέσον» .«Μέσον»
  have e6 := k .«Μέσον» .«Ὑπερβολή»
  have e7 := k .«Ὑπερβολή» .«Ἔλλειψις»
  have e8 := k .«Ὑπερβολή» .«Μέσον»
  have e9 := k .«Ὑπερβολή» .«Ὑπερβολή»
  simp only [DelayedEvidence.oldRow, DelayedEvidence.slot] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9
  rfl

theorem family_ext {a b : Family}
    (h : ∀ model state, DelayedEvidence.Contains (RegimeFamily.part a model) state ↔
      DelayedEvidence.Contains (RegimeFamily.part b model) state) : a = b := by
  obtain ⟨af, aa, ad⟩ := a
  obtain ⟨bf, ba, bd⟩ := b
  have frozen := belief_ext (h .Frozen)
  have assimilation := belief_ext (h .Assimilation)
  have disturbed := belief_ext (h .Disturbed)
  simp only [RegimeFamily.part] at frozen assimilation disturbed
  rw [frozen, assimilation, disturbed]

/-- At a sampled start, the channel's reached belief is the actual filter's
    family. -/
theorem known_filter (row : Triad) {start : Family} {sample : State}
    (sampled : ∀ model state, DelayedEvidence.Contains (RegimeFamily.part start model) state ↔
      state.old = sample) (w : List Microevent) :
    knownFamily row start w = filterFamily row sample w := by
  apply family_ext
  intro model state
  rw [known_contains, filter_family_contains]
  constructor
  · rintro ⟨origin, c, ⟨idle, cleared, member⟩, walk, plant⟩
    rw [to_of_model] at member
    exact ⟨c, (Channel.paths_iff_walk _ _ _ _ _).mpr
      ⟨origin, ⟨idle, cleared, (sampled _ _).mp member⟩, walk⟩, plant⟩
  · rintro ⟨c, reach, plant⟩
    obtain ⟨origin, ⟨idle, cleared, old⟩, walk⟩ := (Channel.paths_iff_walk _ _ _ _ _).mp reach
    refine ⟨origin, c, ⟨idle, cleared, ?_⟩, walk, plant⟩
    rw [to_of_model]; exact (sampled _ _).mpr old

theorem full_start_sampled (model : Model) (state : AugmentedState) :
    DelayedEvidence.Contains (RegimeFamily.part Certificate.fullStart model) state ↔
      state.old = .«Μέσον» := by
  obtain ⟨old, current⟩ := state
  cases model <;> cases old <;> cases current <;> (simp only [DelayedEvidence.Contains]; decide)

/-- **The channel negative at the full start** (RQ18's rich trap, every triad
    row): for every legal channel policy and every horizon, some law, some
    idle startup at the mean sample and some channel run of the policy with
    at most `n` receipts either reach `n` receipts without a stop, the actual
    filter's family outside the goal set, or stop on a regime claim that
    family does not establish. -/
theorem full_start_channel_negative (row : Triad) (cp : ChannelPolicy) (legal : Legal cp) (n : Nat) :
    ∃ law origin w c, Channel.Start .«Μέσον» origin ∧ ChannelRun law row cp origin w c ∧
      receipts w ≤ n ∧ w.length ≤ 3 * receipts w + 2 ∧
      ((receipts w = n ∧ (∀ claim, cp w ≠ .stop claim) ∧
          ¬ Certificate.GoalSet (Certificate.regimeContext row .Rich) (filterFamily row .«Μέσον» w)) ∨
        ∃ claim, cp w = .stop claim ∧ ¬ (Certificate.allowedB .IdentifyRegime claim = true ∧
          Certificate.holdsB claim (filterFamily row .«Μέσον» w) = true)) := by
  obtain ⟨law, origin, w, c, ⟨idle, cleared, member⟩, run, few, short, outcome⟩ :=
    channel_trap_bounded_sound CertificateBundle.richTrap (Certificate.regimeContext row .Rich)
      Certificate.fullStart rfl (Certificate.trap_rich_accepted row) cp legal n
  rw [known_filter _ full_start_sampled] at outcome
  exact ⟨law, origin, w, c, ⟨idle, cleared, (full_start_sampled _ _).mp member⟩, run, few, short,
    outcome⟩

/-! ## Kernel witnesses -/

deriving instance DecidableEq for Certificate.Decision, ChannelBridge.ChannelDecision

/-- A legal shape: send `u` at every idle word, never send in transport. -/
theorem legal_shape (u : Option Pull) (f : List Microevent → ChannelDecision)
    (never : ∀ w v, f w ≠ .send v) : Legal (fun w => if endsIdle w then .send u else f w) := by
  intro w
  refine ⟨fun v sends => ?_, fun continues => ?_⟩
  · by_contra notIdle
    simp only at sends
    rw [if_neg notIdle] at sends
    exact never w v sends
  · cases ends : endsIdle w
    · rfl
    · simp only at continues
      rw [if_pos ends] at continues; cases continues

/-- Stops on the Disturbed regime right after the first send: a
    command-phase stop. -/
def commandStopper : ChannelPolicy := fun w =>
  if endsIdle w then .send none
  else match w.getLast? with
    | some (.Send _) => .stop (.Regime .Disturbed)
    | _ => .continue

/-- Stops on the Disturbed regime right after the second application: a
    report-phase stop. -/
def reportStopper : ChannelPolicy := fun w =>
  if endsIdle w then .send none
  else match w.getLast? with
    | some (.Apply _) => if receipts w = 1 then .stop (.Regime .Disturbed) else .continue
    | _ => .continue

theorem command_stopper_legal : Legal commandStopper :=
  legal_shape none _ fun w v => by split <;> simp

theorem report_stopper_legal : Legal reportStopper :=
  legal_shape none _ fun w v => by split <;> (try split) <;> simp

/-- The lowering normalizes the command-phase stop backward: the policy stops
    after the send at the empty word, and the lowered policy stops at the
    empty history, before any round. -/
theorem command_stop_lowered (row : Triad) :
    commandStopper [.Send none] = .stop (.Regime .Disturbed) ∧
      lower row commandStopper [] = .stop (.Regime .Disturbed) := by
  cases row <;> decide +kernel

/-- The lowering normalizes the report-phase stop forward: the policy stops
    after the second application, and the lowered policy applies the zero
    pull at the empty history and after one round, and stops after two, at
    the next history. -/
theorem report_stop_lowered (row : Triad) :
    reportStopper (reportWord row [(none, 7)] none 7) = .stop (.Regime .Disturbed) ∧
      lower row reportStopper [] = .act none ∧ lower row reportStopper [(none, 7)] = .act none ∧
      lower row reportStopper [(none, 7), (none, 7)] = .stop (.Regime .Disturbed) := by
  cases row <;> decide +kernel

/-- An instance of the channel negative from the full start against the
    report-phase stopper, at horizon two. -/
theorem report_stopper_trapped (row : Triad) :
    ∃ law origin w c, Channel.Start .«Μέσον» origin ∧ ChannelRun law row reportStopper origin w c ∧
      receipts w ≤ 2 ∧ w.length ≤ 3 * receipts w + 2 ∧
      ((receipts w = 2 ∧ (∀ claim, reportStopper w ≠ .stop claim) ∧
          ¬ Certificate.GoalSet (Certificate.regimeContext row .Rich) (filterFamily row .«Μέσον» w)) ∨
        ∃ claim, reportStopper w = .stop claim ∧ ¬ (Certificate.allowedB .IdentifyRegime claim = true ∧
          Certificate.holdsB claim (filterFamily row .«Μέσον» w) = true)) :=
  full_start_channel_negative row reportStopper report_stopper_legal 2

/-! ## Axiom guards -/

/-- info: 'Ethos.Verification.ChannelNegative.walk_snoc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_snoc_iff

/-- info: 'Ethos.Verification.ChannelNegative.step_quiescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_quiescent

/-- info: 'Ethos.Verification.ChannelNegative.wait_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wait_hidden

/-- info: 'Ethos.Verification.ChannelNegative.send_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms send_iff

/-- info: 'Ethos.Verification.ChannelNegative.receive_plant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms receive_plant

/-- info: 'Ethos.Verification.ChannelNegative.walk_quiescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_quiescent

/-- info: 'Ethos.Verification.ChannelNegative.quiescent_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quiescent_fiber

/-- info: 'Ethos.Verification.ChannelNegative.command_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms command_reflection

/-- info: 'Ethos.Verification.ChannelNegative.report_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_forward

/-- info: 'Ethos.Verification.ChannelNegative.lower_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lower_value

/-- info: 'Ethos.Verification.ChannelNegative.canon_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms canon_append

/-- info: 'Ethos.Verification.ChannelNegative.canon_single' depends on axioms: [propext] -/
#guard_msgs in
#print axioms canon_single

/-- info: 'Ethos.Verification.ChannelNegative.idle_word_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms idle_word_nil

/-- info: 'Ethos.Verification.ChannelNegative.idle_word_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms idle_word_snoc

/-- info: 'Ethos.Verification.ChannelNegative.late_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms late_nil

/-- info: 'Ethos.Verification.ChannelNegative.late_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms late_snoc

/-- info: 'Ethos.Verification.ChannelNegative.ends_idle_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ends_idle_canon

/-- info: 'Ethos.Verification.ChannelNegative.ends_idle_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ends_idle_word

/-- info: 'Ethos.Verification.ChannelNegative.receipts_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receipts_canon

/-- info: 'Ethos.Verification.ChannelNegative.length_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms length_canon

/-- info: 'Ethos.Verification.ChannelNegative.erase_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms erase_canon

/-- info: 'Ethos.Verification.ChannelNegative.stop_of_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms stop_of_none

/-- info: 'Ethos.Verification.ChannelNegative.stop_of_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms stop_of_some

/-- info: 'Ethos.Verification.ChannelNegative.legal_continue' depends on axioms: [propext] -/
#guard_msgs in
#print axioms legal_continue

/-- info: 'Ethos.Verification.ChannelNegative.lower_act' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lower_act

/-- info: 'Ethos.Verification.ChannelNegative.lower_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lower_stop

/-- info: 'Ethos.Verification.ChannelNegative.decode_report_in' depends on axioms: [propext] -/
#guard_msgs in
#print axioms decode_report_in

/-- info: 'Ethos.Verification.ChannelNegative.exec_snoc_inv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms exec_snoc_inv

/-- info: 'Ethos.Verification.ChannelNegative.exec_run' does not depend on any axioms -/
#guard_msgs in
#print axioms exec_run

/-- info: 'Ethos.Verification.ChannelNegative.chain_snoc' does not depend on any axioms -/
#guard_msgs in
#print axioms chain_snoc

/-- info: 'Ethos.Verification.ChannelNegative.slot_report_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slot_report_in

/-- info: 'Ethos.Verification.ChannelNegative.slot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slot_eq

/-- info: 'Ethos.Verification.ChannelNegative.encode_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encode_append

/-- info: 'Ethos.Verification.ChannelNegative.exec_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exec_chain

/-- info: 'Ethos.Verification.ChannelNegative.round_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms round_steps

/-- info: 'Ethos.Verification.ChannelNegative.run_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_walk

/-- info: 'Ethos.Verification.ChannelNegative.ends_report_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ends_report_word

/-- info: 'Ethos.Verification.ChannelNegative.receipts_idle_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receipts_idle_word

/-- info: 'Ethos.Verification.ChannelNegative.length_idle_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms length_idle_word

/-- info: 'Ethos.Verification.ChannelNegative.receipts_report_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receipts_report_word

/-- info: 'Ethos.Verification.ChannelNegative.length_report_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms length_report_word

/-- info: 'Ethos.Verification.ChannelNegative.send_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms send_idle

/-- info: 'Ethos.Verification.ChannelNegative.expand_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_idle

/-- info: 'Ethos.Verification.ChannelNegative.expand_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_stop

/-- info: 'Ethos.Verification.ChannelNegative.cut_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_walk

/-- info: 'Ethos.Verification.ChannelNegative.expand_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_run

/-- info: 'Ethos.Verification.ChannelNegative.to_of_model' does not depend on any axioms -/
#guard_msgs in
#print axioms to_of_model

/-- info: 'Ethos.Verification.ChannelNegative.of_to_model' does not depend on any axioms -/
#guard_msgs in
#print axioms of_to_model

/-- info: 'Ethos.Verification.ChannelNegative.admitted_idle' does not depend on any axioms -/
#guard_msgs in
#print axioms admitted_idle

/-- info: 'Ethos.Verification.ChannelNegative.contains_belief_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms contains_belief_of

/-- info: 'Ethos.Verification.ChannelNegative.known_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms known_contains

/-- info: 'Ethos.Verification.ChannelNegative.holds_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms holds_mono

/-- info: 'Ethos.Verification.ChannelNegative.cut_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_known

/-- info: 'Ethos.Verification.ChannelNegative.channel_trap_bounded_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms channel_trap_bounded_sound

/-- info: 'Ethos.Verification.ChannelNegative.lift_base_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_base_boundary

/-- info: 'Ethos.Verification.ChannelNegative.run_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms run_cons

/-- info: 'Ethos.Verification.ChannelNegative.chain_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain_run

/-- info: 'Ethos.Verification.ChannelNegative.lift_base_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_base_forward

/-- info: 'Ethos.Verification.ChannelNegative.lower_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_wins

/-- info: 'Ethos.Verification.ChannelNegative.lift_base_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_base_wins

/-- info: 'Ethos.Verification.ChannelNegative.idle_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idle_region

/-- info: 'Ethos.Verification.ChannelNegative.rank_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_stop

/-- info: 'Ethos.Verification.ChannelNegative.rank_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_goal

/-- info: 'Ethos.Verification.ChannelNegative.rank_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_act

/-- info: 'Ethos.Verification.ChannelNegative.report_in_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms report_in_small

/-- info: 'Ethos.Verification.ChannelNegative.rank_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_invariant

/-- info: 'Ethos.Verification.ChannelNegative.rank_policy_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_policy_sound

/-- info: 'Ethos.Verification.ChannelNegative.rank_channel_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_channel_wins

/-- info: 'Ethos.Verification.ChannelNegative.claim_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms claim_refuted

/-- info: 'Ethos.Verification.ChannelNegative.exec_transfer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms exec_transfer

/-- info: 'Ethos.Verification.ChannelNegative.channel_trap_refuting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms channel_trap_refuting

/-- info: 'Ethos.Verification.ChannelNegative.plant_belief_contains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms plant_belief_contains

/-- info: 'Ethos.Verification.ChannelNegative.filter_family_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms filter_family_contains

/-- info: 'Ethos.Verification.ChannelNegative.belief_ext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms belief_ext

/-- info: 'Ethos.Verification.ChannelNegative.family_ext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms family_ext

/-- info: 'Ethos.Verification.ChannelNegative.known_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms known_filter

/-- info: 'Ethos.Verification.ChannelNegative.full_start_sampled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms full_start_sampled

/-- info: 'Ethos.Verification.ChannelNegative.full_start_channel_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms full_start_channel_negative

/-- info: 'Ethos.Verification.ChannelNegative.legal_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms legal_shape

/-- info: 'Ethos.Verification.ChannelNegative.command_stopper_legal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms command_stopper_legal

/-- info: 'Ethos.Verification.ChannelNegative.report_stopper_legal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms report_stopper_legal

/-- info: 'Ethos.Verification.ChannelNegative.command_stop_lowered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms command_stop_lowered

/-- info: 'Ethos.Verification.ChannelNegative.report_stop_lowered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms report_stop_lowered

/-- info: 'Ethos.Verification.ChannelNegative.report_stopper_trapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report_stopper_trapped

end Ethos.Verification.ChannelNegative
