import Cadence.FixedSchedule.Compose
import Cadence.Timed
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-! # FixedSchedule.Schedule — the gate's timing model, and its four timed claims stated

[FixedSchedule.md](../../docs/FixedSchedule.md) §6, stage O2. This file
states the **timing model** under which the gate
([FixedSchedule.lean](../FixedSchedule.lean), the orchestrator of Cadence on
a fixed schedule) is to satisfy the timed fields of the orchestrator
contract, Module 2 (`mod:orchestrator_2`) — every premise a named `Prop` —
and the **four targets** as `Prop`-valued definitions, apart from any proof.
[Conductor/Schedule.lean](../Conductor/Schedule.lean) is the template, kept
for its reason: the premises are fixed, type-checked and citable on their
own, so none can become a hypothesis because a proof needs it.

`grep -nE '^(def|structure|abbrev|noncomputable def) ' Cadence/FixedSchedule/Schedule.lean`
prints the whole list. [Premises.md](../../docs/Premises.md) §10 is the
ledger: each premise, its role, the claim that uses it, and the witness.

## What is assumed of the instance

* **Slots are numbers** (`natSlotOrder`): `slot := ℕ`, where `s : ℕ` is the
  paper's slot `s + 1`.
* **The gate is `B` slots wide** (`GateWidth`): the model's gate relation
  `behind s' s` is `s' + B ≤ s`, the reading its declaration names
  ([FixedSchedule.md](../../docs/FixedSchedule.md) §2.1). The claims that
  induct on the slot number take `1 ≤ B`, the rule's range of its one
  parameter.
* **The starting times** do not decrease with the slot number
  (`StartsMonotone`); for Recovery they are `τ ≥ 0` apart from slot 1's
  (`StartTimes`), as in Appendix A.1 (`subsection:mcp-preliminaries`).
* **The run does not begin after slot 1 starts** (`GenesisBeforeStart`):
  the configured genesis time is at most slot 1's starting time.
* **Time** is linearly ordered with an ordered addition
  (`IsOrderedAddMonoid`), the time theory the Conductor's claims use.
* **The constants** `d`, `Δ` and `Λ` are parameters of the claims. The
  claims take `0 ≤ d`, `0 ≤ Δ + Λ` where the completion bound is compared
  with a starting time, and for Recovery the one parameter assumption
  `Δ + Λ ≤ B • τ` ([FixedSchedule.md](../../docs/FixedSchedule.md) §3).

## What is assumed of a run

* **(P-open)** (`OpenPunctual`): opening is punctual. Once a correct
  validator has opened every smaller slot and completed every slot behind
  `s`, at clock `c`, it opens `s` by `max(c, start(s))`: the rule's "at the
  first time at which all three hold"
  ([FixedSchedule.md](../../docs/FixedSchedule.md) §2.1). The model lets an
  enabled opening wait ("Timing relaxation" in
  [FixedSchedule.lean](../FixedSchedule.lean)); this premise removes that
  freedom from the timed claims.
* **One clock** (`ClockAgrees`): the run's clock is the model's `now`.

`Sync` is the two together, and `Admissible` is the contract's reading of
it. The gate has no message and no sub-protocol, so nothing is assumed of a
network: the only cross-validator channel is the caller.

## What is assumed of the caller

Totality and Recovery do not hold of the gate alone: under a caller that
never completes a slot, a validator opens the first `B` slots and no other.
Two rely conditions, each over the contract's own observables:

* **(R-tot)** `OrchestratorSafety.CallerTotality`
  ([Interfaces.lean](../Interfaces.lean)): for every slot whose openings are
  synchronized within `d`, the completions are synchronized within `d` too.
* **(R-fin)** `OrchestratorSafety.CallerFinalization`, stated in this file:
  for every slot `s` whose openings are synchronized within `d`, a correct
  validator that has opened `s` at clock `c` has completed it by
  `max(c, T_s + Λ)`, where `T_s = max(GST, start(s) + Δ)`. Within the
  fixed-schedule protocol this is the caller finalizing every slot by
  `T_s + Λ` whether or not it is opened
  ([FixedSchedule.md](../../docs/FixedSchedule.md) §4.3), and completing a
  slot once it is opened and finalized (§2.5).

The contract's (R-term), `CallerTermination`, is a premise of no claim
here. It bounds a completion from the time by which every correct validator
has opened the slot. The constant recovery time comes from the caller
finalizing an overdue slot before it is opened, which (R-fin) says: a slot
opened after `T_s + Λ` is completed at its opening.

## What this file does not do

Prove anything about the protocol. Its two theorems are about its own
definitions: (R-fin) written with `max` (`callerFinalization_iff`), and the
τ-spaced starting times being monotone (`StartTimes.monotone`). The proofs
are [Boundedness.lean](Boundedness.lean) and
[Induction.lean](Induction.lean); the run that meets every premise is
[EagerRun.lean](EagerRun.lean). -/

open Cadence
open scoped Cadence.Timed

/-! ## (R-fin), the caller's rely for completions

Stated over an arbitrary instance of the orchestrator contract's fragment,
beside (R-tot) and (R-term) of [Interfaces.lean](../Interfaces.lean), in
their vocabulary: the contract's time is a bare total order, so "the later
of two times" is written as the least time at or after both, as
`TimedRun.byGstBound` writes it. -/

namespace OrchestratorSafety

section
variable {time : Type} [TotalOrder time]

/-- `u` is the later of `a` and `b`: the least time at or after both. It is
`max a b` where the time has one (`isLater_iff`). -/
def IsLater (a b u : time) : Prop :=
  TotalOrder.le a u ∧ TotalOrder.le b u ∧
    ∀ u', TotalOrder.le a u' → TotalOrder.le b u' → TotalOrder.le u u'

end

section
variable {validator slot state time : Type} {ord : TotalOrder slot} [tord : TotalOrder time]
  [Add time] {byz : validator → Prop}

/-- **(R-fin), the caller's finalization on the schedule, at tolerance `d`
and constants `Δ` and `Λ`**: for every slot `s` whose openings are
synchronized within `d`, a correct validator that has opened `s`, at index
`n`, has completed `s` by `max(clk n, T_s + Λ)`, where
`T_s = max(GST, start_time s + Δ)`.

`start_time s + Δ` is the slot's deadline and `T_s` the time from which the
network is synchronous for it. The caller finalizes the slot by `T_s + Λ`
whether or not the validator has opened it, and passes the finalization on
once the slot is opened; so the completion is at the later of the two.
Within Cadence on a fixed schedule, `Λ = 2Δ + d_tot + ℓ`
([FixedSchedule.md](../../docs/FixedSchedule.md) §3, §4.3); the orchestrator
needs only that it is one constant for every slot. -/
def CallerFinalization (S : @OrchestratorSafety validator slot state time ord tord byz)
    (r : TimedRun state time S.init S.trans) (d Δ Λ : time) : Prop :=
  ∀ s, S.OpeningsSyncWithin r s d →
    ∀ n i, ¬ byz i → S.opened (r.at' n) i s →
      ∃ T u, IsLater r.gst (S.start_time s + Δ) T ∧ IsLater (r.clk n) (T + Λ) u ∧
        r.byTime u (fun st => S.completed st i s)

end

section
variable {time : Type} [LinearOrder time]

/-- Over a linear order, the later of two times is their `max`. -/
theorem isLater_iff {a b u : time} : IsLater a b u ↔ u = max a b :=
  gstLub_iff

end

section
variable {validator slot state time : Type} {ord : TotalOrder slot} [LinearOrder time]
  [Add time] {byz : validator → Prop}

/-- **(R-fin) with `max`**: over a linearly ordered time, a correct
validator that has opened `s` at index `n` has completed it by
`max (clk n) (max GST (start_time s + Δ) + Λ)`. -/
theorem callerFinalization_iff (S : OrchestratorSafety validator slot state time byz)
    (r : TimedRun state time S.init S.trans) (d Δ Λ : time) :
    S.CallerFinalization r d Δ Λ ↔
      ∀ s, S.OpeningsSyncWithin r s d →
        ∀ n i, ¬ byz i → S.opened (r.at' n) i s →
          r.byTime (max (r.clk n) (max r.gst (S.start_time s + Δ) + Λ))
            (fun st => S.completed st i s) := by
  constructor
  · intro h s hs n i hi hop
    obtain ⟨T, u, hT, hu, hb⟩ := h s hs n i hi hop
    rw [isLater_iff.1 hT] at hu
    rwa [isLater_iff.1 hu] at hb
  · intro h s hs n i hi hop
    exact ⟨_, _, isLater_iff.2 rfl, isLater_iff.2 rfl, h s hs n i hi hop⟩

end

end OrchestratorSafety

namespace FixedSchedule

/-! ## Slots are numbers -/

/-- **Slots are numbers**, `ℕ` with its order: `s : ℕ` is the paper's slot
`s + 1` (Appendix A.1 (`subsection:mcp-preliminaries`) numbers slots from
1), so the model's least slot is the paper's slot 1 and "the slot `B`
below" is `- B`. The order is `(· ≤ ·)`, as for the Conductor's numbered
slots and for Veil's own `total_order_nat`. -/
@[implicit_reducible]
def natSlotOrder : TotalOrder ℕ := Cadence.totalOrderOfLinearOrder ℕ

attribute [local instance] natSlotOrder

/-! ## The configuration -/

section Configuration

variable {time node : Type}

/-- **The gate is `B` slots wide**: the model's gate relation `behind s' s`
is `s' + B ≤ s`, so a validator opens `s` only once it has completed every
slot up to `s − B` ([FixedSchedule.md](../../docs/FixedSchedule.md) §2.1).
The model itself assumes nothing about the relation; this fixes it to the
reading its declaration names. -/
def GateWidth (B : ℕ) (th : FixedSchedule.Theory ℕ time node) : Prop :=
  ∀ s' s, th.behind s' s = true ↔ s' + B ≤ s

/-- **The slots' starting times are `τ` apart from slot 1's**: the model's
`start_time s` is `start₀ + s • τ` (Appendix A.1
(`subsection:mcp-preliminaries`)). -/
def StartTimes [AddMonoid time] (start₀ τ : time) (th : FixedSchedule.Theory ℕ time node) : Prop :=
  ∀ s, th.start_time s = start₀ + s • τ

/-- **The starting times do not decrease with the slot number.** Weaker
than `StartTimes`, which gives it when `0 ≤ τ` (`StartTimes.monotone`). -/
def StartsMonotone [LE time] (th : FixedSchedule.Theory ℕ time node) : Prop :=
  ∀ s s', s ≤ s' → th.start_time s ≤ th.start_time s'

/-- **The run does not begin after slot 1 starts**: the configured genesis
time, which the clock reads initially, is at most slot 1's starting time
(the paper's run begins at time `0`, slot 1's starting time, Appendix A.1
(`subsection:mcp-preliminaries`)). A run that began later would begin with
a backlog of overdue slots that no premise about `GST` accounts for. -/
def GenesisBeforeStart [LE time] (th : FixedSchedule.Theory ℕ time node) : Prop :=
  th.genesis_time ≤ th.start_time 0

/-- **The starting times are unbounded**: whatever the time, some slot has
not started before it. The paper's slots are infinitely many and τ-spaced
on the real line (Appendix A.1 (`subsection:mcp-preliminaries`)). No claim
takes it; it makes the clock of the run that opens every slot at its
starting time unbounded ([EagerRun.lean](EagerRun.lean)). -/
def StartsUnbounded [LE time] (th : FixedSchedule.Theory ℕ time node) : Prop :=
  ∀ t, ∃ s, t ≤ th.start_time s

/-- τ-spaced starting times with `0 ≤ τ` do not decrease. -/
theorem StartTimes.monotone [LinearOrder time] [AddCommMonoid time] [IsOrderedAddMonoid time]
    {start₀ τ : time} {th : FixedSchedule.Theory ℕ time node}
    (h : StartTimes start₀ τ th) (hτ : 0 ≤ τ) : StartsMonotone th := by
  intro s s' hle
  rw [h s, h s']
  exact add_le_add_right (nsmul_le_nsmul_left hτ hle) _

end Configuration

/-! ## Timed runs of the gate -/

section Runs

open Classical

variable {node : Type} [Inhabited node] [fm : FaultModel node]
  {time : Type} [LinearOrder time] [Inhabited time]

/-- A state of the gate model with numbered slots. -/
abbrev GState (time node : Type) :=
  FixedSchedule.State (FixedSchedule.FieldAbstractType ℕ time node)

/-- A label of the gate model with numbered slots. -/
abbrev GLabel (time node : Type) :=
  FixedSchedule.Label ℕ time node

/-- A labelled **timed** run of the gate model with numbered slots: the
object every premise below is about. The clock is the run's
([Timed.lean](../Timed.lean)). -/
abbrev TGateRun (th : FixedSchedule.Theory ℕ time node) :=
  TLRun (FixedSchedule.relationalTransitionSystem ℕ time node) th time

/-- The orchestrator contract's fragment at the gate with numbered slots
and a linearly ordered time: `FixedSchedule.orchestratorSafety th`
([Compose.lean](Compose.lean)), under this file's instances. -/
noncomputable abbrev gateSafety (th : FixedSchedule.Theory ℕ time node) :
    OrchestratorSafety node ℕ (GState time node) time fm.byz :=
  orchestratorSafety th

variable {th : FixedSchedule.Theory ℕ time node}

/-- The run as a run of the orchestrator contract at the gate's fragment
(`gateSafety th`): its states and clock, the labels forgotten. The caller's
conditions and the claims' conclusions are read on it in the contract's own
vocabulary. -/
noncomputable def contractRun (r : TGateRun th) :
    TimedRun (GState time node) time (gateSafety th).init (gateSafety th).trans :=
  r.toTimedRun _ _ ⟨r.holds, r.starts⟩ (fun n => ⟨r.lbl n, r.steps n⟩)

/-! ### The premises -/

/-- **The local conditions of the rule for opening `s`** at validator `i`
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.1, its second and third
condition): `i` has opened every smaller slot, and it has completed every
slot behind `s`. Both read `i`'s own state only. The rule's first
condition, that `s` has started, is the clock's. -/
def GateOpen (th : FixedSchedule.Theory ℕ time node) (st : GState time node) (i : node) (s : ℕ) :
    Prop :=
  (∀ s', s' < s → Opened st i s') ∧ ∀ s', th.behind s' s = true → Completed st i s'

/-- **(P-open)** — opening is punctual
([Premises.md](../../docs/Premises.md) §10.3).

A correct validator "opens slot `s` at the first time at which all three
hold" ([FixedSchedule.md](../../docs/FixedSchedule.md) §2.1): if its local
conditions for `s` hold at index `N`, it has opened `s` by
`max(clk N, start s)`. A local step on synchronized clocks, taking no time,
so the clause holds before GST too. Its other half, not early, is the
model's guard and needs no premise (`[opened_after_start]`). The model lets
an enabled opening wait ("Timing relaxation" in
[FixedSchedule.lean](../FixedSchedule.lean)); this premise is what removes
that freedom from the timed claims. -/
def OpenPunctual (r : TGateRun th) : Prop :=
  ∀ N i s, ¬ fm.byz i → GateOpen th (r.at' N) i s →
    ∃ n, N ≤ n ∧ r.clk n ≤ max (r.clk N) (th.start_time s) ∧ Opened (r.at' n) i s

/-- **One clock** — the run's clock is the gate's `now`
([Premises.md](../../docs/Premises.md) §10.3).
`OrchestratorTemporal.clock_agrees` asks it of every admissible run; time
advances exactly at the model's `tick` steps. -/
def ClockAgrees (r : TGateRun th) : Prop :=
  ∀ n, r.clk n = Clock (r.at' n)

/-- **The whole of what is assumed of a run**: the punctual openings and
one clock. -/
def Sync (r : TGateRun th) : Prop :=
  OpenPunctual r ∧ ClockAgrees r

/-- **`OrchestratorTemporal.Admissible`**, as the gate defines it: the run
is the contract's reading (`contractRun`) of a labelled timed run of the
gate model that satisfies the claims' run premises, `Sync`. The labels are
the witness of how the run was scheduled, which a `TimedRun` does not
carry. -/
def Admissible (th : FixedSchedule.Theory ℕ time node)
    (r : TimedRun (GState time node) time (gateSafety th).init (gateSafety th).trans) : Prop :=
  ∃ r' : TGateRun th, contractRun r' = r ∧ Sync r'

end Runs

/-! ## The targets, stated

Four `Prop`-valued definitions, asserted nowhere. Each conclusion is read at
the gate's fragment (`gateSafety th`) in the contract's vocabulary:
Boundedness is `OrchestratorTemporal.boundedness` at `bound := B`, Totality
is `OrchestratorWithTotality.totality` at `d`, and Recovery's conclusion is
`OrchestratorTemporal.recovery`'s at `recovery_time := Λ`. Completion on the
schedule has no field in the contract. -/

section Claims

open Classical

variable {node : Type} [Inhabited node] [fm : FaultModel node]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time]

/-- **`B`-Boundedness, the target**
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.2; the paper's
counterpart is Lemma 14 (`lem:boundedness`)). With a gate `B` slots wide:
at every reachable state, an opened, uncompleted slot of a correct
validator has fewer than `B` opened slots above it. A state property: it
holds of the gate alone, with no run premise and no caller condition.
Proven in [Boundedness.lean](Boundedness.lean)
(`FixedSchedule.boundedness`). -/
def BoundednessClaim (B : ℕ) (th : FixedSchedule.Theory ℕ time node) : Prop :=
  GateWidth B th →
  ∀ st, (gateSafety th).reachable st → ∀ i s, ¬ fm.byz i →
    Opened st i s → ¬ Completed st i s →
    ¬ ∃ g : Fin B → ℕ, Function.Injective g ∧ ∀ k, Opened st i (g k) ∧ s ≤ g k ∧ s ≠ g k

/-- **`d`-synchronized openings, the target**
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.3, "Openings are
synchronized"; the paper's counterpart is Lemma 15
(`lemma:conductor-totality`)). Over an ordered time, with a gate `B ≥ 1`
slots wide and `0 ≤ d`, in a run with punctual openings and one clock, if
the caller's completions are total ((R-tot) at `d`): for every slot, once a
correct validator has opened it at clock `c`, every correct validator opens
it by `max(c, GST) + d`. Proven in [Induction.lean](Induction.lean)
(`FixedSchedule.totality`), by induction on the slot number. -/
def TotalityClaim [IsOrderedAddMonoid time] (B : ℕ) (d : time)
    (th : FixedSchedule.Theory ℕ time node) : Prop :=
  GateWidth B th → 1 ≤ B → 0 ≤ d →
  ∀ r : TGateRun th, Sync r →
    (gateSafety th).CallerTotality (contractRun r) d →
    ∀ s, (gateSafety th).OpeningsSyncWithin (contractRun r) s d

/-- **Completion on the schedule, the target**
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.4, first paragraph).
Over an ordered time, with a gate `B ≥ 1` slots wide, starting times that
do not decrease, a run that does not begin after slot 1 starts, `0 ≤ d` and
`0 ≤ Δ + Λ`, in a run with punctual openings and one clock, if the caller's
completions are total ((R-tot) at `d`) and on the schedule ((R-fin) at `d`,
`Δ` and `Λ`): every correct validator has opened and completed every slot
`s` by `T_s + Λ`, with `T_s = max(GST, start(s) + Δ)`. The parameter
assumption `Δ + Λ ≤ B • τ` is not a premise. Proven in
[Induction.lean](Induction.lean) (`FixedSchedule.completion`). -/
def CompletionClaim [IsOrderedAddMonoid time] (B : ℕ) (d Δ Λ : time)
    (th : FixedSchedule.Theory ℕ time node) : Prop :=
  GateWidth B th → 1 ≤ B → 0 ≤ d → 0 ≤ Δ + Λ → StartsMonotone th → GenesisBeforeStart th →
  ∀ r : TGateRun th, Sync r →
    (gateSafety th).CallerTotality (contractRun r) d →
    (gateSafety th).CallerFinalization (contractRun r) d Δ Λ →
    ∀ s i, ¬ fm.byz i →
      (contractRun r).byTime (max r.gst (th.start_time s + Δ) + Λ)
        (fun st => Opened st i s ∧ Completed st i s)

/-- **`Λ`-Recovery, the target**
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.4, "Recovery"; the
paper's counterpart is Lemma 16 (`lemma:conductor-recovery`)). Over an
ordered time, with a gate `B ≥ 1` slots wide, starting times `τ ≥ 0` apart,
a run that does not begin after slot 1 starts, `0 ≤ d`, and the one
parameter assumption `Δ + Λ ≤ B • τ`, in a run with punctual openings and
one clock, if the caller's completions are total ((R-tot) at `d`) and on
the schedule ((R-fin) at `d`, `Δ` and `Λ`): every slot whose starting time
is at least `GST + Λ` is opened by every correct validator by its starting
time — with Integrity's timing half, exactly then. Proven in
[Induction.lean](Induction.lean) (`FixedSchedule.recovery`). -/
def RecoveryClaim [IsOrderedAddMonoid time] (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node) : Prop :=
  GateWidth B th → 1 ≤ B → 0 ≤ d → 0 ≤ τ → StartTimes start₀ τ th → GenesisBeforeStart th →
  Δ + Λ ≤ B • τ →
  ∀ r : TGateRun th, Sync r →
    (gateSafety th).CallerTotality (contractRun r) d →
    (gateSafety th).CallerFinalization (contractRun r) d Δ Λ →
    ∀ s, r.gst + Λ ≤ th.start_time s →
      ∀ i, ¬ fm.byz i → (contractRun r).byTime (th.start_time s) (fun st => Opened st i s)

end Claims

end FixedSchedule

/-! ## The pinned trust base

The targets are definitions, so nothing here asserts a bound. -/

/-- info: 'OrchestratorSafety.callerFinalization_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OrchestratorSafety.callerFinalization_iff

/--
info: 'FixedSchedule.StartTimes.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.StartTimes.monotone
