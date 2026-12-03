import Cadence.FixedSchedule.EagerRun
import Cadence.FixedSchedule.Boundedness

/-! # FixedSchedule.Temporal — the `OrchestratorTemporal` instance, and the full `Orchestrator`

[FixedSchedule.md](../../docs/FixedSchedule.md) §6, stage X1. The temporal
level of Module 2 (`mod:orchestrator_2`), instantiated over the fragment the
gate proves, `gateSafety th` ([Schedule.lean](Schedule.lean), which is
`orchestratorSafety th` of [Compose.lean](Compose.lean) at numbered slots),
and joined with the fragment into the full contract.

Each class field and what proves it:

* **`Admissible`** is `FixedSchedule.Admissible`: the run is the contract's
  reading (`contractRun`) of a labelled timed run of the gate that satisfies
  `Sync`, the claims' run premises by their own names: punctual openings and
  one clock ([Schedule.lean](Schedule.lean)). The labels are the witness of
  how the run was scheduled, which a `TimedRun` does not carry;
* **`admissible_exists`** is the eager run (`FixedSchedule.admissible_exists`,
  [EagerRun.lean](EagerRun.lean)): every correct validator opens each slot at
  its starting time and completes it at once;
* **`clock_agrees`** is `ClockAgrees`, a conjunct of `Sync`
  (`FixedSchedule.clock_agrees`);
* **`caller_d_tot`**, **`caller_Δ`** and **`caller_Λ`** are the constants
  `d`, `Δ` and `Λ` the claims assume (R-tot) and (R-fin) at; within Cadence
  on a fixed schedule they are Chorus's `d_tot`, the network delay bound and
  `Λ = 2Δ + d_tot + ℓ` ([FixedSchedule.md](../../docs/FixedSchedule.md) §3);
* **`totality`** follows from `FixedSchedule.totality_eventual`
  ([Induction.lean](Induction.lean)): an opening reaches every correct
  validator by `max(t, GST) + d`, so in particular eventually;
* **`bound`** is the gate's width `B` and **`boundedness`** is
  `FixedSchedule.boundedness` ([Boundedness.lean](Boundedness.lean));
* **`recovery_time`** is `Λ` and **`recovery`** is `FixedSchedule.recovery`
  ([Induction.lean](Induction.lean));
* **`OrchestratorWithTotality`**: `d_tot` is `d`, and `totality` is
  `FixedSchedule.totality`.

`gateFull` joins the fragment and the temporal level through
[Compose.lean](Compose.lean)'s `orchestrator_of_temporal`, and
`gateFull_toSafety` checks by `rfl` that the join hands back exactly
`gateSafety th`.

What does not fit a field stays a theorem of its own: completion of every
slot by `T_s + Λ` (`FixedSchedule.completion`) and the opening bound for
every slot (`FixedSchedule.opened_by`) are stronger than `recovery`, and the
contract has no field for either.

## What the instance is proven from

Nothing is assumed of the protocol. The hypotheses are the claims'
configuration premises, each by its name in [Schedule.lean](Schedule.lean),
the constants' signs, the parameter assumption, and the time theory:

* **numbered slots** (`natSlotOrder`);
* **the configuration**: the gate is `B ≥ 1` slots wide (`GateWidth`),
  starting times `τ ≥ 0` apart (`StartTimes`), the run not beginning after
  slot 1 starts (`GenesisBeforeStart`), and unbounded starting times
  (`StartsUnbounded`), which only `admissible_exists` uses;
* **the constants**: `0 ≤ d`, and the one parameter assumption
  `Δ + Λ ≤ B • τ` ([FixedSchedule.md](../../docs/FixedSchedule.md) §3);
* finitely many validators, and a linearly ordered time with an ordered
  addition.

`StartsUnbounded` holds outright over an Archimedean time once `τ > 0` and
slot 1 starts at or after `0` (`FixedSchedule.startsUnbounded_of_startTimes`);
`gateFullArch` is the full contract with it discharged. -/

namespace FixedSchedule

open Cadence
open Classical
open scoped Cadence.Timed

attribute [local instance] natSlotOrder

section Instance

variable {node : Type} [Inhabited node] [fm : FaultModel node] [Fintype node]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time] [IsOrderedAddMonoid time]

/-- **`FixedSchedule ⊨ OrchestratorTemporal`**, at numbered slots. Every
field is proven, none is weakened:

* `Admissible` is `FixedSchedule.Admissible`, the claims' run premises by
  name;
* `admissible_exists` from the eager run;
* `clock_agrees` from `ClockAgrees`;
* `caller_d_tot`, `caller_Δ` and `caller_Λ` are `d`, `Δ` and `Λ`;
* `totality` from `FixedSchedule.totality_eventual`;
* `bound` is `B` and `boundedness` is `FixedSchedule.boundedness`;
* `recovery_time` is `Λ` and `recovery` is `FixedSchedule.recovery`.

Proven from the configuration premises, each by its name: the gate's width
(`hB`, `hB1`), τ-spaced starting times (`hτ`, `hstart`), the run not
beginning after slot 1 starts (`hgen`), unbounded starting times (`hunb`),
`0 ≤ d` (`hd`), and the parameter assumption (`hparam`). -/
@[implicit_reducible]
noncomputable def gateTemporal (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    OrchestratorTemporal node ℕ (GState time node) time fm.byz (S := gateSafety th) :=
  OrchestratorTemporal.mk (S := gateSafety th)
    (Admissible := Admissible th)
    (admissible_exists := admissible_exists hB hB1 (hstart.monotone hτ) hgen hunb)
    (clock_agrees := clock_agrees)
    (caller_d_tot := d)
    (caller_Δ := Δ)
    (caller_Λ := Λ)
    (totality := fun r hadm hcall i j s hi hj => by
      obtain ⟨r', rfl, hsync⟩ := hadm
      exact totality_eventual B d th hB hB1 hd r' hsync hcall i j s hi hj)
    (bound := B)
    (boundedness := boundedness B th hB)
    (recovery_time := Λ)
    (recovery := fun r hadm hcall hfin s hs i hi => by
      obtain ⟨r', rfl, hsync⟩ := hadm
      exact recovery B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hparam
        r' hsync hcall hfin s hs i hi)

/-- **`FixedSchedule ⊨ OrchestratorWithTotality`**: the `d_tot` form of
Totality, over the same `Admissible`. `d_tot` is `d`, and `totality` is
`FixedSchedule.totality`: once a correct validator has opened a slot at
`t`, every correct validator opens it by `max(t, GST) + d`. -/
@[implicit_reducible]
noncomputable def gateWithTotality (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    OrchestratorWithTotality node ℕ (GState time node) time fm.byz
      (S := gateSafety th)
      (T := gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam) :=
  OrchestratorWithTotality.mk (S := gateSafety th)
    (T := gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam)
    (d_tot := d)
    (totality := fun r hadm hcall s => by
      obtain ⟨r', rfl, hsync⟩ := hadm
      exact totality B d th hB hB1 hd r' hsync hcall s)

/-- **`FixedSchedule ⊨ Orchestrator`**: the full contract, the proven
fragment and the proven temporal level joined by
`orchestrator_of_temporal`. -/
@[implicit_reducible]
noncomputable def gateFull (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    Orchestrator node ℕ (GState time node) time fm.byz :=
  orchestrator_of_temporal
    (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam)

/-- The join hands back exactly the proven fragment. -/
theorem gateFull_toSafety (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateFull B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam).toOrchestratorSafety =
      gateSafety th := rfl

/-- **`𝓑`, pinned**: the boundedness bound is the gate's width `B`
([FixedSchedule.md](../../docs/FixedSchedule.md) §3). -/
theorem gateTemporal_bound (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam).bound = B :=
  rfl

/-- **`𝓡`, pinned**: the recovery time is `Λ`
([FixedSchedule.md](../../docs/FixedSchedule.md) §3). -/
theorem gateTemporal_recovery_time (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam).recovery_time = Λ :=
  rfl

/-- **The caller's constants, pinned**: (R-tot) is assumed at `d`, and
(R-fin) at `d`, `Δ` and `Λ`. -/
theorem gateTemporal_caller (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam).caller_d_tot = d ∧
      (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam).caller_Δ = Δ ∧
      (gateTemporal B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam).caller_Λ = Λ :=
  ⟨rfl, rfl, rfl⟩

/-- **`d_tot`, pinned**: the orchestrator's totality latency is `d`, the
tolerance (R-tot) grants. -/
theorem gateWithTotality_d_tot (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hτ : 0 ≤ τ)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) (hparam : Δ + Λ ≤ B • τ) :
    (gateWithTotality B d Δ Λ start₀ τ th hB hB1 hd hτ hstart hgen hunb hparam).d_tot = d :=
  rfl

end Instance

section Arch

variable {node : Type} [Inhabited node] [fm : FaultModel node] [Fintype node]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time] [IsOrderedAddMonoid time]
  [Archimedean time]

/-- **`FixedSchedule ⊨ Orchestrator` over an Archimedean time**: the full
contract with `StartsUnbounded` discharged
(`FixedSchedule.startsUnbounded_of_startTimes`), for starting times `τ > 0`
apart with slot 1 starting at or after `0`. What stays with the caller: the
gate's width, the τ-spaced starting times, the run not beginning after slot
1 starts, `0 ≤ d`, and the parameter assumption. -/
@[implicit_reducible]
noncomputable def gateFullArch (B : ℕ) (d Δ Λ start₀ τ : time)
    (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (hτ : 0 < τ) (h0 : 0 ≤ start₀)
    (hstart : StartTimes start₀ τ th) (hgen : GenesisBeforeStart th)
    (hparam : Δ + Λ ≤ B • τ) :
    Orchestrator node ℕ (GState time node) time fm.byz :=
  gateFull B d Δ Λ start₀ τ th hB hB1 hd hτ.le hstart hgen
    (startsUnbounded_of_startTimes hstart hτ h0) hparam

end Arch

end FixedSchedule

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. Every hypothesis of
the instances enters as an argument, never as an axiom. -/

/--
info: 'FixedSchedule.gateTemporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateTemporal

/--
info: 'FixedSchedule.gateWithTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateWithTotality

/--
info: 'FixedSchedule.gateFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateFull

/--
info: 'FixedSchedule.gateFull_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateFull_toSafety

/--
info: 'FixedSchedule.gateTemporal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateTemporal_bound

/--
info: 'FixedSchedule.gateTemporal_recovery_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateTemporal_recovery_time

/--
info: 'FixedSchedule.gateTemporal_caller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateTemporal_caller

/--
info: 'FixedSchedule.gateWithTotality_d_tot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateWithTotality_d_tot

/--
info: 'FixedSchedule.gateFullArch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateFullArch
