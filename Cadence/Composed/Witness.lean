import Cadence.Composed.Witness.Glue
import Cadence.Composed.Witness.Orch
import Cadence.Composed.Witness.Slots
import Cadence.Composed.Concurrency
import Cadence.Composed.Liveness

/-! # Composed.Witness — the composed claims' premises are jointly satisfiable

[FixedSchedule.md](../../docs/FixedSchedule.md) §6, stage X3. A conditional
theorem whose premises can never hold together proves nothing, and the
per-module witnesses do not certify the composition
([CompositionContracts.md](../../docs/CompositionContracts.md) §7,
"Vacuity does not compose"). This file exhibits **one model of the whole
composed system on a fixed schedule** — an instance, a schedule, the gate
and a run — that satisfies every premise of the five composed claims at
once ([Premises.md](../../docs/Premises.md) §0):

* `corollary4_premises_satisfiable` — Corollary 4
  (`cor:chorus-correctness-within-cadence`);
* `boundedConcurrency_premises_satisfiable` — Lemma 5
  (`lemma:cadence-bounded-concurrency`) at `𝓑 = B`;
* `liveness_premises_satisfiable` — Liveness (Definition 2
  (`def:liveness`)) by `T_s + Λ`;
* `recovery_premises_satisfiable` — `Λ`-Recovery;
* `censorship_premises_satisfiable` — censorship resistance (Definition 3
  (`def:censorship-resistance`)) with `c = Λ`;

and, on the gate's part of the same run, `gate_premises_satisfiable` —
the premises of the gate's own timed claims, its caller's (R-tot) and (R-fin)
included.

Each proves the premises only, never a conclusion. The examples at the end
apply each proven claim to the model, at the claim's own instance regime:
the check that the premise set shown here is the one the claims take.
`recovery_applies` shows that the antecedent of Recovery and censorship
resistance holds of every slot from `32` on, so neither is vacuous here.

## The model

Built in [Witness/](Witness/): [Run.lean](Witness/Run.lean) (instance,
schedule, closed-form states and labels), [Steps.lean](Witness/Steps.lean)
(every step a transition), [Glue.lean](Witness/Glue.lean),
[Orch.lean](Witness/Orch.lean) and [Slots.lean](Witness/Slots.lean) (the
three parts of `SysSync`, and (P-incl)), over the generic lemmas of
[Periodic.lean](Witness/Periodic.lean) and [Actions.lean](Witness/Actions.lean)
and one slot's trajectory, [Slot.lean](Witness/Slot.lean).

* **Instance.** Four validators, validator 3 Byzantine and silent; validator
  0 proposes in every slot and leads every MVBA view; roots are `Unit`,
  every root well-encoded; slots, views and time are `ℕ`.
* **Schedule.** `Δ = τ = 1`, `δ = 0`, the Chorus witness's MVBA schedule
  (`ℓ_MVBA = 24`), so `Λ = 32`; the gate `B = 33` slots wide, the least
  width the parameter assumption `Δ + Λ ≤ B • τ` allows; slot `s` starts at
  time `s`, its deadline `s + 1`; the run begins at time `0`.
* **The run.** Every clock `t` is a block of 50 steps. Each correct
  validator opens slot `t` at the gate, participates in it, and validator 0
  proposes, sending everyone its chunk; the correct validators record it.
  At `t + 1`, the slot's deadline, it goes through the fast path, each
  correct validator finalizes it, completes it at the gate, abandons it,
  appends its vector, and receives the correct validators' votes; at
  `t + 2` and `t + 3` its arm markers fire on a quiet instance. GST is 0.
  Every handler fires in the clock its gate opens in, so every row holds
  with nothing pending when the clock moves; every slot is opened before
  its deadline, so no correct validator declines one. -/

namespace Composed.Witness

open Cadence Chorus
open scoped Cadence.Timed
open Classical

attribute [local instance] Chorus.Witness.nsetC Chorus.Witness.cntC natViewOrder FM OSI SCI

/-! ## The configuration premises, at the model -/

/-- The gate is `B = 33` slots wide. -/
theorem gateWidth : FixedSchedule.GateWidth sch.B thO := fun s' s => by
  show decide (s' + 33 ≤ s) = true ↔ s' + 33 ≤ s
  exact decide_eq_true_iff

/-- The starting times are `τ = 1` apart, from `0`. -/
theorem startTimes : FixedSchedule.StartTimes sch.start₀ sch.τ thO := fun s => by
  show s = 0 + s • 1
  simp

/-- The run begins when slot 1 starts. -/
theorem genesisBeforeStart : FixedSchedule.GenesisBeforeStart thO := le_refl 0

/-- **The parameter assumption** holds with nothing to spare:
`Δ + Λ = 1 + 32 = B • τ`. -/
theorem paramAssumption : ParamAssumption sch := by
  unfold ParamAssumption
  rw [Λ_eq]
  decide

theorem hprop : ∃ J, (fun j : Fin 4 => decide (j.val = 0)) J = true := ⟨0, rfl⟩

/-- (A-leader-rotation-k) at `k = 1`: validator 0 leads every view. -/
theorem hrot : Mvba.LeaderRotation (nset := byzNodeSetFin 4 1 rfl isByz Chorus.Witness.hbyz)
    natViewOrderEnum sch.mvba.k
    (Cadence.mvbaTheory (nodeset := ByzNSet 4) (fun v => decide (v = Chorus.Witness.vstar))
      (fun _ l => decide (l = 0))) :=
  Chorus.Witness.rotation

/-- **The timing model of the composed run**: the glue's rows, the gate's
on its part, Chorus's on every started slot's part. -/
theorem sysSync : SysSync 4 1 rfl isByz Chorus.Witness.hbyz sch run :=
  ⟨glueRows, orchAdmissible, slotAdmissible⟩

/-- **Recovery's antecedent holds from slot `32` on**: those slots start at
least `Λ = 32` after `GST = 0`. -/
theorem recovery_applies : ∀ s, 32 ≤ s → run.gst + sch.Λ ≤ thO.start_time s := by
  intro s hs
  rw [Λ_eq, run_gst]
  show 0 + 32 ≤ s
  omega

/-! ## The five composed claims -/

/-- **The premises of Corollary 4 (`cor:chorus-correctness-within-cadence`)
are jointly satisfiable** (`Corollary4Claim`, proven as `Composed.corollary4`).
Some configuration — Chorus's and the MVBA's at the system's types, a slot
proposer (`hprop`), (A-leader-rotation-k) (`hrot`), a schedule with the
gate's width and `δ = 0` — and some composed run meet all of them at once:
the gate `B` slots wide, τ-spaced starting times, and the whole timing
model `SysSync` — the glue's rows, the gate's `Sync` on its part ((P-open)
and one clock), and Chorus's `Admissible` on every started slot's part. -/
theorem corollary4_premises_satisfiable :
    ∃ (sch : GateSchedule ℕ ℕ natViewOrderEnum) (thO : FixedSchedule.Theory ℕ ℕ (Fin 4))
      (is_proposer : Fin 4 → Bool) (well_encoded : Unit → Bool) (mvba_init_state : MS)
      (mvalid : V → Bool) (mleader : ℕ → Fin 4 → Bool)
      (_ : ∃ J, is_proposer J = true)
      (_ : Mvba.LeaderRotation (nset := byzNodeSetFin 4 1 rfl isByz Chorus.Witness.hbyz)
        natViewOrderEnum sch.mvba.k (Cadence.mvbaTheory (nodeset := ByzNSet 4) mvalid mleader))
      (thG : GTheory Unit ℕ Ph PC ℕ 4)
      (r : TSysRun 4 1 rfl isByz Chorus.Witness.hbyz thO
        (Cadence.chorusTheory (slot := ℕ) (Phase := Ph) (PathChoice := PC) is_proposer well_encoded
          mvba_init_state)
        (Cadence.mvbaTheory (nodeset := ByzNSet 4) mvalid mleader) thG),
      FixedSchedule.GateWidth sch.B thO ∧ FixedSchedule.StartTimes sch.start₀ sch.τ thO ∧
        SysSync 4 1 rfl isByz Chorus.Witness.hbyz sch r :=
  ⟨sch, thO, _, _, mst 0, _, _, hprop, hrot, thG, run, gateWidth, startTimes, sysSync⟩

/-- **The premise of Lemma 5 (`lemma:cadence-bounded-concurrency`) is
satisfiable** (`BoundedConcurrencyClaim`, proven as
`Composed.boundedConcurrency`), together with the states the claim speaks
of: the gate `B` slots wide, and reachable states of the composed system —
every state of the run, in which every correct validator actively
participates in at most one slot at a time. -/
theorem boundedConcurrency_premises_satisfiable :
    ∃ (B : ℕ) (thO : FixedSchedule.Theory ℕ ℕ (Fin 4))
      (thS : ChorusTh Unit ℕ Ph PC 4) (thM : MvbaTh Unit ℕ 4) (thG : GTheory Unit ℕ Ph PC ℕ 4)
      (r : TSysRun 4 1 rfl isByz Chorus.Witness.hbyz thO thS thM thG),
      FixedSchedule.GateWidth B thO ∧
        ∀ n, (sysRTS 4 1 rfl isByz Chorus.Witness.hbyz thO thS thM).reachable thG (r.at' n) :=
  ⟨sch.B, thO, thS, thM, thG, run, gateWidth, run.reachable⟩

/-- **The premises of Liveness (Definition 2 (`def:liveness`)) are jointly
satisfiable** (`LivenessClaim`, proven as `Composed.liveness`): Corollary
4's, and the run not beginning after slot 1 starts. -/
theorem liveness_premises_satisfiable :
    ∃ (sch : GateSchedule ℕ ℕ natViewOrderEnum) (thO : FixedSchedule.Theory ℕ ℕ (Fin 4))
      (is_proposer : Fin 4 → Bool) (well_encoded : Unit → Bool) (mvba_init_state : MS)
      (mvalid : V → Bool) (mleader : ℕ → Fin 4 → Bool)
      (_ : ∃ J, is_proposer J = true)
      (_ : Mvba.LeaderRotation (nset := byzNodeSetFin 4 1 rfl isByz Chorus.Witness.hbyz)
        natViewOrderEnum sch.mvba.k (Cadence.mvbaTheory (nodeset := ByzNSet 4) mvalid mleader))
      (thG : GTheory Unit ℕ Ph PC ℕ 4)
      (r : TSysRun 4 1 rfl isByz Chorus.Witness.hbyz thO
        (Cadence.chorusTheory (slot := ℕ) (Phase := Ph) (PathChoice := PC) is_proposer well_encoded
          mvba_init_state)
        (Cadence.mvbaTheory (nodeset := ByzNSet 4) mvalid mleader) thG),
      FixedSchedule.GateWidth sch.B thO ∧ FixedSchedule.StartTimes sch.start₀ sch.τ thO ∧
        FixedSchedule.GenesisBeforeStart thO ∧
        SysSync 4 1 rfl isByz Chorus.Witness.hbyz sch r :=
  ⟨sch, thO, _, _, mst 0, _, _, hprop, hrot, thG, run, gateWidth, startTimes, genesisBeforeStart,
    sysSync⟩

/-- **The premises of `Λ`-Recovery are jointly satisfiable**
(`RecoveryClaim`, proven as `Composed.recovery`): Liveness's, and the one
parameter assumption `Δ + Λ ≤ B • τ`. -/
theorem recovery_premises_satisfiable :
    ∃ (sch : GateSchedule ℕ ℕ natViewOrderEnum) (thO : FixedSchedule.Theory ℕ ℕ (Fin 4))
      (is_proposer : Fin 4 → Bool) (well_encoded : Unit → Bool) (mvba_init_state : MS)
      (mvalid : V → Bool) (mleader : ℕ → Fin 4 → Bool)
      (_ : ∃ J, is_proposer J = true)
      (_ : Mvba.LeaderRotation (nset := byzNodeSetFin 4 1 rfl isByz Chorus.Witness.hbyz)
        natViewOrderEnum sch.mvba.k (Cadence.mvbaTheory (nodeset := ByzNSet 4) mvalid mleader))
      (thG : GTheory Unit ℕ Ph PC ℕ 4)
      (r : TSysRun 4 1 rfl isByz Chorus.Witness.hbyz thO
        (Cadence.chorusTheory (slot := ℕ) (Phase := Ph) (PathChoice := PC) is_proposer well_encoded
          mvba_init_state)
        (Cadence.mvbaTheory (nodeset := ByzNSet 4) mvalid mleader) thG),
      FixedSchedule.GateWidth sch.B thO ∧ FixedSchedule.StartTimes sch.start₀ sch.τ thO ∧
        FixedSchedule.GenesisBeforeStart thO ∧ ParamAssumption sch ∧
        SysSync 4 1 rfl isByz Chorus.Witness.hbyz sch r :=
  ⟨sch, thO, _, _, mst 0, _, _, hprop, hrot, thG, run, gateWidth, startTimes, genesisBeforeStart,
    paramAssumption, sysSync⟩

/-- **The premises of censorship resistance (Definition 3
(`def:censorship-resistance`)) are jointly satisfiable** (`CensorshipClaim`,
proven as `Composed.censorship`): Recovery's, a well-encoded root for a
correct proposer to propose, (P-incl) on every started slot's part, and the
glue's proposer assignment Chorus's. -/
theorem censorship_premises_satisfiable :
    ∃ (sch : GateSchedule ℕ ℕ natViewOrderEnum) (thO : FixedSchedule.Theory ℕ ℕ (Fin 4))
      (is_proposer : Fin 4 → Bool) (well_encoded : Unit → Bool) (mvba_init_state : MS)
      (mvalid : V → Bool) (mleader : ℕ → Fin 4 → Bool)
      (_ : ∃ J, is_proposer J = true)
      (_ : Mvba.LeaderRotation (nset := byzNodeSetFin 4 1 rfl isByz Chorus.Witness.hbyz)
        natViewOrderEnum sch.mvba.k (Cadence.mvbaTheory (nodeset := ByzNSet 4) mvalid mleader))
      (o : OrchSt ℕ 4) (sci : ℕ → SlotSt Unit ℕ Ph PC 4)
      (r : TSysRun 4 1 rfl isByz Chorus.Witness.hbyz thO
        (Cadence.chorusTheory (slot := ℕ) (Phase := Ph) (PathChoice := PC) is_proposer well_encoded
          mvba_init_state)
        (Cadence.mvbaTheory (nodeset := ByzNSet 4) mvalid mleader) ⟨fun j _ => is_proposer j, o, sci⟩),
      FixedSchedule.GateWidth sch.B thO ∧ FixedSchedule.StartTimes sch.start₀ sch.τ thO ∧
        FixedSchedule.GenesisBeforeStart thO ∧ ParamAssumption sch ∧
        (∃ m, well_encoded m = true) ∧
        SysSync 4 1 rfl isByz Chorus.Witness.hbyz sch r ∧
        SlotInclusive 4 1 rfl isByz Chorus.Witness.hbyz sch r :=
  ⟨sch, thO, _, _, mst 0, _, _, hprop, hrot, gate 0, fun x => (x, cst 0), run, gateWidth, startTimes,
    genesisBeforeStart, paramAssumption, ⟨(), rfl⟩, sysSync, slotInclusive⟩

/-! ## The gate's own claims, on its part of the run -/

/-- The gate's caller condition (R-tot) at `d = Δ`, on its part of the run:
a theorem of the composed run (`Composed.caller_totality`). -/
theorem callerTotality :
    (FixedSchedule.gateSafety (fm := FM) thO).CallerTotality (FixedSchedule.contractRun grun) sch.Δ := by
  rw [grun_contract]
  exact caller_totality 4 1 rfl isByz Chorus.Witness.hbyz sch hprop hrot glueRows slotAdmissible _

/-- The gate's caller condition (R-fin) at `d = Δ`, deadline offset `Δ` and
`Λ`, on its part of the run: a theorem of the composed run
(`Composed.caller_finalization`). -/
theorem callerFinalization :
    (FixedSchedule.gateSafety (fm := FM) thO).CallerFinalization (FixedSchedule.contractRun grun)
      sch.Δ sch.Δ sch.Λ := by
  rw [grun_contract]
  exact caller_finalization 4 1 rfl isByz Chorus.Witness.hbyz sch hprop hrot glueRows slotAdmissible _
    (grun_contract ▸ ⟨grun, rfl, gsync⟩) startTimes

/-- **The premises of the gate's timed claims are jointly satisfiable**
(`FixedSchedule.BoundednessClaim`, `TotalityClaim`, `CompletionClaim`,
`RecoveryClaim`; [Premises.md](../../docs/Premises.md) §10), on the
orchestrator's part of the same run, at the constants the composed claims
consume them at (`d = d_tot = Δ`, `Λ`): the gate's width with `1 ≤ B` and
`0 ≤ τ` (fields of the schedule), the τ-spaced starting times, the run not
beginning after slot 1 starts, the parameter assumption, the gate's timing
model `Sync`, and the caller's (R-tot) and (R-fin), which within the
composed run are theorems (`Composed.caller_totality`,
`Composed.caller_finalization`). -/
theorem gate_premises_satisfiable :
    ∃ (sch : GateSchedule ℕ ℕ natViewOrderEnum) (thO : FixedSchedule.Theory ℕ ℕ (Fin 4))
      (r : FixedSchedule.TGateRun (fm := FM) thO),
      FixedSchedule.GateWidth sch.B thO ∧ FixedSchedule.StartTimes sch.start₀ sch.τ thO ∧
        FixedSchedule.GenesisBeforeStart thO ∧ ParamAssumption sch ∧
        FixedSchedule.Sync (fm := FM) r ∧
        (FixedSchedule.gateSafety (fm := FM) thO).CallerTotality (FixedSchedule.contractRun r) sch.Δ ∧
        (FixedSchedule.gateSafety (fm := FM) thO).CallerFinalization (FixedSchedule.contractRun r)
          sch.Δ sch.Δ sch.Λ :=
  ⟨sch, thO, grun, gateWidth, startTimes, genesisBeforeStart, paramAssumption, gsync, callerTotality,
    callerFinalization⟩

/-! ## The proven claims apply

Not needed for non-vacuity: these check that the model is an instance of
what each claim quantifies over, at its own instance regime, with nothing
re-bundled. -/

example := corollary4 4 1 rfl isByz Chorus.Witness.hbyz sch hprop hrot gateWidth startTimes thG run sysSync

example := boundedConcurrency 4 1 rfl isByz Chorus.Witness.hbyz (thO := thO) sch.B gateWidth thS thM thG

example := liveness 4 1 rfl isByz Chorus.Witness.hbyz sch hprop hrot gateWidth startTimes
  genesisBeforeStart thG run sysSync

example := recovery 4 1 rfl isByz Chorus.Witness.hbyz sch hprop hrot gateWidth startTimes
  genesisBeforeStart paramAssumption thG run sysSync

example := censorship 4 1 rfl isByz Chorus.Witness.hbyz sch hprop hrot gateWidth startTimes
  genesisBeforeStart paramAssumption ⟨(), rfl⟩ (gate 0) (fun x => (x, cst 0)) run sysSync slotInclusive

example := FixedSchedule.boundedness (fm := FM) sch.B thO gateWidth

example := FixedSchedule.totality (fm := FM) sch.B sch.Δ thO gateWidth sch.one_le_B sch.mvba.Δ_pos.le
  grun gsync callerTotality

example := FixedSchedule.completion (fm := FM) sch.B sch.Δ sch.Δ sch.Λ thO gateWidth sch.one_le_B
  sch.mvba.Δ_pos.le (add_nonneg sch.mvba.Δ_pos.le sch.Λ_nonneg) (startTimes.monotone sch.τ_nonneg)
  genesisBeforeStart grun gsync callerTotality callerFinalization

example := FixedSchedule.recovery (fm := FM) sch.B sch.Δ sch.Δ sch.Λ sch.start₀ sch.τ thO gateWidth
  sch.one_le_B sch.mvba.Δ_pos.le sch.τ_nonneg startTimes genesisBeforeStart paramAssumption grun gsync
  callerTotality callerFinalization

/-- In the witness, the correct proposer `0` proposes in slot `32`, and
every correct validator appends a vector of slot `32` holding that
proposal by `T_32 + Λ`: `Composed.censorship`'s conclusion, at this run. -/
example := censorship 4 1 rfl isByz Chorus.Witness.hbyz sch hprop hrot gateWidth startTimes
  genesisBeforeStart paramAssumption ⟨(), rfl⟩ (gate 0) (fun x => (x, cst 0)) run sysSync slotInclusive
  32 (recovery_applies 32 le_rfl) 0 ((correct_iff 0).2 (by decide)) rfl

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.corollary4_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.corollary4_premises_satisfiable

/--
info: 'Composed.Witness.boundedConcurrency_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.boundedConcurrency_premises_satisfiable

/--
info: 'Composed.Witness.liveness_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.liveness_premises_satisfiable

/--
info: 'Composed.Witness.recovery_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.recovery_premises_satisfiable

/--
info: 'Composed.Witness.censorship_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.censorship_premises_satisfiable

/--
info: 'Composed.Witness.gate_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.gate_premises_satisfiable

/--
info: 'Composed.Witness.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.recovery_applies
