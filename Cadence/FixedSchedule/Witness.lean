import Cadence.FixedSchedule.EagerRun
import Cadence.FixedSchedule.Boundedness

/-! # FixedSchedule.Witness — the premises of the gate's timed claims hold together

[FixedSchedule.md](../../docs/FixedSchedule.md) §6, stage O2. The four
timed claims of [Schedule.lean](Schedule.lean) are conditional: each holds
in every run that meets its premises. This file exhibits **one
configuration and one run of the gate model, at numbers, that meet every
premise of all four claims at once**, so no claim is vacuous
([Premises.md](../../docs/Premises.md) §10.5).

> **`FixedSchedule.Witness.premises_satisfiable`** — the configuration
> premises, the parameter assumption, the run premises (`Sync`) and the
> caller's two conditions, (R-tot) and (R-fin), in one run.

## The model

* **Validators**: four, `Fin 4`, the last one Byzantine (`fmW`).
* **Time**: `ℕ`.
* **The configuration** (`thW`): the gate is `B = 2` slots wide; slot `s`
  starts at `5 · s`, so `τ = 5` and slot 1 starts at `0`, which is also the
  genesis time.
* **The constants**: `Δ = 1`, `d = 1`, and `Λ = 2Δ + d + ℓ = 9` at `ℓ = 6`,
  the shape of [FixedSchedule.md](../../docs/FixedSchedule.md) §3. The one
  parameter assumption holds with nothing to spare: `Δ + Λ = 10 = B · τ`.
* **The run** (`run`): the eager run of [EagerRun.lean](EagerRun.lean) from
  an initial state, with `GST = 3`. Every correct validator opens each slot
  at its starting time and completes it at once.

The claims apply to it, with nothing re-bundled: the `example`s at the end
instantiate each proven theorem at this model. -/

namespace FixedSchedule.Witness

open Cadence
open Classical
open scoped Cadence.Timed

attribute [local instance] natSlotOrder

/-- Four validators, the last one Byzantine. -/
@[implicit_reducible]
def fmW : FaultModel (Fin 4) := ⟨fun i => i = 3⟩

attribute [local instance] fmW

/-- **The configuration**: slot `s` starts at `5 · s`, the gate is two
slots wide, and the run begins at time `0`. -/
def thW : FixedSchedule.Theory ℕ ℕ (Fin 4) where
  start_time s := 0 + s • 5
  behind s' s := decide (s' + 2 ≤ s)
  genesis_time := 0

/-- The gate is `B = 2` slots wide. -/
theorem gateWidth : GateWidth 2 thW := fun s' s => by simp [thW]

/-- The starting times are `τ = 5` apart, from `0`. -/
theorem startTimes : StartTimes 0 5 thW := fun _ => rfl

/-- The starting times do not decrease. -/
theorem startsMonotone : StartsMonotone thW := startTimes.monotone (Nat.zero_le 5)

/-- The run begins when slot 1 starts. -/
theorem genesisBeforeStart : GenesisBeforeStart thW := Nat.zero_le _

/-- The starting times are unbounded. -/
theorem startsUnbounded : StartsUnbounded thW := fun t => ⟨t, by
  show t ≤ 0 + t • 5
  rw [Nat.nsmul_eq_mul]
  omega⟩

/-- An initial state of the gate model at `thW`. -/
noncomputable def st₀ : GState ℕ (Fin 4) := (init_exists thW).choose

theorem starts : (FixedSchedule.relationalTransitionSystem ℕ ℕ (Fin 4)).init thW st₀ :=
  (init_exists thW).choose_spec

/-- **The run**: the eager run from `st₀`, with `GST = 3`. -/
noncomputable def run : TGateRun thW :=
  eagerRun gateWidth (by decide) startsMonotone genesisBeforeStart starts startsUnbounded 3

/-- The run has punctual openings and one clock. -/
theorem sync : Sync run :=
  eagerRun_sync gateWidth (by decide) startsMonotone genesisBeforeStart starts startsUnbounded 3

/-- The run meets (R-tot) at `d = 1`. -/
theorem callerTotality : (gateSafety thW).CallerTotality (contractRun run) 1 :=
  eagerRun_callerTotality gateWidth (by decide) startsMonotone genesisBeforeStart starts
    startsUnbounded 3 (Nat.zero_le 1)

/-- The run meets (R-fin) at `d = 1`, `Δ = 1`, `Λ = 9`. -/
theorem callerFinalization : (gateSafety thW).CallerFinalization (contractRun run) 1 1 9 :=
  eagerRun_callerFinalization gateWidth (by decide) startsMonotone genesisBeforeStart starts
    startsUnbounded 3 1 1 9

/-- **The premises of the gate's four timed claims are jointly
satisfiable** (`BoundednessClaim`, `TotalityClaim`, `CompletionClaim`,
`RecoveryClaim`; [Premises.md](../../docs/Premises.md) §10), at
`B = 2`, `d = 1`, `Δ = 1`, `Λ = 9`, `start₀ = 0`, `τ = 5`: the gate's width
and `1 ≤ B`; `0 ≤ d`, `0 ≤ Δ + Λ` and `0 ≤ τ`; the τ-spaced, hence
monotone, starting times; the run not beginning after slot 1 starts; the
parameter assumption `Δ + Λ ≤ B • τ`; the run premises `Sync`; and the
caller's (R-tot) and (R-fin). -/
theorem premises_satisfiable :
    ∃ (th : FixedSchedule.Theory ℕ ℕ (Fin 4)) (r : TGateRun th),
      GateWidth 2 th ∧ 1 ≤ 2 ∧ (0 : ℕ) ≤ 1 ∧ (0 : ℕ) ≤ 1 + 9 ∧ (0 : ℕ) ≤ 5 ∧
        StartTimes 0 5 th ∧ StartsMonotone th ∧ GenesisBeforeStart th ∧
        (1 : ℕ) + 9 ≤ 2 • 5 ∧
        Sync r ∧
        (gateSafety th).CallerTotality (contractRun r) 1 ∧
        (gateSafety th).CallerFinalization (contractRun r) 1 1 9 :=
  ⟨thW, run, gateWidth, by decide, by decide, by decide, by decide, startTimes, startsMonotone,
    genesisBeforeStart, by decide, sync, callerTotality, callerFinalization⟩

/-- **The witness exercises the claims**: validator `0` is correct, and
Recovery's antecedent holds from the model's slot `3` on (the paper's
slot 4, starting at `15`), the first that starts at least `Λ = 9` after
`GST = 3`. -/
theorem recovery_applies :
    ¬ fmW.byz 0 ∧ ∀ s, 3 ≤ s → run.gst + 9 ≤ thW.start_time s := by
  refine ⟨show ¬ ((0 : Fin 4) = 3) by decide, fun s hs => ?_⟩
  show 3 + 9 ≤ 0 + s • 5
  rw [Nat.nsmul_eq_mul]
  omega

/-! ## The proven claims apply

Not needed for non-vacuity: these check that the model is an instance of
what each claim quantifies over, with nothing re-bundled. -/

example := boundedness 2 thW gateWidth

example := totality 2 1 thW gateWidth (by decide) (Nat.zero_le 1) run sync callerTotality

example := completion 2 1 1 9 thW gateWidth (by decide) (Nat.zero_le 1) (Nat.zero_le _)
  startsMonotone genesisBeforeStart run sync callerTotality callerFinalization

example := recovery 2 1 1 9 0 5 thW gateWidth (by decide) (Nat.zero_le 1) (Nat.zero_le 5)
  startTimes genesisBeforeStart (by decide) run sync callerTotality callerFinalization

/-- In the witness, the correct validator `0` has opened the model's slot
`3` by its starting time, `15`: `FixedSchedule.recovery`'s conclusion, at
this run. -/
example : (contractRun run).byTime (thW.start_time 3) (fun st => Opened st (0 : Fin 4) 3) :=
  recovery 2 1 1 9 0 5 thW gateWidth (by decide) (Nat.zero_le 1) (Nat.zero_le 5)
    startTimes genesisBeforeStart (by decide) run sync callerTotality callerFinalization
    3 (recovery_applies.2 3 le_rfl) 0 recovery_applies.1

end FixedSchedule.Witness

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'FixedSchedule.Witness.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.Witness.premises_satisfiable

/--
info: 'FixedSchedule.Witness.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.Witness.recovery_applies
