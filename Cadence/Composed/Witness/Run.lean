import Cadence.Composed.Witness.Slot
import Cadence.Composed.Witness.Periodic
import Cadence.Composed.Censorship

/-! # Composed.Witness.Run — the composed witness's instance, schedule and run

[FixedSchedule.md](../../../docs/FixedSchedule.md) §6, stage X3. One model
of the whole composed system on a fixed schedule: the glue
([Cadence.lean](../../Cadence.lean)) with the gate
([FixedSchedule.lean](../../FixedSchedule.lean)) as its orchestrator and
Chorus (with the `Mvba` model as its MVBA) as every slot's consensus.

## The instance and the schedule

* `Fin 4`, validator 3 Byzantine and silent, validator 0 the one proposer of
  every slot; Chorus's and the MVBA's configuration are the Chorus
  witness's ([Slot.lean](Slot.lean)).
* `Δ = τ = 1`, `δ = 0`, the MVBA schedule of the Chorus witness (its
  `ℓ_MVBA = 24`), so `Λ = 2Δ + d_tot + 5Δ + ℓ_MVBA = 32` at `d_tot = Δ`; the
  gate `B = 33` slots wide, the least width the parameter assumption
  `Δ + Λ ≤ B • τ` allows (`sch`). Slot `s` starts at time `s`, its deadline
  is `s + 1`, and the run begins at time `0`.

## The run

Time advances by one at the end of every block of `L = 50` steps (a
**plateau**); plateau `t` is clock `t`. Its positions (`glbl`, `clbl`):

* `0` — slot `t − 3`'s MVBA-arm marker; `1` — slot `t − 2`'s fallback-arm
  marker;
* `2–23` — slot `t − 1`'s fast path at its deadline `t`: the deadline
  marker, the three correct validators' votes, FastQCs, commit signatures,
  fast commit votes, commit certificates, committed entries (each on
  validator 0's certificate) and finalizations; `24–26` — each correct
  validator's finalize handler: `complete(t − 1)` to the gate and
  `abandon()` to the slot, in one step; `27–29` — its append of slot
  `t − 1`'s vector;
* `30–32` — each correct validator's opening of slot `t` at the gate;
  `33–35` — its participation in slot `t`; `36` — validator 0's proposal,
  which sends every validator its chunk; `37–39` — each correct validator
  recording it;
* `40–48` — in slot `t − 1`, each correct validator's receipt of each
  correct validator's vote;
* `49` — the clock's `tick` to `t + 1`.

A position whose slot does not exist is the gate's `tick` in place, a
stutter. Every slot repeats the previous one, shifted by one in time and in
slot number. Each correct validator opens slot `t` at its starting time, so
no correct validator ever declines a slot. -/

namespace Composed.Witness

open Cadence Chorus
open scoped Cadence.Timed

attribute [local instance] Chorus.Witness.nsetC Chorus.Witness.cntC natViewOrder

/-! ## The instance -/

/-- The Byzantine validator, the Chorus witness's. -/
abbrev isByz : Fin 4 → Prop := Chorus.Witness.isByz

/-- **The system's fault model**: validator 3 Byzantine. -/
abbrev FM : FaultModel (Fin 4) := fmF 4 1 rfl isByz Chorus.Witness.hbyz

theorem byz_iff (i : Fin 4) : FM.byz i ↔ i.val = 3 := by
  show (byzNodeSetFin 4 1 rfl isByz Chorus.Witness.hbyz).is_byz i = true ↔ _
  dsimp +instances only [byzNodeSetFin]
  simp [isByz, Chorus.Witness.isByz]

theorem correct_iff (i : Fin 4) : ¬ FM.byz i ↔ i.val < 3 := by
  rw [byz_iff]; omega

/-- **The gate's configuration**: slot `s` starts at `s`, the gate is `33`
slots wide, and the run begins at time `0`. -/
def thO : FixedSchedule.Theory ℕ ℕ (Fin 4) where
  start_time s := s
  behind s' s := decide (s' + 33 ≤ s)
  genesis_time := 0

/-! ## The schedule -/

/-- **The schedule**: the Chorus witness's MVBA schedule (`Δ = 1`, `δ = 0`,
`Δ_sync = 1`), slot `s`'s deadline `s + 1`, the gate `B = 33` slots wide,
`τ = 1`, slot 1 at time `0`. -/
def sch : GateSchedule ℕ ℕ natViewOrderEnum where
  mvba := Chorus.Witness.schC.mvba
  D s := s + 1
  δ_le_Δ := Nat.zero_le _
  δ_le_ρ := Nat.zero_le _
  Δ_le_Δsync := le_rfl
  B := 33
  one_le_B := by decide
  τ := 1
  start₀ := 0
  τ_nonneg := Nat.zero_le _
  D_eq s := by simp; rfl
  δ_zero := rfl

/-- `ℓ_MVBA` at this schedule. -/
theorem ellM : sch.mvba.ℓ natViewOrderEnum = 24 := by decide

/-- `Λ = 2Δ + d_tot + 5Δ + ℓ_MVBA = 32` at this schedule. -/
theorem Λ_eq : sch.Λ = 32 := by
  rw [GateSchedule.Λ_paper, ellM]
  rfl

/-! ## The composed system -/

/-- A slot's proposal vector: validator 0's root, nothing for the others. -/
def vec (x : ℕ) : ℕ × (Fin 4 → Option Unit) := (x, fun j => if j.val = 0 then some () else none)

/-- The slot-consensus fragment at the system's configuration. -/
noncomputable abbrev SCI := SC 4 1 rfl isByz Chorus.Witness.hbyz thS thM

/-- The orchestrator fragment at the system's configuration: the gate's. -/
noncomputable abbrev OSI := OS 4 1 rfl isByz Chorus.Witness.hbyz thO

/-- **The composed system.** -/
noncomputable abbrev SYS := sysRTS (merkle_root := Unit) (view := ℕ) (Phase := Ph) (PathChoice := PC)
  4 1 rfl isByz Chorus.Witness.hbyz (time := ℕ) thO thS thM

/-- A gate state of the system. -/
abbrev OSt := OrchSt ℕ 4
/-- A gate label of the system. -/
abbrev OLb := FixedSchedule.GLabel ℕ (Fin 4)
/-- A state of the composed system. -/
abbrev GSt := GState ℕ (Fin 4) (ℕ × (Fin 4 → Option Unit)) Unit OSt (SlotSt Unit ℕ Ph PC 4) ℕ
/-- A label of the composed system. -/
abbrev GLb := GLabel ℕ (Fin 4) (ℕ × (Fin 4 → Option Unit)) Unit OSt (SlotSt Unit ℕ Ph PC 4) ℕ

/-! ## The states

Every record is set at one index, and present at index `n` exactly when
that index is below `n`. -/

/-- **The gate's state at index `n`.** The clock reads the plateau; slot `s`
is opened by `i` at `50s + 30 + i` and completed at `50s + 74 + i`
(position 24 + `i` of the next plateau). -/
def gate (n : ℕ) : OSt where
  now := n / 50
  opened i s := decide (i.val < 3 ∧ s * 50 + 30 + i.val < n)
  completed i s := decide (i.val < 3 ∧ s * 50 + 74 + i.val < n)

/-- **Slot `x`'s local index at composed index `n`**: the number of its
steps before `n`. They are positions 33–39 of plateau `x`, 2–26 and 40–48
of plateau `x + 1`, 1 of `x + 2` and 0 of `x + 3`. -/
def loc (x n : ℕ) : ℕ :=
  min (n - (x * 50 + 33)) 7 + min (n - (x * 50 + 52)) 25 + min (n - (x * 50 + 90)) 9 +
    min (n - (x * 50 + 101)) 1 + min (n - (x * 50 + 150)) 1

/-- **The composed state at index `n`.** Slot `x`'s instance is at its
local index; validator `i`'s finalize handler delivers slot `x`'s vector at
`50x + 74 + i`, its append at `50x + 77 + i`. -/
def gs (n : ℕ) : GSt where
  os := gate n
  sc_state x := (x, cst (loc x n))
  resolved i x := decide (i.val < 3 ∧ x * 50 + 77 + i.val < n)
  delivered i x v := decide (i.val < 3 ∧ x * 50 + 74 + i.val < n ∧ v = vec x)
  appended i x v := decide (i.val < 3 ∧ x * 50 + 77 + i.val < n ∧ v = vec x)

/-- **The configuration of the glue**: validator 0 proposes in every slot;
the gate and every slot start at index 0's states. -/
def thG : GTheory Unit ℕ Ph PC ℕ 4 := ⟨fun j _ => decide (j.val = 0), gate 0, fun x => (x, cst 0)⟩

/-! ## The labels -/

/-- The validator a position acts for. -/
def nd (k : ℕ) : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by decide)⟩

/-- **The gate's label at index `n`** (plateau `t`, position `j`): the
`complete` input at the finalize handlers, the openings, and the
end-of-plateau `tick`; a `tick` in place everywhere else. -/
def clbl (n : ℕ) : OLb :=
  let t := n / 50
  let j := n % 50
  if 24 ≤ j ∧ j ≤ 26 ∧ 1 ≤ t then .complete_slot (nd (j - 24)) (t - 1)
  else if 30 ≤ j ∧ j ≤ 32 then .open_slot (nd (j - 30)) t
  else if j = 49 then .tick (t + 1)
  else .tick t

/-- **The composed label at index `n`.** -/
def glbl (n : ℕ) : GLb :=
  let t := n / 50
  let j := n % 50
  if j = 0 ∧ 3 ≤ t then .sc_step (t - 3) (t - 3, cst 43)
  else if j = 1 ∧ 2 ≤ t then .sc_step (t - 2) (t - 2, cst 42)
  else if 2 ≤ j ∧ j ≤ 23 ∧ 1 ≤ t then .sc_step (t - 1) (t - 1, cst (j + 6))
  else if 24 ≤ j ∧ j ≤ 26 ∧ 1 ≤ t then
    .on_finalize (nd (j - 24)) (t - 1) (vec (t - 1)) (gate (n + 1)) (t - 1, cst (j + 6))
  else if 27 ≤ j ∧ j ≤ 29 ∧ 1 ≤ t then .append (nd (j - 27)) (t - 1) (vec (t - 1))
  else if 33 ≤ j ∧ j ≤ 35 then .on_open (nd (j - 33)) t (t, cst (j - 32))
  else if j = 36 then .on_propose 0 t () (t, cst 4)
  else if 37 ≤ j ∧ j ≤ 39 then .sc_step t (t, cst (j - 32))
  else if 40 ≤ j ∧ j ≤ 48 ∧ 1 ≤ t then .sc_step (t - 1) (t - 1, cst (j - 7))
  else .orch_step (gate (n + 1))

end Composed.Witness
