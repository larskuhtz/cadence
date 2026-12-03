import Cadence.Chorus.Temporal
import Cadence.FixedSchedule.Schedule

/-! # Composed.GateSchedule — one schedule for the gate and every slot's Chorus

[FixedSchedule.md](../../docs/FixedSchedule.md) §3 and §6, stage X2. The
composed system on a fixed schedule runs the gate
([FixedSchedule.lean](../FixedSchedule.lean)) as its orchestrator and Chorus
as every slot's consensus, on one clock. Their timing parameters have to
agree, and this file is where they are tied together: Chorus's family
schedule (one network bound `Δ`, one local-step bound `δ`, the MVBA's
constants, each slot's deadline), the gate's width `B`, and the slots'
starting times `start₀ + s • τ`.

Two ties:

* **each slot's deadline is its starting time plus `Δ`** (`D_eq`):
  `D_s = start(s) + Δ` ([FixedSchedule.md](../../docs/FixedSchedule.md)
  §2), the `D` from which Chorus's phases are timed;
* **local steps take no time** (`δ_zero`), the paper's model. The gate's
  induction on the slot number closes only here: per-slot Totality returns
  `max(Δ, d) + 2δ` from participation synchronized within `d`
  (`Chorus.Ltot`), so only at `δ = 0` does tolerance `Δ` come back as `Δ`.
  Chorus's and the MVBA's own claims stay general in `δ`.

The constants of the composed claims are Chorus's contract instance's
(`Chorus.chorusWithTotality`): `Λ` (`GateSchedule.Λ`) is its `Λ`, which at
`δ = 0` is the plan's `2Δ + d_tot + ℓ` (`Λ_paper`), and the gate's
tolerance `d` is its `d_tot`, which at `δ = 0` is `Δ` (`dtot_paper`).

**The parameter assumption** `Δ + Λ ≤ B • τ`
([FixedSchedule.md](../../docs/FixedSchedule.md) §3) is a separate named
premise (`ParamAssumption`), not a field: only Recovery and Censorship
resistance take it. -/

namespace Composed

open Cadence
open scoped Cadence.Timed

/-- **The composed system's schedule on a fixed schedule**: Chorus's family
schedule (one `Δ`, one `δ`, the MVBA's constants, each slot's deadline), the
gate's width, the slots' starting times, and the two ties: each deadline is
its slot's starting time plus `Δ`, and local steps take no time. `vfin` is
the view order's enumeration, through which the MVBA's latency `ℓ_MVBA`
(hence `Λ`) is computed, as in `Chorus.chorusWithTotality`. -/
structure GateSchedule (view time : Type) [vord : TotalOrderWithMinimum view]
    (vfin : ViewOrderEnum view vord) [LinearOrder time] [AddCommMonoid time]
    extends Chorus.FamilySchedule ℕ view time where
  /-- The gate's width `B` ([FixedSchedule.md](../../docs/FixedSchedule.md)
  §2.1): a validator opens `s` only once it has completed every slot up to
  `s − B`. -/
  B : ℕ
  /-- **`1 ≤ B`**: the gate's range of its one parameter. -/
  one_le_B : 1 ≤ B
  /-- The spacing `τ` of consecutive starting times (Appendix A.1
  (`subsection:mcp-preliminaries`)). -/
  τ : time
  /-- Slot 1's starting time (Appendix A.1 (`subsection:mcp-preliminaries`)
  puts it at time `0`). -/
  start₀ : time
  /-- **`0 ≤ τ`**. Where the parameter assumption is a premise it forces
  `0 < τ`. -/
  τ_nonneg : 0 ≤ τ
  /-- **Chorus's deadline is the starting time plus `Δ`**: slot `s` starts
  at `start₀ + s • τ`, and its deadline, the `D` Chorus's phases are timed
  from, is `Δ` later ([FixedSchedule.md](../../docs/FixedSchedule.md) §2). -/
  D_eq : ∀ s : ℕ, D s = start₀ + s • τ + mvba.Δ
  /-- **Local steps take no time**, `δ = 0`: the paper's model, and the one
  the composed claims at the Conductor took on `master`. The gate's induction
  closes only here: per-slot Totality returns `max(Δ, d) + 2δ` from tolerance
  `d` (`Chorus.Ltot`). -/
  δ_zero : mvba.δ = 0

namespace GateSchedule

variable {view time : Type} [vord : TotalOrderWithMinimum view] {vfin : ViewOrderEnum view vord}
  [LinearOrder time] [AddCommMonoid time]

/-- The network bound, the MVBA's. -/
abbrev Δ (sch : GateSchedule view time vfin) : time := sch.mvba.Δ

/-- The local-step bound, the MVBA's. -/
abbrev δ (sch : GateSchedule view time vfin) : time := sch.mvba.δ

/-- **The finalization latency `Λ`**, Chorus's contract instance's
(`Chorus.chorusWithTotality`'s `Λ`): every correct validator finalizes a
slot by `T_s + Λ` once every correct validator has participated in it or
declined it by `T_s` ([FixedSchedule.md](../../docs/FixedSchedule.md)
§4.3). -/
def Λ (sch : GateSchedule view time vfin) : time :=
  Chorus.Lfinal sch.Δ sch.δ (sch.mvba.ℓ vfin)

/-- **The totality latency `d_tot`**, Chorus's contract instance's
(`Chorus.chorusWithTotality`'s `d_tot`), and the gate's tolerance. -/
def dtot (sch : GateSchedule view time vfin) : time :=
  Chorus.Ltot sch.Δ sch.δ sch.Δ

/-- At `δ = 0`, `d_tot` is the paper's `Δ` (Proposition 4
(`prop:chorus-totality`)). -/
theorem dtot_paper (sch : GateSchedule view time vfin) : sch.dtot = sch.Δ := by
  rw [dtot, show sch.δ = 0 from sch.δ_zero]
  exact Chorus.Ltot_paper _

/-- At `δ = 0`, `Λ` is the plan's `2Δ + d_tot + ℓ`, with `d_tot = Δ` and
`ℓ = 5Δ + ℓ_MVBA` ([FixedSchedule.md](../../docs/FixedSchedule.md) §4.3;
Lemma 11 (`lemma:chorus-termination`) for `ℓ`). -/
theorem Λ_paper (sch : GateSchedule view time vfin) :
    sch.Λ = 2 • sch.Δ + sch.Δ + (5 • sch.Δ + sch.mvba.ℓ vfin) := by
  rw [Λ, show sch.δ = 0 from sch.δ_zero]
  exact Chorus.Lfinal_paper _ _

/-- With the gate's starting times the schedule's, each slot's deadline is
its starting time plus `Δ`. -/
theorem D_start {node : Type} (sch : GateSchedule view time vfin)
    {thO : FixedSchedule.Theory ℕ time node}
    (h : FixedSchedule.StartTimes sch.start₀ sch.τ thO) (s : ℕ) :
    sch.D s = thO.start_time s + sch.Δ := by
  rw [sch.D_eq s, h s]

variable [IsOrderedAddMonoid time]

/-- `Λ` is non-negative: at `δ = 0` it is a sum of multiples of `Δ > 0`
and `ℓ_MVBA ≥ 0`. -/
theorem Λ_nonneg [Inhabited view] (sch : GateSchedule view time vfin) : 0 ≤ sch.Λ := by
  rw [Λ_paper]
  have hΔ : 0 ≤ sch.Δ := sch.mvba.Δ_pos.le
  exact add_nonneg (add_nonneg (nsmul_nonneg hΔ _) hΔ)
    (add_nonneg (nsmul_nonneg hΔ _) (Chorus.mvbaSchedule_ℓ_nonneg sch.mvba vfin))

/-- The deadlines do not decrease with the slot number. -/
theorem D_mono (sch : GateSchedule view time vfin) {s s' : ℕ} (h : s ≤ s') : sch.D s ≤ sch.D s' := by
  rw [sch.D_eq s, sch.D_eq s']
  exact add_le_add_left (add_le_add_right (nsmul_le_nsmul_left sch.τ_nonneg h) _) _

end GateSchedule

/-- **The one parameter assumption** `Δ + Λ ≤ B • τ`
([FixedSchedule.md](../../docs/FixedSchedule.md) §3): the deadline of a slot
`B` slots below `s`, `Λ` later, is not after `s` starts. It replaces the
Conductor's four assumptions; only Recovery and Censorship resistance take
it. -/
def ParamAssumption {view time : Type} [vord : TotalOrderWithMinimum view]
    {vfin : ViewOrderEnum view vord} [LinearOrder time] [AddCommMonoid time]
    (sch : GateSchedule view time vfin) : Prop :=
  sch.Δ + sch.Λ ≤ sch.B • sch.τ

end Composed

/-! ## The pinned trust base

Within the standard Lean trio: no `sorryAx`. -/

/-- info: 'Composed.GateSchedule.Λ_nonneg' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Composed.GateSchedule.Λ_nonneg

/-- info: 'Composed.GateSchedule.D_start' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Composed.GateSchedule.D_start
