import Cadence.FixedSchedule.Schedule
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card

/-! # FixedSchedule.Boundedness — `B`-Boundedness

[FixedSchedule.md](../../docs/FixedSchedule.md) §4.2, stage O2: the target
`BoundednessClaim` of [Schedule.lean](Schedule.lean), in the form of the
orchestrator contract's field `OrchestratorTemporal.boundedness`
([Interfaces.lean](../Interfaces.lean)) at `bound := B`. The paper's
counterpart for the Conductor is Lemma 14 (`lem:boundedness`), at `2W − p`.

> **`FixedSchedule.boundedness`** — with a gate `B` slots wide, at every
> reachable state, an opened, uncompleted slot of a correct validator has
> fewer than `B` opened slots above it.

## The argument

The model's `safety [gate_completed]` says that a correct validator that
has opened a slot has completed every slot behind it. With the gate `B`
slots wide, `s` is behind every slot from `s + B` on. So if `s` is opened
and not completed, every opened slot above `s` lies strictly between `s`
and `s + B`, and there are `B − 1` such numbers: `B` distinct ones do not
fit.

A state property of the gate alone: no run, no caller condition and no
premise on time. It holds for every `B`, the degenerate `B = 0` included,
where `s` is behind itself and no opened slot is uncompleted. -/

namespace FixedSchedule

open Cadence
open Classical
open scoped Cadence.Timed

attribute [local instance] natSlotOrder

section

variable {node : Type} [Inhabited node] [fm : FaultModel node]
  {time : Type} [LinearOrder time] [Inhabited time]

/-- **`B`-Boundedness** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§4.2), the target `BoundednessClaim`: with a gate `B` slots wide
(`GateWidth`), at every reachable state, an opened, uncompleted slot of a
correct validator has fewer than `B` opened slots above it. From `safety
[gate_completed]`: every opened slot above `s` is below `s + B`, or `s`
would be behind it and completed. -/
theorem boundedness (B : ℕ) (th : FixedSchedule.Theory ℕ time node) :
    BoundednessClaim (fm := fm) B th := by
  intro hB st hr i s hi hop hnc ⟨g, hg, hgk⟩
  have hr' : (FixedSchedule.relationalTransitionSystem ℕ time node).reachable th st := hr
  have hlt : ∀ k, g k < s + B := fun k => by
    by_contra h
    exact hnc (FixedSchedule.reachable_gate_completed hr' i (g k) s
      ⟨hi, (hgk k).1, (hB s (g k)).2 (by omega)⟩)
  have hgt : ∀ k, s < g k := fun k => lt_of_le_of_ne (hgk k).2.1 (hgk k).2.2
  have hsub : Finset.univ.image g ⊆ Finset.Ioo s (s + B) := by
    intro t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_Ioo.2 ⟨hgt k, hlt k⟩
  have hcard : (Finset.univ.image g).card = B := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  have hle := Finset.card_le_card hsub
  rw [hcard, Nat.card_Ioo] at hle
  -- `B` distinct slots among `B − 1`: only at `B = 0`, where `s` is behind itself.
  have hB0 : B = 0 := by omega
  subst hB0
  exact hnc (FixedSchedule.reachable_gate_completed hr' i s s ⟨hi, hop, (hB s s).2 (by omega)⟩)

end

end FixedSchedule

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'FixedSchedule.boundedness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.boundedness
