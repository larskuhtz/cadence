import Cadence.FixedSchedule.Compose
import Cadence.Fairness

/-! # FixedSchedule.Actions — the gate's three actions, read off their transition bodies

What each action of the gate model ([FixedSchedule.lean](../FixedSchedule.lean))
needs in order to fire, and what it changes, as plain-Lean lemmas over the
model's generated transition system. The timed claims
([Induction.lean](Induction.lean)) and the run that shows their premises
satisfiable ([EagerRun.lean](EagerRun.lean)) use them; nothing here is
assumed.

* **The guards are the enabledness.** `enabled_tick`, `enabled_open_slot`
  and `enabled_complete_slot` turn an action's `require` lines into
  `Enabled` ([Fairness.lean](../Fairness.lean)): a label that meets them has
  a transition. `open_slot`'s three conditions are the rule's
  ([FixedSchedule.md](../../docs/FixedSchedule.md) §2.1), in its order.
* **The effects.** `tick` sets the clock (`tick_clock`), `open_slot` adds
  one pair to `opened` (`open_slot_opened`), `complete_slot` one pair to
  `completed` (`complete_slot_completed`). Every other field is framed by
  the lemmas Veil generates at `#gen_spec` (`FixedSchedule.tick.frame_opened`
  and its siblings), restated here over the contract's observables
  (`Opened`, `Completed`, `Clock`).
* **The initial state.** Every configuration has one (`init_exists`), and
  its clock reads the configured genesis time (`init_clock`); that nothing
  is opened or completed is [Compose.lean](Compose.lean)'s
  `init_not_opened` and `init_not_completed`.
* **The assumptions.** The model has none (`assumptions_trivial`). -/

/- Maintainer notes. The three macros are the ones of
[Compose.lean](Compose.lean), which keeps them local; see its notes and
[CLAUDE.md](../../CLAUDE.md), "Hard rules", for why the bodies are exposed
with `trSimp` and not with `actSimp`. -/

open Veil Cadence

namespace FixedSchedule
open Classical

variable {slot time node : Type}
  [Inhabited slot] [Inhabited time] [Inhabited node]
  [slot_ord : TotalOrder slot] [time_ord : TotalOrder time] [fm : FaultModel node]
  {th : FixedSchedule.Theory slot time node}
  {st st' : FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node)}

/-- Expose one action's pre-computed transition body. -/
local macro "gate_tr" h:ident : tactic =>
  `(tactic| (simp only [FixedSchedule.relationalTransitionSystem, FixedSchedule.Next,
               FixedSchedule.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation, in every hypothesis and the goal. -/
local macro "gate_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [Opened, Completed, Clock,
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id] at *)

/-- Turn an enabledness goal into the action's guards. -/
local macro "gate_enabled" : tactic =>
  `(tactic| simp only [Enabled, FixedSchedule.relationalTransitionSystem, FixedSchedule.Next,
      FixedSchedule.NextAct, trSimp])

/-! ## The assumptions and the initial state -/

/-- The gate model assumes nothing of its configuration. -/
theorem assumptions_trivial :
    (FixedSchedule.relationalTransitionSystem slot time node).assumptions th := by
  simp only [FixedSchedule.relationalTransitionSystem, FixedSchedule.Assumptions]

/-- Every configuration has an initial state. -/
theorem init_exists (th : FixedSchedule.Theory slot time node) :
    ∃ st, (FixedSchedule.relationalTransitionSystem slot time node).init th st := by
  simp only [FixedSchedule.relationalTransitionSystem, FixedSchedule.Init, trSimp]
  exact ⟨_, rfl⟩

/-- Initially the clock reads the configured genesis time. -/
theorem init_clock
    (hi : (FixedSchedule.relationalTransitionSystem slot time node).init th st) :
    Clock st = th.genesis_time := by
  simp only [FixedSchedule.relationalTransitionSystem, FixedSchedule.Init,
    FixedSchedule.initializer.ext.tr] at hi
  subst_vars
  gate_field_simp

/-! ## `tick` -/

/-- **The clock can advance to any later time**, or stay where it is. -/
theorem enabled_tick {t : time} (h : TotalOrder.le (Clock st) t) :
    Enabled (FixedSchedule.relationalTransitionSystem slot time node) th st (.tick t) := by
  gate_enabled
  exact ⟨_, h, rfl⟩

/-- **What `tick t` does** to the clock: it reads `t`. -/
theorem tick_clock {t : time}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.tick t) st') :
    Clock st' = t := by
  gate_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  gate_field_simp

/-- `tick` opens nothing. -/
theorem tick_opened {t : time}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.tick t) st')
    (j : node) (x : slot) : Opened st' j x ↔ Opened st j x := by
  simp only [Opened, FixedSchedule.tick.frame_opened htr]

/-- `tick` completes nothing. -/
theorem tick_completed {t : time}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.tick t) st')
    (j : node) (x : slot) : Completed st' j x ↔ Completed st j x := by
  simp only [Completed, FixedSchedule.tick.frame_completed htr]

/-! ## `open_slot` -/

/-- **The opening's guards are its enabledness**
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.1): a correct validator
that has not opened `s` can open it once `s` has started, it has opened
every smaller slot, and it has completed every slot behind `s`. -/
theorem enabled_open_slot {i : node} {s : slot}
    (hi : ¬ fm.byz i) (hno : ¬ Opened st i s)
    (hnow : TotalOrder.le (th.start_time s) (Clock st))
    (hbelow : ∀ s', TotalOrder.le s' s → s' ≠ s → Opened st i s')
    (hgate : ∀ s', th.behind s' s = true → Completed st i s') :
    Enabled (FixedSchedule.relationalTransitionSystem slot time node) th st (.open_slot i s) := by
  gate_enabled
  exact ⟨_, hi, hno, hnow, hbelow, hgate, rfl⟩

/-- **What the opening does** to `opened`: it adds the one pair. -/
theorem open_slot_opened {i : node} {s : slot}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.open_slot i s) st')
    (j : node) (x : slot) : Opened st' j x ↔ (Opened st j x ∨ (j = i ∧ x = s)) := by
  gate_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  gate_field_simp
  exact ⟨fun h => h.elim (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩) Or.inl,
    fun h => h.elim Or.inr (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)⟩

/-- The opening completes nothing. -/
theorem open_slot_completed {i : node} {s : slot}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.open_slot i s) st')
    (j : node) (x : slot) : Completed st' j x ↔ Completed st j x := by
  simp only [Completed, FixedSchedule.open_slot.frame_completed htr]

/-- The opening leaves the clock where it is. -/
theorem open_slot_clock {i : node} {s : slot}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.open_slot i s) st') :
    Clock st' = Clock st := by
  simp only [Clock, FixedSchedule.open_slot.frame_now htr]

/-! ## `complete_slot` -/

/-- **The completion's guards are its enabledness**: a correct validator
can complete a slot it has opened and not yet completed (Algorithm 1,
lines 20–22 (`line:upon-finalize`–`line:complete`)). -/
theorem enabled_complete_slot {i : node} {s : slot}
    (hi : ¬ fm.byz i) (hop : Opened st i s) (hno : ¬ Completed st i s) :
    Enabled (FixedSchedule.relationalTransitionSystem slot time node) th st (.complete_slot i s) := by
  gate_enabled
  exact ⟨_, hi, hop, hno, rfl⟩

/-- **What the completion does** to `completed`: it adds the one pair. -/
theorem complete_slot_completed {i : node} {s : slot}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.complete_slot i s) st')
    (j : node) (x : slot) : Completed st' j x ↔ (Completed st j x ∨ (j = i ∧ x = s)) := by
  gate_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  gate_field_simp
  exact ⟨fun h => h.elim (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩) Or.inl,
    fun h => h.elim Or.inr (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)⟩

/-- The completion opens nothing. -/
theorem complete_slot_opened {i : node} {s : slot}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.complete_slot i s) st')
    (j : node) (x : slot) : Opened st' j x ↔ Opened st j x := by
  simp only [Opened, FixedSchedule.complete_slot.frame_opened htr]

/-- The completion leaves the clock where it is. -/
theorem complete_slot_clock {i : node} {s : slot}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.complete_slot i s) st') :
    Clock st' = Clock st := by
  simp only [Clock, FixedSchedule.complete_slot.frame_now htr]

end FixedSchedule

/-! ## The pinned trust base

Read off Veil's own transition definitions; the standard Lean trio and
nothing else. -/

/--
info: 'FixedSchedule.enabled_open_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.enabled_open_slot

/--
info: 'FixedSchedule.open_slot_opened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.open_slot_opened

/--
info: 'FixedSchedule.complete_slot_completed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.complete_slot_completed

/--
info: 'FixedSchedule.init_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.init_clock
