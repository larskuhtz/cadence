import Cadence.Composed.Censorship

/-! # Composed.Witness.Actions — the glue's and the gate's actions, by their effects

[FixedSchedule.md](../../../docs/FixedSchedule.md) §6, stage X3. A run is
built one transition at a time, and a transition of a Veil model is its
action's guards together with the post-state its update computes. This file
states that, once per action of the glue ([Cadence.lean](../../Cadence.lean))
and of the gate ([FixedSchedule.lean](../../FixedSchedule.lean)) that the
composed witness takes: if the guards hold and every field of a candidate
post-state is what the update makes of it, the candidate is the
transition's post-state (`tr_<action>`). Each is proven by unfolding the
action's generated transition, so nothing here is assumed. The composed
witness ([Steps.lean](Steps.lean)) applies them with its closed-form states.

They are the converse of the effect lemmas the claims' proofs use
([Composed/Schedule.lean](../Schedule.lean),
[FixedSchedule/Actions.lean](../../FixedSchedule/Actions.lean)): those read
a transition's effect, these build one. The glue's `on_deadline` has none:
the witness never declines. -/

namespace Composed.Witness

open Cadence

/-! ## The glue -/

section Glue

open Classical

variable {slot node pvector proposal ostate scstate time : Type}
  [Inhabited slot] [Inhabited node] [Inhabited pvector] [Inhabited proposal] [Inhabited ostate]
  [Inhabited scstate] [Inhabited time] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [fm : FaultModel node] [orch : OrchestratorSafety node slot ostate time fm.byz]
  [sc : SlotConsensusSafety slot node proposal pvector scstate fm.byz]
  {th : Cadence.Theory slot node pvector proposal ostate scstate time}
  {st st' : Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time)}

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "glue_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id])

/-- Unfold a glue action's transition to its guards and update. -/
local macro "glue_mk" : tactic =>
  `(tactic| (simp only [Cadence.relationalTransitionSystem, Cadence.Next, Cadence.NextAct, trSimp]; glue_field_simp))

/-- The orchestrator's oracle step, as a glue transition. -/
theorem tr_orch_step {a : ostate} (h : orch.step st.os a) (hos : st'.os = a)
    (hsc : st'.sc_state = st.sc_state) (hr : st'.resolved = st.resolved)
    (hd : st'.delivered = st.delivered) (hap : st'.appended = st.appended) :
    (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.orch_step a) st' := by
  obtain ⟨_, _, _, _, _⟩ := st'
  simp only at hos hsc hr hd hap
  subst hos hsc hr hd hap
  glue_mk
  exact h

/-- Slot `x`'s oracle step, as a glue transition. -/
theorem tr_sc_step {x : slot} {a : scstate} (h : sc.step (st.sc_state x) a) (hos : st'.os = st.os)
    (hsc : ∀ y, st'.sc_state y = if y = x then a else st.sc_state y)
    (hr : st'.resolved = st.resolved)
    (hd : st'.delivered = st.delivered) (hap : st'.appended = st.appended) :
    (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.sc_step x a) st' := by
  obtain ⟨_, _, _, _, _⟩ := st'
  simp only at hos hsc hr hd hap
  subst hos hr hd hap
  glue_mk
  refine ⟨h, ?_⟩
  intro y; rw [hsc y]; by_cases hy : y = x <;> simp [hy, Ne.symm]

/-- The `open(s)` handler's `participate()`, as a glue transition. -/
theorem tr_on_open {i : node} {x : slot} {a : scstate} (hi : ¬ fm.byz i) (ho : orch.opened st.os i x)
    (hp : ¬ sc.participating (st.sc_state x) i)
    (h : sc.participate (st.sc_state x) i a) (hos : st'.os = st.os)
    (hsc : ∀ y, st'.sc_state y = if y = x then a else st.sc_state y)
    (hr : st'.resolved = st.resolved)
    (hd : st'.delivered = st.delivered) (hap : st'.appended = st.appended) :
    (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.on_open i x a) st' := by
  obtain ⟨_, _, _, _, _⟩ := st'
  simp only at hos hsc hr hd hap
  subst hos hr hd hap
  glue_mk
  refine ⟨hi, ho, hp, h, ?_⟩
  intro y; rw [hsc y]; by_cases hy : y = x <;> simp [hy, Ne.symm]

/-- A proposer's `propose(p)`, as a glue transition. -/
theorem tr_on_propose {i : node} {x : slot} {p : proposal} {a : scstate} (hi : ¬ fm.byz i)
    (ho : orch.opened st.os i x) (hp : sc.participating (st.sc_state x) i)
    (hprop : th.is_proposer i x = true) (hnp : ∀ q, ¬ sc.proposed (st.sc_state x) i q)
    (h : sc.propose (st.sc_state x) i p a) (hos : st'.os = st.os)
    (hsc : ∀ y, st'.sc_state y = if y = x then a else st.sc_state y)
    (hr : st'.resolved = st.resolved)
    (hd : st'.delivered = st.delivered) (hap : st'.appended = st.appended) :
    (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.on_propose i x p a) st' := by
  obtain ⟨_, _, _, _, _⟩ := st'
  simp only at hos hsc hr hd hap
  subst hos hr hd hap
  glue_mk
  refine ⟨hi, ho, hp, hprop, hnp, h, ?_⟩
  intro y; rw [hsc y]; by_cases hy : y = x <;> simp [hy, Ne.symm]

/-- The finalize handler — `complete(s)` to the orchestrator and `abandon()`
to the slot, in one step — as a glue transition. -/
theorem tr_on_finalize {i : node} {x : slot} {v : pvector} {a : ostate} {b : scstate} (hi : ¬ fm.byz i)
    (ho : orch.opened st.os i x) (hf : sc.finalized (st.sc_state x) i v)
    (hnd : ∀ v', st.delivered i x v' = false)
    (hc : orch.complete st.os i x a) (hab : sc.abandon (st.sc_state x) i b) (hos : st'.os = a)
    (hsc : ∀ y, st'.sc_state y = if y = x then b else st.sc_state y)
    (hr : st'.resolved = st.resolved)
    (hd : ∀ j y w, st'.delivered j y w = (decide (j = i ∧ y = x ∧ w = v) || st.delivered j y w))
    (hap : st'.appended = st.appended) :
    (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.on_finalize i x v a b) st' := by
  obtain ⟨_, _, _, _, _⟩ := st'
  simp only at hos hsc hr hd hap
  subst hos hr hap
  glue_mk
  refine ⟨hi, ho, hf, hnd, hc, hab, ?_, ?_⟩
  · intro y; rw [hsc y]; by_cases hy : y = x <;> simp [hy, Ne.symm]
  · intro j y w; rw [hd j y w]
    by_cases h1 : j = i <;> by_cases h2 : y = x <;> by_cases h3 : w = v <;> simp [h1, h2, h3, Ne.symm]

/-- The append of a pending vector, as a glue transition. -/
theorem tr_append {i : node} {x : slot} {v : pvector} (hi : ¬ fm.byz i)
    (hdl : st.delivered i x v = true) (hna : ∀ v', st.appended i x v' = false)
    (hready : ∀ y, slot_ord.le y x → y ≠ x → st.resolved i y = true)
    (hos : st'.os = st.os) (hsc : st'.sc_state = st.sc_state)
    (hr : ∀ j y, st'.resolved j y = (decide (j = i ∧ y = x) || st.resolved j y))
    (hd : st'.delivered = st.delivered)
    (hap : ∀ j y w, st'.appended j y w = (decide (j = i ∧ y = x ∧ w = v) || st.appended j y w)) :
    (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.append i x v) st' := by
  obtain ⟨_, _, _, _, _⟩ := st'
  simp only at hos hsc hr hd hap
  subst hos hsc hd
  glue_mk
  refine ⟨hi, hdl, hna, fun y hy => hready y hy.1 hy.2, ?_, ?_⟩
  · intro j y; rw [hr j y]
    by_cases h1 : j = i <;> by_cases h2 : y = x <;> simp [h1, h2, Ne.symm]
  · intro j y w; rw [hap j y w]
    by_cases h1 : j = i <;> by_cases h2 : y = x <;> by_cases h3 : w = v <;> simp [h1, h2, h3, Ne.symm]

end Glue

/-! ## The gate -/

section Gate

open Classical

variable {slot node time : Type} [Inhabited slot] [Inhabited node] [Inhabited time]
  [slot_ord : TotalOrder slot] [time_ord : TotalOrder time] [fm : FaultModel node]
  {th : FixedSchedule.Theory slot time node}
  {st st' : FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node)}

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "gfs" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id])

/-- Split the candidate post-state into its fields, substitute the
unchanged ones, and unfold the transition to its guards and update. -/
local macro "gstruct" : tactic =>
  `(tactic| (obtain ⟨_, _, _⟩ := st'
             simp only at *
             subst_vars
             simp only [FixedSchedule.relationalTransitionSystem, FixedSchedule.Next,
               FixedSchedule.NextAct, trSimp]
             gfs))

/-- The clock's `tick` to `t`, as a gate transition. -/
theorem tr_tick {t : time} (h : TotalOrder.le st.now t) (hnow : st'.now = t)
    (ho : st'.opened = st.opened) (hc : st'.completed = st.completed) :
    (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.tick t) st' := by
  gstruct
  exact h

/-- `i`'s opening of `s`, as a gate transition. -/
theorem tr_open_slot {i : node} {s : slot} (hi : ¬ fm.byz i) (hno : st.opened i s = false)
    (hnow : TotalOrder.le (th.start_time s) st.now)
    (hbelow : ∀ s', TotalOrder.le s' s → s' ≠ s → st.opened i s' = true)
    (hgate : ∀ s', th.behind s' s = true → st.completed i s' = true)
    (hnow' : st'.now = st.now)
    (hop : ∀ j x, st'.opened j x = (decide (j = i ∧ x = s) || st.opened j x))
    (hc : st'.completed = st.completed) :
    (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.open_slot i s) st' := by
  gstruct
  refine ⟨hi, hno, hnow, hbelow, hgate, ?_⟩
  intro j x; rw [hop j x]
  by_cases h1 : j = i <;> by_cases h2 : x = s <;> simp [h1, h2, Ne.symm]

/-- `i`'s `complete(s)`, as a gate transition. -/
theorem tr_complete_slot {i : node} {s : slot} (hi : ¬ fm.byz i) (ho : st.opened i s = true)
    (hnc : st.completed i s = false) (hnow : st'.now = st.now) (hop : st'.opened = st.opened)
    (hc : ∀ j x, st'.completed j x = (decide (j = i ∧ x = s) || st.completed j x)) :
    (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.complete_slot i s) st' := by
  gstruct
  refine ⟨hi, ho, hnc, ?_⟩
  intro j x; rw [hc j x]
  by_cases h1 : j = i <;> by_cases h2 : x = s <;> simp [h1, h2, Ne.symm]

end Gate

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.tr_on_finalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.tr_on_finalize

/--
info: 'Composed.Witness.tr_open_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.tr_open_slot
