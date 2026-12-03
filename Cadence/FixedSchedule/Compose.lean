import Cadence.FixedSchedule

/-! # FixedSchedule ⊨ OrchestratorSafety

Plain-Lean theorems connecting the gate model
([FixedSchedule.lean](../FixedSchedule.lean)) to the orchestrator contract
of [Interfaces.lean](../Interfaces.lean), the state-level fragment of
Module 2 (`mod:orchestrator_2`). Everything here rests on the per-VC
theorems the model's `#gen_theorems` persisted, composed by induction over
the generated `RelationalTransitionSystem.reachable` relation into

> **`FixedSchedule.invariants_of_reachable`** — every reachable state of the
> gate model satisfies its assembled `Invariants` conjunction —

and one named **`FixedSchedule.reachable_<property>`** projection per
conjunct, both emitted by `#gen_composition`.

## What is established

* **`FixedSchedule.orchestratorSafety`** — `FixedSchedule ⊨
  OrchestratorSafety`: for every theory of the gate model (the slots'
  starting times, the gate relation, the initial clock value), the model's
  own transition system (its `init`, its `next`, its `reachable`, the
  `complete_slot` action as the `complete(s)` input) is an instance of the
  state-level orchestrator contract, with every field proven. The closure
  fields are the reachability constructors. The observables' monotonicity,
  the frame of `completed` under internal steps and the initial values come
  from Veil's generated step lemmas; the effect and the frame of `complete`
  from `complete_slot`'s transition body. Integrity's timing half is `safety
  [opened_after_start]`. Monotonicity and `no_skip` both come from `safety
  [opened_prefix_closed]`: a correct validator's opened slots are closed
  downwards, so no reachable state has a slot below an opened one that is
  not opened, and a validator that has opened a slot has opened every
  smaller one.
* **`FixedSchedule.orchestrator_of_temporal`** — that the *only* thing
  between the proven fragment and the full `Orchestrator` contract is an
  instance of `OrchestratorTemporal` at that fragment, and
  `orchestrator_of_temporal_toSafety`, that the join hands back exactly the
  fragment. The instance is proven, `FixedSchedule.gateTemporal`
  ([Temporal.lean](Temporal.lean)), and `FixedSchedule.gateFull` is the
  join.

The instance holds for every gate relation: the model assumes nothing about
`behind`, and the contract's fragment has no field that reads it. The
contract's temporal level (`OrchestratorTemporal`: Totality, Boundedness,
Recovery) is a class over this instance, with the timed claims at numbered
slots ([Schedule.lean](Schedule.lean)).

This file is beside [Composition.lean](../Composition.lean), which holds
the glue's reachability induction, and imports neither it nor the glue: the
gate model stays build-independent of the models it sits beside. -/

/- Maintainer notes. The generated VC theorems and `relationalTransitionSystem`
are elaborated under `open Classical` without `DecidableEq` binders, so every
decidability instance in them is `Classical.propDecidable`. This file works
in the same instance regime, and never applies a generated VC theorem by
hand: `#gen_composition` extracts the canonical instantiation from the
module's own `relationalTransitionSystem` (see [CLAUDE.md](../../CLAUDE.md),
"Hard rules", and the header of [Composition.lean](../Composition.lean)).
The two facts about the single action `complete_slot` (`complete_effect_tr`,
`complete_frame_other`) unfold its transition body with the `gate_tr` and
`gate_field_simp` macros, neither of which names an action.
[CompositionContracts.md](../../docs/CompositionContracts.md) §4 has the
three sources of a two-state fact and when each applies. -/

open Veil

namespace FixedSchedule
open Classical

variable {slot time node : Type}
  [Inhabited slot] [Inhabited time] [Inhabited node]
  [TotalOrder slot] [TotalOrder time] [fm : FaultModel node]

/-! Every reachable state of the gate model satisfies the assembled
invariant clump, for every fault model and every theory, plus one named
`reachable_<property>` projection per conjunct. Emitted by Veil from the
per-action preservation lemmas `#gen_theorems` persisted in
[FixedSchedule.lean](../FixedSchedule.lean). -/
#gen_composition FixedSchedule

/-! ### FixedSchedule ⊨ OrchestratorSafety -/

/-- The abstract field representation of the gate model's state, at the
canonical `Classical` instances. -/
local macro "afr%" f:ident : term =>
  `(@FixedSchedule.instAbstractFieldRepresentation slot time node
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b))
    $f)

/-- The model's `opened` relation, read at the canonical representation:
the contract's `open(s)` observable. -/
noncomputable abbrev Opened (st : FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node))
    (i : node) (s : slot) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% FixedSchedule.State.Label.opened) st.opened i s = true

/-- The model's `completed` relation: the contract's record of the
`complete(s)` input. -/
noncomputable abbrev Completed (st : FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node))
    (i : node) (s : slot) : Prop :=
  @Veil.FieldRepresentation.get _ _ _ (afr% FixedSchedule.State.Label.completed) st.completed i s = true

/-- The model's clock `now`: the contract's `clock`. -/
noncomputable abbrev Clock (st : FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node)) : time :=
  @Veil.FieldRepresentation.get _ _ _ (afr% FixedSchedule.State.Label.now) st.now

/-- The labels of the `complete(s)` input; every other label is an internal
step of the orchestrator. -/
def Label.isComplete : FixedSchedule.Label slot time node → Prop
  | .complete_slot _ _ => True
  | _ => False

/-- Expose one action's pre-computed transition body: dispatch the label,
then rewrite the derived transition to `<action>.ext.tr` and unfold it with
Veil's `trSimp` set. -/
local macro "gate_tr" h:ident : tactic =>
  `(tactic| (simp only [FixedSchedule.relationalTransitionSystem, FixedSchedule.Next,
               FixedSchedule.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair at the canonical
(functional) representation, in every hypothesis and the goal. -/
local macro "gate_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [Opened, Completed, Clock,
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at *)

section StepFacts
variable {th : FixedSchedule.Theory slot time node}
  {st st' : FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node)}

/-- An `open(s)` output stands across every action: the generated
whole-system monotonicity lemma of `opened`. -/
theorem opened_mono_tr {l : FixedSchedule.Label slot time node}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st l st')
    (j : node) (s0 : slot) (h : Opened st j s0) : Opened st' j s0 :=
  FixedSchedule.opened.mono htr j s0 h

/-- A `complete(s)` record stands across every action: the generated
whole-system monotonicity lemma of `completed`. -/
theorem completed_mono_tr {l : FixedSchedule.Label slot time node}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st l st')
    (j : node) (s0 : slot) (h : Completed st j s0) : Completed st' j s0 :=
  FixedSchedule.completed.mono htr j s0 h

/-- Internal steps leave `completed` untouched: the generated per-action
frame lemma of each internal action. -/
theorem completed_frame_internal {l : FixedSchedule.Label slot time node}
    (hl : ¬ Label.isComplete l)
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st l st')
    (j : node) (s0 : slot) : Completed st' j s0 ↔ Completed st j s0 := by
  cases l with
  | complete_slot => exact (hl trivial).elim
  | tick => simp only [Completed, FixedSchedule.tick.frame_completed htr]
  | open_slot => simp only [Completed, FixedSchedule.open_slot.frame_completed htr]

/-- `complete(s)` at `i` records nothing but `(i, s)`. -/
theorem complete_frame_other {i : node} {s : slot}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.complete_slot i s) st')
    (j : node) (s0 : slot) (hne : j ≠ i ∨ s0 ≠ s) : Completed st' j s0 ↔ Completed st j s0 := by
  gate_tr htr; (repeat (obtain ⟨_, htr⟩ := htr)); gate_field_simp
  intro hij hs
  subst hij; subst hs
  rcases hne with h | h <;> exact absurd rfl h

/-- `complete(s)` at `i` records `(i, s)`. -/
theorem complete_effect_tr {i : node} {s : slot}
    (htr : (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.complete_slot i s) st') :
    Completed st' i s := by
  gate_tr htr; (repeat (obtain ⟨_, htr⟩ := htr)); gate_field_simp

/-- Initially nothing is opened: the generated initial-value lemma. -/
theorem init_not_opened
    (hinit : (FixedSchedule.relationalTransitionSystem slot time node).init th st)
    (i : node) (s : slot) : ¬ Opened st i s :=
  fun h => Bool.false_ne_true ((FixedSchedule.opened.init hinit i s).symm.trans h)

/-- Initially nothing is completed: the generated initial-value lemma. -/
theorem init_not_completed
    (hinit : (FixedSchedule.relationalTransitionSystem slot time node).init th st)
    (i : node) (s : slot) : ¬ Completed st i s :=
  fun h => Bool.false_ne_true ((FixedSchedule.completed.init hinit i s).symm.trans h)

end StepFacts

/-- **`FixedSchedule ⊨ OrchestratorSafety`.** For every theory `th` of the
gate model (its immutable configuration: the slots' starting times, the gate
relation `behind`, the initial clock value) and fault model `fm`, the
model's transition system is an instance of the state-level orchestrator
contract. `init` is the model's initial-state relation together with its
theory assumptions, `step` its transitions other than `complete_slot`,
`complete` the `complete_slot` action, `trans` any transition, `reachable`
its reachable set; `opened` and `completed` are the relations of those
names, `clock` is `now`. Every property field is proven — the closure
fields by the reachability constructors, the step fields by `opened_mono_tr`
and its siblings, Integrity's timing half by projecting `safety
[opened_after_start]` out of `invariants_of_reachable`, and Monotonicity
and `no_skip` by projecting `safety [opened_prefix_closed]`. -/
@[implicit_reducible]
noncomputable def orchestratorSafety (th : FixedSchedule.Theory slot time node) :
    OrchestratorSafety node slot (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node))
      time fm.byz where
  init st := (FixedSchedule.relationalTransitionSystem slot time node).assumptions th ∧
    (FixedSchedule.relationalTransitionSystem slot time node).init th st
  step st st' := ∃ l, ¬ Label.isComplete l ∧
    (FixedSchedule.relationalTransitionSystem slot time node).tr th st l st'
  complete st i s st' :=
    (FixedSchedule.relationalTransitionSystem slot time node).tr th st (.complete_slot i s) st'
  trans st st' := (FixedSchedule.relationalTransitionSystem slot time node).next th st st'
  reachable st := (FixedSchedule.relationalTransitionSystem slot time node).reachable th st
  step_trans _ _ h := ⟨h.choose, h.choose_spec.2⟩
  complete_trans _ _ _ _ h := ⟨_, h⟩
  reachable_init st h := Veil.RelationalTransitionSystem.reachable.init st h.1 h.2
  reachable_trans st st' hr hn := Veil.RelationalTransitionSystem.reachable.step st st' hr hn
  opened := Opened
  completed := Completed
  clock := Clock
  start_time := th.start_time
  opened_mono _ _ i s _ hn h := opened_mono_tr hn.choose_spec i s h
  completed_mono _ _ i s _ hn h := completed_mono_tr hn.choose_spec i s h
  complete_effect _ _ _ _ h := complete_effect_tr h
  complete_frame _ _ _ _ j s' h _ hne := complete_frame_other h j s' hne
  completed_step_frame _ _ i s h _ := completed_frame_internal h.choose_spec.1 h.choose_spec.2 i s
  init_opened _ i s h := init_not_opened h.2 i s
  init_completed _ i s h := init_not_completed h.2 i s
  integrity_timing _ hr i s hi hop := reachable_opened_after_start hr i s ⟨hi, hop⟩
  -- The premise never holds at a reachable state: `s` lies below the opened
  -- `s'`, so it is opened.
  monotonicity _ _ i s s' hr _ hi hs' hle _ hns :=
    (hns (reachable_opened_prefix_closed hr i s' s ⟨hi, hs', hle⟩)).elim
  no_skip _ hr i s s' hi hop hle := reachable_opened_prefix_closed hr i s s' ⟨hi, hop, hle⟩

/-! ### The full `Orchestrator`

`orchestratorSafety` above is proven. What lies between it and the full
`Orchestrator` (the paper's Module 2 (`mod:orchestrator_2`),
[Interfaces.lean](../Interfaces.lean)) is an instance of
**`OrchestratorTemporal … (S := orchestratorSafety th)`**, a class whose
every field is already stated over `(orchestratorSafety th).init`,
`.trans`, `.reachable` and `.opened`, so nothing is restated at the gate's
types. The instance is proven at numbered slots:
`FixedSchedule.gateTemporal` ([Temporal.lean](Temporal.lean)). -/

/-- Given a temporal level **at this fragment**, the gate is a full
`Orchestrator`. Nothing is restated to join them: the safety fields come
from `orchestratorSafety th`, the rest from `h`, and
`(orchestrator_of_temporal h).toOrchestratorSafety` is `orchestratorSafety
th` by `rfl` — so the composition consumes exactly what was proven. -/
@[implicit_reducible]
noncomputable def orchestrator_of_temporal [Add time]
    {th : FixedSchedule.Theory slot time node}
    (h : OrchestratorTemporal node slot
      (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node)) time
      fm.byz (S := orchestratorSafety th)) :
    Orchestrator node slot
      (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node)) time fm.byz :=
  { orchestratorSafety th, h with }

/-- The fragment the composition consumes is exactly the one that was
proven — the join drops nothing. -/
theorem orchestrator_of_temporal_toSafety [Add time]
    {th : FixedSchedule.Theory slot time node}
    (h : OrchestratorTemporal node slot
      (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node)) time
      fm.byz (S := orchestratorSafety th)) :
    (orchestrator_of_temporal h).toOrchestratorSafety = orchestratorSafety th := rfl

end FixedSchedule

/-! ## The pinned trust base

The instance rests on the standard Lean trio alone: the persisted VC
theorems this file composes are kernel-checked reconstructed proofs, with
**no `sorryAx`**, and the step-level contract fields are proven from Veil's
own transition definitions. A regression that reintroduces trusted SMT
below the instance (the model's sweep falling back to `veil.smt.trust
true`) fails this guard. -/

/--
info: 'FixedSchedule.orchestratorSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.orchestratorSafety

/--
info: 'FixedSchedule.orchestrator_of_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.orchestrator_of_temporal

/--
info: 'FixedSchedule.orchestrator_of_temporal_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.orchestrator_of_temporal_toSafety
