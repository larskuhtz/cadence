import Cadence.System
import Cadence.PartProjection
import Cadence.FixedSchedule.Temporal
import Cadence.Composed.GateSchedule

/-! # Composed.Schedule — the composed system's timing model, and its timed claims stated

[FixedSchedule.md](../../docs/FixedSchedule.md) §3 and §6, stage X2. The
glue ([Cadence.lean](../Cadence.lean)) at the verified instances — the gate
as its orchestrator, Chorus (with the `Mvba` model as its MVBA) as every
slot's consensus — run on one clock, with one time theory and one `Δ`, at
`δ = 0` ([GateSchedule.lean](GateSchedule.lean)). This file states the
**timing model of a composed run**, every premise a named `Prop`, and the
**five composed claims** as `Prop`-valued definitions, apart from any proof,
as [FixedSchedule/Schedule.lean](../FixedSchedule/Schedule.lean) does for
the gate.

`grep -nE '^(def|structure|abbrev|noncomputable (def|abbrev)) ' Cadence/Composed/Schedule.lean`
prints the whole list.

## The composed system

* **One fault pattern** (`fmF`): Chorus's quorum family's (`n = 3f + 1`,
  at most `f` Byzantine), which the gate and the glue are stated against
  too, so "correct" is one notion and no transport is needed.
* **The system** (`sysRTS`): the glue's transition system with the gate's
  fragment (`FixedSchedule.gateSafety`) as `orch` and Chorus's
  (`Chorus.scSafety`) as `sc`, slots the numbers `ℕ`.
* **Its parts** (`orchComponent`, `slotComponent`): the orchestrator's state
  `os`, moved by the oracle step and the `complete(s)` input, and slot `x`'s
  instance `sc_state x`, moved by its oracle step and the four inputs. Each
  part's run is the stutter lift of [PartProjection.lean](../PartProjection.lean):
  a part that stops stepping is read as one whose stutters its own contract
  allows.

## What is assumed of a composed run (`SysSync`)

* **The glue's rows** (`GlueRows`): four of the glue's handlers fire within
  `δ` of the later of their gates and GST, the timed form of the glue's
  fairness; at the schedule's `δ = 0` each runs, after GST, with the event
  it handles, as the paper's do, and before GST by GST.
  The fifth, the decline, is stated by its effect: by the later of GST and
  the slot's deadline, every correct validator has opened the slot or
  declined it. Every gate reads only the acting validator's own state and
  the outputs it handles.
* **The gate meets its timing model** (`OrchAdmissible`): the orchestrator's
  part is admissible for `FixedSchedule.gateTemporal`.
* **Each started slot's Chorus meets its timing model** (`SlotAdmissible`):
  once a correct validator participates in slot `x` or has declined it, the
  slot's part is admissible for `Chorus.chorusTemporal`, at the schedule's
  family schedule.

Censorship resistance takes one premise more, (P-incl) on every started
slot's part (`SlotInclusive`): a chunk due by the deadline at a
participating validator is recorded, the paper's "by the deadline" read
inclusively ([Premises.md](../../docs/Premises.md) §4.8).

The caller conditions of either side are **not** premises: Chorus's (C1,
C2, Δ-synchronized participation and declining, participation or decline
by `T_s`) and the gate's ((R-tot), (R-fin)) are discharged in
[Corollary4.lean](Corollary4.lean).

## The claims

* `Corollary4Claim` — Corollary 4 (`cor:chorus-correctness-within-cadence`),
  on a fixed schedule;
* `BoundedConcurrencyClaim` — Lemma 5 (`lemma:cadence-bounded-concurrency`)
  at `𝓑 = B`;
* `LivenessClaim` — Liveness (Definition 2 (`def:liveness`)) in the fixed
  schedule's form: every slot is in every correct log by `T_s + Λ`;
* `RecoveryClaim` — `Λ`-Recovery of the composed system;
* `CensorshipClaim` — Censorship resistance (Definition 3
  (`def:censorship-resistance`)) with grace period `c = Λ`. -/

namespace Composed

open Cadence
open scoped Cadence.Timed

attribute [local instance] FixedSchedule.natSlotOrder

/-! ## The glue's transitions, read on the two sub-protocol states -/

section Glue

open Classical

variable {slot node pvector proposal ostate scstate time : Type}
  [Inhabited slot] [Inhabited node] [Inhabited pvector] [Inhabited proposal] [Inhabited ostate]
  [Inhabited scstate] [Inhabited time] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [fm : FaultModel node] [orch : OrchestratorSafety node slot ostate time fm.byz]
  [sc : SlotConsensusSafety slot node proposal pvector scstate fm.byz]
  {th : Cadence.Theory slot node pvector proposal ostate scstate time}
  {st st' : Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time)}

/-- Expose one glue action's transition body. -/
local macro "glue_tr" h:ident : tactic =>
  `(tactic| (simp only [Cadence.relationalTransitionSystem, Cadence.Next, Cadence.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "glue_field_simp" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id] at *)

set_option maxHeartbeats 2000000 in
/-- The orchestrator's oracle step is a step of its contract, and sets `os`. -/
theorem orch_step_os {a : ostate}
    (htr : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.orch_step a) st') :
    orch.step st.os a ∧ st'.os = a := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  assumption

set_option maxHeartbeats 2000000 in
/-- Slot `x`'s oracle step is a step of its contract, and sets `sc_state x`. -/
theorem sc_step_sc {x : slot} {a : scstate}
    (htr : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.sc_step x a) st') :
    sc.step (st.sc_state x) a ∧ ∀ y, st'.sc_state y = if y = x then a else st.sc_state y := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun y => by rcases eq_or_ne y x with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_open` gives slot `x`'s instance the `participate()` input. -/
theorem on_open_sc {i : node} {x : slot} {a : scstate}
    (htr : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.on_open i x a) st') :
    sc.participate (st.sc_state x) i a ∧ ∀ y, st'.sc_state y = if y = x then a else st.sc_state y := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun y => by rcases eq_or_ne y x with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_propose` gives slot `x`'s instance the `propose(p)` input. -/
theorem on_propose_sc {i : node} {x : slot} {p : proposal} {a : scstate}
    (htr : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.on_propose i x p a) st') :
    sc.propose (st.sc_state x) i p a ∧ ∀ y, st'.sc_state y = if y = x then a else st.sc_state y := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun y => by rcases eq_or_ne y x with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_deadline` gives slot `x`'s instance the `decline()` input. -/
theorem on_deadline_sc {i : node} {x : slot} {a : scstate}
    (htr : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.on_deadline i x a) st') :
    sc.decline (st.sc_state x) i a ∧ ∀ y, st'.sc_state y = if y = x then a else st.sc_state y := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, fun y => by rcases eq_or_ne y x with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- `on_finalize` gives the orchestrator `complete(s)` and slot `x`'s
instance `abandon()`, in one step. -/
theorem on_finalize_eff {i : node} {x : slot} {v : pvector} {a : ostate} {b : scstate}
    (htr : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.on_finalize i x v a b) st') :
    orch.complete st.os i x a ∧ sc.abandon (st.sc_state x) i b ∧ st'.os = a ∧
      ∀ y, st'.sc_state y = if y = x then b else st.sc_state y := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  exact ⟨‹_›, ‹_›, fun y => by rcases eq_or_ne y x with h | h <;> simp [h, Ne.symm]⟩

set_option maxHeartbeats 2000000 in
/-- The glue starts its sub-protocols in the configured initial states. -/
theorem glue_init
    (hi : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).init th st) :
    st.os = th.orch_init_state ∧ st.sc_state = th.sc_init_state := by
  simp only [Cadence.relationalTransitionSystem, Cadence.Init, Cadence.initializer.ext.tr] at hi
  subst_vars
  glue_field_simp

/-- The glue's labels that move the orchestrator: its oracle step, and the
`complete(s)` input the finalize handler gives it. -/
def OrchLabel : Cadence.Label slot node pvector proposal ostate scstate time → Prop
  | .orch_step _ => True
  | .on_finalize _ _ _ _ _ => True
  | _ => False

/-- **The orchestrator is a component of the glue**: its state is `os`; the
oracle step and the `complete(s)` input are its transitions, and every other
step of the glue leaves it alone. -/
noncomputable def orchComponent (th : Cadence.Theory slot node pvector proposal ostate scstate time) :
    Component (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time) th
      (contractRTS orch.toTransitionSystemSafety) () where
  proj st := st.os
  isSub := OrchLabel
  init s ha hi := ⟨trivial, by rw [(glue_init hi).1]; exact ha.1⟩
  frame s l s' htr hl := by
    cases l with
    | orch_step => exact absurd trivial hl
    | on_finalize => exact absurd trivial hl
    | sc_step => exact Cadence.sc_step.frame_os htr
    | on_open => exact Cadence.on_open.frame_os htr
    | on_propose => exact Cadence.on_propose.frame_os htr
    | on_deadline => exact Cadence.on_deadline.frame_os htr
    | append => exact Cadence.append.frame_os htr
  step s l s' htr hl := by
    cases l with
    | orch_step a =>
      obtain ⟨h, he⟩ := orch_step_os htr
      exact ⟨(), by show orch.trans s.os s'.os; rw [he]; exact orch.step_trans _ _ h⟩
    | on_finalize i x v a b =>
      obtain ⟨h, -, he, -⟩ := on_finalize_eff htr
      exact ⟨(), by show orch.trans s.os s'.os; rw [he]; exact orch.complete_trans _ _ _ _ h⟩
    | _ => exact absurd hl id

/-- The glue's labels that move slot `x`'s instance: its oracle step, and
the four inputs the handlers give it. -/
def SlotLabel (x : slot) : Cadence.Label slot node pvector proposal ostate scstate time → Prop
  | .sc_step y _ => y = x
  | .on_open _ y _ => y = x
  | .on_propose _ y _ _ => y = x
  | .on_deadline _ y _ => y = x
  | .on_finalize _ y _ _ _ => y = x
  | _ => False

/-- **Slot `x`'s instance is a component of the glue**: its state is
`sc_state x`; the oracle step and the four inputs at `x` are its
transitions (`step`, `participate`, `propose`, `decline`, `abandon`), and
every other step of the glue leaves it alone. -/
noncomputable def slotComponent (th : Cadence.Theory slot node pvector proposal ostate scstate time)
    (x : slot) :
    Component (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time) th
      (contractRTS sc.toTransitionSystemSafety) () where
  proj st := st.sc_state x
  isSub := SlotLabel x
  init s ha hi := ⟨trivial, by rw [(glue_init hi).2]; exact ha.2.1 x⟩
  frame s l s' htr hl := by
    cases l with
    | orch_step => exact congrFun (Cadence.orch_step.frame_sc_state htr) x
    | append => exact congrFun (Cadence.append.frame_sc_state htr) x
    | sc_step y a => rw [(sc_step_sc htr).2 x, if_neg (Ne.symm hl)]
    | on_open i y a => rw [(on_open_sc htr).2 x, if_neg (Ne.symm hl)]
    | on_propose i y p a => rw [(on_propose_sc htr).2 x, if_neg (Ne.symm hl)]
    | on_deadline i y a => rw [(on_deadline_sc htr).2 x, if_neg (Ne.symm hl)]
    | on_finalize i y v a b => rw [(on_finalize_eff htr).2.2.2 x, if_neg (Ne.symm hl)]
  step s l s' htr hl := by
    cases l with
    | sc_step y a =>
      cases hl
      obtain ⟨h, he⟩ := sc_step_sc htr
      exact ⟨(), by show sc.trans _ _; rw [he x, if_pos rfl]; exact sc.step_trans _ _ h⟩
    | on_open i y a =>
      cases hl
      obtain ⟨h, he⟩ := on_open_sc htr
      exact ⟨(), by show sc.trans _ _; rw [he x, if_pos rfl]; exact sc.participate_trans _ _ _ h⟩
    | on_propose i y p a =>
      cases hl
      obtain ⟨h, he⟩ := on_propose_sc htr
      exact ⟨(), by show sc.trans _ _; rw [he x, if_pos rfl]; exact sc.propose_trans _ _ _ _ h⟩
    | on_deadline i y a =>
      cases hl
      obtain ⟨h, he⟩ := on_deadline_sc htr
      exact ⟨(), by show sc.trans _ _; rw [he x, if_pos rfl]; exact sc.decline_trans _ _ _ h⟩
    | on_finalize i y v a b =>
      cases hl
      obtain ⟨-, h, -, he⟩ := on_finalize_eff htr
      exact ⟨(), by show sc.trans _ _; rw [he x, if_pos rfl]; exact sc.abandon_trans _ _ _ h⟩
    | _ => exact absurd hl id

end Glue

/-! ## The glue's rows -/

section Rows

open Classical

variable {slot node pvector proposal ostate scstate time : Type}
  [Inhabited slot] [Inhabited node] [Inhabited pvector] [Inhabited proposal] [Inhabited ostate]
  [Inhabited scstate] [Inhabited time] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [fm : FaultModel node] [orch : OrchestratorSafety node slot ostate time fm.byz]
  [sc : SlotConsensusSafety slot node proposal pvector scstate fm.byz]

/-- A state of the glue. -/
abbrev GState (slot node pvector proposal ostate scstate time : Type) :=
  Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time)

/-- A label of the glue. -/
abbrev GLabel (slot node pvector proposal ostate scstate time : Type) :=
  Cadence.Label slot node pvector proposal ostate scstate time

/-- `on_open`'s gate (Algorithm 1, line 17 (`line:participate`)): `i` has
opened `x` and does not yet participate in it. -/
def openGate (i : node) (x : slot) (st : GState slot node pvector proposal ostate scstate time) : Prop :=
  orch.opened st.os i x ∧ ¬ sc.participating (st.sc_state x) i

variable (pvector) in
/-- `on_propose`'s gate (Algorithm 1, lines 18–19
(`line:proposer-check`–`line:propose`)): `i` has opened `x`, participates in
it, is one of its proposers and has not proposed. -/
def proposeGate (th : Cadence.Theory slot node pvector proposal ostate scstate time) (i : node) (x : slot)
    (st : GState slot node pvector proposal ostate scstate time) : Prop :=
  orch.opened st.os i x ∧ sc.participating (st.sc_state x) i ∧ th.is_proposer i x = true ∧
    ¬ ∃ p, sc.proposed (st.sc_state x) i p

/-- `on_finalize`'s gate (Algorithm 1, line 20 (`line:upon-finalize`)): `i`
has opened `x`, its instance has finalized, and the finalization has not
been delivered. -/
def finalizeGate (i : node) (x : slot) (st : GState slot node pvector proposal ostate scstate time) : Prop :=
  orch.opened st.os i x ∧ (∃ v, sc.finalized (st.sc_state x) i v) ∧ ∀ v, st.delivered i x v = false

/-- `append`'s gate (Algorithm 1, line 24 (`line:upon-ready-to-append`)):
`i` holds a pending vector for `x`, has appended none, and every slot below
`x` is resolved. -/
def appendGate (i : node) (x : slot) (st : GState slot node pvector proposal ostate scstate time) : Prop :=
  (∃ v, st.delivered i x v = true) ∧ (∀ v, st.appended i x v = false) ∧
    ∀ y, slot_ord.le y x → y ≠ x → st.resolved i y = true

variable [LinearOrder time] [AddCommMonoid time]

/-- **The glue's rows** — each of the glue's handlers fires within `δ` of
the later of its gate opening and GST; the decline, by the later of GST and
the slot's deadline.

Every row but the decline is in the shape of the gate's and Chorus's timed
rows (`BufferedFairFamily`): every row is local, so the message part is `δ`
too and nothing is owed but the gate. Like those rows, each is measured from
the later of the clock and GST (`TLRun.ref`): a gate that opens before GST
is owed its handler by GST plus `δ`. In the paper each handler runs
atomically with the event it handles, and at the schedule's `δ = 0` the
clause says exactly that after GST; before GST it allows the handler to wait
until GST. No claim needs more: every timed claim's bound starts no earlier
than GST.

**The decline row is stated by its effect.** The decline rule
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.5) is a local step on
synchronized clocks: a correct validator that has not opened `s` when the
deadline `D_s` passes declines `s`, taking no time. Its handler `on_deadline`
reads "the deadline has passed" as the instance's own deadline marker
(Chorus's phase leaving `pre_deadline`), so the row orders the decline after
the marker at the same clock reading. The marker's own timing is part of the
slot's timing model (`SlotAdmissible`), which is asked only of a slot some
correct validator has touched; so the row is stated as what it achieves —
opened or declined by `max(GST, D_s) + δ` — rather than as a gate that would
need the marker before anyone has touched the slot. A run in which some
deadline lies before the run's start cannot meet it; the claims that need
the run to begin before slot 1 starts take `GenesisBeforeStart`. -/
structure GlueRows (th : Cadence.Theory slot node pvector proposal ostate scstate time)
    (D : slot → time) (δ : time)
    (r : TLRun (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time) th time) :
    Prop where
  /-- `S[s].participate()` upon `open(s)` (Algorithm 1, line 17 (`line:participate`)). -/
  open_ : ∀ i x, ¬ fm.byz i →
    BufferedFairFamily r δ δ (fun _ => True) (openGate i x) (fun l => ∃ a, l = .on_open i x a)
  /-- `S[s].propose(P)` by a proposer upon `open(s)` (Algorithm 1, line 19
  (`line:propose`)). -/
  propose : ∀ i x, ¬ fm.byz i →
    BufferedFairFamily r δ δ (fun _ => True) (proposeGate pvector th i x)
      (fun l => ∃ p a, l = .on_propose i x p a)
  /-- `complete(s)` and `S[s].abandon()` upon `finalize` (Algorithm 1, lines
  20–23 (`line:upon-finalize`–`line:abandon`)). -/
  finalize : ∀ i x, ¬ fm.byz i →
    BufferedFairFamily r δ δ (fun _ => True) (finalizeGate i x)
      (fun l => ∃ v a b, l = .on_finalize i x v a b)
  /-- **The decline, punctual** ([FixedSchedule.md](../../docs/FixedSchedule.md)
  §2.5): by `max(GST, D_s) + δ` every correct validator has opened `s` or
  declined it. -/
  decline : ∀ i x, ¬ fm.byz i →
    ∃ m, r.clk m ≤ max r.gst (D x) + δ ∧
      (orch.opened (r.at' m).os i x ∨ sc.declined ((r.at' m).sc_state x) i)
  /-- The append (Algorithm 1, lines 24–26
  (`line:upon-ready-to-append`–`line:pending-remove`)). -/
  append : ∀ i x, ¬ fm.byz i →
    BufferedFairFamily r δ δ (fun _ => True) (appendGate i x) (fun l => ∃ v, l = .append i x v)

end Rows

section Config

open Classical ByzNodeSet

variable {merkle_root view Phase PathChoice : Type}
  [Inhabited merkle_root] [Inhabited view] [Inhabited Phase] [Inhabited PathChoice]
  [vord : TotalOrderWithMinimum view]
  [Phase_Enum : Chorus.Phase_EnumClass Phase] [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]
  (n f : Nat) (hf : n = 3 * f + 1)
  (is_byz : Fin n → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)
  [node_inhabited : Inhabited (Fin n)]
  {time : Type} [LinearOrder time] [Inhabited time]

/-- The quorum family. -/
local notation "nsetF" => byzNodeSetFin n f hf is_byz hbyz
/-- Its counting facts. -/
local notation "cntF" => Cadence.byzNodeSetFin_counting n f hf is_byz hbyz

/-- **The system's fault model**: one fault pattern, Chorus's. -/
@[implicit_reducible]
def fmF : FaultModel (Fin n) := ⟨fun i => (nsetF).is_byz i = true⟩

/-- A slot instance's state. -/
abbrev SlotSt (merkle_root view Phase PathChoice : Type) (n : Nat) :=
  Chorus.SlotState ℕ (Fin n) (ByzNSet n) merkle_root view Phase PathChoice

/-- The orchestrator's state: the gate's, with numbered slots. -/
abbrev OrchSt (time : Type) (n : Nat) := FixedSchedule.GState time (Fin n)

/-- The Chorus configuration. -/
abbrev ChorusTh (merkle_root view Phase PathChoice : Type) (n : Nat) :=
  Chorus.Theory ℕ (Fin n) (ByzNSet n) merkle_root
    (Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view))
    (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root)
    (Mvba.Msg view (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root)) Phase PathChoice

/-- The MVBA configuration. -/
abbrev MvbaTh (merkle_root view : Type) (n : Nat) :=
  Mvba.Theory (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view

/-- The slot-consensus fragment at the system's configuration. -/
noncomputable abbrev SC (thS : ChorusTh merkle_root view Phase PathChoice n) (thM : MvbaTh merkle_root view n) :=
  Chorus.scSafety (slot := ℕ) (nset := nsetF) (cnt := cntF) thS thM

/-- The orchestrator fragment at the system's configuration: the gate's. -/
noncomputable abbrev OS (thO : FixedSchedule.Theory ℕ time (Fin n)) :=
  FixedSchedule.gateSafety (fm := fmF n f hf is_byz hbyz) thO

/-- **The composed system**: the glue at the gate and Chorus. -/
noncomputable abbrev sysRTS (thO : FixedSchedule.Theory ℕ time (Fin n))
    (thS : ChorusTh merkle_root view Phase PathChoice n) (thM : MvbaTh merkle_root view n) :=
  @Cadence.relationalTransitionSystem ℕ (Fin n) (ℕ × (Fin n → Option merkle_root)) merkle_root
    (OrchSt time n) (SlotSt merkle_root view Phase PathChoice n) time
    _ _ _ _ _ _ _ FixedSchedule.natSlotOrder _ (fmF n f hf is_byz hbyz)
    (OS n f hf is_byz hbyz thO) (SC n f hf is_byz hbyz thS thM)

/-- The glue's configuration at the system's instances. -/
abbrev GTheory (merkle_root view Phase PathChoice time : Type) (n : Nat) :=
  Cadence.Theory ℕ (Fin n) (ℕ × (Fin n → Option merkle_root)) merkle_root
    (OrchSt time n) (SlotSt merkle_root view Phase PathChoice n) time

/-- A labelled timed run of the composed system: the object every premise
below is about. The clock is the run's. -/
abbrev TSysRun (thO : FixedSchedule.Theory ℕ time (Fin n))
    (thS : ChorusTh merkle_root view Phase PathChoice n) (thM : MvbaTh merkle_root view n)
    (thG : GTheory merkle_root view Phase PathChoice time n) :=
  TLRun (sysRTS n f hf is_byz hbyz thO thS thM) thG time

/-- The orchestrator, as a component of the composed system. -/
noncomputable abbrev orchC (thO : FixedSchedule.Theory ℕ time (Fin n))
    (thS : ChorusTh merkle_root view Phase PathChoice n) (thM : MvbaTh merkle_root view n)
    (thG : GTheory merkle_root view Phase PathChoice time n) :=
  orchComponent (slot_ord := FixedSchedule.natSlotOrder) (fm := fmF n f hf is_byz hbyz)
    (orch := OS n f hf is_byz hbyz thO) (sc := SC n f hf is_byz hbyz thS thM) thG

/-- Slot `x`'s instance, as a component of the composed system. -/
noncomputable abbrev slotC (thO : FixedSchedule.Theory ℕ time (Fin n))
    (thS : ChorusTh merkle_root view Phase PathChoice n) (thM : MvbaTh merkle_root view n)
    (thG : GTheory merkle_root view Phase PathChoice time n) (x : ℕ) :=
  slotComponent (slot_ord := FixedSchedule.natSlotOrder) (fm := fmF n f hf is_byz hbyz)
    (orch := OS n f hf is_byz hbyz thO) (sc := SC n f hf is_byz hbyz thS thM) thG x

/-- **The gate meets its timing model** — the orchestrator's part of the run
is admissible for the gate's temporal instance.

The part's run is the stutter lift of [PartProjection.lean](../PartProjection.lean):
the run's states, clock and GST, every composed step that is a transition of
the orchestrator contract counted as one of the orchestrator's.
`FixedSchedule.Admissible` is `FixedSchedule.gateTemporal`'s `Admissible`
field by definition, so this is the contract's premise, restated nowhere: a
labelling of the part by the gate's own labels with punctual openings
(P-open) and the gate's clock the run's
([Premises.md](../../docs/Premises.md) §10.3). -/
def OrchAdmissible
    {thO : FixedSchedule.Theory ℕ time (Fin n)}
    {thS : ChorusTh merkle_root view Phase PathChoice n} {thM : MvbaTh merkle_root view n}
    {thG : GTheory merkle_root view Phase PathChoice time n}
    (r : TSysRun n f hf is_byz hbyz thO thS thM thG) : Prop :=
  ∃ p : (stutterComp (orchC n f hf is_byz hbyz thO thS thM thG)).Projection
      (liftRun (orchC n f hf is_byz hbyz thO thS thM thG) r).toLRun,
    FixedSchedule.Admissible (fm := fmF n f hf is_byz hbyz) thO (partRun p)

variable [AddCommMonoid time] {vfin : ViewOrderEnum view vord}

/-- **Each started slot's Chorus meets its timing model** — once a correct
validator participates in slot `x` or has declined it, that slot's part of
the run is admissible for Chorus's temporal instance.

The part's run is the stutter lift, as for the orchestrator.
`Chorus.Admissible` is `Chorus.chorusTemporal`'s `Admissible` field by
definition, at the schedule's family schedule: (F-justice) on Chorus's
honest actions, the MVBA meeting its module, the certificate bridge and the
timed rows ([Premises.md](../../docs/Premises.md) §3–§5). Under the glue's
decline row every slot is touched by every correct validator, so the guard
selects every slot; it is there because the premise is about a slot's
consensus that has been started. -/
def SlotAdmissible (sch : GateSchedule view time vfin)
    {thO : FixedSchedule.Theory ℕ time (Fin n)}
    {thS : ChorusTh merkle_root view Phase PathChoice n} {thM : MvbaTh merkle_root view n}
    {thG : GTheory merkle_root view Phase PathChoice time n}
    (r : TSysRun n f hf is_byz hbyz thO thS thM thG) : Prop :=
  ∀ x, (∃ k i, ¬ (fmF n f hf is_byz hbyz).byz i ∧
      ((SC n f hf is_byz hbyz thS thM).participating ((r.at' k).sc_state x) i ∨
        (SC n f hf is_byz hbyz thS thM).declined ((r.at' k).sc_state x) i)) →
    ∃ p : (stutterComp (slotC n f hf is_byz hbyz thO thS thM thG x)).Projection
        (liftRun (slotC n f hf is_byz hbyz thO thS thM thG x) r).toLRun,
      Chorus.Admissible (nset := nsetF) (cnt := cntF) sch.toFamilySchedule (partRun p)

/-- **The whole of what is assumed of a composed run**: the glue's rows, the
gate's timing model on its part, and Chorus's on every started slot's
part. -/
def SysSync (sch : GateSchedule view time vfin)
    {thO : FixedSchedule.Theory ℕ time (Fin n)}
    {thS : ChorusTh merkle_root view Phase PathChoice n} {thM : MvbaTh merkle_root view n}
    {thG : GTheory merkle_root view Phase PathChoice time n}
    (r : TSysRun n f hf is_byz hbyz thO thS thM thG) : Prop :=
  GlueRows (slot_ord := FixedSchedule.natSlotOrder) (fm := fmF n f hf is_byz hbyz)
      (orch := OS n f hf is_byz hbyz thO) (sc := SC n f hf is_byz hbyz thS thM) thG sch.D sch.δ r ∧
    OrchAdmissible n f hf is_byz hbyz r ∧ SlotAdmissible n f hf is_byz hbyz sch r

/-- **Each started slot's chunks are on time by the deadline** — (P-incl),
Chorus's `DeadlineInclusive`, on every started slot's part of the run
([Premises.md](../../docs/Premises.md) §4.8).

Read through every labelling of the part: `DeadlineInclusive` speaks only
of a run's states and clocks, so this is that premise about the part's own
states and clocks, restated nowhere. Used only by censorship resistance:
it is the paper's "by the deadline" read inclusively. -/
def SlotInclusive (sch : GateSchedule view time vfin)
    {thO : FixedSchedule.Theory ℕ time (Fin n)}
    {thS : ChorusTh merkle_root view Phase PathChoice n} {thM : MvbaTh merkle_root view n}
    {thG : GTheory merkle_root view Phase PathChoice time n}
    (r : TSysRun n f hf is_byz hbyz thO thS thM thG) : Prop :=
  ∀ x, (∃ k i, ¬ (fmF n f hf is_byz hbyz).byz i ∧
      ((SC n f hf is_byz hbyz thS thM).participating ((r.at' k).sc_state x) i ∨
        (SC n f hf is_byz hbyz thS thM).declined ((r.at' k).sc_state x) i)) →
    ∀ (p : (stutterComp (slotC n f hf is_byz hbyz thO thS thM thG x)).Projection
        (liftRun (slotC n f hf is_byz hbyz thO thS thM thG x) r).toLRun)
      (r' : Chorus.TChorusRun (nset := nsetF) thS thM time),
      (∀ k, r'.at' k = ((partRun p).at' k).2) → (∀ k, r'.clk k = (partRun p).clk k) →
      Chorus.DeadlineInclusive (nset := nsetF) (sch.toFamilySchedule.at x) r'

/-! ## The composed claims, stated

Five `Prop`-valued definitions, asserted nowhere; the proofs are in
[Corollary4.lean](Corollary4.lean), [Concurrency.lean](Concurrency.lean),
[Liveness.lean](Liveness.lean) and [Censorship.lean](Censorship.lean).
Chorus enters at the system's configuration (`Cadence.chorusTheory`,
`Cadence.mvbaTheory`), as its contract instance `Chorus.chorusWithTotality`
is stated there. `T_s` is `max(GST, D_s)`, the time from which the network
is synchronous for slot `s`. -/

section Claims

variable [IsOrderedCancelAddMonoid time] [Archimedean time]
  {is_proposer : Fin n → Bool} {well_encoded : merkle_root → Bool}
  {mvba_init_state : Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view)}
  {mvalid : MetaBlock (Fin n) merkle_root → Bool} {mleader : view → Fin n → Bool}

/-- **Corollary 4 (`cor:chorus-correctness-within-cadence`), the claim**, on a
fixed schedule: "When run within Cadence, Chorus is a correct implementation
of the slot consensus primitive." With a gate `B` slots wide and τ-spaced
starting times: in every composed run that meets the timing model
(`SysSync`), every slot's Chorus part meets every condition Chorus's
contract instance (`Chorus.chorusWithTotality`) takes from its caller —
Δ-synchronized participation (Definition 5
(`def:delta-synchronized-participation`)), Δ-synchronized declining
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.2), no abandonment
before finalizing (C1), no start before `D − Δ` (C2) — and every correct
validator participates in the slot or has declined it by `T_x` (§2.5,
§4.3), the antecedent of `bounded_finalization`. So Chorus's timed claims
hold of every slot with no caller premise left
(`corollary4_finalization`, `corollary4_totality`,
`corollary4_bounded_termination`). The run need not begin before slot 1
starts: no conclusion here needs it. -/
def Corollary4Claim (sch : GateSchedule view time vfin)
    (thO : FixedSchedule.Theory ℕ time (Fin n))
    (hprop : ∃ J, is_proposer J = true)
    (hrot : Mvba.LeaderRotation (nset := nsetF) vfin sch.mvba.k
      (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader)) : Prop :=
  FixedSchedule.GateWidth sch.B thO → FixedSchedule.StartTimes sch.start₀ sch.τ thO →
  ∀ (thG : GTheory merkle_root view Phase PathChoice time n)
    (r : TSysRun n f hf is_byz hbyz thO
      (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
        well_encoded mvba_init_state)
      (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader) thG),
    SysSync n f hf is_byz hbyz sch r →
    ∀ x (ps : (stutterComp (slotC n f hf is_byz hbyz thO _ _ thG x)).Projection
        (liftRun (slotC n f hf is_byz hbyz thO _ _ thG x) r).toLRun),
      let CWT := Chorus.chorusWithTotality (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice)
        (is_proposer := is_proposer) (well_encoded := well_encoded) (mvba_init_state := mvba_init_state)
        (mvalid := mvalid) (mleader := mleader) n f hf is_byz hbyz sch.toFamilySchedule hprop vfin hrot
      let SCI := SC n f hf is_byz hbyz
        (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
          well_encoded mvba_init_state)
        (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader)
      CWT.SyncParticipation (partRun ps) ∧
      CWT.SyncDeclining (partRun ps) ∧
      (∀ i, ¬ (nsetF).is_byz i = true → ∀ k,
        SCI.abandoned ((partRun ps).at' k) i → ∃ V, SCI.finalized ((partRun ps).at' k) i V) ∧
      (∀ k i, ¬ (nsetF).is_byz i = true → SCI.participating ((partRun ps).at' k) i →
        CWT.deadline (SCI.tag ((partRun ps).at' k)) ≤ (partRun ps).clk k + CWT.Δ) ∧
      (∀ i, ¬ (nsetF).is_byz i = true →
        (partRun ps).byTime (max r.gst (CWT.deadline x))
          (fun st => SCI.participating st i ∨ SCI.declined st i))

/-- **Liveness of the composed system on a fixed schedule, the claim**
([FixedSchedule.md](../../docs/FixedSchedule.md) §3; Definition 2
(`def:liveness`)): with a gate `B` slots wide, τ-spaced starting times and a
run that does not begin after slot 1 starts, in every composed run that
meets the timing model, every slot `s` has a vector of slot `s` in every
correct validator's local log by `T_s + Λ`, `T_s = max(GST, D_s)`. No
parameter assumption. -/
def LivenessClaim (sch : GateSchedule view time vfin) (thO : FixedSchedule.Theory ℕ time (Fin n)) :
    Prop :=
  FixedSchedule.GateWidth sch.B thO → FixedSchedule.StartTimes sch.start₀ sch.τ thO →
  FixedSchedule.GenesisBeforeStart thO →
  ∀ (thG : GTheory merkle_root view Phase PathChoice time n)
    (r : TSysRun n f hf is_byz hbyz thO
      (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
        well_encoded mvba_init_state)
      (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader) thG),
    SysSync n f hf is_byz hbyz sch r →
    ∀ s i, ¬ (fmF n f hf is_byz hbyz).byz i →
      ∃ m v, r.clk m ≤ max r.gst (sch.D s) + sch.Λ ∧ (r.at' m).appended i s v = true ∧
        (SC n f hf is_byz hbyz
          (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
            well_encoded mvba_init_state)
          (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader)).slot_of v = s

/-- **`Λ`-Recovery of the composed system, the claim**
([FixedSchedule.md](../../docs/FixedSchedule.md) §3, §4.4; the paper's
counterpart is Lemma 16 (`lemma:conductor-recovery`)): under the one
parameter assumption, every slot whose starting time is at least `GST + Λ`
is opened, and its instance participated in, by every correct validator by
its starting time. -/
def RecoveryClaim (sch : GateSchedule view time vfin) (thO : FixedSchedule.Theory ℕ time (Fin n)) :
    Prop :=
  FixedSchedule.GateWidth sch.B thO → FixedSchedule.StartTimes sch.start₀ sch.τ thO →
  FixedSchedule.GenesisBeforeStart thO → ParamAssumption sch →
  ∀ (thG : GTheory merkle_root view Phase PathChoice time n)
    (r : TSysRun n f hf is_byz hbyz thO
      (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
        well_encoded mvba_init_state)
      (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader) thG),
    SysSync n f hf is_byz hbyz sch r →
    ∀ s, r.gst + sch.Λ ≤ thO.start_time s →
      ∀ i, ¬ (fmF n f hf is_byz hbyz).byz i →
        ∃ m, r.clk m ≤ thO.start_time s ∧ (OS n f hf is_byz hbyz thO).opened (r.at' m).os i s ∧
          (SC n f hf is_byz hbyz
            (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
              well_encoded mvba_init_state)
            (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader)).participating
            ((r.at' m).sc_state s) i

/-- **`Λ`-Censorship resistance of the composed system, the claim**
(Definition 3 (`def:censorship-resistance`),
[FixedSchedule.md](../../docs/FixedSchedule.md) §3 with `c = Λ`). Over the
premises of `RecoveryClaim`, with (P-incl) on every started slot
(`SlotInclusive`) and a well-encoded root available to a correct proposer:
for every slot `s` whose starting time is at least `GST + Λ` and every
correct proposer `j` of `s`, `j` proposes some `P`, and every correct
validator appends, by `T_s + Λ`, a vector `V` with `V.slot = s` and
`V[j] = P`. The glue's proposer assignment is Chorus's by construction
(`is_proposer j` for every slot), so no tie between the two is assumed. -/
def CensorshipClaim (sch : GateSchedule view time vfin) (thO : FixedSchedule.Theory ℕ time (Fin n)) :
    Prop :=
  FixedSchedule.GateWidth sch.B thO → FixedSchedule.StartTimes sch.start₀ sch.τ thO →
  FixedSchedule.GenesisBeforeStart thO → ParamAssumption sch →
  (∃ m, well_encoded m = true) →
  ∀ (o : OrchSt time n) (sci : ℕ → SlotSt merkle_root view Phase PathChoice n)
    (r : TSysRun n f hf is_byz hbyz thO
      (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
        well_encoded mvba_init_state)
      (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader) ⟨fun j _ => is_proposer j, o, sci⟩),
    SysSync n f hf is_byz hbyz sch r → SlotInclusive n f hf is_byz hbyz sch r →
    ∀ s, r.gst + sch.Λ ≤ thO.start_time s →
      ∀ j, ¬ (fmF n f hf is_byz hbyz).byz j → is_proposer j = true →
        ∃ P, (∃ k, (SC n f hf is_byz hbyz
            (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
              well_encoded mvba_init_state)
            (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader)).proposed ((r.at' k).sc_state s) j P) ∧
          ∀ i, ¬ (fmF n f hf is_byz hbyz).byz i →
            ∃ m v, r.clk m ≤ max r.gst (sch.D s) + sch.Λ ∧ (r.at' m).appended i s v = true ∧
              (SC n f hf is_byz hbyz
                (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
                  well_encoded mvba_init_state)
                (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader)).slot_of v = s ∧
              (SC n f hf is_byz hbyz
                (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer
                  well_encoded mvba_init_state)
                (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader)).includes v j P

end Claims

/-- **Lemma 5 (`lemma:cadence-bounded-concurrency`), the claim, at `𝓑 = B`**:
with a gate `B` slots wide, at every reachable state of the composed system
no correct validator participates in `B + 1` distinct unfinished (not
abandoned) slot instances. A state property: no run premise and no caller
condition, and nothing about when the run begins. -/
def BoundedConcurrencyClaim (B : ℕ) (thO : FixedSchedule.Theory ℕ time (Fin n)) : Prop :=
  FixedSchedule.GateWidth B thO →
  ∀ (thS : ChorusTh merkle_root view Phase PathChoice n) (thM : MvbaTh merkle_root view n)
    (thG : GTheory merkle_root view Phase PathChoice time n)
    (st : GState ℕ (Fin n) (ℕ × (Fin n → Option merkle_root)) merkle_root
      (OrchSt time n) (SlotSt merkle_root view Phase PathChoice n) time),
    (sysRTS n f hf is_byz hbyz thO thS thM).reachable thG st →
    ∀ i, ¬ (fmF n f hf is_byz hbyz).byz i →
      ¬ ∃ g : Fin (B + 1) → ℕ, Function.Injective g ∧
        ∀ k, (SC n f hf is_byz hbyz thS thM).participating (st.sc_state (g k)) i ∧
          ¬ (SC n f hf is_byz hbyz thS thM).abandoned (st.sc_state (g k)) i

end Config

end Composed

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'Composed.orchComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.orchComponent

/--
info: 'Composed.slotComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.slotComponent
