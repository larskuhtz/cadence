import Cadence.Composed.Corollary4
import Cadence.Batching

/-! # Composed.Batching — the declines of a composed run, and their range messages

[FixedSchedule.md](../../docs/FixedSchedule.md) §2.6, stage X5. The decline
of a slot `s` leaves at its deadline `D_s`, and a validator sends its
decline votes in ranges ([Batching.lean](../Batching.lean)). Here, in a
composed run that meets the timing model (`SysSync`):

* **the step that records a decline** (`run_declined_step`): a correct
  validator's decline of `x` is recorded by its own `on_deadline` for `x`,
  whose guard says it has not opened `x`; every other step of the glue
  leaves the record alone, by the contract's frames. For the glue over any
  contract instances;
* **the decline leaves at `D_s`** (`decline_window`): the decline is
  recorded at a time `t` with `D_s ≤ t ≤ max(GST, D_s)`, so at `D_s` once
  GST has passed, and before GST no later than GST, which is what the glue's
  decline row (`GlueRows.decline`) asks of the run;
* **the batching lemma at the declines** (`decline_votes_delivered`): if a
  correct validator's decline votes go on the wire by an encoding over a
  network with delivery bound `Δ` after GST, a receiver holds its decline
  vote of slot `x` no earlier than `D_x` and by `max(GST, D_x) + Δ`.

The composed witness ([Witness.lean](Witness.lean)) is a run in which no
validator declines, so it does not exercise these statements; a composed
run with a stall before GST would ([FixedSchedule.md](../../docs/FixedSchedule.md)
§9). -/

namespace Composed

open Cadence
open scoped Cadence.Timed

/-! ## The step that records a decline, for the glue over any contract instances -/

section Glue

open Classical

variable {slot node pvector proposal ostate scstate time : Type}
  [Inhabited slot] [Inhabited node] [Inhabited pvector] [Inhabited proposal] [Inhabited ostate]
  [Inhabited scstate] [Inhabited time] [slot_ord : TotalOrder slot] [time_ord : TotalOrder time]
  [fm : FaultModel node] [orch : OrchestratorSafety node slot ostate time fm.byz]
  [sc : SlotConsensusSafety slot node proposal pvector scstate fm.byz]
  {th : Cadence.Theory slot node pvector proposal ostate scstate time}
  {st st' : Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time)}

-- A copy of the file-local macro of the same name in Schedule.lean.
/-- Expose one glue action's transition body. -/
local macro "glue_tr" h:ident : tactic =>
  `(tactic| (simp only [Cadence.relationalTransitionSystem, Cadence.Next, Cadence.NextAct] at $h:ident
             simp only [trSimp] at $h:ident))

-- A copy of the file-local macro of the same name in Schedule.lean.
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
/-- `on_deadline` fires only for a slot its validator has not opened (its
guard). -/
theorem on_deadline_unopened {i : node} {x : slot} {a : scstate}
    (htr : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).tr th st
      (.on_deadline i x a) st') :
    ¬ orch.opened st.os i x := by
  glue_tr htr
  repeat (obtain ⟨_, htr⟩ := htr)
  glue_field_simp
  assumption

variable [LinearOrder time]
  {r : TLRun (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time) th time}

set_option maxHeartbeats 2000000 in
/-- **The step that records a correct validator's decline is its own
`on_deadline`**, so at that step the validator had not opened the slot.
Every other step of the glue leaves the record alone: the oracle step and
the inputs `participate()`, `propose(P)` and `abandon()` by the contract's
frames, another validator's `decline()` by `decline_frame`, and the steps
that do not touch the slot's instance by the glue's own frames. -/
theorem run_declined_step {N : Nat} {i : node} {x : slot} (hi : ¬ fm.byz i)
    (hN : ¬ sc.declined ((r.at' N).sc_state x) i)
    (hN1 : sc.declined ((r.at' (N + 1)).sc_state x) i) :
    ¬ orch.opened (r.at' N).os i x := by
  have htr := r.steps N
  -- A step that leaves slot `x`'s instance alone leaves the record alone.
  have keep : (r.at' (N + 1)).sc_state x = (r.at' N).sc_state x → False := fun he =>
    hN (he ▸ hN1)
  -- A step that gives one slot's instance a new state.
  have slot_case : ∀ {y : slot} {a : scstate},
      (∀ z, (r.at' (N + 1)).sc_state z = if z = y then a else (r.at' N).sc_state z) →
      (x = y → (sc.declined a i ↔ sc.declined ((r.at' N).sc_state x) i)) → False := by
    intro y a he hiff
    rw [he x] at hN1
    by_cases hy : x = y
    · rw [if_pos hy] at hN1
      exact hN ((hiff hy).mp hN1)
    · rw [if_neg hy] at hN1
      exact hN hN1
  generalize r.lbl N = l at htr
  cases l with
  | orch_step => exact (keep (congrFun (Cadence.orch_step.frame_sc_state htr) x)).elim
  | append => exact (keep (congrFun (Cadence.append.frame_sc_state htr) x)).elim
  | sc_step y a =>
    obtain ⟨hs, he⟩ := sc_step_sc htr
    exact (slot_case he (fun hy => by subst hy; exact sc.declined_step_frame _ _ i hs hi)).elim
  | on_open j y a =>
    obtain ⟨hs, he⟩ := on_open_sc htr
    exact (slot_case he (fun hy => by subst hy; exact sc.participate_declined_frame _ _ _ i hs hi)).elim
  | on_propose j y p a =>
    obtain ⟨hs, he⟩ := on_propose_sc htr
    exact (slot_case he (fun hy => by subst hy; exact sc.propose_declined_frame _ _ _ _ i hs hi)).elim
  | on_finalize j y v a b =>
    obtain ⟨-, hs, -, he⟩ := on_finalize_eff htr
    exact (slot_case he (fun hy => by subst hy; exact sc.abandon_declined_frame _ _ _ i hs hi)).elim
  | on_deadline j y a =>
    obtain ⟨hs, he⟩ := on_deadline_sc htr
    by_cases hj : j = i
    · subst hj
      by_cases hy : x = y
      · subst hy
        exact on_deadline_unopened htr
      · exact (slot_case he (fun h => absurd h hy)).elim
    · exact (slot_case he (fun hy => by
        subst hy; exact sc.decline_frame _ _ _ i hs hi (Ne.symm hj))).elim

end Glue

/-! ## The declines of a composed run -/

attribute [local instance] FixedSchedule.natSlotOrder

section Decline

open Classical ByzNodeSet

variable {merkle_root view Phase PathChoice : Type}
  [Inhabited merkle_root] [Inhabited view] [Inhabited Phase] [Inhabited PathChoice]
  [vord : TotalOrderWithMinimum view]
  [Phase_Enum : Chorus.Phase_EnumClass Phase] [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]
  (n f : Nat) (hf : n = 3 * f + 1)
  (is_byz : Fin n → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)
  [node_inhabited : Inhabited (Fin n)]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time]
  [IsOrderedCancelAddMonoid time]
  {vfin : ViewOrderEnum view vord}
  {thO : FixedSchedule.Theory ℕ time (Fin n)}
  {is_proposer : Fin n → Bool} {well_encoded : merkle_root → Bool}
  {mvba_init_state : Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view)}
  {mvalid : MetaBlock (Fin n) merkle_root → Bool} {mleader : view → Fin n → Bool}
  {thG : GTheory merkle_root view Phase PathChoice time n}

/-- The Chorus configuration at the system's instantiation. -/
local notation "thC" => Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice)
  is_proposer well_encoded mvba_init_state
/-- The MVBA configuration at the system's instantiation. -/
local notation "thMC" => Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader
local notation "OSI" => OS n f hf is_byz hbyz thO
local notation "SCI" => SC n f hf is_byz hbyz thC thMC
/-- The glue's slot order at the system's instances. -/
local notation "GI" => FixedSchedule.natSlotOrder

/-- **`i` declines slot `x` at time `t`** in the run: `t` is the clock at the
index where its decline is first recorded, the step at which its instance
of `x` sends its decline vote. -/
def DeclineAt (r : TSysRun n f hf is_byz hbyz thO thC thMC thG) (i : Fin n) (x : ℕ) (t : time) :
    Prop :=
  ∃ N, ¬ (SCI).declined ((r.at' N).sc_state x) i ∧ (SCI).declined ((r.at' (N + 1)).sc_state x) i ∧
    r.clk (N + 1) = t

variable {r : TSysRun n f hf is_byz hbyz thO
  (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer well_encoded
    mvba_init_state)
  (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader) thG}

variable (sch : GateSchedule view time vfin)

omit [IsOrderedCancelAddMonoid time] in
/-- **The decline of `s` leaves at `D_s`** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§2.6): in a composed run that meets the timing model, a correct validator's
decline of `x` is recorded at a time in `[D_x, max(GST, D_x)]`, so at `D_x`
once GST has passed. Not before `D_x`: a decline follows the instance's
deadline marker (`declined_phase`, `deadline_le_of_passed`). Not after
`max(GST, D_x)`: the glue's decline row has the validator opened or declined
by then, and it had not opened `x` when it declined (`run_declined_step`). -/
theorem decline_window (hs : SysSync n f hf is_byz hbyz sch r) {i : Fin n}
    (hi : ¬ (fmF n f hf is_byz hbyz).byz i) {x N : ℕ}
    (hN : ¬ (SCI).declined ((r.at' N).sc_state x) i)
    (hN1 : (SCI).declined ((r.at' (N + 1)).sc_state x) i) :
    sch.D x ≤ r.clk (N + 1) ∧ r.clk (N + 1) ≤ max r.gst (sch.D x) := by
  obtain ⟨rows, -, hslot⟩ := hs
  refine ⟨deadline_le_of_passed n f hf is_byz hbyz sch hslot ⟨N + 1, i, hi, Or.inr hN1⟩
    (declined_phase n f hf is_byz hbyz hi hN1), ?_⟩
  obtain ⟨m, hm, hor⟩ := GlueRows.decline (slot_ord := GI) (fm := fmF n f hf is_byz hbyz)
    (orch := OSI) (sc := SCI) rows i x hi
  rw [show sch.δ = 0 from sch.δ_zero, add_zero] at hm
  have hlt : N + 1 ≤ m := by
    by_contra hle
    rcases hor with ho | hd
    · exact run_declined_step (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
        (sc := SCI) hi hN hN1
        (run_opened_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
          ho N (by omega))
    · exact hN (run_declined_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
        (sc := SCI) hd N (by omega))
  exact le_trans (r.clk_le_of_le hlt) hm

/-- **The batching lemma at the declines of a composed run**: if a correct
validator's decline votes go on the wire by an encoding (the rule of §2.6
is one, `Batching.encodes_of_extending`) over a network with delivery bound
`Δ` after GST, a receiver holds its decline vote of slot `x` no earlier than
`D_x`, and by `max(GST, D_x) + Δ` once the validator has declined `x`. -/
theorem decline_votes_delivered (hs : SysSync n f hf is_byz hbyz sch r) {i : Fin n}
    (hi : ¬ (fmF n f hf is_byz hbyz).byz i)
    {sent delivered : Batching.Wire → time → Prop}
    (henc : Batching.Encodes (DeclineAt n f hf is_byz hbyz r i) sent)
    (hnet : Batching.Network r.gst sch.Δ sent delivered) :
    (∀ x t, Batching.Holds delivered x t → sch.D x ≤ t) ∧
    (∀ x N, ¬ (SCI).declined ((r.at' N).sc_state x) i →
      (SCI).declined ((r.at' (N + 1)).sc_state x) i →
      ∃ t, t ≤ max r.gst (sch.D x) + sch.Δ ∧ Batching.Holds delivered x t) := by
  obtain ⟨hsafe, htime⟩ := Batching.batching henc hnet
  refine ⟨fun x t hh => ?_, fun x N hN hN1 => ?_⟩
  · obtain ⟨t', ht', N, hN, hN1, rfl⟩ := hsafe x t hh
    exact le_trans (decline_window n f hf is_byz hbyz sch hs hi hN hN1).1 ht'
  · obtain ⟨t', ht', hh⟩ := htime x (r.clk (N + 1)) ⟨N, hN, hN1, rfl⟩
    have hw := (decline_window n f hf is_byz hbyz sch hs hi hN hN1).2
    have hmax : max (r.clk (N + 1)) r.gst ≤ max r.gst (sch.D x) := max_le hw (le_max_left _ _)
    exact ⟨t', le_trans ht' (add_le_add_left hmax _), hh⟩

end Decline

end Composed

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'Composed.run_declined_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.run_declined_step

/--
info: 'Composed.decline_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.decline_window

/--
info: 'Composed.decline_votes_delivered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.decline_votes_delivered
