import Cadence.Composed.Corollary4

/-! # Composed.Liveness — Liveness by `T_s + Λ`, and `Λ`-Recovery

[FixedSchedule.md](../../docs/FixedSchedule.md) §3 and §6, stage X2.

* **Liveness** (`liveness`, in the fixed schedule's form of Definition 2
  (`def:liveness`)): in every composed run that meets the timing model,
  every slot `s` has a vector of slot `s` in every correct validator's local
  log by `T_s + Λ`, `T_s = max(GST, D_s)`. Each slot is opened and completed
  by then (`completion_in`, the gate's `FixedSchedule.completion` with its
  caller conditions discharged by Chorus), so its finalization is delivered;
  every slot below it is appended by its own, earlier bound (the induction
  on the slot number, `appended_by`), so it is resolved; and the `append`
  row lands in the same instant. No parameter assumption: a declined slot
  still finalizes (Chorus's bounded finalization asks only that every
  correct validator participate or decline), so nothing waits for a slot to
  be skipped.
* **`Λ`-Recovery** (`recovery`, the paper's counterpart is Lemma 16
  (`lemma:conductor-recovery`)): under the one parameter assumption, every
  slot whose starting time is at least `GST + Λ` is opened, and its
  instance participated in, by every correct validator by its starting
  time (`recovery_in`, the gate's `FixedSchedule.recovery`, with the
  glue's `on_open` row).

Censorship resistance (Definition 3 (`def:censorship-resistance`)) builds
on these in [Censorship.lean](Censorship.lean). -/

namespace Composed

open Cadence
open scoped Cadence.Timed

attribute [local instance] FixedSchedule.natSlotOrder

section Liveness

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
  [IsOrderedCancelAddMonoid time] [Archimedean time]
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

variable {r : TSysRun n f hf is_byz hbyz thO
  (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer well_encoded
    mvba_init_state)
  (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader) thG}

variable (sch : GateSchedule view time vfin)
  (hprop : ∃ J, is_proposer J = true)
  (hrot : Mvba.LeaderRotation (nset := byzNodeSetFin n f hf is_byz hbyz) vfin sch.mvba.k
    (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader))

/-! ## Liveness by `T_s + Λ` -/

include hprop hrot in
/-- **Every slot appended by `T_s + Λ`** — by induction on the slot number.
Slot `s` is opened and completed by every correct validator by `T_s + Λ`
(`completion_in`), so its finalization has been delivered (the glue's
`[completed_delivered]`); every slot below `s` is appended by its own bound,
which is no later (the deadlines do not decrease), so it is resolved
(`[appended_resolved]`); then `ready_to_append` holds, and the `append` row
fires in the same instant (`δ = 0`). -/
theorem appended_by (hs : SysSync n f hf is_byz hbyz sch r)
    (hB : FixedSchedule.GateWidth sch.B thO) (hstart : FixedSchedule.StartTimes sch.start₀ sch.τ thO)
    (hgen : FixedSchedule.GenesisBeforeStart thO) :
    ∀ s i, ¬ (fmF n f hf is_byz hbyz).byz i →
      ∃ m v, r.clk m ≤ max r.gst (sch.D s) + sch.Λ ∧ (r.at' m).appended i s v = true := by
  have hcomp := completion_in n f hf is_byz hbyz sch hprop hrot hs hB hstart hgen
  obtain ⟨rows, -, -⟩ := hs
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i hi
    obtain ⟨m1, hc1, -, hco⟩ := hcomp s i hi
    obtain ⟨v, hd⟩ := inv_completed_delivered (slot_ord := GI) (fm := fmF n f hf is_byz hbyz)
      (orch := OSI) (sc := SCI) (r.reachable m1) hi hco
    obtain ⟨m4, hm4, hc4, hres⟩ := r.withinFrom_forall (fun (y : ℕ) st => st.resolved i y = true)
      (fun a k h => run_resolved_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
        (sc := SCI) h (k + 1) (Nat.le_succ k)) m1 (max r.gst (sch.D s) + sch.Λ) hc1 (List.range s)
      (fun a ha => by
        have hlt := List.mem_range.1 ha
        obtain ⟨ma, va, hca, haa⟩ := ih a hlt i hi
        have hca' : r.clk ma ≤ max r.gst (sch.D s) + sch.Λ :=
          le_trans hca (add_le_add_left (max_le_max le_rfl (sch.D_mono hlt.le)) _)
        exact ⟨max ma m1, le_max_right _ _, r.clk_max_le' hca' hc1,
          run_resolved_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
            (inv_appended_resolved (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
              (sc := SCI) (r.reachable ma) hi haa) _ (le_max_left _ _)⟩)
    obtain ⟨m5, -, hc5, w, hw⟩ := within_appended (slot_ord := GI) (fm := fmF n f hf is_byz hbyz)
      (orch := OSI) (sc := SCI) rows hi
      (run_delivered_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
        hd m4 hm4)
      (fun y hle hne => hres y (List.mem_range.2 (lt_of_le_of_ne hle hne)))
    refine ⟨m5, w, le_trans hc5 (ref_le_bound n f hf is_byz hbyz sch hc4 ?_), hw⟩
    exact le_trans (le_max_left _ _) (le_add_of_nonneg_right sch.Λ_nonneg)

include hprop hrot in
/-- **Liveness of the composed system on a fixed schedule**
([FixedSchedule.md](../../docs/FixedSchedule.md) §3; Definition 2
(`def:liveness`)), as its claim (`LivenessClaim`): every slot `s` has a
vector of slot `s` in every correct validator's local log by `T_s + Λ`. -/
theorem liveness :
    LivenessClaim n f hf is_byz hbyz (is_proposer := is_proposer) (well_encoded := well_encoded)
      (mvba_init_state := mvba_init_state) (mvalid := mvalid) (mleader := mleader)
      (Phase := Phase) (PathChoice := PathChoice) sch thO :=
  fun hB hstart hgen _ r' hs s i hi => by
    obtain ⟨m, v, hc, ha⟩ := appended_by n f hf is_byz hbyz sch hprop hrot (r := r') hs hB hstart hgen
      s i hi
    exact ⟨m, v, hc, ha, inv_appended_slot (slot_ord := GI) (fm := fmF n f hf is_byz hbyz)
      (orch := OSI) (sc := SCI) (r'.reachable m) hi ha⟩

/-! ## `Λ`-Recovery -/

include hprop hrot in
/-- **`Λ`-Recovery of the composed system** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§3, §4.4), as its claim (`RecoveryClaim`): under the one parameter
assumption, every slot whose starting time is at least `GST + Λ` is opened
by every correct validator by its starting time (`recovery_in`), which then
participates in it in the same instant (the glue's `on_open` row, after
GST). -/
theorem recovery :
    RecoveryClaim n f hf is_byz hbyz (is_proposer := is_proposer) (well_encoded := well_encoded)
      (mvba_init_state := mvba_init_state) (mvalid := mvalid) (mleader := mleader)
      (Phase := Phase) (PathChoice := PathChoice) sch thO :=
  fun hB hstart hgen hparam _ r' hs s hs' i hi => by
    obtain ⟨m0, hc0, ho0⟩ := recovery_in n f hf is_byz hbyz sch hprop hrot (r := r') hs hB hstart hgen
      hparam s hs' i hi
    obtain ⟨rows, -, -⟩ := hs
    have hgs : r'.gst ≤ thO.start_time s := le_trans (le_add_of_nonneg_right sch.Λ_nonneg) hs'
    obtain ⟨m1, hc1, hp1⟩ := participating_by n f hf is_byz hbyz sch rows hi hc0 ho0
    rw [max_eq_left hgs] at hc1
    exact ⟨max m0 m1, r'.clk_max_le' hc0 hc1,
      run_opened_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
        ho0 _ (le_max_left _ _),
      run_participating_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
        hp1 _ (le_max_right _ _)⟩

end Liveness

end Composed

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'Composed.appended_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.appended_by

/--
info: 'Composed.liveness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.liveness

/--
info: 'Composed.recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.recovery
