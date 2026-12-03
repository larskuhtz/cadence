import Cadence.Composed.Glue

/-! # Composed.Corollary4 — the loop closed: each side's caller conditions, discharged

[FixedSchedule.md](../../docs/FixedSchedule.md) §4.3–§4.4 and §6, stage X2.
Within Cadence on a fixed schedule, each of Chorus and the gate is the
other's caller, and each one's timed claims are conditional on its caller.
This file discharges every such condition as a theorem about the composed
run ([Schedule.lean](Schedule.lean)):

| condition | of | discharged from | theorem |
|---|---|---|---|
| C1: no abandonment before finalizing | Chorus | the glue's `[abandoned_after_finalize]` | `c1_slot` |
| C2: no start before `D − Δ` | Chorus | the glue's `[participating_opened]`, the gate's `integrity_timing` and its clock, `D = start + Δ` | `c2_slot` |
| participation or decline by `T_s = max(GST, D_s)` | Chorus | the glue's decline row and `on_open` row | `pod_slot` |
| Δ-synchronized participation | Chorus | the gate's synchronized openings and the `on_open` row | `sync_slot`, `openings_sync` |
| Δ-synchronized declining | Chorus | the decline row, and a decline never before the deadline (P1) | `decl_slot` |
| (R-tot) | the gate | Chorus's `d_tot`-Totality, through `on_open` and `on_finalize` | `caller_totality` |
| (R-fin) | the gate | Chorus's `Λ`-Finalization, through `on_open`, the decline row and `on_finalize` | `caller_finalization` |

The loop is not circular, as the paper's "No circularity" paragraph after
Corollary 4 (`cor:chorus-correctness-within-cadence`) explains, and the
types show it: (R-tot) and (R-fin) are statements per slot, each proven from
Chorus's claims *under* that slot's synchronized openings; the gate's
induction on the slot number (`FixedSchedule.totality`,
`FixedSchedule.completion`, `FixedSchedule.recovery`) then yields every
slot's synchronized openings (`openings_sync`) and completions
(`completion_in`), and Corollary 4 is the one-way application of the first
to Chorus (`corollary4`).

Each side is consumed through what is proven of it: Chorus through its
contract instance `Chorus.chorusWithTotality` (totality, bounded
finalization, bounded termination) and `Chorus.chorusTemporal`
(termination), on each slot's part of the run; the gate through its
theorems on the orchestrator's part. Every conclusion is brought back to the
composed run by [PartProjection.lean](../PartProjection.lean)'s transfer
lemmas. The constants are Chorus's instance's (`cwt_Λ`, `cwt_d_tot`,
`cwt_deadline`), which are the gate's `caller_Λ`, `caller_d_tot` and, with
`caller_Δ = Δ`, its deadlines. -/

namespace Composed

open Cadence
open scoped Cadence.Timed

attribute [local instance] FixedSchedule.natSlotOrder

/-! ## The inputs the instances accept -/

section Accept

open Classical ByzNodeSet

variable {merkle_root view Phase PathChoice : Type}
  [Inhabited merkle_root] [Inhabited view] [Inhabited Phase] [Inhabited PathChoice]
  [vord : TotalOrderWithMinimum view]
  [Phase_Enum : Chorus.Phase_EnumClass Phase] [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]
  (n f : Nat) (hf : n = 3 * f + 1)
  (is_byz : Fin n → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)
  [node_inhabited : Inhabited (Fin n)]
  {thS : ChorusTh merkle_root view Phase PathChoice n} {thM : MvbaTh merkle_root view n}

set_option maxHeartbeats 1000000 in
/-- **Chorus accepts `participate()` everywhere**: the input has no guard. -/
theorem sc_participate_exists (s : SlotSt merkle_root view Phase PathChoice n) (i : Fin n) :
    ∃ s', (SC n f hf is_byz hbyz thS thM).participate s i s' := by
  have : ∃ s2, (Chorus.atMvba (slot := ℕ) (nset := byzNodeSetFin n f hf is_byz hbyz)
      (Phase := Phase) (PathChoice := PathChoice) thM).tr thS s.2 (.participate i) s2 := by
    simp only [Chorus.atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp]
    exact ⟨_, rfl⟩
  obtain ⟨s2, h⟩ := this
  exact ⟨(s.1, s2), rfl, h⟩

/-- **Chorus accepts `abandon()` everywhere**: it forwards the input to the
MVBA, whose `abandon()` has no guard. -/
theorem sc_abandon_exists (s : SlotSt merkle_root view Phase PathChoice n) (i : Fin n) :
    ∃ s', (SC n f hf is_byz hbyz thS thM).abandon s i s' := by
  obtain ⟨mn, hm⟩ := Chorus.mvba_abandon_exists (nset := byzNodeSetFin n f hf is_byz hbyz) (thM := thM) s.2.mvba_st i
  obtain ⟨s2, h⟩ := Chorus.abandon_exists (slot := ℕ) (nset := byzNodeSetFin n f hf is_byz hbyz) (Phase := Phase) (PathChoice := PathChoice)
    (thS := thS) (s := s.2) hm
  exact ⟨(s.1, s2), rfl, mn, h⟩

end Accept

section AcceptGate

variable {node time : Type} [Inhabited node] [fm : FaultModel node] [LinearOrder time] [Inhabited time]
  {th : FixedSchedule.Theory ℕ time node}

/-- **The gate accepts `complete(s)`** of an opened, uncompleted slot at a
correct validator (`complete_slot`'s guards). -/
theorem orch_complete_exists (o : FixedSchedule.GState time node) (i : node) (x : ℕ)
    (hi : ¬ fm.byz i) (ho : (FixedSchedule.gateSafety th).opened o i x)
    (hnc : ¬ (FixedSchedule.gateSafety th).completed o i x) :
    ∃ o', (FixedSchedule.gateSafety th).complete o i x o' :=
  FixedSchedule.enabled_complete_slot hi ho hnc

end AcceptGate

/-! ## Corollary 4: Chorus's caller conditions, discharged in the composed run -/

section Main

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
local notation "PO" => stutterComp (orchC n f hf is_byz hbyz thO thC thMC thG)
local notation "LO" => liftRun (orchC n f hf is_byz hbyz thO thC thMC thG)
local notation "PS" x:max => stutterComp (slotC n f hf is_byz hbyz thO thC thMC thG x)
local notation "LS" x:max => liftRun (slotC n f hf is_byz hbyz thO thC thMC thG x)
/-- The glue's slot order at the system's instances. -/
local notation "GI" => FixedSchedule.natSlotOrder

variable {r : TSysRun n f hf is_byz hbyz thO
  (Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice) is_proposer well_encoded
    mvba_init_state)
  (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader) thG}

variable (sch : GateSchedule view time vfin)

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **The gate's clock never runs ahead of the run's**: at every composed
index, the gate's `now` is at most the run's clock. Its part's run reads
`now` as its clock (`ClockAgrees`), at the index where the part entered its
current state, which is no later. -/
theorem clock_le (po : (PO).Projection (LO r).toLRun)
    (hadm : FixedSchedule.Admissible (fm := fmF n f hf is_byz hbyz) thO (partRun po)) (m : Nat) :
    FixedSchedule.Clock (r.at' m).os ≤ r.clk m := by
  obtain ⟨r', hr', -, hc⟩ := hadm
  have h1 : ∀ k, (partRun po).clk k = FixedSchedule.Clock ((partRun po).at' k) := by
    rw [← hr']; exact hc
  have h2 := h1 ((PO).cover (LO r).toLRun m)
  rw [partRun_at'_cover] at h2
  rw [show FixedSchedule.Clock (r.at' m).os = (partRun po).clk _ from h2.symm, partRun_clk]
  exact (LO r).clk_le_of_le (po.entry_cover_le m)

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- Synchronized openings, read on the orchestrator's part, give
synchronized openings in the composed run. -/
theorem openSync_composed [IsOrderedAddMonoid time] (po : (PO).Projection (LO r).toLRun) {x : ℕ}
    {d : time} (h : (OSI).OpeningsSyncWithin (partRun po) x d) {N : Nat} {i : Fin n}
    (hi : ¬ (fmF n f hf is_byz hbyz).byz i) (ho : (OSI).opened (r.at' N).os i x)
    {j : Fin n} (hj : ¬ (fmF n f hf is_byz hbyz).byz j) :
    ∃ m, r.clk m ≤ max (r.clk N) r.gst + d ∧ (OSI).opened (r.at' m).os j x :=
  composed_byGst_of_cover po N d _ (h _ i hi (by rw [partRun_at'_cover]; exact ho) j hj)

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- Participation by `max(t, GST)` of every correct validator that opened
`x` by `t` — the `on_open` row at `δ = 0`. -/
theorem participating_by
    (rows : GlueRows (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      thG sch.D sch.δ r)
    {x : ℕ} {t : time} {i : Fin n} (hi : ¬ (fmF n f hf is_byz hbyz).byz i) {N : Nat}
    (hN : r.clk N ≤ t) (ho : (OSI).opened (r.at' N).os i x) :
    ∃ m, r.clk m ≤ max t r.gst ∧ (SCI).participating ((r.at' m).sc_state x) i := by
  obtain ⟨m, -, hc, hp⟩ := within_participating (slot_ord := GI) (fm := fmF n f hf is_byz hbyz)
    (orch := OSI) (sc := SCI) rows (sc_participate_exists n f hf is_byz hbyz) hi ho
  refine ⟨m, le_trans hc ?_, hp⟩
  rw [show sch.δ = 0 from sch.δ_zero, add_zero]
  exact max_le_max hN le_rfl

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **Synchronized openings give synchronized participation** — the glue's
`on_open` row at `δ = 0`: a correct validator that participates in `x` has
opened it, every correct validator opens it within `d`, and participates in
the same instant. -/
theorem partSync_composed [IsOrderedAddMonoid time]
    (rows : GlueRows (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      thG sch.D sch.δ r)
    (po : (PO).Projection (LO r).toLRun) {x : ℕ} {d : time} (hd : 0 ≤ d)
    (h : (OSI).OpeningsSyncWithin (partRun po) x d) {N : Nat} {i : Fin n}
    (hi : ¬ (fmF n f hf is_byz hbyz).byz i) (hp : (SCI).participating ((r.at' N).sc_state x) i)
    {j : Fin n} (hj : ¬ (fmF n f hf is_byz hbyz).byz j) :
    ∃ m, r.clk m ≤ max (r.clk N) r.gst + d ∧ (SCI).participating ((r.at' m).sc_state x) j := by
  have ho := inv_participating_opened (slot_ord := GI)
    (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI) (r.reachable N) hi hp
  obtain ⟨m1, hm1, ho1⟩ := openSync_composed n f hf is_byz hbyz po h hi ho hj
  obtain ⟨m2, hc2, hp2⟩ := participating_by n f hf is_byz hbyz sch rows hj hm1 ho1
  refine ⟨m2, le_trans hc2 (max_le le_rfl ?_), hp2⟩
  exact le_trans (le_max_right _ _) (le_add_of_nonneg_right hd)

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **Every correct validator participates in `x` or has declined it by
`T_x = max(GST, D_x)`** — the glue's decline row at `δ = 0`: by then it has
declined `x` or opened it, and an opener participates in the same instant
(`on_open`). -/
theorem pod_composed
    (rows : GlueRows (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      thG sch.D sch.δ r)
    {x : ℕ} {j : Fin n} (hj : ¬ (fmF n f hf is_byz hbyz).byz j) :
    ∃ m, r.clk m ≤ max r.gst (sch.D x) ∧
      ((SCI).participating ((r.at' m).sc_state x) j ∨ (SCI).declined ((r.at' m).sc_state x) j) := by
  obtain ⟨m, hm, h⟩ := GlueRows.decline (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
    (sc := SCI) rows j x hj
  rw [show sch.δ = 0 from sch.δ_zero, add_zero] at hm
  rcases h with ho | hd
  · obtain ⟨m', hm', hp⟩ := participating_by n f hf is_byz hbyz sch rows hj hm ho
    exact ⟨m', le_trans hm' (max_le le_rfl (le_max_left _ _)), Or.inl hp⟩
  · exact ⟨m, hm, Or.inr hd⟩

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **A decline is never before the deadline** (P1, read in the composed
run): a correct validator that has declined slot `x` voted, so the phase of
`x`'s instance has left `pre_deadline` (Chorus's `[declined_voted]` and
`[voted_post_deadline]`). -/
theorem declined_phase {m x : ℕ} {i : Fin n} (hi : ¬ (fmF n f hf is_byz hbyz).byz i)
    (hd : (SCI).declined ((r.at' m).sc_state x) i) :
    ((r.at' m).sc_state x).2.phase ≠ Chorus.Phase_EnumClass.pre_deadline := by
  letI : ByzNodeSet (Fin n) (ByzNSet n) := byzNodeSetFin n f hf is_byz hbyz
  letI : Cadence.ByzNodeSetCounting (Fin n) (ByzNSet n) (byzNodeSetFin n f hf is_byz hbyz) :=
    Cadence.byzNodeSetFin_counting n f hf is_byz hbyz
  letI : MVBASafety (Fin n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root)
      (Mvba.Msg view (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root))
      (Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view))
      (ByzNSet n) (byzNodeSetFin n f hf is_byz hbyz) (fun i => (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true) :=
    Mvba.mvbaSafety (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader)
  have hr := inv_sc_reachable (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
    (r.reachable m) x
  exact Chorus.reachable_voted_post_deadline hr i ⟨hi, Chorus.reachable_declined_voted hr i ⟨hi, hd⟩⟩

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **The phase leaves `pre_deadline` only at or after the deadline** (P1, on
the slot's admissible labelling): in a started slot, a composed index at
which the phase is past `pre_deadline` has its clock at or after `D_x`. -/
theorem deadline_le_of_passed (hslot : SlotAdmissible n f hf is_byz hbyz sch r) {x : ℕ}
    (hstarted : ∃ k i, ¬ (fmF n f hf is_byz hbyz).byz i ∧
      ((SCI).participating ((r.at' k).sc_state x) i ∨ (SCI).declined ((r.at' k).sc_state x) i))
    {m : ℕ} (hph : ((r.at' m).sc_state x).2.phase ≠ Chorus.Phase_EnumClass.pre_deadline) :
    sch.D x ≤ r.clk m := by
  letI : ByzNodeSet (Fin n) (ByzNSet n) := byzNodeSetFin n f hf is_byz hbyz
  obtain ⟨ps, hps⟩ := hslot x hstarted
  obtain ⟨r', hat, hclk, -, -, -, -, -, hPP, -⟩ := hps
  have htag0 : ((partRun ps).at' 0).1 = x := by
    rw [partRun_at']
    exact inv_sc_tagged (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      (r.reachable _) x
  rw [htag0] at hPP
  by_contra hlt
  rw [not_le] at hlt
  have hcov : r'.at' ((PS x).cover ((LS x) r).toLRun m) = ((r.at' m).sc_state x).2 := by
    rw [hat, partRun_at'_cover]; rfl
  have hcl : r'.clk ((PS x).cover ((LS x) r).toLRun m) ≤ r.clk m := by
    rw [hclk, partRun_clk]
    exact ((LS x) r).clk_le_of_le (ps.entry_cover_le m)
  apply hph
  rw [← hcov]
  exact Chorus.phase_pre_of_lt _ hPP _
    (lt_of_le_of_lt hcl (show r.clk m < (sch.toFamilySchedule.at x).D from hlt))

/-! ### The caller conditions on a slot's part -/

omit [AddCommMonoid time] [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **C1 on slot `x`'s part**: no correct validator abandons before it has
finalized — the glue's `[abandoned_after_finalize]` (Algorithm 1, line 23
(`line:abandon`) is in the handler of `finalize`), at every state of the
part's run. -/
theorem c1_slot {x : ℕ} (ps : (PS x).Projection ((LS x) r).toLRun) :
    ∀ i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true → ∀ k,
      (SCI).abandoned ((partRun ps).at' k) i → ∃ V, (SCI).finalized ((partRun ps).at' k) i V := by
  intro i hi k h
  rw [partRun_at'] at h ⊢
  exact inv_abandoned_finalized (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
    (r.reachable _) hi h

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **C2 on slot `x`'s part**: no correct validator starts participating
before `D − Δ`. A participant has opened `x` (the glue's
`[participating_opened]`), the gate opens no slot before its starting time
(`integrity_timing`), its clock is the run's, and the slot's deadline is its
starting time plus `Δ` (`GateSchedule.D_start`). -/
theorem c2_slot [IsOrderedAddMonoid time]
    (hstart : FixedSchedule.StartTimes sch.start₀ sch.τ thO)
    (po : (PO).Projection (LO r).toLRun)
    (hpo : FixedSchedule.Admissible (fm := fmF n f hf is_byz hbyz) thO (partRun po))
    {x : ℕ} (ps : (PS x).Projection ((LS x) r).toLRun) :
    ∀ k i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true →
      (SCI).participating ((partRun ps).at' k) i →
      sch.D ((SCI).tag ((partRun ps).at' k)) ≤ (partRun ps).clk k + sch.Δ := by
  intro k i hi hp
  rw [partRun_at'] at hp ⊢
  rw [partRun_clk]
  have hr := r.reachable (ps.entry k)
  have htag := inv_sc_tagged (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI) hr x
  have ho := inv_participating_opened (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
    (sc := SCI) hr hi hp
  have hint : thO.start_time x ≤ FixedSchedule.Clock (r.at' (ps.entry k)).os := (OSI).integrity_timing _
    (inv_orch_reachable (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI) hr) i x hi ho
  have hcl := clock_le n f hf is_byz hbyz po hpo (ps.entry k)
  change sch.D ((SCI).tag ((r.at' (ps.entry k)).sc_state x)) ≤ _
  rw [show (SCI).tag ((r.at' (ps.entry k)).sc_state x) = x from htag, sch.D_start hstart x]
  exact add_le_add_left (le_trans hint hcl) _

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **Δ-synchronized participation on slot `x`'s part** (Definition 5
(`def:delta-synchronized-participation`)), from synchronized openings of
`x` within `Δ` and the glue's `on_open` row: the form Chorus's
`SyncParticipation` takes. -/
theorem sync_slot [IsOrderedAddMonoid time]
    (rows : GlueRows (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      thG sch.D sch.δ r)
    (po : (PO).Projection (LO r).toLRun) {x : ℕ}
    (h : (OSI).OpeningsSyncWithin (partRun po) x sch.Δ) (ps : (PS x).Projection ((LS x) r).toLRun) :
    ∀ k i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true →
      ((partRun ps).at' k).2.participating i = true →
      ∀ j, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz j = true →
        (partRun ps).byGstBound ((partRun ps).clk k) sch.Δ (fun st => st.2.participating j = true) := by
  intro k i hi hp j hj
  rw [partRun_byGstBound_iff]
  rw [partRun_at'] at hp
  exact partSync_composed n f hf is_byz hbyz sch rows po sch.mvba.Δ_pos.le h hi hp hj

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **Every correct validator participates in `x` or has declined it by
`T_x`, on slot `x`'s part** — the antecedent of Chorus's
`bounded_finalization` at `t = T_x` (`pod_composed`). -/
theorem pod_slot
    (rows : GlueRows (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      thG sch.D sch.δ r)
    {x : ℕ} (ps : (PS x).Projection ((LS x) r).toLRun) :
    ∀ i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true →
      (partRun ps).byTime (max r.gst (sch.D x))
        (fun st => (SCI).participating st i ∨ (SCI).declined st i) :=
  fun _ hi => (partRun_byTime_iff ps _ _).2 (pod_composed n f hf is_byz hbyz sch rows hi)

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- **Δ-synchronized declining on slot `x`'s part**
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.2), the form Chorus's
`SyncDeclining` takes. A correct validator that has declined `x` did so
after the deadline (`declined_phase`, `deadline_le_of_passed`), and by
`max(GST, D_x)` every correct validator participates or has declined
(`pod_composed`); so declining is synchronized within `0`, and within `Δ`
as the contract asks. -/
theorem decl_slot [IsOrderedAddMonoid time]
    (rows : GlueRows (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      thG sch.D sch.δ r)
    (hslot : SlotAdmissible n f hf is_byz hbyz sch r) {x : ℕ}
    (ps : (PS x).Projection ((LS x) r).toLRun) :
    ∀ k i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true →
      ((partRun ps).at' k).2.declined i = true →
      ∀ j, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz j = true →
        (partRun ps).byGstBound ((partRun ps).clk k) sch.Δ
          (fun st => st.2.participating j = true ∨ st.2.declined j = true) := by
  intro k i hi hd j hj
  rw [partRun_byGstBound_iff]
  rw [partRun_at'] at hd
  rw [partRun_clk]
  have hph := declined_phase n f hf is_byz hbyz hi hd
  have hD := deadline_le_of_passed n f hf is_byz hbyz sch hslot ⟨ps.entry k, i, hi, Or.inr hd⟩ hph
  obtain ⟨m, hm, hpd⟩ := pod_composed n f hf is_byz hbyz sch rows hj
  refine ⟨m, le_trans hm ?_, hpd⟩
  exact le_trans (max_le (le_max_right _ _) (le_trans hD (le_max_left _ _)))
    (le_add_of_nonneg_right sch.mvba.Δ_pos.le)

/-! ### The two directions of the loop -/

variable (hprop : ∃ J, is_proposer J = true)
  (hrot : Mvba.LeaderRotation (nset := byzNodeSetFin n f hf is_byz hbyz) vfin sch.mvba.k
    (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader))

/-- Chorus's timed contract level at the system's configuration. -/
local notation "CWT" => Chorus.chorusWithTotality (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice)
  (is_proposer := is_proposer) (well_encoded := well_encoded) (mvba_init_state := mvba_init_state)
  (mvalid := mvalid) (mleader := mleader) n f hf is_byz hbyz sch.toFamilySchedule hprop vfin hrot

omit [Inhabited time] in
/-- **The finalization latency is Chorus's**: the composed claims' `Λ` is
`Chorus.chorusWithTotality`'s `Λ`, and so the gate's `caller_Λ`. -/
theorem cwt_Λ : (CWT).Λ = sch.Λ := rfl

omit [Inhabited time] in
/-- **The gate's tolerance is Chorus's totality latency**: `d_tot` of
`Chorus.chorusWithTotality` is `Δ` at `δ = 0`, the gate's `caller_d_tot`. -/
theorem cwt_d_tot : (CWT).d_tot = sch.Δ := sch.dtot_paper

omit [Inhabited time] in
/-- **The deadlines are Chorus's**: `Chorus.chorusWithTotality`'s
`deadline` is the schedule's `D`, which is the gate's starting time plus
`caller_Δ = Δ` (`GateSchedule.D_start`). -/
theorem cwt_deadline : (CWT).deadline = sch.D := rfl

omit [IsOrderedCancelAddMonoid time] [Archimedean time] in
/-- A `δ`-row read from `M` lands by `B` when `M`'s clock and GST do. -/
theorem ref_le_bound [IsOrderedAddMonoid time] {M : Nat} {B : time} (hM : r.clk M ≤ B)
    (hg : r.gst ≤ B) : r.ref M + sch.δ ≤ B := by
  rw [show sch.δ = 0 from sch.δ_zero, add_zero]
  exact max_le hM hg

include hprop hrot in
/-- **(R-tot), discharged** — the gate's caller condition at `d = d_tot = Δ`,
from Chorus's `d_tot`-Totality (Proposition 4 (`prop:chorus-totality`))
through the glue: for every slot whose openings are synchronized within
`Δ`, participation is (`on_open`), so the finalizations are (Chorus's
totality, with declining synchronized and C1), and so are the completions
(`on_finalize`). Each slot's Chorus is consumed through its contract
instance, `Chorus.chorusWithTotality`, on the slot's part of the run. -/
theorem caller_totality
    (rows : GlueRows (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      thG sch.D sch.δ r)
    (hslot : SlotAdmissible n f hf is_byz hbyz sch r)
    (po : (PO).Projection (LO r).toLRun) :
    (OSI).CallerTotality (partRun po) sch.Δ := by
  intro x hos k i hi hc j hj
  rw [partRun_byGstBound_iff]
  rw [partRun_at'] at hc
  rw [partRun_clk]
  have hr := r.reachable (po.entry k)
  obtain ⟨v, hd⟩ := inv_completed_delivered (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
    (sc := SCI) hr hi hc
  have hfin := inv_delivered_finalized (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
    (sc := SCI) hr hi hd
  have ho := inv_delivered_opened (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
    (sc := SCI) hr hi hd
  obtain ⟨m0, -, -, hp0⟩ := within_participating (slot_ord := GI) (fm := fmF n f hf is_byz hbyz)
    (orch := OSI) (sc := SCI) rows (sc_participate_exists n f hf is_byz hbyz) hi ho
  obtain ⟨ps, hps⟩ := hslot x ⟨m0, i, hi, Or.inl hp0⟩
  have htot := (CWT).totality (partRun ps) hps (sync_slot n f hf is_byz hbyz sch rows po hos ps)
    (decl_slot n f hf is_byz hbyz sch rows hslot ps)
    (c1_slot n f hf is_byz hbyz ps) ((PS x).cover ((LS x) r).toLRun (po.entry k)) i v hi
    (by rw [partRun_at'_cover]; exact hfin) j hj
  obtain ⟨m1, hm1, V', hV'⟩ := composed_byGst_of_cover ps (po.entry k) _ _ htot
  change r.clk m1 ≤ max (r.clk (po.entry k)) r.gst + sch.dtot at hm1
  rw [sch.dtot_paper] at hm1
  obtain ⟨m2, hm2, ho2⟩ := openSync_composed n f hf is_byz hbyz po hos hi ho hj
  have hcM := r.clk_max_le' hm1 hm2
  obtain ⟨m3, -, hc3, v3, hd3⟩ := within_delivered (slot_ord := GI) (fm := fmF n f hf is_byz hbyz)
    (orch := OSI) (sc := SCI) rows
    (fun o i x _ hi ho hnc => orch_complete_exists (fm := fmF n f hf is_byz hbyz) o i x hi ho hnc)
    (sc_abandon_exists n f hf is_byz hbyz) hj
    (run_opened_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      ho2 _ (le_max_right m1 m2))
    (run_finalized_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      hV' _ (le_max_left m1 m2))
  refine ⟨m3, le_trans hc3 (ref_le_bound n f hf is_byz hbyz sch hcM
    (le_trans (le_max_right _ _) (le_add_of_nonneg_right sch.mvba.Δ_pos.le))), ?_⟩
  exact inv_delivered_completed (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI)
    (sc := SCI) (r.reachable m3) hj hd3

include hprop hrot in
/-- **(R-fin), discharged** — the gate's caller condition at `d = Δ`,
deadline offset `Δ` and `Λ`, from Chorus's `Λ`-Finalization
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.3) through the glue: a
correct validator that opened `x`, with `x`'s openings synchronized within
`Δ`, participates (`on_open`); every correct validator participates in `x`
or has declined it by `T_x = max(GST, start(x) + Δ)` (`pod_slot`), so it
finalizes by `T_x + Λ` (Chorus's bounded finalization, with C1 and C2), and
completes by the later of that and its opening (`on_finalize`). -/
theorem caller_finalization
    (rows : GlueRows (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      thG sch.D sch.δ r)
    (hslot : SlotAdmissible n f hf is_byz hbyz sch r)
    (po : (PO).Projection (LO r).toLRun)
    (hpo : FixedSchedule.Admissible (fm := fmF n f hf is_byz hbyz) thO (partRun po))
    (hstart : FixedSchedule.StartTimes sch.start₀ sch.τ thO) :
    (OSI).CallerFinalization (partRun po) sch.Δ sch.Δ sch.Λ := by
  rw [OrchestratorSafety.callerFinalization_iff]
  intro x hos k i hi ho
  rw [partRun_byTime_iff]
  rw [partRun_at'] at ho
  rw [partRun_clk]
  obtain ⟨m0, -, hp0⟩ := participating_by n f hf is_byz hbyz sch rows hi le_rfl ho
  obtain ⟨ps, hps⟩ := hslot x ⟨m0, i, hi, Or.inl hp0⟩
  have hfin := (CWT).bounded_finalization (partRun ps) hps
    (sync_slot n f hf is_byz hbyz sch rows po hos ps) (c1_slot n f hf is_byz hbyz ps)
    (c2_slot n f hf is_byz hbyz sch hstart po hpo ps) (max r.gst (sch.D x))
    (pod_slot n f hf is_byz hbyz sch rows ps) i hi
  obtain ⟨m1, hm1, V, hV⟩ := (partRun_byGstBound_iff ps _ _ _).1 hfin
  change r.clk m1 ≤ max (max r.gst (sch.D x)) r.gst + sch.Λ at hm1
  rw [max_eq_left (le_max_left r.gst (sch.D x))] at hm1
  have hN : r.clk (po.entry k) ≤ max (r.clk (po.entry k)) (max r.gst (sch.D x) + sch.Λ) :=
    le_max_left _ _
  have hcM := r.clk_max_le' (le_trans hm1 (le_max_right _ _)) hN
  obtain ⟨m3, -, hc3, v3, hd3⟩ := within_delivered (slot_ord := GI) (fm := fmF n f hf is_byz hbyz)
    (orch := OSI) (sc := SCI) rows
    (fun o i x _ hi ho hnc => orch_complete_exists (fm := fmF n f hf is_byz hbyz) o i x hi ho hnc)
    (sc_abandon_exists n f hf is_byz hbyz) hi
    (run_opened_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      ho _ (le_max_right m1 (po.entry k)))
    (run_finalized_mono (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      hV _ (le_max_left m1 (po.entry k)))
  have hB := ref_le_bound n f hf is_byz hbyz sch hcM
    (le_trans (le_trans (le_max_left r.gst (sch.D x)) (le_add_of_nonneg_right sch.Λ_nonneg))
      (le_max_right _ _))
  have hDx : (OSI).start_time x + sch.Δ = sch.D x := (sch.D_start hstart x).symm
  refine ⟨m3, ?_, inv_delivered_completed (slot_ord := GI) (fm := fmF n f hf is_byz hbyz)
    (orch := OSI) (sc := SCI) (r.reachable m3) hi hd3⟩
  show r.clk m3 ≤ max (r.clk (po.entry k)) (max r.gst ((OSI).start_time x + sch.Δ) + sch.Λ)
  rw [hDx]
  exact le_trans hc3 hB

include hprop hrot in
/-- **The gate's synchronized openings, within Cadence**: in the composed
run every slot's openings are synchronized within `d_tot = Δ`. The gate's
`FixedSchedule.totality` on its part of the run, with its caller condition
(R-tot) discharged by `caller_totality`; the induction on the slot number is
the gate's. -/
theorem openings_sync
    (rows : GlueRows (slot_ord := GI) (fm := fmF n f hf is_byz hbyz) (orch := OSI) (sc := SCI)
      thG sch.D sch.δ r)
    (hslot : SlotAdmissible n f hf is_byz hbyz sch r)
    (po : (PO).Projection (LO r).toLRun)
    (hpo : FixedSchedule.Admissible (fm := fmF n f hf is_byz hbyz) thO (partRun po))
    (hB : FixedSchedule.GateWidth sch.B thO) :
    ∀ x, (OSI).OpeningsSyncWithin (partRun po) x sch.Δ := by
  have hcall := caller_totality n f hf is_byz hbyz sch hprop hrot rows hslot po
  obtain ⟨r', hr', hsync⟩ := hpo
  intro x
  have := FixedSchedule.totality (fm := fmF n f hf is_byz hbyz) sch.B sch.Δ thO hB sch.one_le_B
    sch.mvba.Δ_pos.le r' hsync (by rw [hr']; exact hcall) x
  rw [hr'] at this
  exact this

include hprop hrot in
/-- **Every slot opened and completed by `T_s + Λ`, within Cadence** — the
gate's `FixedSchedule.completion` ([FixedSchedule.md](../../docs/FixedSchedule.md)
§4.4) on its part of the run, with (R-tot) and (R-fin) discharged by Chorus
through the glue (`caller_totality`, `caller_finalization`). -/
theorem completion_in (hs : SysSync n f hf is_byz hbyz sch r)
    (hB : FixedSchedule.GateWidth sch.B thO) (hstart : FixedSchedule.StartTimes sch.start₀ sch.τ thO)
    (hgen : FixedSchedule.GenesisBeforeStart thO) :
    ∀ s i, ¬ (fmF n f hf is_byz hbyz).byz i →
      ∃ m, r.clk m ≤ max r.gst (sch.D s) + sch.Λ ∧
        (OSI).opened (r.at' m).os i s ∧ (OSI).completed (r.at' m).os i s := by
  obtain ⟨rows, ⟨po, hpo⟩, hslot⟩ := hs
  have hcall := caller_totality n f hf is_byz hbyz sch hprop hrot rows hslot po
  have hfin := caller_finalization n f hf is_byz hbyz sch hprop hrot rows hslot po hpo hstart
  obtain ⟨r', hr', hsync⟩ := hpo
  have hg : r'.gst = r.gst := congrArg TimedRun.gst hr'
  intro s i hi
  have := FixedSchedule.completion (fm := fmF n f hf is_byz hbyz) sch.B sch.Δ sch.Δ sch.Λ thO hB
    sch.one_le_B sch.mvba.Δ_pos.le (add_nonneg sch.mvba.Δ_pos.le sch.Λ_nonneg)
    (hstart.monotone sch.τ_nonneg) hgen r' hsync (by rw [hr']; exact hcall) (by rw [hr']; exact hfin)
    s i hi
  rw [hr'] at this
  obtain ⟨m, hm, ho, hc⟩ := (partRun_byTime_iff po _ _).1 this
  rw [hg] at hm
  refine ⟨m, ?_, ho, hc⟩
  rw [sch.D_start hstart s]
  exact hm

include hprop hrot in
/-- **`Λ`-Recovery, within Cadence** — the gate's `FixedSchedule.recovery`
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.4) on its part of the
run, under the one parameter assumption, with (R-tot) and (R-fin) discharged
by Chorus through the glue: every slot whose starting time is at least
`GST + Λ` is opened by every correct validator by its starting time. -/
theorem recovery_in (hs : SysSync n f hf is_byz hbyz sch r)
    (hB : FixedSchedule.GateWidth sch.B thO) (hstart : FixedSchedule.StartTimes sch.start₀ sch.τ thO)
    (hgen : FixedSchedule.GenesisBeforeStart thO) (hparam : ParamAssumption sch) :
    ∀ s, r.gst + sch.Λ ≤ thO.start_time s → ∀ i, ¬ (fmF n f hf is_byz hbyz).byz i →
      ∃ m, r.clk m ≤ thO.start_time s ∧ (OSI).opened (r.at' m).os i s := by
  obtain ⟨rows, ⟨po, hpo⟩, hslot⟩ := hs
  have hcall := caller_totality n f hf is_byz hbyz sch hprop hrot rows hslot po
  have hfin := caller_finalization n f hf is_byz hbyz sch hprop hrot rows hslot po hpo hstart
  obtain ⟨r', hr', hsync⟩ := hpo
  have hg : r'.gst = r.gst := congrArg TimedRun.gst hr'
  intro s hs i hi
  have := FixedSchedule.recovery (fm := fmF n f hf is_byz hbyz) sch.B sch.Δ sch.Δ sch.Λ sch.start₀ sch.τ
    thO hB sch.one_le_B sch.mvba.Δ_pos.le sch.τ_nonneg hstart hgen hparam r' hsync
    (by rw [hr']; exact hcall) (by rw [hr']; exact hfin) s (by rw [hg]; exact hs) i hi
  rw [hr'] at this
  exact (partRun_byTime_iff po _ _).1 this

/-! ### Corollary 4 -/

/-- Chorus's temporal contract level at the system's configuration. -/
local notation "CT" => Chorus.chorusTemporal (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice)
  (is_proposer := is_proposer) (well_encoded := well_encoded) (mvba_init_state := mvba_init_state)
  (mvalid := mvalid) (mleader := mleader) n f hf is_byz hbyz sch.toFamilySchedule hprop vfin hrot

include hprop hrot in
/-- **Corollary 4 (`cor:chorus-correctness-within-cadence`), the caller
conditions** — in every admissible composed run, every slot's Chorus part
meets every condition Chorus's timed claims take from their caller:
Δ-synchronized participation (Definition 5
(`def:delta-synchronized-participation`)), Δ-synchronized declining, no
abandonment before finalizing (C1), no start before `D − Δ` (C2), and
participation or decline by `T_x`. The first is the gate's synchronized
openings read through the glue's `on_open`, as the paper's proof says; the
second and the last come from the decline row; C1 and C2 are the glue's
invariants with the gate's integrity. -/
theorem corollary4_conditions (hs : SysSync n f hf is_byz hbyz sch r)
    (hB : FixedSchedule.GateWidth sch.B thO) (hstart : FixedSchedule.StartTimes sch.start₀ sch.τ thO)
    {x : ℕ} (ps : (PS x).Projection ((LS x) r).toLRun) :
    (CWT).SyncParticipation (partRun ps) ∧
    (CWT).SyncDeclining (partRun ps) ∧
    (∀ i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true → ∀ k,
      (SCI).abandoned ((partRun ps).at' k) i → ∃ V, (SCI).finalized ((partRun ps).at' k) i V) ∧
    (∀ k i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true →
      (SCI).participating ((partRun ps).at' k) i →
      (CWT).deadline ((SCI).tag ((partRun ps).at' k)) ≤ (partRun ps).clk k + (CWT).Δ) ∧
    (∀ i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true →
      (partRun ps).byTime (max r.gst ((CWT).deadline x))
        (fun st => (SCI).participating st i ∨ (SCI).declined st i)) := by
  obtain ⟨rows, ⟨po, hpo⟩, hslot⟩ := hs
  have hsync := openings_sync n f hf is_byz hbyz sch hprop hrot rows hslot po hpo hB
  exact ⟨((CWT).syncParticipation_def _).2 (sync_slot n f hf is_byz hbyz sch rows po (hsync x) ps),
    ((CWT).syncDeclining_def _).2 (decl_slot n f hf is_byz hbyz sch rows hslot ps),
    c1_slot n f hf is_byz hbyz ps, c2_slot n f hf is_byz hbyz sch hstart po hpo ps,
    pod_slot n f hf is_byz hbyz sch rows ps⟩

include hprop hrot in
/-- **Corollary 4 (`cor:chorus-correctness-within-cadence`)**, on a fixed
schedule: within Cadence, every slot's Chorus part meets every caller
condition of Chorus's timed contract (`Corollary4Claim`). -/
theorem corollary4 :
    Corollary4Claim n f hf is_byz hbyz (is_proposer := is_proposer) (well_encoded := well_encoded)
      (mvba_init_state := mvba_init_state) (mvalid := mvalid) (mleader := mleader)
      (Phase := Phase) (PathChoice := PathChoice) sch thO hprop hrot :=
  fun hB hstart _ _ hs _ ps =>
    corollary4_conditions n f hf is_byz hbyz sch hprop hrot hs hB hstart ps

include hprop hrot in
/-- **Corollary 4: every slot finalizes by `T_s + Λ`, within Cadence**
([FixedSchedule.md](../../docs/FixedSchedule.md) §3, Termination) — Chorus's
`bounded_finalization` on every slot's part of an admissible composed run,
at `t = T_s`, with no caller premise left: every correct validator
finalizes every slot, whoever participates in it. -/
theorem corollary4_finalization (hs : SysSync n f hf is_byz hbyz sch r)
    (hB : FixedSchedule.GateWidth sch.B thO) (hstart : FixedSchedule.StartTimes sch.start₀ sch.τ thO) :
    ∀ x j, ¬ (fmF n f hf is_byz hbyz).byz j →
      ∃ m V, r.clk m ≤ max r.gst (sch.D x) + sch.Λ ∧ (SCI).finalized ((r.at' m).sc_state x) j V := by
  obtain ⟨rows, ⟨po, hpo⟩, hslot⟩ := hs
  have hsync := openings_sync n f hf is_byz hbyz sch hprop hrot rows hslot po hpo hB
  intro x j hj
  obtain ⟨m0, -, hpd0⟩ := pod_composed n f hf is_byz hbyz sch rows hj
  obtain ⟨ps, hps⟩ := hslot x ⟨m0, j, hj, hpd0⟩
  have hfin := (CWT).bounded_finalization (partRun ps) hps
    (sync_slot n f hf is_byz hbyz sch rows po (hsync x) ps) (c1_slot n f hf is_byz hbyz ps)
    (c2_slot n f hf is_byz hbyz sch hstart po hpo ps) (max r.gst (sch.D x))
    (pod_slot n f hf is_byz hbyz sch rows ps) j hj
  obtain ⟨m1, hm1, V, hV⟩ := (partRun_byGstBound_iff ps _ _ _).1 hfin
  change r.clk m1 ≤ max (max r.gst (sch.D x)) r.gst + sch.Λ at hm1
  rw [max_eq_left (le_max_left r.gst (sch.D x))] at hm1
  exact ⟨m1, V, hm1, hV⟩

include hprop hrot in
/-- **Corollary 4: `ℓ`-Termination of every slot, within Cadence** — Chorus's
`bounded_termination` (Lemma 11 (`lemma:chorus-termination`), `ℓ = 5Δ +
ℓ_MVBA` at `δ = 0`) on every slot's part of an admissible composed run, with
no caller premise left. -/
theorem corollary4_bounded_termination (hs : SysSync n f hf is_byz hbyz sch r)
    (hB : FixedSchedule.GateWidth sch.B thO) (hstart : FixedSchedule.StartTimes sch.start₀ sch.τ thO)
    {x : ℕ} (ps : (PS x).Projection ((LS x) r).toLRun) (hps : (CT).Admissible (partRun ps)) :
    ∀ t, (∀ i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true →
        (partRun ps).byTime t (fun st => (SCI).participating st i)) →
      ∀ j, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz j = true →
        (partRun ps).byGstBound t (CWT).ℓ (fun st => ∃ V, (SCI).finalized st j V) := by
  obtain ⟨h1, -, h2, h3, -⟩ := corollary4_conditions n f hf is_byz hbyz sch hprop hrot hs hB hstart ps
  exact (CWT).bounded_termination (partRun ps) hps h1 h2 h3

include hprop hrot in
/-- **Corollary 4: `d_tot`-Totality of every slot, within Cadence** —
Chorus's `totality` (Proposition 4 (`prop:chorus-totality`), `d_tot = Δ` at
`δ = 0`) on every slot's part of an admissible composed run, with no caller
premise left. -/
theorem corollary4_totality (hs : SysSync n f hf is_byz hbyz sch r)
    (hB : FixedSchedule.GateWidth sch.B thO)
    {x : ℕ} (ps : (PS x).Projection ((LS x) r).toLRun) (hps : (CT).Admissible (partRun ps)) :
    ∀ k i V, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true →
      (SCI).finalized ((partRun ps).at' k) i V →
      ∀ j, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz j = true →
        (partRun ps).byGstBound ((partRun ps).clk k) (CWT).d_tot
          (fun st => ∃ V', (SCI).finalized st j V') := by
  obtain ⟨rows, ⟨po, hpo⟩, hslot⟩ := hs
  have hsync := openings_sync n f hf is_byz hbyz sch hprop hrot rows hslot po hpo hB
  exact (CWT).totality (partRun ps) hps
    (((CWT).syncParticipation_def _).2 (sync_slot n f hf is_byz hbyz sch rows po (hsync x) ps))
    (((CWT).syncDeclining_def _).2 (decl_slot n f hf is_byz hbyz sch rows hslot ps))
    (c1_slot n f hf is_byz hbyz ps)

include hprop hrot in
/-- **Corollary 4: Termination of every slot, within Cadence** — Module 1
(`mod:slotconsensus`)'s Termination (`Chorus.chorusTemporal`'s
`termination`) on every slot's part of an admissible composed run: if every
correct validator participates, every correct validator finalizes. Its one
caller condition, C1, is discharged. -/
theorem corollary4_termination
    {x : ℕ} (ps : (PS x).Projection ((LS x) r).toLRun) (hps : (CT).Admissible (partRun ps)) :
    (∀ i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true →
        (partRun ps).eventually (fun st => (SCI).participating st i)) →
      ∀ j, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz j = true →
        (partRun ps).eventually (fun st => ∃ V, (SCI).finalized st j V) := fun hpart =>
  (CT).termination (partRun ps) hps hpart (c1_slot n f hf is_byz hbyz ps)

end Main

end Composed

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'Composed.caller_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.caller_totality

/--
info: 'Composed.caller_finalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.caller_finalization

/--
info: 'Composed.openings_sync' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.openings_sync

/--
info: 'Composed.completion_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.completion_in

/--
info: 'Composed.recovery_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.recovery_in

/--
info: 'Composed.corollary4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.corollary4

/--
info: 'Composed.corollary4_finalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.corollary4_finalization

/--
info: 'Composed.corollary4_bounded_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.corollary4_bounded_termination

/--
info: 'Composed.corollary4_totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.corollary4_totality

/--
info: 'Composed.corollary4_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.corollary4_termination
