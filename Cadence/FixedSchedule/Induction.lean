import Cadence.FixedSchedule.Schedule
import Cadence.FixedSchedule.Actions

/-! # FixedSchedule.Induction — synchronized openings, completion on the schedule, `Λ`-Recovery

[FixedSchedule.md](../../docs/FixedSchedule.md) §4.3 and §4.4, stage O2:
the three timed targets of [Schedule.lean](Schedule.lean), each by one
induction on the slot number. They take the place of the Conductor's window
induction and recovery proof ([Conductor/Induction.lean](../Conductor/Induction.lean),
[Conductor/Recovery.lean](../Conductor/Recovery.lean)).

> **`FixedSchedule.totality`** (`TotalityClaim`) — if the caller's
> completions are total ((R-tot) at `d`), then for every slot, once a
> correct validator has opened it at clock `c`, every correct validator
> opens it by `max(c, GST) + d`. `FixedSchedule.totality_eventual` is the
> eventual form, Module 2 (`mod:orchestrator_2`)'s Totality.

> **`FixedSchedule.completion`** (`CompletionClaim`) — if in addition the
> caller's completions are on the schedule ((R-fin) at `d`, `Δ`, `Λ`), every
> correct validator has opened and completed every slot `s` by `T_s + Λ`,
> with `T_s = max(GST, start(s) + Δ)`. The parameter assumption is not a
> premise.

> **`FixedSchedule.recovery`** (`RecoveryClaim`) — under the same rely and
> the one parameter assumption `Δ + Λ ≤ B • τ`, every slot whose starting
> time is at least `GST + Λ` is opened by every correct validator by its
> starting time. `FixedSchedule.opened_by` is the statement for every slot:
> it is opened by `max(start(s), GST + Λ)`.

## The one step all three share

`open_by`: a correct validator opens `s` by time `X`, if by `X` the run has
begun, `s` has started, and the validator has opened every smaller slot and
completed every slot behind `s`. These are the rule's three conditions
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.1); the finitely many
facts hold together at one index with clock at most `X`, and the punctual
opening (`OpenPunctual`) fires by the later of that index's clock and the
starting time.

## The three inductions

* **Synchronized openings.** A correct `p_i` has opened `s` at clock `c`.
  It has opened every smaller slot (`safety [opened_prefix_closed]`) and
  completed every slot behind `s` (`safety [gate_completed]`), and `s` has
  started (`safety [opened_after_start]`, one clock). By the induction
  hypothesis and (R-tot), every correct `p_j` has those openings and
  completions by `max(c, GST) + d`, and `open_by` applies.
* **Completion on the schedule.** By the induction hypothesis the smaller
  slots are opened and completed by their own bounds `T_{s'} + Λ`, which do
  not exceed `T_s + Λ` because the starting times do not decrease. So `s`
  is opened by `T_s + Λ` (`open_by`), and (R-fin), whose antecedent is the
  synchronized openings above, completes it by the later of its opening and
  `T_s + Λ`.
* **Recovery.** Every correct validator opens `s` by
  `M_s = max(start(s), GST + Λ)`. A slot `s'` behind `s` is opened by
  `M_{s'} ≤ M_s`, and (R-fin) completes it by the later of that and
  `max(GST, start(s') + Δ) + Λ`. The parameter assumption is what makes the
  last term at most `M_s`: `start(s') + Δ + Λ ≤ start(s') + B • τ ≤
  start(s)`. For a slot with `GST + Λ ≤ start(s)`, `M_s` is its starting
  time. -/

namespace FixedSchedule

open Cadence
open Classical
open scoped Cadence.Timed

attribute [local instance] natSlotOrder

/-! ## Moving along the run -/

section Run

variable {node : Type} [Inhabited node] [fm : FaultModel node]
  {time : Type} [LinearOrder time] [Inhabited time]
  {th : FixedSchedule.Theory ℕ time node} {r : TGateRun th}

/-- The later of two indices whose clocks are at most `X` has its clock at
most `X`. -/
theorem clk_max_le {m n : ℕ} {X : time} (hm : r.clk m ≤ X) (hn : r.clk n ≤ X) :
    r.clk (max m n) ≤ X := by
  rcases le_total m n with h | h
  · rw [max_eq_right h]; exact hn
  · rw [max_eq_left h]; exact hm

/-- An opening stands along the run. -/
theorem opened_persists (j : node) (s : ℕ) :
    ∀ n, Opened (r.at' n) j s → Opened (r.at' (n + 1)) j s :=
  fun n => opened_mono_tr (r.steps n) j s

/-- A completion stands along the run. -/
theorem completed_persists (j : node) (s : ℕ) :
    ∀ n, Completed (r.at' n) j s → Completed (r.at' (n + 1)) j s :=
  fun n => completed_mono_tr (r.steps n) j s

/-- An opening at one index holds at every later one. -/
theorem opened_later {j : node} {s : ℕ} {m n : ℕ} (h : Opened (r.at' m) j s) (hmn : m ≤ n) :
    Opened (r.at' n) j s :=
  r.toLRun.mono (P := fun st => Opened st j s) (opened_persists j s) h n hmn

/-- A completion at one index holds at every later one. -/
theorem completed_later {j : node} {s : ℕ} {m n : ℕ} (h : Completed (r.at' m) j s)
    (hmn : m ≤ n) : Completed (r.at' n) j s :=
  r.toLRun.mono (P := fun st => Completed st j s) (completed_persists j s) h n hmn

/-- **The step all three inductions share**: a correct validator opens `s`
by time `X`, if by `X` the run has begun, `s` has started, and the
validator has opened every smaller slot and completed every slot behind `s`
— the rule's three conditions ([FixedSchedule.md](../../docs/FixedSchedule.md)
§2.1). The finitely many openings and completions hold together at one
index with clock at most `X`; the punctual opening (`OpenPunctual`) fires
by the later of that clock and the starting time. -/
theorem open_by (hpunct : OpenPunctual r) {B : ℕ} (hB : GateWidth B th) {i : node}
    (hi : ¬ fm.byz i) {s : ℕ} {X : time} (h0 : r.clk 0 ≤ X) (hstart : th.start_time s ≤ X)
    (hopen : ∀ s', s' < s → ∃ m, r.clk m ≤ X ∧ Opened (r.at' m) i s')
    (hcomp : ∀ s', s' + B ≤ s → ∃ m, r.clk m ≤ X ∧ Completed (r.at' m) i s') :
    ∃ m, r.clk m ≤ X ∧ Opened (r.at' m) i s := by
  obtain ⟨N1, -, hc1, h1⟩ := r.withinFrom_forall (fun (a : ℕ) st => Opened st i a)
    (fun a n => opened_persists i a n) 0 X h0 (List.range s) (fun a ha => by
      obtain ⟨m, hm, ho⟩ := hopen a (List.mem_range.1 ha)
      exact ⟨m, Nat.zero_le _, hm, ho⟩)
  obtain ⟨N2, -, hc2, h2⟩ := r.withinFrom_forall
    (fun (a : ℕ) st => a + B ≤ s → Completed st i a)
    (fun a n h ha => completed_persists i a n (h ha)) 0 X h0 (List.range (s + 1)) (fun a _ => by
      by_cases ha : a + B ≤ s
      · obtain ⟨m, hm, hc⟩ := hcomp a ha
        exact ⟨m, Nat.zero_le _, hm, fun _ => hc⟩
      · exact ⟨0, le_rfl, h0, fun h => (ha h).elim⟩)
  have hgate : GateOpen th (r.at' (max N1 N2)) i s :=
    ⟨fun a ha => opened_later (h1 a (List.mem_range.2 ha)) (le_max_left _ _),
      fun a ha => by
        have hle := (hB a s).1 ha
        exact completed_later (h2 a (List.mem_range.2 (by omega)) hle) (le_max_right _ _)⟩
  obtain ⟨n, -, hcn, hop⟩ := hpunct _ i s hi hgate
  exact ⟨n, le_trans hcn (max_le (clk_max_le hc1 hc2) hstart), hop⟩

end Run

/-! ## The contract's conditions, read on the run -/

section Conditions

variable {node : Type} [Inhabited node] [fm : FaultModel node]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time]
  {th : FixedSchedule.Theory ℕ time node} {r : TGateRun th}

/-- **The openings of `s` are synchronized within `d`** (the form of
Definition 6 (`def:window-synchronized`)'s second condition, for one slot):
once a correct validator has opened `s`, at index `n`, every correct
validator opens it by `max(clk n, GST) + d`. -/
def OpenSync (r : TGateRun th) (d : time) (s : ℕ) : Prop :=
  ∀ n i, ¬ fm.byz i → Opened (r.at' n) i s →
    ∀ j, ¬ fm.byz j → ∃ m, r.clk m ≤ max (r.clk n) r.gst + d ∧ Opened (r.at' m) j s

/-- **The completions of `s` are synchronized within `d`** (Definition 6
(`def:window-synchronized`)'s third condition, for one slot). -/
def CompSync (r : TGateRun th) (d : time) (s : ℕ) : Prop :=
  ∀ n i, ¬ fm.byz i → Completed (r.at' n) i s →
    ∀ j, ¬ fm.byz j → ∃ m, r.clk m ≤ max (r.clk n) r.gst + d ∧ Completed (r.at' m) j s

/-- The orchestrator contract's reading of synchronized openings, on
`contractRun`, is `OpenSync`. -/
theorem openSync_iff {d : time} {s : ℕ} :
    (gateSafety th).OpeningsSyncWithin (contractRun r) s d ↔ OpenSync r d s := by
  simp only [OrchestratorSafety.OpeningsSyncWithin, TimedRun.byGstBound_iff]
  rfl

/-- The contract's reading of synchronized completions is `CompSync`. -/
theorem compSync_iff {d : time} {s : ℕ} :
    (gateSafety th).CompletionsSyncWithin (contractRun r) s d ↔ CompSync r d s := by
  simp only [OrchestratorSafety.CompletionsSyncWithin, TimedRun.byGstBound_iff]
  rfl

/-- **(R-tot), read on the run**: synchronized openings of `s` give
synchronized completions. -/
theorem comp_of_open {d : time}
    (hcall : (gateSafety th).CallerTotality (contractRun r) d) {s : ℕ}
    (h : OpenSync r d s) : CompSync r d s :=
  compSync_iff.1 (hcall s (openSync_iff.2 h))

/-- **(R-fin), read on the run**: a correct validator that has opened a
slot `s` with synchronized openings, at index `n`, has completed it by
`max(clk n, max(GST, start(s) + Δ) + Λ)`. -/
theorem callerFinalization_iff {d Δ Λ : time} :
    (gateSafety th).CallerFinalization (contractRun r) d Δ Λ ↔
      ∀ s, OpenSync r d s → ∀ n i, ¬ fm.byz i → Opened (r.at' n) i s →
        ∃ m, r.clk m ≤ max (r.clk n) (max r.gst (th.start_time s + Δ) + Λ) ∧
          Completed (r.at' m) i s := by
  rw [OrchestratorSafety.callerFinalization_iff]
  exact ⟨fun h s hs => h s (openSync_iff.2 hs), fun h s hs => h s (openSync_iff.1 hs)⟩

end Conditions

/-! ## The inductions on the slot number -/

section Induction

variable {node : Type} [Inhabited node] [fm : FaultModel node]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time] [IsOrderedAddMonoid time]
  {th : FixedSchedule.Theory ℕ time node} {r : TGateRun th}

/-- **The openings of every slot are synchronized within `d`**
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.3, "Openings are
synchronized"), by induction on the slot number. A correct `p_i` has opened
`s` at clock `c`: it has opened every smaller slot and completed every slot
behind `s`, and `s` has started. By the induction hypothesis and (R-tot),
every correct `p_j` has those openings and completions by
`max(c, GST) + d`, so its punctual opening fires by then (`open_by`). -/
theorem open_sync (hsync : Sync r) {B : ℕ} (hB : GateWidth B th) (hB1 : 1 ≤ B) {d : time}
    (hd : 0 ≤ d) (hcall : (gateSafety th).CallerTotality (contractRun r) d) :
    ∀ s, OpenSync r d s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    obtain ⟨hpunct, hclock⟩ := hsync
    intro n i hi hop j hj
    have hrn := r.reachable n
    have hX : r.clk n ≤ max (r.clk n) r.gst + d :=
      le_trans (le_max_left _ _) (le_add_of_nonneg_right hd)
    refine open_by hpunct hB hj (le_trans (r.clk_le_of_le (Nat.zero_le n)) hX)
      (le_trans ?_ hX) ?_ ?_
    · rw [hclock n]
      exact FixedSchedule.reachable_opened_after_start hrn i s ⟨hi, hop⟩
    · intro s' hlt
      exact ih s' hlt n i hi
        (FixedSchedule.reachable_opened_prefix_closed hrn i s s' ⟨hi, hop, Nat.le_of_lt hlt⟩) j hj
    · intro s' hle
      exact comp_of_open hcall (ih s' (by omega)) n i hi
        (FixedSchedule.reachable_gate_completed hrn i s s' ⟨hi, hop, (hB s' s).2 hle⟩) j hj

/-- **Every slot is opened and completed by `T_s + Λ`**
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.4, first paragraph), by
induction on the slot number, with `T_s = max(GST, start(s) + Δ)`. The
smaller slots are opened and completed by their own bounds, which do not
exceed `T_s + Λ` since the starting times do not decrease; so `s` is opened
by `T_s + Λ` (`open_by`), and (R-fin) completes it by the later of its
opening and `T_s + Λ`. -/
theorem complete_by (hsync : Sync r) {B : ℕ} (hB : GateWidth B th) (hB1 : 1 ≤ B)
    {d Δ Λ : time} (hd : 0 ≤ d) (hΔΛ : 0 ≤ Δ + Λ) (hmono : StartsMonotone th)
    (hgen : GenesisBeforeStart th)
    (hcall : (gateSafety th).CallerTotality (contractRun r) d)
    (hfin : (gateSafety th).CallerFinalization (contractRun r) d Δ Λ) :
    ∀ s i, ¬ fm.byz i →
      ∃ m, r.clk m ≤ max r.gst (th.start_time s + Δ) + Λ ∧
        Opened (r.at' m) i s ∧ Completed (r.at' m) i s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i hi
    have hT : ∀ s', s' ≤ s →
        max r.gst (th.start_time s' + Δ) + Λ ≤ max r.gst (th.start_time s + Δ) + Λ :=
      fun s' h => add_le_add_left (max_le_max le_rfl (add_le_add_left (hmono s' s h) _)) _
    have hstart : th.start_time s ≤ max r.gst (th.start_time s + Δ) + Λ :=
      calc th.start_time s ≤ th.start_time s + (Δ + Λ) := le_add_of_nonneg_right hΔΛ
        _ = th.start_time s + Δ + Λ := (add_assoc _ _ _).symm
        _ ≤ max r.gst (th.start_time s + Δ) + Λ := add_le_add_left (le_max_right _ _) _
    have h0 : r.clk 0 ≤ max r.gst (th.start_time s + Δ) + Λ := by
      rw [hsync.2 0, init_clock r.starts]
      exact le_trans hgen (le_trans (hmono 0 s (Nat.zero_le _)) hstart)
    obtain ⟨n, hcn, hop⟩ := open_by hsync.1 hB hi h0 hstart
      (fun s' hlt => by
        obtain ⟨m, hm, ho, -⟩ := ih s' hlt i hi
        exact ⟨m, le_trans hm (hT s' hlt.le), ho⟩)
      (fun s' hle => by
        obtain ⟨m, hm, -, hc⟩ := ih s' (by omega) i hi
        exact ⟨m, le_trans hm (hT s' (by omega)), hc⟩)
    obtain ⟨m, hcm, hc⟩ :=
      callerFinalization_iff.1 hfin s (open_sync hsync hB hB1 hd hcall s) n i hi hop
    exact ⟨max n m, clk_max_le hcn (le_trans hcm (max_le hcn le_rfl)),
      opened_later hop (le_max_left _ _), completed_later hc (le_max_right _ _)⟩

/-- **Every slot is opened by `max(start(s), GST + Λ)`**
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.4, "Recovery"), by
induction on the slot number. A slot `s'` behind `s` is opened by its own
bound, at most this one, and (R-fin) completes it by the later of that and
`max(GST, start(s') + Δ) + Λ`. The parameter assumption `Δ + Λ ≤ B • τ`
puts `start(s') + Δ + Λ` at or before `start(s)`, since `s'` is at least
`B` slots below `s`; so the gate of `s` is open by the bound, and `open_by`
applies. -/
theorem opened_by (hsync : Sync r) {B : ℕ} (hB : GateWidth B th) (hB1 : 1 ≤ B)
    {d Δ Λ start₀ τ : time} (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hstart : StartTimes start₀ τ th)
    (hgen : GenesisBeforeStart th) (hparam : Δ + Λ ≤ B • τ)
    (hcall : (gateSafety th).CallerTotality (contractRun r) d)
    (hfin : (gateSafety th).CallerFinalization (contractRun r) d Δ Λ) :
    ∀ s i, ¬ fm.byz i →
      ∃ m, r.clk m ≤ max (th.start_time s) (r.gst + Λ) ∧ Opened (r.at' m) i s := by
  have hmono := hstart.monotone hτ
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i hi
    have hM : ∀ s', s' ≤ s →
        max (th.start_time s') (r.gst + Λ) ≤ max (th.start_time s) (r.gst + Λ) :=
      fun s' h => max_le_max (hmono s' s h) le_rfl
    have h0 : r.clk 0 ≤ max (th.start_time s) (r.gst + Λ) := by
      rw [hsync.2 0, init_clock r.starts]
      exact le_trans hgen (le_trans (hmono 0 s (Nat.zero_le _)) (le_max_left _ _))
    refine open_by hsync.1 hB hi h0 (le_max_left _ _) ?_ ?_
    · intro s' hlt
      obtain ⟨m, hm, ho⟩ := ih s' hlt i hi
      exact ⟨m, le_trans hm (hM s' hlt.le), ho⟩
    · intro s' hle
      obtain ⟨n, hn, ho⟩ := ih s' (by omega) i hi
      obtain ⟨m, hm, hc⟩ :=
        callerFinalization_iff.1 hfin s' (open_sync hsync hB hB1 hd hcall s') n i hi ho
      -- The deadline of `s'`, `Λ` later, is not after `s` starts.
      have hfit : th.start_time s' + Δ + Λ ≤ th.start_time s :=
        calc th.start_time s' + Δ + Λ = start₀ + s' • τ + (Δ + Λ) := by
              rw [hstart s', add_assoc]
          _ ≤ start₀ + s' • τ + B • τ := add_le_add_right hparam _
          _ = start₀ + (s' + B) • τ := by rw [add_nsmul, add_assoc]
          _ ≤ start₀ + s • τ := add_le_add_right (nsmul_le_nsmul_left hτ hle) _
          _ = th.start_time s := (hstart s).symm
      have hT : max r.gst (th.start_time s' + Δ) + Λ ≤ max (th.start_time s) (r.gst + Λ) := by
        rcases le_total r.gst (th.start_time s' + Δ) with h | h
        · rw [max_eq_right h]; exact le_trans hfit (le_max_left _ _)
        · rw [max_eq_left h]; exact le_max_right _ _
      exact ⟨m, le_trans hm (max_le (le_trans hn (hM s' (by omega))) hT), hc⟩

end Induction

/-! ## The targets -/

section Targets

variable {node : Type} [Inhabited node] [fm : FaultModel node]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time] [IsOrderedAddMonoid time]

/-- **`d`-synchronized openings** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§4.3), the target `TotalityClaim` of [Schedule.lean](Schedule.lean), in the
form of `OrchestratorWithTotality.totality`: over an ordered time, with a
gate `B ≥ 1` slots wide and `0 ≤ d`, in a run with punctual openings and one
clock, if the caller's completions are total ((R-tot) at `d`), then for
every slot, once a correct validator has opened it at clock `c`, every
correct validator opens it by `max(c, GST) + d`. -/
theorem totality (B : ℕ) (d : time) (th : FixedSchedule.Theory ℕ time node) :
    TotalityClaim (fm := fm) B d th := by
  intro hB hB1 hd r hsync hcall s
  exact openSync_iff.2 (open_sync hsync hB hB1 hd hcall s)

/-- **Totality** (Module 2 (`mod:orchestrator_2`)), in the form of
`OrchestratorTemporal.totality`: under the premises of `totality`, if some
correct validator opens `s`, every correct validator eventually opens
`s`. -/
theorem totality_eventual (B : ℕ) (d : time) (th : FixedSchedule.Theory ℕ time node)
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hd : 0 ≤ d) (r : TGateRun th) (hsync : Sync r)
    (hcall : (gateSafety th).CallerTotality (contractRun r) d) :
    ∀ i j s, ¬ fm.byz i → ¬ fm.byz j →
      (contractRun r).eventually (fun st => Opened st i s) →
      (contractRun r).eventually (fun st => Opened st j s) := by
  rintro i j s hi hj ⟨n, hn⟩
  obtain ⟨m, -, hm⟩ := open_sync hsync hB hB1 hd hcall s n i hi hn j hj
  exact ⟨m, hm⟩

/-- **Completion on the schedule** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§4.4, first paragraph), the target `CompletionClaim` of
[Schedule.lean](Schedule.lean): if the caller's completions are total
((R-tot) at `d`) and on the schedule ((R-fin) at `d`, `Δ`, `Λ`), every
correct validator has opened and completed every slot `s` by `T_s + Λ`,
with `T_s = max(GST, start(s) + Δ)`. The parameter assumption is not a
premise: the bound grows with the slot number, so a slot's gate is open by
the slot's own bound. -/
theorem completion (B : ℕ) (d Δ Λ : time) (th : FixedSchedule.Theory ℕ time node) :
    CompletionClaim (fm := fm) B d Δ Λ th := by
  intro hB hB1 hd hΔΛ hmono hgen r hsync hcall hfin s i hi
  obtain ⟨m, hm, ho, hc⟩ := complete_by hsync hB hB1 hd hΔΛ hmono hgen hcall hfin s i hi
  exact ⟨m, hm, ho, hc⟩

/-- **`Λ`-Recovery** ([FixedSchedule.md](../../docs/FixedSchedule.md) §4.4),
the target `RecoveryClaim` of [Schedule.lean](Schedule.lean), in the form of
`OrchestratorTemporal.recovery`'s conclusion at `recovery_time := Λ`: under
(R-tot), (R-fin) and the one parameter assumption `Δ + Λ ≤ B • τ`, every
slot whose starting time is at least `GST + Λ` is opened by every correct
validator by its starting time. It is `opened_by` at such a slot, where
`max(start(s), GST + Λ)` is the starting time. -/
theorem recovery (B : ℕ) (d Δ Λ start₀ τ : time) (th : FixedSchedule.Theory ℕ time node) :
    RecoveryClaim (fm := fm) B d Δ Λ start₀ τ th := by
  intro hB hB1 hd hτ hstart hgen hparam r hsync hcall hfin s hs i hi
  obtain ⟨m, hm, ho⟩ := opened_by hsync hB hB1 hd hτ hstart hgen hparam hcall hfin s i hi
  rw [max_eq_left hs] at hm
  exact ⟨m, hm, ho⟩

end Targets

end FixedSchedule

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'FixedSchedule.open_sync' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.open_sync

/--
info: 'FixedSchedule.totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.totality

/--
info: 'FixedSchedule.totality_eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.totality_eventual

/--
info: 'FixedSchedule.completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.completion

/--
info: 'FixedSchedule.opened_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.opened_by

/--
info: 'FixedSchedule.recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.recovery
