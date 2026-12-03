import Cadence.Composed.Witness.Steps

/-! # Composed.Witness.Orch — the gate meets its timing model on the composed witness

[FixedSchedule.md](../../../docs/FixedSchedule.md) §6, stage X3.
`OrchAdmissible` ([Composed/Schedule.lean](../Schedule.lean)) on the run of
[Steps.lean](Steps.lean). The gate's state can stutter at every index (its
`tick` to the time it already reads), so its part of the run is stepped at
every index and is the composed run read off at the orchestrator
(`partRun_at'_of_all`). Its labelled run is the gate's run of
[Steps.lean](Steps.lean) (`grun`), and it meets `FixedSchedule.Sync`:

* **(P-open)**: every correct validator opens slot `s` at time `s`, its
  starting time, which is no later than any time its local conditions for
  `s` hold;
* **one clock**: the clock is the plateau, and so is `now`. -/

namespace Composed.Witness

open Cadence Chorus
open scoped Cadence.Timed

attribute [local instance] Chorus.Witness.nsetC Chorus.Witness.cntC natViewOrder FM OSI SCI

/-! ## The gate's run -/

/-- **The gate's labelled run** under the composed run: its states, its own
labels (a `tick` in place where the composed step is not its), the plateau
clock, GST 0. -/
noncomputable def grun : FixedSchedule.TGateRun (fm := FM) thO :=
  plateauRun 50 (by decide) gate clbl oholds ostarts (fun _ _ _ => ostep _)

@[simp] theorem grun_at' (n : ℕ) : grun.at' n = gate n := rfl
@[simp] theorem grun_lbl (n : ℕ) : grun.lbl n = clbl n := rfl
@[simp] theorem grun_clk (n : ℕ) : grun.clk n = n / 50 := rfl

/-! ## One clock, and (P-open) -/

/-- **One clock**: the run's clock is the gate's `now`. -/
theorem clockAgrees : FixedSchedule.ClockAgrees (fm := FM) grun := fun _ => rfl

/-- **(P-open)**: a correct validator has opened slot `s` by the later of
the current clock and `s`'s starting time. -/
theorem openPunctual : FixedSchedule.OpenPunctual (fm := FM) grun := by
  intro N i s hi _
  have hi := (correct_iff i).1 hi
  refine ⟨max N (s * 50 + 31 + i.val), le_max_left _ _, ?_, ?_⟩
  · show max N (s * 50 + 31 + i.val) / 50 ≤ max (N / 50) s
    rcases le_total N (s * 50 + 31 + i.val) with h | h
    · rw [max_eq_right h]; have : (s * 50 + 31 + i.val) / 50 = s := by omega
      rw [this]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  · show decide _ = true
    simp only [decide_eq_true_eq]
    omega

/-- **The gate's timing model**, on its labelled run. -/
theorem gsync : FixedSchedule.Sync (fm := FM) grun := ⟨openPunctual, clockAgrees⟩

/-! ## The orchestrator's part -/

/-- The orchestrator, as a component of the composed system. -/
noncomputable abbrev OC := orchC 4 1 rfl isByz Chorus.Witness.hbyz thO thS thM thG

theorem orch_all (n : ℕ) : OSI.trans (OC.proj (run.at' n)) (OC.proj (run.at' (n + 1))) :=
  ⟨clbl n, ostep n⟩

/-- The orchestrator's part of the run is the gate's run, read as a run of
its contract. -/
theorem grun_contract : FixedSchedule.contractRun grun = partRun (projOfAll orch_all) := by
  refine timedRun_ext (fun k => ?_) (fun k => ?_) rfl
  · rw [partRun_at'_of_all orch_all]; rfl
  · rw [partRun_clk_of_all orch_all]; rfl

/-- **The gate meets its timing model on the composed witness.** -/
theorem orchAdmissible : OrchAdmissible 4 1 rfl isByz Chorus.Witness.hbyz run :=
  ⟨projOfAll orch_all, grun, grun_contract, gsync⟩

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.orchAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.orchAdmissible
