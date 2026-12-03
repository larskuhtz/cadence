import Cadence.Composed.Witness.Run
import Cadence.Composed.Witness.Actions

/-! # Composed.Witness.Steps — every step of the composed witness is a transition

[FixedSchedule.md](../../../docs/FixedSchedule.md) §6, stage X3. The run of
[Run.lean](Run.lean), checked one plateau at a time: every step of plateau
`t` is a transition of the composed system for every `t` (`gstep`), and so
is the gate's own step under it (`ostep`). Each is an action of
[Actions.lean](Actions.lean) applied to the closed-form states: its guards
are linear arithmetic over the index, and so is every field of the
post-state. -/

namespace Composed.Witness

open Cadence Chorus
open scoped Cadence.Timed

attribute [local instance] Chorus.Witness.nsetC Chorus.Witness.cntC natViewOrder FM OSI SCI

/-! ## Index arithmetic -/

/-- Position `j` of plateau `t`. -/
theorem idx_eq (n : ℕ) : n = n / 50 * 50 + n % 50 := (Nat.div_add_mod' n 50).symm

theorem pos_lt (n : ℕ) : n % 50 < 50 := Nat.mod_lt n (by decide)

@[simp] theorem nd_val (k : ℕ) : (nd k).val = k % 4 := rfl

/-- Normalise a field equation of the closed-form states to arithmetic. -/
local macro "farith" : tactic =>
  `(tactic| (
    try simp only [gate, gs]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, nd_val]
    omega))

/-! ## The gate's fields between two indices -/

theorem gate_now (n : ℕ) (h : n % 50 ≠ 49) : (gate (n + 1)).now = (gate n).now := by
  have := idx_eq n; have := pos_lt n
  show (n + 1) / 50 = n / 50
  omega

theorem gate_opened (n : ℕ) (h : n % 50 < 30 ∨ 32 < n % 50) :
    (gate (n + 1)).opened = (gate n).opened := by
  have := idx_eq n; have := pos_lt n
  funext i s
  have := i.isLt
  simp only [gate, decide_eq_decide]
  omega

theorem gate_completed (n : ℕ) (h : n % 50 < 24 ∨ 26 < n % 50 ∨ n / 50 = 0) :
    (gate (n + 1)).completed = (gate n).completed := by
  have := idx_eq n; have := pos_lt n
  funext i s
  have := i.isLt
  simp only [gate, decide_eq_decide]
  omega

/-! ## The gate's steps -/

/-- The gate's transition system at the witness's types. -/
noncomputable abbrev ORTS := FixedSchedule.relationalTransitionSystem ℕ ℕ (Fin 4)

/-- **A `tick` in place**, at a position with no gate event. -/
theorem ostep_stay (n : ℕ) (h49 : n % 50 ≠ 49) (hc : n % 50 < 24 ∨ 26 < n % 50 ∨ n / 50 = 0)
    (ho : n % 50 < 30 ∨ 32 < n % 50) :
    ORTS.tr thO (gate n) (.tick (n / 50)) (gate (n + 1)) :=
  tr_tick (TotalOrder.le_refl _) (gate_now n h49) (gate_opened n ho) (gate_completed n hc)

/-- **The clock's `tick`** at the end of a plateau. -/
theorem ostep_tick (n : ℕ) (h49 : n % 50 = 49) :
    ORTS.tr thO (gate n) (.tick (n / 50 + 1)) (gate (n + 1)) := by
  have := idx_eq n
  refine tr_tick (by show n / 50 ≤ n / 50 + 1; omega) ?_ (gate_opened n (by omega))
    (gate_completed n (by omega))
  show (n + 1) / 50 = n / 50 + 1
  omega

/-- **`complete(t − 1)`** at a finalize handler. -/
theorem ostep_complete (n : ℕ) (h : 24 ≤ n % 50 ∧ n % 50 ≤ 26 ∧ 1 ≤ n / 50) :
    ORTS.tr thO (gate n) (.complete_slot (nd (n % 50 - 24)) (n / 50 - 1)) (gate (n + 1)) := by
  have := idx_eq n; have := pos_lt n
  refine tr_complete_slot ((correct_iff _).2 (by simp; omega)) ?_ ?_ (gate_now n (by omega))
    (gate_opened n (by omega)) ?_
  · simp only [gate, decide_eq_true_eq, nd_val]; omega
  · simp only [gate, decide_eq_false_iff_not, nd_val]; omega
  · intro i s; have := i.isLt; farith

/-- **`open(t)`** at `i`: slot `t` has started, every smaller slot is
opened, and every slot `33` or more below `t` is completed. -/
theorem ostep_open (n : ℕ) (h : 30 ≤ n % 50 ∧ n % 50 ≤ 32) :
    ORTS.tr thO (gate n) (.open_slot (nd (n % 50 - 30)) (n / 50)) (gate (n + 1)) := by
  have := idx_eq n; have := pos_lt n
  refine tr_open_slot ((correct_iff _).2 (by simp; omega)) ?_ ?_ ?_ ?_ (gate_now n (by omega)) ?_
    (gate_completed n (by omega))
  · simp only [gate, decide_eq_false_iff_not, nd_val]; omega
  · show n / 50 ≤ n / 50; exact le_refl _
  · intro s' hle _
    have hle : s' ≤ n / 50 := hle
    simp only [gate, decide_eq_true_eq, nd_val]; omega
  · intro s' hb
    have hb : s' + 33 ≤ n / 50 := of_decide_eq_true hb
    simp only [gate, decide_eq_true_eq, nd_val]; omega
  · intro i s; have := i.isLt; farith

/-- **Every step of the gate's run is a transition.** -/
theorem ostep (n : ℕ) : ORTS.tr thO (gate n) (clbl n) (gate (n + 1)) := by
  have := idx_eq n; have := pos_lt n
  simp only [clbl]
  split_ifs with h1 h2 h3
  · exact ostep_complete n h1
  · exact ostep_open n h2
  · exact ostep_tick n h3
  · exact ostep_stay n h3 (by omega) (by omega)

/-! ## The slots' local indices between two indices -/

/-- Index `n` is one of slot `x`'s steps. -/
def SlotStep (x n : ℕ) : Prop :=
  (x * 50 + 33 ≤ n ∧ n < x * 50 + 40) ∨ (x * 50 + 52 ≤ n ∧ n < x * 50 + 77) ∨
    (x * 50 + 90 ≤ n ∧ n < x * 50 + 99) ∨ n = x * 50 + 101 ∨ n = x * 50 + 150

/-- One block of a slot's steps across one index. -/
theorem min_succ (n a c : ℕ) :
    min (n + 1 - a) c = min (n - a) c + if a ≤ n ∧ n < a + c then 1 else 0 := by
  split_ifs <;> omega

theorem loc_succ_of {x n : ℕ} (h : SlotStep x n) : loc x (n + 1) = loc x n + 1 := by
  simp only [loc, min_succ]
  simp only [SlotStep] at h
  split_ifs <;> omega

theorem loc_succ_of_not {x n : ℕ} (h : ¬ SlotStep x n) : loc x (n + 1) = loc x n := by
  simp only [loc, min_succ]
  simp only [SlotStep] at h
  split_ifs <;> omega

/-- At index 0 every slot is at its initial local state. -/
theorem loc_zero (x : ℕ) : loc x 0 = 0 := by simp [loc]

/-! ## The slots' steps, as the contract sees them -/

theorem lab_not_input (m : ℕ) (h1 : 4 ≤ m) (h2 : m < 43) (h3 : m < 29 ∨ 31 < m) :
    ¬ Chorus.Label.isInput (lab m) := by
  interval_cases m <;> first | omega | simp [lab, Chorus.Label.isInput]

/-- An internal step of a slot's instance. -/
theorem sc_step_of (x m : ℕ) (h1 : 4 ≤ m) (h2 : m < 43) (h3 : m < 29 ∨ 31 < m) :
    SCI.step (x, cst m) (x, cst (m + 1)) :=
  ⟨rfl, lab m, lab_not_input m h1 h2 h3, cstep m h2⟩

/-- The gate's state does not change at a position without a gate event. -/
theorem gate_eq (n : ℕ) (h49 : n % 50 ≠ 49) (hc : n % 50 < 24 ∨ 26 < n % 50 ∨ n / 50 = 0)
    (ho : n % 50 < 30 ∨ 32 < n % 50) :
    gate (n + 1) = gate n := by
  have h1 := gate_now n h49
  have h2 := gate_opened n ho
  have h3 := gate_completed n hc
  revert h1 h2 h3
  generalize gate (n + 1) = a
  generalize gate n = b
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  intro h1 h2 h3
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- The local records of the composed state between two indices: what is
delivered, appended and resolved. -/
theorem gs_delivered (n : ℕ) (h : n % 50 < 24 ∨ 26 < n % 50 ∨ n / 50 = 0) :
    (gs (n + 1)).delivered = (gs n).delivered := by
  have := idx_eq n; have := pos_lt n
  funext i x v; have := i.isLt
  simp only [gs, decide_eq_decide]
  by_cases hv : v = vec x
  · simp only [hv, and_true]; omega
  · simp only [hv, and_false]

theorem gs_appended (n : ℕ) (h : n % 50 < 27 ∨ 29 < n % 50 ∨ n / 50 = 0) :
    (gs (n + 1)).appended = (gs n).appended := by
  have := idx_eq n; have := pos_lt n
  funext i x v; have := i.isLt
  simp only [gs, decide_eq_decide]
  by_cases hv : v = vec x
  · simp only [hv, and_true]; omega
  · simp only [hv, and_false]

theorem gs_resolved (n : ℕ) (h : n % 50 < 27 ∨ 29 < n % 50 ∨ n / 50 = 0) :
    (gs (n + 1)).resolved = (gs n).resolved := by
  have := idx_eq n; have := pos_lt n
  funext i x; have := i.isLt
  simp only [gs, decide_eq_decide]; omega

/-! ## The composed steps -/

/-- **An internal step of slot `x`'s instance** at local index `m`. -/
theorem gstep_sc (n x m : ℕ) (hx : SlotStep x n) (hm : loc x n = m) (h1 : 4 ≤ m) (h2 : m < 43)
    (h3 : m < 29 ∨ 31 < m) (hy : ∀ y, y ≠ x → ¬ SlotStep y n) (hgate : gate (n + 1) = gate n)
    (hd : (gs (n + 1)).delivered = (gs n).delivered) (ha : (gs (n + 1)).appended = (gs n).appended)
    (hr : (gs (n + 1)).resolved = (gs n).resolved) :
    SYS.tr thG (gs n) (.sc_step x (x, cst (m + 1))) (gs (n + 1)) := by
  refine tr_sc_step (orch := OSI) (sc := SCI) ?_ hgate ?_ hr hd ha
  · show SCI.step (x, cst (loc x n)) _
    rw [hm]; exact sc_step_of x m h1 h2 h3
  · intro y
    by_cases hyx : y = x
    · subst hyx; rw [if_pos rfl]
      show (y, cst (loc y (n + 1))) = _
      rw [loc_succ_of hx, hm]
    · rw [if_neg hyx]
      show (y, cst (loc y (n + 1))) = (y, cst (loc y n))
      rw [loc_succ_of_not (hy y hyx)]

/-- Validator `k`'s participation in a slot, its first `k` local steps. -/
theorem sc_participate_of (x k : ℕ) (hk : k < 3) :
    SCI.participate (x, cst k) (nd k) (x, cst (k + 1)) := by
  refine ⟨rfl, ?_⟩
  have := cstep k (by omega)
  interval_cases k <;> exact this

/-- Validator 0's proposal, the slot's local step 3. -/
theorem sc_propose_of (x : ℕ) : SCI.propose (x, cst 3) 0 () (x, cst 4) :=
  ⟨rfl, cstep 3 (by decide)⟩

/-- Validator `k`'s `abandon()`, the slot's local step `29 + k`. -/
theorem sc_abandon_of (x k : ℕ) (hk : k < 3) :
    SCI.abandon (x, cst (29 + k)) (nd k) (x, cst (29 + k + 1)) := by
  refine ⟨rfl, ?_⟩
  have := cstep (29 + k) (by omega)
  interval_cases k <;> exact ⟨_, this⟩

/-- **Validator `k` has finalized** a slot from its local step `27 + k` on,
with the slot's vector: validator 0's root, nothing for the others. -/
theorem sc_finalized_of (x k m : ℕ) (hk : k < 3) (hm : 26 + k < m) :
    SCI.finalized (x, cst m) (nd k) (vec x) := by
  refine ⟨?_, ?_⟩
  · show decide _ = true
    simp only [decide_eq_true_eq, nd_val]; omega
  · show vec x = (x, decisionVector thS (cst m) (nd k))
    simp only [vec, Prod.mk.injEq, true_and]
    funext J
    simp only [decisionVector, thS, Cadence.chorusTheory, decide_eq_true_eq]
    by_cases hJ : J.val = 0
    · have hex : ∃ M, CommittedPos (cst m) (nd k) J M := ⟨(), by
        show decide _ = true; simp only [decide_eq_true_eq, nd_val]; omega⟩
      rw [if_pos hJ, if_pos hJ, dif_pos hex]
    · rw [if_neg hJ, if_neg hJ]

/-- **An orchestrator step** at a position where no slot steps. -/
theorem gstep_orch (n : ℕ) (hs : ∀ y, ¬ SlotStep y n) (hnc : ¬ FixedSchedule.Label.isComplete (clbl n))
    (hd : (gs (n + 1)).delivered = (gs n).delivered) (ha : (gs (n + 1)).appended = (gs n).appended)
    (hr : (gs (n + 1)).resolved = (gs n).resolved) :
    SYS.tr thG (gs n) (.orch_step (gate (n + 1))) (gs (n + 1)) := by
  refine tr_orch_step (orch := OSI) (sc := SCI) ⟨clbl n, hnc, ostep n⟩ rfl ?_ hr hd ha
  funext y
  show (y, cst (loc y (n + 1))) = (y, cst (loc y n))
  rw [loc_succ_of_not (hs y)]

/-- Expose a slot's post-state field. -/
theorem sc_field (n x m : ℕ) (hx : SlotStep x n) (hm : loc x n = m) (hy : ∀ y, y ≠ x → ¬ SlotStep y n)
    (y : ℕ) [Decidable (y = x)] :
    (gs (n + 1)).sc_state y = if y = x then (x, cst (m + 1)) else (gs n).sc_state y := by
  by_cases hyx : y = x
  · subst hyx; rw [if_pos rfl]
    show (y, cst (loc y (n + 1))) = _
    rw [loc_succ_of hx, hm]
  · rw [if_neg hyx]
    show (y, cst (loc y (n + 1))) = (y, cst (loc y n))
    rw [loc_succ_of_not (hy y hyx)]

/-- **Validator `k`'s participation in slot `t`**, at position `33 + k`. -/
theorem gstep_open (n k : ℕ) (hk : k < 3) (hj : n % 50 = 33 + k) :
    SYS.tr thG (gs n) (.on_open (nd k) (n / 50) (n / 50, cst (k + 1))) (gs (n + 1)) := by
  have := idx_eq n; have := pos_lt n
  have hx : SlotStep (n / 50) n := by simp only [SlotStep]; omega
  have hm : loc (n / 50) n = k := by simp only [loc]; omega
  refine tr_on_open (orch := OSI) (sc := SCI) ((correct_iff _).2 (by simp; omega)) ?_ ?_ ?_
    (gate_eq n (by omega) (by omega) (by omega))
    (fun y => @sc_field n _ k hx hm (fun y hy => by simp only [SlotStep]; omega) y (Classical.propDecidable _))
    (gs_resolved n (by omega)) (gs_delivered n (by omega)) (gs_appended n (by omega))
  · show decide _ = true; simp only [decide_eq_true_eq, nd_val]; omega
  · show ¬ (cst (loc _ n)).participating _ = true
    rw [hm]; simp only [cst, decide_eq_true_eq, nd_val]; omega
  · show SCI.participate (n / 50, cst (loc _ n)) _ _
    rw [hm]; exact sc_participate_of _ k hk

/-- **Validator 0's proposal in slot `t`**, at position 36. -/
theorem gstep_propose (n : ℕ) (hj : n % 50 = 36) :
    SYS.tr thG (gs n) (.on_propose 0 (n / 50) () (n / 50, cst 4)) (gs (n + 1)) := by
  have := idx_eq n; have := pos_lt n
  have hx : SlotStep (n / 50) n := by simp only [SlotStep]; omega
  have hm : loc (n / 50) n = 3 := by simp only [loc]; omega
  refine tr_on_propose (orch := OSI) (sc := SCI) ((correct_iff _).2 (by decide)) ?_ ?_ rfl ?_ ?_
    (gate_eq n (by omega) (by omega) (by omega))
    (fun y => @sc_field n _ 3 hx hm (fun y hy => by simp only [SlotStep]; omega) y (Classical.propDecidable _))
    (gs_resolved n (by omega)) (gs_delivered n (by omega)) (gs_appended n (by omega))
  · show decide _ = true; simp only [decide_eq_true_eq]; omega
  · show (cst (loc _ n)).participating _ = true
    rw [hm]; simp only [cst, decide_eq_true_eq]; decide
  · intro q
    show ¬ (cst (loc _ n)).msg_proposer_signed _ _ = true
    rw [hm]; simp only [cst, decide_eq_true_eq]; omega
  · show SCI.propose (n / 50, cst (loc _ n)) _ _ _
    rw [hm]; exact sc_propose_of _

/-- **Validator `k`'s finalize handler for slot `t − 1`**, at position
`24 + k`: `complete(t − 1)` to the gate and `abandon()` to the slot. -/
theorem gstep_finalize (n k : ℕ) (hk : k < 3) (hj : n % 50 = 24 + k) (ht : 1 ≤ n / 50) :
    SYS.tr thG (gs n) (.on_finalize (nd k) (n / 50 - 1) (vec (n / 50 - 1)) (gate (n + 1))
      (n / 50 - 1, cst (29 + k + 1))) (gs (n + 1)) := by
  have := idx_eq n; have := pos_lt n
  have hx : SlotStep (n / 50 - 1) n := by simp only [SlotStep]; omega
  have hm : loc (n / 50 - 1) n = 29 + k := by simp only [loc]; omega
  have hc := ostep_complete n (by omega)
  rw [hj, show 24 + k - 24 = k by omega] at hc
  refine tr_on_finalize (orch := OSI) (sc := SCI) ((correct_iff _).2 (by simp; omega)) ?_ ?_ ?_ hc ?_ rfl
    (fun y => @sc_field n _ (29 + k) hx hm (fun y hy => by simp only [SlotStep]; omega) y (Classical.propDecidable _))
    (gs_resolved n (by omega)) ?_ (gs_appended n (by omega))
  · show decide _ = true; simp only [decide_eq_true_eq, nd_val]; omega
  · show SCI.finalized (_, cst (loc _ n)) _ _
    rw [hm]; exact sc_finalized_of _ k _ hk (by omega)
  · intro v; show decide _ = false
    simp only [decide_eq_false_iff_not, nd_val]; omega
  · show SCI.abandon (_, cst (loc _ n)) _ _
    rw [hm]; exact sc_abandon_of _ k hk
  · intro i y v; have := i.isLt
    simp only [gs]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff, nd_val]
    by_cases hv : v = vec y
    · subst hv
      by_cases hy : y = n / 50 - 1
      · subst hy; simp only [and_true]; omega
      · have : vec y ≠ vec (n / 50 - 1) := fun h => hy (congrArg Prod.fst h)
        simp only [this, and_true, and_false, false_or]
        omega
    · simp only [hv, and_false, false_iff, or_false]
      rintro ⟨_, rfl, h⟩; exact hv h

/-- **Validator `k`'s append of slot `t − 1`'s vector**, at position
`27 + k`. -/
theorem gstep_append (n k : ℕ) (hk : k < 3) (hj : n % 50 = 27 + k) (ht : 1 ≤ n / 50) :
    SYS.tr thG (gs n) (.append (nd k) (n / 50 - 1) (vec (n / 50 - 1))) (gs (n + 1)) := by
  have := idx_eq n; have := pos_lt n
  refine tr_append (orch := OSI) (sc := SCI) ((correct_iff _).2 (by simp; omega)) ?_ ?_ ?_
    (gate_eq n (by omega) (by omega) (by omega)) ?_ ?_ (gs_delivered n (by omega)) ?_
  · show decide _ = true; simp only [decide_eq_true_eq, nd_val, and_true]; omega
  · intro v; show decide _ = false; simp only [decide_eq_false_iff_not, nd_val]; omega
  · intro y hy hne
    have hy : y ≤ n / 50 - 1 := hy
    show decide _ = true; simp only [decide_eq_true_eq, nd_val]; omega
  · funext y
    show (y, cst (loc y (n + 1))) = (y, cst (loc y n))
    rw [loc_succ_of_not (by simp only [SlotStep]; omega)]
  · intro i y; have := i.isLt
    simp only [gs]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff, nd_val]
    omega
  · intro i y v; have := i.isLt
    simp only [gs]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff, nd_val]
    by_cases hv : v = vec y
    · subst hv
      by_cases hy : y = n / 50 - 1
      · subst hy; simp only [and_true]; omega
      · have : vec y ≠ vec (n / 50 - 1) := fun h => hy (congrArg Prod.fst h)
        simp only [this, and_true, and_false, false_or]
        omega
    · simp only [hv, and_false, false_iff, or_false]
      rintro ⟨_, rfl, h⟩; exact hv h

/-- The gate's label is the `complete` input only at a finalize handler. -/
theorem clbl_not_complete (n : ℕ) (h : ¬ (24 ≤ n % 50 ∧ n % 50 ≤ 26 ∧ 1 ≤ n / 50)) :
    ¬ FixedSchedule.Label.isComplete (clbl n) := by
  simp only [clbl]
  split_ifs <;> first | omega | simp [FixedSchedule.Label.isComplete]

/-- **Every step of the composed run is a transition of the composed
system.** -/
theorem gstep (n : ℕ) : SYS.tr thG (gs n) (glbl n) (gs (n + 1)) := by
  have := idx_eq n; have := pos_lt n
  simp only [glbl]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact gstep_sc n (n / 50 - 3) 42 (by simp only [SlotStep]; omega) (by simp only [loc]; omega)
      (by omega) (by omega) (by omega) (fun y hy => by simp only [SlotStep]; omega)
      (gate_eq n (by omega) (by omega) (by omega)) (gs_delivered n (by omega))
      (gs_appended n (by omega)) (gs_resolved n (by omega))
  · exact gstep_sc n (n / 50 - 2) 41 (by simp only [SlotStep]; omega) (by simp only [loc]; omega)
      (by omega) (by omega) (by omega) (fun y hy => by simp only [SlotStep]; omega)
      (gate_eq n (by omega) (by omega) (by omega)) (gs_delivered n (by omega))
      (gs_appended n (by omega)) (gs_resolved n (by omega))
  · have := gstep_sc n (n / 50 - 1) (n % 50 + 5) (by simp only [SlotStep]; omega)
      (by simp only [loc]; omega) (by omega) (by omega) (by omega)
      (fun y hy => by simp only [SlotStep]; omega)
      (gate_eq n (by omega) (by omega) (by omega)) (gs_delivered n (by omega))
      (gs_appended n (by omega)) (gs_resolved n (by omega))
    rwa [show n % 50 + 5 + 1 = n % 50 + 6 by omega] at this
  · have := gstep_finalize n (n % 50 - 24) (by omega) (by omega) h4.2.2
    rwa [show 29 + (n % 50 - 24) + 1 = n % 50 + 6 by omega] at this
  · exact gstep_append n (n % 50 - 27) (by omega) (by omega) h5.2.2
  · have := gstep_open n (n % 50 - 33) (by omega) (by omega)
    rwa [show n % 50 - 33 + 1 = n % 50 - 32 by omega] at this
  · exact gstep_propose n h7
  · have := gstep_sc n (n / 50) (n % 50 - 33) (by simp only [SlotStep]; omega)
      (by simp only [loc]; omega) (by omega) (by omega) (by omega)
      (fun y hy => by simp only [SlotStep]; omega)
      (gate_eq n (by omega) (by omega) (by omega)) (gs_delivered n (by omega))
      (gs_appended n (by omega)) (gs_resolved n (by omega))
    rwa [show n % 50 - 33 + 1 = n % 50 - 32 by omega] at this
  · have := gstep_sc n (n / 50 - 1) (n % 50 - 8) (by simp only [SlotStep]; omega)
      (by simp only [loc]; omega) (by omega) (by omega) (by omega)
      (fun y hy => by simp only [SlotStep]; omega)
      (gate_eq n (by omega) (by omega) (by omega)) (gs_delivered n (by omega))
      (gs_appended n (by omega)) (gs_resolved n (by omega))
    rwa [show n % 50 - 8 + 1 = n % 50 - 7 by omega] at this
  · exact gstep_orch n (fun y => by simp only [SlotStep]; omega) (clbl_not_complete n (by omega))
      (gs_delivered n (by omega)) (gs_appended n (by omega)) (gs_resolved n (by omega))

/-! ## The run -/

/-- Evaluate the field-representation `get`/`set` pair at the canonical
representation. -/
local macro "fs" : tactic =>
  `(tactic| simp +unfoldPartialApp [
      Veil.FieldRepresentation.set, Veil.FieldRepresentation.get,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate, Veil.FieldUpdatePat.match,
      Veil.IteratedArrow.curry, Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id])

/-- The gate assumes nothing of its configuration. -/
theorem oholds : ORTS.assumptions thO := FixedSchedule.assumptions_trivial

/-- The gate starts at index 0's state: the clock reads the genesis time
`0`, and nothing is opened or completed. -/
theorem ostarts : ORTS.init thO (gate 0) := by
  simp only [ORTS, FixedSchedule.relationalTransitionSystem, FixedSchedule.Init, trSimp]
  fs
  simp only [gate, thO, FixedSchedule.State.mk.injEq, funext_iff]
  and_intros <;> intros <;> first
    | trivial
    | rfl
    | (simp only [eq_comm (a := false), decide_eq_false_iff_not]; omega)

/-- The glue's assumptions at `thG`: the gate and every slot start
initial, and every slot is tagged with its number. -/
theorem gholds : SYS.assumptions thG := by
  simp only [SYS, sysRTS, Cadence.relationalTransitionSystem, Cadence.Assumptions, Cadence.orch_init,
    Cadence.sc_init, Cadence.sc_tag_init]
  fs
  exact ⟨⟨oholds, ostarts⟩, fun _ => ⟨holds, starts⟩, fun _ => rfl⟩

/-- The composed system starts at index 0's state. -/
theorem gstarts : SYS.init thG (gs 0) := by
  simp only [SYS, sysRTS, Cadence.relationalTransitionSystem, Cadence.Init, trSimp]
  fs
  simp only [gs, thG, loc_zero, Cadence.State.mk.injEq, funext_iff]
  and_intros <;> intros <;> first
    | trivial
    | rfl
    | (simp only [eq_comm (a := false), decide_eq_false_iff_not]; omega)

/-- **The composed witness's run**: plateau `t` is clock `t`, GST is 0. -/
noncomputable def run : TSysRun 4 1 rfl isByz Chorus.Witness.hbyz thO thS thM thG :=
  plateauRun 50 (by decide) gs glbl gholds gstarts (fun _ _ _ => gstep _)

@[simp] theorem run_at' (n : ℕ) : run.at' n = gs n := rfl
@[simp] theorem run_lbl (n : ℕ) : run.lbl n = glbl n := rfl
@[simp] theorem run_clk (n : ℕ) : run.clk n = n / 50 := rfl
@[simp] theorem run_gst : run.gst = 0 := rfl

end Composed.Witness

/-! ## The pinned trust base -/

/--
info: 'Composed.Witness.ostep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.ostep

/--
info: 'Composed.Witness.gstep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.gstep

/--
info: 'Composed.Witness.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.run
