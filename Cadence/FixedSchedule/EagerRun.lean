import Cadence.FixedSchedule.Induction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Archimedean.Defs

/-! # FixedSchedule.EagerRun — a run that meets every premise, from every initial state

[FixedSchedule.md](../../docs/FixedSchedule.md) §6, stage O2. The timed
claims of [Schedule.lean](Schedule.lean) hold in every run that meets their
premises. This file builds one such run for **every** configuration that
meets the configuration premises and **every** initial state: the *eager
run*, in which every correct validator opens each slot at its starting time
and completes it at once.

> **`FixedSchedule.run_premises_satisfiable`** — for a gate `B ≥ 1` slots
> wide, starting times that do not decrease and are unbounded, and a run
> that does not begin after slot 1 starts: from every initial state there
> is a run of the gate model with punctual openings and one clock (`Sync`)
> in which the caller's completions are total ((R-tot) at any `d ≥ 0`) and
> on the schedule ((R-fin) at that `d` and any `Δ`, `Λ`), with any `GST`.

It also gives the two fields of the orchestrator contract's temporal level
that speak about `Admissible` ([Interfaces.lean](../Interfaces.lean),
`OrchestratorTemporal`), in the form the class asks for:

> **`FixedSchedule.admissible_exists`** — every initial state starts an
> admissible run.

> **`FixedSchedule.clock_agrees`** — in an admissible run the run's clock
> is the gate's own.

[Witness.lean](Witness.lean) instantiates the configuration at numbers.

## The run

Blocks of `2n + 1` steps, `n` the number of validators, one block per slot
`k`, after one first step that moves the clock to slot 1's starting time:

* one step per validator, which opens `k` if the validator is correct;
* one step per validator, which completes `k` if the validator is correct;
* a `tick` to slot `k + 1`'s starting time.

A Byzantine validator's two steps are `tick`s in place. The state at each
index is a closed description (`Desc`): the clock reads the block's
starting time, and a correct validator has opened, or completed, exactly
the slots of the earlier blocks, and the block's own once its step is past.

## Why it meets the premises

Every opening and every completion of slot `s` happens while the clock
reads `start(s)`, and nothing is opened before its starting time. So an
opening is never later than the rule asks (`OpenPunctual`), a completion at
one correct validator is never earlier than any other's (R-tot), and a slot
is completed no later than it is opened anywhere ((R-fin), with nothing to
wait for). The gate never blocks: when a validator's opening step for `k`
comes, the blocks of the smaller slots are past, so every smaller slot is
opened and completed. -/

namespace FixedSchedule

open Cadence
open Classical
open scoped Cadence.Timed

attribute [local instance] natSlotOrder

/-! ## Index arithmetic -/

section Arith

/-- The next index is in the same block, one position on, or opens the next
block. -/
theorem succ_div_mod {L : ℕ} (hL : 0 < L) (m : ℕ) :
    ((m + 1) / L = m / L ∧ (m + 1) % L = m % L + 1 ∧ m % L + 1 < L) ∨
      ((m + 1) / L = m / L + 1 ∧ (m + 1) % L = 0 ∧ m % L + 1 = L) := by
  have hd := Nat.div_add_mod m L
  have hm := Nat.mod_lt m hL
  by_cases h : m % L + 1 < L
  · left
    have he : m + 1 = L * (m / L) + (m % L + 1) := by omega
    refine ⟨?_, ?_, h⟩
    · rw [he, Nat.mul_add_div hL, Nat.div_eq_of_lt h, Nat.add_zero]
    · rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · right
    have h' : m % L + 1 = L := by omega
    have he : m + 1 = L * (m / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    refine ⟨?_, ?_, h'⟩
    · rw [he, Nat.mul_div_cancel_left _ hL]
    · rw [he, Nat.mul_mod_right]

/-- Position `a` of block `s`. -/
theorem blk_div_mod {L s a : ℕ} (ha : a < L) : (L * s + a) / L = s ∧ (L * s + a) % L = a := by
  have hL : 0 < L := by omega
  exact ⟨by rw [Nat.mul_add_div hL, Nat.div_eq_of_lt ha, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩

variable {node : Type} [Fintype node]

/-- The block length: two steps per validator and the `tick`. -/
abbrev blk (node : Type) [Fintype node] : ℕ := 2 * Fintype.card node + 1

/-- A validator's position among the validators. -/
noncomputable def idx (j : node) : ℕ := (Fintype.equivFin node j : ℕ)

theorem idx_lt (j : node) : idx j < Fintype.card node := (Fintype.equivFin node j).isLt

theorem idx_inj {i j : node} (h : idx i = idx j) : i = j :=
  (Fintype.equivFin node).injective (Fin.ext h)

/-- The validator at a position. -/
noncomputable def nodeAt (q : ℕ) (h : q < Fintype.card node) : node :=
  (Fintype.equivFin node).symm ⟨q, h⟩

theorem idx_nodeAt (q : ℕ) (h : q < Fintype.card node) : idx (nodeAt (node := node) q h) = q := by
  simp [idx, nodeAt]

end Arith

/-! ## The description of a state, and the four kinds of step -/

section Steps

variable {node : Type} [Inhabited node] [fm : FaultModel node] [Fintype node]
  {time : Type} [LinearOrder time] [Inhabited time]
  {th : FixedSchedule.Theory ℕ time node}

variable (th) in
/-- **What the eager run's state is** in block `k` at position `q`: the
clock reads slot `k`'s starting time; a correct validator has opened the
slots below `k`, and `k` itself if its opening step (position `idx j`) is
past; it has completed the slots below `k`, and `k` itself if its completing
step (position `n + idx j`) is past. A Byzantine validator has opened and
completed nothing. -/
structure Desc (k q : ℕ) (st : GState time node) : Prop where
  clock : Clock st = th.start_time k
  opened : ∀ j s, Opened st j s ↔ (¬ fm.byz j ∧ (s < k ∨ (s = k ∧ idx j < q)))
  completed : ∀ j s, Completed st j s ↔
    (¬ fm.byz j ∧ (s < k ∨ (s = k ∧ Fintype.card node + idx j < q)))

variable {k q : ℕ} {st st' : GState time node}

/-- A correct validator's opening step: the description moves one position
on. -/
theorem desc_open (h : Desc th k q st) {v : node} (hv : ¬ fm.byz v) (hidx : idx v = q)
    (htr : (FixedSchedule.relationalTransitionSystem ℕ time node).tr th st (.open_slot v k) st') :
    Desc th k (q + 1) st' where
  clock := by rw [open_slot_clock htr]; exact h.clock
  opened j s := by
    rw [open_slot_opened htr j s, h.opened j s]
    constructor
    · rintro (⟨hj, hs⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hj, by omega⟩
      · exact ⟨hv, Or.inr ⟨rfl, by omega⟩⟩
    · rintro ⟨hj, hs⟩
      by_cases hjv : idx j = q ∧ s = k
      · exact Or.inr ⟨idx_inj (hjv.1.trans hidx.symm), hjv.2⟩
      · exact Or.inl ⟨hj, by omega⟩
  completed j s := by
    rw [open_slot_completed htr j s, h.completed j s]
    have := idx_lt v
    constructor <;> rintro ⟨hj, hs⟩ <;> exact ⟨hj, by omega⟩

/-- A correct validator's completing step: the description moves one
position on. -/
theorem desc_complete (h : Desc th k q st) {v : node} (hv : ¬ fm.byz v)
    (hidx : Fintype.card node + idx v = q)
    (htr : (FixedSchedule.relationalTransitionSystem ℕ time node).tr th st (.complete_slot v k) st') :
    Desc th k (q + 1) st' where
  clock := by rw [complete_slot_clock htr]; exact h.clock
  opened j s := by
    rw [complete_slot_opened htr j s, h.opened j s]
    have := idx_lt j
    constructor <;> rintro ⟨hj, hs⟩ <;> exact ⟨hj, by omega⟩
  completed j s := by
    rw [complete_slot_completed htr j s, h.completed j s]
    constructor
    · rintro (⟨hj, hs⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hj, by omega⟩
      · exact ⟨hv, Or.inr ⟨rfl, by omega⟩⟩
    · rintro ⟨hj, hs⟩
      by_cases hjv : idx j = idx v ∧ s = k
      · exact Or.inr ⟨idx_inj hjv.1, hjv.2⟩
      · exact Or.inl ⟨hj, by omega⟩

/-- A Byzantine validator's step, a `tick` in place: no correct validator
acts at this position, so the description moves one position on. -/
theorem desc_skip (h : Desc th k q st)
    (hq : ∀ j, ¬ fm.byz j → idx j ≠ q ∧ Fintype.card node + idx j ≠ q)
    (htr : (FixedSchedule.relationalTransitionSystem ℕ time node).tr th st
      (.tick (th.start_time k)) st') :
    Desc th k (q + 1) st' where
  clock := tick_clock htr
  opened j s := by
    rw [tick_opened htr j s, h.opened j s]
    constructor <;> rintro ⟨hj, hs⟩ <;> exact ⟨hj, by have := hq j hj; omega⟩
  completed j s := by
    rw [tick_completed htr j s, h.completed j s]
    constructor <;> rintro ⟨hj, hs⟩ <;> exact ⟨hj, by have := hq j hj; omega⟩

/-- The block's last step, the `tick` to the next slot's starting time: the
description is the next block's, at its first position. -/
theorem desc_next (h : Desc th k (2 * Fintype.card node) st)
    (htr : (FixedSchedule.relationalTransitionSystem ℕ time node).tr th st
      (.tick (th.start_time (k + 1))) st') :
    Desc th (k + 1) 0 st' where
  clock := tick_clock htr
  opened j s := by
    rw [tick_opened htr j s, h.opened j s]
    have := idx_lt j
    constructor <;> rintro ⟨hj, hs⟩ <;> exact ⟨hj, by omega⟩
  completed j s := by
    rw [tick_completed htr j s, h.completed j s]
    have := idx_lt j
    constructor <;> rintro ⟨hj, hs⟩ <;> exact ⟨hj, by omega⟩

end Steps

/-! ## The eager run -/

section Eager

variable {node : Type} [Inhabited node] [fm : FaultModel node] [Fintype node]
  {time : Type} [LinearOrder time] [Inhabited time]
  {th : FixedSchedule.Theory ℕ time node}

variable (th) in
/-- **The eager run's label at each index.** Index `0` moves the clock to
slot 1's starting time. Index `m + 1` is position `q = m % (2n + 1)` of
block `k = m / (2n + 1)`: for `q < n` the opening of `k` at the `q`-th
validator, for `n ≤ q < 2n` the completion of `k` at the `(q − n)`-th, each
a `tick` in place if that validator is Byzantine; at `q = 2n` the `tick` to
slot `k + 1`'s starting time. -/
noncomputable def eagerLabel : ℕ → GLabel time node
  | 0 => .tick (th.start_time 0)
  | m + 1 =>
    if h : m % blk node < Fintype.card node then
      if fm.byz (nodeAt (m % blk node) h) then .tick (th.start_time (m / blk node))
      else .open_slot (nodeAt (m % blk node) h) (m / blk node)
    else if h' : m % blk node < 2 * Fintype.card node then
      if fm.byz (nodeAt (m % blk node - Fintype.card node) (by omega)) then
        .tick (th.start_time (m / blk node))
      else .complete_slot (nodeAt (m % blk node - Fintype.card node) (by omega)) (m / blk node)
    else .tick (th.start_time (m / blk node + 1))

variable (th) in
/-- One step of the eager run: the label's transition, if it has one. -/
noncomputable def eagerNext (st : GState time node) (l : GLabel time node) : GState time node :=
  if h : ∃ st', (FixedSchedule.relationalTransitionSystem ℕ time node).tr th st l st' then
    h.choose else st

variable (th) in
/-- The eager run's states from `st₀`. -/
noncomputable def eagerSt (st₀ : GState time node) : ℕ → GState time node
  | 0 => st₀
  | n + 1 => eagerNext th (eagerSt st₀ n) (eagerLabel th n)

omit [Fintype node] in
/-- A label that is enabled is the eager run's step. -/
theorem eagerNext_tr {st : GState time node} {l : GLabel time node}
    (h : Enabled (FixedSchedule.relationalTransitionSystem ℕ time node) th st l) :
    (FixedSchedule.relationalTransitionSystem ℕ time node).tr th st l (eagerNext th st l) := by
  have h' : ∃ st', (FixedSchedule.relationalTransitionSystem ℕ time node).tr th st l st' := h
  simp only [eagerNext, dif_pos h']
  exact h'.choose_spec

variable {B : ℕ} (hB : GateWidth B th) (hB1 : 1 ≤ B) (hmono : StartsMonotone th)
  (hgen : GenesisBeforeStart th)

include hgen in
/-- **The first step**: the clock moves from the genesis time to slot 1's
starting time, and block `0` begins. -/
theorem eager_first {st₀ : GState time node}
    (hi : (FixedSchedule.relationalTransitionSystem ℕ time node).init th st₀) :
    (FixedSchedule.relationalTransitionSystem ℕ time node).tr th st₀ (eagerLabel th 0)
        (eagerNext th st₀ (eagerLabel th 0)) ∧
      Desc th 0 0 (eagerNext th st₀ (eagerLabel th 0)) := by
  have hl : eagerLabel th 0 = .tick (th.start_time 0) := rfl
  rw [hl]
  have htr := eagerNext_tr (enabled_tick (th := th) (st := st₀) (by rw [init_clock hi]; exact hgen))
  refine ⟨htr, tick_clock htr, fun j s => ?_, fun j s => ?_⟩
  · rw [tick_opened htr j s]
    exact ⟨fun h => (init_not_opened hi j s h).elim, fun h => by omega⟩
  · rw [tick_completed htr j s]
    exact ⟨fun h => (init_not_completed hi j s h).elim, fun h => by omega⟩

include hB hB1 hmono in
/-- **The eager run steps, and its description carries over.** In a
block's opening phase the gate is open: the smaller slots' blocks are past,
so every smaller slot is opened and completed, and the clock reads the
slot's starting time. -/
theorem eager_step {m : ℕ} {st : GState time node}
    (hinv : Desc th (m / blk node) (m % blk node) st) :
    (FixedSchedule.relationalTransitionSystem ℕ time node).tr th st (eagerLabel th (m + 1))
        (eagerNext th st (eagerLabel th (m + 1))) ∧
      Desc th ((m + 1) / blk node) ((m + 1) % blk node)
        (eagerNext th st (eagerLabel th (m + 1))) := by
  have hL : 0 < blk node := Nat.succ_pos _
  have hb : blk node = 2 * Fintype.card node + 1 := rfl
  have hm : m % blk node < blk node := Nat.mod_lt _ hL
  have hplace : Enabled (FixedSchedule.relationalTransitionSystem ℕ time node) th st
      (.tick (th.start_time (m / blk node))) :=
    enabled_tick (by rw [hinv.clock]; exact le_refl _)
  by_cases h1 : m % blk node < Fintype.card node
  · -- The opening phase.
    obtain ⟨hd1, hd2⟩ : (m + 1) / blk node = m / blk node ∧
        (m + 1) % blk node = m % blk node + 1 := by
      rcases succ_div_mod hL m with ⟨a, b, -⟩ | ⟨-, -, c⟩
      · exact ⟨a, b⟩
      · omega
    rw [hd1, hd2]
    by_cases hbyz : fm.byz (nodeAt (m % blk node) h1)
    · have hl : eagerLabel th (m + 1) = .tick (th.start_time (m / blk node)) := by
        simp only [eagerLabel, dif_pos h1, if_pos hbyz]
      rw [hl]
      have htr := eagerNext_tr hplace
      refine ⟨htr, desc_skip hinv (fun j hj => ⟨fun h => hj ?_, by omega⟩) htr⟩
      rw [show j = nodeAt (m % blk node) h1 from idx_inj (h.trans (idx_nodeAt _ h1).symm)]
      exact hbyz
    · have hl : eagerLabel th (m + 1) =
          .open_slot (nodeAt (m % blk node) h1) (m / blk node) := by
        simp only [eagerLabel, dif_pos h1, if_neg hbyz]
      rw [hl]
      have hidx := idx_nodeAt (node := node) (m % blk node) h1
      have htr := eagerNext_tr (enabled_open_slot (th := th) (st := st) hbyz
        (fun h => by
          have := ((hinv.opened _ _).1 h).2
          omega)
        (by rw [hinv.clock]; exact le_refl _)
        (fun s' hle hne => (hinv.opened _ _).2
          ⟨hbyz, Or.inl (lt_of_le_of_ne hle hne)⟩)
        (fun s' hbe => (hinv.completed _ _).2
          ⟨hbyz, Or.inl (by have := (hB s' _).1 hbe; omega)⟩))
      exact ⟨htr, desc_open hinv hbyz hidx htr⟩
  · by_cases h2 : m % blk node < 2 * Fintype.card node
    · -- The completing phase.
      obtain ⟨hd1, hd2⟩ : (m + 1) / blk node = m / blk node ∧
          (m + 1) % blk node = m % blk node + 1 := by
        rcases succ_div_mod hL m with ⟨a, b, -⟩ | ⟨-, -, c⟩
        · exact ⟨a, b⟩
        · omega
      rw [hd1, hd2]
      have hlt : m % blk node - Fintype.card node < Fintype.card node := by omega
      have hidx := idx_nodeAt (node := node) (m % blk node - Fintype.card node) hlt
      by_cases hbyz : fm.byz (nodeAt (m % blk node - Fintype.card node) hlt)
      · have hl : eagerLabel th (m + 1) = .tick (th.start_time (m / blk node)) := by
          simp only [eagerLabel, dif_neg h1, dif_pos h2, if_pos hbyz]
        rw [hl]
        have htr := eagerNext_tr hplace
        refine ⟨htr, desc_skip hinv (fun j hj => ⟨by have := idx_lt j; omega, fun h => hj ?_⟩) htr⟩
        rw [show j = nodeAt (m % blk node - Fintype.card node) hlt from
          idx_inj (by rw [hidx]; omega)]
        exact hbyz
      · have hl : eagerLabel th (m + 1) =
            .complete_slot (nodeAt (m % blk node - Fintype.card node) hlt) (m / blk node) := by
          simp only [eagerLabel, dif_neg h1, dif_pos h2, if_neg hbyz]
        rw [hl]
        have htr := eagerNext_tr (enabled_complete_slot (th := th) (st := st) hbyz
          ((hinv.opened _ _).2 ⟨hbyz, Or.inr ⟨rfl, by omega⟩⟩)
          (fun h => by
            have := ((hinv.completed _ _).1 h).2
            omega))
        exact ⟨htr, desc_complete hinv hbyz (by omega) htr⟩
    · -- The block's last step.
      have hq : m % blk node = 2 * Fintype.card node := by omega
      obtain ⟨hd1, hd2⟩ : (m + 1) / blk node = m / blk node + 1 ∧ (m + 1) % blk node = 0 := by
        rcases succ_div_mod hL m with ⟨-, -, c⟩ | ⟨a, b, -⟩
        · omega
        · exact ⟨a, b⟩
      rw [hd1, hd2]
      have hl : eagerLabel th (m + 1) = .tick (th.start_time (m / blk node + 1)) := by
        simp only [eagerLabel, dif_neg h1, dif_neg h2]
      rw [hl]
      have htr := eagerNext_tr (enabled_tick (th := th) (st := st)
        (by rw [hinv.clock]; exact hmono _ _ (Nat.le_succ _)))
      exact ⟨htr, desc_next (hq ▸ hinv) htr⟩

variable {st₀ : GState time node}
  (hi : (FixedSchedule.relationalTransitionSystem ℕ time node).init th st₀)

include hB hB1 hmono hgen hi in
/-- The eager run's description holds at every index past the first. -/
theorem eagerSt_desc (m : ℕ) :
    Desc th (m / blk node) (m % blk node) (eagerSt th st₀ (m + 1)) := by
  induction m with
  | zero =>
    rw [Nat.zero_div, Nat.zero_mod]
    exact (eager_first hgen hi).2
  | succ m ih => exact (eager_step hB hB1 hmono ih).2

include hB hB1 hmono hgen hi in
/-- Past the first step, the clock reads the block's starting time. -/
theorem eagerSt_clock (m : ℕ) :
    Clock (eagerSt th st₀ (m + 1)) = th.start_time (m / blk node) :=
  (eagerSt_desc hB hB1 hmono hgen hi m).clock

/-- **The eager run**, as a labelled timed run of the gate model: its clock
is the model's `now`, which steps from one starting time to the next, so it
is unbounded exactly because the starting times are (`StartsUnbounded`).
Its `GST` is any time: every step is taken as soon as it can be. -/
noncomputable def eagerRun (hunb : StartsUnbounded th) (gst : time) : TGateRun th where
  at' := eagerSt th st₀
  lbl := eagerLabel th
  holds := assumptions_trivial
  starts := hi
  steps n := by
    cases n with
    | zero => exact (eager_first hgen hi).1
    | succ m => exact (eager_step hB hB1 hmono (eagerSt_desc hB hB1 hmono hgen hi m)).1
  clk n := Clock (eagerSt th st₀ n)
  clk_mono n := by
    cases n with
    | zero =>
      rw [eagerSt_clock hB hB1 hmono hgen hi 0, Nat.zero_div]
      show Clock st₀ ≤ _
      rw [init_clock hi]
      exact hgen
    | succ m =>
      rw [eagerSt_clock hB hB1 hmono hgen hi m, eagerSt_clock hB hB1 hmono hgen hi (m + 1)]
      exact hmono _ _ (Nat.div_le_div_right (Nat.le_succ m))
  clk_unbounded t := by
    obtain ⟨s, hs⟩ := hunb t
    refine ⟨blk node * s + 1, ?_⟩
    rw [eagerSt_clock hB hB1 hmono hgen hi, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    exact hs
  gst := gst

variable (hunb : StartsUnbounded th) (gst : time)

include hB hB1 hmono hgen hi in
/-- A correct validator's opening of `s` is past at index
`(2n + 1) · s + idx i + 2`, and the clock there reads `s`'s starting
time. -/
theorem eager_opened_at {i : node} (hcor : ¬ fm.byz i) (s : ℕ) :
    Opened (eagerSt th st₀ (blk node * s + (idx i + 1) + 1)) i s ∧
      Clock (eagerSt th st₀ (blk node * s + (idx i + 1) + 1)) = th.start_time s := by
  have := idx_lt i
  have hb : blk node = 2 * Fintype.card node + 1 := rfl
  obtain ⟨hd, hmod⟩ := blk_div_mod (L := blk node) (s := s) (a := idx i + 1) (by omega)
  have hdesc := eagerSt_desc hB hB1 hmono hgen hi (blk node * s + (idx i + 1))
  rw [hd, hmod] at hdesc
  exact ⟨(hdesc.opened i s).2 ⟨hcor, Or.inr ⟨rfl, by omega⟩⟩, hdesc.clock⟩

include hB hB1 hmono hgen hi in
/-- A correct validator's completion of `s` is past at index
`(2n + 1) · s + n + idx i + 2`, and the clock there reads `s`'s starting
time. -/
theorem eager_completed_at {i : node} (hcor : ¬ fm.byz i) (s : ℕ) :
    Completed (eagerSt th st₀ (blk node * s + (Fintype.card node + idx i + 1) + 1)) i s ∧
      Clock (eagerSt th st₀ (blk node * s + (Fintype.card node + idx i + 1) + 1)) =
        th.start_time s := by
  have := idx_lt i
  have hb : blk node = 2 * Fintype.card node + 1 := rfl
  obtain ⟨hd, hmod⟩ := blk_div_mod (L := blk node) (s := s)
    (a := Fintype.card node + idx i + 1) (by omega)
  have hdesc := eagerSt_desc hB hB1 hmono hgen hi (blk node * s + (Fintype.card node + idx i + 1))
  rw [hd, hmod] at hdesc
  exact ⟨(hdesc.completed i s).2 ⟨hcor, Or.inr ⟨rfl, by omega⟩⟩, hdesc.clock⟩

/-- **The eager run meets the timing model**: every slot is opened by every
correct validator while the clock reads its starting time, and the clock is
the model's. -/
theorem eagerRun_sync : Sync (eagerRun hB hB1 hmono hgen hi hunb gst) := by
  refine ⟨fun N i s hcor _ => ?_, fun _ => rfl⟩
  obtain ⟨hop, hclk⟩ := eager_opened_at hB hB1 hmono hgen hi hcor s
  rcases le_total N (blk node * s + (idx i + 1) + 1) with h | h
  · exact ⟨_, h, le_trans (le_of_eq hclk) (le_max_right _ _), hop⟩
  · exact ⟨N, le_rfl, le_max_left _ _,
      opened_later (r := eagerRun hB hB1 hmono hgen hi hunb gst) hop h⟩

/-- In the eager run, a slot some correct validator has opened by index `n`
has started by `n`'s clock (`safety [opened_after_start]`). -/
theorem eagerRun_started {n : ℕ} {i : node} (hcor : ¬ fm.byz i) {s : ℕ}
    (hop : Opened ((eagerRun hB hB1 hmono hgen hi hunb gst).at' n) i s) :
    th.start_time s ≤ (eagerRun hB hB1 hmono hgen hi hunb gst).clk n :=
  FixedSchedule.reachable_opened_after_start
    ((eagerRun hB hB1 hmono hgen hi hunb gst).reachable n) i s ⟨hcor, hop⟩

section Caller

variable [AddCommMonoid time] [IsOrderedAddMonoid time]

/-- **The eager run meets (R-tot)** at every `d ≥ 0`: every correct
validator completes `s` while the clock reads `s`'s starting time, which no
completion precedes. -/
theorem eagerRun_callerTotality {d : time} (hd : 0 ≤ d) :
    (gateSafety th).CallerTotality (contractRun (eagerRun hB hB1 hmono hgen hi hunb gst)) d := by
  intro s _
  rw [compSync_iff]
  intro n i hcor hc j hj
  have hop := FixedSchedule.reachable_completed_opened
    ((eagerRun hB hB1 hmono hgen hi hunb gst).reachable n) i s ⟨hcor, hc⟩
  have hst := eagerRun_started hB hB1 hmono hgen hi hunb gst hcor hop
  obtain ⟨hcj, hclk⟩ := eager_completed_at hB hB1 hmono hgen hi hj s
  exact ⟨_, le_trans (le_of_eq hclk)
    (le_trans hst (le_trans (le_max_left _ _) (le_add_of_nonneg_right hd))), hcj⟩

omit [IsOrderedAddMonoid time] in
/-- **The eager run meets (R-fin)** at every `d`, `Δ` and `Λ`: a correct
validator completes `s` while the clock reads `s`'s starting time, so no
later than any index at which it has opened `s`. -/
theorem eagerRun_callerFinalization (d Δ Λ : time) :
    (gateSafety th).CallerFinalization
      (contractRun (eagerRun hB hB1 hmono hgen hi hunb gst)) d Δ Λ := by
  rw [callerFinalization_iff]
  intro s _ n i hcor hop
  have hst := eagerRun_started hB hB1 hmono hgen hi hunb gst hcor hop
  obtain ⟨hci, hclk⟩ := eager_completed_at hB hB1 hmono hgen hi hcor s
  exact ⟨_, le_trans (le_of_eq hclk) (le_trans hst (le_max_left _ _)), hci⟩

end Caller

end Eager

/-! ## The premises are satisfiable, and the contract's two fields -/

section Fields

variable {node : Type} [Inhabited node] [fm : FaultModel node] [Fintype node]
  {time : Type} [LinearOrder time] [Inhabited time]
  {th : FixedSchedule.Theory ℕ time node}

/-- **The run and caller premises of the timed claims are jointly
satisfiable, from every initial state** ([Premises.md](../../docs/Premises.md)
§10): for a gate `B ≥ 1` slots wide, starting times that do not decrease
and are unbounded, and a run that does not begin after slot 1 starts, the
eager run from `st` has punctual openings and one clock (`Sync`), and its
caller's completions are total ((R-tot) at `d ≥ 0`) and on the schedule
((R-fin) at `d`, `Δ`, `Λ`), whatever `Δ`, `Λ` and `GST` are. -/
theorem run_premises_satisfiable [AddCommMonoid time] [IsOrderedAddMonoid time] {B : ℕ}
    (hB : GateWidth B th) (hB1 : 1 ≤ B) (hmono : StartsMonotone th) (hgen : GenesisBeforeStart th)
    (hunb : StartsUnbounded th) {d : time} (hd : 0 ≤ d) (Δ Λ gst : time) :
    ∀ st, (gateSafety th).init st →
      ∃ r : TGateRun th, r.at' 0 = st ∧ r.gst = gst ∧ Sync r ∧
        (gateSafety th).CallerTotality (contractRun r) d ∧
        (gateSafety th).CallerFinalization (contractRun r) d Δ Λ := by
  rintro st ⟨-, hi⟩
  exact ⟨eagerRun hB hB1 hmono hgen hi hunb gst, rfl, rfl,
    eagerRun_sync hB hB1 hmono hgen hi hunb gst,
    eagerRun_callerTotality hB hB1 hmono hgen hi hunb gst hd,
    eagerRun_callerFinalization hB hB1 hmono hgen hi hunb gst d Δ Λ⟩

/-- **`admissible_exists`**, in the form `OrchestratorTemporal` asks for —
every initial state starts an admissible run: the eager run. The
configuration premises are what it needs to exist: the gate's width makes
its openings enabled, the monotone starting times its `tick`s, the run not
beginning after slot 1 starts its first `tick`, and the unbounded starting
times its clock unbounded. -/
theorem admissible_exists {B : ℕ} (hB : GateWidth B th) (hB1 : 1 ≤ B) (hmono : StartsMonotone th)
    (hgen : GenesisBeforeStart th) (hunb : StartsUnbounded th) :
    ∀ st, (gateSafety th).init st →
      ∃ r : TimedRun (GState time node) time (gateSafety th).init (gateSafety th).trans,
        Admissible th r ∧ r.at' 0 = st := by
  rintro st ⟨-, hi⟩
  exact ⟨contractRun (eagerRun hB hB1 hmono hgen hi hunb (Clock st)),
    ⟨_, rfl, eagerRun_sync hB hB1 hmono hgen hi hunb (Clock st)⟩, rfl⟩

omit [Fintype node] in
/-- **`clock_agrees`**, in the form `OrchestratorTemporal` asks for — in an
admissible run the run's clock is the gate's own: `ClockAgrees`, a conjunct
of `Sync`. -/
theorem clock_agrees
    (r : TimedRun (GState time node) time (gateSafety th).init (gateSafety th).trans)
    (hadm : Admissible th r) : ∀ n, r.clk n = (gateSafety th).clock (r.at' n) := by
  obtain ⟨r', rfl, -, hclock⟩ := hadm
  exact hclock

end Fields

/-! ## Unbounded starting times at an Archimedean time -/

section Unbounded

variable {node : Type} {time : Type} [LinearOrder time] [AddCommMonoid time]
  [IsOrderedAddMonoid time] [Archimedean time]

/-- **The starting times are unbounded** at starting times `τ > 0` apart
(`StartTimes`) over an Archimedean time, once slot 1 starts at or after `0`
(the paper's slot 1 starts at `0`, Appendix A.1
(`subsection:mcp-preliminaries`)): every time is below some `n • τ`, hence
below slot `n`'s starting time `start₀ + n • τ`. -/
theorem startsUnbounded_of_startTimes {start₀ τ : time} {th : FixedSchedule.Theory ℕ time node}
    (hstart : StartTimes start₀ τ th) (hτ : 0 < τ) (h0 : 0 ≤ start₀) : StartsUnbounded th := by
  intro t
  obtain ⟨n, hn⟩ := Archimedean.arch t hτ
  refine ⟨n, ?_⟩
  rw [hstart]
  exact le_trans hn (le_add_of_nonneg_left h0)

end Unbounded

end FixedSchedule

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'FixedSchedule.eagerRun_sync' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.eagerRun_sync

/--
info: 'FixedSchedule.run_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.run_premises_satisfiable

/--
info: 'FixedSchedule.admissible_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.admissible_exists

/--
info: 'FixedSchedule.clock_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.clock_agrees

/-- info: 'FixedSchedule.startsUnbounded_of_startTimes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FixedSchedule.startsUnbounded_of_startTimes
