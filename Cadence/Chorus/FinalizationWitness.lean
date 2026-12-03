import Cadence.Chorus.Finalization
import Cadence.Chorus.Witness

/-! # Chorus.FinalizationWitness — the premises of Λ-finalization are jointly satisfiable

A conditional theorem whose premises can never hold together proves
nothing. This file exhibits **one model** — an instance, a schedule and a
labelled timed run — that satisfies every premise of
`Chorus.timed_finalization_atMvba` ([Finalization.lean](Finalization.lean))
at once, and in which every correct validator declines the slot:

* `Chorus.timedFinalization_premises_satisfiable`: the timing model
  `SyncAtMvba`, the bridge, participation synchronized within `Δ`, C1, C2
  and "every correct validator participates or has declined by `t`", on one
  run in which every correct validator has declined by `t` and none
  participates. So the run also meets every premise of
  `Chorus.timed_empty_termination`.
* `Chorus.totality_premises_satisfiable_declined`: every premise of
  `TotalityClaim` on the same run, declining synchronized within `Δ`
  among them, with a correct validator that finalizes having declined and
  not participated.

It proves the premises only, never the conclusion. Because the premises are
hypotheses, one model suffices. [Premises.md](../../docs/Premises.md) §6.7
lists the caller's conditions.

## The instance

The instance of [Witness.lean](Witness.lean): four validators under the
tight family `byzNodeSetFin 4 1`, validator 3 Byzantine; validator 0 the one
proposer; the system's configuration `chorusTheory`; the schedule
`Witness.schC` (`Δ = 1`, `δ = 0`, the deadline `D = 1`), GST `0`. The MVBA
theory differs in one place: its validity check accepts the all-`⊥`
meta-block `v⊥` and nothing else, where that file's accepts the proposer's
root. In a slot every correct validator declines, the `⊥` votes of a
supermajority certify `v⊥`, and the bridge asks a certified meta-block to be
valid.

## The run

The run of [EmptyWitness.lean](EmptyWitness.lean) with a clock, and with the
MVBA's oracle ticks in place of that run's idle step. It starts at clock `1`,
the deadline. The deadline marker fires; the three correct validators
decline, which sends each one's vote with `⊥` for the proposer; each takes
the three correct votes, forms the `⊥` FastQC, signs the `⊥` entry of its
fast commit vote and casts the vote, broadcasts the `⊥` entry of the commit
certificate, commits the proposer's `⊥` entry on validator 0's certificate
and finalizes. All of that is at clock `1`, which the schedule allows: every
row's bound is met with time to spare. The fallback arm opens at clock `2`
and the MVBA arm at clock `3`, on a run in which every correct validator has
finalized, and the clock then advances by one unit per step. Nobody
participates, nobody proposes, and nobody abandons.

With `x` a correct validator (`x < 3`), the step that sets each record is:

* the deadline marker: `0`; `x`'s decline, with its vote: `1 + x`;
* `x`'s receipt of `y`'s vote (`y < 3`): `4 + 3x + y`; its `⊥` FastQC:
  `13 + x`; its commit signature: `16 + x`; its fast commit vote: `19 + x`;
  its commit certificate broadcast: `22 + x`; its committed `⊥` entry:
  `25 + x`; its finalization: `28 + x`;
* an oracle tick at `31` (validator 3's `Pre-Prepare` in the MVBA, which no
  correct validator acts on), the fallback-arm marker at `32`, a tick at
  `33`, the MVBA-arm marker at `34`, and ticks from `35` on, where the state
  no longer changes.

## Which case of the theorem it exercises

No correct validator participates, so the run is in the second case of
`Chorus.timed_finalization`'s proof, the empty outcome. The first case, in
which a correct validator participates, is exercised by the run of
[Witness.lean](Witness.lean): every correct validator participates there,
which meets "participates or has declined" with nobody declining
(the third `example` below). A run that mixes the two, in which some
correct validators decline and one participates late, is not exhibited.

For `Chorus.totality` the run exercises the branch in which the validator
that has finalized has only declined: the others' synchronized openings
come from `SyncDecliningWithin`, which the run meets with every correct
validator declining at clock `1`.

## Why the proofs are short

As in [Witness.lean](Witness.lean): every state is a closed formula in its
index (`st`), so a transition is linear arithmetic over the index, and no
row of the timing model is enabled at an index out of which the clock
advances, the availability report aside, which nobody owes since nobody
holds a meta-block. So every clause of (Δδ-justice) holds with its
antecedent false. -/

namespace Chorus

open Cadence
open scoped Cadence.Timed

namespace FinalizationWitness

attribute [local instance] Witness.nsetC Witness.cntC natViewOrder

/-- Chorus's states and labels at the instance of [Witness.lean](Witness.lean). -/
abbrev CS := Witness.CS
abbrev CL := Witness.CL
abbrev V := Witness.V
abbrev E := Witness.E

/-! ## The instance -/

/-- `v⊥`: no entry for any validator. Read by the system's configuration it
is `⊥` for the proposer. -/
def vbot : V := fun _ => none

/-- The MVBA theory: `ent` the representation's entries (the system's
configuration, `Cadence.mvbaTheory`), `valid := (· = v⊥)`; validator 0
leads every view. -/
def thM : Mvba.Theory (Fin 4) (ByzNSet 4) V E ℕ where
  ent := MetaBlock.entries
  valid v := decide (v = vbot)
  leader _ l := decide (l = 0)

/-- Chorus at the `Mvba` instance, at this configuration. -/
noncomputable abbrev sys := atMvba (slot := Unit) (Phase := Witness.Ph) (PathChoice := Witness.PC) thM

/-! ## The states and the labels -/

open Phase_IndT PathChoice_IndT in
/-- Chorus's state at index `n`. The MVBA's is `Witness.mst 0`, its initial
state, up to the first tick, and `Witness.mst 8` after it: one `Pre-Prepare`
from the Byzantine validator 3. -/
def st (n : Nat) : CS where
  phase := if n ≤ 0 then pre_deadline else if n ≤ 32 then post_deadline
    else if n ≤ 34 then post_fb_arm else post_mvba_arm
  msg_proposer_signed _ _ := false
  msg_chunk _ _ _ _ := false
  msg_vote_pos_sig _ _ _ := false
  msg_vote_neg_sig r j := decide (j.val = 0 ∧ r.val < 3 ∧ 1 + r.val < n)
  msg_vote_cast r := decide (r.val < 3 ∧ 1 + r.val < n)
  msg_vote_chunk _ _ _ := false
  msg_fb_pos_sig _ _ _ := false
  msg_fb_neg_sig _ _ := false
  msg_fallback_sig _ := false
  msg_commit_pos_sig _ _ _ := false
  msg_commit_neg_sig r j := decide (j.val = 0 ∧ r.val < 3 ∧ 16 + r.val < n)
  msg_commit_cast r := decide (r.val < 3 ∧ 19 + r.val < n)
  msg_commitqc_pos _ _ _ := false
  msg_commitqc_neg c j := decide (j.val = 0 ∧ c.val < 3 ∧ 22 + c.val < n)
  msg_decrypt_share _ := false
  msg_fbcommit_sig _ _ := false
  msg_fbcommitqc _ _ := false
  msg_mvba_cert _ _ := false
  local_fastqc_pos _ _ _ := false
  local_fastqc_neg i j := decide (j.val = 0 ∧ i.val < 3 ∧ 13 + i.val < n)
  mvba_st := Witness.mst (if n ≤ 31 then 0 else 8)
  aux_mvba_decided_pos _ _ := false
  aux_mvba_decided_neg _ := false
  local_mvba_complete _ := false
  local_entry_pos _ _ _ := false
  local_entry_neg i j := decide (j.val = 0 ∧ i.val < 3 ∧ 1 + i.val < n)
  local_voted i := decide (i.val < 3 ∧ 1 + i.val < n)
  local_path i := if i.val < 3 ∧ 19 + i.val < n then fast else none
  local_committed i := decide (i.val < 3 ∧ 28 + i.val < n)
  local_committed_pos _ _ _ := false
  local_committed_neg i j := decide (j.val = 0 ∧ i.val < 3 ∧ 25 + i.val < n)
  aux_fb_neg_qv _ _ _ := false
  local_vote_rcv_pos _ _ _ _ := false
  local_vote_rcv_neg i r j :=
    decide (j.val = 0 ∧ i.val < 3 ∧ r.val < 3 ∧ 4 + 3 * i.val + r.val < n)
  local_commit_entry i j := decide (j.val = 0 ∧ i.val < 3 ∧ 16 + i.val < n)
  local_fb_entry _ _ := false
  local_commitqc_sent c j := decide (j.val = 0 ∧ c.val < 3 ∧ 22 + c.val < n)
  local_fbcommitqc_sent _ := false
  local_mvba_cert_sent _ := false
  local_mvba_recorded _ _ := false
  local_mvba_qc_accepted _ := false
  local_fbcommit_voted _ := false
  local_avail_marked _ _ := false
  participating _ := false
  abandoned _ := false
  declined i := decide (i.val < 3 ∧ 1 + i.val < n)

/-- The correct validators, the run's one quorum. -/
abbrev Q : ByzNSet 4 := Witness.Q

/-- The oracle tick: the MVBA takes a step of its own, to the state with
validator 3's `Pre-Prepare`. From the second tick on it changes nothing. -/
def idle : CL := .mvba_step (Witness.mst 8)

/-- The label of each step of the active prefix. -/
def prefixLabel : Nat → CL
  | 0 => .advance_to_deadline
  | 1 => .decline 0
  | 2 => .decline 1
  | 3 => .decline 2
  | 4 => .receive_vote_neg 0 0 0
  | 5 => .receive_vote_neg 0 1 0
  | 6 => .receive_vote_neg 0 2 0
  | 7 => .receive_vote_neg 1 0 0
  | 8 => .receive_vote_neg 1 1 0
  | 9 => .receive_vote_neg 1 2 0
  | 10 => .receive_vote_neg 2 0 0
  | 11 => .receive_vote_neg 2 1 0
  | 12 => .receive_vote_neg 2 2 0
  | 13 => .aggregate_fastqc_neg 0 0 Q
  | 14 => .aggregate_fastqc_neg 1 0 Q
  | 15 => .aggregate_fastqc_neg 2 0 Q
  | 16 => .commit_sign_neg 0 0
  | 17 => .commit_sign_neg 1 0
  | 18 => .commit_sign_neg 2 0
  | 19 => .cast_fast_commit 0
  | 20 => .cast_fast_commit 1
  | 21 => .cast_fast_commit 2
  | 22 => .broadcast_commitqc_neg 0 0 Q
  | 23 => .broadcast_commitqc_neg 1 0 Q
  | 24 => .broadcast_commitqc_neg 2 0 Q
  | 25 => .commit_assign_neg_fast 0 0 0
  | 26 => .commit_assign_neg_fast 1 0 0
  | 27 => .commit_assign_neg_fast 2 0 0
  | 28 => .finalize_commit 0
  | 29 => .finalize_commit 1
  | 30 => .finalize_commit 2
  | 31 => idle
  | 32 => .advance_to_fb_arm
  | 33 => idle
  | _ => .advance_to_mvba_arm

/-- The label of the step out of index `n`: the active prefix, then the
tick for ever. -/
def lbl (n : Nat) : CL := if n < 35 then prefixLabel n else idle

/-! ## Proof tactics

The tactics of [Witness.lean](Witness.lean), at this file's states: a
transition unfolds to its guards and an equation between two structure
literals of `decide`d linear facts. -/

-- A step's unfolding is one `simp` over all state components (the bulk
-- update of `decline` is the largest).
set_option maxHeartbeats 4000000

-- One simp-lemma list serves every step of the run, so a given step leaves
-- some of its entries unused.
set_option linter.unusedSimpArgs false

/-- Normalise `decide`d facts over this instance to linear arithmetic. -/
local macro "wnorm" : tactic =>
  `(tactic| (
    try dsimp +instances only [Witness.nsetC, byzNodeSetFin, natViewOrder] at *
    try simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, decide_eq_true_eq,
      Bool.not_eq_true, decide_eq_false_iff_not, Fin.ext_iff, List.mem_cons, List.mem_nil_iff,
      List.length_cons, List.length_nil, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Fin.val_zero,
      exists_eq_left, exists_const, and_true, true_and, or_false] at *))

/-- Close an equation between two Boolean combinations of `decide`d linear
facts: `decline`'s vote rows, a disjunction with the row's old value. -/
local macro "wbool" : tactic =>
  `(tactic| (rw [Bool.eq_iff_iff]
             simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
               decide_eq_false_iff_not]
             omega))

/-- Split a goal into its conjuncts and close each: by arithmetic, by
splitting a path choice, by `wbool`, or, for a guard over a quorum, with `Q`. -/
local macro "wclose" : tactic =>
  `(tactic| (and_intros <;> intros <;> first | trivial | omega | (split_ifs <;> first | rfl | omega | (simp only [decide_eq_decide] at * <;> omega) | (simp_all <;> omega)) | wbool | (refine ⟨Q, ?_, ?_⟩ <;> simp [Q, Witness.Q] <;> omega)))

/-- Evaluate the field-representation `get`/`set` pair, and `st`. -/
local macro "wfields" : tactic =>
  `(tactic| (
    try simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Veil.FieldRepresentation.get, st, Witness.mst, Witness.thS, Cadence.chorusTheory, Q, Witness.Q,
      Chorus.chunk_quorum, Chorus.State.mk.injEq, Mvba.State.mk.injEq, funext_iff]))

/-- Expose a transition's guards and update, evaluated at `st`. -/
local macro "wexpose" : tactic =>
  `(tactic| (simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp]; wfields))

/-- Evaluate `lbl` at a literal index to the label it names. -/
local macro "wlabel" : tactic =>
  `(tactic| simp only [lbl, prefixLabel, idle, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte])

/-- One step of the run. -/
local macro "wstep" : tactic => `(tactic| (wexpose <;> wnorm <;> wclose))

/-- Expose an MVBA transition's guards and update, evaluated at `Witness.mst`. -/
local macro "mexpose" : tactic =>
  `(tactic| (
    simp only [Mvba.relationalTransitionSystem, Mvba.Next, Mvba.NextAct, trSimp]
    try simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Veil.FieldRepresentation.get, Witness.mst, Mvba.State.mk.injEq]))

/-- Close an equation between two `Witness.mst` literals, field by field: the
`Pre-Prepare` record by a split on whether the representation is the sent
one, and the abandonment record by arithmetic. -/
local macro "mclose" : tactic =>
  `(tactic| (
    refine ⟨fun a v e => ?_, fun a => ?_⟩
    · have hc : (∀ x, (default : Option (Unit × CertKind)) = e x) ↔ (∀ x, e x = default) :=
        ⟨fun h x => (h x).symm, fun h x => (h x).symm⟩
      simp only [hc, ← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff,
        Fin.val_zero]
      by_cases hP : ∀ x, e x = default <;>
        simp only [hP, implies_true, true_and, and_true, false_and, and_false, or_false] <;> omega
    · simp only [← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, Fin.ext_iff,
        Fin.lt_def, Fin.le_def]
      omega))

/-! ## The MVBA's steps -/

/-- The MVBA's step at a tick: validator 3's `Pre-Prepare`, sent at the first
tick and unchanged after. -/
theorem tick_tr (a : Nat) (h : a = 0 ∨ a = 8) :
    (Mvba.relationalTransitionSystem (Fin 4) (ByzNSet 4) V E ℕ).tr thM (Witness.mst a)
      (.byz_preprepare 3 0 default) (Witness.mst 8) := by
  mexpose
  refine ⟨by dsimp +instances only [Witness.nsetC, byzNodeSetFin]; decide, ?_⟩
  mclose

theorem tick_step (a : Nat) (h : a = 0 ∨ a = 8) :
    (Mvba.mvbaSafety thM).step (Witness.mst a) (Witness.mst 8) :=
  ⟨_, Witness.tickLabel_not_input, tick_tr a h⟩

/-- Nobody decides in the MVBA. -/
theorem not_decided (n : Nat) (i : Fin 4) (v : V) :
    ¬ (Mvba.mvbaSafety thM).decided (Witness.mst n) i v :=
  fun h => Bool.false_ne_true h

/-- Nobody ever holds a valid MVBA commit certificate: none is formed. -/
theorem not_certified (n : Nat) {p} (c : Mvba.Msg ℕ V E) (e : E) :
    ¬ (Mvba.mvbaSafety thM).certifies (Witness.mst n) p c e := by
  show ¬ Mvba.Certifies (Witness.mst n) c e
  cases c <;> simp [Mvba.Certifies, Veil.FieldRepresentation.get, Witness.mst]

/-- No MVBA decision ever outputs a certificate: nobody decides. -/
theorem not_decidedCert (n : Nat) (i : Fin 4) (c : Mvba.Msg ℕ V E) :
    ¬ (Mvba.mvbaSafety thM).decidedCert (Witness.mst n) i c := by
  show ¬ Mvba.DecidedCert (Witness.mst n) i c
  cases c <;> simp [Mvba.DecidedCert, Veil.FieldRepresentation.get, Witness.mst]

/-- An MVBA step of Chorus (the oracle tick): its MVBA guard first, from the
lemmas about `Witness.mst`, then the fields. -/
local macro "wmvba" h:term : tactic =>
  `(tactic| (
    simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp]
    refine ⟨$h, ?_⟩
    wfields <;> wnorm <;> wclose))

/-! ## The run is a run of the model

The theory meets the model's assumptions, index 0 is initial, and every
step is a transition: the 35 steps of the active prefix, then the idle tail,
whose state no longer changes. -/

/-- The MVBA model's assumption at `thM`: one leader, validator 0, for every view. -/
theorem mholds : (Mvba.relationalTransitionSystem (Fin 4) (ByzNSet 4) V E ℕ).assumptions thM := by
  simp only [Mvba.relationalTransitionSystem, Mvba.Assumptions, Mvba.leader_functional,
    thM, instIsSubReaderOfRefl.readFrom_id]
  intro _ L L' h h'
  simp only [decide_eq_true_eq] at h h'
  rw [h, h']

theorem mstarts :
    (Mvba.relationalTransitionSystem (Fin 4) (ByzNSet 4) V E ℕ).init thM (Witness.mst 0) := by
  simp only [Mvba.relationalTransitionSystem, Mvba.Init, trSimp]
  simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      Veil.FieldRepresentation.get, Witness.mst, Mvba.State.mk.injEq, funext_iff]

/-- Chorus's assumptions at `chorusTheory`: the MVBA starts initial
(`Cadence.chorusTheory_assumptions`). -/
theorem holds : sys.assumptions Witness.thS :=
  (Cadence.chorusTheory_assumptions thM _ _ (Witness.mst 0)).mpr ⟨mholds, mstarts⟩

theorem starts : sys.init Witness.thS (st 0) := by
  simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Init, trSimp]
  simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Veil.FieldRepresentation.get, st, Witness.thS, Cadence.chorusTheory, Chorus.State.mk.injEq,
      funext_iff]

theorem steps_prefix (n : Nat) (h : n < 31) :
    sys.tr Witness.thS (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> wlabel <;> wstep

theorem step_31 : sys.tr Witness.thS (st 31) (lbl 31) (st 32) := by
  wlabel; wmvba tick_step 0 (Or.inl rfl)
theorem step_32 : sys.tr Witness.thS (st 32) (lbl 32) (st 33) := by wlabel; wstep
theorem step_33 : sys.tr Witness.thS (st 33) (lbl 33) (st 34) := by
  wlabel; wmvba tick_step 8 (Or.inr rfl)
theorem step_34 : sys.tr Witness.thS (st 34) (lbl 34) (st 35) := by wlabel; wstep

/-- From index 35 on the state no longer changes. -/
theorem st_stable {n : Nat} (h : 35 ≤ n) : st n = st 35 := by
  simp only [st, Chorus.State.mk.injEq, if_neg (show ¬ n ≤ 0 by omega),
    if_neg (show ¬ n ≤ 31 by omega), if_neg (show ¬ n ≤ 32 by omega),
    if_neg (show ¬ n ≤ 34 by omega), funext_iff, decide_eq_decide]
  and_intros <;> intros <;> first | trivial | rfl | omega | (split_ifs <;> first | rfl | omega)

/-- The idle step is a transition from the idle state to itself. -/
theorem tail_step : sys.tr Witness.thS (st 35) idle (st 35) := by
  simp only [idle]
  wmvba tick_step 8 (Or.inr rfl)

theorem steps (n : Nat) : sys.tr Witness.thS (st n) (lbl n) (st (n + 1)) := by
  by_cases h35 : 35 ≤ n
  · rw [st_stable h35, st_stable (n := n + 1) (by omega)]
    have : lbl n = idle := by simp only [lbl, if_neg (show ¬ n < 35 by omega)]
    rw [this]
    exact tail_step
  by_cases h31 : n < 31
  · exact steps_prefix n h31
  have : n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact step_31
  · exact step_32
  · exact step_33
  · exact step_34

/-- The clock: 1, the deadline, through the empty outcome, then 2 and 3 at
the two arms, and one unit per step once the run is idle. -/
def clk (n : Nat) : ℕ :=
  if n ≤ 31 then 1 else if n ≤ 33 then 2 else if n ≤ 35 then 3 else n - 32

/-- **The labelled timed run.** GST is 0. -/
noncomputable def run : TChorusRun Witness.thS thM ℕ where
  at' := st
  lbl := lbl
  holds := holds
  starts := starts
  steps := steps
  clk := clk
  clk_mono n := by simp only [clk]; split_ifs <;> omega
  clk_unbounded t := ⟨t + 36, by simp only [clk]; split_ifs <;> omega⟩
  gst := 0

/-! ## No row is enabled at a plateau's end

At 31 every correct validator has finalized, so the steps of the commit
round are spent; every vote receipt, FastQC, commit signature, commit vote
and certificate broadcast of the empty outcome has fired; every other rule
needs a participating validator, a message nobody sent, or an MVBA decision
nobody made. The states at 33 and from 35 on differ from it in the phase and
in the MVBA's one `Pre-Prepare`. -/

/-- Expose a transition's guards in a hypothesis, evaluated at `st`. -/
local macro "wunfold" h:ident : tactic =>
  `(tactic| (
    simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at $h:ident
    try simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Veil.FieldRepresentation.get, st, Witness.mst, Witness.thS, Cadence.chorusTheory, Q, Witness.Q,
      Mvba.mvbaSafety] at $h:ident))

/-- A guard over a supermajority's members, refuted by the five
supermajorities. -/
local macro "wquorum" : tactic =>
  `(tactic| (rcases Witness.supermajority_cases ‹ByzNSet 4› ‹_› with h | h | h | h | h <;>
    simp only [h, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at * <;> omega))

/-- A guard asking a supermajority to have no member at all. -/
local macro "wmember" : tactic =>
  `(tactic| (obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos (by omega : 0 < (‹ByzNSet 4›).val.length); simp_all))

-- Refute a row's enabledness at a concrete state of the run: dismiss the
-- labels off the hop table, take the handoff to the MVBA's own quiet lemma,
-- the decision-reading labels to `not_decided`, the MVBA certificate's
-- finalization routes to `not_certified`, and read every other row's guards
-- at the state.
set_option hygiene false in
local macro "wquiet" : tactic =>
  `(tactic| (
    rintro ⟨s', htr⟩
    cases l
    all_goals first | (simp [hop] at hh; done) | skip
    all_goals first | exact absurd ⟨_, _, _, rfl⟩ ha | skip
    case accept_mvba_commitqc i r c mn =>
      obtain ⟨w, e, x, _, -, -, h⟩ := accept_mvba_commitqc_tr htr
      exact Mvba.not_enabled_decide_of_quiet (Witness.mquiet _) ⟨_, h⟩
    case on_mvba_decide_pos =>
      simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, hdec, -⟩ := htr
      exact not_decided _ _ _ hdec
    case on_mvba_decide_neg =>
      simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, hdec, -⟩ := htr
      exact not_decided _ _ _ hdec
    case commit_assign_pos_mvba =>
      simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, -, -, -, -, hc, -⟩ := htr
      exact not_certified _ _ _ hc
    case commit_assign_neg_mvba =>
      simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, -, -, -, -, hc, -⟩ := htr
      exact not_certified _ _ _ hc
    case send_mvba_cert =>
      simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, -, hdc, -⟩ := htr
      exact not_decidedCert _ _ _ hdc
    case mvba_terminate =>
      simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, hdec, -⟩ := htr
      exact not_decided _ _ _ hdec
    case cast_fb_commit =>
      simp only [sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, -, hdec, -⟩ := htr
      exact not_decided _ _ _ hdec
    all_goals wunfold htr
    all_goals (repeat (obtain ⟨_, htr⟩ := htr))
    all_goals wnorm
    all_goals first | omega | wquorum | wmember))

theorem quiet31 {l : CL} {hd : Mvba.Hop} (hh : hop l = some hd) (ha : ¬ Witness.IsAvail l) :
    ¬ Enabled sys Witness.thS (st 31) l := by
  wquiet
theorem quiet33 {l : CL} {hd : Mvba.Hop} (hh : hop l = some hd) (ha : ¬ Witness.IsAvail l) :
    ¬ Enabled sys Witness.thS (st 33) l := by
  wquiet
theorem quiet35 {l : CL} {hd : Mvba.Hop} (hh : hop l = some hd) (ha : ¬ Witness.IsAvail l) :
    ¬ Enabled sys Witness.thS (st 35) l := by
  wquiet

/-- The indices out of which the clock advances. -/
def PlateauEnd (n : Nat) : Prop := n = 31 ∨ n = 33 ∨ 35 ≤ n

/-- No row is enabled at a plateau end, the availability report aside. -/
theorem quiet {n : Nat} (hn : PlateauEnd n) {l : CL} {hd : Mvba.Hop} (hh : hop l = some hd)
    (ha : ¬ Witness.IsAvail l) : ¬ Enabled sys Witness.thS (st n) l := by
  rcases hn with rfl | rfl | hn
  · exact quiet31 hh ha
  · exact quiet33 hh ha
  · rw [st_stable hn]; exact quiet35 hh ha

/-- Every index is followed, on the same clock reading, by a plateau end. -/
theorem plateau_after (N : Nat) : ∃ P, PlateauEnd P ∧ N ≤ P ∧ clk P = clk N := by
  by_cases h1 : N ≤ 31
  · exact ⟨31, Or.inl rfl, h1, by simp only [clk]; split_ifs <;> omega⟩
  by_cases h2 : N ≤ 33
  · exact ⟨33, Or.inr (Or.inl rfl), h2, by simp only [clk]; split_ifs <;> omega⟩
  · exact ⟨max N 35, Or.inr (Or.inr (le_max_right _ _)), le_max_left _ _,
      by simp only [clk]; split_ifs <;> omega⟩

/-- **A buffered family holds with its antecedent false** on this run, at any
bounds, if no member is the availability report: its window reaches a plateau
end after the gate's index `N'` on the same clock reading, where no member is
enabled. -/
theorem bufferedFairFamily_of_quiet {D δ : ℕ} {C gate : CS → Prop} {S : CL → Prop}
    (hS : ∀ l, S l → (∃ h, hop l = some h) ∧ ¬ Witness.IsAvail l) :
    BufferedFairFamily run D δ C gate S := by
  intro N N' hNN' h1 h2
  obtain ⟨P, hP, hle, hclk⟩ := plateau_after N'
  have hW : run.clk P ≤ run.bufWindow N N' D δ := by
    show clk P ≤ _
    rw [hclk]
    exact le_trans (run.clk_le_ref N') (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
  obtain ⟨-, hen⟩ := h1 P (le_trans hNN' hle) hW
  obtain ⟨l, hl, hen⟩ := hen (h2 P hle hW)
  obtain ⟨⟨h, hh⟩, ha⟩ := hS l hl
  exact absurd hen (quiet hP hh ha)

theorem bufferedFair_of_quiet {D δ : ℕ} {C gate : CS → Prop} {l : CL} {h : Mvba.Hop}
    (hh : hop l = some h) (ha : ¬ Witness.IsAvail l) : BufferedFair run D δ C gate l :=
  bufferedFair_iff_family.mpr (bufferedFairFamily_of_quiet fun _ hl => ⟨⟨h, hl ▸ hh⟩, hl ▸ ha⟩)

/-- **A buffered family holds with its owed-condition false** throughout: the
window's first index is in it. -/
theorem bufferedFairFamily_of_not_owed {D δ : ℕ} {C gate : CS → Prop} {S : CL → Prop}
    (hC : ∀ n, ¬ C (st n)) : BufferedFairFamily run D δ C gate S := by
  intro N N' hNN' h1 _
  exact (hC N' (h1 N' hNN' (le_trans (run.clk_le_ref N')
    (le_trans (Nat.le_add_right _ _) (le_max_right _ _)))).1).elim

/-! ## The instance's hypotheses, and the timed premises -/

/-- **(A-leader-rotation-k)** at `k = 1`: validator 0 leads every view. -/
theorem rotation : Mvba.LeaderRotation natViewOrderEnum Witness.schC.mvba.k thM := by
  intro v
  refine ⟨0, Nat.one_pos, 0, rfl, ?_⟩
  dsimp +instances only [Witness.nsetC, byzNodeSetFin]
  decide

/-- **(Δδ-justice)**: every row, the four families (the proposal on its two
triggers, the handoff and the availability report) and the fallback commit
vote, with their antecedents false. Nobody decides in the MVBA, so the vote's
gate, its own decision, never opens. -/
theorem timedJustice : TimedJustice Witness.schC run := by
  refine ⟨fun l h hh hfam => ?_, fun _ _ => bufferedFairFamily_of_quiet fun _ ⟨_, hl⟩ =>
      ⟨⟨.net, by rw [hl]; rfl⟩, fun ⟨_, _, _, h⟩ => (by rw [hl] at h; cases h)⟩,
    fun _ _ => bufferedFairFamily_of_quiet fun _ ⟨_, hl⟩ =>
      ⟨⟨.net, by rw [hl]; rfl⟩, fun ⟨_, _, _, h⟩ => (by rw [hl] at h; cases h)⟩,
    fun _ => bufferedFairFamily_of_quiet fun _ ⟨_, _, _, hl⟩ =>
      ⟨⟨.net, by rw [hl]; rfl⟩, fun ⟨_, _, _, h⟩ => (by rw [hl] at h; cases h)⟩,
    fun i v => bufferedFairFamily_of_not_owed fun n ⟨w, hw⟩ => Witness.not_accepted _ i w v hw,
    fun i v N N' _ _ h2 => ?_⟩
  · exact bufferedFair_of_quiet hh fun ⟨_, _, _, h⟩ => hfam (h ▸ trivial)
  · obtain ⟨-, hd, -⟩ := h2 N' le_rfl (le_trans (run.clk_le_ref N')
      (le_trans (Nat.le_add_right _ _) (le_max_right _ _)))
    exact (not_decided _ i v hd).elim

theorem lbl_deadline {n : Nat} (h : lbl n = .advance_to_deadline) : n = 0 := by
  by_cases hn : n < 35
  · revert h; interval_cases n <;> simp [lbl, prefixLabel, idle]
  · simp [lbl, if_neg hn, idle] at h

theorem lbl_fbArm {n : Nat} (h : lbl n = .advance_to_fb_arm) : n = 32 := by
  by_cases hn : n < 35
  · revert h; interval_cases n <;> simp [lbl, prefixLabel, idle]
  · simp [lbl, if_neg hn, idle] at h

theorem lbl_mvbaArm {n : Nat} (h : lbl n = .advance_to_mvba_arm) : n = 34 := by
  by_cases hn : n < 35
  · revert h; interval_cases n <;> simp [lbl, prefixLabel, idle]
  · simp [lbl, if_neg hn, idle] at h

/-- **(P-phase)**: each marker fires at its landmark's clock reading (`D = 1`,
`D + Δ = 2`, `D + 2Δ = 3`), and the phase reaches the landmark there. -/
theorem phasePunctual : PhasePunctual Witness.schC run := by
  intro L
  cases L
  · refine ⟨fun n hn => ?_, 1, ?_, ?_⟩
    · rw [lbl_deadline hn]; decide
    · simp [Landmark.Reached, run, st]
    · decide
  · refine ⟨fun n hn => ?_, 33, ?_, ?_⟩
    · rw [lbl_fbArm hn]; decide
    · simp [Landmark.Reached, run, st]
    · decide
  · refine ⟨fun n hn => ?_, 35, ?_, ?_⟩
    · rw [lbl_mvbaArm hn]; decide
    · simp [Landmark.Reached, run, st]
    · decide

/-! ## The MVBA's projection: quiet -/

/-- The MVBA's label at every one of its steps: validator 3's `Pre-Prepare`. -/
def mlbl (_ : Nat) : Mvba.Label (Fin 4) (ByzNSet 4) V E ℕ := .byz_preprepare 3 0 default

/-- The MVBA moves at the ticks, and nowhere else. -/
theorem mvbaStep_cases {n : Nat} (h : MvbaStepLabel (lbl n)) : n = 31 ∨ n = 33 ∨ 35 ≤ n := by
  by_cases hn : n < 35
  · revert h; interval_cases n <;> simp [lbl, prefixLabel, idle, MvbaStepLabel]
  · omega

theorem realizes (n : Nat) (h : MvbaStepLabel (lbl n)) :
    (Mvba.relationalTransitionSystem (Fin 4) (ByzNSet 4) V E ℕ).tr thM (st n).mvba_st (mlbl n)
      (st (n + 1)).mvba_st := by
  rcases mvbaStep_cases h with rfl | rfl | h35
  · exact tick_tr 0 (Or.inl rfl)
  · exact tick_tr 8 (Or.inr rfl)
  · show (Mvba.relationalTransitionSystem (Fin 4) (ByzNSet 4) V E ℕ).tr thM
      (Witness.mst (if n ≤ 31 then 0 else 8)) _ (Witness.mst (if n + 1 ≤ 31 then 0 else 8))
    rw [if_neg (show ¬ n ≤ 31 by omega), if_neg (show ¬ n + 1 ≤ 31 by omega)]
    exact tick_tr 8 (Or.inr rfl)

/-- **The MVBA's projection.** Its steps are the run's ticks, labelled by
the MVBA's own `byz_preprepare`. The idle tail ticks for ever, so the MVBA
is stepped infinitely often. -/
noncomputable def proj : (mvbaComponent Witness.thS thM).Projection run.toLRun where
  lbl := mlbl
  realizes n h := realizes n h
  scheduled N := ⟨max N 35, le_max_left _ _, by
    show MvbaStepLabel (lbl (max N 35))
    simp only [lbl, if_neg (show ¬ max N 35 < 35 by omega), idle, MvbaStepLabel]⟩

/-- Every state of the projection is one of the MVBA states `Witness.mst`. -/
theorem proj_at (k : Nat) : ∃ a, proj.run.at' k = Witness.mst a := ⟨_, rfl⟩

/-- The projection never expires a timer. -/
theorem mlbl_ne_expire (n : Nat) (i : Fin 4) (v : ℕ) : mlbl n ≠ .expire_timer i v := by
  simp [mlbl]

/-- **The MVBA's own two timed clauses**, on the timed projection:
(Δ-justice) with its antecedent false, since no fair MVBA label is enabled
at a quiet state; (T-timer), since no timer fires and nobody enters a view. -/
theorem mvbaOwn : Mvba.BoundedJustice Witness.schC.mvba proj.timed ∧
    Mvba.TimerPunctual Witness.schC.mvba proj.timed := by
  refine ⟨Mvba.boundedJustice_of_quiet fun N D _ => ⟨N, le_rfl,
      le_trans (proj.timed.clk_le_ref N) (Nat.le_add_right _ _),
      fun _ _ hh => by
        show ¬ Enabled _ _ (proj.run.at' N) _
        obtain ⟨a, ha⟩ := proj_at N
        rw [ha]
        exact Mvba.not_enabled_of_quiet (Witness.mquiet _) hh⟩,
    ⟨fun n i v _ hl => absurd hl (mlbl_ne_expire 0 i v), fun m i v _ hent => ?_⟩⟩
  change (proj.run.at' m).entered i v = true at hent
  obtain ⟨a, ha⟩ := proj_at m
  rw [ha] at hent
  simp [Witness.mst] at hent

/-- **The timing model at the system's MVBA**: (Δδ-justice), (P-phase), and
the MVBA's own two clauses on the projection. -/
theorem syncAtMvba : SyncAtMvba Witness.schC run :=
  ⟨timedJustice, phasePunctual, ⟨proj, mvbaOwn⟩⟩

/-! ## The bridge -/

/-- A ghost certificate over a supermajority whose members' signatures never
appear, refuted by the quorum's having a member: nobody signs a positive vote
entry or casts a fallback vote in this run. -/
local macro "wnocert" h:ident : tactic =>
  `(tactic| (
    simp only [Chorus.vote_quorum_pos, Chorus.fbcert] at $h:ident
    obtain ⟨q, hq, hall⟩ := $h:ident
    dsimp +instances only [Witness.nsetC, byzNodeSetFin] at hq hall
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos (by omega : 0 < q.val.length)
    have := hall r (by simpa using hr)
    simp +unfoldPartialApp [Veil.FieldRepresentation.get, instIsSubStateOfRefl.getFrom_id, st] at this))

/-- **The only certifiable representation is `v⊥`**, at every index: a
positive entry needs a positive FastQC, or a FallbackQC under the `FBCert`,
and nobody signs a positive vote entry or casts a fallback vote. -/
theorem certified_eq (n : Nat) (v : V)
    (hc : Certified (thS := Witness.thS) (thM := thM) (st n) v) : v = vbot := by
  obtain ⟨hpos, -, -⟩ := hc
  funext j
  simp only [Witness.thS, Cadence.chorusTheory, thM, MetaBlock.entries, decide_eq_true_eq] at hpos
  cases hv : v j with
  | none => rfl
  | some p =>
    rcases (hpos j p.1 (by simp [hv])).2 with ⟨-, h⟩ | ⟨-, -, h⟩
    · wnocert h
    · wnocert h

/-- **`ValidBridge`**, with `valid := (· = v⊥)`, in both directions at every
index. Soundness: a certified vector is `v⊥` (`certified_eq`), hence valid.
Completeness: nobody decides or holds a meta-block in the MVBA, so it asks
nothing. -/
theorem validBridge : ValidBridge run.toLRun :=
  ⟨fun n v hc => by
      show decide (v = vbot) = true
      exact decide_eq_true (certified_eq n v hc),
    fun n i v _ hd => absurd hd (not_decided _ i v),
    fun n i w v _ hacc => absurd hacc (Witness.not_accepted _ i w v)⟩

/-! ## The caller's premises -/

/-- Every correct validator has declined by clock 1: validator `x` at index
`1 + x`. -/
theorem allDeclineBy : AllDeclineBy 1 run := by
  intro i hi
  refine ⟨4, by decide, ?_⟩
  have := Witness.correct_lt hi
  show (st 4).declined i = true
  simp [st]
  omega

/-- Every correct validator participates or has declined by clock 1: each
has declined. -/
theorem allParticipateOrDeclineBy : AllParticipateOrDeclineBy 1 run := fun i hi =>
  (allDeclineBy i hi).imp fun _ h => ⟨h.1, Or.inr h.2⟩

/-- No validator participates, at any index. -/
theorem not_participating (n : Nat) (i : Fin 4) : ¬ (run.at' n).participating i = true := by
  intro hp
  change (st n).participating i = true at hp
  simp [st] at hp

/-- No correct validator participates up to any time. -/
theorem noneParticipatesUntil (x : ℕ) : NoneParticipatesUntil x run :=
  fun i _ n _ => not_participating n i

/-- Participation is synchronized within any tolerance: nobody participates. -/
theorem syncParticipationWithin (d : ℕ) : SyncParticipationWithin d run :=
  fun n i _ hp => absurd hp (not_participating n i)

/-- **C1**, with nothing to check: nobody abandons. -/
theorem noAbandonBeforeFinalizing : NoAbandonBeforeFinalizing run.toLRun := by
  intro i _ n hab
  change (st n).abandoned i = true at hab
  simp [st] at hab

/-- **C2**, with nothing to check: nobody participates. -/
theorem noEarlyStart : NoEarlyStart Witness.schC run :=
  fun n i _ hp => absurd hp (not_participating n i)

/-- The clock starts at `1`, the deadline. -/
theorem one_le_clk (n : Nat) : 1 ≤ run.clk n := by
  show 1 ≤ clk n
  simp only [clk]; split_ifs <;> omega

/-- **Declining is synchronized within any tolerance**: every correct
validator has declined by clock `1`, the run's first clock reading. -/
theorem syncDecliningWithin (d : ℕ) : SyncDecliningWithin d run := by
  intro n _ _ _ j hj
  obtain ⟨m, hm, hd⟩ := allDeclineBy j hj
  exact ⟨m, le_trans hm (le_trans (one_le_clk n) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))),
    Or.inr hd⟩

/-- Validator 0 has finalized by index 29 (clock 1), having declined and not
participated: the antecedent of the totality claim, in its branch for a
finalizer that has only declined. -/
theorem finalizes : (run.at' 29).local_committed 0 = true ∧ (run.at' 29).declined 0 = true ∧
    ¬ (run.at' 29).participating 0 = true :=
  ⟨by show (st 29).local_committed 0 = true; simp [st],
   by show (st 29).declined 0 = true; simp [st], not_participating 29 0⟩

/-! ## The proven claims apply

Not needed for non-vacuity: these check that the run is an instance of what
`Chorus.timed_finalization_atMvba` and `Chorus.timed_empty_termination`
quantify over, at their own instance regime, with nothing re-bundled, and
that the run of [Witness.lean](Witness.lean), in which every correct
validator participates, is an instance of the first as well. The last one
applies `Chorus.totality` to this run at validator 0, which has only
declined when it finalizes. -/

example (j : Fin 4) (hj : ¬ Witness.nsetC.is_byz j = true) :
    ∃ n, run.clk n ≤ max 1 run.gst + Witness.schC.Λ (Witness.schC.mvba.ℓ natViewOrderEnum) ∧
      (run.at' n).local_committed j = true :=
  timed_finalization_atMvba 4 1 rfl Witness.isByz Witness.hbyz Witness.schC natViewOrderEnum
    rotation run syncAtMvba validBridge (syncParticipationWithin _) noAbandonBeforeFinalizing
    noEarlyStart 1 allParticipateOrDeclineBy j hj

example (j : Fin 4) (hj : ¬ Witness.nsetC.is_byz j = true) :
    ∃ n, run.clk n ≤ max 1 run.gst + Witness.schC.ℓempty ∧ (run.at' n).local_committed j = true ∧
      (∀ J, Witness.thS.is_proposer J = true → (run.at' n).local_committed_neg j J = true) ∧
      ∀ J m, ¬ (run.at' n).local_committed_pos j J m = true :=
  timed_empty_termination 4 1 rfl Witness.isByz Witness.hbyz Witness.schC run syncAtMvba.1
    noAbandonBeforeFinalizing 1 allDeclineBy (noneParticipatesUntil _) j hj

example (j : Fin 4) (hj : ¬ Witness.nsetC.is_byz j = true) :
    ∃ n, Witness.run.clk n ≤
        max 0 Witness.run.gst + Witness.schC.Λ (Witness.schC.mvba.ℓ natViewOrderEnum) ∧
      (Witness.run.at' n).local_committed j = true :=
  timed_finalization_atMvba 4 1 rfl Witness.isByz Witness.hbyz Witness.schC natViewOrderEnum
    Witness.rotation Witness.run Witness.syncAtMvba Witness.validBridge
    (Witness.syncParticipationWithin _) Witness.noAbandonBeforeFinalizing Witness.noEarlyStart 0
    (fun i hi => (Witness.allParticipateBy i hi).imp fun _ h => ⟨h.1, Or.inl h.2⟩) j hj

example (j : Fin 4) (hj : ¬ Witness.nsetC.is_byz j = true) :
    ∃ m, run.clk m ≤ max (run.clk 29) run.gst + Witness.schC.dtot Witness.schC.Δ ∧
      (run.at' m).local_committed j = true :=
  totality Witness.schC Witness.schC.Δ run timedJustice (syncParticipationWithin _)
    (syncDecliningWithin _) noAbandonBeforeFinalizing 29 0 (by decide) finalizes.1 j hj

end FinalizationWitness

/-! ## The result -/

open FinalizationWitness in
/-- **The premises of Λ-finalization at the system's MVBA are jointly
satisfiable** (`FinalizationClaimAtMvba`, proven as
`timed_finalization_atMvba`), **in a run in which every correct validator
declines.** Some instance, schedule and timed run meet all of them at once:
the instance hypotheses of `Mvba.mvbaTemporal` (finitely many validators, a
correct supermajority, the view order, a correct leader in every `k` views,
a cancellative Archimedean time), the assumptions of `chorusTheory`, the
schedule, the timing model `SyncAtMvba` — (Δδ-justice), (P-phase), the
MVBA's own two clauses on the timed projection — the bridge, and the
caller's conditions: participation synchronized within `Δ`, C1, C2, and
every correct validator participating or having declined by `t`.

The last two conjuncts say which run it is: every correct validator has
declined by `t`, and none participates up to `max(t, GST) + 2Δ + 4δ`. With
(Δδ-justice) and C1 they are the premises of `TimedEmptyTerminationClaim`,
so the same run rules out that either claim holds only because no run can
meet its premises. -/
theorem timedFinalization_premises_satisfiable :
    ∃ (n f : Nat) (hf : n = 3 * f + 1) (is_byz : Fin n → Prop) (_ : DecidablePred is_byz)
      (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)
      (slot merkle_root view Phase PathChoice : Type) (_ : Inhabited slot) (_ : Inhabited merkle_root)
      (_ : Inhabited view) (_ : Inhabited Phase) (_ : Inhabited PathChoice)
      (vord : TotalOrderWithMinimum view) (_ : Chorus.Phase_EnumClass Phase)
      (_ : Chorus.PathChoice_EnumClass PathChoice) (_ : Inhabited (Fin n))
      (vfin : Cadence.ViewOrderEnum view vord)
      (time : Type) (_ : LinearOrder time) (_ : AddCommMonoid time)
      (_ : IsOrderedCancelAddMonoid time) (_ : Archimedean time)
      (_ : ByzNodeSetHonestQuorum (Fin n) (ByzNSet n) (byzNodeSetFin n f hf is_byz hbyz))
      (is_proposer : Fin n → Bool) (well_encoded : merkle_root → Bool)
      (mvba_init_state :
        Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view))
      (thM : Mvba.Theory (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view)
      (sch : Chorus.Schedule view time)
      (_ : Mvba.LeaderRotation (nset := byzNodeSetFin n f hf is_byz hbyz) vfin sch.mvba.k thM),
      (atMvba (nset := byzNodeSetFin n f hf is_byz hbyz) (slot := slot) (Phase := Phase)
        (PathChoice := PathChoice) thM).assumptions
        (Cadence.chorusTheory (slot := slot) (Phase := Phase) (PathChoice := PathChoice)
          is_proposer well_encoded mvba_init_state) ∧
      ∃ (r : TChorusRun (nset := byzNodeSetFin n f hf is_byz hbyz)
          (Cadence.chorusTheory (slot := slot) (Phase := Phase) (PathChoice := PathChoice)
            is_proposer well_encoded mvba_init_state) thM time) (t : time),
        SyncAtMvba (nset := byzNodeSetFin n f hf is_byz hbyz) sch r ∧
        ValidBridge (nset := byzNodeSetFin n f hf is_byz hbyz) r.toLRun ∧
        SyncParticipationWithin (nset := byzNodeSetFin n f hf is_byz hbyz) sch.Δ r ∧
        NoAbandonBeforeFinalizing (nset := byzNodeSetFin n f hf is_byz hbyz) r.toLRun ∧
        NoEarlyStart (nset := byzNodeSetFin n f hf is_byz hbyz) sch r ∧
        AllParticipateOrDeclineBy (nset := byzNodeSetFin n f hf is_byz hbyz) t r ∧
        AllDeclineBy (nset := byzNodeSetFin n f hf is_byz hbyz) t r ∧
        NoneParticipatesUntil (nset := byzNodeSetFin n f hf is_byz hbyz)
          (max t r.gst + sch.ℓempty) r :=
  ⟨4, 1, rfl, Witness.isByz, inferInstance, Witness.hbyz, Unit, Unit, ℕ, Witness.Ph, Witness.PC,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, natViewOrder,
    inferInstance, inferInstance, inferInstance, natViewOrderEnum, ℕ, inferInstance, inferInstance,
    inferInstance, inferInstance, Witness.hqeC, _, _, Witness.mst 0, thM, Witness.schC, rotation,
    holds, run, 1, syncAtMvba, validBridge, syncParticipationWithin _, noAbandonBeforeFinalizing,
    noEarlyStart, allParticipateOrDeclineBy, allDeclineBy, noneParticipatesUntil _⟩

open FinalizationWitness in
/-- **The premises of `TotalityClaim` are jointly satisfiable with a
finalizer that has only declined.** Some instance, schedule and timed run
meet (Δδ-justice), participation and declining synchronized within `Δ` and
C1, and in it a correct validator finalizes having declined and not
participated. That is the branch of `Chorus.totality` that takes its
synchronized openings from declining (`SyncDecliningWithin`), which the run
meets because every correct validator declines; in the run of
`Chorus.totality_premises_satisfiable` nobody declines. -/
theorem totality_premises_satisfiable_declined :
    ∃ (n f : Nat) (hf : n = 3 * f + 1) (is_byz : Fin n → Prop) (_ : DecidablePred is_byz)
      (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)
      (slot merkle_root view Phase PathChoice : Type) (_ : Inhabited slot) (_ : Inhabited merkle_root)
      (_ : Inhabited view) (_ : Inhabited Phase) (_ : Inhabited PathChoice)
      (_ : TotalOrderWithMinimum view) (_ : Chorus.Phase_EnumClass Phase)
      (_ : Chorus.PathChoice_EnumClass PathChoice) (_ : Inhabited (Fin n))
      (time : Type) (_ : LinearOrder time) (_ : AddCommMonoid time)
      (is_proposer : Fin n → Bool) (well_encoded : merkle_root → Bool)
      (mvba_init_state :
        Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view))
      (thM : Mvba.Theory (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view)
      (sch : Chorus.Schedule view time),
      (atMvba (nset := byzNodeSetFin n f hf is_byz hbyz) (slot := slot) (Phase := Phase)
        (PathChoice := PathChoice) thM).assumptions
        (Cadence.chorusTheory (slot := slot) (Phase := Phase) (PathChoice := PathChoice)
          is_proposer well_encoded mvba_init_state) ∧
      ∃ r : TChorusRun (nset := byzNodeSetFin n f hf is_byz hbyz)
          (Cadence.chorusTheory (slot := slot) (Phase := Phase) (PathChoice := PathChoice)
            is_proposer well_encoded mvba_init_state) thM time,
        TimedJustice (nset := byzNodeSetFin n f hf is_byz hbyz) sch r ∧
        SyncParticipationWithin (nset := byzNodeSetFin n f hf is_byz hbyz) sch.Δ r ∧
        SyncDecliningWithin (nset := byzNodeSetFin n f hf is_byz hbyz) sch.Δ r ∧
        NoAbandonBeforeFinalizing (nset := byzNodeSetFin n f hf is_byz hbyz) r.toLRun ∧
        ∃ k i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true ∧
          (r.at' k).local_committed i = true ∧ (r.at' k).declined i = true ∧
          ¬ (r.at' k).participating i = true :=
  ⟨4, 1, rfl, Witness.isByz, inferInstance, Witness.hbyz, Unit, Unit, ℕ, Witness.Ph, Witness.PC,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, natViewOrder,
    inferInstance, inferInstance, inferInstance, ℕ, inferInstance, inferInstance, _, _,
    Witness.mst 0, thM, Witness.schC, holds, run, timedJustice, syncParticipationWithin _,
    syncDecliningWithin _, noAbandonBeforeFinalizing, 29, 0, by decide, finalizes⟩

end Chorus

/-! ## The pinned trust base -/

/--
info: 'Chorus.timedFinalization_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timedFinalization_premises_satisfiable

/--
info: 'Chorus.totality_premises_satisfiable_declined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.totality_premises_satisfiable_declined
