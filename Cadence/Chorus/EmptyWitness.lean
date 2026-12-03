import Cadence.Chorus.EmptyTermination
import Cadence.Chorus.Witness

/-! # Chorus.EmptyWitness — the premises of Empty termination are jointly satisfiable

A conditional theorem whose premises can never hold together proves
nothing. This file exhibits **one model** — an instance and a labelled run —
that satisfies every premise of `Chorus.empty_termination`
([EmptyTermination.lean](EmptyTermination.lean)) at once:

* `Chorus.empty_termination_premises_satisfiable`: `FJustice`, `AllDecline`,
  `NoParticipationBeforeFinalizing` and `NoAbandonBeforeFinalizing` on one
  run, at a configuration that meets the model's assumptions.

It proves the premises only, never the conclusion. Because the premises are
hypotheses, one model suffices. [Premises.md](../../docs/Premises.md) §6.6
lists the premises one by one.

## The instance

The instance of [Witness.lean](Witness.lean): four validators under the
tight family `byzNodeSetFin 4 1`, validator 3 Byzantine; validator 0 the one
proposer; the system's configuration `chorusTheory`, and the MVBA of that
file, in its initial state `Witness.mst 0` throughout. Nobody proposes to
the MVBA and the oracle never steps it.

## The run

The deadline marker fires first, since a correct validator declines only
after the deadline. Then the three correct validators decline, which sends
each one's vote with `⊥` for the proposer; each takes the three correct
votes, forms the `⊥` FastQC, signs the `⊥` entry of its fast commit vote and
casts the vote, broadcasts the `⊥` entry of the commit certificate, commits
the proposer's `⊥` entry on validator 0's certificate and finalizes. The
fallback arm and the MVBA arm open after that, on a run in which every
correct validator has finalized. Nobody participates, nobody proposes, and
nobody abandons. The Byzantine validator 3 then casts a vote with no entry,
and the run idles on that step, which no longer changes the state.

It is the run the proof of `Chorus.empty_termination` describes, in the
case in which nobody finalizes early. With `x` a correct validator
(`x < 3`), the step that sets each record is:

* the deadline marker: `0`; `x`'s decline, with its vote: `1 + x`;
* `x`'s receipt of `y`'s vote (`y < 3`): `4 + 3x + y`; its `⊥` FastQC:
  `13 + x`; its commit signature: `16 + x`; its fast commit vote: `19 + x`;
  its commit certificate broadcast: `22 + x`; its committed `⊥` entry:
  `25 + x`; its finalization: `28 + x`;
* the fallback-arm marker at `31`, the MVBA-arm marker at `32`, validator
  3's vote cast at `33`, and the same step from `34` on, where the state no
  longer changes.

## Why the proofs are short

As in [Witness.lean](Witness.lean), every state is a closed formula in its
index (`st`), so a transition is linear arithmetic over the index. In the
idle tail no fair label is enabled, the availability report aside, which
nobody owes since nobody holds a meta-block: every fired-once record of the
empty outcome is set, and every other rule needs a participating validator
or a message nobody sent. So every clause of `FJustice` holds with its
antecedent false. -/

namespace Chorus

open Cadence

namespace EmptyWitness

attribute [local instance] Witness.nsetC Witness.cntC natViewOrder

/-- Chorus's states and labels at the instance of [Witness.lean](Witness.lean). -/
abbrev CS := Witness.CS
abbrev CL := Witness.CL

/-! ## The states and the labels -/

open Phase_IndT PathChoice_IndT in
/-- Chorus's state at index `n`. -/
def st (n : Nat) : CS where
  phase := if n ≤ 0 then pre_deadline else if n ≤ 31 then post_deadline
    else if n ≤ 32 then post_fb_arm else post_mvba_arm
  msg_proposer_signed _ _ := false
  msg_chunk _ _ _ _ := false
  msg_vote_pos_sig _ _ _ := false
  msg_vote_neg_sig r j := decide (j.val = 0 ∧ r.val < 3 ∧ 1 + r.val < n)
  msg_vote_cast r := decide ((r.val < 3 ∧ 1 + r.val < n) ∨ (r.val = 3 ∧ 33 < n))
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
  mvba_st := Witness.mst 0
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

/-- The idle step: the Byzantine validator 3 casts a vote that has no entry.
It is one of the adversary's labels, under no fairness premise, and it
changes nothing once it has fired. -/
def idle : CL := .byz_cast_vote 3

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
  | 31 => .advance_to_fb_arm
  | _ => .advance_to_mvba_arm

/-- The label of the step out of index `n`: the active prefix, then the idle
step for ever. -/
def lbl (n : Nat) : CL := if n < 33 then prefixLabel n else idle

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
  `(tactic| (simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp]; wfields))

/-- Evaluate `lbl` at a literal index to the label it names. -/
local macro "wlabel" : tactic =>
  `(tactic| simp only [lbl, prefixLabel, idle, Nat.reduceLT, Nat.reduceAdd, ↓reduceIte])

/-- One step of the run. -/
local macro "wstep" : tactic => `(tactic| (wexpose <;> wnorm <;> wclose))

/-! ## The run is a run of the model

Index 0 is initial and every step is a transition: the 34 steps of the
active prefix, then the idle tail, whose state no longer changes. The
configuration and its assumptions are those of [Witness.lean](Witness.lean)
(`Witness.holds`). -/

theorem starts : Witness.sys.init Witness.thS (st 0) := by
  simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Init, trSimp]
  simp +unfoldPartialApp [Veil.FieldRepresentation.set,
      Veil.CanonicalField.set, Veil.FieldUpdateDescr.fieldUpdate,
      Veil.FieldUpdatePat.match, Veil.IteratedArrow.curry,
      Veil.IteratedArrow.uncurry, Veil.IteratedProd.patCmp,
      instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id,
      instIsSubReaderOfRefl.readFrom_id,
      Veil.FieldRepresentation.get, st, Witness.thS, Cadence.chorusTheory, Chorus.State.mk.injEq,
      funext_iff]

theorem steps_prefix (n : Nat) (h : n < 34) :
    Witness.sys.tr Witness.thS (st n) (lbl n) (st (n + 1)) := by
  interval_cases n <;> wlabel <;> wstep

/-- From index 34 on the state no longer changes. -/
theorem st_stable {n : Nat} (h : 34 ≤ n) : st n = st 34 := by
  simp only [st, Chorus.State.mk.injEq, if_neg (show ¬ n ≤ 0 by omega),
    if_neg (show ¬ n ≤ 31 by omega), if_neg (show ¬ n ≤ 32 by omega), funext_iff, decide_eq_decide]
  and_intros <;> intros <;> first | trivial | rfl | omega | (split_ifs <;> first | rfl | omega)

/-- The idle step is a transition from the idle state to itself. -/
theorem tail_step : Witness.sys.tr Witness.thS (st 34) idle (st 34) := by
  simp only [idle]
  wstep

theorem steps (n : Nat) : Witness.sys.tr Witness.thS (st n) (lbl n) (st (n + 1)) := by
  by_cases h : n < 34
  · exact steps_prefix n h
  · rw [st_stable (n := n) (by omega), st_stable (n := n + 1) (by omega)]
    have : lbl n = idle := by simp only [lbl, if_neg (show ¬ n < 33 by omega)]
    rw [this]
    exact tail_step

/-- **The labelled run.** -/
noncomputable def run : ChorusRun Witness.thS Witness.thM where
  at' := st
  lbl := lbl
  holds := Witness.holds
  starts := starts
  steps := steps

/-! ## No fair label is enabled in the idle tail

Every correct validator has finalized, so the steps of the commit round are
spent; every vote receipt, FastQC, commit signature, commit vote and
certificate broadcast of the empty outcome has fired; every other rule
needs a participating validator, a message nobody sent, or an MVBA decision
nobody made. -/

/-- Expose a transition's guards in a hypothesis, evaluated at `st`. -/
local macro "wunfold" h:ident : tactic =>
  `(tactic| (
    simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at $h:ident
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
-- the decision-reading labels to `Witness.not_decided`, the MVBA
-- certificate's finalization routes to `Witness.not_certified`, and read
-- every other row's guards at the state.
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
      simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, hdec, -⟩ := htr
      exact Witness.not_decided _ _ _ hdec
    case on_mvba_decide_neg =>
      simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, hdec, -⟩ := htr
      exact Witness.not_decided _ _ _ hdec
    case commit_assign_pos_mvba =>
      simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, -, -, -, -, hc, -⟩ := htr
      exact Witness.not_certified _ _ _ hc
    case commit_assign_neg_mvba =>
      simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, -, -, -, -, hc, -⟩ := htr
      exact Witness.not_certified _ _ _ hc
    case send_mvba_cert =>
      simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, -, hdc, -⟩ := htr
      exact Witness.not_decidedCert _ _ _ hdc
    case mvba_terminate =>
      simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, hdec, -⟩ := htr
      exact Witness.not_decided _ _ _ hdec
    case cast_fb_commit =>
      simp only [Witness.sys, atMvba, Chorus.relationalTransitionSystem, Chorus.Next, Chorus.NextAct, trSimp] at htr
      obtain ⟨-, -, -, hdec, -⟩ := htr
      exact Witness.not_decided _ _ _ hdec
    all_goals wunfold htr
    all_goals (repeat (obtain ⟨_, htr⟩ := htr))
    all_goals wnorm
    all_goals first | omega | wquorum | wmember))

/-- In the idle state no row other than the availability report is enabled. -/
theorem quiet34 {l : CL} {hd : Mvba.Hop} (hh : hop l = some hd) (ha : ¬ Witness.IsAvail l) :
    ¬ Enabled Witness.sys Witness.thS (st 34) l := by
  wquiet

/-- In the idle state no fair label is enabled: the rows by `quiet34`, and
the three phase markers because the phase is past the last landmark. -/
theorem justice34 (l : CL) (hj : JusticeLabel l) (ha : ¬ Witness.IsAvail l) :
    ¬ Enabled Witness.sys Witness.thS (st 34) l := by
  by_cases hm : MarkerLabel l
  · obtain ⟨L, rfl⟩ := (markerLabel_iff l).mp hm
    rintro ⟨s', htr⟩
    cases L <;> simp only [Landmark.marker] at htr <;> wunfold htr
  · obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp ((hop_isSome_iff l).mpr ⟨hj, hm⟩)
    exact quiet34 hh ha

theorem justice_tail {n : Nat} (hn : 34 ≤ n) (l : CL) (hj : JusticeLabel l)
    (ha : ¬ Witness.IsAvail l) : ¬ Enabled Witness.sys Witness.thS (run.at' n) l := by
  show ¬ Enabled Witness.sys Witness.thS (st n) l
  rw [st_stable hn]
  exact justice34 l hj ha

/-! ## The premises -/

/-- **(F-justice)**, every clause with its antecedent false: from any `N` on
the idle state is reached, and there no fair label is enabled; the
availability report is owed nowhere, since nobody holds a meta-block. -/
theorem fJustice : FJustice run :=
  ⟨fun l hj hfam N hen => absurd (hen (max N 34) (le_max_left _ _)).2
      (justice_tail (le_max_right _ _) l hj fun ⟨_, _, _, h⟩ => hfam (h ▸ trivial)),
    fun _ _ N hen => by
      obtain ⟨-, l, ⟨_, rfl⟩, hl⟩ := hen (max N 34) (le_max_left _ _)
      exact absurd hl (justice_tail (le_max_right _ _) _ ⟨fun h => h, fun h => h, fun h => h⟩
        fun ⟨_, _, _, h⟩ => by cases h),
    fun _ N hen => by
      obtain ⟨-, l, ⟨_, _, _, rfl⟩, hl⟩ := hen (max N 34) (le_max_left _ _)
      exact absurd hl (justice_tail (le_max_right _ _) _ ⟨fun h => h, fun h => h, fun h => h⟩
        fun ⟨_, _, _, h⟩ => by cases h),
    fun i v N hen => by
      obtain ⟨⟨w, hw⟩, -⟩ := hen N le_rfl
      exact (Witness.not_accepted 0 i w v hw).elim⟩

/-- Every correct validator declines: validator `x` at index `1 + x`. -/
theorem allDecline : AllDecline run := by
  intro i hi
  refine ⟨4, ?_⟩
  have := Witness.correct_lt hi
  show (st 4).declined i = true
  simp [st]
  omega

/-- No validator participates, at any index. -/
theorem noneParticipates : NoneParticipates run := by
  intro i _ n hp
  change (st n).participating i = true at hp
  simp [st] at hp

/-- No correct validator participates before it has finalized: none
participates at all. -/
theorem noParticipationBeforeFinalizing : NoParticipationBeforeFinalizing run :=
  noneParticipates.noParticipationBeforeFinalizing

/-- **C1**, with nothing to check: nobody abandons. -/
theorem noAbandonBeforeFinalizing : NoAbandonBeforeFinalizing run := by
  intro i _ n hab
  change (st n).abandoned i = true at hab
  simp [st] at hab

/-- Validator 0 is a proposer of the configuration: the empty vector has an
entry to be `⊥` in. -/
theorem proposer : Witness.thS.is_proposer 0 = true := by
  simp [Witness.thS, Cadence.chorusTheory]

/-! ## The proven claim applies

Not needed for non-vacuity: this checks that the run is an instance of what
`Chorus.empty_termination` quantifies over, at its own instance regime. -/

example : FinalizesEmpty run :=
  empty_termination 4 1 rfl Witness.isByz Witness.hbyz run fJustice allDecline
    noParticipationBeforeFinalizing noAbandonBeforeFinalizing

end EmptyWitness

/-! ## The result -/

open EmptyWitness in
/-- **The premises of `Chorus.empty_termination` are jointly satisfiable.**
Some instance and run meet all of them at once: the theorem's hypotheses
(the concrete family at some `n = 3f + 1` with at most `f` Byzantine
validators), a configuration that meets the model's assumptions and has a
proposer, and the claim's four premises — (F-justice), `AllDecline`,
`NoParticipationBeforeFinalizing` and the caller premise C1.

It rules out that the claim is vacuous: there is a run of the model in
which every correct validator declines and none participates before it has
finalized, under the fairness premise. In this run no correct validator
participates at all. The configuration has a proposer, so the vector the
validators finalize has an entry. -/
theorem empty_termination_premises_satisfiable :
    ∃ (n f : Nat) (hf : n = 3 * f + 1) (is_byz : Fin n → Prop) (_ : DecidablePred is_byz)
      (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)
      (slot merkle_root view Phase PathChoice : Type) (_ : Inhabited slot) (_ : Inhabited merkle_root)
      (_ : Inhabited view) (_ : Inhabited Phase) (_ : Inhabited PathChoice)
      (_ : TotalOrderWithMinimum view) (_ : Chorus.Phase_EnumClass Phase)
      (_ : Chorus.PathChoice_EnumClass PathChoice) (_ : Inhabited (Fin n))
      (thS : Chorus.Theory slot (Fin n) (ByzNSet n) merkle_root
        (Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view))
        (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) (Mvba.Msg view (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root)) Phase PathChoice)
      (thM : Mvba.Theory (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view),
      (atMvba (nset := byzNodeSetFin n f hf is_byz hbyz) (slot := slot) (Phase := Phase)
        (PathChoice := PathChoice) thM).assumptions thS ∧
      (∃ j, thS.is_proposer j = true) ∧
      ∃ r : ChorusRun (nset := byzNodeSetFin n f hf is_byz hbyz) thS thM,
        FJustice (nset := byzNodeSetFin n f hf is_byz hbyz) r ∧
        AllDecline (nset := byzNodeSetFin n f hf is_byz hbyz) r ∧
        NoParticipationBeforeFinalizing (nset := byzNodeSetFin n f hf is_byz hbyz) r ∧
        NoAbandonBeforeFinalizing (nset := byzNodeSetFin n f hf is_byz hbyz) r :=
  ⟨4, 1, rfl, Witness.isByz, inferInstance, Witness.hbyz, Unit, Unit, ℕ, Witness.Ph, Witness.PC,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, natViewOrder,
    inferInstance, inferInstance, inferInstance, Witness.thS, Witness.thM, Witness.holds,
    ⟨0, proposer⟩, run, fJustice, allDecline, noParticipationBeforeFinalizing,
    noAbandonBeforeFinalizing⟩

end Chorus

/-! ## The pinned trust base -/

/--
info: 'Chorus.empty_termination_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.empty_termination_premises_satisfiable
