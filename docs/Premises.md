# The premises

*The ledger of the premises of every claim, each listed once.
[The guide's chapter 2](https://larskuhtz.github.io/cadence/guide/claims/) introduces them in plain words; this
page is the authority for the list.*

Every liveness claim of this development is conditional: it holds in every
run that meets its premises. The premises play the role of the claim's
axioms, so they are what an auditor has to believe. This page lists each
one once, says what it is for and why it is plausible, and points to the
evidence for the two properties the machine can check.

**What is machine-checked about the premises, and what is not.**

* **Consistency.** All premises of a claim hold together in one model: a
  *witness theorem* exhibits an instance and a run meeting every one of
  them at once. A claim whose premises could never hold together would be
  vacuous. Every claim below has its witness.
* **Each premise is used.** Every premise is consumed by some step of the
  claim's proof, so none of them can be dropped without a replacement.
  This is the best-effort half of independence (§7 says how it was
  checked).
* **Completeness** comes from the proofs: the claims are proven from
  exactly the premises listed, kernel-checked, with no further axiom
  ([Cadence.lean](../Cadence.lean) pins every axiom footprint).
* **Plausibility is the auditor's judgement.** No tool can check that a
  premise describes the runs a real network and a real implementation
  produce. Each entry below therefore says, in one line, why it is
  plausible on its own, and names the paper's sentence it formalises, or
  says that it is a modelling choice and where the choice is justified.

![One claim with its premises and its witness: Liveness of the composed system on a fixed schedule, Composed.liveness, proven from the configuration and the run premises listed, each with the proof step that uses it; whether each is plausible is the auditor's judgement; one model, Composed.Witness.liveness_premises_satisfiable, meets all of them at once.](diagrams/claim-premise-witness.svg)

**How an entry reads.** The heading is the premise's Lean name and, where
it has one, its tag. Then, one line each:

* **Role** — what the premise is for, in plain words.
* **Plausible** — why a real environment or implementation meets it.
* **Satisfiable** — "obvious", or the witness theorem that shows it.
* **Used in** — the proof step that consumes it.
* **Paper** — the paper's statement it formalises, or "modelling choice"
  with a pointer to the justification.

The premises' definitions are in
[Chorus/Liveness.lean](../Cadence/Chorus/Liveness.lean),
[Chorus/Schedule.lean](../Cadence/Chorus/Schedule.lean),
[Mvba/Liveness.lean](../Cadence/Mvba/Liveness.lean) and
[Mvba/Schedule.lean](../Cadence/Mvba/Schedule.lean); each
docstring starts with the role line of this page. The gate of Cadence on a
fixed schedule ([FixedSchedule.md](FixedSchedule.md)) has its premises in
[FixedSchedule/Schedule.lean](../Cadence/FixedSchedule/Schedule.lean) and
its own section, §10. The batching lemma of its range messages has its
premises in [Batching.lean](../Cadence/Batching.lean) and §11.

## Contents

0. [The composed system: the premises of the end claims](#0-the-composed-system-the-premises-of-the-end-claims)
1. [The claims and their premises](#1-the-claims-and-their-premises)
2. [The setting: hypotheses on the instance](#2-the-setting-hypotheses-on-the-instance)
3. [Scheduling: the untimed premises](#3-scheduling-the-untimed-premises)
4. [Timing: the timed premises](#4-timing-the-timed-premises)
5. [The seam between Chorus and the MVBA](#5-the-seam-between-chorus-and-the-mvba)
6. [The caller's conditions](#6-the-callers-conditions)
7. [Independence: every premise is used](#7-independence-every-premise-is-used)
8. [What is not a premise](#8-what-is-not-a-premise)
9. [The Conductor's timed claims](#9-the-conductors-timed-claims)
10. [The gate's timed claims](#10-the-gates-timed-claims)
11. [Range messages: the batching lemma](#11-range-messages-the-batching-lemma)

## 0. The composed system: the premises of the end claims

*Read this section first. It is the whole list of what the composed timed
claims on the fixed schedule assume, with the gate in place of the
Conductor ([FixedSchedule.md](FixedSchedule.md) §2.1). Every condition one
module needs from the other is discharged inside the composition (§0.4), so
what remains is about the environment and the configuration: the network
and the schedule, the fairness of each module's correct steps, and the seam
between Chorus and the MVBA. The premises are fixed and type-checked in
[Composed/Schedule.lean](../Cadence/Composed/Schedule.lean) and
[Composed/GateSchedule.lean](../Cadence/Composed/GateSchedule.lean); each
line names the Lean lemma that uses it. One model meets them all at once
(§0.5). The paper's
composed claims at the Conductor are proven on `master`. The composed
system's safety claims take no run premise (§1).*

**The premises by name.** The right column says where the premise sits in
the claims' statements, and the sections below take them in that order.

| Premise (tag) | In the statement | Below |
|---|---|---|
| Validators and faults | `n`, `f`, the fault pattern `fmF`; the time theory | §0.2 |
| Partial synchrony, (Δδ-justice), (Δ-justice) | inside `SlotAdmissible` | §0.3 |
| Local steps take no time (`δ = 0`) | `GateSchedule.δ_zero`, `GlueRows` | §0.2, §0.3 |
| Synchronized clocks, (P-phase), (T-timer), (P-open) | inside `SlotAdmissible` and `OrchAdmissible` | §0.3 |
| Fair scheduling, (F-justice) | inside `SlotAdmissible` | §0.3 |
| The configuration | `GateSchedule`, `GateWidth`, `StartTimes`; `GenesisBeforeStart` (Liveness, Recovery, censorship resistance); `ParamAssumption` (Recovery, censorship resistance) | §0.2 |
| Correct MVBA leaders, (A-leader-rotation-k) | `hrot : Mvba.LeaderRotation …` | §0.2 |
| A proposer per slot | `hprop` | §0.2 |
| The certificate bridge, (ValidBridge) | inside `SlotAdmissible` | §0.3 |
| On time at the deadline, (P-incl) | `SlotInclusive` (censorship resistance only) | §0.3 |
| A proposal to make | `∃ m, well_encoded m` (censorship resistance only) | §0.2 |

`SysSync` is `GlueRows ∧ OrchAdmissible ∧ SlotAdmissible`: the whole run
premise. `OrchAdmissible` is the gate's timing model on its part of the
run (§10.3), `SlotAdmissible` Chorus's on the part of every slot a correct
validator participates in or has declined (§3–§5).

### 0.1 The claims

| Claim | What it says | Proven by |
|---|---|---|
| `Composed.Corollary4Claim` — Corollary 4 (`cor:chorus-correctness-within-cadence`) | in every admissible composed run, every slot's Chorus part meets every condition Chorus's timed contract takes from its caller: Δ-synchronized participation, Δ-synchronized declining, C1, C2, and participation or decline by `T_s = max(GST, D_s)`. Chorus's finalization by `T_s + Λ`, `ℓ`-Termination, `d_tot`-Totality and Termination then hold of every slot with no caller premise left | `Composed.corollary4`; `Composed.corollary4_finalization`, `…_bounded_termination`, `…_totality`, `…_termination` ([Composed/Corollary4.lean](../Cadence/Composed/Corollary4.lean)) |
| `Composed.BoundedConcurrencyClaim B` — Lemma 5 (`lemma:cadence-bounded-concurrency`) at `𝓑 = B` | at every reachable state, no correct validator participates in `B + 1` slot instances it has not abandoned | `Composed.boundedConcurrency` ([Composed/Concurrency.lean](../Cadence/Composed/Concurrency.lean)) |
| `Composed.LivenessClaim` — Liveness (Definition 2 (`def:liveness`)) in the fixed schedule's form | every slot `s` has a vector of slot `s` in every correct validator's local log by `T_s + Λ` | `Composed.liveness` ([Composed/Liveness.lean](../Cadence/Composed/Liveness.lean)) |
| `Composed.RecoveryClaim` — `Λ`-Recovery (the paper's counterpart is Lemma 16 (`lemma:conductor-recovery`)) | every slot starting at least `Λ` after GST is opened, and participated in, by every correct validator by its starting time | `Composed.recovery` ([Composed/Liveness.lean](../Cadence/Composed/Liveness.lean)) |
| `Composed.CensorshipClaim` — censorship resistance (Definition 3 (`def:censorship-resistance`)) with `c = Λ` | for every slot `s` starting at least `Λ` after GST and every correct proposer `j` of `s`, `j` proposes some `P`, and every correct validator appends by `T_s + Λ` a vector of slot `s` that holds `P` for `j` | `Composed.censorship` ([Composed/Censorship.lean](../Cadence/Composed/Censorship.lean)) |

The constants are Chorus's contract instance's: `Λ`, `d_tot = Δ` and the
deadlines of `Chorus.chorusWithTotality` (`Composed.cwt_Λ`,
`Composed.cwt_d_tot`, `Composed.cwt_deadline`). Lemma 5 takes only
`GateWidth`. Corollary 4 takes the lines marked (C4) below; Liveness takes
those and `GenesisBeforeStart`; Recovery takes Liveness's and the parameter
assumption; censorship resistance takes Recovery's and the two marked (CR).
Three of Corollary 4's consequences, `Composed.corollary4_bounded_termination`,
`…_totality` and `…_termination`, are stated of one slot's part as Chorus's
contract states them: they take the slot's projection `ps` with its
admissibility `Chorus.Admissible (partRun ps)` explicitly, and in a run that
meets `SysSync` it is `SlotAdmissible` (§0.3) that supplies them.

Censorship resistance at the level of blocks, `Composed.block_censorship`
([Composed/Blocks.lean](../Cadence/Composed/Blocks.lean),
[FixedSchedule.md](FixedSchedule.md) §2.7): from `GST + Λ`, every slot with
a correct proposer is a block in every correct validator's log by
`T_s + Λ`. It takes censorship resistance's premises and adds none, and so
do the block forms of the safety claims (§1).

### 0.2 The instance and the configuration

* **`n = 3f + 1`, at most `f` Byzantine, one fault pattern** (`fmF`) —
  "correct" is one notion for the gate, every slot's Chorus and the glue,
  used in every Chorus quorum argument through Chorus's instance (§2.1).
  (C4)
* **Chorus's configuration** at the system's (`Cadence.chorusTheory`,
  `Cadence.mvbaTheory`), with the view enumeration, (A-leader-rotation-k)
  (`hrot`, §2.3, §2.5) and a cancellative, Archimedean time (§2.6) — the
  configuration at which Chorus's contract instance
  `Chorus.chorusWithTotality` is formed, used in `Composed.caller_totality`
  and `Composed.caller_finalization`. (C4)
* **The slot has a proposer** (`hprop`, §2.10) — forms Chorus's contract
  instance, and no step of the composed proofs uses it otherwise. (C4)
* **The proposers** — the glue's per-slot proposer assignment is Chorus's
  by construction in the censorship claim (`is_proposer j` in every slot),
  so no tie between the two is assumed.
* **A well-encoded root exists** (`∃ m, well_encoded m`) — a correct
  proposer has a proposal to submit, used in the `on_propose` row's
  enabledness (`Chorus.propose_exists` in `Composed.censorship_of`). (CR)
* **`GateSchedule`** — one `Δ`, one `δ`, the MVBA's constants, each slot's
  deadline, the gate's width `B ≥ 1` and the spacing `τ ≥ 0` of the
  starting times, with two ties:
  * **`D_eq`** — each slot's deadline is its starting time plus `Δ`, used
    in C2 (`Composed.c2_slot`) and where `T_s` meets the gate's
    `start(s) + Δ` (`Composed.caller_finalization`,
    `Composed.completion_in`). (C4)
  * **`δ_zero`** — each glue handler runs with its event once GST has
    passed, and by GST before it (§0.3), and per-slot
    Totality returns tolerance `Δ` as `Δ`, used in every glue row
    (`Composed.participating_by`, `Composed.ref_le_bound`) and in
    `d_tot = Δ` (`Composed.caller_totality`, `Composed.openings_sync`).
    (C4)
* **`GateWidth sch.B`** (§10.2) — the gate is `B` slots wide, used in the
  gate's Totality inside `Composed.openings_sync`, and the only premise of
  Lemma 5 (`Composed.bounded_concurrency`). (C4)
* **`StartTimes start₀ τ`** (§10.2) — slot `s` starts at
  `start₀ + s • τ`, used in C2 (`Composed.c2_slot`), in the gate's
  completion (`Composed.completion_in`) and in Recovery
  (`Composed.recovery_in`). (C4)
* **`GenesisBeforeStart`** (§10.2) — the run does not begin after slot 1
  starts, used in the gate's completion (`Composed.completion_in`, hence
  Liveness) and Recovery (`Composed.recovery_in`).
* **The parameter assumption** `Δ + Λ ≤ B • τ` (`ParamAssumption`, §10.2)
  — the slot `B` below `s` is finalized before `s` starts, used only in
  Recovery (`Composed.recovery_in`), hence in censorship resistance.

### 0.3 The run: `Composed.SysSync`

* **`GlueRows`** — each glue handler fires within `δ` of the later of its
  gate and GST, and each correct validator has opened or declined each
  slot `s` by `max(GST, D_s) + δ` (the decline rule,
  [FixedSchedule.md](FixedSchedule.md) §2.5): the timed form of the glue's
  handlers, Algorithm 1, lines 17–26
  (`line:participate`–`line:pending-remove`). At `δ = 0` a handler whose
  gate opens after GST runs with the event it handles, as the paper's
  handlers do; one whose gate opens before GST may wait until GST, and no
  claim needs more, since every timed claim's bound starts no earlier than
  GST. `open_` is used in
  `Composed.participating_by` and `decline` in `Composed.pod_composed`
  (C4), `finalize` in `Composed.caller_totality` and
  `Composed.caller_finalization`, `append` in `Composed.appended_by`, and
  `propose` in `Composed.censorship_of` (CR).
* **`OrchAdmissible`** — the gate meets its timing model on its part of
  the run (`FixedSchedule.Admissible`, which is `FixedSchedule.Sync`,
  §10.3), used in its clock (`Composed.clock_le`, hence C2) and in the
  gate's Totality, completion and Recovery (`Composed.openings_sync`,
  `Composed.completion_in`, `Composed.recovery_in`). (C4)
* **`SlotAdmissible`** — every slot a correct validator participates in
  or has declined meets Chorus's timing model on its part of the run
  (`Chorus.Admissible`, which names §3.1, §3.2, §4.1–§4.3 and §5.1 at the
  slot's deadline), used in every use of a Chorus field and, through
  (P-phase), in `Composed.deadline_le_of_passed`. (C4) Every slot's part
  is asked for the certificate bridge `Chorus.ValidBridge` against one
  MVBA validity predicate for all slots, so across slots the bridge also
  carries the paper's binding of validity to the instance's slot (§5.1).
* **`SlotInclusive`** — (P-incl), Chorus's `DeadlineInclusive` (§4.8), on
  every started slot's part of the run, used in
  `Chorus.within_proposal_recorded_incl` in `Composed.censorship_of`.
  (CR)

### 0.4 What is not a premise: the caller conditions

Every condition one module's claims take from its caller is a theorem
about the composed run ([Composed/Corollary4.lean](../Cadence/Composed/Corollary4.lean)):

| condition | of | discharged by |
|---|---|---|
| `AllParticipateOrDeclineBy T_s` (§6.7) | Chorus | `Composed.pod_slot` |
| C1, `NoAbandonBeforeFinalizing` (§6.2) | Chorus | `Composed.c1_slot` |
| C2, `NoEarlyStart` (§6.3) | Chorus | `Composed.c2_slot` |
| `SyncParticipationWithin Δ` (§6.4) | Chorus | `Composed.sync_slot` with `Composed.openings_sync` |
| `SyncDecliningWithin Δ` (§6.4) | Chorus | `Composed.decl_slot`: a decline is never before the deadline (`Composed.declined_phase`, `Composed.deadline_le_of_passed`), and by `max(GST, D_s)` every correct validator participates or has declined |
| (R-tot) (§10.4) | the gate | `Composed.caller_totality` |
| (R-fin) (§10.4) | the gate | `Composed.caller_finalization` |

Two rows are not independent of the run premise: they are the decline row
of `GlueRows` (§0.3) read back. `Composed.pod_slot` is that row together
with the `on_open` row (a validator that has opened the slot by
`max(GST, D_s)` participates at the same instant), and the half of
`Composed.decl_slot` that bounds every other correct validator by
`max(GST, D_s)` is the same reading; its other half, that no decline comes
before the deadline, is (P-phase) inside `SlotAdmissible`. So is the upper
bound of `Composed.decline_window` (`t ≤ max(GST, D_s)` for the time `t` of a
decline). The row is stated by its effect for the reason
[Composed/Schedule.lean](../Cadence/Composed/Schedule.lean) gives at
`GlueRows`. Corollary 4's last condition, participation or decline by
`T_s`, is therefore that run premise restated on the slot's part, not a
consequence of the other premises.

The MVBA's caller conditions (§6.5) are derived inside Chorus's claims
(§8).

### 0.5 The composed witness: every line at once

[Composed/Witness.lean](../Cadence/Composed/Witness.lean). One model of the
composed system on a fixed schedule meets every line of §0.2 and §0.3
together:

| Claim | Its premises jointly satisfied by |
|---|---|
| Corollary 4 (`Corollary4Claim`) | `Composed.Witness.corollary4_premises_satisfiable` |
| Lemma 5 (`BoundedConcurrencyClaim`) | `Composed.Witness.boundedConcurrency_premises_satisfiable` (`GateWidth`, and the reachable states of the run) |
| Liveness by `T_s + Λ` (`LivenessClaim`) | `Composed.Witness.liveness_premises_satisfiable` |
| `Λ`-Recovery (`RecoveryClaim`) | `Composed.Witness.recovery_premises_satisfiable` |
| Censorship resistance with `c = Λ` (`CensorshipClaim`) | `Composed.Witness.censorship_premises_satisfiable` |
| the gate's Boundedness, Totality, completion and Recovery (§10) | `Composed.Witness.gate_premises_satisfiable`, on the gate's part of the same run, the caller's (R-tot) and (R-fin) included |

*The model.* Four validators, validator 3 Byzantine and silent;
validator 0 proposes in every slot and leads every MVBA view; `Δ = τ = 1`,
`δ = 0`, `ℓ_MVBA = 24`, so `Λ = 32`; the gate `B = 33` slots wide, the
least width the parameter assumption allows (`Δ + Λ = 33 = B • τ`); slot
`s` starts at `s`; the run begins at time `0`, and GST is `0`.

*The run.* Every clock reading `t` is one block of 50 steps: each correct
validator opens slot `t` at the gate, participates, and validator 0
proposes, sending every validator its chunk; the correct validators record
it. At `t + 1`, the slot's deadline, it takes the fast path, every correct
validator finalizes it, completes it at the gate, abandons it, appends its
vector, and receives the correct validators' votes; at `t + 2` and `t + 3`
its arm markers fire on a quiet instance. Every slot is the one before it,
shifted by `τ`. Every handler fires in the clock reading its gate opens at,
so every row holds with nothing pending when the clock moves.

*What it exercises.* Every correct validator opens every slot before its
deadline, so the decline row holds by its "opened" disjunct and the glue's
`on_deadline` never fires. The `declined` disjuncts of the decline row and
of `SlotAdmissible`'s guard are therefore not exercised by this run. They
are at the slot level, by Chorus's own witnesses, in which every correct
validator declines: `Chorus.timedFinalization_premises_satisfiable`,
`Chorus.totality_premises_satisfiable_declined` and
`Chorus.empty_termination_premises_satisfiable` (§1).

*What no model exercises.* No composed model has a decline or a GST after
`0`. So the `declined` disjuncts of `GlueRows` and of `SlotAdmissible`'s
guard, the antecedent of Chorus's `SyncDeclining` on a composed run, and
the statements `Composed.decline_window` and
`Composed.decline_votes_delivered` have **no joint-satisfiability evidence
at the system level**. The slot-level witnesses above cover one declined
slot at a time; they do not show that the glue's decline row, the gate's
`OrchAdmissible` and the per-slot `Chorus.Admissible` of many declined
slots hold together on one clock with one GST. That combination, a stall
before GST followed by catching up through declined slots, is the one the
fixed schedule is for. The run is open ([FixedSchedule.md](FixedSchedule.md)
§9, [TODO.md](TODO.md)).

*An argument, not evidence,* that nothing in the premises forbids such a
run: every glue row and every row of Chorus's `TimedJustice` is measured
from the later of its event and GST, so before GST each asks only for an
action by GST plus its bound, and a network stalled before GST meets them;
the inputs (`participate`, `propose`, `decline`, `abandon`) carry no
fairness, so nothing but the glue's own rows times them; and the remaining
rows that hold before GST, (P-open) (`OpenPunctual`) and (P-phase)
(`PhasePunctual`), are local timers with no message in them. This is the
reviewer's plausibility argument; no theorem checks it.

Each theorem proves the premises only, never a conclusion. As a check that
the premise set is the one the claims take, each proven claim is applied
to the model in [Composed/Witness.lean](../Cadence/Composed/Witness.lean).
Recovery's antecedent holds there from slot `32` on
(`Composed.Witness.recovery_applies`), and censorship resistance's
conclusion is instantiated at that slot.

## 1. The claims and their premises

Each row is a headline claim, the premises it takes (by the section of this
page that has them), and its witness. The safety claims take no run
premise; their hypotheses are §2's and the trust items of
[Architecture.md](Architecture.md) §4.

| Claim | Premises | Witness |
|---|---|---|
| `Chorus.termination` — every correct validator finalizes the slot | §2.1, §2.3, §2.4; `FJustice` §3.1, `MvbaAdmissible` §3.2; `ValidBridge` §5.1; `AllParticipate` §6.1, C1 §6.2 | `Chorus.termination_premises_satisfiable` |
| `Chorus.timed_termination_atMvba`, `…_tight_atMvba` — every correct validator finalizes by `max(t, GST) + 5Δ + ℓ_MVBA + 9δ` (tight: `4Δ + ℓ_MVBA + 9δ`) | §2.1, §2.3–§2.8 (§2.2 is a theorem of the family, `Chorus.hqeFin`); `TimedJustice` §4.1, `PhasePunctual` §4.2, `MvbaOwnTiming` §4.3; `ValidBridge` §5.1; `AllParticipateBy t` §6.1, C1 §6.2, C2 §6.3, `SyncParticipationWithin Δ` §6.4 | `Chorus.timedTermination_premises_satisfiable` |
| `Chorus.timed_termination`, `…_tight` — the same, for any MVBA contract `T` | as above, with `TimedMvbaAdmissible T` §4.3 in place of `MvbaOwnTiming`, and `0 ≤ ℓ_MVBA` §2.9 in place of the MVBA instance's §2.2 and §2.5–§2.7 | through the row above (at the system's MVBA, `0 ≤ ℓ_MVBA` is a theorem) |
| `Chorus.totality` — once one correct validator finalizes at `c`, all do by `max(c, GST) + max(Δ, d) + 2δ` | §2.1 (finitely many validators), §2.8; `TimedJustice` §4.1; C1 §6.2, `SyncParticipationWithin d` and `SyncDecliningWithin d` §6.4 | `Chorus.totality_premises_satisfiable`; `Chorus.totality_premises_satisfiable_declined`, with a finalizer that has only declined |
| `Chorus.empty_termination` — if every correct validator declines the slot and none participates before it has finalized, every correct validator finalizes the empty vector | §2.1, §2.4; `FJustice` §3.1; `AllDecline`, `NoParticipationBeforeFinalizing` §6.6, C1 §6.2 | `Chorus.empty_termination_premises_satisfiable` |
| `Chorus.timed_finalization_atMvba` — if every correct validator participates or has declined by `t`, every correct validator finalizes by `max(t, GST) + Λ`, `Λ = 8Δ + ℓ_MVBA + 13δ` ([FixedSchedule.md](FixedSchedule.md) §4.3) | those of `Chorus.timed_termination_atMvba`, with `AllParticipateOrDeclineBy t` §6.7 in place of `AllParticipateBy t` | `Chorus.timedFinalization_premises_satisfiable` |
| `Chorus.timed_finalization` — the same, for any MVBA contract `T` | those of `Chorus.timed_termination`, with the same replacement | through the row above |
| `Chorus.timed_empty_termination` — if every correct validator has declined by `t` and none participates up to `X = max(t, GST) + 2Δ + 4δ`, every correct validator finalizes the empty vector by `X` | §2.1, §2.8; `TimedJustice` §4.1; `AllDeclineBy t`, `NoneParticipatesUntil X` §6.7, C1 §6.2 | `Chorus.timedFinalization_premises_satisfiable` |
| `Chorus.chorusTemporal`, `Chorus.chorusWithTotality`, `Chorus.slotConsensusFull` — Chorus ⊨ the full `SlotConsensus` contract | the rows above (`Admissible` names their run premises), and the non-empty proposer set §2.10 | `Chorus.admissible_exists` (every initial state) |
| `Mvba.termination` — every correct validator decides | §2.1, §2.2, §2.3, §2.4; `Mvba.FJustice` §3.3, (A-viewsync) §3.4, (F-avail) §3.5; `AllPropose`, `NoEarlyAbandon`, (F-relay) §6.5 | `Mvba.termination_premises_satisfiable` |
| `Mvba.bounded_termination`, `Mvba.timed_termination` — every correct validator decides by `max(t, GST) + ℓ_MVBA` | §2.1–§2.7; `Mvba.Sync` §4.4–§4.7; the timed caller conditions §6.5 | `Mvba.timedTermination_premises_satisfiable` |
| `Mvba.mvbaTemporal`, `Mvba.mvbaFull` — Mvba ⊨ the full `MVBA` contract | the row above (`Admissible` is `Mvba.Sync`) | `Mvba.admissible_exists` (every initial state) |
| `FixedSchedule.boundedness` — an opened, uncompleted slot of a correct validator has fewer than `B` opened slots above it, at every reachable state of the gate | `GateWidth` §10.2 | `FixedSchedule.Witness.premises_satisfiable` |
| `FixedSchedule.totality` — once a correct validator opens slot `s` at `c`, every correct validator opens it by `max(c, GST) + d` | an ordered time, `GateWidth`, `1 ≤ B`, `0 ≤ d` §10.2; `Sync` §10.3; (R-tot) §10.4 | `FixedSchedule.Witness.premises_satisfiable` |
| `FixedSchedule.completion` — every correct validator has opened and completed every slot `s` by `T_s + Λ` | Totality's, and `0 ≤ Δ + Λ`, `StartsMonotone`, `GenesisBeforeStart` §10.2; (R-fin) §10.4 | `FixedSchedule.Witness.premises_satisfiable` |
| `FixedSchedule.recovery` — every slot starting at least `Λ` after GST is opened by every correct validator at its starting time | Totality's, and `StartTimes` with `0 ≤ τ`, `GenesisBeforeStart`, the parameter assumption §10.2; (R-fin) §10.4 | `FixedSchedule.Witness.premises_satisfiable` |
| `FixedSchedule.gateTemporal`, `FixedSchedule.gateWithTotality`, `FixedSchedule.gateFull` — the gate ⊨ the full `Orchestrator` contract | the four rows above (`Admissible` is `Sync`), with `StartsUnbounded` and finitely many validators for the runs' existence (§10.6) | `FixedSchedule.admissible_exists` (every initial state) |
| `Cadence.system_positional_log_safety`, `Cadence.system_log_gapless` — two correct validators never disagree on a log position, and no correct log has a gap, in the composed system at the gate | the quorum classes of §2.1; the three modules' configurations, with the models' assumptions of §2.4; that the gate and Chorus agree on who is Byzantine (`hbyz`, [CompositionContracts.md](CompositionContracts.md) §7) | — (safety claims: they hold in every reachable state) |
| `Cadence.system_positional_block_safety`, `Cadence.system_run_positional_log_safety`, `Cadence.system_run_positional_block_safety` — two correct validators' block lists agree position by position; logs and block lists agree across two times of one run, as Definition 1 (`def:safety`) states it ([FixedSchedule.md](FixedSchedule.md) §2.7) | those of the row above; the block forms and the run forms add none | — (safety claims: they hold in every reachable state, and in every run) |
| `Composed.corollary4` (with `Composed.corollary4_finalization`, `…_bounded_termination`, `…_totality`, `…_termination`), `Composed.boundedConcurrency`, `Composed.liveness`, `Composed.recovery`, `Composed.censorship` — Corollary 4, Lemma 5 at `B`, Liveness by `T_s + Λ`, `Λ`-Recovery and censorship resistance with `c = Λ`, for the composed system at the gate | §0, with every caller condition discharged (§0.4) | `Composed.Witness.corollary4_premises_satisfiable` and its siblings (§0.5) |
| `Composed.block_censorship` — from `GST + Λ`, every slot with a correct proposer is a block in every correct log by `T_s + Λ` | those of `Composed.censorship` (§0); it adds none | `Composed.Witness.censorship_premises_satisfiable` |
| `Cadence.Batching.batching` — a receiver holds a per-slot message carried alone or in a range no earlier than it is sent and within `Δ` of the later of that time and GST | `Batching.Encodes` §11.1, `Batching.Network.causal` §11.2, `Batching.Network.timely` §11.3 | `Cadence.Batching.premises_satisfiable` |
| `Composed.decline_window`, `Composed.decline_votes_delivered` — in a composed run, a correct validator's decline of `s` is recorded at a time in `[D_s, max(GST, D_s)]`, and a receiver holds its decline vote by `max(GST, D_s) + Δ` | `SysSync` §0.3; for the votes also §11.1–§11.3 | not exercised by the composed witness, which has no decline (§11) |

"Finitely many validators" in the Chorus rows is `Fin n`; the timed claims
need it through the totality step, and `Chorus.totality` takes it as
`Fintype node` at any quorum system.

## 2. The setting: hypotheses on the instance

Hypotheses about the validators, the quorum system, the views, time and the
schedule. They constrain the *instance*, not the run, so every run of the
instance shares them. All of them are obvious; the witnesses meet them
with four validators, one Byzantine, views and clock `ℕ`, and `Δ = 1`.

### 2.1 Validators and faults

`n = 3f + 1` validators, `Fin n`, at most `f` of them Byzantine
(`byzNodeSetFin n f`, the Chorus claims); for the MVBA, any quorum system
satisfying `ByzNodeSet`'s axioms over finitely many validators
(`Fintype node`).

* **Role:** the fault threshold: any two supermajorities share a correct
  validator, and the correct validators are a supermajority.
* **Plausible:** the standard Byzantine setting; a deployment fixes `n`
  and tolerates `f` faults.
* **Satisfiable:** obvious; `ByzNodeSet`'s axioms are proven for every
  `n ≥ 3f + 1` and every Byzantine set of size at most `f`
  (`byzNodeSetFinGen`, [ByzQuorum.lean](../Cadence/ByzQuorum.lean)).
* **Used in:** Chorus: `honest_supermajority` (`saturation_fin`,
  `mvba_evidence_of_saturation`) and the counting class (the FallbackQC's
  correct signer, `eventually_fbcommit_sig`); timed: `honest_quorum_fin`
  (`within_all_saturated`). MVBA: finiteness gives the quorum enumeration
  (`ByzNodeSetEnum.ofFintype`) both termination proofs assemble
  certificates with, and the common deadline of `Mvba.aViewSync_of_sync`.
* **Paper:** Section 2 (`subsection:mcp-overview`): "`n = 3f + 1`
  validators, of which up to `f > 0` may be faulty".

### 2.2 A correct supermajority: `ByzNodeSetHonestQuorum`

* **Role:** some supermajority consists of correct validators only.
* **Plausible:** at most `f` of `3f + 1` are Byzantine, so the other
  `2f + 1` are such a set.
* **Satisfiable:** obvious; proven for every `n ≥ 3f + 1`
  ([ByzQuorum.lean](../Cadence/ByzQuorum.lean)), and at the Chorus family
  it is a theorem (`Chorus.hqeFin`), so the Chorus claims do not take it.
* **Used in:** `Mvba.termination` (`eventually_tc_below_good`,
  `terminates_of_settled_honest_view`), `Mvba.bounded_termination`
  (`within_tc`, `exists_good_view`).
* **Paper:** a consequence of §2.1; modelling choice to state it apart
  ([Architecture.md](Architecture.md) §4 item 3: the intersection axioms
  do not give it).

### 2.3 Views: `ViewOrderEnum`

* **Role:** every view has a next one, and finitely many lie below each.
* **Plausible:** views are a counter.
* **Satisfiable:** obvious; `ℕ` (`natViewOrderEnum`).
* **Used in:** the MVBA's view change: `eventually_tc_below_good` (an
  induction over the views below the good one), `Mvba.bounded_termination`
  (`ℓ_MVBA` counts `|below v_L|` views); Chorus reaches it only through
  `Mvba.termination` (`all_decided_of_all_input`).
* **Paper:** modelling choice; a view with nothing directly above it is a
  view no validator can leave ([Architecture.md](Architecture.md) §4
  item 3).

### 2.4 The models' assumptions

`Chorus.lean`'s `mvba_init` (the MVBA starts in an initial state),
`mval_pos_functional` and `mval_pos_neg_excl` (theorems at the system's
configuration, `chorusTheory_assumptions`); `Mvba.lean`'s
`leader_functional` (one leader per view). The system's configurations
fix the rest: `Cadence.chorusTheory`, and `Cadence.mvbaTheory`, whose
entry vector of a meta-block is its own entries (`ent :=
MetaBlock.entries`); the validity predicate and the leader schedule stay
arbitrary.

* **Role:** the configuration the claims are about: an MVBA that has not
  started, and a leader schedule.
* **Plausible:** a slot's MVBA instance starts fresh; a leader schedule
  is a function, and round-robin reaches every validator.
* **Satisfiable:** obvious; the witnesses use the MVBA's initial state and
  validator 0 as every view's leader.
* **Used in:** `abandoned_of_mvba_abandoned` and `eventually_mvba_complete`
  (`mvba_init`: the MVBA's records start empty and its reachability holds),
  `certified_certifiedVector` (`ent`), and the MVBA's safety invariants
  (`leader_functional`: one `Pre-Prepare` per view's leader). The MVBA
  model asks nothing more of the leader schedule; a correct leader is a
  liveness premise, `LeaderRotation` (§2.5).
* **Paper:** Supplement, Section 1.2 (`subsec:mvba-protocol`) (the leader
  schedule); `ent` is the paper's `entries(B)`. These are Veil model
  `assumption`s: their comments are in [Chorus.lean](../Cadence/Chorus.lean)
  and [Mvba.lean](../Cadence/Mvba.lean) and do not carry this page's role
  line, since a comment edit in a model file rebuilds its proof family.

### 2.5 A correct leader in every `k` views: `LeaderRotation`, (A-leader-rotation-k)

* **Role:** among any `k` consecutive views one has a correct leader.
* **Plausible:** round-robin over `n = 3f + 1` validators gives
  `k = f + 1`.
* **Satisfiable:** obvious; the witnesses take `k = 1`.
* **Used in:** `Mvba.bounded_termination` (`exists_good_view`: the good
  view is reached after fewer than `k` burnt views) and
  `Mvba.aViewSync_of_sync`; `Chorus.admissible_exists` takes the good view
  from it (`goodView_of_rotation`).
* **Paper:** Supplement, Section 1.2 (`subsec:mvba-protocol`): "every
  `f+1` consecutive views contain a correct leader".

### 2.6 Time

A cancellative, Archimedean, linearly ordered additive monoid.

* **Role:** clock readings can be added, compared and cancelled, and no
  time is beyond every multiple of a delay.
* **Plausible:** real time, or `ℕ` ticks.
* **Satisfiable:** obvious; `ℕ`.
* **Used in:** cancellation by `Mvba.bounded_termination`'s deadline
  arithmetic ([Bounds.md](Bounds.md) §6.2.8); the Archimedean property by
  `Mvba.admissible_exists` (a run's clock must be unbounded, the
  contract's non-Zeno field) and so by the two contract instances.
* **Paper:** Section 2 (`subsection:mcp-overview`) (synchronized clocks,
  a global notion of time); the algebra is a modelling choice
  ([Bounds.md](Bounds.md) §6.2.2).

### 2.7 The MVBA's schedule: `Mvba.Schedule`

`Δ` (network bound after GST), `δ` (local step), `ρ` (retransmission
interval), `Δ_sync` (availability), the view timeout `τ`, with `0 < Δ`,
the rest non-negative, (S-cap) `τ v ≤ τ_max`, and (S-ramp) from some view
`v_L` on every timeout exceeds the chain's latency `L_cert`.

* **Role:** the constants the bound is stated in, and a view timeout long
  enough for a view to decide.
* **Plausible:** the supplement's fixed timeout `T` is the case `τ`
  constant, `v_L` the first view; capped backoff also qualifies.
* **Satisfiable:** obvious; `Schedule.fixedNat`, the paper's fixed
  timeout.
* **Used in:** (S-ramp) by `good_view_decides` (the good view's budget
  covers its chain); (S-cap) by `synced_succ` (a burnt view costs at most
  `burn`); the non-negativity fields by `mvbaSchedule_ℓ_nonneg`, `Δ_pos`
  and `δ_nonneg` by `Chorus.totality` and every timeline milestone, and
  `ρ_nonneg` by `relayedWhileActive_of_timedJustice`.
* **Paper:** Supplement, Section 1.2 (`subsec:mvba-protocol`), "Views,
  leaders, and timing parameters" (the fixed `T`); why a cap is needed is
  [Bounds.md](Bounds.md) §6.2.3, Finding 1.

### 2.8 The Chorus schedule: `Chorus.Schedule`

The MVBA's schedule, the slot's deadline `D`, and three inequalities.

* **`δ_le_Δ`** — *Role:* a local step is no slower than a network hop.
  *Plausible:* true at the paper's `δ = 0`, and for any implementation
  whose computation is faster than its network. *Used in:* every `Δ`-row
  milestone (`within_received`, `within_fb_sig`,
  `within_complete_fast_metablock`, `within_input_of_fbcert`,
  `within_entry_recorded`, `within_finalized_late`), and the handoff's
  second hop in `relayedWhileActive_of_timedJustice`. *Paper:* modelling
  choice, F10 ([Bounds.md](Bounds.md) §6.4.2).
* **`δ_le_ρ`** — *Role:* a local step is no slower than the MVBA's
  retransmission period. A correct decider broadcasts its commit
  certificate in a local step after deciding (`send_mvba_cert`), and the
  receiver's handoff is a `Δ`-row on that send, so the certificate is
  taken `δ + Δ` after the decision, inside the `Δ + ρ` the MVBA's (Δ-relay)
  allows (§4.7). *Plausible:* the first send of a decided certificate
  comes no later than the supplement's re-send period `ρ`; true at the
  paper's `δ = 0`, where the decision handler broadcasts at once. *Used
  in:* `relayedWhileActive_of_timedJustice`, which derives (Δ-relay).
  *Paper:* modelling choice, over Supplement, Lemma 13
  (`lem:decision-propagation`) (the certificate served again every `ρ`).
* **`Δ_le_Δsync`** — *Role:* the MVBA's availability window covers one
  Chorus network hop. *Plausible:* the chunks the MVBA waits for are sent
  one hop earlier, by the FallbackQC's correct signer; true whenever the
  layers share `Δ`. *Used in:* `availWithin_of_timedJustice`, which
  derives the MVBA's (Δ-avail). *Paper:* modelling choice, F15
  ([Bounds.md](Bounds.md) §6.4.2), over Algorithm 5, line 12
  (`line:fb-redisseminate`) and the supplement's
  availability-synchronization assumption.
* **`D`** — the deadline, any value; its relation to the participation
  times is C2 (§6.3). *Used in:* `deadline_le_of_start` and the window
  arithmetic.
* **Satisfiable:** obvious; the witness takes `Δ = 1`, `δ = 0`, `D = 1`,
  `Δ_sync = 1`, so `δ ≤ ρ` for every `ρ` (`Chorus.Witness.schC`).

### 2.9 `0 ≤ ℓ_MVBA` (the generic timed claims only)

* **Role:** the MVBA contract's latency is not negative.
* **Plausible:** it is a latency.
* **Satisfiable:** obvious; at the system's MVBA it is a theorem
  (`mvbaSchedule_ℓ_nonneg`), so the `…_atMvba` forms do not take it.
* **Used in:** `within_finalized_late` (the MVBA's decision deadline comes
  after the proposals').
* **Paper:** modelling choice: an abstract contract's `ℓ` is any element
  of `time`.

### 2.10 The slot has a proposer (the contract instance only)

`∃ J, is_proposer J = true`, a hypothesis of `Chorus.chorusTemporal`,
`Chorus.chorusWithTotality` and `Chorus.slotConsensusFull`.

* **Role:** some validator is the slot's proposer; nobody has to propose.
* **Plausible:** a slot exists to carry proposals.
* **Satisfiable:** obvious; the witness has one proposer, validator 0.
* **Used in:** `Chorus.admissible_exists` only (`not_certified_of_idle`):
  with a proposer, nothing is certified before anybody signs, so
  `ValidBridge` holds with nothing to say in the idle run. With none, the
  empty meta-block would be certified everywhere.
* **Paper:** Appendix A.1 (`subsection:mcp-preliminaries`) allows an empty
  proposer set; finding P14 ([PaperAlignment.md](PaperAlignment.md) §6).

## 3. Scheduling: the untimed premises

The untimed claims say *given enough time, it terminates*. Their
scheduling premises are weak fairness: an action that stays enabled
eventually fires. Weak fairness over plain enabledness is the same premise
as weak fairness over state-changing steps here, because every fair action
fires once (`Chorus.justice_enabledMove`, `Mvba.enabledMove_of_enabled`).
Nothing is asked of a Byzantine validator's actions (F-byz).

### 3.1 `FJustice`, (F-justice) for Chorus

* **Role:** a correct validator's enabled step happens, for messages
  from correct senders.
* **Plausible:** messages between correct validators are delivered
  eventually, and a correct validator processes what it has received.
  Nothing is owed on a Byzantine validator's message, which may reach
  only some validators. The four inputs (`participate`, `abandon`,
  `propose`, `decline`) are the caller's and carry no fairness.
* **Satisfiable:** obvious alone (a fair action disables itself when it
  fires); jointly with the families over every value,
  `Chorus.termination_premises_satisfiable`.
* **Used in:** every `eventually_*` step of `Chorus.termination`
  (`eventually_voted`, `eventually_received`, `eventually_saturated`,
  `eventually_mvba_complete`,
  `eventually_fbcommit_sig`, `eventually_committed_of_assignable`, …); the
  proposal family by `eventually_input`; the handoff family by
  `fRelay_of_fJustice`; the availability family by `fAvail_of_fJustice`.
* **Paper:** the untimed shadow of Lemma 11 (`lemma:chorus-termination`)'s
  setting, "every message between correct validators is delivered within
  `Δ`"; weak fairness is a modelling choice ([Liveness.md](Liveness.md)
  §2).

### 3.2 `MvbaAdmissible`

* **Role:** the MVBA's steps inside a Chorus run are scheduled as the
  MVBA's own termination theorem asks (§3.3 and §3.4 on the projection).
* **Plausible:** it is the MVBA's own scheduling premise, read on the
  MVBA's share of the run; the MVBA's caller premises are derived (§8).
* **Satisfiable:** `Chorus.termination_premises_satisfiable`.
* **Used in:** `all_decided_of_all_input`, which hands the projection to
  `Mvba.termination`.
* **Paper:** modelling choice: the composition of the two layers
  ([Liveness.md](Liveness.md) §2).

### 3.3 `Mvba.FJustice`, (F-justice) for the MVBA

* **Role:** a correct validator's enabled MVBA step happens, for a correct
  leader's proposal, correct quorums' votes, and a timeout certificate a
  correct validator sent (formed, or forwarded when it entered the view
  above).
* **Plausible:** as §3.1, for the MVBA's messages.
* **Satisfiable:** obvious alone; `Mvba.termination_premises_satisfiable`.
* **Used in:** every link of `Mvba.termination`'s decision chain
  (`eventually_preprepare_of_settled_leader`, `eventually_accepted_of_settled`,
  `eventually_msg_commit_of_prepare_quorum`, `eventually_tc_of_timed_out_quorum`,
  …).
* **Paper:** the untimed shadow of Supplement, Section 1.3
  (`subsec:mvba-correctness`)'s network; weak fairness is a modelling
  choice ([MvbaPlan.md](MvbaPlan.md) §3.1–§3.2).

### 3.4 `AViewSync`, (A-viewsync)

* **Role:** the view timer, as ordering constraints: timers below some
  correct-led view do fire, and that view's timer waits for a correct
  validator's decision.
* **Plausible:** it is what a timeout above the chain's latency gives
  after GST; the timed premises imply it (`Mvba.aViewSync_of_sync`).
* **Satisfiable:** a corollary of the timed premises, so it inherits their
  witness; `Mvba.termination_premises_satisfiable` checks it directly.
* **Used in:** "not too late" by `eventually_tc_below_good`; "not too
  early" by `terminates_of_good_view`.
* **Paper:** the untimed form of Supplement, Section 1.2
  (`subsec:mvba-protocol`)'s fixed timeout and Supplement, Theorem 2
  (`thm:termination`)'s good view; modelling choice for the untimed
  model ([Liveness.md](Liveness.md) §2.1).

### 3.5 `FAvail`, (F-avail)

* **Role:** a correct validator that accepted a value eventually has the
  value's availability shares.
* **Plausible:** the dissemination layer delivers the chunks.
* **Satisfiable:** obvious; `Mvba.termination_premises_satisfiable`.
* **Used in:** `eventually_msg_commit_of_prepare_quorum` (`Commit` waits
  for availability).
* **Paper:** Supplement, Lemma 5 (`lem:avail-progress`) and the
  supplement's availability-synchronization assumption, with the bound
  erased. Inside Cadence it is derived (§8).

## 4. Timing: the timed premises

The timed claims bound the latency. Their premises say that, after GST,
every step a correct validator owes happens within its bound. A window
opens at `max(clk, GST)`, so an obligation pending at GST is due a bound
after GST.

At the system's MVBA, Chorus's timing model is `SyncAtMvba`, three
conjuncts: `TimedJustice` (§4.1), `PhasePunctual` (§4.2) and
`MvbaOwnTiming` (§4.3). The MVBA's two clauses on its caller, (Δ-avail)
and (Δ-relay), are derived from Chorus's rows (§8), so they are not
conjuncts.

### 4.1 `TimedJustice`, (Δδ-justice)

* **Role:** each owed Chorus step happens within its hop's bound: `Δ` for
  a step that receives another validator's message, `δ` for a local one.
  A message is timed at its receiver: the step that consumes it is due `Δ`
  after its correct sender sent it, and there is no separate delivery
  step. A message a validator sent itself is local to it, so reading it is
  a `δ`-row (`rcvHop`): sending a message to oneself costs as much as an
  internal step.
* **Plausible:** after GST the network delivers within `Δ` and a correct
  validator computes within `δ`; the rows are owed only for correct
  senders, as in §3.1.
* **Satisfiable:** each row obvious alone; jointly (one clock, families
  over every value) `Chorus.timedTermination_premises_satisfiable` and
  `Chorus.totality_premises_satisfiable`.
* **Used in:** `Chorus.totality` (`within_assigned`,
  `within_assigned_neg_fast`, `within_finalized`),
  the timeline (`within_voted`, `within_fb_sig`, `within_cast`, the two
  proposal families in `within_input_of_*`), the round
  (`within_recorded`, `within_fbcommit_sig`, `within_finalized_late`), and
  the derivations of the MVBA's caller clauses
  (`relayedWhileActive_of_timedJustice`, `availWithin_of_timedJustice`).
  The fast commit path's rows are used by no termination proof; they stay
  because the premise is "every step within its bound"
  ([Bounds.md](Bounds.md) §6.4.5).
* **Paper:** Lemma 11 (`lemma:chorus-termination`)'s setting, "after time
  `M`, every message between correct validators is delivered within `Δ`",
  and Proposition 4 (`prop:chorus-totality`).

**The rows** ([Chorus/Schedule.lean](../Cadence/Chorus/Schedule.lean):
`Chorus.hop`, `Chorus.gate`, `TimedJustice`; `Chorus.Owed`, `proposeOwed`,
`relayOwed`, `availOwed` in [Chorus/Liveness.lean](../Cadence/Chorus/Liveness.lean)).
`Active i` is `participating i ∧ ¬ abandoned i`. `Gated i` is
`(participating i ∨ declined i) ∧ ¬ abandoned i`, the guard of the steps a
validator that declined the slot takes
([FixedSchedule.md](FixedSchedule.md) §2.2); in a run without declining the
two are the same. The steps are per proposer, so a validator that has only
declined owes the `⊥` entry of one proposer's commit vote or certificate
even while another proposer's entry is positive; it cannot complete a vote
or an outcome that has a positive entry. "The fallback arm" is the
phase at or past `D + Δ`, "the MVBA arm" at `D + 2Δ`. A gate reads only the
acting validator's own state and the phase. Every row is owed only for
messages from correct senders: that is the last column.

| row | bound | gate | owed when |
|---|---|---|---|
| `record_chunk i j m` | `Δ` | none; the rule's own guard `participating i` ([FixedSchedule.md](FixedSchedule.md) §2.3) is part of its enabledness | a correct validator sent `i` the chunk (`msg_chunk k i j m`, `k` correct) |
| `receive_vote_pos i r …`, `receive_vote_neg i r …` | `Δ` | none | the voter `r` is correct |
| `vote i` | `δ` | `Active i`, phase past `D` | always |
| `aggregate_fastqc_* … q` | `Δ` | none | the quorum `q` is correct, or a correct validator that cast its fast commit vote holds the FastQC |
| `commit_sign_pos i …` | `δ` | `Active i` | always |
| `commit_sign_neg i …`, `cast_fast_commit i` | `δ` | `Gated i` | always |
| `broadcast_commitqc_pos c … q` | `Δ` | `Active c` | `q` is correct |
| `broadcast_commitqc_neg c … q` | `Δ` | `Gated c` | `q` is correct |
| `fb_sign_pos i j m q` | `Δ` | `Active i`, the fallback arm | `q` is correct and a correct supermajority has cast its votes |
| `fb_sign_neg i j qv` | `δ`: it reads `i`'s own vote receipts | `Active i`, the fallback arm | `qv` is correct |
| `cast_fallback_vote i` | `δ` | `Active i`, the fallback arm | always |
| `mvba_propose i v _` on `FBCert` (the family `propose`) | `Δ` | `Active i`, the MVBA arm | `FBCert` from a correct supermajority |
| `mvba_propose i v _` on the own fast meta-block (the family `proposeFast`) | `δ` | `Active i`, the MVBA arm | `i`'s own complete fast meta-block |
| `on_mvba_decide_*`, `mvba_terminate` | `δ` | none | always: the guard reads `i`'s own decision |
| `send_mvba_cert i c` | `δ` | `Active i` | always: it fires on the certificate `i`'s own decision output |
| `accept_mvba_commitqc i s c _` (the family `relay`, one per receiver) | `Δ` | none | a correct validator has sent an MVBA commit certificate |
| `cast_fb_commit i v` (`fbCommit`, split at its trigger) | `Δ` | `Active i`, `i`'s own decision of `v` and no other, `i`'s own `local_mvba_complete` | (the gate) |
| `broadcast_fbcommitqc c e q` | `Δ` | `Active c` | `q` is correct |
| `mvba_avail_ready i v` (the family `avail`) | `Δ` | none | `i` holds `v` |
| `commit_assign_{pos,neg}_{fast,fb,mvba} i … c …` | `rcvHop i c`: `δ` when `c = i`, `Δ` otherwise | `Active i`; `Gated i` for `commit_assign_neg_fast` | the certificate's sender `c` is correct |
| `finalize_commit i` | `δ` | `Gated i` | always |

The three phase markers have no row: (P-phase) times them (§4.2). Nor do
the inputs, the MVBA's oracle step and the adversary's actions.

### 4.2 `PhasePunctual`, (P-phase)

* **Role:** the slot's phase timers fire on time: not before their
  landmark (`D`, `D + Δ`, `D + 2Δ`), and by it.
* **Plausible:** validators have synchronized clocks, and a timer is a
  clock comparison.
* **Satisfiable:** obvious; the witness's markers fire at their
  landmarks.
* **Used in:** "by it" by `reached_within`, behind every milestone that
  waits for a phase; "not before" by `phase_pre_of_lt`
  (`within_entry_recorded`).
* **Paper:** the deadline timers of Appendix C.3
  (`subsection:chorus-protocol-overview`); the markers are a modelling
  choice ([Bounds.md](Bounds.md) §6.4.2).

### 4.3 `MvbaOwnTiming` (at the system's MVBA), `TimedMvbaAdmissible T` (generic)

* **Role:** the MVBA's steps inside the run meet the MVBA's own timing
  model: §4.4 and §4.5 on the projection (generic: the contract's
  `T.Admissible`).
* **Plausible:** it is the MVBA's own premise; the MVBA's two clauses on
  its caller (§4.6, §4.7) are derived from Chorus's rows (§8).
* **Satisfiable:** `Chorus.timedTermination_premises_satisfiable`.
* **Used in:** `within_all_decided`, the MVBA tail, through
  `T.termination`.
* **Paper:** modelling choice: the composition of the two layers
  ([Bounds.md](Bounds.md) §6.4.2).

### 4.4 `BoundedJustice`, (Δ-justice)

* **Role:** each owed MVBA step happens within its bound: `δ` local, `Δ`
  for a message sent at or after GST by correct senders and retained (for
  a timeout certificate, the one a correct validator forwarded when it
  entered the view above), `Δ + ρ` for a retransmitted timeout or a
  timeout certificate a correct validator holds.
* **Plausible:** it is the supplement's network clause by clause:
  delivery after GST, retransmission every `ρ`, one-view retention.
* **Satisfiable:** `Mvba.admissible_exists`, and with the rest
  `Mvba.timedTermination_premises_satisfiable`.
* **Used in:** the good view's chain (`good_view_decides`) and the view
  change (`within_tc`, `within_entered_above_of_tc`, `synced_succ`).
* **Paper:** Supplement, Section 1.3 (`subsec:mvba-correctness`)'s
  termination setting and Supplement, Section 10.3
  (`sec:reliable-delivery`) ([Bounds.md](Bounds.md) §6.2.4).

### 4.5 `TimerPunctual`, (T-timer)

* **Role:** a view timer fires exactly when the clock reaches entry plus
  timeout.
* **Plausible:** a timer is a clock comparison.
* **Satisfiable:** as §4.4.
* **Used in:** `synced_succ` and `good_view_decides` (a view lasts its
  budget, no less), `aViewSync_of_decision`.
* **Paper:** the view timer of Supplement, Section 1.2
  (`subsec:mvba-protocol`).

### 4.6 `AvailWithin`, (Δ-avail)

* **Role:** a correct validator holding a value has its availability
  shares within `Δ_sync`.
* **Plausible:** the availability layer's bound after GST.
* **Satisfiable:** as §4.4.
* **Used in:** `good_view_decides` (the `Commit` of the good view's
  chain). Inside Cadence it is derived (§8).
* **Paper:** Supplement, Section 1.2 (`subsec:mvba-protocol`),
  "Availability-synchronization assumption"; Supplement, Lemma 5
  (`lem:avail-progress`).

### 4.7 `Relayed`, (Δ-relay)

* **Role:** while a correct validator that has decided still takes part
  in the MVBA (it has proposed and has not abandoned), the commit
  certificate its decision output reaches every undecided correct
  validator within `Δ + ρ`.
* **Plausible:** the decider's `decide` output causes the composing layer
  to broadcast the certificate, served again every `ρ`; a decider that has
  abandoned the slot serves nothing.
* **Satisfiable:** as §4.4.
* **Used in:** `within_decided_ref` (the last `Δ + ρ` of `ℓ_MVBA`). Inside
  Cadence it is derived (§8).
* **Paper:** Supplement, Lemma 13 (`lem:decision-propagation`), whose
  proof argues in the termination setting, with the learner not abandoned.

### 4.8 `DeadlineInclusive`, (P-incl)

Take an index at which a correct proposer has sent a correct validator its
chunk, the validator participates and the phase is `pre_deadline`, and
whose reference time `max(clk, GST)` is at or before `D − Δ`. Then the
validator records an entry for the proposer.

* **Role:** the paper's "by the deadline" read inclusively: a chunk due
  by the deadline is processed before the deadline handler. A chunk sent
  at `D − Δ` may arrive exactly at `D`, where the deadline marker may also
  fire (F31).
* **Why it names participation and the phase:** a correct validator
  records a proposal only while it participates and the deadline has not
  passed (`record_chunk`, [FixedSchedule.md](FixedSchedule.md) §2.3). The
  premise speaks of such a validator only, so it asks for a step the model
  can take: at an index it speaks of, the validator holds an entry for the
  proposer or `record_chunk` is enabled
  (`Chorus.deadlineInclusive_enabled`). It restricts no input and no
  message. What it adds to (Δδ-justice) is the order of the record and the
  deadline marker when the chunk is due exactly at `D`: where the due time
  is strictly before `D`, the record follows from (Δδ-justice) and
  (P-phase) (`Chorus.within_entry_recorded`).
* **Plausible:** the proof of the paper's Proposition 3 relies on this
  reading, and the paper states no rule for the tie (P19); an
  implementation processes its inbox before the timer that closes it at
  the same instant.
* **Satisfiable:** `Chorus.Witness.deadlineInclusive`: the Chorus witness
  of §1 meets it, at any schedule. Its correct validators participate
  before the proposer sends its chunks.
* **Used in:** `Chorus.within_proposal_recorded_incl`, hence censorship
  resistance (§0). No other claim takes it: it is not part of
  `SyncAtMvba`. The lemma takes the participation as a premise of its own:
  at an index by `X`, with `max(X, GST) + Δ ≤ D`, the proposer has signed,
  the validator participates and the phase is `pre_deadline`. In the
  composed system the composition supplies it (§0).
* **Paper:** Proposition 3 (`prop:honest-positive-entry`), "by the
  deadline"; the tie is P19 ([PaperAlignment.md](PaperAlignment.md) §6).
  The paper's proposition holds for every way of calling `participate()`,
  because its chunk ingestion needs no participation; the participation
  in this premise is the fixed schedule's
  ([FixedSchedule.md](FixedSchedule.md) §2.3).

## 5. The seam between Chorus and the MVBA

### 5.1 `ValidBridge`

* **Role:** the MVBA's validity check is Chorus's certificate check: a
  certified meta-block is `Valid`, and one a correct validator decided or
  accepted is certified.
* **Plausible:** certificates cannot be forged and are publicly
  verifiable, so validity *is* carrying genuine certificates. Within one
  slot it is the cryptographic seam, not a scheduling assumption.
* **Across slots it carries more.** The model's meta-block and its
  validity carry no slot (`MetaBlock` has no slot field, and the system's
  MVBA theory has one `valid` for every slot), while each slot's Chorus
  has its own network. So at the composed system, where every slot's part
  is asked for the bridge (§0.3), the premise carries the paper's
  **binding of validity to the instance's slot** as well as
  unforgeability: a meta-block whose certificates are genuine in slot `y`
  is `Valid`, and the premise says that no correct validator of slot `x`
  accepts or decides it unless it is certified in `x` too.
  * *What it excludes:* runs in which a correct validator accepts or
    decides a meta-block that is not certified in its own slot.
  * *What it does not exclude:* a Byzantine MVBA leader proposing such a
    meta-block. Acceptance is owed only of a correct leader's proposal
    (`Mvba.Owed`, §3.3; `Mvba.Delivers` in (Δ-justice), §4.4), so a run in which correct
    validators ignore the proposal and the view times out meets the
    premise, and the leader rotation bounds the views so lost.
  * *The safety theorems do not take it:* agreement is an invariant of
    every slot's copy at every MVBA theory, and the decision handlers
    re-check each entry's certificate against the slot's own network.
  * *Why the paper's protocol meets it:* a correct validator accepts a
    proposal "only if … x is a valid metablock for the instance's slot,
    i.e., x.slot = slot and x.is_valid()" (Supplement, Section 1.2
    (`subsec:mvba-protocol`)); the metablock has a slot field, and each
    certified entry is verified against the instance's slot and its
    proposer (Supplement, Section 1.1 (`subsec:mvba-datatypes`)); every
    signature binds its tag and the slot, so it counts only toward
    certificates of its own slot (Supplement, Remark 1
    (`rem:signature-separation`)); and every message and signed object of
    Chorus carries its slot, handled only by that slot's instance
    (Appendix C.3 (`subsection:chorus-protocol-overview`)).
  * *For an implementation:* the premise holds only if certificates are
    bound to their slot, with the slot in the signed bytes and checked by
    the verifier. An implementation that verified certificates without
    their slot would admit runs in which a replayed meta-block is
    decided; those runs violate the premise, and the timed claims say
    nothing about them.

  A slot-aware validity in the model, one MVBA theory per slot, would
  shrink the premise back to unforgeability within one slot; it is planned
  ([TODO.md](TODO.md)).
* **Satisfiable:** not obvious (it relates two sub-states);
  `Chorus.termination_premises_satisfiable` and
  `Chorus.timedTermination_premises_satisfiable`, with `valid := (· = v⋆)`
  ([Bounds.md](Bounds.md) §6.4.5).
* **Used in:** soundness by `eventually_committed_of_mvba_arm` and
  `within_finalized_late` (a correct validator can propose); completeness
  by `eventually_mvba_complete`, `within_recorded` (the decision handlers'
  check) and `eventually_fbcommit_sig` (a FallbackQC entry has a correct
  signer); the held-value clause by `fAvail_of_fJustice` and
  `availWithin_of_timedJustice`.
* **Paper:** Module 3 (`mod:mvba`)'s external validity, with `Valid` read
  as certificate verification; modelling choice for the composition
  ([CompositionContracts.md](CompositionContracts.md) §7 item 1). The
  accepted-value clause reads the MVBA's internal state: P12
  ([PaperAlignment.md](PaperAlignment.md) §6).

## 6. The caller's conditions

The module's caller controls these, not the scheduler. They are the
contract's own antecedents, and within Cadence the composition meets them.
All of them hold together in a run where everyone participates at `D − Δ`
and abandons only after finalizing, the Conductor's steady state.
C1 and C2 also appear, unnamed, as antecedents of the contract fields in
[Interfaces.lean](../Cadence/Interfaces.lean); their comments there do not
carry this page's role line, since Chorus.lean imports that file and a
comment edit would rebuild the Chorus family.

### 6.1 `AllParticipate`, `AllParticipateBy t`

* **Role:** every correct validator invokes `participate()` (by `t`).
* **Plausible:** the glue participates when it opens the slot.
* **Satisfiable:** obvious; the two termination witnesses.
* **Used in:** `eventually_committed_of_finalized`,
  `activeFrom_of_never_finalized`; timed, `exists_start`.
* **Paper:** Algorithm 1, line 17 (`line:participate`); Module 1
  (`mod:slotconsensus`)'s Termination.

### 6.2 `NoAbandonBeforeFinalizing`, C1

* **Role:** no correct validator invokes `abandon()` before it has
  finalized.
* **Plausible:** the glue abandons a slot only once it has finalized it.
  Without it the claim is false: finalizing is a gated rule.
* **Satisfiable:** obvious; all three Chorus witnesses.
* **Used in:** `activeFrom_of_never_finalized`,
  `eventually_committed_of_assignable`, totality's `within_assigned` and
  `within_finalized`, `activeUntil_of_not_finalized`, and
  `within_finalized_late`'s MVBA tail.
* **Paper:** Algorithm 1, line 23 (`line:abandon`); Module 1 does not
  state it, P13 ([PaperAlignment.md](PaperAlignment.md) §6).
* **Composition:** its state form is the glue's invariant
  `[abandoned_after_finalize]`, over the instance's own record of the
  input ([Cadence.lean](../Cadence/Cadence.lean)); the run form follows in
  the composed run (§0).

### 6.3 `NoEarlyStart`, C2

* **Role:** no correct validator participates before `D − Δ`.
* **Plausible:** the Conductor opens a slot at its start time.
* **Satisfiable:** obvious; `Chorus.timedTermination_premises_satisfiable`.
* **Used in:** `deadline_le_of_start` (`D ≤ t + Δ`, in
  `within_finalized_late`).
* **Paper:** Lemma 12 (`lemma:conductor-integrity`); Module 1 does not
  state it, P13.
* **Composition:** the glue's invariant `[participating_opened]` (a
  correct validator participates only in an opened slot) with the
  orchestrator's `integrity_timing` is its state form; the deadline tie
  `D = start_time + Δ` and the run form come with the composed run
  (§0).

### 6.4 `SyncParticipationWithin d`

* **Role:** once one correct validator participates at `c`, all do by
  `max(c, GST) + d`; the contract's case is `d = Δ`.
* **Plausible:** the Conductor opens a slot at every correct validator
  within `Δ` of the first after GST.
* **Satisfiable:** obvious; `Chorus.totality_premises_satisfiable` and
  `Chorus.timedTermination_premises_satisfiable`.
* **Used in:** `Chorus.totality`, where the finalizer participates (its
  peers participate in time); the timed claims through
  `Chorus.totality_from`, on the early-finalization branch.
* **Paper:** Definition 5 (`def:delta-synchronized-participation`),
  supplied by Lemma 15 (`lemma:conductor-totality`).

**`SyncDecliningWithin d`** is the same condition for the fixed schedule's
`decline()` ([FixedSchedule.md](FixedSchedule.md) §2.2, §4.3).

* **Role:** once one correct validator has declined the slot at `c`, every
  correct validator participates or has declined by `max(c, GST) + d`; the
  contract's case is `d = Δ` (`SlotConsensusWithTotality.SyncDeclining`).
* **Plausible:** the caller declines a slot on a clock condition, which
  holds at every correct validator within `Δ` of the first after GST.
  Within Cadence no correct validator declines, so there is nothing to
  synchronize.
* **Satisfiable:** `Chorus.totality_premises_satisfiable_declined`
  ([Chorus/FinalizationWitness.lean](../Cadence/Chorus/FinalizationWitness.lean)):
  every correct validator declines at the deadline, so the premise holds
  with something to synchronize, and a correct validator finalizes having
  only declined, the branch below. In
  `Chorus.totality_premises_satisfiable` nobody declines. A slot that every
  validator declines also runs to finalization in the monitor's fixture
  ([Monitor.md](Monitor.md)).
* **Used in:** `Chorus.totality`, where the finalizer has declined and
  does not participate: it finalized `⊥` for every proposer, and each peer
  participates or has declined in time to take that result
  (`Chorus.totality_from`, `within_assigned_neg_fast`). The timed
  termination claims do not take it: their `AllParticipateBy t` covers the
  branch.
* **Paper:** no counterpart; the paper's protocol has no `decline()`.

### 6.5 The MVBA's caller: `AllPropose`, `NoEarlyAbandon`, `FRelay` (F-relay)

Untimed: every correct validator invokes `propose`; none is abandoned
before deciding; the certificate a correct validator's decision output is
handed on to whoever can take it. Timed (the fields of `MVBATemporal.termination`):
every correct validator proposes by `t`, proposes a `Valid` value, and is
not abandoned before `max(t, GST) + ℓ_MVBA`.

* **Role:** the MVBA is started everywhere, left running until it
  decides, and its decisions are passed on.
* **Plausible:** Chorus proposes on its fallback trigger, abandons only
  after finalizing, and broadcasts the certificate a decision outputs.
* **Satisfiable:** obvious alone; with the scheduling premises,
  `Mvba.termination_premises_satisfiable` and
  `Mvba.timedTermination_premises_satisfiable` (the model halts a
  validator after it decides, [Bounds.md](Bounds.md) §6.3.2).
* **Used in:** `AllPropose` by `eventually_tc_below_good` and
  `eventually_entered_good` (timed: `exists_good_view`); `NoEarlyAbandon`
  by `settledIn_of_no_decision` and `eventually_decided_of_decision`;
  (F-relay) by `eventually_decided_of_decision`. The timed `Valid`
  antecedent is the paper's caller condition; not used by this instance's
  proof (§7).
* **Paper:** Supplement, Theorem 2 (`thm:termination`): "once every
  correct validator has invoked propose", "if no correct validator is
  externally abandoned before deciding"; Supplement, Lemma 13
  (`lem:decision-propagation`) for the handoff. Inside Cadence all of them
  are derived (§8).

### 6.6 `AllDecline`, `NoParticipationBeforeFinalizing`

The caller's two conditions of Empty termination
([FixedSchedule.md](FixedSchedule.md) §2.2), which take the place of
`AllParticipate` in `Chorus.empty_termination`
([Chorus/EmptyTermination.lean](../Cadence/Chorus/EmptyTermination.lean)).
They are the antecedents of the contract field
`SlotConsensusTemporal.empty_termination`. The claim's other two premises
are `FJustice` (§3.1), of which the proof uses the per-label clause, and C1
(§6.2).

* **Role:** every correct validator invokes `decline()` (`AllDecline`),
  and none invokes `participate()` before it has finalized
  (`NoParticipationBeforeFinalizing`): the slot is one that no correct
  validator opens before the slot is finalized at it.
* **Plausible:** on a fixed schedule a validator that has not opened a
  slot declines it when the slot's deadline passes, by its own clock
  ([FixedSchedule.md](FixedSchedule.md) §2.5), so every correct validator
  declines a slot that none of them has opened by then. A validator that
  has declined a slot opens it only once the slot is finalized at it, and
  participates in it at that step
  ([FixedSchedule.md](FixedSchedule.md) §2.5), so none participates
  before it has finalized.
* **Satisfiable:** `Chorus.empty_termination_premises_satisfiable`
  ([Chorus/EmptyWitness.lean](../Cadence/Chorus/EmptyWitness.lean)): four
  validators, one Byzantine, one proposer; the three correct validators
  decline after the deadline and finalize the proposer's `⊥` entry on the
  fast path, nobody participates, and nobody abandons.
* **Used in:** `AllDecline` by `eventually_neg_certs` (the votes of the
  correct supermajority, `[declined_vote_neg]`) and by
  `eventually_committed_of_neg_certs` (a declined validator takes part).
  `NoParticipationBeforeFinalizing` by `finalizes_empty_of_declined`: a
  validator that has not finalized has not participated, so it is not on
  the fallback path and has signed, broadcast and committed no positive
  entry, and a validator that has finalized did so while not
  participating (`first_committed_not_participating`), with `⊥` for every
  proposer.
* **Paper:** no counterpart; the paper's protocol has no `decline()`.

### 6.7 `AllParticipateOrDeclineBy t`, `AllDeclineBy t`, `NoneParticipatesUntil x`

The caller's conditions of the fixed schedule's timed claims
([FixedSchedule.md](FixedSchedule.md) §4.3), stated in
[Chorus/Schedule.lean](../Cadence/Chorus/Schedule.lean) and used in
[Chorus/Finalization.lean](../Cadence/Chorus/Finalization.lean).

`AllParticipateOrDeclineBy t` is the one condition that Λ-finalization
(`Chorus.timed_finalization`) adds to the conditions of ℓ-termination, and
it takes the place of `AllParticipateBy t` (§6.1), which implies it. It is
the antecedent of the contract field
`SlotConsensusWithTotality.bounded_finalization`. The other two are the
conditions of Empty termination with a deadline
(`Chorus.timed_empty_termination`), the timed forms of §6.6's. They are not
premises of Λ-finalization: its proof derives them in the case in which it
uses that theorem.

* **Role:** by time `t` every correct validator has taken the slot up, by
  invoking `participate()` or `decline()` (`AllParticipateOrDeclineBy t`).
  For the empty outcome: every correct validator has invoked `decline()`
  by `t` (`AllDeclineBy t`), and none invokes `participate()` at a clock
  reading up to `x` (`NoneParticipatesUntil x`).
* **Plausible:** on a fixed schedule a validator participates when it opens
  a slot, and declines a slot it has not opened when the slot's deadline
  passes, by its own clock ([FixedSchedule.md](FixedSchedule.md) §2.5). So
  once the deadline has passed on every correct clock, and at the latest at
  GST, every correct validator has done one or the other. A slot that no
  correct validator has opened by then is one that all of them have
  declined.
* **Satisfiable:** `Chorus.timedFinalization_premises_satisfiable`
  ([Chorus/FinalizationWitness.lean](../Cadence/Chorus/FinalizationWitness.lean)):
  the instance of §6.6's witness with a clock (`Δ = 1`, `δ = 0`, the
  deadline at `1`, GST `0`). The three correct validators decline at clock
  `1` and finalize the proposer's `⊥` entry on the fast path; nobody
  participates and nobody abandons. The run meets all three conditions at
  `t = 1`, together with every other premise of the two claims. It is in
  the case of Λ-finalization's proof in which nobody participates. The
  case in which a correct validator participates is met by the witness of
  ℓ-termination, in which everyone does
  (`Chorus.timedTermination_premises_satisfiable`); the file checks that
  run to be an instance of the claim too.
* **Used in:** `AllParticipateOrDeclineBy t` by `timed_finalization`, in
  the case in which no correct validator participates by
  `max(t, GST) + 2Δ + 4δ`: every correct validator has then declined by
  `t`. `AllDeclineBy t` by `exists_declined`, which gives one index by
  which a correct supermajority's `⊥` votes are on the network.
  `NoneParticipatesUntil x` by `within_committed_empty`: a validator that
  does not participate is not on the fallback path, and a declined one
  takes the empty outcome's steps.
* **Paper:** no counterpart; the paper's protocol has no `decline()`.

## 7. Independence: every premise is used

Every premise in §2–§6 is consumed by a step of its claim's proof, with
the exceptions below. The check was a transitive analysis of the proof
terms, run over every claim of §1 but those of the fixed schedule (the
gate's, the composed claims at the gate, the batching lemma, and Chorus's
claims about declined slots), which were checked by reading (below): a hypothesis counts as used when the
proof mentions it in a position that is not discarded, where passing it to
a lemma that does not use it is not a use, and an argument of a case split
is a use only if a branch uses it. Anything the analysis cannot see
through (the generated proof families, library lemmas) counts as a use, so
it can miss an unused premise but not invent one. It finds the one
antecedent a proof discards by name (the first exception below), and the
proof steps named in the "Used in" lines were read besides.

**Result.** Every premise of every claim in §1 is used, with two
exceptions, both kept: the paper states the first as a caller condition,
and the second forms a contract instance the claims name.

* **Unused: the timed MVBA claim's `Valid` antecedent.**
  `Mvba.timed_termination` (and so `Mvba.mvbaTemporal`'s `termination`)
  does not use "every correct validator proposes a `Valid` value": the
  model's `propose` checks validity itself. The antecedent is part of the
  contract field `MVBATemporal.termination`, Module 3 (`mod:mvba`)'s
  caller condition, which another implementation may need.
* **Used only by the instance it forms: the slot has a proposer** (§2.10).
  `Chorus.chorusTemporal` uses it in `admissible_exists`, to show that its
  admissible runs exist. The composed claims at the gate take it because
  their statements name that instance, and no other step of their proofs
  uses it (§0.2).

The composed claims at the gate (§0.1) were checked by reading their
proofs, not by the analysis, which has not been run on them: §0.2 and §0.3
name, for every premise, the lemma that consumes it, and the slot's
proposer above is the one premise used only through the instance it forms.
The gate's own claims (§10.1) were checked the same way: §10.2 to §10.4
name the lemma that consumes each premise, and say which claims do not
take one (`StartsUnbounded` is a premise of none). So was the batching
lemma: each of its three premises is used for one of its two bounds
(§11).

Two hypotheses the analysis found redundant are not premises
([History.md](History.md) records the analysis):

* **`ByzNodeSetHonestQuorum` in the timed Chorus claims at the system's
  MVBA** is a theorem at the family they are stated at (`Chorus.hqeFin`),
  so `Chorus.timed_termination_atMvba` and
  `Chorus.timed_termination_tight_atMvba` derive it inside.
* **"Above every view there is a correct-led one"** is implied by
  `LeaderRotation` (§2.5) and needed by no proof of a claim in §1.
  [Mvba.lean](../Cadence/Mvba.lean) does not assume it, so the MVBA's
  safety claims hold for every leader schedule.

Where a premise is a conjunction, the analysis sees the whole. The parts
are accounted for in the "Used in" lines; the one part no termination
proof uses is `TimedJustice`'s fast commit path rows (§4.1), kept because
the premise is the paper's "every step within its bound", and dropping a
row would admit runs the paper's network does not produce.

`Chorus.empty_termination` was checked by reading its proof instead of by
the analysis. Each of its four premises is used (§6.6). Of `FJustice` it
uses the per-label clause, at six labels, and neither the families nor the
phase markers; the premise is kept whole because it is the fairness
premise of `Chorus.termination` and of the contract's `Admissible`.

`Chorus.timed_finalization` and `Chorus.timed_empty_termination` were
checked the same way, by reading their proofs. The first uses each of its
premises: all of them where a correct validator participates, through
`Chorus.timed_termination`, and (Δδ-justice) and C1 again where none does.
The second uses each of its four (§6.7).

## 8. What is not a premise

Things an auditor might expect to be assumed, and which are proven
instead.

* **The MVBA's termination.** Chorus's claims apply `Mvba.termination`
  and `T.termination` to the run's MVBA steps, so no premise assumes that
  the MVBA terminates.
* **The MVBA's caller conditions, inside Cadence.** Chorus is the MVBA's
  caller, so its proofs derive them: every correct validator proposes
  (`eventually_input`), none abandons before deciding
  (`abandoned_of_mvba_abandoned`), (F-relay) (`fRelay_of_fJustice`) and
  (Δ-relay) (`relayedWhileActive_of_timedJustice`), (F-avail) (`fAvail_of_fJustice`)
  and (Δ-avail) (`availWithin_of_timedJustice`).
* **(A-viewsync) under the timed premises** (`Mvba.aViewSync_of_sync`).
* **A correct supermajority at the Chorus family** (`Chorus.hqeFin`), and
  the quorum counting facts (`Cadence.byzNodeSetFin_counting`).
* **(F-byz)** is the absence of a premise: no fairness is asked of
  Byzantine actions, so no progress relies on adversarial help.

The rest of what the machine does not establish (the monotone-network
contract, the primitive contracts, the trusted tooling, the scope) is
[Architecture.md](Architecture.md) §4. The detail behind the witnesses is
[Bounds.md](Bounds.md) §6.3.1–§6.3.2 (the MVBA's model) and §6.4.5 (the
Chorus model); the reasons for the fairness classes are
[Liveness.md](Liveness.md) §2.

## 9. The Conductor's timed claims

*The paper's orchestrator is the Conductor (Algorithm 7
(`algorithm:conductor`)); on this branch the gate (§10) takes its place.
The Conductor's timed claims, their premises and its contract instance are
proven on `master`, whose copy of this page lists them in this section;
[FixedSchedule.md](FixedSchedule.md) §6, "What X1 removes", says what this
branch removed. The gate's counterparts are its claims (§10.1), its
configuration (§10.2), its run (§10.3), its caller's conditions (§10.4)
and its contract instance (§10.6).*

## 10. The gate's timed claims

*The gate is the orchestrator of Cadence on a fixed schedule
([FixedSchedule.md](FixedSchedule.md) §2.1), a protocol change this branch
carries; the paper's orchestrator is the Conductor (§9). The premises are
fixed and type-checked in
[FixedSchedule/Schedule.lean](../Cadence/FixedSchedule/Schedule.lean). All
four claims are proven, and the contract instance consumes three of them
(§10.6): "Used in" names the Lean lemma that uses each premise. All of them
hold together in one run:
`FixedSchedule.Witness.premises_satisfiable` (§10.5).*

### 10.1 The claims

Each claim is a `Prop`. Three conclusions are fields of the orchestrator
contract ([Interfaces.lean](../Cadence/Interfaces.lean)) read at the gate's
fragment; completion on the schedule has no field there.

| Claim | Premises | Proven by |
|---|---|---|
| `FixedSchedule.BoundednessClaim` — an opened, uncompleted slot of a correct validator has fewer than `B` opened slots above it, at every reachable state (the form of `OrchestratorTemporal.boundedness`; the Conductor's counterpart is Lemma 14 (`lem:boundedness`)) | `GateWidth` §10.2 only: a state property of the gate alone | `FixedSchedule.boundedness` ([FixedSchedule/Boundedness.lean](../Cadence/FixedSchedule/Boundedness.lean)) |
| `FixedSchedule.TotalityClaim` — once a correct validator opens slot `s` at `c`, every correct validator opens it by `max(c, GST) + d` (the form of `OrchestratorWithTotality.totality`; the Conductor's counterpart is Lemma 15 (`lemma:conductor-totality`)). Its eventual form, Module 2 (`mod:orchestrator_2`)'s Totality, is `FixedSchedule.totality_eventual` | an ordered time, `GateWidth`, `1 ≤ B`, `0 ≤ d` §10.2; `Sync` §10.3; (R-tot) §10.4 | `FixedSchedule.totality` ([FixedSchedule/Induction.lean](../Cadence/FixedSchedule/Induction.lean)) |
| `FixedSchedule.CompletionClaim` — every correct validator has opened and completed every slot `s` by `T_s + Λ`, with `T_s = max(GST, start(s) + Δ)` | Totality's, and `0 ≤ Δ + Λ`, `StartsMonotone`, `GenesisBeforeStart` §10.2; (R-fin) §10.4. The parameter assumption is not one of them | `FixedSchedule.completion` ([FixedSchedule/Induction.lean](../Cadence/FixedSchedule/Induction.lean)) |
| `FixedSchedule.RecoveryClaim` — every slot starting at least `Λ` after GST is opened by every correct validator at its starting time (the conclusion of `OrchestratorTemporal.recovery`; the Conductor's counterpart is Lemma 16 (`lemma:conductor-recovery`), at `2Wτ`) | Totality's, and `StartTimes` with `0 ≤ τ`, `GenesisBeforeStart`, the parameter assumption `Δ + Λ ≤ B • τ` §10.2; (R-fin) §10.4 | `FixedSchedule.recovery`, from `FixedSchedule.opened_by` ([FixedSchedule/Induction.lean](../Cadence/FixedSchedule/Induction.lean)) |

`FixedSchedule.opened_by` is the bound behind Recovery, for every slot:
each correct validator has opened `s` by `max(start(s), GST + Λ)`.

### 10.2 The instance and the configuration

Every entry is a premise of the claims that name it. The gate model itself
assumes nothing of its configuration (`FixedSchedule.assumptions_trivial`).

* **Slots are numbers** (`FixedSchedule.natSlotOrder`) — *Role:* gives "the
  slot `B` below" and the spacing their arithmetic; `s : ℕ` is the paper's
  slot `s + 1`. *Plausible:* the paper's slots are numbered.
  *Satisfiable:* obvious. *Used in:* all four proofs.
  *Paper:* Appendix A.1 (`subsection:mcp-preliminaries`).
* **An ordered time** (`[IsOrderedAddMonoid time]`) — *Role:* adding a
  delay is monotone. *Plausible:* the time theory of §2.6, the real line in
  the paper. *Satisfiable:* `ℕ`. *Used in:* `FixedSchedule.open_sync`,
  `FixedSchedule.complete_by` and `FixedSchedule.opened_by` (every deadline
  comparison). Boundedness takes no time theory.
* **`GateWidth B`** — *Role:* the model's gate relation `behind s' s` is
  `s' + B ≤ s`. *Plausible:* definitional: it is the rule's third
  condition ([FixedSchedule.md](FixedSchedule.md) §2.1), which the model
  keeps as an uninterpreted relation because its slot order has no
  arithmetic. *Satisfiable:* `FixedSchedule.Witness.gateWidth`, at `B = 2`.
  *Used in:* `FixedSchedule.boundedness` (`s` is behind every slot from
  `s + B` on); `FixedSchedule.open_by` (the slots behind `s` are among the
  first `s + 1`, so finitely many completions are waited for) and
  `FixedSchedule.open_sync` (the opener has completed them). *Paper:*
  modelling choice; the rule is this branch's
  ([FixedSchedule.md](FixedSchedule.md) §2.1).
* **`1 ≤ B`** — *Role:* a slot is not behind itself, so the slots a gate
  waits for are smaller and the induction on the slot number reaches them.
  *Plausible:* the rule's range of its one parameter; at `B = 0` no slot
  could be opened. *Used in:* `FixedSchedule.open_sync`,
  `FixedSchedule.complete_by` and `FixedSchedule.opened_by`. Boundedness
  holds for every `B`. *Paper:* [FixedSchedule.md](FixedSchedule.md) §2.1.
* **`0 ≤ d`** — *Role:* a deadline `max(c, GST) + d` is not before `c`.
  *Plausible:* `d` is a latency, Chorus's `d_tot` within Cadence. *Used
  in:* `FixedSchedule.open_sync`: the opener's clock, and with it the
  slot's starting time, are within the deadline. It is needed: at `d < 0`
  the deadline of slot 1's first opening is before that opening.
* **`0 ≤ Δ + Λ`** — *Role:* the completion bound `T_s + Λ` is not before
  the slot's starting time, before which no slot is opened. *Plausible:*
  `Δ` and `Λ` are durations. *Used in:* `FixedSchedule.complete_by` only.
* **`StartsMonotone`** — *Role:* the completion bound `T_s + Λ` grows with
  the slot number, so the bounds of the smaller slots are within it.
  *Plausible:* the slots are τ-spaced; `FixedSchedule.StartTimes.monotone`
  derives it from `StartTimes` and `0 ≤ τ`. *Used in:*
  `FixedSchedule.complete_by`. *Paper:* Appendix A.1
  (`subsection:mcp-preliminaries`).
* **`StartTimes start₀ τ`, `0 ≤ τ`** — *Role:* starting times are `τ` apart
  from slot 1's, so a slot `B` below starts `B • τ` earlier. *Plausible:*
  the paper's setting. *Satisfiable:* `FixedSchedule.Witness.startTimes`,
  at `start₀ = 0`, `τ = 5`. *Used in:* `FixedSchedule.opened_by`
  (`start(s') + B • τ ≤ start(s)` for `s'` behind `s`, and the monotone
  starting times). *Paper:* Appendix A.1 (`subsection:mcp-preliminaries`).
* **`GenesisBeforeStart`** — *Role:* the run does not begin after slot 1
  starts: the genesis time, which the clock reads initially
  (`FixedSchedule.init_clock`), is at most slot 1's starting time.
  *Plausible:* the paper's run begins at time `0`, slot 1's starting time.
  *Used in:* `FixedSchedule.complete_by` and `FixedSchedule.opened_by`
  (the run has begun by every bound). It is needed: a run that began after
  a slot's starting time has not opened that slot by then, whatever `GST`
  is. *Paper:* Appendix A.1 (`subsection:mcp-preliminaries`).
* **`Δ + Λ ≤ B • τ`**, the parameter assumption — *Role:* the slot `B`
  below `s` is finalized, `Λ` after its deadline, by the time `s` starts.
  *Plausible:* by the choice of `B`; it is the one parameter assumption of
  the fixed-schedule protocol ([FixedSchedule.md](FixedSchedule.md) §3),
  in place of the Conductor's four (Algorithm 7, lines 7–10
  (`line:assumption-one`–`line:assumption-four`)). *Satisfiable:* the witness has
  `Δ = 1`, `Λ = 9`, `B = 2`, `τ = 5`, with nothing to spare. *Used in:*
  `FixedSchedule.opened_by` only, hence Recovery; completion on the
  schedule does not take it.
* **`StartsUnbounded`** is a premise of no claim. The run of §10.5 needs
  it for its clock, which steps from one starting time to the next, and so
  does `FixedSchedule.admissible_exists` (§10.6), which also takes finitely
  many validators. Over an Archimedean time it follows from `StartTimes`
  with `0 < τ` and `0 ≤ start₀`
  (`FixedSchedule.startsUnbounded_of_startTimes`).

### 10.3 The run: `FixedSchedule.Sync`

The gate has no message and no sub-protocol, so nothing is assumed of a
network.

* **`OpenPunctual`**, (P-open) — *Role:* a correct validator that has
  opened every smaller slot and completed every slot behind `s`, at clock
  `c`, opens `s` by `max(c, start(s))`. *Plausible:* the rule itself, "at
  the first time at which all three hold"
  ([FixedSchedule.md](FixedSchedule.md) §2.1): a local step on
  synchronized clocks, as the Conductor's (P-open) with the gate in place
  of the window. Both conditions read the validator's own state
  (`FixedSchedule.GateOpen`). *Satisfiable:* the eager run opens every
  slot while the clock reads its starting time
  (`FixedSchedule.eagerRun_sync`). *Used in:* `FixedSchedule.open_by`, the
  one step the three inductions share. *Paper:* modelling choice; the
  model lets an enabled opening wait ("Timing relaxation" in
  [FixedSchedule.lean](../Cadence/FixedSchedule.lean)).
* **`ClockAgrees`** — *Role:* one clock. *Plausible:* definitional.
  *Used in:* every comparison of a starting time with the run's clock:
  an opened slot has started (`FixedSchedule.open_sync`), and the run
  begins at the genesis time (`FixedSchedule.complete_by`,
  `FixedSchedule.opened_by`). *Paper:* "validators' clocks are
  synchronized, so they share one global timeline" (the description of
  Algorithm 7 (`algorithm:conductor`)).

### 10.4 The caller's conditions

The antecedents of Totality, completion and Recovery, stated over the
orchestrator's own observables. They are what makes the claims hold "within
Cadence": under a caller that never completes a slot, a validator opens the
first `B` slots and no other.

* **(R-tot)** `OrchestratorSafety.CallerTotality` at `d` — *Role:* a slot
  whose openings are synchronized within `d` has its completions
  synchronized within `d`. *Plausible:* Chorus's Proposition 4
  (`prop:chorus-totality`) through the glue; within Cadence it is a
  theorem, `Composed.caller_totality` (§0.4).
  *Satisfiable:* `FixedSchedule.eagerRun_callerTotality`. *Used in:*
  `FixedSchedule.comp_of_open` in `FixedSchedule.open_sync`, hence all
  three timed claims.
* **(R-fin)** `OrchestratorSafety.CallerFinalization` at `d`, `Δ` and `Λ`
  ([Interfaces.lean](../Cadence/Interfaces.lean)) —
  *Role:* for a slot `s` whose openings are synchronized within `d`, a
  correct validator that has opened `s` at clock `c` has completed it by
  `max(c, T_s + Λ)`, with `T_s = max(GST, start(s) + Δ)`
  (`OrchestratorSafety.callerFinalization_iff`, in
  [FixedSchedule/Schedule.lean](../Cadence/FixedSchedule/Schedule.lean), is
  this form, with `max`).
  *Plausible:* the caller finalizes every slot by `T_s + Λ` whether or
  not it is opened ([FixedSchedule.md](FixedSchedule.md) §4.3), and
  passes a finalization on once the slot is opened (§2.5 there; Algorithm
  1, lines 20–22 (`line:upon-finalize`–`line:complete`)).
  Within Cadence it is a theorem, `Composed.caller_finalization` (§0.4).
  *Satisfiable:*
  `FixedSchedule.eagerRun_callerFinalization`. *Used in:*
  `FixedSchedule.complete_by` (the slot itself) and
  `FixedSchedule.opened_by` (the slots behind it).

### 10.5 The witness: every line at once

`FixedSchedule.Witness.premises_satisfiable`
([FixedSchedule/Witness.lean](../Cadence/FixedSchedule/Witness.lean)): four
validators, one of them Byzantine, time `ℕ`, a gate `B = 2` slots wide,
slot `s` starting at `5 · s`, `d = Δ = 1`, `Λ = 9`, `GST = 3`, and one run
that meets every premise of §10.2 to §10.4 at once. Recovery's antecedent
holds there from the paper's slot 4 on
(`FixedSchedule.Witness.recovery_applies`), and the file ends by
instantiating the four proven theorems at the run.

The run is the *eager run*
([FixedSchedule/EagerRun.lean](../Cadence/FixedSchedule/EagerRun.lean)):
every correct validator opens each slot at its starting time and completes
it at once, in blocks of one step per validator and phase. It is built for
every configuration and every initial state, so the run and caller
premises are satisfiable whenever the configuration premises hold:
`FixedSchedule.run_premises_satisfiable`.

### 10.6 The contract's temporal level

`FixedSchedule.gateTemporal`, `FixedSchedule.gateWithTotality` and
`FixedSchedule.gateFull`
([FixedSchedule/Temporal.lean](../Cadence/FixedSchedule/Temporal.lean))
instantiate the orchestrator contract's temporal level at the gate's
fragment and join it into the full `Orchestrator`. They take the claims'
premises as follows; nothing is added beyond them.

* **The run premises** (`Sync`, §10.3) are the instance's `Admissible`, by
  name: a contract run is admissible when it is the reading
  (`FixedSchedule.contractRun`) of a labelled timed run meeting `Sync`. The
  two fields that speak about it are `FixedSchedule.admissible_exists` (the
  eager run, from every initial state) and `FixedSchedule.clock_agrees`.
* **The caller's conditions** (§10.4) stay the contract fields'
  antecedents: Totality takes (R-tot), and Recovery (R-tot) and (R-fin), at
  the caller's constants `caller_d_tot = d`, `caller_Δ = Δ` and
  `caller_Λ = Λ` (`FixedSchedule.gateTemporal_caller`).
* **The configuration premises** (§10.2) are the instance's hypotheses:
  numbered slots, `GateWidth B`, `1 ≤ B`, `0 ≤ d`, `0 ≤ τ`, `StartTimes`,
  `GenesisBeforeStart`, `StartsUnbounded` (which only `admissible_exists`
  uses) and `Δ + Λ ≤ B • τ`, with finitely many validators and an ordered
  time. `FixedSchedule.gateFullArch` is the full contract with
  `StartsUnbounded` discharged over an Archimedean time, from `0 < τ` and
  `0 ≤ start₀`.

Completion on the schedule (`FixedSchedule.completion`) and the opening
bound (`FixedSchedule.opened_by`) have no field in the contract and stay
theorems of their own.

## 11. Range messages: the batching lemma

*On a fixed schedule a validator sends the decline votes and the all-`⊥`
fast commit votes of consecutive slots as range messages
([FixedSchedule.md](FixedSchedule.md) §2.6). The models have the per-slot
messages, and a range enters the network abstraction as the per-slot
messages it stands for ([ChorusDesign.md](ChorusDesign.md) §3.2). The
batching lemma, `Cadence.Batching.batching`
([Batching.lean](../Cadence/Batching.lean)), says that a receiver then
holds a correct sender's per-slot message no earlier than the model sends
it and within `Δ` of the later of that time and GST, which is the delivery
bound the timed claims assume of per-slot messages (`TimedJustice`, §4.1).
Its three premises are below, each for one message type, one sender and
one receiver. They are premises of the batching lemma and of its instance
at the declines of a composed run, `Composed.decline_votes_delivered`
([Composed/Batching.lean](../Cadence/Composed/Batching.lean)), and of no
claim of §0 to §10. The lemma is stated for any per-slot message; the
all-`⊥` fast commit votes, sent by a step internal to each slot's Chorus,
are covered by it alone, with no instance at the composed run. All three
premises hold together in one model: `Cadence.Batching.premises_satisfiable`.
The composed witness (§0.5) has no decline, so it does not exercise
`Composed.decline_window` or `Composed.decline_votes_delivered`; a composed
run with a stall before GST would ([FixedSchedule.md](FixedSchedule.md)
§9).*

### 11.1 `Batching.Encodes`, the range encoding

* **Role:** every wire message, one slot's or a range, stands only for
  per-slot messages the model has already sent (`sound`), and every
  per-slot message goes on the wire, alone or inside a range, at the time
  the model sends it (`prompt`).
* **Plausible:** it is the rule of [FixedSchedule.md](FixedSchedule.md)
  §2.6: a correct validator signs a range over slots it has declined, and
  extends the range as the next deadline passes; that rule meets it
  (`Cadence.Batching.encodes_of_extending`).
* **Satisfiable:** `Cadence.Batching.premises_satisfiable`.
* **Used in:** `Cadence.Batching.batching`, `sound` for the lower bound and
  `prompt` for the upper; through it `Composed.decline_votes_delivered`.
* **Paper:** no counterpart; range messages are part of the protocol
  change ([FixedSchedule.md](FixedSchedule.md) §2.6).

### 11.2 `Batching.Network.causal`, causal delivery

* **Role:** a receiver holds a wire message of a correct sender only after
  the sender sent it.
* **Plausible:** signatures are unforgeable, and the range types are signed
  objects of their own, domain-separated from each other and from the
  per-slot types ([ChorusDesign.md](ChorusDesign.md) §3.1), so no other
  validator can produce a correct validator's range.
* **Satisfiable:** `Cadence.Batching.premises_satisfiable`.
* **Used in:** `Cadence.Batching.batching`, the lower bound; through it the
  first half of `Composed.decline_votes_delivered`.
* **Paper:** modelling choice: the signature assumption safety rests on
  ([ChorusDesign.md](ChorusDesign.md) §3.3), applied to the range types.

### 11.3 `Batching.Network.timely`, delivery within `Δ` after GST

* **Role:** a wire message sent at `t` reaches the receiver by
  `max(t, GST) + Δ`.
* **Plausible:** after GST the network delivers within `Δ`, whether a
  message carries one slot or a range; it is the network assumption behind
  `TimedJustice` (§4.1).
* **Satisfiable:** `Cadence.Batching.premises_satisfiable`.
* **Used in:** `Cadence.Batching.batching`, the upper bound; through it the
  second half of `Composed.decline_votes_delivered`.
* **Paper:** Section 2 (`subsection:mcp-overview`): after GST the network
  "delivers messages within a known bound `Δ`".
