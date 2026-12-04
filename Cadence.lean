-- Cadence — the audit root. The module documentation follows the imports,
-- which Lean requires to come first.

-- The per-slot consensus leg.
import Cadence.Chorus.Certify
import Cadence.Chorus.Compose
import Cadence.Chorus.Pigeonhole
import Cadence.Chorus.Counting
import Cadence.Chorus.Progress
import Cadence.Chorus.Termination
import Cadence.Chorus.Timeline
import Cadence.Chorus.TimedTermination
import Cadence.Chorus.EmptyTermination
import Cadence.Chorus.Finalization
import Cadence.Chorus.Temporal
import Cadence.Chorus.Witness
import Cadence.Chorus.EmptyWitness
import Cadence.Chorus.FinalizationWitness

-- The orchestration / pipelining leg — the gate on a fixed schedule, its
-- full contract and the model showing its claims' premises jointly
-- satisfiable — and the composed system, with its timed theorems, its blocks
-- and the batching lemma of its range messages.
import Cadence.FixedSchedule.Temporal
import Cadence.FixedSchedule.Witness
import Cadence.Composition
import Cadence.System
import Cadence.Batching
import Cadence.Blocks
import Cadence.Composed.Concurrency
import Cadence.Composed.Liveness
import Cadence.Composed.Censorship
import Cadence.Composed.Batching
import Cadence.Composed.Blocks
import Cadence.Composed.Witness

-- The fallback receipt/propose leg: the shipped design, verified.
import Cadence.FallbackReceipt.Totality

-- The MVBA leg: the leader-based instantiation of the paper repository's
-- internal supplement, its contract (the safety fragment, the timed temporal
-- level, and the two joined), and the mutation test that refutes the
-- instantiation without its lock check, and the model showing the liveness
-- theorems' premises jointly satisfiable.
import Cadence.Mvba.Certify
import Cadence.Mvba.Compose
import Cadence.Mvba.Liveness
import Cadence.Mvba.Temporal
import Cadence.Mvba.Witness
import Cadence.Mvba.NoLock

/-!
# Cadence — the audit root

This module is the entry point for auditing the formal verification of the
**Cadence** BFT consensus protocol (<https://www.category.xyz/cadence>;
`arXiv:2607.02275`) **on a fixed schedule**: the gate opens slots in place
of the paper's Conductor and its ACS, and a slot a validator has not opened
by its deadline is declined rather than skipped. The development
**corresponds to paper revision `48cac9a` (main body plus internal
supplement) in everything that change does not touch, and to
[docs/FixedSchedule.md](docs/FixedSchedule.md), the specification of the
change, in what it does**; the supplement's MVBA is what
[Mvba.lean](Cadence/Mvba.lean) models. The target, the list of the paper's
statements this branch replaces, restates or drops, how to re-check the
rest, and what the review found on the paper side are
[docs/PaperAlignment.md](docs/PaperAlignment.md) §0, §1 and §6. It imports every finished result of the
development and, for each one, re-derives its **axiom footprint** as a
build-checked pin. If any end theorem ever came to depend on an extra axiom
— a `sorry` (`sorryAx`), a trusted solver verdict standing in as an axiom, a
hand-added assumption — this file would stop compiling.

Reading it top to bottom answers one question: *what exactly has been
proven, and what is it proven from?* The guide,
[CadenceGuide.lean](docs/guide/CadenceGuide.lean), rendered on the
documentation site, introduces the claims and how they are put together;
the verification architecture, the methods, and the
complete inventory of what is **not** in Lean are
[docs/Architecture.md](docs/Architecture.md).

**Read [docs/Premises.md](docs/Premises.md) first.** Every liveness result
below is conditional: it holds in the runs that meet its premises, which
act as its axioms. That page lists each premise once, with its role, why
it is plausible, the witness theorem showing that all of a claim's
premises hold together, and the proof step that uses it.

## The end results

Each entry is the result, the file its statement lives in, and what it says.

* **`Chorus.invariants_of_reachable`** ([Chorus/Certify.lean](Cadence/Chorus/Certify.lean)) — every
  reachable state of the per-slot consensus satisfies all its declared safety
  properties and invariants (the count is pinned by `#veil_status Chorus` in
  that file)
* **`Chorus.slotConsensusSafety`** ([Chorus/Compose.lean](Cadence/Chorus/Compose.lean)) — Chorus ⊨
  `SlotConsensusSafety` — the state-level fragment of the paper's per-slot
  module contract (agreement, slot safety, proposal inclusion, and the
  monotonicity of finalization; Hiding's protocol half and its availability
  counterpart, `payload_available`), for every slot's copy of the model and for
  every MVBA satisfying `MVBASafety` (Chorus's own class constraint); this is
  the object the glue consumes as its `sc` constraint
* **`Chorus.slotConsensus_of_temporal`** ([Chorus/Compose.lean](Cadence/Chorus/Compose.lean)) —
  given an instance of `SlotConsensusTemporal` **at the proven fragment** —
  the message type, the admissible-run model, Termination and Quiescence —
  Chorus is a full `SlotConsensus`. Hiding's protocol half and the
  participation interface (the four inputs — `participate`, `abandon`,
  `propose` and the fixed schedule's `decline` — their records and frames)
  are first-order and are proven in the fragment
* **`Chorus.slotConsensusFull`** ([Chorus/Temporal.lean](Cadence/Chorus/Temporal.lean)) —
  **Chorus ⊨ `SlotConsensus`, the whole contract**, at the system's
  configuration (`Cadence.chorusTheory`, `Cadence.mvbaTheory`, the quorum
  family `n = 3f+1`): the proven temporal level `Chorus.chorusTemporal`
  joined with the fragment, which comes back out by `rfl`
  (`Chorus.slotConsensusFull_toSafety`). Every field of
  `SlotConsensusTemporal` is proven: Termination from `Chorus.termination`,
  the fixed schedule's Empty termination from `Chorus.empty_termination`,
  Quiescence (Lemma 6 (`lemma:chorus-quiescence`)) in its two parts
  (`Chorus.own_sent_new`, `Chorus.mvba_sent_new`): a correct validator
  sends only while it participates or has declined, and has not abandoned;
  while it does not participate, only a message of the empty outcome
  (**`Chorus.nonparticipant_sent_new`**,
  [Chorus/Temporal.lean](Cadence/Chorus/Temporal.lean), a theorem about
  Chorus and no field of the contract). Its `Admissible` is the premises of
  `Chorus.termination` and of the timed claims, by name; `admissible_exists`
  is a run in which every proposer stays silent. **`Chorus.chorusWithTotality`**
  adds the timing strengthenings: `bounded_termination` at
  `ℓ = 5Δ + ℓ_MVBA + 9δ` and `totality` at `d_tot = Δ + 2δ`, pinned by `rfl`
  (`Chorus.chorusWithTotality_ℓ`, `Chorus.chorusWithTotality_d_tot`) and the
  paper's `5Δ + ℓ_MVBA` and `Δ` at `δ = 0`; and, for a caller on a fixed
  schedule, `bounded_finalization` at `Λ = 8Δ + ℓ_MVBA + 13δ`
  (`Chorus.chorusWithTotality_Λ`), which is `2Δ + d_tot + ℓ` at `δ = 0`
  (`Chorus.chorusWithTotality_Λ_paper`). Hypotheses: the MVBA instance's
  (`ViewOrderEnum`, (A-leader-rotation-k), the time theory), and the slot's
  proposer set is non-empty
* **`Chorus.local_committed_pos_implies_key_released`**
  ([Chorus/Compose.lean](Cadence/Chorus/Compose.lean)) — **share
  availability** ([FixedSchedule.md](docs/FixedSchedule.md) §4.5): at every
  reachable state, a correct validator that has committed a positive entry
  finds the slot key released, `f+1` decryption shares on the network, by
  the fast path, the fallback path and the MVBA alike. No premise on timing:
  the shares are those of the positive votes behind the commit, since a vote
  that is `⊥` in every entry carries none. It proves the contract's
  `payload_available` in `Chorus.slotConsensusSafety`
* **`Chorus.evidence_pigeonhole_of_reachable`**
  ([Chorus/Pigeonhole.lean](Cadence/Chorus/Pigeonhole.lean)) — `2f+1` honest fallback entries always
  yield certified per-proposer evidence, for **every** `n = 3f+1` (the
  counting step of the fallback liveness branch)
* **`Chorus.fbcert_of_honest_fallback_votes`,
  `Chorus.fbcommitqc_of_honest_commit_votes`**
  ([Chorus/Counting.lean](Cadence/Chorus/Counting.lean)) — certificate formation: once every honest
  validator has cast its fallback (resp. fallback commit) vote, `FBCert`
  (resp. `fbCommitQC`) exists — the honest population is itself the quorum,
  for **every** `n = 3f+1`
* **`Chorus.commitqc_of_honest_fast_dominant`**
  ([Chorus/Counting.lean](Cadence/Chorus/Counting.lean)) — a supermajority of honest fast commit
  votes yields, per proposer, a commitQC from honest votes alone (the counting
  step of the fast-dominant liveness branch), for **every** `n = 3f+1`
* **`Chorus.progress_dichotomy_of_saturation`**
  ([Chorus/Progress.lean](Cadence/Chorus/Progress.lean)) — the liveness case split as **one
  theorem**: in any reachable state where every honest validator has cast its
  path vote, either commitQCs exist for every proposer from honest votes
  alone, or the MVBA stands invoked with certified evidence for every proposer
  (verbatim the decision handlers' bridge `require` and `mvba_propose`'s
  validity guards), for **every** `n = 3f+1`
* **`Chorus.build_totality_of_reachable`** ([Chorus/Counting.lean](Cadence/Chorus/Counting.lean)) —
  any supermajority of per-proposer fallback entries — arbitrary
  honest/Byzantine mix, i.e. a validator's `2f+1` accepted receipts — yields a
  buildable meta-block entry (FallbackQC or EquivCert) for every proposer: the
  state-level half of "every correct validator can propose", for **every** `n
  = 3f+1`
* **`Chorus.termination`** ([Chorus/Termination.lean](Cadence/Chorus/Termination.lean)) — **Chorus
  terminates**: every correct validator finalizes the slot, in every run
  satisfying five premises, for **every** `n = 3f+1`, at the configuration
  the composed system runs (`Cadence.chorusTheory`, with the `Mvba` model
  as its MVBA at `Cadence.mvbaTheory`, where a meta-block's entry vector is
  its own entries; the validity predicate and the leader schedule are
  arbitrary). The untimed form of Lemma 11 (`lemma:chorus-termination`), with the
  `5Δ + ℓ_MVBA` bound erased. The premises, each a named definition in
  [Chorus/Liveness.lean](Cadence/Chorus/Liveness.lean) and none of them an axiom:
  * `FJustice`: correct validators' actions are scheduled fairly, for the
    messages of correct senders (nothing is asked of a Byzantine
    validator's messages);
  * `MvbaAdmissible`: the MVBA's steps inside the run are scheduled as
    `Mvba.termination` requires of its scheduler (what it requires of its
    caller, Chorus, is derived);
  * `ValidBridge`: the MVBA's validity check agrees with Chorus's
    certificates, for the meta-blocks a correct validator decides or holds
    — the cryptographic seam between the two models, not a fairness
    assumption; across the slots of a composed run, whose MVBA validity
    carries no slot, it also stands for the binding of validity to the
    instance's slot ([Premises.md](docs/Premises.md) §5.1);
  * `AllParticipate`: every correct validator eventually invokes
    `participate()`;
  * `NoAbandonBeforeFinalizing`: no correct validator invokes `abandon()`
    before it has finalized.

  The last two are the caller's conditions, exactly the antecedents of the
  contract's `SlotConsensusTemporal.termination`; within Cadence the glue
  meets them. The MVBA's termination is not assumed: the proof applies
  `Mvba.termination` to the run's MVBA steps. Hypotheses: at most `f`
  Byzantine validators among `Fin n`, `ViewOrderEnum`.
  `FJustice` is weak fairness over plain enabledness: an action enabled
  from some point on, whose messages came from correct validators,
  eventually fires. Every fair action of the model fires
  once (`Chorus.justice_enabledMove`,
  [Chorus/Liveness.lean](Cadence/Chorus/Liveness.lean)), so this is the
  same premise as weak fairness over state-changing steps
  (`Chorus.fJustice_iff_move`).
  [Liveness.md](docs/Liveness.md) §2 explains each premise in short
* **`Chorus.empty_termination`**
  ([Chorus/EmptyTermination.lean](Cadence/Chorus/EmptyTermination.lean)) —
  **a slot that every correct validator declines is finalized empty**: if
  every correct validator declines the slot and none participates before it
  has finalized, every correct validator finalizes the empty vector, a `⊥`
  entry for every proposer and no proposal. For **every** `n = 3f+1`, at every
  configuration of Chorus and of the MVBA. It is Empty termination of
  Cadence on a fixed schedule ([FixedSchedule.md](docs/FixedSchedule.md)
  §2.2), untimed; the paper's Module 1 (`mod:slotconsensus`) has no
  `decline()` and no such property. The premises, each a named definition:
  * `FJustice`, the fairness premise of `Chorus.termination`, of which the
    proof uses the clause for single labels;
  * `AllDecline`: every correct validator eventually invokes `decline()`;
  * `NoParticipationBeforeFinalizing`: no correct validator invokes
    `participate()` before it has finalized. The fixed schedule's glue
    participates in a slot that was finalized while declined, at the step
    that opens it ([FixedSchedule.md](docs/FixedSchedule.md) §2.5);
  * `NoAbandonBeforeFinalizing`, as in `Chorus.termination`.

  The last three are the caller's conditions, the antecedents of the
  contract's `SlotConsensusTemporal.empty_termination`. The proof takes no
  premise about the MVBA (`MvbaAdmissible`, `ValidBridge`, `ViewOrderEnum`),
  about the phase and its timers, or about the Byzantine validators: the
  correct supermajority's `⊥` votes and commit votes carry the fast path,
  and nobody proposes to the MVBA. Hypothesis: at most `f` Byzantine
  validators among `Fin n`.
  **`Chorus.empty_termination_premises_satisfiable`**
  ([Chorus/EmptyWitness.lean](Cadence/Chorus/EmptyWitness.lean)) — the
  claim is not vacuous: one model (four validators, one Byzantine, one
  proposer) and one run, in which the three correct validators decline
  after the deadline and finalize the proposer's `⊥` entry on the fast
  path, meet all four premises at once
* **`Chorus.totality`** ([Chorus/Totality.lean](Cadence/Chorus/Totality.lean)) — **Chorus's
  `d_tot`-totality** (Proposition 4 (`prop:chorus-totality`)), the first timed claim of
  [Chorus/Schedule.lean](Cadence/Chorus/Schedule.lean) (`TotalityClaim`), in its
  tolerance-parametric form: if one correct validator finalizes at a clock
  reading `c`, every correct validator finalizes by
  `max(c, GST) + max(Δ, d) + 2δ`. The premises: every timed step a correct
  validator owes is taken within its bound (`TimedJustice`, the hop table),
  participation and declining are each synchronized within `d`, and no
  correct validator abandons before finalizing. The finalizer may have
  declined the slot: a validator that only declined finalizes `⊥` for every
  proposer, and every other correct validator, participating or declined,
  takes the same result (`Chorus.totality_from`). Neither the phase timers nor the MVBA nor the bridge is a
  premise. Hypothesis: finitely many validators.
  **`Chorus.totality_paper`** is the paper's statement read off it: at the
  paper's instantaneous local steps (`δ = 0`) and Δ-synchronized
  participation and declining, every correct validator finalizes by `max(c, GST) + Δ`,
  so `d_tot = Δ`
* **The timeline to the MVBA proposals** ([Chorus/Timeline.lean](Cadence/Chorus/Timeline.lean)) —
  the milestones of Proposition 5 (`prop:chorus-finalization-time`) up to the MVBA's input,
  each a lemma with its deadline, from `M = max(t, GST)`, under the timing
  model (`TimedJustice`, `PhasePunctual`) and every correct validator
  participating on the window: first-round votes by `M + Δ + δ`
  (`Chorus.within_all_voted`); every correct validator's second-round vote,
  fast or fallback, by `M + 2Δ + 3δ` (`Chorus.within_all_saturated`), at
  which the MVBA's trigger holds from correct senders
  (`Chorus.correctTrigger_of_saturated`); a correct fast voter's FastQCs
  adopted by everyone by `M + 3Δ + 3δ` (`Chorus.within_complete_fast_metablock_by`);
  the proposal on a correct `FBCert` by `M + 3Δ + 3δ`
  (`Chorus.within_input_of_fbcert`), or on the proposer's own fast meta-block
  `δ` later (`Chorus.within_input_of_fast`), so every correct validator has
  proposed to the MVBA by `M + 3Δ + 4δ` (`Chorus.within_all_input`); and a
  correct proposer's chunk
  recorded by a participating validator (`Chorus.within_proposal_recorded`).
  [Bounds.md](docs/Bounds.md) §6.4.3 has the route
* **`Chorus.timed_termination`** ([Chorus/TimedTermination.lean](Cadence/Chorus/TimedTermination.lean)) —
  **Chorus's ℓ-termination** (Lemma 11 (`lemma:chorus-termination`)), the second
  timed claim of [Chorus/Schedule.lean](Cadence/Chorus/Schedule.lean)
  (`TimedTerminationClaim`), proven at the paper's bound: if every correct
  validator participates by `t`, every correct validator finalizes by
  `max(t, GST) + 5Δ + ℓ_MVBA + 9δ`, the paper's `5Δ + ℓ_MVBA` at `δ = 0`.
  The premises: the timing model (`TimedJustice`, `PhasePunctual`, and the
  MVBA contract's own `Admissible` on the projected run), the certificate
  bridge, and the caller's four conditions (participation by `t`,
  Δ-synchronized participation, no start before `D − Δ`, no abandonment
  before finalizing). Hypotheses: the concrete family at every
  `n = 3f + 1`, the system's configurations, and an MVBA contract whose
  latency is non-negative; **`Chorus.timed_termination_atMvba`** is the
  claim at the system's MVBA (`TimedTerminationClaimAtMvba`), with that
  hypothesis discharged, the MVBA instance's correct supermajority derived
  for the family (`Chorus.hqeFin`), and the MVBA's timing premise reduced to its own two
  clauses (`SyncAtMvba`): the MVBA's two clauses on its caller, the handoff
  and the availability shares (Δ-avail), are derived from Chorus's rows
  (`Chorus.sync_of_syncAtMvba`; the handoff, owed while the decider takes
  part, through its `send_mvba_cert` with the schedule's `δ ≤ ρ`,
  **`Chorus.relayedWhileActive_of_timedJustice`**;
  **`Chorus.availWithin_of_timedJustice`**, with the schedule's
  `Δ ≤ Δ_sync`, F15). The MVBA tail
  is `T.termination` on the projection (`Chorus.within_all_decided`), and
  the fallback commit round is a chain of milestones, each a lemma with its
  deadline, to `T₀ = M + 4Δ + ℓ_MVBA + 9δ` (`Chorus.within_finalized_late`)
* **`Chorus.timed_termination_tight`** ([Chorus/TimedTermination.lean](Cadence/Chorus/TimedTermination.lean)) —
  **the same premises give `max(t, GST) + 4Δ + ℓ_MVBA + 9δ`**, one `Δ`
  inside the paper's bound, and `4Δ + ℓ_MVBA` at `δ = 0`, the bound Lemma
  11's proof supports (P5): a single split at the fallback commit votes'
  deadline suffices (`Chorus.within_finalized_split`). The finalizer forms
  its own fallback commit certificate and finalizes on its own broadcast,
  a local read: a message a validator sent itself costs a local step
  (`Chorus.rcvHop`). The `9δ` counts the model's vote-receipt step.
  `Chorus.timed_termination` follows from it (`Chorus.Ltight_le_Lchorus`);
  **`Chorus.timed_termination_tight_atMvba`** is the bound at the system's
  MVBA
* **`Chorus.timed_finalization`** ([Chorus/Finalization.lean](Cadence/Chorus/Finalization.lean)) —
  **one slot's instance finalizes within a constant of its deadline, under
  its premises** (the per-slot step of the fixed schedule's bounded
  finalization, [FixedSchedule.md](docs/FixedSchedule.md) §4.3; `FinalizationClaim` in
  [Chorus/Schedule.lean](Cadence/Chorus/Schedule.lean)): if every correct
  validator participates in the slot **or has declined it** by `t`, every
  correct validator finalizes by `max(t, GST) + Λ`, with
  `Λ = 8Δ + ℓ_MVBA + 13δ` (`Chorus.Lfinal`). At `δ = 0` that is
  `2Δ + Δ + ℓ` with `ℓ = 5Δ + ℓ_MVBA` (`Chorus.Lfinal_paper`), the plan's
  `2Δ + d_tot + ℓ` because `d_tot = Δ` in the paper's reading
  (`Chorus.Lfinal_plan`). The paper has no counterpart: Lemma 11
  (`lemma:chorus-termination`) takes every correct validator to
  participate. The premises are those of `Chorus.timed_termination` with
  one replaced: "participates by `t`" becomes the weaker "participates or
  has declined by `t`" (`AllParticipateOrDeclineBy`). Declining need not be
  synchronized. Hypotheses: as for `Chorus.timed_termination`;
  **`Chorus.timed_finalization_atMvba`** is the claim at the system's MVBA
  (`FinalizationClaimAtMvba`). The proof splits on whether a correct
  validator participates by `X = max(t, GST) + 2Δ + 4δ`: if one does, all do
  by `X + Δ` and `Chorus.timed_termination` applies from there; if none
  does, the next row finalizes the slot empty by `X`
* **`Chorus.timed_empty_termination`** ([Chorus/Finalization.lean](Cadence/Chorus/Finalization.lean)) —
  **Empty termination with a deadline** (`TimedEmptyTerminationClaim`): if
  every correct validator has declined by `t` and none participates up to
  `X = max(t, GST) + 2Δ + 4δ` (`Chorus.Lempty`; `2Δ` at `δ = 0`,
  `Chorus.Lempty_paper`), every correct validator finalizes the empty vector
  by `X`. For **every** `n = 3f+1`, at every configuration. The premises:
  (Δδ-justice) (`TimedJustice`) and no abandonment before finalizing. Neither
  the phase timers nor the MVBA nor the bridge is a premise. Each validator
  forms its own `⊥` commit certificate from the commit votes and commits on
  it, a local read; a correct validator that finalized early, and may have
  abandoned, is covered by totality's chain (`Chorus.totality_from`)
* **`Chorus.timedFinalization_premises_satisfiable`**
  ([Chorus/FinalizationWitness.lean](Cadence/Chorus/FinalizationWitness.lean)) —
  **the two claims above are not vacuous**: one concrete model (four
  validators, one Byzantine, one proposer, clock `ℕ`, `Δ = 1`, `δ = 0`) and
  one timed run, in which the three correct validators decline at the
  deadline and finalize the proposer's `⊥` entry on the fast path, meet
  every premise of `FinalizationClaimAtMvba` at once, and every premise of
  `TimedEmptyTerminationClaim`. The run is checked to be an instance of
  both proven claims. It exercises the case in which nobody participates;
  the run of [Chorus/Witness.lean](Cadence/Chorus/Witness.lean), in which
  everyone participates, is checked there to be an instance of the first
  claim as well.
  **`Chorus.totality_premises_satisfiable_declined`** (same file) — the same
  run meets every premise of `TotalityClaim`, declining synchronized within
  `Δ` among them, with a correct validator that finalizes having declined
  and not participated; the run is checked to be an instance of
  `Chorus.totality` there
* **`Chorus.termination_premises_satisfiable`,
  `Chorus.timedTermination_premises_satisfiable`,
  `Chorus.totality_premises_satisfiable`**
  ([Chorus/Witness.lean](Cadence/Chorus/Witness.lean)) — **the Chorus
  liveness claims are not vacuous**: one concrete model (four validators,
  one Byzantine and silent, one proposer, clock `ℕ`, `Δ = 1`, `δ = 0`) and
  one run, in which everyone finalizes on the fast path and then abandons,
  meet every premise of `Chorus.termination` at once, every premise of the
  timed claim at the system's MVBA (`TimedTerminationClaimAtMvba`), and every premise of
  `TotalityClaim` together with its antecedent. All three claims are
  proven (`Chorus.termination`, `Chorus.timed_termination_atMvba`,
  `Chorus.totality`), and the run is checked to be an instance of each.
  [docs/Premises.md](docs/Premises.md) lists the premises one by one
* **`FixedSchedule.orchestratorSafety`** ([FixedSchedule/Compose.lean](Cadence/FixedSchedule/Compose.lean)) —
  the gate ⊨ `OrchestratorSafety` — the state-level fragment of the
  slot-scheduling module contract (no slot skipped, `no_skip`, from which
  open-prefix agreement follows as a theorem of the class,
  `OrchestratorSafety.open_prefix_agreement`; Monotonicity; Integrity's
  at-most-once half and its timing half; the observables' monotonicity and
  frames), every field proven from the gate model's own transition system
  ([FixedSchedule.lean](Cadence/FixedSchedule.lean)), for every
  configuration; the object the glue consumes as its `orch` constraint
* **`FixedSchedule.orchestrator_of_temporal`** ([FixedSchedule/Compose.lean](Cadence/FixedSchedule/Compose.lean)) —
  given an instance of `OrchestratorTemporal` **at the proven fragment** —
  Totality, `B`-Boundedness, `Λ`-Recovery and the admissible-run model —
  the gate is a full `Orchestrator`
* **`FixedSchedule.gateFull`** ([FixedSchedule/Temporal.lean](Cadence/FixedSchedule/Temporal.lean)) —
  **the gate ⊨ `Orchestrator`, the whole contract**
  ([FixedSchedule.md](docs/FixedSchedule.md) §3), at numbered slots: the
  proven temporal level **`FixedSchedule.gateTemporal`** joined with the
  fragment, which comes back out by `rfl`
  (`FixedSchedule.gateFull_toSafety`). Every field of
  `OrchestratorTemporal` is proven: Totality from
  `FixedSchedule.totality_eventual`, `B`-Boundedness from
  `FixedSchedule.boundedness`, `Λ`-Recovery from `FixedSchedule.recovery`,
  the clock from `ClockAgrees`. Its `Admissible` is `Sync`, the claims' run
  premises (punctual openings and one clock), by name; `admissible_exists`
  is the eager run, in which every correct validator opens each slot at its
  starting time and completes it at once. **`FixedSchedule.gateWithTotality`**
  adds `d`-Totality from `FixedSchedule.totality`. The constants are pinned
  by `rfl`: `𝓑 = B` (`FixedSchedule.gateTemporal_bound`), `𝓡 = Λ`
  (`FixedSchedule.gateTemporal_recovery_time`), the caller's `d`, `Δ` and
  `Λ` (`FixedSchedule.gateTemporal_caller`) and `d_tot = d`
  (`FixedSchedule.gateWithTotality_d_tot`). Hypotheses, each by its name:
  numbered slots, finitely many validators, a linearly ordered time with an
  ordered addition, the gate `B` slots wide (`GateWidth B`) with `1 ≤ B`,
  `0 ≤ d`, starting times `τ ≥ 0` apart from `start₀` (`StartTimes start₀
  τ`), the run not beginning after slot 1 starts (`GenesisBeforeStart`),
  unbounded starting times (`StartsUnbounded`) and the parameter
  assumption `Δ + Λ ≤ B • τ`. **`FixedSchedule.gateFullArch`** discharges
  `StartsUnbounded` over an Archimedean time with `τ > 0` and slot 1
  starting at or after `0` (`FixedSchedule.startsUnbounded_of_startTimes`)
* **`FixedSchedule.boundedness`** ([FixedSchedule/Boundedness.lean](Cadence/FixedSchedule/Boundedness.lean)) —
  **`B`-Boundedness** ([FixedSchedule.md](docs/FixedSchedule.md) §4.2,
  `BoundednessClaim`): at every reachable state, an opened, uncompleted slot
  of a correct validator has fewer than `B` opened slots above it, for a
  gate `B` slots wide. A state property of the gate alone
* **`FixedSchedule.totality`** ([FixedSchedule/Induction.lean](Cadence/FixedSchedule/Induction.lean)) —
  **`d`-synchronized openings** ([FixedSchedule.md](docs/FixedSchedule.md)
  §4.3, `TotalityClaim`): once a correct validator opens slot `s` at `t`,
  every correct validator opens it by `max(t, GST) + d`. The premises: the
  run premises (`Sync`), the gate's width with `1 ≤ B`, `0 ≤ d`, and the
  caller's (R-tot) at `d`. The proof is an induction on the slot number
  (`FixedSchedule.open_sync`). It is the contract's `totality` in
  `FixedSchedule.gateWithTotality`
* **`FixedSchedule.completion`** ([FixedSchedule/Induction.lean](Cadence/FixedSchedule/Induction.lean)) —
  **every slot is opened and completed on the schedule**
  ([FixedSchedule.md](docs/FixedSchedule.md) §4.4, `CompletionClaim`): every
  correct validator has opened and completed every slot `s` by `T_s + Λ`,
  `T_s = max(GST, start(s) + Δ)`. The premises: Totality's, monotone
  starting times, the run not beginning after slot 1 starts, and the
  caller's (R-fin) at `d`, `Δ`, `Λ`. Stronger than any field of the
  contract, so a theorem of its own
* **`FixedSchedule.recovery`** ([FixedSchedule/Induction.lean](Cadence/FixedSchedule/Induction.lean)) —
  **`Λ`-Recovery** ([FixedSchedule.md](docs/FixedSchedule.md) §4.4,
  `RecoveryClaim`): every slot whose starting time is at least `GST + Λ` is
  opened by every correct validator by its starting time. The premises:
  Completion's, with τ-spaced starting times and the parameter assumption
  `Δ + Λ ≤ B • τ`. From the opening bound for every slot,
  `max(start(s), GST + Λ)` (`FixedSchedule.opened_by`). It is the contract's
  `recovery` in `FixedSchedule.gateTemporal`
* **`FixedSchedule.Witness.premises_satisfiable`** ([FixedSchedule/Witness.lean](Cadence/FixedSchedule/Witness.lean)) —
  **the gate's claims are not vacuous**: one model (four validators, one
  Byzantine, slot `s` starting at `5s`, a gate two slots wide, `GST = 3`)
  and one run, the eager run, meet every premise of the four claims above
  at once, the caller's (R-tot) and (R-fin) included
  (`FixedSchedule.Witness.recovery_applies` shows Recovery's antecedent
  holds in it). [docs/Premises.md](docs/Premises.md) lists the premises
* **`Cadence.positional_log_safety`** ([Composition.lean](Cadence/Composition.lean)) — MCP
  Safety in the paper's positional form — two correct validators never
  disagree on the log entry at a given position — for the glue over *any*
  orchestrator and slot consensus satisfying the two `…Safety` contracts
* **`Cadence.system_positional_log_safety`** ([System.lean](Cadence/System.lean)) — the
  same, **for the composed system**: the glue running the gate's and
  Chorus's own transition systems, Chorus running the `Mvba` model's as its
  MVBA (`Mvba.mvbaSafety` fills Chorus's class constraint; its full
  contract is proven, `Mvba.mvbaFull` below). No contract hypothesis is
  left: what is assumed is the three modules' configurations and that the
  gate and Chorus agree on who is Byzantine
* **`Cadence.system_log_gapless`** ([System.lean](Cadence/System.lean)) —
  **no gap in a correct log, for the composed system**, under the same
  hypotheses: a correct validator whose log holds slot `s` holds every slot
  below it (the glue's `safety [log_gapless]`). With the row above, MCP
  Safety on a fixed schedule ([FixedSchedule.md](docs/FixedSchedule.md) §3):
  two correct logs agree position by position, and neither skips a slot
* **`Cadence.system_run_positional_log_safety`** ([Blocks.lean](Cadence/Blocks.lean)) —
  **MCP Safety as Definition 1 (`def:safety`) states it, for the composed
  system**: in one run, the log of a correct validator at one time and the
  log of another correct validator at any other time agree position by
  position. The two rows above compare two logs at one state; this one
  compares two times of a run, from the same two invariants and the fact
  that an appended vector stays appended. Same hypotheses as
  `Cadence.system_positional_log_safety`;
  **`Cadence.run_positional_log_safety`** is the same for the glue over any
  contract instances
* **`Cadence.system_positional_block_safety`,
  `Cadence.system_run_positional_block_safety`**
  ([Blocks.lean](Cadence/Blocks.lean)) — **blocks agree, for the composed
  system** ([FixedSchedule.md](docs/FixedSchedule.md) §2.7). A block is a
  slot whose certified entries are not all `⊥` (`Cadence.IsBlock`, on the
  slot-consensus contract's `includes`; at Chorus's instance a vector with
  an entry that is not `⊥`, `Cadence.chorusInstance_isBlock_iff`), and a
  validator's blocks are its log filtered to them (`Cadence.blocks`),
  numbered by position. Two correct validators' block lists agree position
  by position, at one state and across two times of a run, under the
  hypotheses of `Cadence.system_positional_log_safety`. For the glue over
  any contract instances: **`Cadence.positional_block_safety`** and
  **`Cadence.run_positional_block_safety`**
* **`Cadence.system_run_block_number_agree`**
  ([Blocks.lean](Cadence/Blocks.lean)) — **a block has one number, for the
  composed system**: in one run, a slot that is a block of a correct
  validator at one time and of another correct validator at any other time
  has the same number in both, with the same vector. Same hypotheses as
  `Cadence.system_run_positional_block_safety`. For the glue over any
  contract instances: **`Cadence.run_block_number_agree`**, and
  **`Cadence.block_number_agree`**, the same at one state
* **`Composed.corollary4`** ([Composed/Corollary4.lean](Cadence/Composed/Corollary4.lean)) —
  **Corollary 4 (`cor:chorus-correctness-within-cadence`) on a fixed
  schedule** (`Composed.Corollary4Claim`): in every composed run that meets
  the timing model (`Composed.SysSync`), every slot's Chorus meets every
  condition its timed contract takes from its caller: participation and
  declining each synchronized within `Δ`, no abandonment before
  finalizing (C1), no start before the deadline less `Δ` (C2), and
  participation or decline by `T_s = max(GST, D_s)`. Every one of them is a
  theorem about the composed run, none a premise. So Chorus's contract
  holds of every slot with no caller premise left: finalization by
  `T_s + Λ` (**`Composed.corollary4_finalization`**), `ℓ`-Termination
  (`Composed.corollary4_bounded_termination`), `d_tot`-Totality
  (`Composed.corollary4_totality`) and Termination
  (`Composed.corollary4_termination`). The gate's two caller conditions
  are discharged the same way, from Chorus's theorems through the glue:
  (R-tot) (**`Composed.caller_totality`**) and (R-fin)
  (**`Composed.caller_finalization`**). The premises are the composed
  system's configuration and its run model, each by name
  ([docs/Premises.md](docs/Premises.md) §0): one fault pattern with
  `n = 3f + 1`, Chorus's configuration with (A-leader-rotation-k) and a
  proposer per slot, the schedule (`Composed.GateSchedule`: one `Δ`,
  `δ = 0`, each deadline `Δ` after its slot's start), the gate `B` slots
  wide with starting times `τ` apart, and `SysSync`: the glue's handlers
  on time, the gate's timing model, and Chorus's timing model on every slot
  a correct validator participates in or has declined
* **`Composed.boundedConcurrency`** ([Composed/Concurrency.lean](Cadence/Composed/Concurrency.lean)) —
  **Lemma 5 (`lemma:cadence-bounded-concurrency`) at `𝓑 = B`**
  (`Composed.BoundedConcurrencyClaim`): at every reachable state of the
  composed system, no correct validator participates in `B + 1` slot
  instances it has not abandoned. Its one premise is the gate's width
* **`Composed.liveness`** ([Composed/Liveness.lean](Cadence/Composed/Liveness.lean)) —
  **Liveness (Definition 2 (`def:liveness`)) on a fixed schedule**
  (`Composed.LivenessClaim`): every slot `s` has a vector of slot `s` in
  every correct validator's log by `T_s + Λ`. The premises: Corollary 4's,
  and the run not beginning after slot 1 starts. No parameter assumption:
  a declined slot still finalizes
* **`Composed.recovery`** ([Composed/Liveness.lean](Cadence/Composed/Liveness.lean)) —
  **`Λ`-Recovery** (`Composed.RecoveryClaim`; the paper's counterpart is
  Lemma 16 (`lemma:conductor-recovery`), at `2Wτ`): every slot starting at
  least `Λ` after GST is opened, and participated in, by every correct
  validator by its starting time. The premises: Liveness's, and the one
  parameter assumption `Δ + Λ ≤ B • τ`
* **`Composed.censorship`** ([Composed/Censorship.lean](Cadence/Composed/Censorship.lean)) —
  **censorship resistance (Definition 3 (`def:censorship-resistance`))
  with `c = Λ`** (`Composed.CensorshipClaim`): for every slot starting at
  least `Λ` after GST and every correct proposer of it, the proposer
  proposes some `P`, and every correct validator appends by `T_s + Λ` a
  vector of the slot that holds `P` for that proposer. The premises:
  Recovery's, a proposal to make, and (P-incl), the paper's "by the
  deadline" read inclusively, on every started slot (`Composed.SlotInclusive`)
* **`Composed.block_censorship`** ([Composed/Blocks.lean](Cadence/Composed/Blocks.lean)) —
  **censorship resistance at the level of blocks**: from `GST + Λ`, every
  slot with a correct proposer is a block in every correct validator's log
  by `T_s + Λ`. The premises of `Composed.censorship`, and none more. There
  is no block-level Liveness: a slot every correct validator declines
  finalizes the empty vector, which is not a block
* **`Composed.Witness.corollary4_premises_satisfiable`,
  `Composed.Witness.boundedConcurrency_premises_satisfiable`,
  `Composed.Witness.liveness_premises_satisfiable`,
  `Composed.Witness.recovery_premises_satisfiable`,
  `Composed.Witness.censorship_premises_satisfiable`,
  `Composed.Witness.gate_premises_satisfiable`**
  ([Composed/Witness.lean](Cadence/Composed/Witness.lean)) — **the composed
  claims are not vacuous**: one model of the whole composed system (four
  validators, one Byzantine and silent, one proposer, `Δ = τ = 1`, `δ = 0`,
  so `Λ = 32`, a gate `33` slots wide, GST `0`) and one run, in which every
  slot is opened at its start and finalized on the fast path, meet every
  premise of each of the five claims above at once, and on the gate's part
  of the same run every premise of the gate's own claims, its caller
  conditions included. Each proven claim is applied to the model there;
  Recovery's antecedent holds from slot `32` on
  (`Composed.Witness.recovery_applies`). No correct validator declines in
  this run; declining is exercised slot by slot by Chorus's witnesses above
* **`Cadence.Batching.batching`** ([Batching.lean](Cadence/Batching.lean)) —
  **range messages deliver as the per-slot messages they stand for**
  ([FixedSchedule.md](docs/FixedSchedule.md) §2.6): if a sender's per-slot
  messages go on the wire alone or inside ranges, each range standing only
  for messages already sent and every message going out when it is sent
  (`Batching.Encodes`), over a network that delivers only what was sent and
  within `Δ` after GST, a receiver holds each per-slot message no earlier
  than it is sent and within `Δ` of the later of that time and GST. The
  fixed schedule's rule, which extends a range as deadlines pass, is such an
  encoding (**`Cadence.Batching.encodes_of_extending`**), and
  **`Cadence.Batching.premises_satisfiable`** is one model of the premises.
  It is the support of the paragraph on range messages in the network
  abstraction's soundness argument ([ChorusDesign.md](docs/ChorusDesign.md)
  §3.2); its premises are [docs/Premises.md](docs/Premises.md) §11
* **`Composed.decline_window`, `Composed.decline_votes_delivered`**
  ([Composed/Batching.lean](Cadence/Composed/Batching.lean)) — **the
  declines of a composed run**: in a run that meets the timing model, a
  correct validator's decline of `s` is recorded at a time `t` with
  `D_s ≤ t ≤ max(GST, D_s)`, and, under the batching lemma's premises, a
  receiver holds its decline vote of `s` by `max(GST, D_s) + Δ`
* **`FallbackReceipt.invariants_of_reachable`**
  ([FallbackReceipt/Certify.lean](Cadence/FallbackReceipt/Certify.lean)) — every reachable state of the
  fallback receipt/propose layer satisfies its declared invariants
* **`FallbackReceipt.build_totality_of_reachable`**
  ([FallbackReceipt/Totality.lean](Cadence/FallbackReceipt/Totality.lean)) — an honest validator can always
  build a *valid* fallback meta-block, for **every** `n = 3f+1`
* **`Mvba.invariants_of_reachable`** ([Mvba/Certify.lean](Cadence/Mvba/Certify.lean)) — every
  reachable state of the leader-based MVBA instantiation ([Mvba.lean](Cadence/Mvba.lean)
  — the protocol of the paper repository's *internal supplement*, part of
  the paper target) satisfies all its declared safety properties and invariants
* **`Mvba.reachable_agreement`, `Mvba.reachable_integrity`,
  `Mvba.reachable_external_validity`** ([Mvba/Certify.lean](Cadence/Mvba/Certify.lean)) — the
  three safety properties of Module 3 (`mod:mvba`) at every reachable state — Supplement, Theorem 1 (`thm:agreement`) at the entries level, integrity (a correct
  validator decides at most once), Supplement, Lemma 9 (`lem:external-validity`)
* **`Mvba.mvbaFull`** ([Mvba/Temporal.lean](Cadence/Mvba/Temporal.lean)) — **Mvba ⊨ `MVBA`,
  the whole contract**, and the MVBA the composed system runs: its safety
  fragment is by `rfl` `Mvba.mvbaSafety`, the instance [System.lean](Cadence/System.lean)
  plugs into Chorus (`Mvba.mvbaFull_toSafety`). It joins the two rows
  below through `mvba_of_temporal`
* **`Mvba.mvbaSafety`** ([Mvba/Compose.lean](Cadence/Mvba/Compose.lean)) — Mvba ⊨ `MVBASafety` —
  the state-level fragment of the paper's MVBA module contract (agreement,
  integrity, external validity, the monotonicity of `decided`, the inputs,
  their observables and one-step Quiescence), every field proven from the
  model's own transition system ([MvbaPlan.md](docs/MvbaPlan.md) §6)
* **`Mvba.mvbaTemporal`** ([Mvba/Temporal.lean](Cadence/Mvba/Temporal.lean)) — **Mvba ⊨
  `MVBATemporal`**: `ℓ_MVBA`-Termination with an explicit `ℓ`, the
  supplement's `O(fΔ)` at `k = f + 1`. If every correct validator proposes a
  valid value by `t` and none abandons early, every correct validator
  decides by `max(t, GST) + ℓ`, in every admissible run. The admissible runs
  are those with a labelling satisfying the timing model of
  [Mvba/Schedule.lean](Cadence/Mvba/Schedule.lean): bounded weak fairness after GST under the
  supplement's network — a local step within `δ`, a message sent at or
  after GST by a correct validator and retained within `Δ`, a
  retransmitted one (timeouts, `ViewTC_i`, a decided `CommitQC`) within
  `Δ + ρ` — a punctual view timer, and availability within `Δ_sync`. Such runs exist (`Mvba.admissible_exists`). Termination is
  `Mvba.timed_termination`, from `Mvba.bounded_termination`
  ([Mvba/BoundedTermination.lean](Cadence/Mvba/BoundedTermination.lean)). No field is weakened. The
  hypotheses, none of them an axiom:
  * finitely many validators (`Fintype node`);
  * `ByzNodeSetHonestQuorum` (a supermajority of correct validators) and
    `ViewOrderEnum`;
  * (A-leader-rotation-k), `LeaderRotation`: a correct leader in every `k`
    consecutive views;
  * a schedule whose timeout is capped and eventually exceeds the chain's
    latency (`Schedule`);
  * a time theory that is a cancellative, Archimedean, linearly ordered
    monoid.
* **`Mvba.termination`** ([Mvba/Liveness.lean](Cadence/Mvba/Liveness.lean)) — **the same
  statement, untimed**: every correct validator eventually decides. Its
  premises are fair scheduling for correct senders, the supplement's caller
  conditions (all correct validators propose, none is abandoned before
  deciding, and a correct validator's decided certificate is handed on,
  (F-relay)), (F-avail), and (A-viewsync): the view timer stated as ordering
  constraints (timers do fire; the good view's timer waits for a correct
  validator's decision), so the theorem reads
  *given enough time, the protocol decides*. The timed premises imply
  (A-viewsync) (`Mvba.aViewSync_of_sync`). Hypotheses: finitely many
  validators, `ByzNodeSetHonestQuorum`, `ViewOrderEnum`. `FJustice` is
  weak fairness over plain enabledness. Every fair action of the model
  fires once (`Mvba.enabledMove_of_enabled`,
  [Mvba/Liveness.lean](Cadence/Mvba/Liveness.lean)), so this is the same
  premise as weak fairness over state-changing steps
  (`Mvba.fJustice_iff_move`; `Mvba.boundedFair_iff_move` and
  `Mvba.boundedFairWhile_iff_move` for the timed clauses). [Liveness.md](docs/Liveness.md)
  §2.1 explains the premise in short
* **`Mvba.timedTermination_premises_satisfiable`,
  `Mvba.termination_premises_satisfiable`** ([Mvba/Witness.lean](Cadence/Mvba/Witness.lean)) — **the
  two rows above are not vacuous**: one concrete model (four validators, one
  Byzantine, clock `ℕ`, the paper's fixed timeout) and one run meet every
  premise of `Mvba.timed_termination` at once, and the same run meets every
  premise of `Mvba.termination`. [docs/Premises.md](docs/Premises.md)
  lists the premises one by one

Two further build-checked claims are pinned where they are made, because
their form is not an axiom footprint:

* **Completeness of the per-VC evidence.** `#veil_status Chorus` (in
  [Chorus/Certify.lean](Cadence/Chorus/Certify.lean)), `#veil_status FallbackReceipt` (in
  [FallbackReceipt/Certify.lean](Cadence/FallbackReceipt/Certify.lean)) and `#veil_status Mvba` (in
  [Mvba/Certify.lean](Cadence/Mvba/Certify.lean)) walk each model's registry of
  verification conditions and report, per condition, whether a real,
  statement-matching, kernel-checked theorem is in scope. All three are
  pinned at every condition real, over the three standard axioms. That is the claim "nothing here is stubbed", as a command rather
  than as prose.
* **The MVBA's lock check is load-bearing.** [Mvba/NoLock.lean](Cadence/Mvba/NoLock.lean)
  pins the model checker's *counterexample* to the MVBA instantiation with
  the `Pre-Prepare` handler's lock check removed — two correct validators
  deciding different vectors — found on a restriction of that mutant every
  run of which is a run of the mutant. It is the mutation test of the
  instantiation's invariants: they are not merely true but needed. That
  file builds only if the violation is still found, verbatim.

## What this module does not import

The model-conformance monitor ([Cadence/Monitor](Cadence/Monitor)) is a separate concern — it
checks whether a real implementation trace is *simulated by* the model, which
is neither a proof nor part of any theorem's trust base. Its modules each
carry a `main` for `lean --run`, so they cannot share one import closure;
`lake build` still elaborates them. See [docs/Monitor.md](docs/Monitor.md).

## The trust base, re-derived

Each pin below is a `#guard_msgs` guard around Lean's own `#print axioms`:
the build fails unless the theorem depends on *exactly* `propext`,
`Classical.choice` and `Quot.sound` — the three standard axioms of Lean's
classical logic, and nothing else — or, for the few results whose proofs
need less, on exactly the subset its pin names. In particular **no** `sorryAx` (which is
what an admitted or stubbed proof shows up as) and no project-specific axiom.

The same pins are made at each result's own site; repeating them here is
deliberate, so that an auditor can read the whole trust base off one page.
Anyone can re-derive them by hand: drop the `#guard_msgs in` line and run
`#print axioms <name>` in a scratch file importing this module.

Note what these pins do *and do not* say. They say: the theorem's proof term
is complete and kernel-checked from Lean's axioms. They do **not** say that
the *statement* is the right one — that the model faithfully formalises the
protocol, and that the assumptions the statements are conditioned on are
sound, is the part an auditor has to read: the premises are
[docs/Premises.md](docs/Premises.md), and everything else is inventoried in
[docs/Architecture.md](docs/Architecture.md) §4.
-/

/--
info: 'Chorus.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.invariants_of_reachable

/--
info: 'Chorus.slotConsensusSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.slotConsensusSafety

/--
info: 'Chorus.slotConsensus_of_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.slotConsensus_of_temporal

/--
info: 'Chorus.local_committed_pos_implies_key_released' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.local_committed_pos_implies_key_released

/--
info: 'Chorus.evidence_pigeonhole_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.evidence_pigeonhole_of_reachable

/--
info: 'Chorus.fbcert_of_honest_fallback_votes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.fbcert_of_honest_fallback_votes

/--
info: 'Chorus.fbcommitqc_of_honest_commit_votes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.fbcommitqc_of_honest_commit_votes

/--
info: 'Chorus.commitqc_of_honest_fast_dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.commitqc_of_honest_fast_dominant

/--
info: 'Chorus.progress_dichotomy_of_saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.progress_dichotomy_of_saturation

/--
info: 'Chorus.build_totality_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.build_totality_of_reachable

/--
info: 'Chorus.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.termination

/--
info: 'Chorus.empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.empty_termination

/--
info: 'Chorus.empty_termination_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.empty_termination_premises_satisfiable

/--
info: 'Chorus.timed_finalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_finalization

/--
info: 'Chorus.timed_finalization_atMvba' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_finalization_atMvba

/--
info: 'Chorus.timed_empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_empty_termination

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

/-- info: 'Chorus.Lfinal_paper' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Chorus.Lfinal_paper

/-- info: 'Chorus.Lfinal_plan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Chorus.Lfinal_plan

/--
info: 'Chorus.totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.totality

/--
info: 'Chorus.totality_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.totality_paper

/--
info: 'Chorus.within_all_voted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_all_voted

/--
info: 'Chorus.within_all_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_all_saturated

/--
info: 'Chorus.correctTrigger_of_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.correctTrigger_of_saturated

/--
info: 'Chorus.within_complete_fast_metablock_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_complete_fast_metablock_by

/--
info: 'Chorus.within_input_of_fbcert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_input_of_fbcert

/--
info: 'Chorus.within_proposal_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_proposal_recorded

/--
info: 'Chorus.within_all_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_all_input

/--
info: 'Chorus.within_all_decided' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_all_decided

/--
info: 'Chorus.within_finalized_late' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_finalized_late

/--
info: 'Chorus.timed_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_termination

/--
info: 'Chorus.timed_termination_atMvba' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_termination_atMvba

/--
info: 'Chorus.availWithin_of_timedJustice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.availWithin_of_timedJustice

/--
info: 'Chorus.relayedWhileActive_of_timedJustice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.relayedWhileActive_of_timedJustice

/--
info: 'Chorus.timed_termination_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_termination_tight

/--
info: 'Chorus.timed_termination_tight_atMvba' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_termination_tight_atMvba

/--
info: 'Chorus.own_sent_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.own_sent_new

/--
info: 'Chorus.sent_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.sent_new

/--
info: 'Chorus.nonparticipant_sent_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.nonparticipant_sent_new

/--
info: 'Chorus.admissible_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.admissible_exists

/--
info: 'Chorus.chorusTemporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.chorusTemporal

/--
info: 'Chorus.chorusWithTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.chorusWithTotality

/--
info: 'Chorus.slotConsensusFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.slotConsensusFull

/--
info: 'Chorus.slotConsensusFull_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.slotConsensusFull_toSafety

/--
info: 'Chorus.chorusWithTotality_ℓ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.chorusWithTotality_ℓ

/--
info: 'Chorus.chorusWithTotality_d_tot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.chorusWithTotality_d_tot

/--
info: 'Chorus.chorusWithTotality_Λ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.chorusWithTotality_Λ

/--
info: 'Chorus.chorusWithTotality_Λ_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.chorusWithTotality_Λ_paper

/--
info: 'Chorus.within_input_of_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_input_of_fast

/--
info: 'Chorus.justice_enabledMove' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.justice_enabledMove

/--
info: 'Chorus.fJustice_iff_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.fJustice_iff_move

/--
info: 'Chorus.termination_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.termination_premises_satisfiable

/--
info: 'Chorus.timedTermination_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timedTermination_premises_satisfiable

/--
info: 'Chorus.totality_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.totality_premises_satisfiable

/--
info: 'FixedSchedule.orchestratorSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.orchestratorSafety

/--
info: 'FixedSchedule.orchestrator_of_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.orchestrator_of_temporal

/--
info: 'FixedSchedule.orchestrator_of_temporal_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.orchestrator_of_temporal_toSafety

/--
info: 'FixedSchedule.boundedness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.boundedness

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

/--
info: 'FixedSchedule.admissible_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.admissible_exists

/-- info: 'FixedSchedule.startsUnbounded_of_startTimes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FixedSchedule.startsUnbounded_of_startTimes

/--
info: 'FixedSchedule.gateTemporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateTemporal

/--
info: 'FixedSchedule.gateWithTotality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateWithTotality

/--
info: 'FixedSchedule.gateFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateFull

/--
info: 'FixedSchedule.gateFull_toSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateFull_toSafety

/--
info: 'FixedSchedule.gateTemporal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateTemporal_bound

/--
info: 'FixedSchedule.gateTemporal_recovery_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateTemporal_recovery_time

/--
info: 'FixedSchedule.gateTemporal_caller' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateTemporal_caller

/--
info: 'FixedSchedule.gateWithTotality_d_tot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateWithTotality_d_tot

/--
info: 'FixedSchedule.gateFullArch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.gateFullArch

/--
info: 'FixedSchedule.Witness.premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.Witness.premises_satisfiable

/--
info: 'FixedSchedule.Witness.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FixedSchedule.Witness.recovery_applies

/--
info: 'Cadence.positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.positional_log_safety

/--
info: 'Cadence.system_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_positional_log_safety

/--
info: 'Cadence.system_log_gapless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_log_gapless

/--
info: 'Cadence.run_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.run_positional_log_safety

/--
info: 'Cadence.system_run_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_run_positional_log_safety

/--
info: 'Cadence.positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.positional_block_safety

/--
info: 'Cadence.run_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.run_positional_block_safety

/--
info: 'Cadence.block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.block_number_agree

/--
info: 'Cadence.run_block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.run_block_number_agree

/--
info: 'Cadence.chorusInstance_isBlock_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.chorusInstance_isBlock_iff

/--
info: 'Cadence.system_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_positional_block_safety

/--
info: 'Cadence.system_run_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_run_positional_block_safety

/--
info: 'Cadence.system_run_block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_run_block_number_agree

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

/--
info: 'Composed.boundedConcurrency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.boundedConcurrency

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

/--
info: 'Composed.censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.censorship

/--
info: 'Composed.block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.block_censorship

/--
info: 'Composed.Witness.corollary4_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.corollary4_premises_satisfiable

/--
info: 'Composed.Witness.boundedConcurrency_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.boundedConcurrency_premises_satisfiable

/--
info: 'Composed.Witness.liveness_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.liveness_premises_satisfiable

/--
info: 'Composed.Witness.recovery_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.recovery_premises_satisfiable

/--
info: 'Composed.Witness.censorship_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.censorship_premises_satisfiable

/--
info: 'Composed.Witness.gate_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.gate_premises_satisfiable

/--
info: 'Composed.Witness.recovery_applies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.Witness.recovery_applies

/-- info: 'Cadence.Batching.batching' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cadence.Batching.batching

/-- info: 'Cadence.Batching.encodes_of_extending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cadence.Batching.encodes_of_extending

/-- info: 'Cadence.Batching.premises_satisfiable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cadence.Batching.premises_satisfiable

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

/--
info: 'FallbackReceipt.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FallbackReceipt.invariants_of_reachable

/--
info: 'FallbackReceipt.build_totality_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FallbackReceipt.build_totality_of_reachable

/--
info: 'Mvba.invariants_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.invariants_of_reachable

/--
info: 'Mvba.reachable_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.reachable_agreement

/--
info: 'Mvba.reachable_integrity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.reachable_integrity

/--
info: 'Mvba.reachable_external_validity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.reachable_external_validity

/--
info: 'Mvba.mvbaSafety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.mvbaSafety

/--
info: 'Mvba.mvba_of_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.mvba_of_temporal

/--
info: 'Mvba.termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.termination

/--
info: 'Mvba.enabledMove_of_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.enabledMove_of_enabled

/--
info: 'Mvba.fJustice_iff_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.fJustice_iff_move

/--
info: 'Mvba.boundedFair_iff_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.boundedFair_iff_move

/--
info: 'Mvba.boundedFairWhile_iff_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.boundedFairWhile_iff_move

/--
info: 'Mvba.mvbaTemporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.mvbaTemporal

/--
info: 'Mvba.timed_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.timed_termination

/--
info: 'Mvba.admissible_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.admissible_exists

/--
info: 'Mvba.bounded_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.bounded_termination

/--
info: 'Mvba.aViewSync_of_sync' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.aViewSync_of_sync

/--
info: 'Mvba.mvbaFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.mvbaFull

/--
info: 'Mvba.timedTermination_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.timedTermination_premises_satisfiable

/--
info: 'Mvba.termination_premises_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mvba.termination_premises_satisfiable
