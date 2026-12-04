# Cadence on a fixed schedule — the protocol change and the formalization plan

**Status: a proposal, with its formalization complete and in review.** §9
lists the stages. The composed protocol's safety and its timed properties
are proven for the change: the per-slot model and the gate each under what
it assumes of the other, and the composed system with those assumptions
discharged inside the composition. One model of the composed system meets
the premises of the timed properties all at once. The blocks of §2.7 are a
view of the logs, with their agreement, and the range messages of §2.6 are
a paragraph of the network abstraction's soundness argument with a lemma
behind it. A composed run in which correct validators decline is open
(§9). [PaperAlignment.md](PaperAlignment.md) §0 states what the branch
corresponds to: the paper target outside the change, this document inside
it, with the list of the paper's statements the change replaces, restates
or drops. The rules
of §2 and the sketches of §4 have had four adversarial readings that were
not their author's: one of the rules, and three of the theorems against this
document, after O2, after C4 and after X5 (§9). The reading of the rules
found no execution that breaks safety. The reading after O2 found none that
breaks safety or violates what the orchestrator's theorems assume of the
per-slot consensus. The reading after C4 found arguments of this document
that no theorem stated; stage C5 proves them (§6). The reading after X5
found no break and two gaps: the composed run with declines above, and the
binding of the MVBA's validity to the instance's slot, which
[Premises.md](Premises.md) §5.1 documents, with a planned fix. Their other
findings are in the rules, sketches and theorems as they stand. None of the
readings checked the MVBA's internals.
Every bound here is at zero local-step latency, as the paper's are; §3 says
what that leaves out. The
branch `fixed-schedule` carries a change to the protocol of the paper: the
schedule of slot deadlines is fixed from genesis, the Conductor's agreement
step (the ACS) is removed, and a slot whose deadline passes before a
validator has opened it is *declined*. The models on this branch are the
paper's ([PaperAlignment.md](PaperAlignment.md) §0) except where the stages
of §6 have changed them; from stage X1 on, the gate is the orchestrator and
the Conductor is not part of the branch (§6, "What X1 removes"). `master`
keeps the paper's protocol.

The goal is a protocol that is simpler than the paper's and satisfies the
same properties or stronger ones. §3 says which is which, and names the three
statements of Module 1 that are weaker than the paper's while the properties
of the composed protocol are not.

This document is the authority on the rules and the claims, and the Lean
models state each rule in its exact form. An implementation has a companion
outside this repository, the hand-off document
`monad-mcp-cadence/docs/fixed-schedule-handoff.md` on branch
`lars/mcp/fixed-schedule` of the `category-labs/monad-bft` repository. It
points here for the rules, maps them onto the code and collects notes for the
implementation, range messages among them. It is informative: where it and
this document differ, this document holds.

## 1. In short

**The paper.** Slots have fixed deadlines, `τ` apart. The Conductor (Algorithm 7
(`algorithm:conductor`)) opens them window by window. For every window it runs
an agreement, the ACS (Module 4 (`mod:acs`)), on the slot at which the next
window starts. After a stall the windows resume at the present, and the slots
in between are never opened: they are *skipped*.

**The change.** Three rules replace the windows, the ACS and the skipping.

1. **The gate.** A validator opens slot `s` at its starting time, or later,
   once it has completed every slot up to `s − B`. This is all that is left of
   the orchestrator.
2. **Declining.** A validator that has not opened `s` when its deadline passes
   *declines* `s`: it votes `⊥` for every proposer of `s`. From then on it takes
   part in `s` only as far as an empty outcome needs: it counts votes, forms the
   all-`⊥` certificates, casts the commit vote for the empty outcome and
   finalizes it. It joins the rest of the slot's protocol, the fallback path
   included, when its gate reaches `s`.
3. **Range messages.** The decline votes and the empty commit votes of
   consecutive slots are sent under one signature each. A range message is an
   encoding of the per-slot messages; it decides nothing by itself.

**What it gives.** No agreement beside the per-slot consensus. No slot is
skipped, so the log has no gaps. At most `B` slots are open at a validator at
any time, and only an open slot can reach the fallback path. Every slot is
finalized within a constant of its deadline once the network is synchronous,
so recovery takes a constant number of message delays, fewer than the paper's.
The local work of catching up grows with the backlog (§3).

## 2. The change, rule by rule

Notation: `start(s)` is the starting time of slot `s`, `D_s = start(s) + Δ` its
deadline, `T_s = max(GST, D_s)`. A validator has *completed* `s` when the glue
has passed its finalization to the orchestrator.

### 2.1 The gate (replaces Algorithm 7 and Module 4)

One parameter, `B ≥ 1`. A correct validator opens slot `s` at the first time at
which all three hold:

* the time is at least `start(s)`;
* it has opened every smaller slot;
* it has completed every slot `s'` with `s' + B ≤ s`.

There are no windows, no ACS and no window certificates: the gate is the
whole rule for opening a slot.

### 2.2 Declining a slot (Module 1 gains an input)

Slot consensus, Module 1 (`mod:slotconsensus`), gains the input `decline()`
beside `participate()`, `abandon()` and `propose(P)`. The name is a working
name.

`decline()` is an input for a validator that is not participating and has not
abandoned the instance, after the slot's deadline; a validator that
participates votes by the paper's rule. A
validator that calls `decline()` signs `⊥` for every proposer of the slot and
broadcasts that vote. A *declined* validator that is not participating takes
these steps and no others:

* it receives votes and forms the all-`⊥` fast certificates, and it broadcasts
  the all-`⊥` fast meta-block it has formed, as every validator broadcasts its
  fast meta-block in the paper;
* it casts the fast commit vote for the all-`⊥` outcome;
* it forms the commit certificate for the all-`⊥` outcome from the commit
  votes, or adopts one it receives, broadcasts it, and finalizes.

Local processing of received messages is not among these steps. A validator
takes in the votes and certificates it receives whether or not it participates
or has declined, as it does in the paper's protocol; the list is of the steps
that send a message or finalize.

In the model these steps are rules per proposer, as all of its rules are: a
validator that has only declined can sign, certify, or adopt and re-broadcast
the `⊥` entry of one proposer while another proposer's entry is positive.
What it cannot do without participating is complete a vote or an outcome
that has a positive entry.

Every other step needs `participate()`: recording a proposal, a vote with a
positive entry, a commit vote or a decision with a positive entry, the fallback
vote, the MVBA. A declined validator may call `participate()` later; it then
continues from the state it is in, with its vote cast.

The broadcasts in the list are needed. Without the fast meta-block, validators
on the fallback path can lack an input for the MVBA; without the commit
certificate, a validator that finalized and abandoned leaves the others short
of a quorum.

Statements of Module 1 that change with it:

* **Quiescence** reads: a correct validator sends no message before it
  participates or declines, and none after it abandons. While it does not
  participate it sends only messages of the empty outcome: the `⊥` entries
  of its vote and the vote, the `⊥` entries of its fast commit vote and the
  commit vote, and `⊥` entries of the fast commit certificate. The second
  sentence is a theorem about the model (`Chorus.nonparticipant_sent_new`,
  [Chorus/Temporal.lean](../Cadence/Chorus/Temporal.lean)) and not part of
  the contract, whose messages are abstract.
* **Termination** keeps the paper's premise: every correct validator
  eventually participates. Declining does not replace it. One validator that
  declines and never participates can leave a slot with a positive vote, two
  `⊥` votes and no quorum on either path.
* **Empty termination** is new: if every correct validator declines and none
  participates before it has finalized, every correct validator finalizes
  the empty vector. The premise on participation has this form because the
  caller may participate in an instance once it has finalized (§2.5).
* **Totality** (Proposition 4 (`prop:chorus-totality`)) gains a caller
  premise, the counterpart for declining of Δ-synchronized participation
  (Definition 5 (`def:delta-synchronized-participation`)): once a correct
  validator declines, every correct validator participates or declines within
  `Δ`. A validator that does neither cannot follow a finalizer that declined.
  A caller that never declines meets the premise trivially.

Two rules that suggest themselves are ruled out by this section: sending a
range vote (§2.6) only for slots a validator has opened, and letting a range
of declined slots fall back to per-slot instances on a timeout. A decline
needs no opening, and a declined validator has no fallback step. §4.6 gives
the reason.

### 2.3 Recording a proposal needs participation

A correct validator records a proposal for voting only while it participates
and while the deadline has not passed. A chunk that arrives before the
validator participates is kept, and recorded when it participates if the
deadline has not passed; it is kept for recovering the proposal in any case.
The paper exempts chunk ingestion from participation ("chunks are ingested
on arrival", Appendix C.3 (`subsection:chorus-protocol-overview`)), and the
proof of Proposition 3 (`prop:honest-positive-entry`) uses the exemption. So
in the paper a validator that opens the slot after its deadline still votes
for every proposer whose chunk reached it before the deadline, and `⊥` for
the others. With the change it records no chunk before it participates, so
it votes `⊥` for every proposer; and a validator that declines holds no
recorded proposal, so its `⊥` vote is the vote this rule has it cast when it
opens the slot late.

The price is one premise. Proposal inclusion, as Module 1 states it and Lemma
10 (`lemma:chorus-proposal-inclusion`) proves it, holds for every way of
calling `participate()`. Here it needs that every correct validator
participates by the slot's starting time `D_s − Δ`, at which the proposer
sends its chunks; in particular no correct validator declines the slot. The
rule allows more than the premise asks: a validator that participates later,
up to the instant of the deadline, records what it has received by then, as
the paper's rule for the positive entry reads "at most the deadline". The
timed statement leaves that case out. A chunk is due `Δ` after the later of
its send and its recipient's participation, so for a validator that
participates inside the last `Δ` the record is not due before the deadline.
Inside Cadence the premise holds for every slot that is opened at its starting
time, which §4.4 shows is every slot from a constant after `GST`.

### 2.4 Decryption shares

A vote that is `⊥` in every entry is valid without a decryption share. A
positive entry counts only with its sender's share: a validator takes a
positive entry of a vote it receives, and counts one toward a positive
fallback entry, only once the sender's share has arrived. A validator sends
its share with its ordinary vote, or, if it declined, in the step in which it
participates, unless the instance has finalized at it or it has abandoned.
The release is atomic with `participate()`, so a validator that declined and
then participates never owes its share (the invariant
`[participating_voted_share]` in [Chorus.lean](../Cadence/Chorus.lean)).
§4.5 shows that every slot with a non-empty outcome still gets its shares.

### 2.5 The glue (Algorithm 1)

* **New rule.** When the deadline of `s` passes and the validator has not
  opened `s`, it calls `S[s].decline()`.
* **Unchanged.** On `open(s)` the validator calls `S[s].participate()`, and a
  finalization is passed on, and the instance abandoned, once the slot is
  opened (Algorithm 1, line 20 (`line:upon-finalize`)). For an instance that
  finalized while declined the two coincide: at the moment its gate opens the
  slot, the instance is participated in, the slot completed and the instance
  abandoned, in one step in which the instance sends nothing, and the gate
  moves on at once. Participation stays Δ-synchronized this way (Definition 5
  (`def:delta-synchronized-participation`)), which the bounds of Module 1
  assume. That the three calls are one step is a rule for implementations; the
  model admits the instance acting in between, and the properties hold either
  way. In a run in which it acts in between, a validator may send an MVBA
  proposal for a slot that finalized while it declined: once it participates
  it holds the complete all-`⊥` fast meta-block, and the MVBA proposal does
  not ask that the validator has not finalized. The cost after `GST` that
  §4.6 describes is that of an implementation that follows the one-step
  rule; bounded concurrency holds either way.
* **Removed.** No slot is skipped, so the skip bookkeeping goes, and a log is
  the list of the vectors of slots `1, 2, 3, …` with no gaps.

### 2.6 Range messages

`RangeVote(a, b)` stands for the decline votes of the slots `a ≤ s < b`.
`RangeCommit(a, b)` stands for the all-`⊥` fast commit votes of those slots.
The all-`⊥` fast meta-block and commit certificate of §2.2 have range forms
too. A certificate may mix range signatures and per-slot signatures. A
receiver treats a range message as the per-slot messages it stands for, and a
range has no fallback rule of its own (§2.2). Notes for implementing range
messages are in §8 of the hand-off document named in the introduction.

**What a range message signs, and where it counts.** `RangeVote(a, b)` is
signed over its own type tag and the range, `⟨range-vote, a, b⟩`, and
`RangeCommit(a, b)` over `⟨range-commit, a, b⟩`. The
tags are distinct from every per-slot type's, by the domain separation of
Supplement, Section 10.5 (`sec:domain-separation`). A range signature counts
toward a certificate of slot `x` only when `a ≤ x < b`. Where the paper's
verifier checks that a certified entry's slot is the instance's slot
(Supplement, Section 1.1 (`subsec:mvba-datatypes`), `CE.verify(slot, j)`),
the check of a range-form entry is the membership of `x` in the signed
range. This keeps validity bound to the instance's slot, which the model's
premise `Chorus.ValidBridge` relies on across slots
([Premises.md](Premises.md) §5.1). *This paragraph is an addition to the
specification, for review (§8, D8).*

The decline of `s` leaves at `D_s`. A range may repeat slots an earlier range
covered, so a validator extends its range as deadlines pass; a `⊥` vote said
twice is one vote.

In the model a range is the per-slot messages it stands for, and the
network abstraction's soundness argument says so in one paragraph
([ChorusDesign.md](ChorusDesign.md) §3.2). The batching lemma
(`Cadence.Batching.batching`, [Batching.lean](../Cadence/Batching.lean)) is
its support: a receiver holds a correct sender's per-slot message no earlier
than it is sent and within `Δ` of the later of that time and GST, whether it
came alone or in a range, and extending a range as deadlines pass is such an
encoding (`Cadence.Batching.encodes_of_extending`). The lemma covers the
decline votes and the all-`⊥` fast commit votes alike; only the declines have
an instance at the composed run. There a correct validator's decline of `s`
is recorded at a time `t` with `D_s ≤ t ≤ max(GST, D_s)`: at `D_s` once GST
has passed, and before GST no later than GST, as the decline row of the
composed timing model allows (`Composed.decline_window`). A receiver holds its
decline vote by `max(GST, D_s) + Δ` (`Composed.decline_votes_delivered`,
[Composed/Batching.lean](../Cadence/Composed/Batching.lean)). The premises
of the batching lemma are [Premises.md](Premises.md) §11.

### 2.7 Blocks and slots

A *block* is a slot whose certified entries are not all `⊥`. Blocks are
numbered consecutively; the ledger and execution see blocks only. The
definition is on entries, which is what certificates carry; a recovered
proposal that turns out invalid makes an empty block, not an empty slot.

In the model a block is a log entry whose vector includes some proposal
(`Cadence.IsBlock`, on the slot-consensus contract's `includes`; at Chorus's
instance, a vector with an entry that is not `⊥`,
`Cadence.chorusInstance_isBlock_iff`), and a validator's blocks are its log
filtered to them (`Cadence.blocks`), numbered by position. Two correct
validators' block lists agree position by position, at one state
(`Cadence.system_positional_block_safety`) and across two times of a run
(`Cadence.system_run_positional_block_safety`), and a block has the same
number in both, at one state (`Cadence.block_number_agree`) and across two
times (`Cadence.system_run_block_number_agree`;
[Blocks.lean](../Cadence/Blocks.lean)). The run forms, for logs as well
(`Cadence.system_run_positional_log_safety`), are Definition 1
(`def:safety`) as the paper states it, over two times. From `GST + Λ`,
every slot with a correct proposer is a block in every correct log by
`T_s + Λ` (`Composed.block_censorship`,
[Composed/Blocks.lean](../Cadence/Composed/Blocks.lean)). There is no
block-level Liveness: a slot every correct validator declines finalizes the
empty vector, which by design is not a block, and Liveness (§3) gives every
slot a vector. Whether a recovered proposal is valid is below the model,
whose entries are roots; the definition reads the entries only, so such a
slot is a block. Execution, which sees blocks only, is outside the model.

## 3. The claims

`ℓ` and `d_tot` are Chorus's termination and totality latencies as in
Corollary 4 (`cor:chorus-correctness-within-cadence`). Write
`Λ = 2Δ + d_tot + ℓ`. The one parameter assumption is `Δ + Λ ≤ B·τ`. It
replaces the Conductor's four.

| Property | The paper | This protocol |
|---|---|---|
| Safety (Lemma 1 (`lemma:cadence-safety`)) | consistent logs | the same; logs have no gaps |
| Liveness (Definition 2 (`def:liveness`)) | slots starting after `GST + ℓ'` get a vector | every slot `s` has its vector in every correct log by `T_s + Λ` |
| Censorship resistance (Definition 3 (`def:censorship-resistance`)) | from `GST + c`, with `c` from the recovery time | the same form, `c = Λ` |
| Hiding (Definition 4 (`def:hiding`)) | holds | the same |
| Recovery (Lemma 16 (`lemma:conductor-recovery`)) | `2Wτ` | `Λ`, in message delays (see below) |
| Boundedness (Lemma 14 (`lem:boundedness`)) | `2W − p` open slots | `B` open slots |
| Totality, Integrity, Monotonicity (Module 2 (`mod:orchestrator_2`)) | hold | hold; in addition no slot is skipped |
| Agreement, Slot safety (Module 1) | hold | the same |
| Termination (Lemma 11 (`lemma:chorus-termination`)) | `ℓ` after all participate | the same; in addition Empty termination (§2.2), and by `T_s + Λ` under the glue's rules, whoever participates |
| Totality (Proposition 4 (`prop:chorus-totality`)) | `d_tot` after one finalizes | the same, given that declining is Δ-synchronized (§2.2) |
| Proposal inclusion (Module 1) | for every participation pattern | needs that every correct validator participates by the slot's starting time, so none declines (§2.3) |
| Quiescence (Module 1) | silent unless participating | silent unless participating or declined (§2.2) |
| Assumed modules | the ACS | none beside the MVBA's own premises |

Three statements are weaker at the module level and are named as such:
Proposal inclusion and Totality each gain a premise, and Quiescence admits the
declined validator. The glue supplies both premises, so the system-level
properties are as strong as the paper's or stronger. The timing premise of
every timed claim of the per-slot model asks more as well: the five steps of
an empty outcome are owed within their bounds by a validator that has only
declined too (`Chorus.gate` at `Gated`,
[Chorus/Schedule.lean](../Cadence/Chorus/Schedule.lean)). In a run in which
nobody declines it is the premise as before.

Bounded concurrency (Lemma 5 (`lemma:cadence-bounded-concurrency`)) reads: a
correct validator participates in at most `B` unfinished instances. The number
of instances it has declined is not bounded; what is bounded is what a declined
instance can do (§2.2).

**What the constants leave out.** Every bound is at zero local-step latency,
as the paper's bounds are. For `Λ` that leaves out more than it does for the
paper's `2Wτ`. After a stall of `K` slots a validator opens and completes each
of them, `K` local steps at one instant of the model's clock, where the
Conductor skips them. With range messages the work is per range and not per
slot (§2.6), which is below the model. So `Λ` counts message delays; the local
work of catching up grows with the backlog.

**`B` is bounded from below.** The parameter assumption gives
`B ≥ (Δ + Λ)/τ`: the concurrency bound cannot be made smaller than that
without giving up opening on time.

**Where the rows are proven.** §4.3's bound is a theorem of the per-slot
model (§6, C4; `Chorus.timed_finalization` in
[Chorus/Finalization.lean](../Cadence/Chorus/Finalization.lean)): once every
correct validator has participated in a slot or declined it by time `t`,
every correct validator finalizes by `max(t, GST) + Λ`. The model's constant
counts local steps, `Λ = 8Δ + ℓ_MVBA + 13δ`, and at zero local-step latency it
is `2Δ + Δ + ℓ` with `ℓ = 5Δ + ℓ_MVBA`. The `Δ` in the middle is the
tolerance of Δ-synchronized participation, and it is `d_tot` in the paper's
reading, where `d_tot = Δ` ([Bounds.md](Bounds.md) §6.4.8). The orchestrator's
rows are theorems in rely form (§6, O2), and they are the fields of the
contract's temporal level: the gate's instance `FixedSchedule.gateTemporal`
is joined into the full `Orchestrator`, `FixedSchedule.gateFull`
([FixedSchedule/Temporal.lean](../Cadence/FixedSchedule/Temporal.lean)),
whose Recovery takes the caller's (R-tot) and (R-fin)
(`OrchestratorSafety.CallerFinalization`,
[Interfaces.lean](../Cadence/Interfaces.lean)), and "no slot is skipped"
is the contract field `OrchestratorSafety.no_skip` (§6, X1). The rows assume
of the caller what §4.3 argues, and within Cadence that assumption is a
theorem: (R-tot) and (R-fin) follow from the per-slot theorems through the
glue (`Composed.caller_totality`, `Composed.caller_finalization`,
[Composed/Corollary4.lean](../Cadence/Composed/Corollary4.lean); §6, X2).
The Liveness, Recovery, Censorship resistance and bounded-concurrency rows,
and Termination by `T_s + Λ`, are theorems of the composed system at the
gate (`Composed.liveness`, `Composed.recovery`, `Composed.censorship`,
`Composed.boundedConcurrency`, `Composed.corollary4_finalization`), under
the premises of [Premises.md](Premises.md) §0. The Safety row is a theorem of
the composed system at the gate: logs agree position by position, at one
state (`Cadence.system_positional_log_safety`) and across two times of a
run as Definition 1 (`def:safety`) states it
(`Cadence.system_run_positional_log_safety`,
[Blocks.lean](../Cadence/Blocks.lean)), and a correct log has no gap
(`Cadence.system_log_gapless`, [System.lean](../Cadence/System.lean)),
with no contract hypothesis.

## 4. Why the claims should hold

Sketches. Each becomes a theorem in §6 or the plan has failed at that stage.

### 4.1 Safety

Map every decline to `participate()` followed by the vote of a validator that
recorded nothing, with its share. The validator did record nothing: it
declines only while it is not participating (§2.2), and recording needs
participation (§2.3). Give every Byzantine vote that is `⊥` in all entries and
carries no share its sender's share as well; the paper's protocol counts such
a vote only with one. The steps open to a declined validator are steps of a
participating one, so the image is an execution of the paper's Chorus that
agrees with the original on every entry, vote and certificate. It has more
shares than the original, and its validators record at most what the paper's
would. Every property that is stated on entries carries over:
Agreement, Slot safety, and the exclusion between the fast commit vote and the
fallback vote, which a later `participate()` leaves in place.

Hiding is not on entries and has its own argument: the correct validators of
the changed protocol release fewer shares than those of the image, and none
before the deadline. The shares the image adds for Byzantine votes are at most
`f`, which the adversary holds in any case.

In the model the solver re-checks the invariants; no simulation proof is
needed.

### 4.2 Bounded concurrency

The gate: when `s` is opened, every slot up to `s − B` is completed. So at most
`B` opened slots are uncompleted. The fallback path and the MVBA need
`participate()`, which the glue calls on `open(s)` only.

### 4.3 Every slot is finalized by `T_s + Λ`

Fix a slot `s` and assume the claim, and synchronized openings, for smaller
slots.

*Openings are synchronized.* If a correct validator opens `s` at time `t`, it
has completed every slot up to `s − B`. By Chorus's totality every correct
validator completes them by `max(t, GST) + d_tot`, and opens `s` then at the
latest. The glue supplies totality's two premises for those slots.
Participation is synchronized because their openings are, by induction, and a
validator participates when it opens (§2.5). Declining is synchronized because
every validator that has not opened a slot declines it at the deadline, by its
own clock. This is the paper's window-synchronization argument (Definition 6
(`def:window-synchronized`)), one slot at a time, by induction on the slot
number.

*Chorus's termination bound holds in the changed protocol.* Lemma 11
(`lemma:chorus-termination`) bounds finalization by `ℓ` after the later of
`GST` and the time by which every correct validator participates. For its
argument, a validator that declined and then participates is a validator that
participates late under the recording rule of §2.3: such a late participant
casts a vote that is `⊥` in every entry when it participates, this one cast
the same vote at the deadline, and whatever it does after participating is
the paper's. (The paper's late participant, which takes chunks in on
arrival, votes for every proposer whose chunk reached it before the
deadline.) A validator that finalized while
declined has broadcast the commit certificate, as the paper's finalizer has.
So the paper's timeline applies from the time the last correct validator
participates.

*Case A: some correct validator participates in `s` before `T_s + 2Δ`.* Then
every correct validator opens `s`, and so participates, by
`T_s + 2Δ + d_tot`, and Chorus's termination finalizes `s` by
`T_s + 2Δ + d_tot + ℓ`.

*Case B: none does.* Every correct validator declined `s` at `D_s`. The votes
arrive by `T_s + Δ`. There are `2f + 1` of them and all are `⊥`, so every
correct validator forms the all-`⊥` certificates and casts the commit vote. The
commit votes arrive by `T_s + 2Δ`; every correct validator forms the commit
certificate from them and finalizes the slot empty. Byzantine votes cannot
prevent this: at most `f` votes are positive, and no correct validator is in a
position to cast a fallback vote before `T_s + 2Δ`.

### 4.4 Recovery, Liveness, Censorship resistance

A slot is completed once it is finalized and opened. By induction every
correct validator opens and completes `s` by `T_s + Λ`. Opening `s` waits for
its starting time, for the opening of every smaller slot, and for the
completion of every slot up to `s − B`. Each of these has happened by the
bound of its own slot, which is at most `T_s + Λ` because the bound grows
with the slot number. The run begins no later than the starting time of
slot 1. The parameter assumption is not used here.

*Recovery.* Every correct validator opens every slot `s` by
`max(start(s), GST + Λ)`, by induction on the slot number. Every smaller slot
is opened by its own bound, which is at most this one. A slot up to `s − B`
is completed by `max(GST, D_{s−B}) + Λ`, and `D_{s−B} + Λ ≤ start(s)` by
`Δ + Λ ≤ B·τ`. So if `GST + Λ ≤ start(s)`, slot `s` is opened at its starting
time.

*Liveness.* A vector is appended once every smaller slot is appended, and the
bound `T_s + Λ` grows with `s`.

*Censorship resistance.* From `GST + Λ` on every correct validator opens each
slot at its starting time, so the premise of §2.3 holds and Lemma 10 applies.

### 4.5 Share availability

A non-empty outcome has a positive committed entry behind it, and that entry
a positive certificate. On the fast path it is a positive FastQC; through the
MVBA, after the fallback path, it is a positive FastQC or a positive
FallbackQC. A FastQC's `2f+1` signers include `f+1` correct ones, and a
correct validator's positive vote carries its share (§2.4). A FallbackQC has
a correct signer, and a correct validator signs a positive fallback entry
only on `f+1` positive votes each received with its sender's share. Shares are
never withdrawn. So wherever a correct validator has committed a positive
entry, `f+1` shares have been sent and the slot key is released.

This is a fact about every reachable state of a slot's instance, with no
premise on timing or on the caller:
`Chorus.local_committed_pos_implies_key_released`
([Chorus/Compose.lean](../Cadence/Chorus/Compose.lean)), and the contract's
`payload_available` field. The paper counts the shares of the `2f+1`
first-round votes behind a certificate, inside the proof of Proposition 4
(`prop:chorus-totality`). Here a vote that is `⊥` in every entry carries no
share, so the count is of the positive votes; a validator that participates
after declining is not needed for it.

### 4.6 The attack the rules are shaped against

Suppose a slot in the backlog had the full protocol at a validator that only
declined it. A Byzantine proposer can produce a proposal for an old slot at any
time, and a Byzantine validator can cast a positive vote for it; a receiver
cannot tell when the proposal was made. Before `GST` the adversary delays one
correct `⊥` vote. The receiver then holds `2f` votes for `⊥` and one positive
vote, which is what it would hold if one correct validator had opened the slot
on time, and in that case the slot needs its fallback vote. So it would have to
cast one, for every slot of the backlog, and the backlog would turn into as
many fallback instances.

Under §2.2 the receiver has no fallback step for a slot it has not opened, and
it does not need one. If a correct validator did open the slot on time, the
slots up to `s − B` are decided, and the receiver's own gate reaches `s` within
`d_tot` after `GST`.

What the rules give is a bound on concurrency at all times, and a constant
after `GST`. They do not bound the total before `GST`. A validator that opens
a slot late finds its fallback timer expired, and while the adversary
schedules the network it can bring every slot it lets finish onto the fallback
path: it withholds one correct `⊥` vote from each opener and supplies one
Byzantine positive vote. A backlog of `K` slots can cost `K` fallback
instances that way, at most `B` at a time, which is the kind of bound the
paper has for the slots it opens (§8, D7). From `GST + Δ` an opener holds
every correct `⊥` vote, so a slot that no correct validator opened in time
finalizes empty on the fast path, and everything overdue is finalized by
`GST + Λ`.

The rules do not make a laggard cheaper than the paper's either. A validator
that was cut off while the others finalized non-empty slots has declined those
slots and has not finalized them. It participates in each when its gate
reaches it, at a constant number of messages per slot.

## 5. What the model shows, and what it leaves to argument

* **Shown:** every property of §3 over the per-slot model, the gate model,
  the glue and timed runs, as the paper's properties are shown on
  `master`. The rows of the per-slot model are theorems (Agreement, Slot
  safety, Proposal inclusion with its premise, Hiding's per-slot half, Quiescence, Termination, Empty termination,
  Totality with its premise, the per-slot bound of §4.3, and the share
  availability of §4.5), and so are the gate model's (O1, O2), the timed
  ones in rely form, with "no slot is skipped" a field of the contract, the
  gate's temporal instance `FixedSchedule.gateTemporal` and the full
  `Orchestrator`, `FixedSchedule.gateFull` (X1). Of the rows of the composed
  protocol, Safety is a theorem at the gate, logs without gaps included
  (`Cadence.system_positional_log_safety`, `Cadence.system_log_gapless`;
  X1), and across two times of a run, for logs and for blocks
  (`Cadence.system_run_positional_log_safety`,
  `Cadence.system_run_positional_block_safety`; X5), and so are Corollary 4, bounded concurrency, Liveness, Recovery and
  Censorship resistance, with every rely between the two modules discharged
  inside the composition (X2; [Premises.md](Premises.md) §0 lists what they
  take). One instance and one run of the composed system meet their
  premises all at once, `Composed.Witness.corollary4_premises_satisfiable`
  and its siblings (X3; [Premises.md](Premises.md) §0.5).
* **Range messages** are below the model's abstraction. The model has the
  per-slot votes; that a range signature stands for them is one paragraph
  of the network abstraction's soundness argument
  ([ChorusDesign.md](ChorusDesign.md) §3.2). Its support is the batching
  lemma over timed relations (`Cadence.Batching.batching`) and its instance
  at the declines of a composed run (`Composed.decline_votes_delivered`).
* **Memory.** The model bounds the open slots. That declined slots cost one
  interval of state per range is a statement about the encoding, and it holds
  for the validator's own votes only: the per-slot votes and chunks it has
  received for a declined slot that is not finalized are kept, because its
  later steps in that slot read them.
* **Local work.** Timed runs give local steps zero latency, so the work of
  catching up, which grows with the backlog (§3), is outside what they
  measure.
* **Decryption.** The model finalizes on entries and releases shares as
  messages. That the slot key is released wherever a positive entry is
  committed is a theorem (§4.5), per slot and with no timing; that the
  released key decrypts the payload is the encryption scheme's, below the
  model.

## 6. The formalization plan

Three tracks. Each stage is one pull request, stacked on the stage before it
(§9), that keeps the whole build green and the axiom pins exact.

### Track O — the orchestrator (small model, light builds)

| Stage | Content | Done when |
|---|---|---|
| O1 | A new Veil model of §2.1 beside `Conductor.lean`: actions for the clock, opening and completing; the gate as an immutable relation, with no assumption about it; safety properties for prefix-closed openings, no opening before the start, and the gate; its `OrchestratorSafety` instance through `#gen_composition`. Working name `FixedSchedule`. | the sweep is green; the instance has the pinned axioms |
| O2 | Timed claims as plain Lean over `TimedRun`, at `slot := ℕ`: Boundedness at `B`, Totality with synchronized openings, completion of every slot by `T_s + Λ`, and Recovery at `Λ`, each in rely form. The rely for completions is §4.3's bound in the orchestrator's terms: if the openings of `s` are synchronized and a correct validator has opened `s` by `t`, it has completed `s` by `max(t, T_s + Λ)`. | the four claims are theorems; the non-vacuity run exists |

O2 replaces the window induction and the recovery proof of
`Conductor/` with one induction on the slot number.

### Track C — Chorus (the proof family re-solves cold at C1, C2 and C5)

| Stage | Content | Done when |
|---|---|---|
| C1 | §2.3: `record_chunk` requires `participating`. The timed inclusion lemma `Chorus.within_proposal_recorded_incl` gains its premise, and the (P-incl) premise `DeadlineInclusive` is restated so that it asks for participation while the phase is `pre_deadline`; `Composed/Censorship.lean` supplies both. | pins updated and green; `proposal_inclusion` in the contract is unchanged |
| C2 | §2.2 and §2.4 in the Chorus model and its contract. The input `decline` in `SlotConsensusSafety` with its record and their effect and frame fields; a `declined` relation and a `decline` action in [Chorus.lean](../Cadence/Chorus.lean), for a validator that is not participating and has not abandoned, guarded by the phase and by `vote`'s own fired-once flag, so that a validator signs its first-round vote once; the empty-outcome steps (`commit_sign_neg`, `cast_fast_commit`, `broadcast_commitqc_neg`, `commit_assign_neg_fast`, `finalize_commit`) read "participating or declined"; `vote_valid` accepts a vote without a share when all its entries are `⊥`, a positive entry counts only with the share, and `share_implies_voted` follows; `participate` releases the share of a validator that declined, in the same step. Quiescence restated in `SlotConsensusTemporal`; the contract's `totality` field restated with the caller premise of §2.2, and `Chorus.totality` proven in two branches, for a finalizer that participates and for one that declined. The liveness and timed files follow the new labels, so `Chorus.termination` and the timed theorems hold over the changed model with their premises as they are. The glue's actions do not change: the composed system keeps the Conductor and the paper's glue until X1, and a caller that never declines meets the new premise trivially. | pins updated and green; the monitor follows the model; the composed theorems at the Conductor keep their statements |
| C3 | Empty termination, untimed: if every correct validator declines and none participates before it has finalized, every correct validator finalizes the empty vector. | the theorem and its premise witness |
| C4 | §4.3 as a theorem of the per-slot model, in the form the orchestrator's rely (R-fin) needs: under synchronized participation and the caller's other conditions, once every correct validator has participated or declined by `t`, every correct validator finalizes by `max(t, GST) + Λ`, with `Λ = 2Δ + d_tot + ℓ` at zero local-step latency; X2 takes it at `t = T_s`. The contract field `SlotConsensusWithTotality.bounded_finalization`. | the theorem, its premises in [Premises.md](Premises.md), the witness |
| C5 | The findings of the review after C4. Share availability (§4.5) as invariants of the model and a theorem, `Chorus.local_committed_pos_implies_key_released`, with the contract field `SlotConsensusSafety.payload_available`. What a validator that does not participate sends, a message of the empty outcome (`Chorus.nonparticipant_sent_new`). Totality's premise on declining met by a run in which a correct validator finalizes having only declined. The documents. | the theorems and the pins |

### Track X — integration

| Stage | Content | Needs |
|---|---|---|
| X1 | The switch. Contracts: `OrchestratorTemporal.recovery` takes the rely of O2 (`CallerFinalization`, moved into [Interfaces.lean](../Cadence/Interfaces.lean)), and `OrchestratorSafety` gains "no slot is skipped". The gate's temporal instance and its join into a full `Orchestrator`. The glue gains the decline rule of §2.5 and drops the skip bookkeeping. The system safety theorem at the gate, without an `ACSSafety` hypothesis. The Conductor, the ACS contract, their proofs and the composed timed theorems at the Conductor are removed in the same stage: with a decline rule in the glue they would be theorems about a protocol that is neither the paper's nor this one. | O2, C2 |
| X2 | The composed timed theorems at the gate: the orchestrator's two relies discharged from the per-slot model and the glue, then Corollary 4, bounded concurrency, Liveness for every slot, Censorship resistance. The composed claims take three things. (i) Zero local-step latency, `δ = 0`, and participation tolerance `Δ`, as the composed claims at the Conductor do on `master` (`ConductorSchedule.δ_zero`, `Conductor/Schedule.lean`): the gate's synchronized openings come from per-slot Totality, which returns `max(Δ, d) + 2δ` from tolerance `d`, so the induction on the slot number closes only there. (ii) A row for the glue's decline that is punctual, "declined or opened by `max(D_s, GST)`", and ordered after the instance's deadline marker at the same clock reading, since `decline` requires the phase to have left `pre_deadline`. (iii) The per-slot admissibility of the composed run (`Composed.SlotAdmissible`) asked of every slot a correct validator participates in or has declined, not only of those it participates in. | C4, X1 |
| X3 | Non-vacuity of the composed premises; a run with a stall before `GST`, if it comes at reasonable cost. | X2 |
| X4 | The rows of [Cadence.lean](../Cadence.lean); README, guide, [Architecture.md](Architecture.md), [Premises.md](Premises.md), and the statement of what this branch corresponds to. | X3 |
| X5 | §2.6 and §2.7: the soundness-contract line and the batching lemma; the block filter over the glue's log. | X1 |

**What X1 removes, and where it lives.** This is the one home of the list.
From X1 on the branch has no Conductor and no ACS. Removed are the
Conductor's model and its proofs (`Cadence/Conductor.lean` and
`Cadence/Conductor/`: `Schedule`, `Induction`, `Boundedness`, `Recovery`,
`Temporal`, `IdealAcs`), the ACS median lemmas (`Cadence/Windows.lean`,
`Cadence/AcsMedian.lean`), the composed timed claims at the Conductor and
their witness (`Cadence/Composed/`: Corollary 4, Lemma 5, Liveness,
censorship resistance, and `Composed/Witness/`), the contract classes
`ACSSafety`, `ACSTemporal` and `ACS`, the contract's `CallerTermination`
and `caller_ℓ`, and the glue's skip bookkeeping (`skipped`, `record_skip`,
`[skip_agreement]`). `master` keeps all of it, with the paper's protocol.
The documents that describe the Conductor, [ConductorDesign.md](ConductorDesign.md)
and [ConductorBounds.md](ConductorBounds.md), stay on the branch as the
description of that development and the home of its findings, and name its
files in code font.

### Size

An estimate, from the legs this repository has completed: Track O three to
four sessions, Track C six to eight, Track X five to seven. The Chorus track
carries the risk: two cold re-solves of the family, the manual cells, and the
termination proofs, which dispatch on every action label.

## 7. Organizing the work

* **One branch, stage pull requests.** `fixed-schedule` is the integration
  branch. The stage branches are stacked on it (§9) and are merged into it in
  order. CI verifies every pull request whatever its base.
* **One session per stage, started fresh.** A stage is hours of build and
  solver iteration and ends in a review. Its brief is its row in §6 together
  with §2 to §4; the session reads [CLAUDE.md](../CLAUDE.md) and the
  `cadence-verification` skill as usual.
* **Order.** O1, O2, then C1 to C4, then X1 to X5. Track O is cheap and tests
  §4.3 and §4.4 in rely form before the expensive track starts. X5 can follow
  X1 at any time.
* **Two sessions at once** are possible for O and C, which touch disjoint
  files until X1. On one machine they contend: the build rules of
  [CLAUDE.md](../CLAUDE.md) have a session stop foreign `lean` processes, and
  a cold Chorus solve wants the memory. Run the second session in the
  container, or sequentially.
* **A review that is not the author's.** After O2 and after C4, a separate
  session reads the theorem statements against §3 and tries to break §4.6's
  argument, before the next track builds on them.

## 8. Choices taken as defaults

Each can be changed before the stage that fixes it.

| | Choice | Fixed at |
|---|---|---|
| D1 | The branch replaces the Conductor; `master` keeps the paper's protocol. | X1 |
| D2 | Module 1 gains `decline()`. Quiescence and Totality are restated, Empty termination is added, and Termination keeps the paper's premise. | C2 |
| D3 | Recording needs participation; Proposal inclusion gains its premise. | C1 |
| D4 | All-`⊥` votes need no share. | C2 |
| D5 | Blocks are defined on certified entries. | X5 |
| D6 | The glue keeps passing a finalization on only once the slot is opened. | X1 |
| D7 | The fallback timer of a validator that participates late stays the paper's (Algorithm 5, line 7 (`line:fb-pathvote-guard`)). A timer relative to the time of participation would tighten `Λ`; it is left out of the first pass. | C4 |
| D8 | A range message signs its type tag and the range, and counts toward a certificate of slot `x` only when `x` lies in the range, so the slot check of a certificate entry becomes membership in the signed range (§2.6). An addition to the specification, made after X5 in review, for review; the model is unaffected, since a range is the per-slot messages it stands for. | Review X |

## 9. Where the work stands

The stage branches are stacked: each starts from the branch of the stage
before it, and its pull request has that branch as its base. They are merged
into `fixed-schedule` in order.

| Stage | Branch | State |
|---|---|---|
| O1 | `fixed-schedule-o1` | in review, pull request #109 |
| O2 | `fixed-schedule-o2` | in review, pull request #110 |
| C1 | `fixed-schedule-c1` | in review, pull request #111 |
| the review after O2, in this document | `fixed-schedule-review-o` | in review, pull request #112 |
| C2 | `fixed-schedule-c2` | in review, pull request #113 |
| C3 | `fixed-schedule-c3` | in review, pull request #114 |
| C4 | `fixed-schedule-c4` | in review, pull request #115 |
| C5 | `fixed-schedule-c5` | in review, pull request #116 |
| X1 | `fixed-schedule-x1` | in review, pull request #117 |
| X2 | `fixed-schedule-x2` | in review, pull request #118 |
| X3 | `fixed-schedule-x3` | in review, pull request #119 |
| X4 | `fixed-schedule-x4` | in review, pull request #121 |
| X5 | `fixed-schedule-x5` | in review, pull request #120 |
| the review after X5 | `fixed-schedule-review-x` | in review, pull request #122 |

X5 precedes X4 in the stack: it starts from `fixed-schedule-x3`, as its one
dependency, X1, permits, and X4 starts from `fixed-schedule-x5`.

**What the composed witness exercises.** The witness of X3
([Premises.md](Premises.md) §0.5) is a regular run: every correct validator
opens every slot at its start, the fast path finalizes it, and GST is 0. So
`on_deadline` never fires, the decline row of `GlueRows` holds by its
"opened" disjunct, and the "declined" branches of `SlotAdmissible`'s and
`SlotInclusive`'s guards are never taken. The run exercises the gate's
opening and completing, the glue's handlers and appends, and one Chorus
instance per slot; it does not exercise declining at the level of the
composed system. Declining is exercised one slot at a time, by Chorus's own
witnesses: `Chorus.totality_premises_satisfiable_declined`,
`Chorus.empty_termination_premises_satisfiable` and
`Chorus.timedFinalization_premises_satisfiable`. For the same reason the
witness does not exercise X5's statements about the declines of a composed
run, `Composed.decline_window` and `Composed.decline_votes_delivered`; the
run below would.

**Open: a run with a stall before GST.** The second half of X3's row in §6
is not done. A composed run that exercises declining needs:

* the "declined" disjuncts of the decline row and of the slot guards, so
  that the `SyncDeclining` part of Corollary 4's conclusion holds of a
  slot some correct validator has declined, not only vacuously;
* a global stall with GST `G > 1`, during which the gate blocks at slot `B`;
* an all-declined slot trajectory, under an MVBA validity that accepts both
  the root and `v⊥`, which means re-proving the bridge for that validity;
* a trajectory in which a validator participates, votes `⊥` and has its
  messages delivered at `G`;
* a gate run that is not periodic, so the plateau construction of the
  regular run does not carry over.

That is two to three sessions of work, against a regular run that already
shows every premise satisfiable.
