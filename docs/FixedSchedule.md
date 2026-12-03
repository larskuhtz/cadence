# Cadence on a fixed schedule — the protocol change and the formalization plan

**Status: a proposal and a plan. Nothing in this document is proven.** The
rules of §2 and the sketches of §4 have had one adversarial reading that was
not their author's. It found no execution that breaks safety, and its liveness
findings are in the rules as they stand. It did not check the MVBA's
internals or the local-step terms of the bounds. The
branch `fixed-schedule` carries a change to the protocol of the paper: the
schedule of slot deadlines is fixed from genesis, the Conductor's agreement
step (the ACS) is removed, and a slot whose deadline passes before a
validator has opened it is *declined*. The models on this branch are the
paper's ([PaperAlignment.md](PaperAlignment.md) §0) until the stages of §6
change them; `master` keeps the paper's protocol.

The goal is a protocol that is simpler than the paper's and satisfies the
same properties or stronger ones. §3 says which is which, and names the three
statements of Module 1 that are weaker than the paper's while the properties
of the composed protocol are not.

The change was worked out from a design note, *Cadence variant A: fixed
schedule with range votes* (2 December 2026), which is kept beside the paper
repository. This document replaces that note's rules where the two differ;
§2 says where.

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
so recovery takes a constant time that is smaller than the paper's.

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

There are no windows, no ACS and no window certificates. The design note keeps
windows as a first step (its §3.1) and offers the gate as an option (its §3.5);
here the gate is the rule.

### 2.2 Declining a slot (Module 1 gains an input)

Slot consensus, Module 1 (`mod:slotconsensus`), gains the input `decline()`
beside `participate()`, `abandon()` and `propose(P)`. The name is a working
name.

A validator that calls `decline()` signs `⊥` for every proposer of the slot and
broadcasts that vote. A *declined* validator that is not participating takes
these steps and no others:

* it receives votes and forms the all-`⊥` fast certificates, and it broadcasts
  the all-`⊥` fast meta-block it has formed, as every validator broadcasts its
  fast meta-block in the paper;
* it casts the fast commit vote for the all-`⊥` outcome;
* it forms the commit certificate for the all-`⊥` outcome from the commit
  votes, or adopts one it receives, broadcasts it, and finalizes.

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
  participates or declines, and none after it abandons.
* **Termination** keeps the paper's premise: every correct validator
  eventually participates. Declining does not replace it. One validator that
  declines and never participates can leave a slot with a positive vote, two
  `⊥` votes and no quorum on either path.
* **Empty termination** is new: if every correct validator declines and none
  participates, every correct validator finalizes the empty vector.
* **Totality** (Proposition 4 (`prop:chorus-totality`)) gains a caller
  premise: a correct validator that is not participating when the deadline
  passes has declined. A validator that did neither cannot follow a finalizer
  that declined.

The design note sends a range vote only for slots a validator has opened (its
§4.2) and lets a range instance fall back to per-slot instances on a timeout
(its §4.2 and §5). Both rules are replaced by this section: a decline needs no
opening, and a declined validator has no fallback step. §4.6 gives the reason.

### 2.3 Recording a proposal needs participation

A correct validator records a proposal for voting only while it participates
and while the deadline has not passed. A chunk that arrives before the
validator participates is kept, and recorded when it participates if the
deadline has not passed; it is kept for recovering the proposal in any case.
The paper exempts chunk ingestion from participation, and the proof of
Proposition 3 (`prop:honest-positive-entry`) uses the exemption. With the
change, a validator that declines holds no recorded proposal, so its `⊥` vote
is the vote the paper's protocol would have it cast when it opens the slot
late.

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
validator sends its share with its ordinary vote, or, if it declined, when it
participates. §4.5 argues that every slot with a non-empty outcome still gets
its shares.

### 2.5 The glue (Algorithm 1)

* **New rule.** When the deadline of `s` passes and the validator has not
  opened `s`, it calls `S[s].decline()`.
* **Changed.** On `open(s)` the validator calls `S[s].participate()` unless
  `S[s]` has finalized. An instance that finalized while declined is not
  participated in: its sends for a decided slot, the share and an MVBA
  proposal among them, would cost a message per validator for every slot of a
  backlog.
* **Unchanged.** A finalization is passed on, and the instance abandoned, once
  the slot is opened (Algorithm 1, line 20 (`line:upon-finalize`)). A slot
  that finalized while declined is therefore completed at the moment its gate
  opens it, and the gate moves on at once.
* **Removed.** No slot is skipped, so the skip bookkeeping goes, and a log is
  the list of the vectors of slots `1, 2, 3, …` with no gaps.

### 2.6 Range messages

`RangeVote(a, b)` stands for the decline votes of the slots `a ≤ s < b`.
`RangeCommit(a, b)` stands for the all-`⊥` fast commit votes of those slots.
The all-`⊥` fast meta-block and commit certificate of §2.2 have range forms
too. A certificate may mix range signatures and per-slot signatures. A
receiver treats a range message as the per-slot messages it stands for. This
is the design note's §4 without its fallback rule.

The decline of `s` leaves at `D_s`. A range may repeat slots an earlier range
covered, so a validator extends its range as deadlines pass; a `⊥` vote said
twice is one vote.

### 2.7 Blocks and slots

A *block* is a slot whose certified entries are not all `⊥`. Blocks are
numbered consecutively; the ledger and execution see blocks only. The
definition is on entries, which is what certificates carry; a recovered
proposal that turns out invalid makes an empty block, not an empty slot.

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
| Recovery (Lemma 16 (`lemma:conductor-recovery`)) | `2Wτ` | `Λ` |
| Boundedness (Lemma 14 (`lem:boundedness`)) | `2W − p` open slots | `B` open slots |
| Totality, Integrity, Monotonicity (Module 2 (`mod:orchestrator_2`)) | hold | hold; in addition no slot is skipped |
| Agreement, Slot safety (Module 1) | hold | the same |
| Termination (Lemma 11 (`lemma:chorus-termination`)) | `ℓ` after all participate | the same; in addition Empty termination (§2.2), and by `T_s + Λ` under the glue's rules, whoever participates |
| Totality (Proposition 4 (`prop:chorus-totality`)) | `d_tot` after one finalizes | the same, given that a non-participant has declined by the deadline (§2.2) |
| Proposal inclusion (Module 1) | for every participation pattern | needs that every correct validator participates by the slot's starting time, so none declines (§2.3) |
| Quiescence (Module 1) | silent unless participating | silent unless participating or declined (§2.2) |
| Assumed modules | the ACS | none beside the MVBA's own premises |

Three statements are weaker at the module level and are named as such:
Proposal inclusion and Totality each gain a premise, and Quiescence admits the
declined validator. The glue supplies both premises, so the system-level
properties are as strong as the paper's or stronger.

Bounded concurrency (Lemma 5 (`lemma:cadence-bounded-concurrency`)) reads: a
correct validator participates in at most `B` unfinished instances. The number
of instances it has declined is not bounded; what is bounded is what a declined
instance can do (§2.2).

## 4. Why the claims should hold

Sketches. Each becomes a theorem in §6 or the plan has failed at that stage.

### 4.1 Safety

Map every decline to `participate()` followed by the vote of a validator that
recorded nothing, with its share. The steps open to a declined validator are
steps of a participating one, so the image is an execution of the paper's
Chorus that agrees with the original on every entry, vote and certificate. It
has more shares than the original, and its validators record at most what the
paper's would. Every property that is stated on entries carries over:
Agreement, Slot safety, and the exclusion between the fast commit vote and the
fallback vote, which a later `participate()` leaves in place.

Hiding is not on entries and has its own argument: the changed protocol
releases fewer shares than the image, and none before the deadline.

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
has completed every slot up to `s − B`. By Chorus's totality, whose premise
the glue's decline rule supplies, every correct validator completes them by
`max(t, GST) + d_tot`, and opens `s` then at the latest. This is the paper's
window-synchronization argument (Definition 6 (`def:window-synchronized`)),
one slot at a time, by induction on the slot number.

*Case A: some correct validator participates in `s` before `T_s + 2Δ`.* Then
every correct validator opens `s` by `T_s + 2Δ + d_tot`. If all of them
participate, Chorus's termination finalizes `s` by `T_s + 2Δ + d_tot + ℓ`.
Otherwise one of them found its instance finalized when it opened the slot
(§2.5), and Totality carries that finalization to the others within `d_tot`,
which for Chorus is at most `ℓ`.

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

A non-empty outcome needs a correct validator's positive vote, on the fast path
and on the fallback path alike. That validator participates. By the
synchronized openings every correct validator then participates within `d_tot`
after `GST`, and sends its share (§2.4).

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

The rules do not protect the open slots. A validator that opens a slot late
finds its fallback timer expired, and before `GST + Δ` the adversary can still
bring it to a fallback vote there, slot after slot as the gate advances. That
is at most `B` instances at a time, which is the kind of bound the paper has
(§8, D7).

## 5. What the model shows, and what it leaves to argument

* **Shown:** every property of §3 over the per-slot model, the gate model, the
  glue and timed runs, as the paper's properties are shown on `master`.
* **Range messages** are below the model's abstraction. The model has the
  per-slot votes; that a range signature stands for them is one line in the
  network abstraction's soundness contract
  ([ChorusDesign.md](ChorusDesign.md) §3), with a batching lemma over timed
  runs as its support.
* **Memory.** The model bounds the open slots. That declined slots cost one
  interval of state per range is a statement about the encoding.
* **Decryption.** The model finalizes on entries, so §4.5 stays an argument.

## 6. The formalization plan

Three tracks. Each stage is one pull request against `fixed-schedule` that
keeps the whole build green and the axiom pins exact.

### Track O — the orchestrator (small model, light builds)

| Stage | Content | Done when |
|---|---|---|
| O1 | A new Veil model of §2.1 beside [Conductor.lean](../Cadence/Conductor.lean): actions for the clock, opening and completing; the gate as an immutable relation, with no assumption about it; safety properties for prefix-closed openings, no opening before the start, and the gate; its `OrchestratorSafety` instance through `#gen_composition`. Working name `FixedSchedule`. | the sweep is green; the instance has the pinned axioms |
| O2 | Timed claims as plain Lean over `TimedRun`, at `slot := ℕ`: Boundedness at `B`, Totality with synchronized openings, completion of every slot by `T_s + Λ`, and Recovery at `Λ`, each in rely form. The rely for completions is §4.3's bound in the orchestrator's terms: if the openings of `s` are synchronized and a correct validator has opened `s` by `t`, it has completed `s` by `max(t, T_s + Λ)`. | the four claims are theorems; the non-vacuity run exists |

O2 replaces the window induction and the recovery proof of
[Conductor/](../Cadence/Conductor) with one induction on the slot number.

### Track C — Chorus (the proof family re-solves cold at C1 and C2)

| Stage | Content | Done when |
|---|---|---|
| C1 | §2.3: `record_chunk` requires `participating`. The timed inclusion lemma `Chorus.within_proposal_recorded_incl` gains its premise, and the (P-incl) premise `DeadlineInclusive` is restated so that it asks for participation while the phase is `pre_deadline`; [Composed/Censorship.lean](../Cadence/Composed/Censorship.lean) supplies both. | pins updated and green; `proposal_inclusion` in the contract is unchanged |
| C2 | §2.2 and §2.4: the input `decline` in `SlotConsensusSafety` with its effect and frame fields; a `declined` relation and a `decline` action in [Chorus.lean](../Cadence/Chorus.lean), guarded by the phase and by `vote`'s own fired-once flag, so that a validator signs its first-round vote once; the empty-outcome steps (`commit_sign_neg`, `cast_fast_commit`, `broadcast_commitqc_neg`, `commit_assign_neg_fast`, `finalize_commit`) read "participating or declined"; `vote_valid` accepts a vote without a share when all its entries are `⊥`, and `share_implies_voted` follows; a share-release step. Quiescence restated in `SlotConsensusTemporal`. The glue gains `on_decline`, and its `on_open` skips a finalized instance (§2.5). The glue has no clock, so the deadline guard is Chorus's. | pins updated and green; the monitor follows the model |
| C3 | Untimed liveness over the changed model: `Chorus.termination` with its premise as it is, and Empty termination. | both theorems and their premise witnesses |
| C4 | Timed. `Chorus.totality` in two branches, for a finalizer that participates and for one that declined, under the caller premise of §2.2; the contract's `totality` field restated with it. §4.3 as a theorem, with both branches of its case A: under the glue's timing rules every correct validator finalizes by `T_s + Λ`. | the theorems, their premises in [Premises.md](Premises.md), the witness |

### Track X — integration

| Stage | Content | Needs |
|---|---|---|
| X1 | Contracts and glue: `OrchestratorTemporal.recovery` takes the rely of O2; `OrchestratorSafety` gains "no slot is skipped"; the glue drops the skip bookkeeping; the system safety theorem at the new orchestrator, without an `ACSSafety` hypothesis. | O1, C2 |
| X2 | The composed timed theorems: Corollary 4, bounded concurrency, Liveness for every slot, Censorship resistance. | O2, C4, X1 |
| X3 | Non-vacuity of the composed premises. | X2 |
| X4 | Remove the Conductor, the ACS contract and their proofs; the rows of [Cadence.lean](../Cadence.lean); README, guide, [Architecture.md](Architecture.md), [Premises.md](Premises.md), and the statement of what this branch corresponds to. | X3 |
| X5 | §2.6 and §2.7: the soundness-contract line and the batching lemma; the block filter over the glue's log. | X1 |

### Size

An estimate, from the legs this repository has completed: Track O three to
four sessions, Track C six to eight, Track X five to seven. The Chorus track
carries the risk: two cold re-solves of the family, the manual cells, and the
termination proofs, which dispatch on every action label.

## 7. Organizing the work

* **One branch, stage pull requests.** `fixed-schedule` is the integration
  branch. A stage branches from it and merges back into it. CI verifies every
  pull request whatever its base.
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
| D1 | The branch replaces the Conductor; `master` keeps the paper's protocol. | X4 |
| D2 | Module 1 gains `decline()`. Quiescence and Totality are restated, Empty termination is added, and Termination keeps the paper's premise. | C2 |
| D3 | Recording needs participation; Proposal inclusion gains its premise. | C1 |
| D4 | All-`⊥` votes need no share. | C2 |
| D5 | Blocks are defined on certified entries. | X5 |
| D6 | The glue keeps passing a finalization on only once the slot is opened. | X1 |
| D7 | The fallback timer of a validator that participates late stays the paper's (Algorithm 5, line 7 (`line:fb-pathvote-guard`)). A timer relative to the time of participation would tighten `Λ`; it is left out of the first pass. | C4 |

## 9. Where the work stands

The stage branches are stacked: each starts from the branch of the stage
before it, and its pull request has that branch as its base. They are merged
into `fixed-schedule` in order.

| Stage | Branch | State |
|---|---|---|
| O1 | `fixed-schedule-o1` | in review, pull request #109 |
| O2 | `fixed-schedule-o2` | in review, pull request #110 |
| C1 | `fixed-schedule-c1` | in review, pull request #111 |
| C2 | | not started |
| C3 | | not started |
| C4 | | not started |
| X1 | | not started |
| X2 | | not started |
| X3 | | not started |
| X4 | | not started |
| X5 | | not started |
