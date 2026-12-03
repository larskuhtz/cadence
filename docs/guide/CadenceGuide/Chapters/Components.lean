/-
Chapter 6 of the guide: The components.
-/
import CadenceGuide.Elements
import CadenceGuide.ChapterList

open Verso.Genre Manual
open CadenceGuide

set_option pp.rawOnError true

#doc (Manual) "The components" =>
%%%
file := "components"
%%%

_One section per model: what it covers, what it abstracts, its results, and where its details are._

The development follows the paper's decomposition: five models, one per
algorithm it verifies, and a composition layer that joins them
into the system the composed claims are about. This chapter is the
reference for each part. A section says what the paper specifies, what the
model covers and what it leaves out, the end results as the development
states them, and where to read further. {chapter Approach}[Chapter 1]
shows how the parts fit together.

:::table +header
*
  * Component
  * Paper
  * Model
  * Meets
  * Consumes
*
  * Chorus
  * {cite}`section:slot_agreement`
  * [Chorus.lean](../../../../Cadence/Chorus.lean)
  * {cite}`mod:slotconsensus`
  * the MVBA's contract
*
  * The MVBA
  * {cite}`sec:mvba-instantiation`
  * [Mvba.lean](../../../../Cadence/Mvba.lean)
  * {cite}`mod:mvba`
  * —
*
  * The gate
  * [FixedSchedule.md](../../../FixedSchedule.md) §2.1
  * [FixedSchedule.lean](../../../../Cadence/FixedSchedule.lean)
  * {cite}`mod:orchestrator_2`
  * —
*
  * The glue
  * {cite}`algorithm:cadence`
  * [Cadence.lean](../../../../Cadence/Cadence.lean)
  * MCP Safety, {cite}`def:safety`
  * the orchestrator's and the slot consensus's contracts
*
  * The receipt layer
  * {cite}`alg:fallback`
  * [FallbackReceipt.lean](../../../../Cadence/FallbackReceipt.lean)
  * a valid fallback meta-block, by construction
  * —
*
  * The composition
  * {cite}`subsection:correctness_cadence`
  * [System.lean](../../../../Cadence/System.lean)
  * the composed claims
  * the instances above
:::

Each model is a file of its own, and its header, the prose at the top of the
rendered source, is the long form of its section here: the modelling
choices, the paper lines each part follows, and what each abstraction costs.

# Chorus

*The paper.* Chorus is the per-slot consensus, {cite}`section:slot_agreement`:
for one slot, `n = 3f + 1` validators agree on a vector holding one entry per
proposer. A slot finishes on the fast path, two rounds of voting, or on the
fallback path, one more round, an MVBA instance and a final round of commit
votes. {cite}`mod:slotconsensus` is its specification.

*The model.* One slot instance, with the paper's participation interface
(`participate`, `propose`, `abandon`) and the fixed schedule's `decline`,
correct validators' actions for the
rules of {cite}`alg:proposer-dissemination` to {cite}`alg:da`, and one adversary action
per capability of a Byzantine validator. It abstracts:

* the MVBA, which enters as its contract, a class over an abstract state; the
  composed system fills it with the MVBA model below;
* the slot's timers, as one shared `phase` that the environment advances in
  order;
* erasure coding: roots are opaque, and the re-encode check is modelled by
  its verdict, `well_encoded`;
* other slots: the model is one slot, and the slots' independence is argued
  rather than modelled.

[ChorusDesign.md](../../../ChorusDesign.md) §3.4 and §8 list each abstraction
with its argument.

{chapter ReadingModel}[Chapter 3] reads the model in detail, and
{chapter ModelIdioms}[chapter 4] audits it action by action.

*The end result.* Chorus meets the whole of {cite}`mod:slotconsensus` at the
configuration the composed system runs:

{claim Chorus.slotConsensusFull}

The safety fragment it carries is {decl}`Chorus.slotConsensusSafety`, proven
from the model's invariants; termination is {decl}`Chorus.termination`, and
the timed bounds are {decl}`Chorus.timed_termination` and
{decl}`Chorus.totality`.

*Further detail:* [ChorusDesign.md](../../../ChorusDesign.md) (the modelling
choices and the network abstraction), [Liveness.md](../../../Liveness.md) §4
(the termination proof), [Bounds.md](../../../Bounds.md) §6.4 (the timed
bounds).

# The MVBA

*The paper.* {cite}`mod:mvba` specifies an MVBA by its interface and five
properties, with no algorithm. The algorithm is the leader-based protocol of
the paper repository's internal supplement, {cite}`sec:mvba-instantiation`:
views with rotating leaders, a lock, and timeout certificates that close a
view that does not decide. The supplement is part of the paper target.

*The model.* The supplement's {cite}`alg:mvba`, one handler per action, with
views, timeouts, timeout certificates and the lock. The value agreed on is a
meta-block, and agreement is over its entry vector. It abstracts:

* time: the model has no clock, and a validator's view timer is a step of
  its own that may fire at any time after it enters the view; the timing model lives in the timed
  claim, over runs;
* `Recover`, as a choice among the valid meta-blocks with the given entries,
  which contains the supplement's choice;
* persistence and crash recovery, which the supplement handles separately;
* availability, which is the caller's input: Chorus drives it.

The model's header lists the rest, with each departure's argument.

*The end results.* The three safety properties of {cite}`mod:mvba`, proven
for every reachable state. Agreement, as the model states it:

{model Cadence.Mvba "safety [agreement]" (proven := Mvba.reachable_agreement)}

The whole contract, with termination within an explicit `ℓ_MVBA` of order
`fΔ`, is the MVBA the composed system runs:

{claim Mvba.mvbaFull}

The supplement's proof of agreement inducts over views. The model's
invariants replace that induction with one first-order statement, and
the mutation test of {chapter Checking}[chapter 7] shows that the lock
check they rest on is needed.

*Further detail:* the [model's header](../../../../Cadence/Mvba.lean),
[MvbaPlan.md](../../../MvbaPlan.md) (the decision record, and the map from
the supplement's lemmas to the invariants), [Bounds.md](../../../Bounds.md)
§6.2 (the bound on termination).

# The gate

On this branch the gate of a fixed schedule is the orchestrator, in place of
the paper's Conductor ([FixedSchedule.md](../../../FixedSchedule.md) §2.1):
a validator opens a slot at its starting time, or later, once it has opened
every smaller slot and completed every slot up to `B` below it. It meets the
whole of {cite}`mod:orchestrator_2`, {decl}`FixedSchedule.gateFull`; its
timed claims and their premises are
[Premises.md](../../../Premises.md#10-the-gates-timed-claims) §10.

# The glue

*The paper.* {cite}`algorithm:cadence` wires one orchestrator and one slot
consensus instance per slot into the full protocol; {cite}`subsection:correctness_cadence`
proves the system's properties from the two modules' specifications.

*The model.* The algorithm's handlers, verified against the two contracts
alone: the orchestrator and every slot's consensus are abstract states the
glue holds and reads only through the contracts' observables. It abstracts:

* the sub-protocols, as steps that advance their abstract state by anything
  the contract allows;
* the paper's atomic handlers, as separate actions that may run late, which
  admits more behaviours, so every safety property holds of the atomic
  algorithm too.

Validators interact only inside the two sub-protocols, so the glue has no
network and no Byzantine actions of its own.

*The end result.* MCP Safety, {cite}`def:safety`, for any orchestrator and
slot consensus that meet the two contracts:

{claim Cadence.positional_log_safety}

It rests on two slot-indexed properties of the model, `log_agreement` and
`log_gapless`, which are {cite}`lemma:cadence-safety`'s two cases.

*Further detail:* the [model's header](../../../../Cadence/Cadence.lean),
[CompositionContracts.md](../../../CompositionContracts.md) (how a model
consumes a contract).

# The receipt layer

*The paper.* The fallback path's receipt rules, {cite}`alg:fallback`: a
validator accepts a fallback vote only if every entry in it is a valid FastQC
or the sender's own signed entry ({cite}`line:fb-accept`), and builds one
entry per proposer from what it accepted ({cite}`line:fb-build-entry`).

*The model.* One correct receiving validator: its accepted votes, the
FastQCs it harvests, its build and its MVBA proposal. It refines a step that
the Chorus model takes as one action, at the grain of one validator, and
meets no contract. All its state is the validator's own, so it reads its own
records negatively, as the paper's `if / else if` precedence does.

*The end results.* Whenever the validator proposes, every proposer's entry
is backed by a certificate:

{model Cadence.FallbackReceipt "safety [certified_propose]" (proven := FallbackReceipt.reachable_certified_propose)}

And once it has accepted `2f + 1` votes, one of the three build cases
applies to every proposer, for every `n = 3f + 1`:

{claim FallbackReceipt.build_totality_of_reachable}

The layer has the shape of the Chorus proof family at a fraction of the
size, so it is also the place where a change to the verification pipeline
is tried first.

*Further detail:* [ChorusDesign.md](../../../ChorusDesign.md) §7.2 (the
receipt rules), [Architecture.md](../../../Architecture.md) §5 (why the layer
has its own model).

# The composition

*The paper.* Cadence's properties follow from the modules'
specifications: MCP Safety by {cite}`lemma:cadence-safety`, and the timed
claims through {cite}`cor:chorus-correctness-within-cadence`, which says that
within Cadence every slot's Chorus instance gets what it needs from its
caller.

*The model.* [System.lean](../../../../Cadence/System.lean) instantiates
the glue's theorem at the gate's and Chorus's own transition systems, with
the MVBA model inside Chorus, and [Blocks.lean](../../../../Cadence/Blocks.lean)
carries it across two times of a run and to blocks. The timed claims are
plain Lean over the composed system's runs, in
[Composed](../../../../Cadence/Composed): one run model for the whole
system, from which every caller condition of Chorus and of the gate is
proven rather than assumed. [Batching.lean](../../../../Cadence/Batching.lean)
shows that the fixed schedule's range messages deliver as the per-slot
messages they stand for, which is what lets the per-slot network model
stand for them ([ChorusDesign.md](../../../ChorusDesign.md) §3.2).

*The end results.* MCP Safety for the composed system, with no timing
premise, {decl}`Cadence.system_run_positional_log_safety`, no gap in a
correct log, {decl}`Cadence.system_log_gapless`, and the agreement of
blocks, {decl}`Cadence.system_run_positional_block_safety`. On the timed
side, {cite}`cor:chorus-correctness-within-cadence` on a fixed schedule,
{decl}`Composed.corollary4`, and from it Liveness, Recovery and Censorship
resistance ({decl}`Composed.liveness`, {decl}`Composed.recovery`,
{decl}`Composed.censorship`); bounded concurrency,
{decl}`Composed.boundedConcurrency`, needs only the gate's width; one
witness meets all their premises,
{decl}`Composed.Witness.corollary4_premises_satisfiable`.
{chapter Claims}[chapter 2] shows them in full.

*Further detail:* [CompositionContracts.md](../../../CompositionContracts.md)
§6–§7 (the composed system, and the seams that remain).
[Cadence.lean](../../../../Cadence.lean) lists every end result of
the development with its axiom pin.
