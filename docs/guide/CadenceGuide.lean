/-
The guide to the Cadence verification: the front page, and the chapters in
reading order.

A Verso document, and so a Lean program. It carries no facts of its own:

* every statement is the real declaration, embedded from the compiled
  development (`{claim}`), and every Veil model declaration is quoted from the
  rendered sources (`{model}`) — so a renamed or removed declaration fails
  this build rather than leaving a stale quotation;
* every status box, checklist and table is computed when the guide is built
  ([Elements.lean](CadenceGuide/Elements.lean) lists the elements): the
  kernel's axiom footprint, the module contracts a result is conditional on,
  and which declarations discharge them.

The one kind of hand-written code is an *outline*, marked as such and always
followed by the real declaration.

Each chapter is a file of its own under [Chapters](CadenceGuide/Chapters) and
a page of its own on the site, so the chapters can be written independently.
This file holds the front page and the order of the chapters; the front
page's chapter list ([ChapterList.lean](CadenceGuide/ChapterList.lean)) reads
that order, and each chapter's title and opener, from the files.
-/
import CadenceGuide.Elements
import CadenceGuide.ChapterList
import CadenceGuide.Chapters.Approach
import CadenceGuide.Chapters.Claims
import CadenceGuide.Chapters.ReadingModel
import CadenceGuide.Chapters.ModelIdioms
import CadenceGuide.Chapters.Contracts
import CadenceGuide.Chapters.Components
import CadenceGuide.Chapters.Checking
import CadenceGuide.Chapters.OpenIssues
import CadenceGuide.Chapters.Glossary

open Verso.Genre Manual
open CadenceGuide

set_option pp.rawOnError true

#doc (Manual) "Cadence Verification" =>

%%%
shortTitle := "Cadence Verification"
%%%

_What is proven about the Cadence protocol, and what it rests on._

:::claims (title := "What this project claims")

*The paper.* The development verifies Cadence **on a fixed schedule**: a
gate opens the slots in place of the paper's Conductor and its ACS, and a
slot a validator has not opened by its deadline is declined rather than
skipped ([FixedSchedule.md](../FixedSchedule.md)). In everything that change
does not touch, it corresponds to revision `48cac9a` of the Cadence paper
repository: the main body of _Cadence: Extreme Pipelining with Multiple
Concurrent Proposers_ ([arXiv:2607.02275](https://arxiv.org/abs/2607.02275)),
together with its internal supplement, which specifies the MVBA.
[PaperAlignment.md](../PaperAlignment.md) §0 lists the paper's statements
the change replaces, restates or drops.

*The composed system.* Cadence runs one Chorus instance per slot, its
slots opened by the gate, with the supplement's MVBA inside each Chorus
instance. For `n = 3f + 1` validators, at most `f` of them Byzantine, the
composed system satisfies:

* *MCP Safety*, {cite}`def:safety`: in one run, the log of a correct
  validator at one time and the log of another correct validator at any
  other time agree position by position, and no correct log has a gap. It
  holds with no timing premise. {decl}`Cadence.system_run_positional_log_safety`,
  {decl}`Cadence.system_log_gapless`
* *Blocks agree*: a slot whose vector holds a proposal is a block, and two
  correct validators' blocks agree position by position.
  {decl}`Cadence.system_run_positional_block_safety`
* *Every slot's Chorus gets what it needs from its caller*,
  {cite}`cor:chorus-correctness-within-cadence`: in every run that meets the
  timing model, each slot's Chorus finalizes by `T_s + Λ`, where `T_s` is
  the later of GST and the slot's deadline. {decl}`Composed.corollary4`
* *Bounded concurrency*, {cite}`lemma:cadence-bounded-concurrency`, at
  `𝓑 = B`, the gate's width. {decl}`Composed.boundedConcurrency`
* *Liveness*, {cite}`def:liveness`: every slot has a vector in every
  correct log by `T_s + Λ`. {decl}`Composed.liveness`
* *Censorship resistance*, {cite}`def:censorship-resistance`, with
  `c = Λ`: from `GST + Λ`, a correct proposer's proposal is in every
  correct log by `T_s + Λ`, and its slot is a block there.
  {decl}`Composed.censorship`, {decl}`Composed.block_censorship`

*The modules.* Each module meets the paper's specification of it, every
property proven:

* *Chorus* meets {cite}`mod:slotconsensus`: agreement, proposal
  inclusion, hiding (its protocol half), quiescence, termination within
  `5Δ + ℓ_MVBA` ({cite}`lemma:chorus-termination`) and totality within
  `Δ` ({cite}`prop:chorus-totality`). {decl}`Chorus.slotConsensusFull`,
  {decl}`Chorus.chorusWithTotality`
* *The gate* meets {cite}`mod:orchestrator_2` with no slot skipped,
  `B`-boundedness, and totality and recovery given what they assume of
  their caller. {decl}`FixedSchedule.gateFull`,
  {decl}`FixedSchedule.gateWithTotality`
* *The MVBA*, the supplement's leader-based protocol, meets
  {cite}`mod:mvba`: agreement, integrity, external validity, quiescence, and
  termination within an explicit `ℓ_MVBA` of order `fΔ`. {decl}`Mvba.mvbaFull`

*What the claims rest on.*

* *Environment premises*, for every claim except MCP Safety and the
  agreement of blocks: partial
  synchrony, in which after GST a correct validator acts on a correct
  validator's message within `Δ` of its sending; synchronized clocks, on
  which every timer fires exactly at its landmark; and the configuration's
  constraints on the gate's parameters. The gate's bounds and the composed
  claims take local steps to need no time (`δ = 0`), as the paper does;
  Chorus's bounds carry an explicit `δ` term and are quoted above at
  `δ = 0`, and the MVBA's hold for any `δ`. The full list is one page, [Premises.md](../Premises.md).
* *Cryptography*, stated as assumptions: each signed message is
  attributed to its signer, so signatures cannot be forged; threshold
  encryption keeps a proposal hidden until the decryption shares are
  released.
* *Modelling idioms*, which {chapter ModelIdioms}[chapter 4] explains: the network keeps every
  message once sent, and protocol steps react only to the presence of
  messages; the state of all validators is one global state, in which each
  step reads its own validator's records and the network; Chorus's timers
  are one shared phase that the environment advances and every
  validator's guards read, a global read standing for each validator's
  own clock; Byzantine
  validators act through explicit adversary actions; Chorus is modelled
  for one slot, with erasure coding abstracted.
* *Trusted tools*: Lean's kernel, and Veil's translation of each model
  into the conditions proven about it. SMT solver results are rebuilt as
  Lean proofs and checked by the kernel.

Every theorem is checked by Lean's kernel from Lean's three standard
axioms, and [Cadence.lean](../../Cadence.lean) pins the axioms of each.
:::

Cadence is a Byzantine fault-tolerant consensus protocol in which several
proposers contribute to every slot and consecutive slots run in an
overlapping pipeline. This project verifies it with machine-checked proofs.
The protocol is written as models in Veil, a language for describing
distributed protocols as state machines, embedded in the Lean proof
assistant. The models follow the paper's own decomposition: Chorus, the
consensus of one slot; the MVBA that Chorus runs when its fast path fails;
the orchestrator, which opens the slots (on this branch the gate of a
fixed schedule); and the glue that runs one Chorus
instance per slot and assembles the log. Each is proven against the paper's
specification of the module it implements, and the claims above follow from
those proofs. The pages of this guide show the compiled declarations
themselves, and every status box on them is computed from the proofs while
the guide builds.

{figure "docs/diagrams/modules-contracts.svg" (caption := "The modules, the contracts between them, and the composed claims.")}

The guide is one story, read front to back. Each chapter opens with a line
saying what it covers and what it assumes, so you can stop where your
question is answered or skip to the part you want to check. The last
chapter, {chapter Glossary}[Terms and codes], defines every term and code
the guide uses in one sentence each.

{chapterList}

{include 1 CadenceGuide.Chapters.Approach}

{include 1 CadenceGuide.Chapters.Claims}

{include 1 CadenceGuide.Chapters.ReadingModel}

{include 1 CadenceGuide.Chapters.ModelIdioms}

{include 1 CadenceGuide.Chapters.Contracts}

{include 1 CadenceGuide.Chapters.Components}

{include 1 CadenceGuide.Chapters.Checking}

{include 1 CadenceGuide.Chapters.OpenIssues}

{include 1 CadenceGuide.Chapters.Glossary}
