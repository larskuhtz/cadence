/-
Chapter 2 of the guide: Claims, premises, witnesses.
-/
import CadenceGuide.Elements
import CadenceGuide.PremiseCover
import CadenceGuide.Findings
import CadenceGuide.ChapterList

open Verso.Genre Manual
open CadenceGuide

set_option pp.rawOnError true

#doc (Manual) "Claims, premises, witnesses" =>
%%%
file := "claims"
%%%

_Each end claim with where its premises are stated, the models that meet them, and what the review found in the paper; no Lean needed._

The front page states each claim in a sentence. This chapter gives each one
as the kernel checked it, and then asks the three questions an auditor asks
of a conditional theorem: what does it assume, can the assumptions hold at
all, and are they the right ones? The first two have machine-checked
answers. The third is the auditor's, and the chapter ends with what the
review of the paper found that bears on it.

# The claims at a glance

Each row is one result as the kernel checked it: the paper's statement it
proves, the theorem, what the theorem concludes, its bound where it has
one, and the premises it takes. A bound is quoted at the paper's `δ = 0`
where the theorem fixes it, and a tighter bound is named where one is
proven. The premise ledger, [Premises.md](../../../Premises.md), gives
each premise in plain words.

:::table +header
*
  * Paper result
  * Theorem
  * What it concludes
  * Bound
  * Premises
*
  * MCP Safety: {cite}`def:safety`, {cite}`lemma:cadence-safety`
  * {decl}`Cadence.system_positional_log_safety`, {decl}`Cadence.system_log_gapless`
  * Two correct validators never hold different entries at one position of their logs, and no correct log has a gap, in every reachable state.
  * —
  * No run premise. The modules' configurations, and `hbyz` (below).
*
  * {cite}`thm:chorus-correctness`: Chorus meets {cite}`mod:slotconsensus`
  * {decl}`Chorus.slotConsensusFull`, {decl}`Chorus.chorusWithTotality`
  * Every field of the module, and termination and totality within the bounds.
  * Termination `5Δ + ℓ_MVBA + 9δ`, tight `4Δ + ℓ_MVBA + 9δ`; totality `Δ + 2δ`.
  * [Premises.md](../../../Premises.md#1-the-claims-and-their-premises) §1, the Chorus rows.
*
  * The gate of the fixed schedule meets {cite}`mod:orchestrator_2`
  * {decl}`FixedSchedule.gateFull`, {decl}`FixedSchedule.gateWithTotality`
  * Every field of the module, no slot skipped among them; totality and recovery given what they assume of their caller.
  * Boundedness `B`; recovery `Λ`.
  * [Premises.md](../../../Premises.md#10-the-gates-timed-claims) §10.
*
  * The MVBA meets {cite}`mod:mvba` ({cite}`thm:agreement`, {cite}`thm:termination`)
  * {decl}`Mvba.mvbaFull`
  * Every field of the module.
  * Termination within `ℓ_MVBA`, of order `fΔ`, for any `δ`.
  * [Premises.md](../../../Premises.md#1-the-claims-and-their-premises) §1, the Mvba rows.
:::

MCP Safety and its gapless logs hold in every reachable state and take no
premise about runs. The modules' timed claims hold in every run that meets
their premises.

# The composed claims, as stated

These theorems speak about the composed system: the per-slot consensus
Chorus, its slots opened by the gate, with the supplement's MVBA inside each
Chorus instance, for `n = 3f + 1` validators of which at most `f` are
Byzantine. Each is shown below as it is stated in the development: its
description, a box computed when this guide is built, and the formal
statement, collapsed.

The box records two things. *Axioms* are the axioms the kernel found in the
proof; the build fails on anything beyond Lean's standard three. *Conditional
on* lists every module contract the theorem takes as a hypothesis, with what
discharges it. The claims here take none: every contract of the composed
system is filled by a model's proven instance.

## MCP Safety

{claim Cadence.system_positional_log_safety}

The statement takes the three modules' configurations and one hypothesis,
`hbyz`: the gate and Chorus agree on which validators are Byzantine. It is a
configuration fact, so the front page leaves it out.

## No gaps

{claim Cadence.system_log_gapless}

The composed timed claims on the fixed schedule, Corollary 4, bounded
concurrency, Liveness and Censorship resistance, are established in the
stages after X1 ([FixedSchedule.md](../../../FixedSchedule.md) §6).

# Claim, premise, witness

A conditional theorem is only as good as its premises, so the premises play
the role of the claim's axioms. Four properties of a premise set matter, and
the development settles three of them by machine:

* *Completeness.* The claim is proven from exactly the premises it states,
  and the kernel checks the proof with no further axiom. Nothing is assumed
  that the statement does not show.
* *Consistency.* All premises of a claim hold together in one model, a
  *witness*. A claim whose premises could never hold together would be true
  and say nothing.
* *Each premise is used.* Every premise is consumed by some step of the
  proof, so none can be dropped without a replacement.
* *Plausibility* is the auditor's judgement: whether the premises describe
  the runs a real network and a real implementation produce. No tool checks
  it, and [the premise ledger](../../../Premises.md) gives each premise a line on why it is
  plausible and which sentence of the paper it formalises.

# How these premises differ from textbook partial synchrony

Textbook partial synchrony bounds message delay after GST and says little
else. The timed claims assume a little more, as the paper does. Each
difference, with why it is plausible:

* *Synchronized clocks and exact timers*, (P-phase), (T-timer), (P-open).
  The run has one clock that every validator reads, and a timer fires
  exactly when the clock reaches its landmark; in Chorus the timers are one
  shared `phase` ({chapter ModelIdioms}[chapter 4]). There is no clock skew
  and no timer drift. _Plausible_ as the paper's own setting: it assumes
  synchronized clocks and one global timeline
  ({cite}`subsection:mcp-overview`). A deployment with skewed clocks meets
  it only up to the skew, which the development does not model.
* *Local steps take no time* (`δ = 0`). The gate's bounds assume it.
  Chorus's own bounds carry an explicit `δ` term, and the MVBA's hold for
  any `δ`.
  _Plausible_ where computation is fast against the network, and it is the
  paper's model throughout.
* *The inclusive deadline*, (P-incl). Chorus's timed proposal inclusion,
  `Chorus.within_proposal_recorded_incl`
  ([Chorus/Inclusion.lean](../../../../Cadence/Chorus/Inclusion.lean)), counts a chunk that arrives
  exactly at the deadline, at a validator that participates, as on time.
  _Plausible:_ an implementation processes its inbox before the timer that
  closes it at the same instant. The paper's proof relies on this reading
  without stating it (P19).
* *The certificate bridge*, (ValidBridge). The MVBA's validity check is
  Chorus's certificate check. _Plausible:_ certificates are publicly
  verifiable, so a value is valid exactly when the certificates it carries
  verify.

# What non-vacuous means here

A premise set is non-vacuous when it can hold, and here that is a theorem
for each module's timed claims: one model and run meets all their premises
at once ({decl}`Chorus.termination_premises_satisfiable`,
{decl}`Mvba.termination_premises_satisfiable`,
{decl}`FixedSchedule.Witness.premises_satisfiable`, among others). A
module's own witness can rest on inputs its caller never supplies, so
non-vacuity does not compose the way safety does
([CompositionContracts.md](../../../CompositionContracts.md#vacuity-does-not-compose) §7, "Vacuity
does not compose"); the witness of the composed system on the fixed
schedule is stage X3 of [FixedSchedule.md](../../../FixedSchedule.md) §6.

The second half is that each premise is used. A transitive analysis of the
proof terms found every premise of every claim consumed by some step, with
two kinds of exception
([Premises.md](../../../Premises.md#7-independence-every-premise-is-used) §7).
The timed MVBA claim does not use its antecedent that every proposal is
valid, because the model's `propose` checks validity itself; the antecedent
stays, as the paper's caller condition of {cite}`mod:mvba`. And a slot's
non-empty proposer set is used only by Chorus's contract instance, to show
that its runs exist.

That is the formal bar: one model, and every premise used. Above it, the
auditor judges whether each premise is one the real system meets; the
ledger is written for that judgement.

# The paper target and the findings

## The target

Every claim is about one revision of the paper, `48cac9a`, its main body
together with the internal supplement; {chapter Approach}[chapter 1] says
what that means and how the guide cites it.

## What to accept against the paper

Every rule of the target is modelled, and where a model differs from the
paper the difference is one of a few kinds an auditor accepts or rejects as a
whole. The main ones:

* *One model per slot, no wire format.* Chorus models one slot's instance.
  Signature domain tags, slot checks, the threshold-encryption operations and
  individual decryption shares are not modelled: each message type is its
  own relation, and hiding is a property of the cryptography, stated as an
  assumption.
* *No crashes, no persistence.* With state persisted before each send, a
  crash and restart looks to every other validator like a pause, and the
  models' runs pause. Termination under crashes is not claimed.
* *Over-approximations.* Where a rule would need to read the absence of a
  message, the model allows more runs instead: the MVBA enters the first
  view on `propose`, not the view of the highest retained timeout
  certificate. The glue's handlers are separate, later steps rather than
  atomic with their events, and the gate's openings may fire late.
  Every safety claim covers the paper's runs because they are among the
  model's; the timed claims close the extra freedom with their premises.
* *Uninterpreted arithmetic.* The gate's width and the slot spacing are
  relations and functions constrained by order facts; the timed claims fix
  the arithmetic at their instance.
* *A chosen reading where the paper is silent.* An `upon` handler runs once,
  and a redelivered MVBA decision casts its vote once; both are findings
  below.

The full table, each row with its argument, is
[PaperAlignment.md](../../../PaperAlignment.md#510-what-remains-different-and-why) §5.10.

## The findings for the paper's authors

The review against the target produced findings about the paper's
statements, proofs, module interfaces and conventions, written up to be sent
to the authors. None of them is a flaw in the protocol: the properties are
proven of the modelled protocol, and where the paper uses a condition it does
not state, they are proven under that condition. They fall into three
groups:

* *correctness argument*: a proof step rests on something the cited
  statement or module does not provide, although the claim itself holds;
* *open question*: the paper leaves a rule, a convention or a choice
  unstated, and the model takes one reading;
* *presentation*, *hygiene* or *slack*: the claims and their proofs stand
  as written, and where the proof gives more than the statement says, the
  model confirms it by proof.

The table is read from the findings' home when this guide is built.

{findings}

The findings that quote the supplement need it to be checked. Auditors can
obtain the paper sources at the target revision, the supplement included,
and all of it is to be made public
([PaperAlignment.md](../../../PaperAlignment.md#9-scope-and-access) §9).
Each finding, with the paper's text, why it matters and a suggested
correction, is
[PaperAlignment.md](../../../PaperAlignment.md#6-findings-for-the-papers-authors) §6,
the page for the authors.

# Further detail

* [Premises.md](../../../Premises.md) — every premise of every claim, the
  modules' own claims included, with role, plausibility, witness and use.
* [CompositionContracts.md](../../../CompositionContracts.md#6-the-composed-system) §6 — how the
  composed claims are put together from the modules' contracts.
* [PaperAlignment.md](../../../PaperAlignment.md) — the target, the review
  against it, and the findings.
* {chapter Contracts}[Chapter 5] — the module contracts, field by field.
