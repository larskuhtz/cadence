# Open items

*The project's open items. [The guide's chapter 8](https://larskuhtz.github.io/cadence/guide/open-issues/)
summarises them; this page is the authority for the list.*

Everything *claimed* in this repository is proven and axiom-pinned, and
the premises of every claim are shown to hold together
([Premises.md](Premises.md)). The items below are places the development
could go further, not gaps in what is asserted. Each says why it is worth
doing. The Chorus-specific list is [ChorusDesign.md](ChorusDesign.md) §9.
What has been done, and when, is [History.md](History.md).

## The fixed-schedule protocol change

This branch carries a change to the paper's protocol
([FixedSchedule.md](FixedSchedule.md)), and its claims are proven, with
their premises shown to hold together. What a further session could add:

* **A composed run in which correct validators decline** — the composed
  witness ([Premises.md](Premises.md) §0.5) is a regular run in which every
  correct validator opens every slot before its deadline, so the "declined"
  disjuncts of the glue's decline row and of the slot guards hold only
  vacuously there, and `Composed.decline_window` and
  `Composed.decline_votes_delivered` are not exercised. A run with a stall
  before GST, during which the gate blocks and correct validators decline,
  would exercise them; [FixedSchedule.md](FixedSchedule.md) §9 lists what
  it needs.
* **A witness in which a validator declines and later participates** —
  Chorus's witnesses for declined slots have every correct validator
  decline and none participate before finalizing; a run in which a
  declined validator later participates, with its decryption share
  released in that step ([FixedSchedule.md](FixedSchedule.md) §2.4), would
  exercise the step the glue takes when its gate reaches a declined slot
  (§2.5 there).
* **The independence analysis over the fixed schedule's claims** — the
  gate's claims, the composed claims at the gate, the batching lemma and
  Chorus's claims about declined slots were checked by reading, not by the
  transitive analysis the other claims had ([Premises.md](Premises.md) §7).

## The paper

* **Send the findings page to the paper's authors** —
  [PaperAlignment.md](PaperAlignment.md) §6. Each is open on the paper
  side; a finding the authors resolve is marked so at the next re-check.
* **Re-check at the next paper commit** — run
  [PaperAlignment.md](PaperAlignment.md) §1 against it and list it in §9,
  so the development keeps saying which paper it verifies. The commit
  becomes the target only when a session moves it.
* **On `master`: check the practical Conductor against the verified one,
  once it stabilises** — the supplement's practical Conductor (Supplement,
  Algorithm 2 (`alg:conductor-practical`)) is outside the verified surface
  ([PaperAlignment.md](PaperAlignment.md) §5.8, §9). If its behaviour is
  one the verified Conductor's contract (`OrchestratorSafety`,
  [Interfaces.lean](../Cadence/Interfaces.lean)) admits, under P9's
  narrower range `2 ≤ p ≤ W − 1`, the simpler main-body Conductor stays the
  verified one.

## Soundness instruments

* **A locality checker** — the rules of [Locality.md](Locality.md) are
  checked by hand, action by action (the guide's audit table), and a
  violation would not fail the build ([Architecture.md](Architecture.md) §4
  item 1). The rules are stated for pattern matching over names, index
  positions and polarity, with the semantic steps marked; a meta-program
  applying them would make the audit a machine check (the V line).
* **On `master`: a protocol instance of the ACS** — a reference ACS built
  from the MVBA (the A line), so that the one assumed module of the paper's
  protocol has a message-passing implementation beside its ideal model. On
  this branch the gate replaces the ACS
  ([FixedSchedule.md](FixedSchedule.md) §6 X1).
* **Chorus-specific instruments** — a model instance of `ThresholdIBE`, the
  one primitive class with no instance, and an in-build `sat trace` for
  Chorus: [ChorusDesign.md](ChorusDesign.md) §9, items 1 and 4.
* **A Chorus run through the MVBA arm** (optional) — the Chorus witness
  finalizes on the fast path, so the proposal and handoff
  families and `ValidBridge`'s completeness hold there vacuously. A second
  run through `mvba_propose` and a decision handler would show the MVBA
  certificate bridge satisfiable at the composed instance
  ([CompositionContracts.md](CompositionContracts.md) §7 item 1).

## The Veil fork

These belong to the public Veil fork ([Dependencies.md](Dependencies.md));
they are listed here because this project would use them.

* **Withheld fields still change the solver's queries** — on `master`, two
  fields of the ACS contract withheld with `veil_smt_ignore` made one
  Conductor cell diverge
  ([ConductorBounds.md](ConductorBounds.md) §7, F26). The cause is not
  diagnosed; until it is, a withheld field is not free.
* **Liveness inside the models** — liveness-to-safety, surface syntax for
  an action's fairness class, and reachability-directed trace generation
  would let the models state and check their liveness content per action,
  as they do safety; the fairness premises are hypotheses of
  plain-Lean theorems ([Liveness.md](Liveness.md) §3).

## The monitor

* **The MVBA leg** — the monitor instantiates Chorus's MVBA constraint
  with a stub that never decides, so no fallback-path trace can be checked
  ([Monitor.md](Monitor.md) §8).
* **Coverage** — positive-path emission, per-message emission at the
  network boundary, multi-slot traces (through the gate on this branch),
  Byzantine
  validate-vs-admit tagging ([Monitor.md](Monitor.md) §8).

## Scope extensions

* **Multi-slot Chorus, and epochs with proposer rotation** — the model
  fixes one slot and a configured proposer set:
  [ChorusDesign.md](ChorusDesign.md) §9, items 2 and 3.
* **A bound through the `CommitQC` route** (optional) — the timed claims
  use the main body's fallback commit round; a bound through Part I's route
  would record how the implementation's latency compares
  ([PaperAlignment.md](PaperAlignment.md) §5.7).

## Model hygiene

* **Atomic-action candidates** — `cast_commit`, `fb_vote` and `commit`
  could each replace three actions, as `vote` did; one A/B was
  inconclusive. The candidates and the measuring recipe are
  [History.md](History.md) § "Records moved out of the living documents
  (R33)".
* Retire the remaining cryptic abbreviations in state and action names;
  keep the `msg_` prefix on every network relation, which is what makes
  the monotonicity audit tractable by grep.
* Format the sources consistently against the Lean 4 style guide.
