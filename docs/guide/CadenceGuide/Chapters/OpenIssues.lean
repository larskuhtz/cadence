/-
Chapter 8 of the guide: Open issues and further work.
-/
import CadenceGuide.Elements
import CadenceGuide.ChapterList

open Verso.Genre Manual
open CadenceGuide

set_option pp.rawOnError true

#doc (Manual) "Open issues and further work" =>
%%%
file := "open-issues"
%%%

_What is open, and what is planned._

Everything this development claims is proven and axiom-pinned, and the
premises of every claim are shown to hold together in one model. The open
items are places where the development could go further. Their one home is
[TODO.md](../../../TODO.md), and this chapter summarises them by kind.

# Open issues

*The fixed schedule.* The composed witness is a run in which no correct
validator declines and GST is `0`, so the claims about declining hold there
only vacuously, and no model shows their premises holding together on one
clock; an argument that they can is given, as an argument, in
[Premises.md](../../../Premises.md#05-the-composed-witness-every-line-at-once)
§0.5. Two further runs would exercise them: a composed run with a
stall before GST, during which the gate blocks and correct validators
decline, and a run in which a validator declines a slot and later
participates in it. The fixed schedule's own claims were checked for
unused premises by reading; the transitive analysis the other claims had
is open for them.

*The paper.* The review of the paper produced findings for its authors,
grouped and listed in [PaperAlignment.md](../../../PaperAlignment.md) §6;
sending them is open, and each stays open on the paper side until the authors
resolve it. Two further items keep the development tied to the paper: a
re-check at each new paper commit, by the procedure of
[PaperAlignment.md](../../../PaperAlignment.md) §1, before that commit can
become the target; and, on `master`, a check that the supplement's
practical Conductor, its deployable variant of the Conductor, behaves as the
verified Conductor's contract allows.

*Soundness instruments.* Evidence a machine could add to what a human
checks:

* the locality rules of [Locality.md](../../../Locality.md): every action
  is checked against them by hand, as {chapter ModelIdioms}[chapter 4]'s
  audit table records for Chorus, and a checker applying them would make
  the audit a machine check (the V line); every model conforms to the
  rules (§7), and every receiver check is the correct receiver's (§4.2);
* on `master`, a reference ACS built from the MVBA (the A line), so that
  the assumed module has a message-passing implementation beside its ideal
  model; on this branch the gate replaces the ACS;
* a model of the threshold-encryption class, the one primitive class without
  an instance, to show its assumptions are consistent;
* a Chorus run through the MVBA path, so the certificate bridge between Chorus
  and the MVBA is shown satisfiable at the composed instance;
* an in-build reachability trace for Chorus, for which the monitor's fixture
  stands in.

[ChorusDesign.md](../../../ChorusDesign.md) §9 is the home of the items
specific to Chorus.

# The external audit

An external audit of the development, created by
[Aristotle (Harmonic)](https://aristotle.harmonic.fun), checked three
questions: whether the model implements the protocol faithfully, whether the
paper's claims are covered, and whether the proofs and the documented
arguments are sound. It audited revision `bfeee8c` of this repository in
August 2026, against version 2 of the paper on arXiv. The report is kept as
it was written for that revision; a note under each finding says whether
it is closed, and by which commit:
[AuditReport.md](../../../AuditReport.md).

# History

How the verification reached its current state, build by build, with the
decisions and the failures that shaped it, is
[History.md](../../../History.md). It is a ledger of past states: for the
current state, read this guide.

# Further work

[TODO.md](../../../TODO.md) lists the directions it would be worth taking,
each with the reason:

* *in the Veil tool*: liveness checked inside the models, as safety is, and
  the cause of a solver divergence seen with withheld contract fields;
* *in the monitor*: an MVBA leg, so fallback-path traces can be checked, and
  wider trace coverage;
* *in scope*: an MVBA validity indexed by the slot, planned, so that the
  certificate bridge stands for unforgeability within one slot alone;
  Chorus over many slots, epochs with rotating proposers, and a
  latency bound through the commit-certificate route;
* *in the models' hygiene*: candidates for merging actions, clearer names, and
  consistent formatting.
