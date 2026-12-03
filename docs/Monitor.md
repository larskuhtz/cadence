# The model-conformance monitor

*The monitor that replays implementation traces against the Chorus model.
[The guide's chapter 7](https://larskuhtz.github.io/cadence/guide/checking/) places it outside every trust base;
this page is the authority for its design and its flags.*

The proofs in this repository establish Chorus's safety invariants over *all*
reachable states of the **model**. That leaves a complementary question, and
it is the one an auditor of a running system asks next:

> Does an execution of the real implementation refine the model?

The monitor answers it for a concrete recorded execution. It replays a
projected implementation trace against the model and reports whether the model
**accepts** (simulates) it.

It is **not** model checking — there is no state-space
exploration — and it is not a re-proof. It runs the model's *own* action
bodies, one trace label at a time, and a failed `require` (guard) means the
implementation diverged from the model at that step.

## 1. What it establishes, and what it does not

* **Establishes**: this recorded run is a behaviour of the model. Every safety
  property proven of the model therefore holds along this run.
* **Does not establish**: that *all* runs of the implementation are behaviours
  of the model (that would be a refinement proof, not a check), nor anything
  about liveness. The monitor is a refinement/**safety** check.

Its practical value is as a *test oracle*: because the acceptance criterion is
the model's own guards, it catches ordering and prerequisite bugs that
hand-written assertions in an implementation test suite would not, and it
reports them in the vocabulary of the proven properties.

The fixture run is also a reachability check on the model:
`traces/fast_path_positive.jsonl` drives three correct validators through the
full fast path to `finalize_commit` against the model's extracted actions.
CI runs the monitor suites on every commit (`scripts/container.sh monitor`,
in [.github/workflows/verify.yml](../.github/workflows/verify.yml)), so an
edit that made finalization unreachable turns that step red. The
non-vacuity witness for Chorus is in the build:
[Chorus/Witness.lean](../Cadence/Chorus/Witness.lean) exhibits one model
and run meeting every premise of the Chorus liveness claims, in which a
correct validator finalizes. Chorus carries no in-build `sat trace`
([TODO.md](TODO.md) § Soundness has the two blockers).

## 2. How the pieces fit together

```
   Rust sim run (n = 3f+1 = 4)                Veil Chorus model
   ────────────────────────────               ─────────────────
   the implementation's sim harness            veil.gen.executableActions
     feature `trace-emit`                        emits  Chorus.NextAct.extracted
        │  emits JSONL in the                          │  (per-label executor,
        │  model's Label alphabet                      │   no O(nᵏ) enumeration)
        ▼                                              ▼
   chorus_*.jsonl  ─────────────▶  step : Label → State → outcome
                                   (run the model's action body for the label)
                                         │
                                         ▼
                             ACCEPTED  /  NOT ACCEPTED (guard failed)
```

The model side needs no new trust: `veil.gen.executableActions` emits an
*executable* form of the same action bodies the verification conditions are
generated from (see [Dependencies.md](Dependencies.md) §5).

## 3. Two stages: observable emission, then model-side bridging

To keep the emitter model-unaware — and to make acceptance *witnessed* rather
than *reconstructed* — emission and projection are split.

* **Stage A — observable emission** (implementation side). The emitter emits
  only the model actions it can *witness* in a run: `vote`,
  `aggregate_fastqc_*`, `cast_fast_commit`, `broadcast_commitqc_*`,
  `finalize_commit`, `advance_*`. It observes them at two composition
  surfaces — the **network** (each node's outbound votes and casts, via a
  generic egress observer) and the **`SlotConsensus` interface**
  (finalization). It does not emit, or need to know about, the model's
  internal steps.
* **Stage B — internal-step bridging** (monitor side). Some model actions are
  purely internal — `commit_sign_*` (implicit in casting a fast-commit vote)
  and `commit_assign_*` (implicit in finalizing) — and have no observable
  event. Before each observed label the monitor applies every *enabled*
  internal action to a fixpoint: the ε-closure of the model's silent
  transitions.

### 3.1 Why Stage B is sound

The saturation only ever applies actions the model itself **enables**, so it
cannot manufacture unjustified state. A `cast_fast_commit` with no preceding
FastQC still fails, because `commit_sign` is not enabled in that state — the
bridge cannot invent the missing prerequisite. Termination is likewise
structural: the internal actions are monotone and range over the small
node/root domains of the concrete instance.

This is exactly why the two-stage design catches bugs that an
emitter which *reconstructed* the schedule would have masked: see the
`drop-fastqc` row in §6.

## 4. The pieces, in this repository

| File | Role |
|---|---|
| [Cadence/Monitor/ChorusMonitor.lean](../Cadence/Monitor/ChorusMonitor.lean) | the hand-written monitor: instantiation, a JSONL→`Label` decoder with one arm per constructor, the trace fold, and a `main` reading JSONL from stdin. **The test oracle.** |
| [Cadence/Monitor/MvbaStub.lean](../Cadence/Monitor/MvbaStub.lean) | the stand-in for Chorus's MVBA class constraint (Chorus `instantiate`s `MVBASafety` over four abstract sorts): state and message `Unit`, the value a finite meta-block representation (an entry-vector record and a FallbackQC flag per entry) with the three projections Chorus's `Theory` needs, and a *silent* instance of the class that never decides — a consistent model of `MVBASafety` under which every guard reading it is decidable. Shared by both monitors; its coverage consequence is §8. |
| [Cadence/Monitor/ChorusMonitorGen.lean](../Cadence/Monitor/ChorusMonitorGen.lean) | the same monitor with its instantiation produced by Veil's `#gen_monitor` instead of hand-written. Must agree with the oracle on every fixture. |
| [Cadence/Monitor/Alphabet.lean](../Cadence/Monitor/Alphabet.lean) | the published alphabet: the monitor's alphabet **is** the constructors of `Chorus.Label`, reflected mechanically so it cannot drift from the model. Each action is tagged **observable** (Stage A emits it) or **internal** (Stage B inserts it). |
| [Cadence/Monitor/TraceMutate.lean](../Cadence/Monitor/TraceMutate.lean) | the trace-mutation tool: corrupt a valid trace in a way that models a class of implementation bug. |

The monitor runs on the Lean **interpreter** (`lean --run`); it needs no
compiled binary. It runs from the **built** modules: `lake build` builds
everything under [Cadence/Monitor](../Cadence/Monitor) with the rest of the
library, and each one with a `main` has a driver under
[scripts/monitor](../scripts/monitor) that only imports it, so a run loads
the olean instead of elaborating the monitor's source. The scripts below
`lake build` the module before running it
([scripts/monitor/env.sh](../scripts/monitor/env.sh)), a no-op when it is
current, so after a source edit they rebuild it rather than run stale code.

## 5. Usage

```bash
# Check a JSONL trace (read from stdin) against the model:
scripts/run-chorus-monitor.sh < traces/fast_path_negative.jsonl
#   → ACCEPTED — 18 step(s) simulated by the model ✓        (exit 0)

# Run the #gen_monitor-generated variant instead of the hand-written oracle:
CHORUS_MONITOR=ChorusMonitorGen \
  scripts/run-chorus-monitor.sh < traces/fast_path_negative.jsonl
```

The monitor binary also *serves the emitter contract*, so an emitter author
never has to read the Lean (flags are forwarded by the runner script):

```bash
scripts/run-chorus-monitor.sh --alphabet             # the action alphabet, as JSON
scripts/run-chorus-monitor.sh --rust-emitter-stub    # a Rust trait skeleton to implement
scripts/run-chorus-monitor.sh --check-trace-alphabet < trace.jsonl   # syntactic check only
scripts/run-chorus-monitor.sh --node 0 < trace.jsonl # single-node projection (§7)
scripts/run-chorus-monitor.sh --help
scripts/run-chorus-monitor.sh --version
```

Exit codes: `0` accepted / ok · `1` model rejection (semantic) · `2` usage or
I/O error · `3` alphabet mismatch (syntactic). Keeping `1` and `3` distinct is
deliberate: a trace the monitor cannot *decode* is an emitter/alphabet
problem, and reporting it as a model rejection would be misleading.

### Trace format

One JSON object per line, positional arguments:

```json
{"action": "vote", "args": [0]}
{"action": "aggregate_fastqc_pos", "args": [0, 0, 1, [0,1,2]]}
{"action": "advance_to_deadline"}
```

`args` may be omitted when empty. Node and merkle-root arguments are integers
(`Fin 4` / `Fin 2`); a node set is a JSON array of integers; an MVBA value
(a meta-block representation) is a JSON array of four entries, each `null`
(negative), a root index (positive, held by a FastQC) or `{"fallback": k}`
(positive on root `k`, held by a FallbackQC); the MVBA's abstract state is
not observable and is written `null`
(`mvba_step` takes exactly `[null]`). Blank lines and lines starting with
`//` or `#` are ignored. The alphabet the emitter must follow is served by
`--alphabet`; it is reflected from the constructors of `Chorus.Label`, so it
cannot drift from the model.

## 6. Validation: mutation testing

[scripts/test-monitor-divergence.sh](../scripts/test-monitor-divergence.sh) starts from a model-ACCEPTED trace (by
default the one emitted from a real run), applies each mutation in
[TraceMutate.lean](../Cadence/Monitor/TraceMutate.lean), and asserts the monitor **rejects** the result at the guard
that should fail:

```
shrink-quorum  → NOT ACCEPTED at aggregate_fastqc_neg  (undersized <2f+1 QC)
forge-quorum   → NOT ACCEPTED at aggregate_fastqc_neg  (non-voter in a QC)
drop-commitqc  → NOT ACCEPTED at finalize_commit       (no commit certificate)
drop-fastqc    → NOT ACCEPTED at cast_fast_commit      (cast with no FastQC — unbridgeable)
swap-verdict   → NOT ACCEPTED at aggregate_fastqc_pos  (wrong pos/neg verdict)
reorder-vote   → NOT ACCEPTED at aggregate_fastqc_neg  (QC before its evidence)
dup-finalize   → NOT ACCEPTED at finalize_commit       (double finalization)
```

Each mutation models a class of implementation divergence and names the guard
that rejects it, so a mutation that passed silently would itself be a failure
signal. Because
the mutations operate on the trace rather than on the model or the
implementation, this suite keeps working, and grows in coverage, as the
implementation lands more behaviour and the emitted traces get richer.

The two regression suites:

```bash
scripts/test-chorus-monitor.sh       # acceptance: both monitors on every fixture, must agree
scripts/test-monitor-divergence.sh   # negative: every mutated trace must be REJECTED
scripts/test-single-node-monitor.sh  # the single-node projection mode of §7
```

All three run on every commit via `scripts/container.sh monitor` (the
`verify` workflow's monitor step) — against the `verified` image, over
oleans the verification stage has just rebuilt from the same sources. Each
suite checks its modules' oleans once and then runs every trace against
them.

## 7. Single-node projection mode (`--node i`)

`--node i` monitors one selected node in isolation, given a whole-system
observable trace: node `i`'s own actions are **validated** under the
all-correct instance (so the `2f+1` thresholds are the real ones), while every
other node's message is **admitted** from the trace by writing its facts
through the model's own `byz_*` actions under that sender's own
single-Byzantine instance — each a valid `|byz| ≤ f` instance.

The per-instance cap does not bound the number of distinct senders admitted:
`State` is independent of the Byzantine instance, so admitted facts accumulate
in one threaded state while node `i`'s guards read them under the all-correct
instance. That makes `n = 3f+1` a pure quorum-threshold parameter, decoupled
from the number of monitored nodes.

Soundness rests on the same property as the network abstraction: the model
reads environment facts only in guards, in positive position — the monotone
contract of [ChorusDesign.md](ChorusDesign.md) §3.1–§3.3. As everywhere in
this document, it is a refinement/safety check, not liveness.

Current coverage: the negative fast path with proposer = node 0, matching the
current emitter. The positive path and the fallback path are more admit rules
on the same mechanism.

## 8. Instance and scope of the current cut

`n = 3f+1 = 4`, `f = 1`, a single slot, **empty** Byzantine set (all four
nodes correct — the deployment the all-correct sim exercises), proposal index 0
mapped to model proposer node 0, and every root well-encoded
(`well_encoded := fun _ => true` in the `Theory` instantiation — the
fixtures' proposals are honestly encoded; an invalid-encoding trace would
instantiate it `false` at the offending root). The sim's data-availability layer is stubbed,
so every node votes negative and finalization runs the **negative fast path**;
the emitter emits the observable actions of that path.
`traces/fast_path_positive.jsonl` additionally exercises the positive guards
by hand.

Why a concrete instance is not a soundness compromise: the model's safety
theorems are proven **universally** (every `n = 3f+1`, every Byzantine set of
size ≤ f), so no instantiation is required for the properties to transfer —
the instance only fixes which run is being checked. The trace additionally
pins the nondeterminism at the monitored components' boundary. See
[ChorusDesign.md](ChorusDesign.md) §3 and
[Architecture.md](Architecture.md) §4.

**The MVBA leg is a coverage gap.** Chorus consumes the MVBA as the class
constraint `MVBASafety` over four abstract sorts, and no implementation
event corresponds to them: the MVBA's internal state and messages are not
observable at the Chorus trace boundary, and the emitter does not emit
decisions. The monitor
therefore instantiates the constraint with the **silent stub** of
[Cadence/Monitor/MvbaStub.lean](../Cadence/Monitor/MvbaStub.lean) —
state and message `Unit`, a `decided` relation that never holds — under
which the oracle step `mvba_step` is a silent no-op (tagged *internal*, so
Stage B absorbs it) and the decision handlers `on_mvba_decide_*` and
`mvba_terminate`, the fallback commit vote `cast_fb_commit` (it
reads the validator's own decision), and the decision handoff
`send_mvba_cert` and `accept_mvba_commitqc` (no decision outputs a
certificate under the stub, and nothing is certified, so `decidedCert` and
`accept` never hold), can **never be enabled**: a trace carrying a fallback-path
decision is rejected at the first handler. That is a limit of the monitor,
not of the model — the model's MVBA is the verified `Mvba` instance
([Cadence/System.lean](../Cadence/System.lean)) — and closing it means giving the monitor a real
MVBA leg: either a concrete executable `MVBASafety` instance driven by
MVBA-level trace events (the `Mvba` model's own extracted actions would
do), or an emitter that observes decisions at the `MVBA.decide` interface
so that a decision event can seed a `decided`-true stub state. The fixtures
under [traces/](../traces) are fast-path only and never reach the MVBA, so they are
unaffected.

**The participation inputs.** The model's
sending rules require `participating i ∧ ¬ abandoned i`, so a trace must
open with a `participate` event per node (the slot's `open`), and
`broadcast_commitqc_*` carries its sender as the first argument. The fixtures under [traces/](../traces) were edited by hand to
match, and the emitter has to learn both. Recording a proposal needs
participation too ([FixedSchedule.md](FixedSchedule.md) §2.3): the model's
`record_chunk` requires `participating i` of its recipient, so a node's
`participate` event has to precede its `record_chunk`, and the fixture
[reject_record_before_participate.jsonl](../traces/reject_record_before_participate.jsonl)
is rejected at that guard. `abandon` forwards to the MVBA's
`abandon()`, which the silent stub never enables (its `Unit` state cannot
record `abandoned`), so a trace that abandons is rejected there: the same
coverage gap as the decision handlers. In single-node mode another node's
`participate` is dropped, and another node's commit certificate is admitted
as that node's message.

**Declining a slot** ([FixedSchedule.md](FixedSchedule.md) §2.2). `decline`
is an event of the alphabet, with the node as its argument, and both
monitors decode it. The fixture
[declined_slot.jsonl](../traces/declined_slot.jsonl) is a slot that every
node declines after the deadline: no node participates, the declining
votes form the `⊥` FastQCs, and each node casts its fast commit vote,
takes the commit certificate and finalizes the empty outcome, all through
the rules a validator that declined runs. The model accepts it, so the
declined path reaches finalization by execution.
[reject_decline_after_participate.jsonl](../traces/reject_decline_after_participate.jsonl)
is rejected at `decline`'s guard: a node that participates does not
decline. In single-node mode the monitored node's own `decline` is
validated, and another node's is admitted as that node's `⊥` vote entry.

**The fired-once guards** (S1b, [Bounds.md](Bounds.md) §6.4.7). Every fair
action refuses to fire a second time: a validator aggregates a given
FastQC once, a collector broadcasts one commit certificate per proposer, a
proposer's chunk is delivered to a given validator once, and so on. A trace that
repeats such a line for the same actor is therefore rejected at the repeat.
The fixtures repeat none and pass unchanged. An emitter must emit each such
event once per actor, and must not map the certificate *re-broadcast* on
receipt (Algorithm 4, line 35 (`line:fast-rebroadcast-commitqc`)) to `broadcast_commitqc_*`: in the
model that re-broadcast is part of finalizing. The internal steps the monitor
inserts (`commit_sign_*`, `commit_assign_*`) carry their guards too, so the
saturation of Stage B still reaches a fixpoint. Single-node mode admits
another node's commit certificate through the adversary's assembly
capability `byz_broadcast_commitqc_neg`, under that node's own
single-Byzantine instance, since the collector's correct rule now requires a
correct collector. Both decoders learned the three new Byzantine labels
(`byz_broadcast_commitqc_pos`, `byz_broadcast_commitqc_neg`,
`byz_redisseminate_chunk`).

**Messages carry their sender** ([Locality.md](Locality.md)). A validator
acts only on its own state and on what it received, and the alphabet
follows. `propose` sends every validator its chunk in the same step, so a
positive fixture goes straight from `propose` to `record_chunk`; a correct
`fb_sign_pos` sends every validator its chunk in its own step
(Algorithm 5, line 12 (`line:fb-redisseminate`)), and an emitter maps a
fallback signer's chunk sends to that event; the adversary's chunk send is
`byz_send_chunk`. A vote is received by `receive_vote_pos`/`receive_vote_neg`
before the fallback-entry rule reads it. The commit step is six routes,
`commit_assign_{pos,neg}_{fast,fb,mvba}`, each naming the certificate's
sender; the MVBA handoff is `send_mvba_cert`, then `accept_mvba_commitqc`
with its sender; the fallback commit certificate is `broadcast_fbcommitqc`
over an entry vector, the sort `mentries` (four entries, each null or a root
index). Stage B inserts the two fast routes, over every collector; the other
four routes are internal too but cannot fire under the silent MVBA.

Future scope, in rough order: positive-path emission; finer per-message
emission (individual votes and casts observed at the network boundary rather
than derived from the certificates); the MVBA leg above; multi-slot
(Conductor) traces; and Byzantine validate-vs-admit tagging.

## 9. Where the emitter lives

The Rust emitter is part of the implementation repository, not this one: a
`trace-emit` feature on the Chorus sim crate that observes each node's actual
network egress (which nodes broadcast votes and fast-commit votes) plus the
finalization interface, and emits the **observable** actions in the model's
`Label` alphabet. Quorum arguments come from the certificates' verified signer
sets, so a node that broadcast a vote but never made it into a QC is still
recorded as a voter — the trace reflects what happened on the wire, not just
what the certificates imply.

Everything the emitter needs from this repository is served by the monitor
binary itself (`--alphabet`, `--rust-emitter-stub`, `--check-trace-alphabet`),
which is what keeps the two sides from drifting.
