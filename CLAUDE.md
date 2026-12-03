# Project: Cadence — machine-checked verification (Veil / Lean 4)

Standalone Lean 4 project holding the formal verification of the Cadence BFT
consensus protocol. **The audience is auditors who do not necessarily know
Lean or formal verification** — that constraint governs every documentation
decision here: claims are stated in the paper's vocabulary, evidence is
machine-derived rather than narrated, and what has to be believed by a human
is a short named list rather than an exercise in reading proofs.

**This branch, `fixed-schedule`, changes the protocol.** It is the
integration branch for Cadence on a fixed schedule: the gate in place of the
Conductor's windows and ACS, and declined slots in place of skipped ones.
[docs/FixedSchedule.md](./docs/FixedSchedule.md) is the specification of the
change and the plan; read it before anything else. Work happens in stages
(its §6), one pull request per stage, each **against this branch and never
against `master`**. Until a stage changes a model, that model is the paper's,
and everything below applies unchanged.

Read first: [the guide](https://larskuhtz.github.io/cadence/guide/) (what is
proven, what it rests on, and how to audit it; its sources are
[docs/guide/](./docs/guide/CadenceGuide.lean)), [README.md](./README.md)
(building, development, CI, the images) and [`Cadence.lean`](./Cadence.lean)
(the end theorems and their axiom pins on one page). This file carries the development workflow and the
hard-learned rules. The detailed working guide for touching the models is the
`cadence-verification` skill in [`.claude/skills/`](./.claude/skills).

## Orientation

Four Veil models plus support files, mirroring the paper's architecture:

* **`Cadence/Chorus.lean`** — per-slot one-shot BFT consensus (⊨
  `SlotConsensus`). The big one: agreement, proposal inclusion, hiding,
  speculative safety, fair-progress liveness content. It is a **model file**:
  it runs no invariant sweep and persists no theorems — its VC statements live
  in a persistent registry, the real kernel-checked proofs are produced per
  action by `Cadence/Chorus/Proofs/<Action>.lean`, and
  `Cadence/Chorus/Certify.lean` composes them. Its model-only build takes
  minutes and heads the build's critical path (`scripts/revalidate.sh`'s
  header has the measurements). It
  consumes the MVBA as the class constraint `instantiate mvba : MVBASafety
  …` over an abstract state (`docs/CompositionContracts.md` §3), with
  per-entry decision handlers and `CommitQC`-route handlers whose
  certificate check against the network is the **one stated bridge**, and
  it drives the contract's `AvailReady` input itself (`mvba_avail_ready`),
  so it imports `Interfaces.lean` —
  which means an edit to the contracts now rebuilds the Chorus family. Do
  not touch its imports casually (it imports `Primitives.lean`,
  `QuorumCounting.lean`, `Interfaces.lean` and `Tooling.lean` only).
* **`Cadence/Cadence.lean`** — the extreme-pipelining glue: consumes the
  `SlotConsensusSafety` and `OrchestratorSafety` contracts as **class
  constraints** over abstract sub-protocol states it holds (`instantiate …`;
  no contract property is restated as a guard); slot-indexed MCP safety.
  Its handlers drive every input Algorithm 1 gives (`on_open` →
  `sc.participate`, `on_propose` → `sc.propose`, `on_deadline` →
  `sc.decline` for a slot not opened by its deadline, `on_finalize` →
  `orch.complete` and `sc.abandon` in one step), so the records of its
  calls are the instances' own and the composed system's Chorus is not
  inert. Small and fast (~1 min cold, sweep included).
* **`Cadence/FixedSchedule.lean`** (+ `FixedSchedule/`) — the gate, the
  orchestrator on this branch ([docs/FixedSchedule.md](./docs/FixedSchedule.md) §2.1): an abstract
  clock, opening and completing, the gate as an immutable relation; it
  consumes no contract. `FixedSchedule/Compose.lean` holds
  `FixedSchedule.orchestratorSafety` and the join
  `FixedSchedule.orchestrator_of_temporal`; the timed claims are plain Lean
  over timed runs (`Schedule.lean`, `Boundedness.lean`, `Induction.lean`),
  `Temporal.lean` the temporal instance and the full `FixedSchedule.gateFull`,
  `Witness.lean` their non-vacuity model. Small and fast.
* **`Cadence/FallbackReceipt.lean`** (+ `Totality.lean`) — the
  per-validator fallback receipt/propose layer (`docs/ChorusDesign.md`
  §7.2 explains its rules). Same family shape as Chorus at a small fraction of the scale,
  so it is the architecture's **cheap validation leg**: try any pipeline
  change here first.
* **`Cadence/Mvba.lean`** (+ `Mvba/Proofs/`, `Mvba/Certify.lean`,
  `Mvba/Compose.lean`) — the leader-based MVBA instantiation of the paper
  repository's **internal supplement** (the referent is the paper target,
  `docs/PaperAlignment.md` §0), in the
  Chorus family shape at mid scale: a model file with views, timeouts,
  timeout certificates and the lock, one proof file per action (a few
  manual cells, counted in `docs/Architecture.md`), the certificate with
  its `#veil_status` pin, and
  `Mvba.mvbaSafety : MVBASafety …` plus `Mvba.mvba_of_temporal` in
  `Compose.lean` — the only Mvba file importing `Interfaces.lean`.
  Chorus consumes the class, and `System.lean` fills its constraint with
  `Mvba.mvbaSafety`; the value is the meta-block representation
  `MetaBlock node merkle_root` (`Interfaces.lean`), agreement is over its
  entry vector `node → Option merkle_root`, and the model splits the two
  sorts (`value`, `evec`, the immutable `ent`).
  The lock-persistence lemma is not inductive; the clump carries the
  Paxos-EPR-style `prepqc_blocks_lower_commits` (the header explains).
  `Mvba/NoLock.lean` is the mutation test: the model checker's
  counterexample to the instantiation *without* its lock check, pinned
  with `#guard_msgs` — a green build **requires** the violation; do not
  "fix" it.
  The liveness files are plain Lean over runs and touch no VC:
  `Mvba/Liveness.lean` (untimed termination), then the bounds leg
  (`docs/Bounds.md` §6.2). That leg is `Timed.lean` (timed runs, generic),
  `Mvba/Schedule.lean` (the timing model and the claims, stated),
  `Mvba/Bound.lean` (the good view), `Mvba/BoundedTermination.lean` (the
  bound, and (A-viewsync) derived) and `Mvba/Temporal.lean`.
  `Mvba/Temporal.lean` holds `Mvba.mvbaTemporal : MVBATemporal …` at
  `Mvba.mvbaSafety` and the full `Mvba.mvbaFull`, whose fragment is the one
  `System.lean` plugs into Chorus. A `TimedRun` carries its own clock, so
  none of the models needs one. `Mvba/Witness.lean` is the non-vacuity
  model: one instance and run meeting every premise of both termination
  theorems (`docs/Bounds.md` §6.3).
* Support: `QuorumCounting.lean` (`ByzNodeSetCounting`, the three
  quorum counting facts beyond `ByzNodeSet`'s intersection axioms, proven
  for the concrete families in `ByzQuorum.lean`), `Interfaces.lean` (the module contracts — `SlotConsensus`,
  `Orchestrator`, `MVBA` as two-level type classes over explicit
  state: a first-order `…Safety` fragment the models instantiate, and the
  full class with every temporal obligation; `docs/CompositionContracts.md`),
  `Primitives.lean` (cryptographic primitive classes), `ByzQuorum.lean`
  (quorum instances and non-vacuity witnesses), `Tooling.lean` (targeted
  check commands).
* Composition: `Composition.lean` (`#gen_composition` for the glue — the
  reachability induction and the named `reachable_<property>` projections —
  positional MCP Safety),
  `Chorus/Compose.lean` (`Chorus ⊨ SlotConsensusSafety` and its join with a
  temporal level toward the full `SlotConsensus`),
  `Chorus/Liveness.lean` (the run-level liveness target for Chorus at the
  `Mvba` instance: the label classes, the named premises that retired
  (A-mvba), the MVBA-as-component instance; `docs/Liveness.md` §4),
  `Chorus/Termination.lean` (its proof, `Chorus.termination`: the commit
  route and the MVBA arm, the latter consuming `Mvba.termination` through
  the projection; `docs/Liveness.md` §4.5–§4.7),
  and `System.lean` (the
  glue's end theorems at the gate and Chorus instances — positional MCP
  safety and gapless logs for the composed system, no contract hypothesis
  left). `Blocks.lean` carries them across two times of a run
  (`system_run_positional_log_safety`, MCP Safety as Definition 1 states it)
  and to blocks, the slots whose vector is not all `⊥`
  (`system_run_positional_block_safety`). The composed system's timed
  claims on the fixed schedule are plain Lean over its runs in
  `Composed/`: `GateSchedule.lean` and `Schedule.lean` (the configuration
  and the run model `SysSync`), `Glue.lean`, `Corollary4.lean` (every
  caller condition of Chorus and of the gate proven of the run),
  `Concurrency.lean` (Lemma 5), `Liveness.lean` (Liveness and
  `Λ`-Recovery), `Censorship.lean`, `Blocks.lean` (censorship resistance
  at the level of blocks), `Batching.lean` (a composed run's declines) and
  `Witness.lean` (+ `Witness/`, their non-vacuity model).
  `Cadence/Batching.lean` is the batching lemma: range messages deliver as
  the per-slot messages they stand for, the support of the range-message
  paragraph in [docs/ChorusDesign.md](./docs/ChorusDesign.md) §3.2.
* `Cadence/Monitor/` — the model-conformance monitor. Not part of any
  theorem's trust base; see [docs/Monitor.md](./docs/Monitor.md).

The models are **build-independent**: none imports `Chorus.lean`, and
`Cadence`/`FixedSchedule` import only `Interfaces`/`Tooling`. Editing
the small models never re-runs the Chorus family — keep it that way (it is why
the contract classes live in `Interfaces.lean` and not `Primitives.lean`).

Reading order for context: [README.md](./README.md) →
[docs/Architecture.md](./docs/Architecture.md) (methods, trust bases, and §4,
the meta-assumption inventory) → [docs/ChorusDesign.md](./docs/ChorusDesign.md)
(Chorus modelling choices, the network abstraction and its soundness contract,
the receipt rules §7.2, open items §9) →
[docs/ConductorDesign.md](./docs/ConductorDesign.md) (the module decomposition
behind the glue and the paper's Conductor, which this branch replaces by the
gate; the glue's and the gate's own headers carry the detail) →
[docs/CompositionContracts.md](./docs/CompositionContracts.md) (how the
modules are composed through the contract classes, what is proven about the
composition and what the remaining seams are).
History: [docs/History.md](./docs/History.md).

## Build

* Always build from the **project root**.
* `lake build` verifies everything. Its only job cap is `LEAN_NUM_THREADS`
  (default: the core count), and 14 concurrent cold proof files do not fit
  in 36 GB. So use `scripts/revalidate.sh`: one `lake build` capped at `JOBS`
  (default derived from available memory, 8 here), which roughly halves the
  full-suite wall time against the old staged batches. `BATCH=N` selects the
  staged build, which the image build uses; CI's verify job runs `JOBS=2`.
  The measurements are in the script's header.
* Per-module: `lake build Cadence.<Module>` — e.g. `Cadence.Chorus` (model
  only, minutes), `Cadence.Chorus.Proofs.Vote` (one action's ~102 cells, ~16 s
  warm), `Cadence.Chorus.Certify` (composition + the `#veil_status` audit pin,
  ~3 s — the audit walk reads each imported olean's stored axiom sets rather
  than traversing proof terms, so it does not grow with proof size).
* **Where the time actually goes, before optimising anything.** A warm
  re-validation is kernel replay almost in full: building a Chorus proof
  file costs the same with or without writing its olean, so serialization
  is free, and replay is proportional to stored proof-term size — so the
  lever is term size, not native code — which is why
  `veil.smt.foldBoolAtoms` is on: it cuts per-cell replay several-fold.
  `precompileModules`, by contrast, was measured three ways and is a dead
  end here. [docs/Dependencies.md](./docs/Dependencies.md) § "Native shared
  libraries" has both tables. All of that is the **warm** path. The
  **cold** path has a different and much larger lever, and it is pulled:
  `veil.vc.cheapRung` closes most of a Chorus proof file's cells without
  calling cvc5 at all, because they are frame obligations
  ([docs/Dependencies.md](./docs/Dependencies.md) § 2 has the per-file A/B).
  `step_property` cells get their own rung under the same option
  (`veil_solve_step_frame`, closed by `grind`), which takes Chorus's step
  cell, the slowest cell of nearly every proof file, off the solver.
  So establish which path a slow build is on before optimising it — a
  from-scratch CI run and a local rebuild are now limited by different
  things.
* **Toggling `veil.smt.foldBoolAtoms` needs a cold re-solve.** Cache entries
  are keyed by VC statement and the fold changes only the proof *term*, so
  warm hits keep replaying whichever shape produced them — flip the option and
  a warm build looks identical. Delete `.lake/build/veilcache/` to see any
  effect.
* **The solver budget is sized for CI, not for this machine.** The proof
  files set `veil.smt.timeout 180` (`veil_proof_options` in
  `Cadence/ProofPrelude.lean`) against Veil's 60 s default, because the
  budget has to hold on the slowest machine that runs the family *cold* —
  a 4-core CI runner at `JOBS=2` with no proof cache, where cells run 3–8×
  slower than here. A local green run is therefore **not** evidence that a
  near-limit cell fits its budget: the cache replays the old cells and the
  hardware is faster. When a change adds solver work to a proof file, read
  CI's "Slowest discharge attempts" list. It prints seconds, not shares:
  divide by **180 s**, the budget on both paths. The two small models'
  *in-file sweeps* set the same `veil.smt.timeout 180` in the model file,
  before `#gen_spec` — that is where the sweep captures it; a `set_option`
  at the command is inert. (Checked 2026-09-30: at `timeout 2` there, the
  Conductor's six slowest cells fail.)
* Run **one** expensive build at a time and kill stale `lean` processes first.
  Near-timeout VCs are noisy under load: a cell that times out in a full build
  may pass in isolation. Distinguish *slow* from *divergent* — if different
  subsets of the same few cells time out across runs and budgets (300 s vs
  900 s makes no difference), that is e-matching divergence and no budget
  fixes it; write a manual proof.
* When reading output, count **all four** markers: `✅` `❌` (counterexample)
  `💥` (solver crash) `⏱` (timeout), plus `♻` (proof-cache replay,
  kernel-checked). Grepping only `❌` silently hides failures.
* Proof cache: `.lake/build/veilcache/`, safe to delete at any time, age-GC'd
  after 14 days. **Every hit is kernel-checked** — the cache skips search, not
  checking. Since the cheap rung (above) the cache holds only the
  *solver-touched* cells — a cell the rung closes was never searched for, so
  there is nothing to store — which is why a build log now reads mostly `✅`
  where it used to read mostly `♻`. The cold and warm suite times are
  `scripts/revalidate.sh`'s header table. A *staged* run's ✅ count is
  inflated: every stage's `lake build` re-prints the stored logs of the
  already-built modules it passes through, so compare ✅ counts only
  between runs of the same mode.
* **The cache hides derivation drift.** Entries are keyed by VC statement,
  not by proof script: a kernel-replay hit consumes a `#prove_vc … by <tac>`
  cell *without elaborating the tactic*, so a warm green build proves the
  theorems without testing an edited script. After any statement-preserving
  change to a manual cell, to solver options, or to the discharge pipeline,
  solve the affected cells cold once — a scratch run with `set_option
  veil.cache.proofs false`, or delete their entries — before trusting the
  script. Statement-changing edits need no discipline: they miss the cache
  by construction.
* Scratch iteration (the fast loop): put `#prove_vc Chorus <action>
  <property> by <tac>` cells in a scratch file importing `Cadence.Chorus` and
  run **`scripts/scratch.sh <file>`**. Seconds per cell once the model is
  built. Probe goal shapes by ending the tactic early and reading the
  unsolved-goals dump. Cells proven in scratch warm the cache for the real
  proof file.

  Use that script, not bare `lake env lean`: cvc5, lean-smt, lean-auto and Qq
  are loaded as native *plugins*, and lake passes them only for modules it
  builds itself. Without them a file with a solver call aborts with
  `Could not find native implementation of external declaration
  'cvc5.TermManager.new'` — an abort with no Lean diagnostic, which reads like
  a crash rather than a missing flag. The script reads the plugin list out of
  a real module's build setup, so it cannot drift.
* Editor: set `VEIL_NO_VERIFY=1` in the *editor's* environment (VS Code
  `lean4.serverEnv`) — never in your shell profile, since `lake build` must
  still verify. Skipped commands emit `⏭ skipped (veil.noVerify)`, so "no
  errors" in that mode never means "verified". The same mode is the quick
  check that a comment-only edit still parses (`VEIL_NO_VERIFY=1
  scripts/scratch.sh <file>`) — except in `Mvba/NoLock.lean`, whose
  `#guard_msgs` pin expects a `#model_check` counterexample and so always
  fails when the check is skipped.

### Expected warnings

There are none: a green build prints no warnings, and the dependency tree
builds silently. (The two `Composition.lean` `simpa` suggestions this list
used to carry went with the 2026-09-26 re-pin, whose smaller simp set made
those two steps plain `List.getElem_mem` applications.) So any warning is
worth reading, and any `❌`, `💥`, `⏱`, or `sorry` warning from a
`Cadence/` file is real.

A green build also prints `info:` lines, which are not warnings and are
expected: the VC-registry and sweep summaries, `#gen_composition`'s
projection count (now with "+ N step propert(y/ies)" where a module has
them), `#gen_theorems`' preservation-lemma list, and — since the 2026-09-10
bump — its **step-lemma summary** (`emitted N step lemma(s) … `) in a
swept model that declares step properties, which on this branch none does.
M13's per-action frame and monotonicity lemmas are silent
on success; `set_option trace.veil.stepLemmas true` shows their verdicts.

### Building natively, and building in a container

A native build works on macOS and Linux from any checkout path. Two
independent reasons, worth not confusing: Veil's library is not precompiled,
so no `:shared` target is forced on Mathlib at all; and since Lake 4.30 the
linker's arguments go through a response file on every platform, so even that
link would no longer depend on path length. Precompiling was measured and
does not pay here — a warm re-validation is dominated by kernel replay, not
tactic search — and it does not build on the current pins in any case:
[docs/Dependencies.md](./docs/Dependencies.md) § "Native shared libraries".

**Build the dependency tree with `LEAN_NUM_THREADS=4`.** `lean-smt` and
`lean-auto` compile their own plugins; if the build is OOM-killed mid-link the
half-written `.so`s are left *trace-complete*, so every later build dies in
milliseconds loading them and lake never regenerates them. Recovery:
`rm -rf .lake/packages/{auto,smt}/.lake/build`. Lake 5 has no `-j` flag —
parallelism comes from that variable alone.

The container path is for a **fixed, published environment**: the toolchain,
the whole dependency tree, and (in the `verified` image) this project's own
oleans, so an auditor re-checks the proofs without building anything and CI
runs the identical tree.

**`RUNTIME=podman scripts/container.sh {verify,check,shell}`**, or the
devcontainer. Both pull the published images
(`ghcr.io/larskuhtz/cadence-*:latest`, multi-arch) on first use, so nothing
has to be built; `container.sh build` exists for changes to the dependency
tree and is documented in [docs/Images.md](./docs/Images.md). Usage,
measurements and the audit ladder:
[docs/Container.md](./docs/Container.md). Rules worth memorising:

* **Build images with podman or docker; run them with anything.** Apple's
  `container` cannot build the ~12 GB `deps` layer on a 36 GB machine (its
  builder VM OOMs holding the layer plus the elaboration), and it cannot back a
  devcontainer either (no Docker socket). It runs the images fine.
* **One volume per image.** A named volume is initialised from whichever image
  first mounts it and is sticky after that, so `dev` (dependencies only) and
  `verified` (+ this project's oleans) must not share one. The script derives
  the name from the image; do not override `VOLUME` without thinking.
* **Build every image target in one pass before pushing.** Layer sharing —
  which is what makes the second image a 21–251 MiB pull instead of ~4 GiB —
  only holds if the images came from the same Containerfile state. A tag left
  one build stale silently costs GiBs, and both images still work.
* **Do not try to slim the images by deleting build artefacts.** Measured: the
  generated `.c`, the `.c.o.export` objects and the `.ilean` files are all
  *declared lake outputs*, so removing any of them makes every module out of
  date; and removing a dependency's `.git` makes lake re-resolve it and **delete
  the checkout**. Only the widget's `node_modules` and npm's cache are free, and
  they are already removed in the layer that creates them. The size analysis,
  with what was measured and how, is
  [docs/Images.md](./docs/Images.md) § "Why the images are the size they are".

## Hard rules (each has bitten before)

* **A doc comment goes directly in front of what it documents.** Every
  Veil command that declares something takes one (`type`, `relation`,
  `action`, `safety`, `invariant`, `step_property`, `instantiate`, …; the
  Veil fork's `VeilTest/DocComments.lean` is the list). In front of a
  `set_option … in` it is an error — write it after the `in` — and so is one
  in front of a command that declares nothing (`#gen_spec`,
  `open_isolate`). Block comments nest, so `/-` or `-/` inside prose opens
  or closes one ("pre-/post-state").
* **The locality rules are not enforced by the tool.** Every action of
  every model must follow [docs/Locality.md](./docs/Locality.md) (its §7
  says which models conform and what is open): a correct
  validator reads its own state, messages (`msg_*`) in **positive position
  only** except its own sends, global time, configuration and its
  sub-protocol at its own index, and writes only its own state and
  messages under its own name; the environment touches only its own state;
  `aux_*` records are read by no action. Violations do not fail the build —
  they silently void the claim that the model is a distributed protocol
  and its async-safety argument. Read Locality.md before adding or
  modifying an action, and update the model's audit row. There are no
  exceptions: a read that fits no rule is a gap in the model, to be fixed,
  not argued.
* **Invariants live in the model; proofs live in the proof files.** Manual
  cells do not index the invariant clump by hand: Veil's
  `veil_inv_have h := <invariant>` looks the conjunct up *by name*,
  deriving its position from the model's own `Invariants` at elaboration
  time and checking that the clump and the invariant list still have the
  same length. Adding, removing or reordering a `safety`/`invariant`
  therefore needs no re-indexing in the proof files (it still changes every
  VC statement, so the family still re-solves), and a stale name is an
  elaboration error rather than a silently wrong conjunct. The same lookup
  is the second half of the discharger's cheap rung, so one authority — the
  model's own declaration order — indexes the hand-written and the generated
  proofs alike. (`veil_inv_have` and `unveil_local` were this repository's
  own tactics until 2026-09-10; they are Veil's now, and
  [`Cadence/ProofPrelude.lean`](./Cadence/ProofPrelude.lean) carries only
  the two option blocks.)
* **`Chorus.lean` needs `maxRecDepth` raised twice, for different reasons.**
  Before the action declarations: action bodies elaborate one nested
  `openStateAround` per statement, so depth scales with the longest body and
  `after_init` alone exceeds the default. Before `#gen_spec`, together with
  the `synthInstance.*` raises: without it the pre-simplification of the large
  invariant clump fails — as a *warning*, not an error — and every VC
  re-simplifies the clump, degrading the sweep from minutes to hours.
  Two related limits: a file-level `set_option maxHeartbeats` does not reach
  `#gen_state`'s elaboration, and a `set_option … in` wrapped around a Veil
  command breaks the module state ("already declared" on the next command),
  so raise these options file-level, before the command that needs them.
* **Universal indices in bulk assignments are single capital letters.** A
  multi-letter capitalised name is not recognised and fails with "unknown
  identifier". If the letter also names a declaration in scope (Mathlib's `W`,
  for instance) Veil warns that it shadows it and treats it as an index
  anyway; pick a free letter rather than leaving the warning.
* **A `def` whose type is a class needs `@[implicit_reducible]`.** Without it
  Lean 4.32 warns, and downstream instance synthesis for that class fails.
  `#gen_monitor` emits one such declaration and cannot be annotated from the
  call site, so `Cadence/Monitor/ChorusMonitorGen.lean` turns the warning off
  file-locally — otherwise it lands on stdout and breaks the monitor suite's
  comparison against the hand-written oracle. The real fix belongs in the
  Veil fork.
* **Simp and dsimp do not see through instances by default.** Lean 4.32
  defaults `Simp.Config.instances` to `false`, so anything unfolding a
  class-valued definition needs `simp +instances only [...]` /
  `dsimp +instances [...]` — the flag goes *before* `only`. The failure mode
  is `made no progress`, sometimes with a note that the target is not
  type-correct at `instances` transparency.
* **Never put `set_option … in` directly after a `sat trace { … }` block** —
  the trace command's optional proof-term suffix greedily parses it. Put
  traces after `#check_invariants`, before `end`.
* **No `decide (…)` in update right-hand sides** if the module has (or may
  get) trace queries: `decide` over order atoms elaborates to
  `Classical.propDecidable`, which the trace pipeline cannot translate. The
  failure is silent until a trace is added. Decompose bulk conditional updates
  into per-tuple actions instead (the pattern of the glue's `record_skip`,
  in `Cadence/Cadence.lean` on `master`).
* **Keep action parameter lists ≤ 10.** The enumeration derivation over the
  action label sum blows up in parameter arity.
* **Do not `open Veil` in a file that writes a `SlotConsensusSafety`
  instance** — the Veil DSL's scoped keywords include `includes`, which
  collides with the field name. `Cadence/Chorus/Compose.lean` qualifies Veil
  names instead. Relatedly, `hiding` is a Lean keyword and cannot name a
  class field (`hiding_residue`).
* **Only first-order fields in a `…Safety` contract fragment.** Veil hands
  every axiom of an instantiated class to the solver, so a field quantifying
  over a run or a function is outside the fragment the translation accepts.
  Temporal and quantitative obligations go in the upper class
  (`Orchestrator`, `SlotConsensus`, …), which no Veil module instantiates.
  Since the fork bump this is an **error naming the class and the field**,
  raised by the check commands before any solver starts — not, as it used to
  be, every VC of the consuming module aborting with `Symbol '->' not
  declared as a type`. The escape hatch, for a field that must stay in the
  class but need not reach the solver, is `attribute [veil_smt_ignore]
  C.field` after the class: the field stays a declared axiom, the module
  verifies, and each check command reports the withheld fields once per
  module, so the trust statement stays one line. `spikes/03_*.lean` is the
  reproduction.
* **Contract properties are never restated in a consumer.** The glue and
  Chorus take the contracts as class constraints; a `require` or
  `invariant` that spells out a contract property again is the seam this
  design removed. If a consumer needs something the class does not say, add
  the field to the class (and prove it in the instances).
* **Two-state contract fields have three sources; reach for them in this
  order.** (1) **M13's generated lemmas**, for anything that follows from the
  update records alone: `<Module>.<f>.mono` (the relation is only ever set to
  `true`, over every label), `<Module>.<action>.frame_<f>`, and
  `<Module>.<f>.init` from the initializer — all emitted at `#gen_spec`,
  hypothesis-free, kernel-checked. (2) A **`step_property [name] { … f' … }`**
  in the model, for a fact that needs the guards or the invariants at the
  pre-state; it is checked per action like an invariant and exported as
  `<Module>.<name>_step` / `<Module>.reachable_<name>_step`. It costs one
  cell per action, so state them for what the contracts
  need, not for every monotone relation. (3) **By hand from the transition
  bodies**, only for what neither covers (a single-action effect, a pointwise
  frame): dispatch the label, expose the body with `simp only [trSimp]`, and
  simplify the field-representation `get`/`set` pair (the `gate_tr` and
  `mvba_tr` macros — `Chorus/Compose.lean` needs none any more, every one of
  its step facts having moved to source (1) or (2)). Do *not* reach for `actSimp`/`nextSimp`
  there: they unfold the action bodies first and defeat the rewrite. Adding
  an action needs no edit in the composition files in any of the three
  cases.
* **The hand-written composition files must stay in the generated transition
  system's exact instance regime** — no `DecidableEq` binders, `open
  Classical` — or elaboration dies in `whnf` timeouts with no useful error.
  Never apply a generated VC theorem by hand: `#gen_composition` extracts the
  canonical instantiation from the module's own `relationalTransitionSystem`,
  which is why the two inductions are one command each. Read the header of
  `Cadence/Composition.lean` first.
* **Manual cells are `#prove_vc <Module> <action> <property> by <tac>`
  lines** before the file's `#prove_action`, which consumes them after a
  statement check. The statement comes from the model's VC registry, never
  from the file, so a model change cannot leave a stale hand-written type
  behind; what it can break is the tactic, which fails loudly on the next
  cold solve of that cell (see the cache-discipline rule under Build).

## Verification-status invariants (keep true)

These are the properties the repository advertises. A change that breaks one
is a change to what this project *claims*, not a refactor.

* **No trusted solver step.** Every module elaborates with
  `veil.smt.trust false`; every discharge is reconstructed and kernel-checked.
* **No `sorryAx` anywhere.** Every axiom pin stays at exactly
  `[propext, Classical.choice, Quot.sound]`, in every per-result pin and
  in [`Cadence.lean`](./Cadence.lean).
* **The audit pins stay complete**: `#veil_status Chorus`,
  `#veil_status FallbackReceipt` and `#veil_status Mvba` each pinned at every
  cell real (`n/n real`; the counts are the pins in each model's
  `Certify.lean`). If an invariant **or a `step_property`** is added, these
  numbers change — a step property costs one cell per action — so update the
  pins, and check the new numbers are the ones you expect
  ([docs/Architecture.md](./docs/Architecture.md) §2 has the formula).
* **No full contract instance is fabricated.** `Orchestrator`,
  `SlotConsensus` and `MVBA` (the full classes) are built only as
  `{ theSafetyInstance, temporalInstance with }` and nothing more. Two kinds
  of join exist:
  * **Conditional joins**, given an instance of the matching `…Temporal`
    class at the proven fragment: `FixedSchedule.orchestrator_of_temporal`,
    `Chorus.slotConsensus_of_temporal`, `Mvba.mvba_of_temporal`. Each is
    used only with a proven temporal instance below.
  * **Three proven temporal instances**, each from named hypotheses, never
    from an axiom:
    * `Mvba.mvbaTemporal`, at `Mvba.mvbaSafety`, joined by
      `mvba_of_temporal` into `Mvba.mvbaFull`: finitely many validators
      (`Fintype node`), the honest-quorum and view-order classes,
      `LeaderRotation`, a `Schedule` that carries its own hypotheses, and
      the time theory's classes;
    * `Chorus.chorusTemporal` (with `Chorus.chorusWithTotality` on top), at
      `Chorus.slotConsensusSafety` and the system's configuration, joined
      by `slotConsensus_of_temporal` into `Chorus.slotConsensusFull`: the
      MVBA's hypotheses at the concrete quorum family, and a non-empty
      proposer set;
    * `FixedSchedule.gateTemporal` (with `FixedSchedule.gateWithTotality`
      on top), at `FixedSchedule.gateSafety` (the gate's
      `FixedSchedule.orchestratorSafety` at numbered slots), joined by
      `orchestrator_of_temporal` into `FixedSchedule.gateFull`: numbered
      slots, finitely many validators, a linearly ordered time with an
      ordered addition, the gate `B` slots wide (`GateWidth B`) with
      `1 ≤ B`, `0 ≤ d`, `0 ≤ τ`, `StartTimes start₀ τ`,
      `GenesisBeforeStart`, `StartsUnbounded` and the parameter assumption
      `Δ + Λ ≤ B • τ`. `FixedSchedule.gateFullArch` discharges
      `StartsUnbounded` over an Archimedean time with `0 < τ` and
      `0 ≤ start₀`.

    The `ACS` classes are not part of this branch: the gate replaces the
    ACS ([docs/FixedSchedule.md](./docs/FixedSchedule.md) §6, X1), and
    `master` keeps them.

    A new temporal instance takes the same form, with its hypotheses listed
    in `Cadence.lean`'s row, and its `Admissible` is a run model defined
    before its proof. A contract field may be *corrected* when it misstates
    the paper (its record goes to [docs/History.md](docs/History.md)), never
    weakened to fit an instance.

  Proving a field means one of two things. Either move it from `XTemporal`
  to `XSafety` (if it is first-order and every implementation proves it) and
  discharge it in the instances, or instantiate `XTemporal` from named
  premises as above. Never add an axiom, and never weaken a class field to
  make an instance possible. Each join is paired with a `…_toSafety` `rfl`
  lemma: it must hand back exactly the fragment that was proven.
* **The lock-check mutation test keeps failing.** `Mvba/NoLock.lean`
  builds only while the model checker still finds agreement violated on the
  restricted mutant, with the pinned counterexample. Its `#model_check`
  **must** keep `(sequential := true)`: the parallel search splits the
  frontier into `numSubTasks` chunks and that defaults to the machine's
  *core count*, so which of the many violating states is reported first is
  hardware-dependent — different core counts produce different, equally
  valid witnesses, and the pin would then only hold on the machine that
  recorded it. The reasoning is in the file, at the command.
* Headline results stay readable by non-FV reviewers: named `safety`
  declarations in the models, corollaries and contract instances in the
  composition files, and one index page in `Cadence.lean`.

## Documentation rules

* **Veil's own changes are documented in the Veil fork, not here.** This
  repository records only *which* fork capabilities it depends on and why:
  [docs/Dependencies.md](./docs/Dependencies.md). Do not re-import
  Veil-internal plan documents, option-level design notes, or tool
  measurements into `docs/` — a pointer plus the reason is the right amount.
* **Cite the paper as its rendered PDF shows it, with the LaTeX label in
  parentheses**: "Lemma 9 (`lemma:chorus-agreement`)", "Algorithm 5, line 7
  (`line:fb-pathvote-guard`)", and for the supplement, a separate document,
  "Supplement, Lemma 13 (`lem:decision-propagation`)". A range of lines in
  one algorithm is "Algorithm 5, lines 38–39
  (`line:fb-commit-foreach`–`line:fb-commit-wait`)". LaTeX source file
  paths, `\paragraph` titles and `.tex` line numbers are not references; a
  paragraph title may follow a reference as a description. **The target is
  one paper-repository revision**, the main body (`arXiv:2607.02275`)
  together with the internal supplement, and the development corresponds
  to it. Its one home is
  [docs/PaperAlignment.md](./docs/PaperAlignment.md) §0; model headers
  point there and name no revision. **The label
  map [docs/paper-labels.tsv](./docs/paper-labels.tsv) is the authority**:
  every label of both documents at the target with its rendered reference,
  generated by `scripts/paper-labels.sh` from a `tectonic` build of the
  target (the paper checkout is only read). Look a label up there before
  citing it, and run `scripts/paper-cites.sh` after editing citations: it
  fails on a label not in the map and on a reference that is not the
  map's. The docs build runs `scripts/paper-cites.sh` beside the link
  resolution and fails on a cited label missing from
  [docs/paper-labels.tsv](./docs/paper-labels.tsv). A newer paper commit is not the target until a session moves it
  by PaperAlignment §1's check, which regenerates the map and lets the
  citation check report every reference that moved. The frozen records
  ([docs/History.md](./docs/History.md),
  [docs/AuditReport.md](./docs/AuditReport.md)) keep the citations of their
  time; earlier targets and the revision table are History.md § "Paper
  alignment before the single target". The same
  rule applies inward: cite Lean code by declaration name, never by line
  number — the 2026-08 audit report's Lean line citations had all drifted
  within a week.
* [docs/History.md](./docs/History.md) is a historical ledger and says so at
  the top. When something in it becomes false, mark it superseded rather than
  quietly editing history.
* **A reference to a file is a Markdown link relative to the file it is
  written in** — GitHub's convention: `[Interfaces.lean](Interfaces.lean)`
  from `Cadence/`, `[ChorusDesign.md](../docs/ChorusDesign.md) §3.1.1`, in
  Lean comments of every kind, in `docs/` and in the guide alike. Never a
  path in backticks, never an absolute URL into this repository. GitHub
  resolves these links natively; `scripts/docs.sh` resolves them for the
  site — a Lean file to its rendered page, anything else to the repository
  at the commit being rendered — and **fails on a link whose target does not
  exist** (a broken link is a small lie). `scripts/site-links.sh check` runs
  that check over the whole repository in a second.
* **Three layers of comment in a Lean file, by reader.** `/-! … -/` is
  prose for the reader of the file — the header, and a section's heading
  with anything that frames several declarations. `/-- … -/` says what one
  declaration is and means, directly in front of it; for a Veil model this
  is where a relation's, an action's or a property's explanation goes (the
  site shows it with the declaration, the editor on hover). `--` and
  `/- … -/` are notes for whoever edits the code — why an option is set,
  what a proof step relies on — kept short, and pointing here or into the
  skill for a pitfall rather than retelling it. None of the three carries
  history: how the code came to be goes in [docs/History.md](./docs/History.md).
* **Every repeated fact has one home.** A count or measurement lives in its
  canonical place — a machine-checked pin where one exists (`#veil_status`,
  `#guard_msgs`), else the tables in
  [docs/Architecture.md](./docs/Architecture.md), else the doc that owns the
  measurement — and every other mention stays qualitative with a pointer.
  Before writing a number into prose, find where it already lives. (The
  2026-08 "14 manual cells" drift happened because one number was spelled
  out in six files; a 2026-08-25 audit swept the stragglers.)
