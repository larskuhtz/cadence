import Veil
import Cadence.Interfaces
import Cadence.Tooling

-- Opening this file in a Lean-enabled editor re-runs its verification sweep
-- in the language server (seconds, one SMT solve per VC). Prefer
-- `lake build Cadence.FixedSchedule`; see [README.md](../README.md),
-- "Working on the models".

/-! # FixedSchedule — the gate, the orchestrator of Cadence on a fixed schedule

Veil model of the *gate*, the orchestrator of the fixed-schedule protocol:
[FixedSchedule.md](../docs/FixedSchedule.md) §2.1 is the rule, and that
document says how the protocol differs from the paper's. The gate takes the
place of the Conductor (Algorithm 7 (`algorithm:conductor`)) and of its
agreement step, the ACS (Module 4 (`mod:acs`)); it has no windows and skips
no slot. Paper citations refer to the target of
[PaperAlignment.md](../docs/PaperAlignment.md) §0. Contracts:
[Interfaces.lean](Interfaces.lean) — this module *implements* the
orchestrator interface, Module 2 (`mod:orchestrator_2`): its state-level
fragment is `FixedSchedule.orchestratorSafety`
([FixedSchedule/Compose.lean](FixedSchedule/Compose.lean)). It consumes no
contract.

## The rule

One parameter, `B ≥ 1`. A correct validator opens slot `s` at the first time
at which all three hold:

* the time is at least the slot's starting time `start(s)`;
* it has opened every smaller slot;
* it has completed every slot `s'` with `s' + B ≤ s`.

The model's slot order has no arithmetic, so the third condition reads an
immutable relation: `behind s' s` stands for `s' + B ≤ s`. The three
conditions are `open_slot`'s three guards, in this order.

## What is modelled

SMT-checked here:

* **no slot is skipped** — `safety [opened_prefix_closed]`: a correct
  validator that has opened a slot has opened every smaller one;
* **no opening before the starting time** (Module 2
  (`mod:orchestrator_2`), Integrity, second half) — `safety
  [opened_after_start]`, over the abstract monotone clock;
* **the gate** — `safety [gate_completed]`: a correct validator that has
  opened a slot has completed every slot behind it. It is the interval form
  of bounded concurrency ([FixedSchedule.md](../docs/FixedSchedule.md) §4.2):
  every opened slot that is not completed is not behind any opened slot, so
  under the reading `s' + B ≤ s` the opened slots that are not completed lie
  among the `B` largest opened ones;
* **only opened slots are completed** (the caller's handler fires for
  opened slots, Algorithm 1, lines 20–22
  (`line:upon-finalize`–`line:complete`); enforced by `complete_slot`'s
  guard) — `invariant [completed_opened]`.

The properties hold for every relation `behind`: none of them needs a fact
about its shape, so the model assumes none. The count `B` of slots that are
opened and not completed, and the timed claims (synchronized openings,
Totality, Recovery), need arithmetic on slots: they are claims about the
model at `slot := ℕ`, where `behind s' s` is `s' + B ≤ s`
([FixedSchedule.md](../docs/FixedSchedule.md) §3 has the claims, §6 the
plan).

## Timing relaxation

The rule opens a slot at the *first* time its three conditions hold. Veil
actions fire nondeterministically, so the model admits more behaviours: an
enabled opening may stay unfired while the clock advances. Safety is
unaffected, since every property above holds under arbitrary delay; the
rule's second condition is a guard of the model, so openings are in slot
order whatever the delay. Punctual opening is a premise on timed runs of
the model, not a fact of the model. The clock (`now`, advanced by `tick`)
exists to make the first guard expressible.

## Adversary

The gate has no message surface: its inputs are a validator's own
`complete(s)` callbacks and the clock. A Byzantine validator has no action
in this model, and no property constrains one; the fault pattern is the
`FaultModel` the orchestrator contract is stated against, otherwise
unconstrained.

## Locality

Every action follows [Locality.md](../docs/Locality.md)'s rules. A correct
validator reads only its own rows (`opened`, `completed`), the clock, and
the configuration (`start_time`, `behind`, the slot order), and writes only
its own rows. The environment's one action, `tick`, reads and writes the
clock only.

## Obligation discharge map (→ [Interfaces.lean](Interfaces.lean) `OrchestratorSafety`)

All rows are `FixedSchedule.orchestratorSafety`
([FixedSchedule/Compose.lean](FixedSchedule/Compose.lean)). Each entry is a
contract field and what discharges it.

* **Integrity "at most once" (`opened_mono`)**, and `completed_mono` —
  `opened` and `completed` are only ever set (the generated lemmas
  `FixedSchedule.opened.mono`, `FixedSchedule.completed.mono`)
* **Integrity "not before starting time" (`integrity_timing`)** — `safety
  [opened_after_start]`
* **Monotonicity (`monotonicity`)** — `safety [opened_prefix_closed]`: the
  field speaks about a slot below an opened one that is not opened itself,
  and no reachable state has one
* **`open_prefix_agreement`** — `safety [opened_prefix_closed]`, at the
  validator that opened the larger slot
* **the observables' frames (`completed_step_frame`, `complete_frame`,
  `complete_effect`)** — the transition bodies: only `complete_slot`
  touches `completed`, and only its own pair
* **`init_opened`, `init_completed`** — the initializer (the generated
  lemmas `FixedSchedule.opened.init`, `FixedSchedule.completed.init`)
-/

veil module FixedSchedule

/-! ## Types -/

/-- Slot identifiers with a total order. No arithmetic: "the slot `B` below"
is the immutable relation `behind`. -/
type slot
/-- Abstract clock values. -/
type time
/-- Validator identity. -/
type node

instantiate slot_ord : TotalOrder slot
instantiate time_ord : TotalOrder time

/-- The fault pattern, shared with the orchestrator contract. -/
instantiate fm : FaultModel node

/-! ## Immutable configuration -/

/-- The slot's starting time `start(s)`, its deadline minus `Δ`
([FixedSchedule.md](../docs/FixedSchedule.md) §2). The schedule is fixed:
nothing in the protocol moves it. -/
immutable function start_time : slot → time
/-- **The gate relation.** `behind s0 s` says that `s0` is at least `B` slots
below `s`: it stands for `s0 + B ≤ s`, with `B ≥ 1` the protocol's one
parameter ([FixedSchedule.md](../docs/FixedSchedule.md) §2.1). A validator
opens `s` only once it has completed every slot behind `s`.

The model assumes nothing about the relation: every property below holds
for every gate. Under the reading `s0 + B ≤ s` it implies `s0 < s`, it is
monotone in `s` and it is downward closed in `s0`; the instance at
`slot := ℕ` fixes it to that reading. -/
immutable relation behind (s0 : slot) (s : slot)
/-- Initial clock value. No property of this model reads it. -/
immutable individual genesis_time : time

/-! ## Mutable state -/

/-- The abstract global clock (synchronized clocks are a protocol
assumption, as in Algorithm 7 (`algorithm:conductor`)'s preamble). -/
individual now : time

/-! ### Per-validator local state -/

/-- The `open(s)` output has fired at `i` (Module 2
(`mod:orchestrator_2`)). -/
relation opened (i : node) (s : slot)
/-- `i` has received the `complete(s)` input (Module 2
(`mod:orchestrator_2`); within Cadence: the glue has passed `i`'s
finalization of slot `s` to the orchestrator). -/
relation completed (i : node) (s : slot)

#gen_state

/-- The clock starts at `genesis_time`; nothing is opened or completed. -/
after_init {
  now := genesis_time
  opened I S := false
  completed I S := false
}

/-! ## Clock -/

/-- The environment's step: the abstract clock advances monotonically and
nondeterministically. Only the guard "not before the starting time"
consumes it. -/
action tick (t : time) {
  require time_ord.le now t
  now := t
}

/-! ## Opening a slot ([FixedSchedule.md](../docs/FixedSchedule.md) §2.1) -/

/-- The `open(s)` output fires at correct validator `i`, at most once, under
the rule's three conditions, each read off `i`'s own state and the clock:

* the time is at least the slot's starting time;
* `i` has opened every smaller slot;
* `i` has completed every slot behind `s`, the slots `s'` with
  `s' + B ≤ s`. -/
action open_slot (i : node) (s : slot) {
  require ¬ fm.byz i
  -- At most once (Module 2 (`mod:orchestrator_2`), Integrity, first half).
  require ¬ opened i s
  -- (a) Not before the slot's starting time.
  require time_ord.le (start_time s) now
  -- (b) Every smaller slot is opened.
  require ∀ (s' : slot), slot_ord.le s' s ∧ s' ≠ s → opened i s'
  -- (c) The gate: every slot behind `s` is completed.
  require ∀ (s' : slot), behind s' s → completed i s'
  opened i s := true
}

/-! ## Completion input -/

/-- The `complete(s)` input at correct validator `i` — within Cadence, the
glue passing on `i`'s finalization of slot `s`, which it does once the slot
is opened (Algorithm 1, lines 20–22 (`line:upon-finalize`–`line:complete`)).
The contract's `complete` input (`OrchestratorSafety.complete`) is exactly
this action's transition. Asynchronous and unforced; only opened slots
complete, and each at most once. -/
action complete_slot (i : node) (s : slot) {
  require ¬ fm.byz i
  require opened i s
  require ¬ completed i s
  completed i s := true
}

/-! ## Safety properties -/

/-- **No slot is skipped**: the slots a correct validator has opened are
closed downwards. Whoever has opened a slot has opened every smaller one. -/
safety [opened_prefix_closed]
  ∀ (i : node) (s s' : slot),
    ¬ fm.byz i ∧ opened i s ∧ slot_ord.le s' s → opened i s'

/-- **No slot is opened before its starting time** (Module 2
(`mod:orchestrator_2`), Integrity, second half). -/
safety [opened_after_start]
  ∀ (i : node) (s : slot),
    ¬ fm.byz i ∧ opened i s → time_ord.le (start_time s) now

/-- **The gate**: a correct validator that has opened a slot has completed
every slot behind it. Read from the other side: a slot that is opened and
not completed is behind no opened slot, which under the reading
`s' + B ≤ s` bounds the opened slots that are not completed by `B`
([FixedSchedule.md](../docs/FixedSchedule.md) §4.2). -/
safety [gate_completed]
  ∀ (i : node) (s s' : slot),
    ¬ fm.byz i ∧ opened i s ∧ behind s' s → completed i s'

/-! ## Invariants -/

/-- Completions are of opened slots: the caller completes a slot only once
it is opened (Algorithm 1, lines 20–22
(`line:upon-finalize`–`line:complete`)), which `complete_slot`'s guard
enforces. -/
invariant [completed_opened]
  ∀ (i : node) (s : slot),
    ¬ fm.byz i ∧ completed i s → opened i s

/- Proof reconstruction ON: the sweep and the persisted VC theorems below
carry no trusted-SMT step, which is what makes the instance of
[FixedSchedule/Compose.lean](FixedSchedule/Compose.lean) kernel-checked
(axiom-pinned there). Captured at `#gen_spec` like all `veil.smt.*`
options. -/
set_option veil.smt.trust false

/- Streaming theorem persistence (pairs with `trust false`): dischargers
retain their reconstructed witnesses and `#gen_theorems` persists them
incrementally. Captured at `#gen_spec`. -/
set_option veil.gen.streamTheorems true

/- VC registry ([Dependencies.md](../docs/Dependencies.md) §1): persist the
VC statements + metadata for the cross-file check/prove commands. -/
set_option veil.gen.vcRegistry true

/- Proof cache ([Dependencies.md](../docs/Dependencies.md) §2): store every
reconstructed proof this sweep produces in the content-addressed on-disk
cache (`.lake/build/veilcache/`) and consult it before every solve. Every
hit is re-checked against the live goal, and the kernel still checks at
every persistence point. File-level so the dischargers capture it at
`#gen_spec`. -/
set_option veil.cache.proofs true

/- Solver budget for this module's in-file sweep: the one the other models
carry ([ProofPrelude.lean](ProofPrelude.lean)), sized for the slowest
machine that runs cold. File-level, before `#gen_spec`: solver options are
captured there ([CLAUDE.md](../CLAUDE.md), "Build"). -/
set_option veil.smt.timeout 180

#gen_spec

/- The sweep runs with the solver options set above. They are captured at
`#gen_spec`, so a `set_option … in` around this command is inert. -/
#check_invariants

/- Persist the discharged VCs as environment theorems for the composition
layer ([FixedSchedule/Compose.lean](FixedSchedule/Compose.lean)). -/
#gen_theorems

/-! ## Reachability sanity checks

Against vacuous safety: the gate is exercisable. The first trace opens a
slot through a gate that is not empty — a slot behind it was opened and
completed first. The second reaches a slot that is opened and completed. -/

-- No `set_option … in` directly after a trace: see [CLAUDE.md](../CLAUDE.md),
-- "Hard rules".

sat trace {
  open_slot
  complete_slot
  open_slot
  assert (∃ i s0 s, behind s0 s ∧ completed i s0 ∧ opened i s)
}

sat trace {
  any 2 actions
  assert (∃ i s, opened i s ∧ completed i s)
}

end FixedSchedule
