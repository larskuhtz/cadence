import Cadence.Composition
import Cadence.FixedSchedule.Compose
import Cadence.Chorus.Compose
import Cadence.Mvba.Compose

/-! # The composed system — the glue's theorems at the verified instances

[Cadence.lean](Cadence.lean) is verified against the two module
contracts as *class constraints*: its theorems hold for every orchestrator
satisfying `OrchestratorSafety` and every slot consensus satisfying
`SlotConsensusSafety`. [FixedSchedule/Compose.lean](FixedSchedule/Compose.lean)
proves that the gate is such an orchestrator
(`FixedSchedule.orchestratorSafety`) and
[Chorus/Compose.lean](Chorus/Compose.lean) that Chorus is such a slot
consensus (`Chorus.slotConsensusSafety`) — Chorus itself being verified
against the MVBA contract `MVBASafety` as a class constraint, which
[Mvba/Compose.lean](Mvba/Compose.lean) instantiates from the
leader-based MVBA model (`Mvba.mvbaSafety`). This file does the last step: it
**instantiates** the glue's end theorems at those instances, with Chorus's
MVBA constraint filled by `Mvba.mvbaSafety` — they speak about the glue
running the gate's and Chorus's own transition systems, Chorus running
the `Mvba` model's.

No module contract remains as a hypothesis. What does:

* the three modules' immutable configurations (`thG`, `thS`, `thM` — who is
  Byzantine, the gate's start times, genesis time and `behind` relation, the
  proposers, the well-encoded roots, the MVBA's leader schedule and
  validity predicate, and the abstract MVBA state Chorus starts from), and
* that the gate and Chorus agree on **who is Byzantine** (`hbyz`): the
  system's fault model `fm` — the one the gate and the glue are stated
  against — and Chorus's `ByzNodeSet.is_byz` are one fault pattern. The
  contracts are stated against one `byz`, so Chorus's instance has to be
  brought to it; this hypothesis is that transport, and it is the only
  place where two models' notions of "correct" meet. **No such transport
  is needed between Chorus and the MVBA**: both are stated against the
  same `nset.is_byz`, so `Mvba.mvbaSafety` is *exactly* the instance
  Chorus's constraint asks for.

**Chorus's three assumptions at this instantiation.** Chorus states three
`assumption`s about its immutable configuration
([Chorus.lean](Chorus.lean), "Assumptions"): the MVBA starts in an initial state (`[mvba_init]`), and
the two facts about the entry-vector projections `mval_pos` / `mval_neg`
that its agreement argument uses (`[mval_pos_functional]`,
`[mval_pos_neg_excl]`). They enter the composed statement as the
`assumptions` conjunct of the slot-consensus instance's `init` — a
hypothesis on the *initial* states, as the glue's own `[sc_init]` is. At the
intended configuration — `mval_pos e j m := e j = some m`, `mval_neg e j :=
e j = none ∧ is_proposer j` (`chorusTheory` below) — the two projection assumptions are
theorems, so the one genuine hypothesis among the three is that the abstract
MVBA state Chorus starts from is an initial state of `Mvba`
(`chorusTheory_assumptions`).

**The MVBA's value is a meta-block representation.** The value Chorus and
the MVBA exchange is `MetaBlock node merkle_root` ([Interfaces.lean](Interfaces.lean)): each
proposer's entry with, for a positive entry, the kind of certificate that
holds it. Agreement is over its entry vector `node → Option merkle_root`,
so two correct validators may decide representations that differ in their
certificates ([PaperAlignment.md](../docs/PaperAlignment.md) §8.1). The safety theorem below holds
for every MVBA theory, whatever its `ent`; the intended one projects a
representation to its entries (`mvbaTheory`).

Nothing about the temporal obligations enters here — MCP Safety is a safety
property, and its proof needs only the proven `…Safety` fragments. The
temporal levels (`OrchestratorTemporal`, `SlotConsensusTemporal`,
`MVBATemporal`) are consumed by nothing in this file. All three have
instances in this development, from named hypotheses: `Mvba.mvbaTemporal`
([Mvba/Temporal.lean](Mvba/Temporal.lean)), `Chorus.chorusTemporal`
([Chorus/Temporal.lean](Chorus/Temporal.lean)), at the concrete quorum
family and the configurations below, and `FixedSchedule.gateTemporal`
([FixedSchedule/Temporal.lean](FixedSchedule/Temporal.lean)). The composed
system's timed claims on the fixed schedule, which consume them, start
from `Composed.corollary4` ([Composed/Corollary4.lean](Composed/Corollary4.lean)),
and MCP Safety across two times of a run and the block forms are in
[Blocks.lean](Blocks.lean). The theorems here keep the
fragments: they hold for every gate and Chorus theory, and safety needs
nothing more.

The one composition claim this file does *not* make is the one declared out
of scope throughout ([CompositionContracts.md](../docs/CompositionContracts.md)
§7): that running the
gate and Chorus *implements* the glue's oracle steps — trace-level
refinement. Here the glue's `orch_step`/`sc_step` are the modules' own
transitions, and Chorus's `mvba_step` is the `Mvba` model's own internal
transition, which is as close as a state-based composition comes. The
glue's handlers give their inputs through the modules' own input
transitions (the gate's `complete_slot`; Chorus's `participate`, `propose`,
`decline` and `abandon`), so the composed system's Chorus participates,
proposes, declines and abandons exactly when the glue calls it to. -/

namespace Cadence
open Classical

section System

variable {slot time node nodeset merkle_root view Phase PathChoice : Type}
  [Inhabited slot] [Inhabited time] [Inhabited node]
  [Inhabited nodeset] [Inhabited merkle_root] [Inhabited view] [Inhabited Phase] [Inhabited PathChoice]
  [TotalOrder slot] [TotalOrder time]
  -- The MVBA's views are ordered, with a least view.
  [TotalOrderWithMinimum view]
  [fm : FaultModel node]
  [nset : ByzNodeSet node nodeset]
  -- The quorum counting facts beyond `ByzNodeSet`'s intersection axioms,
  -- which Chorus consumes; proven for the concrete quorum families in
  -- [ByzQuorum.lean](ByzQuorum.lean), like `ByzNodeSet` itself.
  [cnt : Cadence.ByzNodeSetCounting node nodeset nset]
  [Phase_Enum : Chorus.Phase_EnumClass Phase]
  [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]

/-- A contract instance stated against one fault pattern is an instance
against any propositionally equal one. Used to bring Chorus's instance
(stated against `ByzNodeSet.is_byz`) to the system's fault model. -/
@[implicit_reducible]
def SlotConsensusSafety.castByz {slot validator proposal pvector state : Type}
    {byz byz' : validator → Prop} (h : byz = byz')
    (S : SlotConsensusSafety slot validator proposal pvector state byz) :
    SlotConsensusSafety slot validator proposal pvector state byz' :=
  h ▸ S

/-! ### Chorus at the `Mvba` instance

The four abstract sorts Chorus's MVBA constraint is stated over are
instantiated at the `Mvba` model's own types: the value is the meta-block
representation `MetaBlock node merkle_root`, the entry vector
`node → Option merkle_root`, the state is the model's abstract state, the
message type the model's `Msg`. -/

/-- Chorus's slot-consensus instance with its MVBA constraint filled by
`Mvba.mvbaSafety thM`, brought to the system's fault model. -/
@[implicit_reducible]
noncomputable def chorusInstance
    (thS : Chorus.Theory slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)
    (thM : Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view)
    (hbyz : ∀ i, (nset.is_byz i = true) ↔ fm.byz i) :
    SlotConsensusSafety slot node merkle_root (slot × (node → Option merkle_root))
      (slot × Chorus.State (Chorus.FieldAbstractType slot node nodeset merkle_root
        (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
        (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice))
      fm.byz :=
  SlotConsensusSafety.castByz (funext fun i => propext (hbyz i))
    (Chorus.slotConsensusSafety (mvba := Mvba.mvbaSafety thM) thS)

/-- The glue's transition system at the verified instances: slots ordered
by the system's slot order, the fault model the system's `fm`, the
orchestrator state the gate's state, each slot's consensus state a
Chorus state (whose MVBA is the `Mvba` model), proposal vectors the tagged
Chorus decision vectors. -/
noncomputable abbrev systemRTS (thG : FixedSchedule.Theory slot time node)
    (thS : Chorus.Theory slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)
    (thM : Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view)
    (hbyz : ∀ i, (nset.is_byz i = true) ↔ fm.byz i) :=
  @Cadence.relationalTransitionSystem slot node (slot × (node → Option merkle_root)) merkle_root
    (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node))
    (slot × Chorus.State (Chorus.FieldAbstractType slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)) time
    _ _ _ _ _ _ _ _ _ fm
    (FixedSchedule.orchestratorSafety thG) (chorusInstance thS thM hbyz)

/-- **MCP Safety, positional form, for the composed system** (Definition 1
(`def:safety`), Lemma 1 (`lemma:cadence-safety`)): in every reachable state of the glue running the
gate and Chorus — Chorus running the `Mvba` model as its MVBA — two
correct validators never disagree on the log entry at a given position. No
contract hypothesis is left: only the three modules' configurations and the
gate's and Chorus's agreement on the fault pattern. -/
theorem system_positional_log_safety
    (thG : FixedSchedule.Theory slot time node)
    (thS : Chorus.Theory slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)
    (thM : Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view)
    (hbyz : ∀ i, (nset.is_byz i = true) ↔ fm.byz i)
    {th : Cadence.Theory slot node (slot × (node → Option merkle_root)) merkle_root
      (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node))
      (slot × Chorus.State (Chorus.FieldAbstractType slot node nodeset merkle_root
        (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
        (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)) time}
    {st : Cadence.State (Cadence.FieldAbstractType slot node (slot × (node → Option merkle_root)) merkle_root
      (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node))
      (slot × Chorus.State (Chorus.FieldAbstractType slot node nodeset merkle_root
        (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
        (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)) time)}
    (hreach : (systemRTS thG thS thM hbyz).reachable th st)
    {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × (slot × (node → Option merkle_root)))}
    (hLi : Cadence.IsLog st i Li) (hLj : Cadence.IsLog st j Lj) :
    ∀ k (h₁ : k < Li.length) (h₂ : k < Lj.length), Li[k]'h₁ = Lj[k]'h₂ :=
  @Cadence.positional_log_safety slot node (slot × (node → Option merkle_root)) merkle_root
    (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node))
    (slot × Chorus.State (Chorus.FieldAbstractType slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)) time
    _ _ _ _ _ _ _ _ _ fm
    (FixedSchedule.orchestratorSafety thG) (chorusInstance thS thM hbyz)
    th st hreach i j hi hj Li Lj hLi hLj

/-- **No gap in a correct log, for the composed system** (the second half
of the Safety row of [FixedSchedule.md](../docs/FixedSchedule.md) §3): in
every reachable state of the glue running the gate and Chorus, a correct
validator whose log holds slot `s` holds every slot below `s`. With
`system_positional_log_safety` this is the paper's MCP Safety on a fixed
schedule: two correct logs agree position by position, and neither skips a
slot. The hypotheses are the same. -/
theorem system_log_gapless
    (thG : FixedSchedule.Theory slot time node)
    (thS : Chorus.Theory slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)
    (thM : Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view)
    (hbyz : ∀ i, (nset.is_byz i = true) ↔ fm.byz i)
    {th : Cadence.Theory slot node (slot × (node → Option merkle_root)) merkle_root
      (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node))
      (slot × Chorus.State (Chorus.FieldAbstractType slot node nodeset merkle_root
        (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
        (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)) time}
    {st : Cadence.State (Cadence.FieldAbstractType slot node (slot × (node → Option merkle_root)) merkle_root
      (FixedSchedule.State (FixedSchedule.FieldAbstractType slot time node))
      (slot × Chorus.State (Chorus.FieldAbstractType slot node nodeset merkle_root
        (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
        (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)) time)}
    (hreach : (systemRTS thG thS thM hbyz).reachable th st)
    {i : node} (hi : ¬ fm.byz i) {s s' : slot} {v : slot × (node → Option merkle_root)}
    (hv : Cadence.AppendedIn st i s v) (hlt : TotalOrder.le s' s ∧ s' ≠ s) :
    ∃ v', Cadence.AppendedIn st i s' v' := by
  letI := FixedSchedule.orchestratorSafety (fm := fm) thG
  letI := chorusInstance thS thM hbyz
  exact Cadence.reachable_log_gapless hreach i s s' v ⟨hi, hv, hlt⟩

/-! ### The configurations, and Chorus's assumptions discharged

`chorusTheory` is the Chorus configuration with the entry-vector
projections and the certificate kind fixed the way the value types dictate,
and `mvbaTheory` the MVBA configuration with `ent` the representation's
entries; `chorusTheory_assumptions` shows that of Chorus's three
`assumption`s only `[mvba_init]` survives as a hypothesis at it. -/

/-- The MVBA configuration at the system's instantiation: the validity
predicate and the leader schedule, with `ent := MetaBlock.entries` — a
representation's entry vector is its entries with the certificates
dropped. -/
@[implicit_reducible]
def mvbaTheory (valid : MetaBlock node merkle_root → Bool) (leader : view → node → Bool) :
    Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view :=
  ⟨MetaBlock.entries, valid, leader⟩

/-- The Chorus configuration at the system's instantiation: the proposers,
the well-encoded roots, and the abstract MVBA state Chorus starts from, with
`mval_pos e j m := e j = some m`, `mval_neg e j := e j = none ∧
is_proposer j`, and `mval_fb v j` when `v`'s entry for `j` is held by a
`FallbackQC`.

A vector's entry for `j` is either a root (`mval_pos`) or a proposer's
explicit absence (`mval_neg`); a non-proposer has neither. `mvba_propose`
requires every entry to be a proposer's, so with `mval_neg v j := v j =
none` alone a non-proposer would always have an entry, no vector would be
proposable, and the MVBA would never receive an input
([Liveness.md](../docs/Liveness.md) §4.6, Finding 1). -/
@[implicit_reducible]
noncomputable def chorusTheory (is_proposer : node → Bool) (well_encoded : merkle_root → Bool)
    (mvba_init_state : Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view)) :
    Chorus.Theory slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice :=
  ⟨is_proposer, well_encoded,
    fun v j m => decide (v j = some m), fun v j => decide (v j = none ∧ is_proposer j = true),
    fun v j => decide ((v j).map Prod.snd = some CertKind.fallbackQC),
    mvba_init_state⟩

omit [TotalOrder slot] fm in
/-- At `chorusTheory`, Chorus's three assumptions reduce to the one that is a
genuine hypothesis: the abstract MVBA state Chorus starts from is an initial
state of the `Mvba` model (the two projection assumptions hold by
computation). -/
theorem chorusTheory_assumptions
    (thM : Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view)
    (is_proposer : node → Bool) (well_encoded : merkle_root → Bool)
    (mvba_init_state : Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view)) :
    (Chorus.relationalTransitionSystem slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice
      (mvba := Mvba.mvbaSafety thM)).assumptions
        (chorusTheory is_proposer well_encoded mvba_init_state)
    ↔ (Mvba.mvbaSafety thM).init mvba_init_state := by
  constructor
  · rintro ⟨h, -, -⟩
    exact h
  · intro h
    refine ⟨h, ?_, ?_⟩
    · intro v j m1 m2 h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      rw [h1] at h2
      exact Option.some.inj h2
    · rintro v j m ⟨h1, h2⟩
      simp only [decide_eq_true_eq] at h1 h2
      rw [h1] at h2
      exact Option.some_ne_none _ h2.1

end System
end Cadence

/-! ## The pinned trust base

The composed theorems rest on the standard Lean trio alone: each is the
glue's theorem applied to kernel-checked instances (the gate's; Chorus's,
with the `Mvba` model's plugged into it; and the transport of Chorus's
instance to the system's fault model, a rewrite along a propositional
equality of predicates). -/

/--
info: 'Cadence.system_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_positional_log_safety

/--
info: 'Cadence.system_log_gapless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_log_gapless
