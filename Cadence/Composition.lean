import Cadence.Cadence
import Mathlib.Data.Nat.Init

/-! # Composition layer

Plain-Lean theorems about the glue ([Cadence.lean](Cadence.lean)) over the
module contracts of [Interfaces.lean](Interfaces.lean), per
[CompositionContracts.md](../docs/CompositionContracts.md).
Everything here rests on the per-VC theorems persisted by the `#gen_theorems`
command in the glue's model file (named `Cadence.<action>_<property>` /
`Cadence.initializer_<property>`), composed by ordinary induction over the
generated `RelationalTransitionSystem.reachable` relation into

> **`<Module>.invariants_of_reachable`** — every reachable state of the
> module satisfies its assembled `Invariants` conjunction —

and one named **`<Module>.reachable_<property>`** projection per conjunct.
Both are *emitted* here by `#gen_composition <Module>`, from the per-action
preservation lemmas the same `#gen_theorems` commands emit, so no consumer
indexes the `Invariants` conjunction positionally — a property that is
renamed or reordered fails loudly by name. The contract instances and
corollaries below are projected from those. The trust base is exactly that
of the `#check_invariants` sweep — and since the glue runs with proof
reconstruction, that base is the standard
`propext`/`Classical.choice`/`Quot.sound` trio alone: the persisted VC
theorems are kernel-checked proofs with **no `sorryAx`**, pinned by the
`#guard_msgs` axiom checks at the end of this file. No new axioms or trust
are introduced here.

## What is established

* **`Cadence.invariants_of_reachable`** and the `Cadence.reachable_<property>`
  projections — every reachable state of the glue satisfies its declared
  safety properties and invariants, for *any* instances of the two
  contracts.
* **`Cadence.positional_log_safety`** — the paper's MCP Safety over
  positional logs, for the glue at *any* instances of the two contracts;
  [System.lean](System.lean) instantiates it at the gate and Chorus
  instances.
* The contract instances live beside their models: `FixedSchedule ⊨
  OrchestratorSafety` in [FixedSchedule/Compose.lean](FixedSchedule/Compose.lean)
  and `Chorus ⊨ SlotConsensusSafety` in
  [Chorus/Compose.lean](Chorus/Compose.lean), so that this file depends on
  neither model's build.

The glue drives every input it gives through the contracts' input
transitions (`orch.complete`, `sc.participate`, `sc.propose`, `sc.decline`,
`sc.abandon`), so the records it reads of its own calls are the
instances'. Out of scope
([CompositionContracts.md](../docs/CompositionContracts.md) §7): that the
modules' runs implement the glue's oracle steps — trace-level refinement,
named in [System.lean](System.lean)'s header. -/

/- Maintainer notes. The generated VC theorems and `relationalTransitionSystem`
are elaborated under `open Classical` without `DecidableEq` binders, so every
decidability instance in them is `Classical.propDecidable`. This file works in
the same instance regime, and never applies a generated VC theorem by hand:
`#gen_composition` extracts the canonical instantiation from the module's own
`relationalTransitionSystem` (see [CLAUDE.md](../CLAUDE.md), "Hard rules").
[CompositionContracts.md](../docs/CompositionContracts.md) §4 has the three
sources of a two-state contract fact and when each applies. -/

open Veil

/-- Bridge from a persisted Veil VC theorem (a
`meetsSpecificationIfSuccessfulAssuming` statement about an action) to a
Hoare triple on the action's derived transition — the form consumed by the
`reachable` induction. Composes Veil's `toTransitionDerived_sound` with
`Transition.meetsSpecificationIfSuccessful_eq`. -/
theorem triple_of_meets {ρ σ α : Type} [Inhabited α] {m : Veil.Mode}
    {act : Veil.VeilM m ρ σ α} {assu : ρ → Prop} {pre post : Veil.SProp ρ σ}
    (h : act.meetsSpecificationIfSuccessfulAssuming assu pre post) :
    ∀ r s s', assu r → pre r s → act.toTransitionDerived r s s' → post r s' := by
  intro r s s' hassu hpre htr
  rw [← Veil.VeilM.toTransitionDerived_sound] at htr
  exact ((Veil.Transition.meetsSpecificationIfSuccessful_eq act _ _).mpr h) r s s' ⟨hassu, hpre⟩ htr

/-! ## The positional-log lemma (generic half)

The paper's MCP Safety (Definition 1 (`def:safety`)) speaks about *positions* of ordered
logs; the glue module proves the slot-indexed residues. The bridge is a
protocol-independent fact about sorted association lists: if two strictly
sorted lists agree on shared keys and are mutually downward-closed (a key
of one that lies strictly below some key of the other also occurs in the
other), then they agree *positionally* on their common prefix. This is
the list-level content of Lemma 1 (`lemma:cadence-safety`)'s case analysis. -/

/-- Generic positional prefix agreement for sorted association lists. -/
theorem sorted_prefix_agreement {α β : Type} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (hasym : ∀ a b, r a b → r b a → False)
    (rtotal : ∀ a b, r a b ∨ a = b ∨ r b a)
    {L₁ L₂ : List (α × β)}
    (hs₁ : L₁.Pairwise (fun a b => r a.1 b.1)) (hs₂ : L₂.Pairwise (fun a b => r a.1 b.1))
    (agree : ∀ s v v', (s, v) ∈ L₁ → (s, v') ∈ L₂ → v = v')
    (down₁₂ : ∀ s v s' v', (s, v) ∈ L₁ → (s', v') ∈ L₂ → r s s' → ∃ u, (s, u) ∈ L₂)
    (down₂₁ : ∀ s v s' v', (s, v) ∈ L₂ → (s', v') ∈ L₁ → r s s' → ∃ u, (s, u) ∈ L₁) :
    ∀ k (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k]'h₁ = L₂[k]'h₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro h₁ h₂
    have mono₁ := List.pairwise_iff_getElem.mp hs₁
    have mono₂ := List.pairwise_iff_getElem.mp hs₂
    -- The two entries at position k.
    have hm₁ : L₁[k]'h₁ ∈ L₁ := List.getElem_mem h₁
    have hm₂ : L₂[k]'h₂ ∈ L₂ := List.getElem_mem h₂
    -- Key sub-argument, used symmetrically: the slot at position k of one
    -- log cannot be strictly below the slot at position k of the other.
    -- (Otherwise it occurs in the other log by downward closure, at an
    -- index < k, where the IH pins it back into the first log — clashing
    -- with strict sortedness at position k.)
    have not_lt₁₂ : ¬ r (L₁[k]'h₁).1 (L₂[k]'h₂).1 := by
      intro hr
      obtain ⟨u, hu⟩ := down₁₂ (L₁[k]'h₁).1 (L₁[k]'h₁).2 (L₂[k]'h₂).1 (L₂[k]'h₂).2
        hm₁ hm₂ hr
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hu
      -- j < k in L₂, since its slot is strictly below L₂[k]'s slot.
      have hjk : j < k := by
        rcases Nat.lt_trichotomy j k with h | h | h
        · exact h
        · exfalso; subst h; rw [hje] at hr; exact hirr _ hr
        · exfalso
          have := mono₂ k j h₂ hj h
          rw [hje] at this
          exact hasym _ _ hr this
      -- By IH, position j agrees, so L₁[j] carries the same slot as L₁[k].
      have hIH := IH j hjk (by omega) (by omega)
      have : (L₁[j]'(by omega)).1 = (L₁[k]'h₁).1 := by
        rw [hIH, hje]
      have hmono := mono₁ j k (by omega) h₁ hjk
      rw [this] at hmono
      exact hirr _ hmono
    have not_lt₂₁ : ¬ r (L₂[k]'h₂).1 (L₁[k]'h₁).1 := by
      intro hr
      obtain ⟨u, hu⟩ := down₂₁ (L₂[k]'h₂).1 (L₂[k]'h₂).2 (L₁[k]'h₁).1 (L₁[k]'h₁).2
        hm₂ hm₁ hr
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hu
      have hjk : j < k := by
        rcases Nat.lt_trichotomy j k with h | h | h
        · exact h
        · exfalso; subst h; rw [hje] at hr; exact hirr _ hr
        · exfalso
          have := mono₁ k j h₁ hj h
          rw [hje] at this
          exact hasym _ _ hr this
      have hIH := IH j hjk (by omega) (by omega)
      have : (L₂[j]'(by omega)).1 = (L₂[k]'h₂).1 := by
        rw [← hIH, hje]
      have hmono := mono₂ j k (by omega) h₂ hjk
      rw [this] at hmono
      exact hirr _ hmono
    -- Hence the slots agree, and same-slot agreement pins the vectors.
    have hslots : (L₁[k]'h₁).1 = (L₂[k]'h₂).1 := by
      rcases rtotal (L₁[k]'h₁).1 (L₂[k]'h₂).1 with h | h | h
      · exact absurd h not_lt₁₂
      · exact h
      · exact absurd h not_lt₂₁
    have hvecs : (L₁[k]'h₁).2 = (L₂[k]'h₂).2 := by
      apply agree (L₁[k]'h₁).1
      · exact List.getElem_mem h₁
      · rw [hslots]; exact List.getElem_mem h₂
    exact Prod.ext hslots hvecs

/-! ## Cadence glue module: `Invariants` hold in every reachable state -/

namespace Cadence
open Classical

variable {slot node pvector proposal ostate scstate time : Type}
  [Inhabited slot] [Inhabited node] [Inhabited pvector] [Inhabited proposal]
  [Inhabited ostate] [Inhabited scstate] [Inhabited time]
  [TotalOrder slot] [TotalOrder time] [fm : FaultModel node]
  [orch : OrchestratorSafety node slot ostate time fm.byz]
  [sc : SlotConsensusSafety slot node proposal pvector scstate fm.byz]

/-! Every reachable state of the Cadence glue satisfies the assembled
invariant clump — the induction over `reachable`, one case per action, each
discharged by the per-action preservation lemma `#gen_theorems` emitted in
[Cadence.lean](Cadence.lean) — together with one named
`reachable_<property>` projection per conjunct, in declaration order.
Emitted by Veil from the module's own `relationalTransitionSystem`, so the
composition regime (the canonical instantiation of every VC theorem) is
extracted rather than restated here; everything goes through `addDecl` and
is kernel-checked. Stated for arbitrary instances of the two contracts:
this is the glue's claim *as a function of its assumptions*. -/
#gen_composition Cadence

/-! ### MCP Safety in positional form (Definition 1 (`def:safety`), Lemma 1 (`lemma:cadence-safety`))

The paper's top-level safety property over ordered local logs, derived
from the SMT-checked slot-indexed residues: `log_agreement` gives
same-slot agreement, and `log_gapless` gives mutual downward closure (below
a slot in one correct log, every slot is in that log, so a slot of one log
below a slot of the other is in the other); `sorted_prefix_agreement` lifts
the two to positional prefix consistency. A validator's *local log* is any list
enumerating its `appended` relation in strictly increasing slot order
(`IsLog`) — existence of such a list for a reachable state is a
finiteness fact (each action appends at most one entry) deliberately not
formalised; the theorem quantifies over any such enumeration, exactly
matching the paper's `local_log(p, t)`. -/

/-- `v` is appended for slot `s` in `i`'s local log, in state `st`. -/
def AppendedIn
    (st : Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time))
    (i : node) (s : slot) (v : pvector) : Prop :=
  @Veil.FieldRepresentation.get _ _ _
    (@Cadence.instAbstractFieldRepresentation slot node pvector proposal ostate scstate time
      (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b))
      Cadence.State.Label.appended)
    st.appended i s v = true

/-- `L` is `i`'s local log in state `st`: the (slot, vector) pairs of
`appended`, listed in strictly increasing slot order. -/
def IsLog
    (st : Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time))
    (i : node) (L : List (slot × pvector)) : Prop :=
  L.Pairwise (fun a b => TotalOrder.le a.1 b.1 ∧ a.1 ≠ b.1) ∧
  ∀ s v, ((s, v) ∈ L ↔ AppendedIn st i s v)

set_option maxHeartbeats 1000000 in
/-- **MCP Safety, positional form**: two correct validators never disagree on
the log entry at a given position — for the glue over *any* orchestrator
and slot consensus satisfying the contracts. -/
theorem positional_log_safety
    {th : Cadence.Theory slot node pvector proposal ostate scstate time}
    {st : Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time)}
    (hreach : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).reachable th st)
    {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × pvector)} (hLi : IsLog st i Li) (hLj : IsLog st j Lj) :
    ∀ k (h₁ : k < Li.length) (h₂ : k < Lj.length), Li[k]'h₁ = Lj[k]'h₂ := by
  have hla := reachable_log_agreement hreach
  have hgl := reachable_log_gapless hreach
  apply sorted_prefix_agreement (r := fun a b : slot => TotalOrder.le a b ∧ a ≠ b)
  · intro a ⟨_, hne⟩; exact hne rfl
  · intro a b ⟨hab, hne⟩ ⟨hba, _⟩; exact hne (TotalOrder.le_antisymm _ _ hab hba)
  · intro a b
    by_cases he : a = b
    · exact Or.inr (Or.inl he)
    · rcases TotalOrder.le_total a b with h | h
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr (Or.inr ⟨h, fun hba => he hba.symm⟩)
  · exact hLi.1
  · exact hLj.1
  · -- same-slot agreement
    intro s v v' hv hv'
    have hai := (hLi.2 s v).mp hv
    have haj := (hLj.2 s v').mp hv'
    exact hla i j s v v' ⟨hi, hj, hai, haj⟩
  · -- downward closure Li → Lj: below an appended slot of j's log, every
    -- slot is in j's log
    intro s _ s' v' _ hv' hr
    obtain ⟨u, hu⟩ := hgl j s' s v' ⟨hj, (hLj.2 s' v').mp hv', hr⟩
    exact ⟨u, (hLj.2 s u).mpr hu⟩
  · -- downward closure Lj → Li, symmetrically
    intro s _ s' v' _ hv' hr
    obtain ⟨u, hu⟩ := hgl i s' s v' ⟨hi, (hLi.2 s' v').mp hv', hr⟩
    exact ⟨u, (hLi.2 s u).mpr hu⟩

end Cadence

/-! ## The pinned trust base

The composition artefacts rest on the standard Lean trio alone: the
persisted VC theorems this file composes are kernel-checked reconstructed
proofs, with **no `sorryAx`**, and the step-level contract fields are proven
by unfolding Veil's own transition definitions. A regression that
reintroduces trusted SMT anywhere below these theorems (e.g. a module sweep
silently falling back to `veil.smt.trust true`) fails these guards. -/

/--
info: 'Cadence.positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.positional_log_safety
