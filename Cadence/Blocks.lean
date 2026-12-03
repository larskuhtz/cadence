import Cadence.System
import Cadence.Fairness

/-! # Blocks — the ledger's view of the logs

[FixedSchedule.md](../docs/FixedSchedule.md) §2.7, stage X5. A *block* is a
slot whose certified entries are not all `⊥`; blocks are numbered
consecutively, and the ledger sees blocks only. Here:

* **a block** (`IsBlock`) is a vector that includes some proposal, in the
  vocabulary of the slot-consensus contract (`includes`); at Chorus's
  instance that is a vector with an entry that is not `⊥`
  (`chorusInstance_isBlock_iff`). A log's vector of a slot is the vector
  the slot finalized, so a block is read off the certified entries;
* **a validator's blocks** (`blocks`) are its log filtered to blocks, and a
  block's number is its position in that list: consecutive by
  construction, in slot order (`blocks_pairwise`), with every entry of the
  log whose vector is a block among them (`mem_blocks`).

**What is proven.** Two correct validators' block lists agree position by
position (`positional_block_safety`), and a block has the same number in
both (`block_number_agree`), for the glue over any orchestrator and slot
consensus satisfying the contracts; the same at the composed system's
instances (`system_positional_block_safety`). Both rest on positional log
safety and gapless logs ([Composition.lean](Composition.lean)) and on two
facts about lists: lists that agree at every common position are prefixes
of one another, and filtering keeps that.

**Across two times.** Definition 1 (`def:safety`) compares the log of one
correct validator at one time with the log of another at any other time.
`positional_log_safety` compares two logs at one state; the run forms here
(`run_positional_log_safety`, `run_positional_block_safety`,
`run_block_number_agree` and their composed-system forms) compare two
indices of one run, which is the definition's statement. They use the same two invariants, each at its own
index, and that an appended vector stays appended.

**Below the model.** That a recovered proposal turns out invalid is not
modelled: entries are roots, and payload validity is not among the model's
predicates. The definition reads the entries only, so such a slot is a
block, an empty one, as §2.7 says. Execution, which sees blocks only, is
outside the model. -/

namespace Cadence

open Classical

/-! ## Lists that agree position by position -/

/-- Two lists that agree at every common position: one is a prefix of the
other. -/
theorem prefix_of_positional {α : Type} {L₁ L₂ : List α}
    (h : ∀ k (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k]'h₁ = L₂[k]'h₂) :
    L₁ <+: L₂ ∨ L₂ <+: L₁ := by
  rcases le_total L₁.length L₂.length with hl | hl
  · left
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem (by simp [hl])
    intro k h₁ h₂
    rw [List.getElem_take]
    exact h k h₁ (by omega)
  · right
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem (by simp [hl])
    intro k h₁ h₂
    rw [List.getElem_take]
    exact (h k (by omega) h₁).symm

/-- Filtering two lists that agree position by position keeps them agreeing
position by position. -/
theorem filter_positional {α : Type} {L₁ L₂ : List α} (p : α → Bool)
    (h : ∀ k (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k]'h₁ = L₂[k]'h₂) :
    ∀ k (h₁ : k < (L₁.filter p).length) (h₂ : k < (L₂.filter p).length),
      (L₁.filter p)[k]'h₁ = (L₂.filter p)[k]'h₂ := by
  intro k h₁ h₂
  rcases prefix_of_positional h with hp | hp
  · exact (hp.filter p).getElem h₁
  · exact ((hp.filter p).getElem h₂).symm

/-- In two lists strictly sorted by key that agree position by position, an
entry with the same key sits at the same position, with the same value. -/
theorem index_agree_of_positional {α β : Type} {r : α → α → Prop} (hirr : ∀ a, ¬ r a a)
    {L₁ L₂ : List (α × β)}
    (hs₁ : L₁.Pairwise (fun a b => r a.1 b.1)) (hs₂ : L₂.Pairwise (fun a b => r a.1 b.1))
    (h : ∀ k (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k]'h₁ = L₂[k]'h₂)
    {k k' : Nat} {s : α} {v v' : β} (hk : L₁[k]? = some (s, v)) (hk' : L₂[k']? = some (s, v')) :
    k = k' ∧ v = v' := by
  -- In a list strictly sorted by key, two positions holding the same key are one.
  have uniq : ∀ {L : List (α × β)}, L.Pairwise (fun a b => r a.1 b.1) →
      ∀ {a b : Nat} (ha : a < L.length) (hb : b < L.length), (L[a]'ha).1 = (L[b]'hb).1 → a = b := by
    intro L hL a b ha hb he
    have mono := List.pairwise_iff_getElem.mp hL
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · have hr := mono a b ha hb hab
      rw [he] at hr
      exact absurd hr (hirr _)
    · exact hab
    · have hr := mono b a hb ha hab
      rw [he] at hr
      exact absurd hr (hirr _)
  obtain ⟨hk1, hkv⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hk2, hkv'⟩ := List.getElem?_eq_some_iff.mp hk'
  by_cases hkl : k < L₂.length
  · have e : L₂[k]'hkl = (s, v) := (h k hk1 hkl).symm.trans hkv
    have hkk : k = k' := uniq hs₂ hkl hk2 (by rw [e, hkv'])
    subst hkk
    refine ⟨rfl, ?_⟩
    have hvv := e.symm.trans hkv'
    simpa using hvv
  · have hk'1 : k' < L₁.length := by omega
    have e : L₁[k']'hk'1 = (s, v') := (h k' hk'1 hk2).trans hkv'
    have hkk : k' = k := uniq hs₁ hk'1 hk1 (by rw [e, hkv])
    omega

/-! ## Blocks -/

section BlockDefs

variable {slot node proposal pvector scstate : Type} {byz : node → Prop}

/-- **A block** ([FixedSchedule.md](../docs/FixedSchedule.md) §2.7): a
vector that includes some proposal, so whose certified entries are not all
`⊥`. The definition reads the entries only: a slot whose recovered proposal
turns out invalid is a block, an empty one; payload validity is below the
model, whose entries are roots. -/
def IsBlock (sc : SlotConsensusSafety slot node proposal pvector scstate byz) (v : pvector) : Prop :=
  ∃ j P, sc.includes v j P

/-- **A validator's blocks**: its log filtered to the entries whose vector is
a block. A block's number is its position in this list. -/
noncomputable def blocks (sc : SlotConsensusSafety slot node proposal pvector scstate byz)
    (L : List (slot × pvector)) : List (slot × pvector) :=
  L.filter (fun e => decide (IsBlock sc e.2))

/-- The blocks are exactly the log entries whose vector is a block. -/
theorem mem_blocks (sc : SlotConsensusSafety slot node proposal pvector scstate byz)
    {e : slot × pvector} {L : List (slot × pvector)} :
    e ∈ blocks sc L ↔ e ∈ L ∧ IsBlock sc e.2 := by
  simp [blocks]

end BlockDefs

/-! ## Block safety, for the glue over any contract instances -/

section Glue

variable {slot node pvector proposal ostate scstate time : Type}
  [Inhabited slot] [Inhabited node] [Inhabited pvector] [Inhabited proposal]
  [Inhabited ostate] [Inhabited scstate] [Inhabited time]
  [TotalOrder slot] [TotalOrder time] [fm : FaultModel node]
  [orch : OrchestratorSafety node slot ostate time fm.byz]
  [sc : SlotConsensusSafety slot node proposal pvector scstate fm.byz]

omit [Inhabited slot] [Inhabited node] [Inhabited pvector] [Inhabited proposal]
  [Inhabited ostate] [Inhabited scstate] [Inhabited time] [TotalOrder time] orch in
/-- **Block numbers follow slot order**: a log's blocks are strictly
increasing by slot. -/
theorem blocks_pairwise
    {st : Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time)}
    {i : node} {L : List (slot × pvector)} (hL : IsLog st i L) :
    (blocks sc L).Pairwise (fun a b => TotalOrder.le a.1 b.1 ∧ a.1 ≠ b.1) :=
  hL.1.sublist (List.filter_sublist ..)

/-- **Block safety, positional**: in every reachable state, two correct
validators never hold different blocks under the same number — for the glue
over any orchestrator and slot consensus satisfying the contracts. -/
theorem positional_block_safety
    {th : Cadence.Theory slot node pvector proposal ostate scstate time}
    {st : Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time)}
    (hreach : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).reachable th st)
    {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × pvector)} (hLi : IsLog st i Li) (hLj : IsLog st j Lj) :
    ∀ k (h₁ : k < (blocks sc Li).length) (h₂ : k < (blocks sc Lj).length),
      (blocks sc Li)[k]'h₁ = (blocks sc Lj)[k]'h₂ := by
  unfold blocks
  exact filter_positional _ (positional_log_safety hreach hi hj hLi hLj)

/-- **A block has one number**: if slot `s` is block `k` of one correct
validator and block `k'` of another, in the same reachable state, then
`k = k'` and the two hold the same vector. -/
theorem block_number_agree
    {th : Cadence.Theory slot node pvector proposal ostate scstate time}
    {st : Cadence.State (Cadence.FieldAbstractType slot node pvector proposal ostate scstate time)}
    (hreach : (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time).reachable th st)
    {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × pvector)} (hLi : IsLog st i Li) (hLj : IsLog st j Lj)
    {k k' : Nat} {s : slot} {v v' : pvector}
    (hk : (blocks sc Li)[k]? = some (s, v)) (hk' : (blocks sc Lj)[k']? = some (s, v')) :
    k = k' ∧ v = v' :=
  index_agree_of_positional (r := fun a b : slot => TotalOrder.le a b ∧ a ≠ b)
    (fun _ h => h.2 rfl) (blocks_pairwise hLi) (blocks_pairwise hLj)
    (positional_block_safety hreach hi hj hLi hLj) hk hk'

/-- **MCP Safety across two times** (Definition 1 (`def:safety`)): in one
run, the log of a correct validator at one index and the log of another
correct validator at any other index agree position by position. This is
the definition's own statement, which compares logs at two times;
`positional_log_safety` compares two logs at one state. -/
theorem run_positional_log_safety
    {th : Cadence.Theory slot node pvector proposal ostate scstate time}
    (r : LRun (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time) th)
    {m₁ m₂ : Nat} {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × pvector)} (hLi : IsLog (r.at' m₁) i Li) (hLj : IsLog (r.at' m₂) j Lj) :
    ∀ k (h₁ : k < Li.length) (h₂ : k < Lj.length), Li[k]'h₁ = Lj[k]'h₂ := by
  have hla := reachable_log_agreement (r.reachable (max m₁ m₂))
  have hgl₁ := reachable_log_gapless (r.reachable m₁)
  have hgl₂ := reachable_log_gapless (r.reachable m₂)
  -- An appended vector stays appended.
  have up : ∀ {m : Nat} {a : node} {s : slot} {v : pvector}, AppendedIn (r.at' m) a s v →
      ∀ m', m ≤ m' → AppendedIn (r.at' m') a s v := fun h =>
    r.mono (P := fun st => AppendedIn st _ _ _)
      (fun n hn => Cadence.appended.mono (r.steps n) _ _ _ hn) h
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
  · -- same-slot agreement, at the later of the two indices
    intro s v v' hv hv'
    exact hla i j s v v' ⟨hi, hj, up ((hLi.2 s v).mp hv) _ (le_max_left _ _),
      up ((hLj.2 s v').mp hv') _ (le_max_right _ _)⟩
  · -- downward closure into j's log, at j's index
    intro s _ s' v' _ hv' hr
    obtain ⟨u, hu⟩ := hgl₂ j s' s v' ⟨hj, (hLj.2 s' v').mp hv', hr⟩
    exact ⟨u, (hLj.2 s u).mpr hu⟩
  · -- downward closure into i's log, at i's index
    intro s _ s' v' _ hv' hr
    obtain ⟨u, hu⟩ := hgl₁ i s' s v' ⟨hi, (hLi.2 s' v').mp hv', hr⟩
    exact ⟨u, (hLi.2 s u).mpr hu⟩

/-- **Block safety across two times**: in one run, the blocks of a correct
validator at one index and the blocks of another correct validator at any
other index agree position by position. -/
theorem run_positional_block_safety
    {th : Cadence.Theory slot node pvector proposal ostate scstate time}
    (r : LRun (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time) th)
    {m₁ m₂ : Nat} {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × pvector)} (hLi : IsLog (r.at' m₁) i Li) (hLj : IsLog (r.at' m₂) j Lj) :
    ∀ k (h₁ : k < (blocks sc Li).length) (h₂ : k < (blocks sc Lj).length),
      (blocks sc Li)[k]'h₁ = (blocks sc Lj)[k]'h₂ := by
  unfold blocks
  exact filter_positional _ (run_positional_log_safety r hi hj hLi hLj)

/-- **A block has one number, across two times**: in one run, if slot `s` is
block `k` of a correct validator at one index and block `k'` of another
correct validator at any other index, then `k = k'` and the two hold the same
vector. `block_number_agree` is the same at one state. -/
theorem run_block_number_agree
    {th : Cadence.Theory slot node pvector proposal ostate scstate time}
    (r : LRun (Cadence.relationalTransitionSystem slot node pvector proposal ostate scstate time) th)
    {m₁ m₂ : Nat} {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × pvector)} (hLi : IsLog (r.at' m₁) i Li) (hLj : IsLog (r.at' m₂) j Lj)
    {k k' : Nat} {s : slot} {v v' : pvector}
    (hk : (blocks sc Li)[k]? = some (s, v)) (hk' : (blocks sc Lj)[k']? = some (s, v')) :
    k = k' ∧ v = v' :=
  index_agree_of_positional (r := fun a b : slot => TotalOrder.le a b ∧ a ≠ b)
    (fun _ h => h.2 rfl) (blocks_pairwise hLi) (blocks_pairwise hLj)
    (run_positional_block_safety r hi hj hLi hLj) hk hk'

end Glue

/-! ## Block safety, for the composed system -/

section System

variable {slot time node nodeset merkle_root view Phase PathChoice : Type}
  [Inhabited slot] [Inhabited time] [Inhabited node]
  [Inhabited nodeset] [Inhabited merkle_root] [Inhabited view] [Inhabited Phase] [Inhabited PathChoice]
  [TotalOrder slot] [TotalOrder time]
  [TotalOrderWithMinimum view]
  [fm : FaultModel node]
  [nset : ByzNodeSet node nodeset]
  [cnt : Cadence.ByzNodeSetCounting node nodeset nset]
  [Phase_Enum : Chorus.Phase_EnumClass Phase]
  [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]

/-- Bringing a contract instance to another fault pattern leaves `includes`
unchanged. -/
theorem SlotConsensusSafety.castByz_includes {slot validator proposal pvector state : Type}
    {byz byz' : validator → Prop} (h : byz = byz')
    (S : SlotConsensusSafety slot validator proposal pvector state byz) :
    (SlotConsensusSafety.castByz h S).includes = S.includes := by
  subst h; rfl

omit [TotalOrder slot] in
/-- **At Chorus's instance a block is a vector with an entry that is not
`⊥`**: some proposer's certified entry is a root. -/
theorem chorusInstance_isBlock_iff
    (thS : Chorus.Theory slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)
    (thM : Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view)
    (hbyz : ∀ i, (nset.is_byz i = true) ↔ fm.byz i) (v : slot × (node → Option merkle_root)) :
    IsBlock (chorusInstance thS thM hbyz) v ↔ ∃ j, v.2 j ≠ none := by
  unfold IsBlock chorusInstance
  rw [SlotConsensusSafety.castByz_includes]
  constructor
  · rintro ⟨j, P, h⟩
    refine ⟨j, ?_⟩
    change v.2 j = some P at h
    rw [h]
    exact Option.some_ne_none P
  · rintro ⟨j, h⟩
    obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.mp h
    exact ⟨j, P, hP⟩

/-- **Block safety for the composed system, positional**: in every reachable
state of the glue running the gate and Chorus — Chorus running the `Mvba`
model as its MVBA — two correct validators never hold different blocks
under the same number. The hypotheses are those of
`system_positional_log_safety`. -/
theorem system_positional_block_safety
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
    ∀ k (h₁ : k < (blocks (chorusInstance thS thM hbyz) Li).length)
      (h₂ : k < (blocks (chorusInstance thS thM hbyz) Lj).length),
      (blocks (chorusInstance thS thM hbyz) Li)[k]'h₁ = (blocks (chorusInstance thS thM hbyz) Lj)[k]'h₂ := by
  letI := FixedSchedule.orchestratorSafety (fm := fm) thG
  letI := chorusInstance thS thM hbyz
  exact Cadence.positional_block_safety hreach hi hj hLi hLj

/-- **MCP Safety across two times, for the composed system** (Definition 1
(`def:safety`)): in one run of the glue running the gate and Chorus, the log
of a correct validator at one index and the log of another correct
validator at any other index agree position by position. This is the
definition's own statement, which compares logs at two times;
`system_positional_log_safety` compares two logs at one state. -/
theorem system_run_positional_log_safety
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
    (r : LRun (systemRTS thG thS thM hbyz) th)
    {m₁ m₂ : Nat} {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × (slot × (node → Option merkle_root)))}
    (hLi : Cadence.IsLog (r.at' m₁) i Li) (hLj : Cadence.IsLog (r.at' m₂) j Lj) :
    ∀ k (h₁ : k < Li.length) (h₂ : k < Lj.length), Li[k]'h₁ = Lj[k]'h₂ := by
  letI := FixedSchedule.orchestratorSafety (fm := fm) thG
  letI := chorusInstance thS thM hbyz
  exact Cadence.run_positional_log_safety r hi hj hLi hLj

/-- **Block safety across two times, for the composed system**: in one run
of the glue running the gate and Chorus, the blocks of a correct validator
at one index and the blocks of another correct validator at any other index
agree position by position. -/
theorem system_run_positional_block_safety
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
    (r : LRun (systemRTS thG thS thM hbyz) th)
    {m₁ m₂ : Nat} {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × (slot × (node → Option merkle_root)))}
    (hLi : Cadence.IsLog (r.at' m₁) i Li) (hLj : Cadence.IsLog (r.at' m₂) j Lj) :
    ∀ k (h₁ : k < (blocks (chorusInstance thS thM hbyz) Li).length)
      (h₂ : k < (blocks (chorusInstance thS thM hbyz) Lj).length),
      (blocks (chorusInstance thS thM hbyz) Li)[k]'h₁ = (blocks (chorusInstance thS thM hbyz) Lj)[k]'h₂ := by
  letI := FixedSchedule.orchestratorSafety (fm := fm) thG
  letI := chorusInstance thS thM hbyz
  exact Cadence.run_positional_block_safety r hi hj hLi hLj

/-- **A block has one number across two times, for the composed system**: in
one run of the glue running the gate and Chorus, if slot `s` is block `k` of
a correct validator at one index and block `k'` of another correct validator
at any other index, then `k = k'` and the two hold the same vector. The
hypotheses are those of `system_run_positional_block_safety`. -/
theorem system_run_block_number_agree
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
    (r : LRun (systemRTS thG thS thM hbyz) th)
    {m₁ m₂ : Nat} {i j : node} (hi : ¬ fm.byz i) (hj : ¬ fm.byz j)
    {Li Lj : List (slot × (slot × (node → Option merkle_root)))}
    (hLi : Cadence.IsLog (r.at' m₁) i Li) (hLj : Cadence.IsLog (r.at' m₂) j Lj)
    {k k' : Nat} {s : slot} {v v' : slot × (node → Option merkle_root)}
    (hk : (blocks (chorusInstance thS thM hbyz) Li)[k]? = some (s, v))
    (hk' : (blocks (chorusInstance thS thM hbyz) Lj)[k']? = some (s, v')) :
    k = k' ∧ v = v' := by
  letI := FixedSchedule.orchestratorSafety (fm := fm) thG
  letI := chorusInstance thS thM hbyz
  exact Cadence.run_block_number_agree r hi hj hLi hLj hk hk'

end System

end Cadence

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'Cadence.positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.positional_block_safety

/--
info: 'Cadence.block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.block_number_agree

/--
info: 'Cadence.run_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.run_positional_log_safety

/--
info: 'Cadence.run_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.run_positional_block_safety

/--
info: 'Cadence.run_block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.run_block_number_agree

/--
info: 'Cadence.chorusInstance_isBlock_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.chorusInstance_isBlock_iff

/--
info: 'Cadence.system_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_positional_block_safety

/--
info: 'Cadence.system_run_positional_log_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_run_positional_log_safety

/--
info: 'Cadence.system_run_positional_block_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_run_positional_block_safety

/--
info: 'Cadence.system_run_block_number_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.system_run_block_number_agree
