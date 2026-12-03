import Cadence.Composed.Censorship
import Cadence.Blocks

/-! # Composed.Blocks — censorship resistance at the level of blocks

[FixedSchedule.md](../../docs/FixedSchedule.md) §2.7 and §3, stage X5. The
ledger sees blocks only ([Blocks.lean](../Blocks.lean)), so the form of
censorship resistance it is owed is a statement about blocks: from
`GST + Λ`, every slot with a correct proposer is a block in every correct
validator's log by `T_s + Λ` (`block_censorship`). It is
`Composed.censorship` read through `IsBlock`: the vector a correct validator
appends for the slot includes the correct proposer's proposal, so it is a
block. The premises are `CensorshipClaim`'s, which
`Composed.Witness.censorship_premises_satisfiable` shows jointly
satisfiable.

There is no block-level Liveness: a slot every correct validator declines
finalizes the empty vector, which by design is not a block. Liveness
(`Composed.liveness`) gives every slot a vector in every correct log, and
the blocks are the slots among them whose vector is not empty. -/

namespace Composed

open Cadence
open scoped Cadence.Timed

attribute [local instance] FixedSchedule.natSlotOrder

section Blocks

open Classical ByzNodeSet

variable {merkle_root view Phase PathChoice : Type}
  [Inhabited merkle_root] [Inhabited view] [Inhabited Phase] [Inhabited PathChoice]
  [vord : TotalOrderWithMinimum view]
  [Phase_Enum : Chorus.Phase_EnumClass Phase] [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]
  (n f : Nat) (hf : n = 3 * f + 1)
  (is_byz : Fin n → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)
  [node_inhabited : Inhabited (Fin n)]
  {time : Type} [LinearOrder time] [Inhabited time] [AddCommMonoid time]
  [IsOrderedCancelAddMonoid time] [Archimedean time]
  {vfin : ViewOrderEnum view vord}
  {thO : FixedSchedule.Theory ℕ time (Fin n)}
  {is_proposer : Fin n → Bool} {well_encoded : merkle_root → Bool}
  {mvba_init_state : Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view)}
  {mvalid : MetaBlock (Fin n) merkle_root → Bool} {mleader : view → Fin n → Bool}

/-- The Chorus configuration at the system's instantiation. -/
local notation "thC" => Cadence.chorusTheory (slot := ℕ) (Phase := Phase) (PathChoice := PathChoice)
  is_proposer well_encoded mvba_init_state
/-- The MVBA configuration at the system's instantiation. -/
local notation "thMC" => Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader
local notation "SCI" => SC n f hf is_byz hbyz thC thMC

variable (sch : GateSchedule view time vfin)
  (hrot : Mvba.LeaderRotation (nset := byzNodeSetFin n f hf is_byz hbyz) vfin sch.mvba.k
    (Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader))

/-- **At the composed system's instance a block is a vector with an entry
that is not `⊥`**: some proposer's certified entry is a root. -/
theorem isBlock_iff (v : ℕ × (Fin n → Option merkle_root)) :
    Cadence.IsBlock (SCI) v ↔ ∃ j, v.2 j ≠ none := by
  constructor
  · rintro ⟨j, P, h⟩
    refine ⟨j, ?_⟩
    change v.2 j = some P at h
    rw [h]
    exact Option.some_ne_none P
  · rintro ⟨j, h⟩
    obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.mp h
    exact ⟨j, P, hP⟩

include hrot in
/-- **Censorship resistance at the level of blocks** (Definition 3
(`def:censorship-resistance`), [FixedSchedule.md](../../docs/FixedSchedule.md)
§2.7, §3 with `c = Λ`): under the premises of `CensorshipClaim`, every slot
whose starting time is at least `GST + Λ` and which has a correct proposer
is a block in every correct validator's log by `T_s + Λ`. The vector
`Composed.censorship` puts in the log includes the correct proposer's
proposal, so it is a block. -/
theorem block_censorship
    (hB : FixedSchedule.GateWidth sch.B thO) (hstart : FixedSchedule.StartTimes sch.start₀ sch.τ thO)
    (hgen : FixedSchedule.GenesisBeforeStart thO) (hparam : ParamAssumption sch)
    (hwe : ∃ m, well_encoded m = true)
    {o : OrchSt time n} {sci : ℕ → SlotSt merkle_root view Phase PathChoice n}
    (r : TSysRun n f hf is_byz hbyz thO thC thMC ⟨fun j _ => is_proposer j, o, sci⟩)
    (hs : SysSync n f hf is_byz hbyz sch r) (hincl : SlotInclusive n f hf is_byz hbyz sch r)
    {s : ℕ} (hs' : r.gst + sch.Λ ≤ thO.start_time s)
    (hJ : ∃ j, ¬ (fmF n f hf is_byz hbyz).byz j ∧ is_proposer j = true)
    {i : Fin n} (hi : ¬ (fmF n f hf is_byz hbyz).byz i) :
    ∃ m v, r.clk m ≤ max r.gst (sch.D s) + sch.Λ ∧ (r.at' m).appended i s v = true ∧
      (SCI).slot_of v = s ∧ Cadence.IsBlock (SCI) v := by
  obtain ⟨j, hj, hJj⟩ := hJ
  obtain ⟨P, -, hall⟩ := censorship n f hf is_byz hbyz sch ⟨j, hJj⟩ hrot hB hstart hgen hparam hwe
    o sci r hs hincl s hs' j hj hJj
  obtain ⟨m, v, hc, ha, hsl, hinc⟩ := hall i hi
  exact ⟨m, v, hc, ha, hsl, j, P, hinc⟩

end Blocks

end Composed

/-! ## The pinned trust base

The standard Lean trio and nothing else: no `sorryAx`. -/

/--
info: 'Composed.isBlock_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.isBlock_iff

/--
info: 'Composed.block_censorship' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Composed.block_censorship
