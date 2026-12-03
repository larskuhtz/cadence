import Mathlib.Order.MinMax

/-! # Batching — range messages, and the batching lemma

[FixedSchedule.md](../docs/FixedSchedule.md) §2.6 and §5, stage X5. On a
fixed schedule a validator sends the decline votes, and the all-`⊥` fast
commit votes, of consecutive slots under one signature: `RangeVote(a, b)`
stands for the decline votes of the slots `a ≤ s < b`, and a receiver treats
it as those per-slot messages. The models have the per-slot messages only;
that a range enters the network abstraction as the per-slot messages it
stands for is a paragraph of its soundness argument
([ChorusDesign.md](../docs/ChorusDesign.md) §3.2). This file is that
paragraph's support, for one message type of one sender and one receiver:

* **the encoding** (`Encodes`): every wire message, a single slot's or a
  range, stands only for per-slot messages the model has already sent
  (`sound`), and every per-slot message goes on the wire, alone or inside a
  range, when the model sends it (`prompt`);
* **the receiver's view** (`Holds`): it holds a slot's per-slot message once
  some wire message covering the slot has reached it, so a message two
  ranges carry is held once;
* **the network** (`Network`): the receiver holds only what was sent
  (`causal`), and a message sent at `t` arrives by `max(t, GST) + Δ`
  (`timely`).

**The batching lemma** (`batching`): under these, a receiver holds a
per-slot message no earlier than the model sends it and within `Δ` of the
later of that time and GST, which are the bounds of a network that carries
every per-slot message alone. The rule of §2.6, which extends the range as
deadlines pass and may repeat slots, is such an encoding
(`encodes_of_extending`). `premises_satisfiable` is one model of the
premises.

The lemma is stated for any per-slot message, so it covers the decline
votes and the all-`⊥` fast commit votes alike; its instance at the declines
of a composed run is `Composed.decline_votes_delivered`
([Composed/Batching.lean](Composed/Batching.lean)), and the commit votes,
sent by a step internal to each slot's Chorus, are covered by this lemma
alone. Slots are numbered from `0` by `ℕ`, as in the composed system. -/

namespace Cadence.Batching

/-- A range of slots `[lo, hi)`: `RangeVote(a, b)` covers the slots
`a ≤ s < b` ([FixedSchedule.md](../docs/FixedSchedule.md) §2.6). -/
structure SlotRange where
  /-- The first slot covered. -/
  lo : ℕ
  /-- The first slot past the range. -/
  hi : ℕ

/-- Slot `s` lies in the range. -/
def SlotRange.covers (R : SlotRange) (s : ℕ) : Prop := R.lo ≤ s ∧ s < R.hi

/-- A message on the wire, for one message type of one sender: one slot's
message, or a range of them. -/
inductive Wire where
  /-- The per-slot message of slot `s`. -/
  | slot (s : ℕ)
  /-- A range message, standing for the per-slot messages of the slots it covers. -/
  | range (R : SlotRange)

/-- The slots a wire message stands for. -/
def Wire.covers : Wire → ℕ → Prop
  | .slot s', s => s' = s
  | .range R, s => R.covers s

variable {time : Type} [LinearOrder time] [Add time]

/-- **The encoding conditions.** `due s t`: the model sends the sender's
per-slot message of slot `s` at `t`. `sent w t`: the sender puts `w` on the
wire at `t`. -/
structure Encodes (due : ℕ → time → Prop) (sent : Wire → time → Prop) : Prop where
  /-- A wire message stands only for per-slot messages the model has already
  sent: what safety needs. -/
  sound : ∀ w t s, sent w t → w.covers s → ∃ t', t' ≤ t ∧ due s t'
  /-- Each per-slot message goes on the wire, alone or inside a range, at the
  time the model sends it. -/
  prompt : ∀ s t, due s t → ∃ w, sent w t ∧ w.covers s

/-- **The receiver's view**: it holds slot `s`'s per-slot message by `t` when
some wire message covering `s` has reached it by `t`. A proposition, so a
message two ranges carry is held once. -/
def Holds (delivered : Wire → time → Prop) (s : ℕ) (t : time) : Prop :=
  ∃ w t', t' ≤ t ∧ delivered w t' ∧ w.covers s

/-- **The network between one sender and one receiver**, with global
stabilisation time `gst` and delivery bound `Δ`. -/
structure Network (gst Δ : time) (sent delivered : Wire → time → Prop) : Prop where
  /-- The receiver holds a wire message only after it was sent: signatures
  are unforgeable, and the range types are signed objects of their own. -/
  causal : ∀ w t, delivered w t → ∃ t', t' ≤ t ∧ sent w t'
  /-- A message sent at `t` arrives by `max(t, GST) + Δ`, the partial
  synchrony of the paper. -/
  timely : ∀ w t, sent w t → ∃ t', t' ≤ max t gst + Δ ∧ delivered w t'

/-- **The batching lemma.** Under an encoding and a network as above, a
receiver holds a per-slot message no earlier than the model sends it, and
within `Δ` of the later of that time and GST: the bounds of a network that
carries every per-slot message alone. -/
theorem batching {due : ℕ → time → Prop} {sent delivered : Wire → time → Prop} {gst Δ : time}
    (henc : Encodes due sent) (hnet : Network gst Δ sent delivered) :
    (∀ s t, Holds delivered s t → ∃ t', t' ≤ t ∧ due s t') ∧
    (∀ s t, due s t → ∃ t', t' ≤ max t gst + Δ ∧ Holds delivered s t') := by
  refine ⟨fun s t ⟨w, t₁, h₁, hd, hc⟩ => ?_, fun s t hdue => ?_⟩
  · obtain ⟨t₂, h₂, hs⟩ := hnet.causal w t₁ hd
    obtain ⟨t₃, h₃, hdue⟩ := henc.sound w t₂ s hs hc
    exact ⟨t₃, le_trans h₃ (le_trans h₂ h₁), hdue⟩
  · obtain ⟨w, hs, hc⟩ := henc.prompt s t hdue
    obtain ⟨t', ht', hd⟩ := hnet.timely w t hs
    exact ⟨t', ht', w, t', le_rfl, hd, hc⟩

/-- **The extension rule of §2.6**: every wire message is a range
`[a, s + 1)` whose slots the model has all sent by then, and when slot `s`
becomes due a range ending at `s` goes out. Successive ranges may repeat
slots. -/
def Extending (due : ℕ → time → Prop) (sent : Wire → time → Prop) : Prop :=
  (∀ w t, sent w t → ∃ a s, w = .range ⟨a, s + 1⟩ ∧
      ∀ s', a ≤ s' → s' ≤ s → ∃ t', t' ≤ t ∧ due s' t') ∧
  (∀ s t, due s t → ∃ a, a ≤ s ∧ sent (.range ⟨a, s + 1⟩) t)

omit [Add time] in
/-- The extension rule is an encoding. -/
theorem encodes_of_extending {due : ℕ → time → Prop} {sent : Wire → time → Prop}
    (h : Extending due sent) : Encodes due sent where
  sound w t s hs hc := by
    obtain ⟨a, s₀, rfl, hall⟩ := h.1 w t hs
    exact hall s hc.1 (Nat.lt_succ_iff.1 hc.2)
  prompt s t hdue := by
    obtain ⟨a, ha, hs⟩ := h.2 s t hdue
    exact ⟨_, hs, ha, Nat.lt_succ_self s⟩

/-- **The premises are jointly satisfiable**: with time `ℕ`, every slot due
at its own number, every sender's range starting at slot `0` and every wire
message delivered when sent, the extension rule and the network hold
together. -/
theorem premises_satisfiable :
    ∃ (due : ℕ → ℕ → Prop) (sent delivered : Wire → ℕ → Prop),
      (∀ s, due s s) ∧ Extending due sent ∧ Network 0 0 sent delivered := by
  refine ⟨fun s t => t = s, fun w t => w = .range ⟨0, t + 1⟩, fun w t => w = .range ⟨0, t + 1⟩,
    fun _ => rfl, ⟨fun w t hw => ⟨0, t, hw, fun s' _ hs' => ⟨s', hs', rfl⟩⟩,
      fun s t hdue => ⟨0, Nat.zero_le s, by rw [hdue]⟩⟩,
    ⟨fun w t hd => ⟨t, le_rfl, hd⟩, fun w t hs => ⟨t, by simp, hs⟩⟩⟩

end Cadence.Batching

/-! ## The pinned trust base

`propext` alone, a part of the standard Lean trio; no `sorryAx`. -/

/--
info: 'Cadence.Batching.batching' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cadence.Batching.batching

/--
info: 'Cadence.Batching.encodes_of_extending' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cadence.Batching.encodes_of_extending

/--
info: 'Cadence.Batching.premises_satisfiable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cadence.Batching.premises_satisfiable
