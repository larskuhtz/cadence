import Cadence.Chorus.Termination

/-! # Chorus/EmptyTermination — a slot that every correct validator declines is finalized empty

[FixedSchedule.md](../../docs/FixedSchedule.md) §2.2, "Empty termination":
*if every correct validator declines and none participates, every correct
validator finalizes the empty vector.* The paper's Module 1
(`mod:slotconsensus`) has no `decline()` and no such property; it is the
counterpart of Termination (Lemma 11 (`lemma:chorus-termination`)) for a slot
that no correct validator opens. This file states the claim, with its
premises as named definitions, and proves it. It is untimed, as
[Termination.lean](Termination.lean) is; [FixedSchedule.md](../../docs/FixedSchedule.md)
§4.3, Case B, argues the bound.

## The result

**`Chorus.empty_termination`** — `EmptyTerminationClaim`, proven at every
`n = 3f + 1` with at most `f` Byzantine validators, at every configuration of
Chorus and of the MVBA: every run satisfying `FJustice`, `AllDecline`,
`NoneParticipates` and `NoAbandonBeforeFinalizing` satisfies
`FinalizesEmpty`. Every correct validator finalizes, and the vector it
finalizes has `⊥` for every proposer.

**`Chorus.empty_termination_sharp`** — the same conclusion under a weaker
premise on participation, `NoParticipationBeforeFinalizing` in place of
`NoneParticipates`: a correct validator may participate once it has
finalized. Within Cadence on a fixed schedule the glue participates in a
slot that was finalized while declined, at the step that opens it
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.5); such a run meets the
weaker premise, and not `NoneParticipates`. `Chorus.empty_termination` is
its corollary.

## The premises it takes, and the ones it does not

* `FJustice` ([Liveness.lean](Liveness.lean)), the fairness premise of
  `Chorus.termination`, of which the proof uses the per-label clause for six
  labels: `aggregate_fastqc_neg`, `commit_sign_neg`, `cast_fast_commit`,
  `broadcast_commitqc_neg`, `commit_assign_neg_fast` and `finalize_commit`.
  It uses none of the three families (the MVBA proposal, the handoff, the
  availability report) and none of the phase markers.
* `AllDecline` and `NoneParticipates`, the caller's two premises that take
  the place of `AllParticipate`.
* `NoAbandonBeforeFinalizing` ([Liveness.lean](Liveness.lean)), the caller
  premise `Chorus.termination` has. Without it the claim is false, for the
  reason it is false there: every step of an empty outcome requires that
  the validator has not abandoned.

Of `Chorus.termination`'s premises the proof needs neither `MvbaAdmissible`
nor `ValidBridge`, and no premise on the view order: the MVBA takes no step
that matters, since nobody proposes to it. It needs no premise about the
phase: a correct validator declines only after the deadline, so the votes
exist whenever the premise `AllDecline` is met. It needs nothing of the
Byzantine validators: their votes and commit votes are not counted, and no
step they take closes a step of the chain. And it is stated at every
configuration, where `Chorus.termination` fixes the system's.

## The chain

A correct validator that has finalized did so while it was not
participating (`first_committed_not_participating`: the step that finalizes
does not change `participating`, and it had not participated before). So it
suffices that every correct validator finalizes at all, and the proof of
that splits on an early finalization, as `Chorus.termination` does.

* **No correct validator ever finalizes** (`eventually_neg_certs`). Then none
  participates and none abandons, so from the index at which all have
  declined every correct validator takes part (`Gated`). Each one's vote is on the network and is
  `⊥` for every proposer (`[declined_vote_neg]`). So each correct validator
  forms the `⊥` FastQC of every proposer from the correct supermajority's
  votes (`aggregate_fastqc_neg`), signs the `⊥` entry of its fast commit vote
  (`commit_sign_neg`) and casts the vote (`cast_fast_commit`); a correct
  collector then forms the `⊥` entry of the commit certificate from the
  correct supermajority's commit votes and broadcasts it
  (`broadcast_commitqc_neg`).
* **Some correct validator has finalized.** At its first finalization it
  was not participating, so every entry it committed is `⊥`
  (`[committed_pos_participating]`), and it re-broadcast the commit
  certificate of each (`[committed_neg_fast_cert]`).

In both cases every proposer's `⊥` entry has a fast commit certificate from
a correct sender. Every correct validator that has not finalized adopts it
(`commit_assign_neg_fast`) and finalizes (`finalize_commit`):
`eventually_committed_of_neg_certs`. What it finalized is the empty vector,
since it committed no positive entry.

## What it uses from the sweep

Seven invariants of the model, each read at a reachable state: the three
above, `[local_committed_complete]`, and the three that keep the steps of an
empty outcome open to a validator that has not participated — it is not on
the fallback path (`[path_fallback_participating]`), it has signed no
positive entry of a commit vote (`[commit_pos_sig_participating]`) and
broadcast no positive entry of a commit certificate
(`[commitqc_pos_participating]`). The fired-once records are read at run
level, from the first-flip facts of [Termination.lean](Termination.lean)
(`commit_entry_sigs`, `commit_cast_sigs`, `commitqc_sent_msg`). -/

namespace Chorus

open Cadence

/-! ## The claim, stated -/

section Claim

open Classical

variable {slot node nodeset merkle_root view Phase PathChoice : Type}
  [Inhabited slot] [Inhabited node] [Inhabited nodeset] [Inhabited merkle_root] [Inhabited view]
  [Inhabited Phase] [Inhabited PathChoice]
  [nset : ByzNodeSet node nodeset] [vord : TotalOrderWithMinimum view]
  -- The quorum counting facts Chorus consumes (its `cnt` class constraint).
  [cnt : Cadence.ByzNodeSetCounting node nodeset nset]
  [Phase_Enum : Chorus.Phase_EnumClass Phase] [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]
  {thS : Chorus.Theory slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice}
  {thM : Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view}

/-- **The caller's premise that every correct validator declines** — each
invokes `decline()` at some point ([Premises.md](../../docs/Premises.md)
§6.6).

Within Cadence on a fixed schedule, a validator that has not opened a slot
declines it at the slot's deadline
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.5). This is the first
antecedent of `SlotConsensusTemporal.empty_termination`. -/
def AllDecline (r : ChorusRun thS thM) : Prop :=
  ∀ i, ¬ nset.is_byz i = true → ∃ n, (r.at' n).declined i = true

/-- **The caller's premise that no correct validator participates** — none
invokes `participate()`, at any point of the run
([Premises.md](../../docs/Premises.md) §6.6).

It is the case of a slot that no correct validator opens. This is the second
antecedent of `SlotConsensusTemporal.empty_termination`. With one correct
validator that participates the claim does not hold as stated: that validator
may vote for a proposal, and the outcome may have a positive entry or need
the paper's Termination, whose premise is that every correct validator
participates. -/
def NoneParticipates (r : ChorusRun thS thM) : Prop :=
  ∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ (r.at' n).participating i = true

/-- **No correct validator participates before it has finalized** — the
weaker form of `NoneParticipates` that `Chorus.empty_termination_sharp`
takes: `participate()` may be invoked on an instance that has finalized.

Within Cadence on a fixed schedule the glue does that: when its gate opens
a slot that was finalized while declined, the instance is participated in,
the slot completed and the instance abandoned
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.5). -/
def NoParticipationBeforeFinalizing (r : ChorusRun thS thM) : Prop :=
  ∀ i, ¬ nset.is_byz i = true → ∀ n,
    (r.at' n).participating i = true → (r.at' n).local_committed i = true

/-- **Every correct validator finalizes the empty vector**: it finalizes
(`local_committed`), every proposer's entry of what it finalized is `⊥`
(`local_committed_neg`), and no entry is positive (`local_committed_pos`). -/
def FinalizesEmpty (r : ChorusRun thS thM) : Prop :=
  ∀ i, ¬ nset.is_byz i = true → ∃ n, (r.at' n).local_committed i = true ∧
    (∀ j, thS.is_proposer j = true → (r.at' n).local_committed_neg i j = true) ∧
    ∀ j m, ¬ (r.at' n).local_committed_pos i j m = true

/-- **Empty termination, stated**
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.2): if every correct
validator declines and none participates, every correct validator finalizes
the empty vector. The four premises are named definitions: the fairness
premise of `TerminationClaim`, the two caller premises above, and the caller
premise C1 that `TerminationClaim` has. The proof is `Chorus.empty_termination`. -/
def EmptyTerminationClaim
    (thS : Chorus.Theory slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice)
    (thM : Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view) : Prop :=
  ∀ r : ChorusRun thS thM, FJustice r → AllDecline r → NoneParticipates r →
    NoAbandonBeforeFinalizing r → FinalizesEmpty r

end Claim

/-! ## The chain, over any labelled Chorus run

Generic in the quorum instance and the MVBA, like the run-level chains of
[Termination.lean](Termination.lean), with the finiteness they consume made
explicit: a complete list of validators and a correct supermajority. The
fairness hypothesis is `FJustice`'s per-label clause (`PerLabel`). -/

section RunFacts

open Classical

variable {slot node nodeset merkle_root mstate mvalue mentries mmsg Phase PathChoice : Type}
  [Inhabited slot] [Inhabited node] [Inhabited nodeset] [Inhabited merkle_root]
  [Inhabited mstate] [Inhabited mvalue] [Inhabited mentries] [Inhabited mmsg]
  [Inhabited Phase] [Inhabited PathChoice]
  {nset : ByzNodeSet node nodeset}
  {cnt : Cadence.ByzNodeSetCounting node nodeset nset}
  {mvba : MVBASafety node mvalue mentries mmsg mstate nodeset nset (fun i => nset.is_byz i = true)}
  [Phase_Enum : Chorus.Phase_EnumClass Phase] [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]
  {th : Chorus.Theory slot node nodeset merkle_root mstate mvalue mentries mmsg Phase PathChoice}

/-- The generic Chorus transition system (any quorum instance, any MVBA). -/
local notation "RTS" => Chorus.relationalTransitionSystem slot node nodeset merkle_root
  mstate mvalue mentries mmsg Phase PathChoice

/-- A labelled run of Chorus at any MVBA instance. -/
local notation "CRun" => LRun RTS

/-- **The empty commit route.** From an index at which every proposer's `⊥`
entry has a fast commit certificate from a correct sender, a correct
validator that has declined, never participates and has abandoned only once
it has finalized eventually has `local_committed`. Adopting the certificate
is owed (its sender is correct) and enabled for a validator that takes part
(`Gated`) and has assigned nothing for the proposer: it has committed no
positive entry, since it has not participated
(`[committed_pos_participating]`). Then `finalize_commit` fires. Nothing is
assumed about the other validators. -/
theorem eventually_committed_of_neg_certs (r : CRun th) (hfj : PerLabel r)
    (nodes : List node) (hnodes : ∀ a, a ∈ nodes) {N : Nat}
    (hA : ∀ j, th.is_proposer j = true →
      ∃ c, ¬ nset.is_byz c = true ∧ (r.at' N).msg_commitqc_neg c j = true)
    {i : node} (hi : ¬ nset.is_byz i = true)
    (hdecl : ∃ D, (r.at' D).declined i = true)
    (hnp : ∀ n, ¬ (r.at' n).participating i = true)
    (hab : ∀ n, (r.at' n).abandoned i = true → (r.at' n).local_committed i = true) :
    ∃ n, (r.at' n).local_committed i = true := by
  by_contra hcon
  have hnc : ∀ n, ¬ (r.at' n).local_committed i = true := fun n hn => hcon ⟨n, hn⟩
  -- `i` never finalizes, so it never abandons: from its decline on it takes part.
  obtain ⟨D, hD⟩ := hdecl
  have hg : ∀ n, D ≤ n → Gated (r.at' n) i := fun n hn =>
    ⟨Or.inr (r.mono (P := fun st => st.declined i = true)
        (fun k hk => Chorus.declined.mono (r.steps k) i hk) hD n hn),
     fun h => hnc n (hab n h)⟩
  have hnpos : ∀ n j m, ¬ (r.at' n).local_committed_pos i j m = true := fun n j m h =>
    hnp n (Chorus.reachable_committed_pos_participating (r.reachable n) i j m ⟨hi, h⟩)
  -- The `⊥` entry of each proposer is assigned by `i`.
  have hassign : ∀ j, th.is_proposer j = true →
      ∃ n, N ≤ n ∧ (r.at' n).local_committed_neg i j = true := by
    intro j hj
    obtain ⟨c, hc, hq⟩ := hA j hj
    have hq' := r.mono (P := fun st => st.msg_commitqc_neg c j = true)
      (fun k h => Chorus.msg_commitqc_neg.mono (r.steps k) c j h) hq
    obtain ⟨n, hn, h⟩ := eventually_of_weaklyFairWhen
      (hfj (.commit_assign_neg_fast i j c) ⟨fun h => h, fun h => h, fun h => h⟩ (fun h => h))
      (P := fun st => st.local_committed_neg i j = true) (N := max N D)
      (fun _ _ => hc)
      (fun _ _ h => (commit_assign_neg_fast_effect h).1)
      (fun n hn hnot => enabled_commit_assign_neg_fast hi (hg n (by omega)) (hnc n) hj
        (hq' n (by omega)) (hnpos n j) hnot)
    exact ⟨n, by omega, h⟩
  -- Every proposer assigned at one index and ever after, so `finalize_commit` fires.
  obtain ⟨N2, -, hall2⟩ := r.eventually_forall
    (fun j st => th.is_proposer j = true → st.local_committed_neg i j = true)
    (fun j n h hj => Chorus.local_committed_neg.mono (r.steps n) i j (h hj)) N nodes
    (fun j _ => by
      by_cases hj : th.is_proposer j = true
      · obtain ⟨n, hn, h⟩ := hassign j hj
        exact ⟨n, hn, fun _ => h⟩
      · exact ⟨N, Nat.le_refl _, fun h => absurd h hj⟩)
  have hall2' : ∀ n, N2 ≤ n → ∀ j, th.is_proposer j = true →
      (r.at' n).local_committed_neg i j = true := fun n hn j hj =>
    r.mono (P := fun st => st.local_committed_neg i j = true)
      (fun k hk => Chorus.local_committed_neg.mono (r.steps k) i j hk) (hall2 j (hnodes j) hj) n hn
  obtain ⟨n, -, hfire⟩ := (hfj (.finalize_commit i) ⟨fun h => h, fun h => h, fun h => h⟩
      (fun h => h)).of_forall (fun _ => trivial) (max N2 D)
    (fun n hn => enabled_finalize_commit hi (hg n (by omega)) (hnc n)
      (fun J hJ => Or.inr (hall2' n (by omega) J hJ)))
  exact hnc (n + 1) (finalize_commit_effect (hfire ▸ r.steps n))

/-- **The `⊥` commit certificates, while nobody abandons.** If every correct
validator declines, none ever participates and none ever abandons, a correct
collector eventually has broadcast the `⊥` entry of the fast commit
certificate for every proposer. `H` is a supermajority of correct
validators, and `nodes` the complete list that collapses the eventualities.

From the index `D` at which all correct validators have declined, each takes
part (`Gated`) and its vote is `⊥` for every proposer
(`[declined_vote_neg]`). A validator that never participates is not on the
fallback path (`[path_fallback_participating]`) and signs no positive commit
entry (`[commit_pos_sig_participating]`), so for each correct validator and
proposer the three steps stay enabled until they fire: `aggregate_fastqc_neg`
over `H`'s votes, which is owed because `H` is correct; `commit_sign_neg`,
whose fired-once record is unset while the signature is absent
(`commit_entry_sigs`); and, once every proposer is signed, `cast_fast_commit`.
A cast commit vote of such a validator is `⊥` in every entry
(`commit_cast_sigs`), so `H`'s commit votes are a `⊥` certificate for every
proposer, and a member of `H` broadcasts it (`broadcast_commitqc_neg`); its
record is unset while the certificate is absent (`commitqc_sent_msg`,
`[commitqc_pos_participating]`). -/
theorem eventually_neg_certs (r : CRun th) (hfj : PerLabel r)
    (nodes : List node) (hnodes : ∀ a, a ∈ nodes)
    {H : nodeset} (hH : nset.supermajority H)
    (hHh : ∀ a, nset.member a H = true → ¬ nset.is_byz a = true)
    (hdecl : ∀ i, ¬ nset.is_byz i = true → ∃ n, (r.at' n).declined i = true)
    (hnp : ∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ (r.at' n).participating i = true)
    (hnab : ∀ i, ¬ nset.is_byz i = true → ∀ n, ¬ (r.at' n).abandoned i = true) :
    ∃ N c, ¬ nset.is_byz c = true ∧
      ∀ j, th.is_proposer j = true → (r.at' N).msg_commitqc_neg c j = true := by
  -- Every correct validator has declined from one index on, and takes part.
  obtain ⟨D, -, hD⟩ := r.eventually_forall
    (fun i st => ¬ nset.is_byz i = true → st.declined i = true)
    (fun i n h hi => Chorus.declined.mono (r.steps n) i (h hi)) 0 nodes
    (fun i _ => by
      by_cases hi : nset.is_byz i = true
      · exact ⟨0, Nat.le_refl 0, fun h => absurd hi h⟩
      · obtain ⟨n, hn⟩ := hdecl i hi
        exact ⟨n, Nat.zero_le _, fun _ => hn⟩)
  have hdec : ∀ n, D ≤ n → ∀ i, ¬ nset.is_byz i = true → (r.at' n).declined i = true :=
    fun n hn i hi => r.mono (P := fun st => st.declined i = true)
      (fun k hk => Chorus.declined.mono (r.steps k) i hk) (hD i (hnodes i) hi) n hn
  have hg : ∀ n, D ≤ n → ∀ i, ¬ nset.is_byz i = true → Gated (r.at' n) i :=
    fun n hn i hi => ⟨Or.inr (hdec n hn i hi), hnab i hi n⟩
  -- The correct supermajority's votes are `⊥` for every proposer.
  have hvotes : ∀ n, D ≤ n → ∀ j, th.is_proposer j = true → ∀ a, nset.member a H = true →
      (r.at' n).msg_vote_neg_sig a j = true := fun n hn j hj a ha =>
    Chorus.reachable_declined_vote_neg (r.reachable n) a j ⟨hHh a ha, hdec n hn a (hHh a ha), hj⟩
  -- What never participating says about a correct validator's state.
  have hpath : ∀ i, ¬ nset.is_byz i = true → ∀ n,
      ¬ (r.at' n).local_path i = PathChoice_EnumClass.fallback := fun i hi n h =>
    hnp i hi n (Chorus.reachable_path_fallback_participating (r.reachable n) i ⟨hi, h⟩)
  have hnps : ∀ i, ¬ nset.is_byz i = true → ∀ n j m,
      ¬ (r.at' n).msg_commit_pos_sig i j m = true := fun i hi n j m h =>
    hnp i hi n (Chorus.reachable_commit_pos_sig_participating (r.reachable n) i j m ⟨hi, h⟩)
  -- Each correct validator casts its fast commit vote.
  have hcast : ∀ i, ¬ nset.is_byz i = true → ∃ n, (r.at' n).msg_commit_cast i = true := by
    intro i hi
    by_contra hcon
    have hnc : ∀ n, ¬ (r.at' n).msg_commit_cast i = true := fun n h => hcon ⟨n, h⟩
    -- It signs the `⊥` entry of each proposer: the FastQC, then the signature.
    have hsig : ∀ j, th.is_proposer j = true →
        ∃ n, D ≤ n ∧ (r.at' n).msg_commit_neg_sig i j = true := by
      intro j hj
      obtain ⟨F, hF, hfq⟩ := eventually_of_weaklyFairWhen
        (hfj (.aggregate_fastqc_neg i j H) ⟨fun h => h, fun h => h, fun h => h⟩ (fun h => h))
        (P := fun st => st.local_fastqc_neg i j = true) (N := D)
        (fun _ _ => Or.inl hHh)
        (fun _ _ h => aggregate_fastqc_neg_effect h)
        (fun n hn hnot => enabled_aggregate_fastqc_neg hi hH (hvotes n hn j hj) hnot)
      have hfq' := r.mono (P := fun st => st.local_fastqc_neg i j = true)
        (fun k hk => Chorus.local_fastqc_neg.mono (r.steps k) i j hk) hfq
      obtain ⟨n, hn, h⟩ := eventually_of_weaklyFairWhen
        (hfj (.commit_sign_neg i j) ⟨fun h => h, fun h => h, fun h => h⟩ (fun h => h))
        (P := fun st => st.msg_commit_neg_sig i j = true) (N := F)
        (fun _ _ => trivial)
        (fun _ _ h => commit_sign_neg_effect h)
        (fun n hn hnot => enabled_commit_sign_neg hi (hg n (by omega) i hi) (hnc n)
          (hpath i hi n) hj (hfq' n hn) (fun he => by
            rcases commit_entry_sigs r n he with ⟨m, hm⟩ | hm
            · exact hnps i hi n j m hm
            · exact hnot hm))
      exact ⟨n, by omega, h⟩
    -- Every proposer signed at one index and ever after, so `cast_fast_commit` fires.
    obtain ⟨S, hS, hall⟩ := r.eventually_forall
      (fun j st => th.is_proposer j = true → st.msg_commit_neg_sig i j = true)
      (fun j n h hj => Chorus.msg_commit_neg_sig.mono (r.steps n) i j (h hj)) D nodes
      (fun j _ => by
        by_cases hj : th.is_proposer j = true
        · obtain ⟨n, hn, h⟩ := hsig j hj
          exact ⟨n, hn, fun _ => h⟩
        · exact ⟨D, Nat.le_refl _, fun h => absurd h hj⟩)
    have hall' : ∀ n, S ≤ n → ∀ j, th.is_proposer j = true →
        (r.at' n).msg_commit_neg_sig i j = true := fun n hn j hj =>
      r.mono (P := fun st => st.msg_commit_neg_sig i j = true)
        (fun k hk => Chorus.msg_commit_neg_sig.mono (r.steps k) i j hk) (hall j (hnodes j) hj) n hn
    obtain ⟨n, -, hfire⟩ := (hfj (.cast_fast_commit i) ⟨fun h => h, fun h => h, fun h => h⟩
        (fun h => h)).of_forall (fun _ => trivial) S
      (fun n hn => enabled_cast_fast_commit hi (hg n (by omega) i hi) (hnc n) (hpath i hi n)
        (fun J hJ => Or.inr (hall' n hn J hJ)))
    exact hnc (n + 1) (cast_fast_commit_effect (hfire ▸ r.steps n))
  -- The correct supermajority's commit votes are cast at one index, each `⊥` in every entry.
  obtain ⟨C, hCD, hC⟩ := r.eventually_forall
    (fun a st => nset.member a H = true → st.msg_commit_cast a = true)
    (fun a n h ha => Chorus.msg_commit_cast.mono (r.steps n) a (h ha)) D nodes
    (fun a _ => by
      by_cases ha : nset.member a H = true
      · obtain ⟨n, hn⟩ := hcast a (hHh a ha)
        exact ⟨max n D, Nat.le_max_right _ _, fun _ =>
          r.mono (P := fun st => st.msg_commit_cast a = true)
            (fun k hk => Chorus.msg_commit_cast.mono (r.steps k) a hk) hn _ (Nat.le_max_left _ _)⟩
      · exact ⟨D, Nat.le_refl _, fun h => absurd h ha⟩)
  have hcommit : ∀ n, C ≤ n → ∀ j, th.is_proposer j = true → ∀ a, nset.member a H = true →
      (r.at' n).msg_commit_neg_sig a j = true ∧ (r.at' n).msg_commit_cast a = true := by
    intro n hn j hj a ha
    have hc := r.mono (P := fun st => st.msg_commit_cast a = true)
      (fun k hk => Chorus.msg_commit_cast.mono (r.steps k) a hk) (hC a (hnodes a) ha) n hn
    rcases commit_cast_sigs r (hHh a ha) n hc j hj with ⟨m, hm⟩ | hm
    · exact absurd hm (hnps a (hHh a ha) n j m)
    · exact ⟨hm, hc⟩
  -- A correct collector, a member of `H`, broadcasts the certificate of every proposer.
  obtain ⟨c, hcH, -, -⟩ := nset.supermajorities_intersect_in_honest H H hH hH
  have hc : ¬ nset.is_byz c = true := hHh c hcH
  have hqc : ∀ j, th.is_proposer j = true →
      ∃ n, C ≤ n ∧ (r.at' n).msg_commitqc_neg c j = true := fun j hj =>
    eventually_of_weaklyFairWhen
      (hfj (.broadcast_commitqc_neg c j H) ⟨fun h => h, fun h => h, fun h => h⟩ (fun h => h))
      (P := fun st => st.msg_commitqc_neg c j = true) (N := C)
      (fun _ _ => hHh)
      (fun _ _ h => broadcast_commitqc_neg_effect h)
      (fun n hn hnot => enabled_broadcast_commitqc_neg hc (hg n (by omega) c hc) hH
        (hcommit n hn j hj) (fun hs => by
          rcases commitqc_sent_msg r n hs with ⟨m, hm⟩ | hm
          · exact hnp c hc n
              (Chorus.reachable_commitqc_pos_participating (r.reachable n) c j m ⟨hc, hm⟩)
          · exact hnot hm))
  obtain ⟨N, -, hN⟩ := r.eventually_forall
    (fun j st => th.is_proposer j = true → st.msg_commitqc_neg c j = true)
    (fun j n h hj => Chorus.msg_commitqc_neg.mono (r.steps n) c j (h hj)) C nodes
    (fun j _ => by
      by_cases hj : th.is_proposer j = true
      · obtain ⟨n, hn, h⟩ := hqc j hj
        exact ⟨n, hn, fun _ => h⟩
      · exact ⟨C, Nat.le_refl _, fun h => absurd h hj⟩)
  exact ⟨N, c, hc, fun j hj => hN j (hnodes j) hj⟩

/-- **The first finalization of a validator that does not participate before
it.** If a validator participates only once it has finalized, then at the
first index at which it has finalized it is not participating: the step
that finalizes leaves `participating` as it was
(`participating_frame_of_committed_flip`). -/
theorem first_committed_not_participating (r : CRun th) {i : node}
    (hW : ∀ n, (r.at' n).participating i = true → (r.at' n).local_committed i = true) :
    ∀ n, (r.at' n).local_committed i = true →
      ∃ k, (r.at' k).local_committed i = true ∧ ¬ (r.at' k).participating i = true
  | 0, hn => absurd hn (by simp [Chorus.local_committed.init r.starts i])
  | n + 1, hn => by
    by_cases hc : (r.at' n).local_committed i = true
    · exact first_committed_not_participating r hW n hc
    · refine ⟨n + 1, hn, fun hp => hc (hW n ?_)⟩
      rw [participating_frame_of_committed_flip (r.steps n) hc hn] at hp
      exact hp

/-- **Empty termination, over any labelled Chorus run.** If every correct
validator declines, none participates before it has finalized, and none
abandons before it has finalized, every correct validator finalizes with a
`⊥` entry for every proposer and no positive entry.

The premise on participation is weaker than "none ever participates": a
validator may participate once it has finalized, as the glue of the fixed
schedule does when it opens a slot that was finalized while declined
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.5).

A correct validator that has finalized did so while not participating
(`first_committed_not_participating`), so at that index each entry it
committed is `⊥` (`[local_committed_complete]`,
`[committed_pos_participating]`) and it re-broadcast the fast commit
certificate of each (`[committed_neg_fast_cert]`). So it suffices that each
correct validator finalizes at all, and the proof splits on an early
finalization. If some correct validator has finalized, its certificates are
on the network. If none ever does, none ever participates or abandons, and
a correct collector broadcasts the certificates (`eventually_neg_certs`).
Either way the empty commit route applies
(`eventually_committed_of_neg_certs`). -/
theorem finalizes_empty_of_declined (r : CRun th) (hfj : PerLabel r)
    (nodes : List node) (hnodes : ∀ a, a ∈ nodes)
    {H : nodeset} (hH : nset.supermajority H)
    (hHh : ∀ a, nset.member a H = true → ¬ nset.is_byz a = true)
    (hdecl : ∀ i, ¬ nset.is_byz i = true → ∃ n, (r.at' n).declined i = true)
    (hW : ∀ i, ¬ nset.is_byz i = true → ∀ n,
      (r.at' n).participating i = true → (r.at' n).local_committed i = true)
    (hab : ∀ i, ¬ nset.is_byz i = true → ∀ n,
      (r.at' n).abandoned i = true → (r.at' n).local_committed i = true)
    {i : node} (hi : ¬ nset.is_byz i = true) :
    ∃ n, (r.at' n).local_committed i = true ∧
      (∀ j, th.is_proposer j = true → (r.at' n).local_committed_neg i j = true) ∧
      ∀ j m, ¬ (r.at' n).local_committed_pos i j m = true := by
  -- What a validator that has finalized while not participating has committed.
  have hempty : ∀ a k, ¬ nset.is_byz a = true → (r.at' k).local_committed a = true →
      ¬ (r.at' k).participating a = true →
      (∀ j, th.is_proposer j = true → (r.at' k).local_committed_neg a j = true) ∧
      ∀ j m, ¬ (r.at' k).local_committed_pos a j m = true := by
    intro a k ha hk hnp
    have hnpos : ∀ j m, ¬ (r.at' k).local_committed_pos a j m = true := fun j m h =>
      hnp (Chorus.reachable_committed_pos_participating (r.reachable k) a j m ⟨ha, h⟩)
    refine ⟨fun j hj => ?_, hnpos⟩
    rcases Chorus.reachable_local_committed_complete (r.reachable k) a ⟨ha, hk⟩ j hj
      with ⟨m, hm⟩ | h
    · exact absurd hm (hnpos j m)
    · exact h
  -- It suffices that `i` finalizes: read its first finalization.
  suffices h : ∃ n, (r.at' n).local_committed i = true by
    obtain ⟨n, hn⟩ := h
    obtain ⟨k, hk, hnp⟩ := first_committed_not_participating r (hW i hi) n hn
    exact ⟨k, hk, hempty i k hi hk hnp⟩
  by_contra hcon
  have hnpi : ∀ n, ¬ (r.at' n).participating i = true := fun n hp => hcon ⟨n, hW i hi n hp⟩
  have hcerts : ∃ N, ∀ j, th.is_proposer j = true →
      ∃ c, ¬ nset.is_byz c = true ∧ (r.at' N).msg_commitqc_neg c j = true := by
    by_cases hearly : ∃ k i0, ¬ nset.is_byz i0 = true ∧ (r.at' k).local_committed i0 = true
    · obtain ⟨k0, i0, hi0, hc0⟩ := hearly
      obtain ⟨k, hk, hnp⟩ := first_committed_not_participating r (hW i0 hi0) k0 hc0
      exact ⟨k, fun j hj => ⟨i0, hi0,
        (Chorus.reachable_committed_neg_fast_cert (r.reachable k) i0 j
          ⟨hi0, (hempty i0 k hi0 hk hnp).1 j hj⟩).resolve_left hnp⟩⟩
    · have hnp : ∀ a, ¬ nset.is_byz a = true → ∀ n, ¬ (r.at' n).participating a = true :=
        fun a ha n h => hearly ⟨n, a, ha, hW a ha n h⟩
      have hnab : ∀ a, ¬ nset.is_byz a = true → ∀ n, ¬ (r.at' n).abandoned a = true :=
        fun a ha n h => hearly ⟨n, a, ha, hab a ha n h⟩
      obtain ⟨N, c, hc, hN⟩ := eventually_neg_certs r hfj nodes hnodes hH hHh hdecl hnp hnab
      exact ⟨N, fun j hj => ⟨c, hc, hN j hj⟩⟩
  obtain ⟨N, hN⟩ := hcerts
  exact hcon (eventually_committed_of_neg_certs r hfj nodes hnodes hN hi (hdecl i hi) hnpi
    (hab i hi))

end RunFacts

/-! ## At the concrete quorum family

The runs of the claim, at the family `Chorus.termination` is stated over:
`Fin n` with `byzNodeSetFin` at every `n = 3f + 1`. The node list is
`List.ofFn id` and the correct supermajority is `honest_quorum_fin`'s. -/

section Concrete

open Classical ByzNodeSet

variable {slot merkle_root view Phase PathChoice : Type}
  [Inhabited slot] [Inhabited merkle_root] [Inhabited view]
  [Inhabited Phase] [Inhabited PathChoice]
  [vord : TotalOrderWithMinimum view]
  [Phase_Enum : Chorus.Phase_EnumClass Phase] [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]
  (n f : Nat) (hf : n = 3 * f + 1)
  (is_byz : Fin n → Prop) [DecidablePred is_byz]
  (hbyz : (List.ofFn (n := n) id |>.filter (fun i => decide (is_byz i))).length ≤ f)
  [node_inhabited : Inhabited (Fin n)]
  {thS : Chorus.Theory slot (Fin n) (ByzNSet n) merkle_root
      (Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view))
      (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) (Mvba.Msg view (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root)) Phase PathChoice}
  {thM : Mvba.Theory (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view}

/-- **Empty termination, with late participation.** The conclusion of
`Chorus.empty_termination` under a weaker premise on participation
(`NoParticipationBeforeFinalizing` in place of `NoneParticipates`): a
correct validator may participate once it has finalized. It is the form a
run of Cadence on a fixed schedule meets, in which the glue participates in
a slot that was finalized while declined at the step that opens it
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.5). -/
theorem empty_termination_sharp (r : ChorusRun (nset := byzNodeSetFin n f hf is_byz hbyz) thS thM)
    (hfj : FJustice (nset := byzNodeSetFin n f hf is_byz hbyz) r)
    (hdecl : AllDecline (nset := byzNodeSetFin n f hf is_byz hbyz) r)
    (hW : NoParticipationBeforeFinalizing (nset := byzNodeSetFin n f hf is_byz hbyz) r)
    (hab : NoAbandonBeforeFinalizing (nset := byzNodeSetFin n f hf is_byz hbyz) r) :
    FinalizesEmpty (nset := byzNodeSetFin n f hf is_byz hbyz) r := by
  intro i hi
  obtain ⟨H, hH, hHh⟩ := honest_quorum_fin n f hf is_byz hbyz
  exact finalizes_empty_of_declined r hfj.1 (List.ofFn (n := n) id) (by simp) hH hHh
    hdecl hW hab hi

/-- **Empty termination.** `EmptyTerminationClaim`, proven: at every
`n = 3f + 1` with at most `f` Byzantine validators, and at every
configuration of Chorus and of the MVBA, every run satisfying `FJustice`,
`AllDecline`, `NoneParticipates` and `NoAbandonBeforeFinalizing` satisfies
`FinalizesEmpty` — every correct validator finalizes the empty vector
([FixedSchedule.md](../../docs/FixedSchedule.md) §2.2).

Of `FJustice` the proof uses the per-label clause, for the six labels of
the chain. Of `Chorus.termination`'s other premises it uses
`NoAbandonBeforeFinalizing` and none of the rest: not `MvbaAdmissible`, not
`ValidBridge`, not `AllParticipate`, whose place `AllDecline` and
`NoneParticipates` take, and not the view order's enumeration. It has no
premise about the phase or the timers, and none about the Byzantine
validators. The configurations are arbitrary, where `Chorus.termination`
fixes the system's: no step of the chain reads the MVBA.

The quorum counting facts are the concrete family's own instance
(`Cadence.byzNodeSetFin_counting`), not a hypothesis. -/
theorem empty_termination :
    EmptyTerminationClaim (nset := byzNodeSetFin n f hf is_byz hbyz)
      (cnt := Cadence.byzNodeSetFin_counting n f hf is_byz hbyz) thS thM :=
  fun r hfj hdecl hnp hab =>
    empty_termination_sharp n f hf is_byz hbyz r hfj hdecl
      (fun i hi k hp => absurd hp (hnp i hi k)) hab

end Concrete

end Chorus

/-! ## The pinned trust base

The standard Lean trio and nothing else — no `sorryAx`. The claim
(`Chorus.empty_termination`), its generic core and the two links of the
chain. The reachability they use comes from the proof-file family through
[Certify.lean](Certify.lean), pinned there. -/

/--
info: 'Chorus.empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.empty_termination

/--
info: 'Chorus.empty_termination_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.empty_termination_sharp

/--
info: 'Chorus.finalizes_empty_of_declined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.finalizes_empty_of_declined

/--
info: 'Chorus.eventually_neg_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.eventually_neg_certs

/--
info: 'Chorus.eventually_committed_of_neg_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.eventually_committed_of_neg_certs
