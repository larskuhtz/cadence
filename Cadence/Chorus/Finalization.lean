import Cadence.Chorus.TimedTermination
import Cadence.Chorus.EmptyTermination

/-! # Chorus/Finalization — on a fixed schedule, every slot finalizes within a constant

[FixedSchedule.md](../../docs/FixedSchedule.md) §4.3 as a theorem of the
per-slot model: *once every correct validator has participated in the slot
or declined it, every correct validator finalizes within the constant `Λ`.*
The paper has no counterpart. Its Lemma 11 (`lemma:chorus-termination`)
takes every correct validator to participate, and Module 1
(`mod:slotconsensus`) has no `decline()`. The claims and their premises are
stated in [Schedule.lean](Schedule.lean); this file proves them.

## The results

**`Chorus.timed_finalization`** — `FinalizationClaim`, at every `n = 3f + 1`
with at most `f` Byzantine validators, the system's configuration and any
MVBA contract `T` with `0 ≤ T.ℓ`. Under the premises of
`Chorus.timed_termination`, with "every correct validator participates by
`t`" replaced by the weaker "participates or has declined by `t`", every
correct validator finalizes by `max(t, GST) + Λ`. **`Chorus.timed_finalization_atMvba`**
is the same at the system's MVBA.

**`Chorus.timed_empty_termination`** — `TimedEmptyTerminationClaim`, at every
configuration: if every correct validator has declined by `t` and none
participates up to `X := max(t, GST) + 2Δ + 4δ`, every correct validator
finalizes the empty vector by `X`. It is the second case of the theorem
above, and `Chorus.empty_termination`
([EmptyTermination.lean](EmptyTermination.lean)) with deadlines.

## The constant

`Λ = Lfinal Δ δ ℓ_MVBA = (2Δ + 4δ) + Δ + (5Δ + ℓ_MVBA + 9δ)`: the horizon of
the empty outcome (`Lempty`), the participation tolerance, and the
termination latency (`Lchorus`). At `δ = 0` it is `2Δ + Δ + ℓ`
(`Lfinal_paper`), which is the plan's `2Δ + d_tot + ℓ` because `d_tot = Δ`
in the paper's reading (`Lfinal_plan`).

## The proof

With `M := max(t, GST)` and `X := M + 2Δ + 4δ`, split on whether a correct
validator participates at an index whose clock is at most `X`.

* **One does** (Case A). Participation is synchronized within `Δ`, so every
  correct validator participates by `X + Δ`, and `Chorus.timed_termination`
  finalizes everyone by `X + Δ + ℓ`. This is the only use of the phase
  timers, the MVBA, the bridge, the synchronization of participation and
  C2: a validator that has declined and then participates is, for that
  theorem, a validator that participates late.
* **None does** (Case B). Then every correct validator has declined by `t`,
  and `timed_empty_termination` finalizes everyone by `X`.

Case B's chain, in `within_committed_empty`, with `Y := M + Δ + 2δ`:

* a correct supermajority has declined, and a declined validator's vote is
  on the network and is `⊥` for every proposer (`[declined_vote_neg]`). So
  every correct validator that has not abandoned holds the `⊥` FastQC of
  every proposer by `M + Δ`, signs it by `M + Δ + δ` and casts its commit
  vote by `Y` (`within_empty_commit_cast`);
* **if no correct validator has finalized by `Y`**, none has abandoned by
  then (C1), so the commit votes of a correct supermajority exist at `Y`.
  Every correct validator then forms its **own** `⊥` commit certificate for
  every proposer by `Y + Δ` (`within_empty_commitqc`), commits the entries
  on it by `Y + Δ + δ`, a local read of its own broadcast, and finalizes by
  `Y + Δ + 2δ = X`;
* **if one has**, its commit certificates are on the network at an index
  with clock at most `Y`, and totality's chain (`totality_from`, at the
  tolerance `Δ`) finalizes everyone by `Y + Δ + 2δ = X`. A validator that
  has finalized may have abandoned before casting a commit vote, which is
  why the chain above cannot be run past it.

The rows of the timing model that the chain uses are the five empty-outcome
rows of a declined validator, which are gated on taking part (`Gated`) and
on no phase, and the FastQC row; `gate` and `hop` in
[Schedule.lean](Schedule.lean) are unchanged.

## The premises

`timed_finalization` uses every premise of `TimedTerminationClaim`, all
through Case A, and of them Case B uses (Δδ-justice) and C1 only.
Declining need not be synchronized: `SyncDecliningWithin` is a premise of
totality's claim, not of this one, because here every correct validator has
participated or declined by `t` to begin with. [Premises.md](../../docs/Premises.md)
§6.7 has the caller's condition, and
[FinalizationWitness.lean](FinalizationWitness.lean) a run that meets every premise at
once with every correct validator declining. -/

namespace Chorus

open Cadence
open scoped Cadence.Timed

/-! ## The empty outcome, with deadlines -/

section Round

open Classical

variable {slot node nodeset merkle_root view Phase PathChoice : Type}
  [Inhabited slot] [Inhabited node] [Inhabited nodeset] [Inhabited merkle_root] [Inhabited view]
  [Inhabited Phase] [Inhabited PathChoice]
  [nset : ByzNodeSet node nodeset] [vord : TotalOrderWithMinimum view]
  [cnt : Cadence.ByzNodeSetCounting node nodeset nset]
  [Phase_Enum : Chorus.Phase_EnumClass Phase] [PathChoice_Enum : Chorus.PathChoice_EnumClass PathChoice]
  {thS : Chorus.Theory slot node nodeset merkle_root
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      (MetaBlock node merkle_root) (node → Option merkle_root) (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root)) Phase PathChoice}
  {thM : Mvba.Theory node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view}
  {time : Type} [LinearOrder time] [AddCommMonoid time] [IsOrderedAddMonoid time]

/-- The `MVBASafety` instance the composed system runs, as a local instance
for the generic step lemmas. -/
local macro "mvba_inst" : tactic =>
  `(tactic| letI : MVBASafety node (MetaBlock node merkle_root) (node → Option merkle_root)
      (Mvba.Msg view (MetaBlock node merkle_root) (node → Option merkle_root))
      (Mvba.State (Mvba.FieldAbstractType node nodeset (MetaBlock node merkle_root) (node → Option merkle_root) view))
      nodeset nset (fun i => nset.is_byz i = true) := Mvba.mvbaSafety thM)

omit [AddCommMonoid time] [IsOrderedAddMonoid time] in
/-- **Milestone 0: every correct validator has declined, at one index, by
`t`.** With finitely many validators, the caller's `AllDeclineBy t` gives one
index at which every correct validator has declined, and its clock is at
most `t`. `hex` (some validator is correct) only rules out the vacuous case,
where no index need read at most `t`. -/
theorem exists_declined [Fintype node] {r : TChorusRun thS thM time} {t : time}
    (hex : ∃ i, ¬ nset.is_byz i = true) (h : AllDeclineBy t r) :
    ∃ D, r.clk D ≤ t ∧ ∀ i, ¬ nset.is_byz i = true → (r.at' D).declined i = true := by
  mvba_inst
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨n0, hn0, -⟩ := h i0 hi0
  have h0 : r.clk 0 ≤ t := le_trans (r.clk_le_of_le (Nat.zero_le n0)) hn0
  obtain ⟨D, -, hc, hall⟩ := r.withinFrom_forall
    (fun i st => ¬ nset.is_byz i = true → st.declined i = true)
    (fun i k h hi => Chorus.declined.mono (r.steps k) i (h hi)) 0 t h0
    (Finset.univ : Finset node).toList
    (fun i _ => by
      by_cases hi : nset.is_byz i = true
      · exact ⟨0, le_rfl, h0, fun h => absurd hi h⟩
      · obtain ⟨n, hn, hp⟩ := h i hi
        exact ⟨n, Nat.zero_le _, hn, fun _ => hp⟩)
  exact ⟨D, hc, fun i hi => hall i (by simp) hi⟩

/-- **Milestone: a declined validator's fast commit vote, by `u + Δ + 2δ`.**
From an index `D` at which every correct validator has declined, with
`max(clk D, GST) ≤ u`. The `⊥` votes of the correct supermajority `H` are on
the network at `D` (`[declined_vote_neg]`). So the correct `i` forms the `⊥`
FastQC of every proposer, a `Δ`-row with no gate, by `u + Δ`
(`aggregate_fastqc_neg`); signs each `⊥` entry of its fast commit vote, a
`δ`-row, by `u + Δ + δ` (`commit_sign_neg`); and casts the vote, a `δ`-row,
by `u + Δ + 2δ` (`cast_fast_commit`).

The two local rows are gated on `Gated i`, which the caller of this lemma
supplies on the window (`hgate`). Their other guards hold because `i` does
not participate on the window (`hnp`): it is not on the fallback path
(`[path_fallback_participating]`) and has signed no positive entry
(`[commit_pos_sig_participating]`), so a signed entry is the `⊥` one
(`commit_entry_sigs`) and a cast vote carries it (`commit_cast_sigs`). -/
theorem within_empty_commit_cast [Fintype node] (sch : Schedule view time)
    {r : TChorusRun thS thM time} (hTJ : TimedJustice sch r)
    {H : nodeset} (hH : nset.supermajority H)
    (hHh : ∀ a, nset.member a H = true → ¬ nset.is_byz a = true)
    {u : time} {D : Nat} (hDu : r.ref D ≤ u)
    (hdec : ∀ a, ¬ nset.is_byz a = true → (r.at' D).declined a = true)
    {i : node} (hi : ¬ nset.is_byz i = true)
    (hgate : ∀ n, D ≤ n → r.clk n ≤ u + sch.Δ + sch.δ + sch.δ → Gated (r.at' n) i)
    (hnp : ∀ n, r.clk n ≤ u + sch.Δ + sch.δ + sch.δ → ¬ (r.at' n).participating i = true) :
    r.WithinFrom D (u + sch.Δ + sch.δ + sch.δ) (fun st => st.msg_commit_cast i = true) := by
  mvba_inst
  have hΔ : 0 ≤ sch.Δ := sch.mvba.Δ_pos.le
  have hδ : 0 ≤ sch.δ := sch.mvba.δ_nonneg
  have h1 : u + sch.Δ ≤ u + sch.Δ + sch.δ := le_add_of_nonneg_right hδ
  have h2 : u + sch.Δ + sch.δ ≤ u + sch.Δ + sch.δ + sch.δ := le_add_of_nonneg_right hδ
  have hcD : r.clk D ≤ u := le_trans (r.clk_le_ref D) hDu
  have hgu : r.gst ≤ u := le_trans (r.gst_le_ref D) hDu
  have hu1 : u ≤ u + sch.Δ := le_add_of_nonneg_right hΔ
  have hvotes : ∀ n, D ≤ n → ∀ J, thS.is_proposer J = true → ∀ a, nset.member a H = true →
      (r.at' n).msg_vote_neg_sig a J = true := fun n hn J hJ a ha =>
    Chorus.reachable_declined_vote_neg (r.reachable n) a J ⟨hHh a ha,
      r.mono (P := fun st => st.declined a = true)
        (fun k hk => Chorus.declined.mono (r.steps k) a hk) (hdec a (hHh a ha)) n hn, hJ⟩
  have hpath : ∀ n, r.clk n ≤ u + sch.Δ + sch.δ + sch.δ →
      ¬ (r.at' n).local_path i = PathChoice_EnumClass.fallback := fun n hc h =>
    hnp n hc (Chorus.reachable_path_fallback_participating (r.reachable n) i ⟨hi, h⟩)
  have hnps : ∀ n, r.clk n ≤ u + sch.Δ + sch.δ + sch.δ → ∀ J m,
      ¬ (r.at' n).msg_commit_pos_sig i J m = true := fun n hc J m h =>
    hnp n hc (Chorus.reachable_commit_pos_sig_participating (r.reachable n) i J m ⟨hi, h⟩)
  -- The `⊥` FastQC of every proposer, at one index, by `u + Δ`.
  obtain ⟨F, hF, hFc, hfq⟩ := r.withinFrom_forall
    (fun J st => thS.is_proposer J = true → st.local_fastqc_neg i J = true)
    (fun J k h hJ => Chorus.local_fastqc_neg.mono (r.steps k) i J (h hJ)) D (u + sch.Δ)
    (le_trans hcD hu1) (Finset.univ : Finset node).toList
    (fun J _ => by
      by_cases hJ : thS.is_proposer J = true
      · obtain ⟨k, hk, hck, hP⟩ := r.withinFrom_of_bufferedFair
          (P := fun st => st.local_fastqc_neg i J = true)
          (hTJ.rows (.aggregate_fastqc_neg i J H) .net rfl (fun h => h)) (le_refl D)
          (r.bufWindow_le (add_le_add hDu le_rfl) (add_le_add hDu sch.δ_le_Δ))
          (fun _ _ h => aggregate_fastqc_neg_effect h)
          (fun n hn _ hnot => ⟨Or.inl hHh, fun _ =>
            enabled_aggregate_fastqc_neg hi hH (hvotes n hn J hJ) hnot⟩)
          (fun _ _ _ _ => trivial)
        exact ⟨k, hk, hck, fun _ => hP⟩
      · exact ⟨D, le_rfl, le_trans hcD hu1, fun h => absurd h hJ⟩)
  have hfq' : ∀ n, F ≤ n → ∀ J, thS.is_proposer J = true →
      (r.at' n).local_fastqc_neg i J = true := fun n hn J hJ =>
    r.mono (P := fun st => st.local_fastqc_neg i J = true)
      (fun k hk => Chorus.local_fastqc_neg.mono (r.steps k) i J hk) (hfq J (by simp) hJ) n hn
  have hrefF : r.ref F ≤ u + sch.Δ := r.ref_le hFc (le_trans hgu hu1)
  -- The `⊥` entry of every proposer signed, at one index, by `u + Δ + δ`.
  obtain ⟨S, hS, hSc, hsig⟩ := r.withinFrom_forall
    (fun J st => thS.is_proposer J = true → st.msg_commit_neg_sig i J = true)
    (fun J k h hJ => Chorus.msg_commit_neg_sig.mono (r.steps k) i J (h hJ)) F (u + sch.Δ + sch.δ)
    (le_trans hFc h1) (Finset.univ : Finset node).toList
    (fun J _ => by
      by_cases hJ : thS.is_proposer J = true
      · obtain ⟨k, hk, hck, hP⟩ := r.withinFrom_of_bufferedFair
          (P := fun st => st.msg_commit_neg_sig i J = true)
          (hTJ.rows (.commit_sign_neg i J) .loc rfl (fun h => h)) (le_refl F)
          (r.bufWindow_le (add_le_add hrefF le_rfl) (add_le_add hrefF le_rfl))
          (fun _ _ h => commit_sign_neg_effect h)
          (fun n hn hc hnot => ⟨trivial, fun hg => enabled_commit_sign_neg hi hg
            (fun hcast => by
              rcases commit_cast_sigs r.toLRun hi n hcast J hJ with ⟨m, hm⟩ | hm
              · exact hnps n (le_trans hc h2) J m hm
              · exact hnot hm)
            (hpath n (le_trans hc h2)) hJ (hfq' n hn J hJ)
            (fun he => by
              rcases commit_entry_sigs r.toLRun n he with ⟨m, hm⟩ | hm
              · exact hnps n (le_trans hc h2) J m hm
              · exact hnot hm)⟩)
          (fun n hn hc _ => hgate n (le_trans hF hn) (le_trans hc h2))
        exact ⟨k, hk, hck, fun _ => hP⟩
      · exact ⟨F, le_rfl, le_trans hFc h1, fun h => absurd h hJ⟩)
  have hsig' : ∀ n, S ≤ n → ∀ J, thS.is_proposer J = true →
      (r.at' n).msg_commit_neg_sig i J = true := fun n hn J hJ =>
    r.mono (P := fun st => st.msg_commit_neg_sig i J = true)
      (fun k hk => Chorus.msg_commit_neg_sig.mono (r.steps k) i J hk) (hsig J (by simp) hJ) n hn
  have hrefS : r.ref S ≤ u + sch.Δ + sch.δ := r.ref_le hSc (le_trans hgu (le_trans hu1 h1))
  -- The vote, by `u + Δ + 2δ`.
  obtain ⟨k, hk, hck, hP⟩ := r.withinFrom_of_bufferedFair
    (P := fun st => st.msg_commit_cast i = true)
    (hTJ.rows (.cast_fast_commit i) .loc rfl (fun h => h)) (le_refl S)
    (r.bufWindow_le (add_le_add hrefS le_rfl) (add_le_add hrefS le_rfl))
    (fun _ _ h => cast_fast_commit_effect h)
    (fun n hn hc hnot => ⟨trivial, fun hg => enabled_cast_fast_commit hi hg hnot (hpath n hc)
      (fun J hJ => Or.inr (hsig' n hn J hJ))⟩)
    (fun n hn hc _ => hgate n (by omega) hc)
  exact ⟨k, by omega, hck, hP⟩

omit [IsOrderedAddMonoid time] in
/-- **Milestone: a declined collector's `⊥` commit certificate, `Δ` after the
commit votes.** From an index `N` at which the fast commit votes of a correct
supermajority `H` are cast, each with the `⊥` entry of proposer `J`,
`broadcast_commitqc_neg c J H` is a `Δ`-row owed on them (their senders are
correct), gated on `Gated c`: `c` has declined at `P` and abandons only once
it has finalized (C1). It is enabled until `c` has broadcast an entry for
`J`, which is the `⊥` entry while `c` does not participate
(`commitqc_sent_msg`, `[commitqc_pos_participating]`). So by any `B` that
bounds the buffered window, and up to which `c` does not participate, `c`
has broadcast the `⊥` entry of the certificate, or has finalized. -/
theorem within_empty_commitqc (sch : Schedule view time) {r : TChorusRun thS thM time}
    (hTJ : TimedJustice sch r) (hab : NoAbandonBeforeFinalizing r.toLRun)
    {c : node} (hc : ¬ nset.is_byz c = true) {J : node}
    {H : nodeset} (hH : nset.supermajority H)
    (hHh : ∀ a, nset.member a H = true → ¬ nset.is_byz a = true)
    {N P : Nat}
    (hvotes : ∀ a, nset.member a H = true →
      (r.at' N).msg_commit_neg_sig a J = true ∧ (r.at' N).msg_commit_cast a = true)
    (hP : (r.at' P).declined c = true) {B : time}
    (hnp : ∀ n, r.clk n ≤ B → ¬ (r.at' n).participating c = true)
    (hB : r.bufWindow N (max N P) sch.Δ sch.δ ≤ B) :
    r.WithinFrom N B
      (fun st => st.msg_commitqc_neg c J = true ∨ st.local_committed c = true) := by
  mvba_inst
  have hvotes' : ∀ n, N ≤ n → ∀ a, nset.member a H = true →
      (r.at' n).msg_commit_neg_sig a J = true ∧ (r.at' n).msg_commit_cast a = true :=
    fun n hn a ha => r.mono
      (P := fun st => st.msg_commit_neg_sig a J = true ∧ st.msg_commit_cast a = true)
      (fun k h => ⟨Chorus.msg_commit_neg_sig.mono (r.steps k) a J h.1,
        Chorus.msg_commit_cast.mono (r.steps k) a h.2⟩) (hvotes a ha) n hn
  refine r.withinFrom_of_bufferedFair
    (hTJ.rows (.broadcast_commitqc_neg c J H) .net rfl (fun h => h)) (le_max_left _ _) hB
    (fun _ _ h => Or.inl (broadcast_commitqc_neg_effect h))
    (fun n hn hcl hnot => ⟨hHh, fun hg => enabled_broadcast_commitqc_neg hc hg hH (hvotes' n hn)
      (fun hs => by
        rcases commitqc_sent_msg r.toLRun n hs with ⟨m, hm⟩ | hm
        · exact hnp n hcl
            (Chorus.reachable_commitqc_pos_participating (r.reachable n) c J m ⟨hc, hm⟩)
        · exact hnot (Or.inl hm))⟩)
    (fun n hn _ hnot => ⟨Or.inr (r.mono (P := fun st => st.declined c = true)
        (fun k hk => Chorus.declined.mono (r.steps k) c hk) hP n (by omega)),
      fun h => hnot (Or.inr (hab c hc n h))⟩)

/-- **The empty outcome within `2Δ + 4δ`, over any quorum instance.** Every
correct validator has declined at an index `D` with `max(clk D, GST) ≤ u`,
and no correct validator participates at an index whose clock is at most
`u + 2Δ + 4δ`. Then the correct `j` has finalized at an index whose clock is
at most `u + 2Δ + 4δ`. `H` is a supermajority of correct validators.

Write `Y = u + Δ + 2δ`, the time by which the fast commit votes are cast.

* **A correct validator has finalized at an index whose clock is at most
  `Y`.** It does not participate there, so every entry it committed is `⊥`
  and it re-broadcast the fast commit certificate of each. `j` adopts them
  and finalizes within `Δ + 2δ` after `Y` (`totality_from`, the branch of a
  finalizer that does not participate).
* **None has.** Then none has abandoned at such an index (C1), so every
  correct validator casts its fast commit vote by `Y`
  (`within_empty_commit_cast`), each with `⊥` for every proposer. `j` forms
  the `⊥` entries of the commit certificate from the votes of `H` by `Y + Δ`
  (`within_empty_commitqc`), commits each on its own broadcast, a local
  read, by `Y + Δ + δ` (`within_assigned_neg_fast` at `rcvHop_self`), and
  finalizes by `Y + Δ + 2δ` (`within_finalized`).

Both branches end by `Y + Δ + 2δ = u + 2Δ + 4δ`. -/
theorem within_committed_empty [Fintype node] (sch : Schedule view time)
    {r : TChorusRun thS thM time} (hTJ : TimedJustice sch r)
    (hab : NoAbandonBeforeFinalizing r.toLRun)
    {H : nodeset} (hH : nset.supermajority H)
    (hHh : ∀ a, nset.member a H = true → ¬ nset.is_byz a = true)
    {u : time} {D : Nat} (hDu : r.ref D ≤ u)
    (hdec : ∀ a, ¬ nset.is_byz a = true → (r.at' D).declined a = true)
    (hnp : ∀ a, ¬ nset.is_byz a = true → ∀ n, r.clk n ≤ u + Lempty sch.Δ sch.δ →
      ¬ (r.at' n).participating a = true)
    {j : node} (hj : ¬ nset.is_byz j = true) :
    ∃ n, r.clk n ≤ u + Lempty sch.Δ sch.δ ∧ (r.at' n).local_committed j = true := by
  mvba_inst
  have hΔ : 0 ≤ sch.Δ := sch.mvba.Δ_pos.le
  have hδ : 0 ≤ sch.δ := sch.mvba.δ_nonneg
  have hX : u + sch.Δ + sch.δ + sch.δ + sch.Δ + sch.δ + sch.δ = u + Lempty sch.Δ sch.δ := by
    unfold Lempty; abel
  rw [← hX] at hnp ⊢
  -- `Y`, and the three deadlines after it.
  set Y := u + sch.Δ + sch.δ + sch.δ with hY
  have hcD : r.clk D ≤ u := le_trans (r.clk_le_ref D) hDu
  have hgu : r.gst ≤ u := le_trans (r.gst_le_ref D) hDu
  have huY : u ≤ Y := by
    rw [hY, add_assoc, add_assoc]; exact le_add_of_nonneg_right (add_nonneg hΔ (add_nonneg hδ hδ))
  have hY1 : Y ≤ Y + sch.Δ := le_add_of_nonneg_right hΔ
  have hY2 : Y + sch.Δ ≤ Y + sch.Δ + sch.δ := le_add_of_nonneg_right hδ
  have hY3 : Y + sch.Δ + sch.δ ≤ Y + sch.Δ + sch.δ + sch.δ := le_add_of_nonneg_right hδ
  have hgY : r.gst ≤ Y := le_trans hgu huY
  by_cases hearly : ∃ n i, ¬ nset.is_byz i = true ∧ r.clk n ≤ Y ∧
      (r.at' n).local_committed i = true
  · -- A correct validator has finalized by `Y`, without participating.
    obtain ⟨n, i, hi, hcn, hci⟩ := hearly
    have hnpi : ¬ (r.at' n).participating i = true :=
      hnp i hi n (le_trans hcn (le_trans hY1 (le_trans hY2 hY3)))
    exact totality_from sch hTJ hab hi hci hj (P := D) (r.ref_le hcn hgY) le_rfl
      (le_trans hcD (le_trans huY hY1)) (Or.inr ⟨hdec j hj, hnpi⟩)
  · -- Nobody has finalized by `Y`, so nobody has abandoned by `Y`.
    push Not at hearly
    have hdec' : ∀ n, D ≤ n → ∀ a, ¬ nset.is_byz a = true → (r.at' n).declined a = true :=
      fun n hn a ha => r.mono (P := fun st => st.declined a = true)
        (fun k hk => Chorus.declined.mono (r.steps k) a hk) (hdec a ha) n hn
    -- Every correct validator's fast commit vote, at one index, by `Y`.
    obtain ⟨C, hC, hCc, hcast⟩ := r.withinFrom_forall
      (fun a st => ¬ nset.is_byz a = true → st.msg_commit_cast a = true)
      (fun a k h ha => Chorus.msg_commit_cast.mono (r.steps k) a (h ha)) D Y
      (le_trans hcD huY) (Finset.univ : Finset node).toList
      (fun a _ => by
        by_cases ha : nset.is_byz a = true
        · exact ⟨D, le_rfl, le_trans hcD huY, fun h => absurd ha h⟩
        · obtain ⟨k, hk, hck, hP⟩ := within_empty_commit_cast sch hTJ hH hHh hDu hdec ha
            (fun n hn hc => ⟨Or.inr (hdec' n hn a ha),
              fun h => hearly n a ha hc (hab a ha n h)⟩)
            (fun n hc => hnp a ha n (le_trans hc (le_trans hY1 (le_trans hY2 hY3))))
          exact ⟨k, hk, hck, fun _ => hP⟩)
    -- Each is `⊥` in every entry: its sender does not participate at `C`.
    have hvotes : ∀ J, thS.is_proposer J = true → ∀ a, nset.member a H = true →
        (r.at' C).msg_commit_neg_sig a J = true ∧ (r.at' C).msg_commit_cast a = true := by
      intro J hJ a ha
      have hc := hcast a (by simp) (hHh a ha)
      rcases commit_cast_sigs r.toLRun (hHh a ha) C hc J hJ with ⟨m, hm⟩ | hm
      · exact absurd (Chorus.reachable_commit_pos_sig_participating (r.reachable C) a J m
          ⟨hHh a ha, hm⟩) (hnp a (hHh a ha) C (le_trans hCc (le_trans hY1 (le_trans hY2 hY3))))
      · exact ⟨hm, hc⟩
    have hrefC : r.ref C ≤ Y := r.ref_le hCc hgY
    have hrefCD : r.ref (max C D) ≤ Y := r.ref_le (r.clk_max_le' hCc (le_trans hcD huY)) hgY
    -- `j`'s own commit certificate, every entry at one index, by `Y + Δ`.
    obtain ⟨Q, hQ, hQc, hqc⟩ := r.withinFrom_forall
      (fun J st => thS.is_proposer J = true →
        st.msg_commitqc_neg j J = true ∨ st.local_committed j = true)
      (fun J k h hJ => (h hJ).imp (Chorus.msg_commitqc_neg.mono (r.steps k) j J)
        (Chorus.local_committed.mono (r.steps k) j)) C (Y + sch.Δ) (le_trans hCc hY1)
      (Finset.univ : Finset node).toList
      (fun J _ => by
        by_cases hJ : thS.is_proposer J = true
        · obtain ⟨k, hk, hck, hP⟩ := within_empty_commitqc sch hTJ hab hj hH hHh (hvotes J hJ)
            (hdec j hj) (B := Y + sch.Δ)
            (fun n hc => hnp j hj n (le_trans hc (le_trans hY2 hY3)))
            (r.bufWindow_le (add_le_add hrefC le_rfl) (add_le_add hrefCD sch.δ_le_Δ))
          exact ⟨k, hk, hck, fun _ => hP⟩
        · exact ⟨C, le_rfl, le_trans hCc hY1, fun h => absurd h hJ⟩)
    by_cases hdoneQ : (r.at' Q).local_committed j = true
    · exact ⟨Q, le_trans hQc (le_trans hY2 hY3), hdoneQ⟩
    have hgate : (r.at' D).participating j = true ∨ (r.at' D).declined j = true :=
      Or.inr (hdec j hj)
    have hrefQ : r.ref Q ≤ Y + sch.Δ := r.ref_le hQc (le_trans hgY hY1)
    have hrefQD : r.ref (max Q D) ≤ Y + sch.Δ :=
      r.ref_le (r.clk_max_le' hQc (le_trans hcD (le_trans huY hY1))) (le_trans hgY hY1)
    -- Every proposer's `⊥` entry committed on `j`'s own certificate, by `Y + Δ + δ`.
    obtain ⟨A, hA, hAc, hall⟩ := r.withinFrom_forall
      (fun J st => thS.is_proposer J = true → AssignedOrDone st j J)
      (fun J k h hJ => (h hJ).step) Q (Y + sch.Δ + sch.δ) (le_trans hQc hY2)
      (Finset.univ : Finset node).toList
      (fun J _ => by
        by_cases hJ : thS.is_proposer J = true
        · obtain ⟨k, hk, hck, hP⟩ := within_assigned_neg_fast sch hTJ hab hj hJ hj
            ((hqc J (by simp) hJ).resolve_right hdoneQ) hgate (B := Y + sch.Δ + sch.δ)
            (by
              rw [rcvHop_self]
              exact r.bufWindow_le (add_le_add hrefQ le_rfl) (add_le_add hrefQD le_rfl))
          exact ⟨k, hk, hck, fun _ => hP⟩
        · exact ⟨Q, le_rfl, le_trans hQc hY2, fun h => absurd h hJ⟩)
    by_cases hdoneA : (r.at' A).local_committed j = true
    · exact ⟨A, le_trans hAc hY3, hdoneA⟩
    have hall2 : ∀ J, thS.is_proposer J = true →
        (∃ m, (r.at' A).local_committed_pos j J m = true) ∨
          (r.at' A).local_committed_neg j J = true := fun J hJ => by
      rcases hall J (by simp) hJ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hdoneA
    have hrefA : r.ref A ≤ Y + sch.Δ + sch.δ := r.ref_le hAc (le_trans hgY (le_trans hY1 hY2))
    have hrefAD : r.ref (max A D) ≤ Y + sch.Δ + sch.δ :=
      r.ref_le (r.clk_max_le' hAc (le_trans hcD (le_trans huY (le_trans hY1 hY2))))
        (le_trans hgY (le_trans hY1 hY2))
    obtain ⟨k, -, hck, hk⟩ := within_finalized sch hTJ hab hj hall2 hgate
      (B := Y + sch.Δ + sch.δ + sch.δ)
      (r.bufWindow_le (add_le_add hrefA le_rfl) (add_le_add hrefAD le_rfl))
    exact ⟨k, hck, hk⟩

/-- **The empty outcome within `2Δ + 4δ`: what is finalized.** As
`within_committed_empty`, with the vector: at the index it gives, `j` does
not participate, so it has committed no positive entry
(`[committed_pos_participating]`) and a `⊥` entry for every proposer
(`[local_committed_complete]`). -/
theorem within_finalized_empty [Fintype node] (sch : Schedule view time)
    {r : TChorusRun thS thM time} (hTJ : TimedJustice sch r)
    (hab : NoAbandonBeforeFinalizing r.toLRun)
    {H : nodeset} (hH : nset.supermajority H)
    (hHh : ∀ a, nset.member a H = true → ¬ nset.is_byz a = true)
    {u : time} {D : Nat} (hDu : r.ref D ≤ u)
    (hdec : ∀ a, ¬ nset.is_byz a = true → (r.at' D).declined a = true)
    (hnp : ∀ a, ¬ nset.is_byz a = true → ∀ n, r.clk n ≤ u + Lempty sch.Δ sch.δ →
      ¬ (r.at' n).participating a = true)
    {j : node} (hj : ¬ nset.is_byz j = true) :
    ∃ n, r.clk n ≤ u + Lempty sch.Δ sch.δ ∧ (r.at' n).local_committed j = true ∧
      (∀ J, thS.is_proposer J = true → (r.at' n).local_committed_neg j J = true) ∧
      ∀ J m, ¬ (r.at' n).local_committed_pos j J m = true := by
  mvba_inst
  obtain ⟨k, hkc, hk⟩ := within_committed_empty sch hTJ hab hH hHh hDu hdec hnp hj
  have hnpos : ∀ J m, ¬ (r.at' k).local_committed_pos j J m = true := fun J m h =>
    hnp j hj k hkc (Chorus.reachable_committed_pos_participating (r.reachable k) j J m ⟨hj, h⟩)
  refine ⟨k, hkc, hk, fun J hJ => ?_, hnpos⟩
  rcases Chorus.reachable_local_committed_complete (r.reachable k) j ⟨hj, hk⟩ J hJ
    with ⟨m, hm⟩ | h
  · exact absurd hm (hnpos J m)
  · exact h

end Round

/-! ## At the concrete quorum family -/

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
  {time : Type} [LinearOrder time] [AddCommMonoid time] [IsOrderedAddMonoid time]

section AnyConfiguration

variable
  {thS : Chorus.Theory slot (Fin n) (ByzNSet n) merkle_root
      (Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view))
      (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) (Mvba.Msg view (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root)) Phase PathChoice}
  {thM : Mvba.Theory (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view}

/-- **Empty termination with a deadline**
([FixedSchedule.md](../../docs/FixedSchedule.md) §4.3, Case B):
`TimedEmptyTerminationClaim` at every `n = 3f + 1` with at most `f`
Byzantine validators and every configuration of Chorus and of the MVBA.
Under (Δδ-justice) and C1, if every correct validator has declined by `t`
and none participates up to `X := max(t, GST) + 2Δ + 4δ`, every correct
validator finalizes the empty vector at an index whose clock is at most
`X`. -/
theorem timed_empty_termination (sch : Schedule view time) :
    TimedEmptyTerminationClaim (nset := byzNodeSetFin n f hf is_byz hbyz)
      (cnt := Cadence.byzNodeSetFin_counting n f hf is_byz hbyz) sch thS thM := by
  intro r hTJ hab t hdecl hnp j hj
  obtain ⟨H, hH, hHh⟩ := honest_quorum_fin n f hf is_byz hbyz
  obtain ⟨D, hDc, hD⟩ := exists_declined (nset := byzNodeSetFin n f hf is_byz hbyz)
    (cnt := Cadence.byzNodeSetFin_counting n f hf is_byz hbyz) ⟨j, hj⟩ hdecl
  exact within_finalized_empty (nset := byzNodeSetFin n f hf is_byz hbyz)
    (cnt := Cadence.byzNodeSetFin_counting n f hf is_byz hbyz) sch hTJ hab hH hHh
    (u := max t r.gst) (D := D) (r.ref_le (le_trans hDc (le_max_left _ _)) (le_max_right _ _))
    hD hnp hj

end AnyConfiguration

variable {is_proposer : Fin n → Bool} {well_encoded : merkle_root → Bool}
  {mvba_init_state : Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view)}
  {mvalid : MetaBlock (Fin n) merkle_root → Bool} {mleader : view → Fin n → Bool}

/-- The Chorus configuration at the system's instantiation. -/
local notation "thC" => Cadence.chorusTheory (slot := slot) (Phase := Phase) (PathChoice := PathChoice)
  is_proposer well_encoded mvba_init_state

/-- The MVBA configuration at the system's instantiation. -/
local notation "thMC" => Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader

set_option maxHeartbeats 1600000 in
/-- **Λ-finalization** ([FixedSchedule.md](../../docs/FixedSchedule.md)
§4.3): `FinalizationClaim` at every `n = 3f + 1` with at most `f` Byzantine
validators, the system's configuration and any MVBA contract `T` whose
latency is non-negative. Under the premises of `timed_termination`, with
`AllParticipateBy t` replaced by the weaker `AllParticipateOrDeclineBy t`,
every correct validator finalizes at an index whose clock is at most
`max(t, GST) + Λ`, `Λ = 8Δ + T.ℓ + 13δ` (`Lfinal`).

The proof splits at `X := max(t, GST) + 2Δ + 4δ`. If a correct validator
participates by `X`, all do by `X + Δ` and `timed_termination` applies from
there. Otherwise every correct validator has declined by `t` and
`timed_empty_termination` finalizes the slot empty by `X`. -/
theorem timed_finalization (sch : Schedule view time)
    (T : MVBATemporal (Fin n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root)
      (Mvba.Msg view (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root))
      (Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view))
      (ByzNSet n) time (byzNodeSetFin n f hf is_byz hbyz)
      (fun i => (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true)
      (S := Mvba.mvbaSafety (nset := byzNodeSetFin n f hf is_byz hbyz) thMC))
    (hℓ : 0 ≤ T.ℓ) :
    FinalizationClaim (nset := byzNodeSetFin n f hf is_byz hbyz)
      (cnt := Cadence.byzNodeSetFin_counting n f hf is_byz hbyz) sch T thC := by
  intro r hsync hbr hsp hab hC2 t hall j hj
  have hΔ : 0 ≤ sch.Δ := sch.mvba.Δ_pos.le
  have hδ : 0 ≤ sch.δ := sch.mvba.δ_nonneg
  have hE : 0 ≤ sch.ℓempty := add_nonneg (nsmul_nonneg hΔ 2) (nsmul_nonneg hδ 4)
  have hgx : r.gst ≤ max t r.gst + sch.ℓempty :=
    le_trans (le_max_right _ _) (le_add_of_nonneg_right hE)
  by_cases hA : ∃ k i, ¬ (byzNodeSetFin n f hf is_byz hbyz).is_byz i = true ∧
      r.clk k ≤ max t r.gst + sch.ℓempty ∧ (r.at' k).participating i = true
  · -- Case A: a correct validator participates by `X`.
    obtain ⟨k, i, hi, hck, hp⟩ := hA
    have hallp : AllParticipateBy (nset := byzNodeSetFin n f hf is_byz hbyz)
        (max t r.gst + sch.ℓempty + sch.Δ) r := fun a ha => by
      obtain ⟨m, hm, hpm⟩ := hsp k i hi hp a ha
      exact ⟨m, le_trans hm (add_le_add (max_le hck hgx) le_rfl), hpm⟩
    obtain ⟨m, hm, hc⟩ := timed_termination n f hf is_byz hbyz sch T hℓ r hsync hbr hsp hab hC2 _
      hallp j hj
    rw [max_eq_left (le_trans hgx (le_add_of_nonneg_right hΔ))] at hm
    refine ⟨m, le_trans hm (le_of_eq ?_), hc⟩
    simp only [Schedule.Λ, Lfinal, Schedule.ℓempty, Schedule.ℓ, add_assoc]
  · -- Case B: none does, so every correct validator has declined by `t`.
    push Not at hA
    have hdecl : AllDeclineBy (nset := byzNodeSetFin n f hf is_byz hbyz) t r := fun a ha => by
      obtain ⟨k, hk, h⟩ := hall a ha
      exact ⟨k, hk, h.resolve_left (fun hp => hA k a ha
        (le_trans hk (le_trans (le_max_left _ _) (le_add_of_nonneg_right hE))) hp)⟩
    obtain ⟨m, hm, hc, -⟩ := timed_empty_termination n f hf is_byz hbyz sch r hsync.1 hab t hdecl
      (fun a ha k hk hp => hA k a ha hk hp) j hj
    refine ⟨m, le_trans hm (add_le_add le_rfl ?_), hc⟩
    have hL : 0 ≤ Lchorus sch.Δ sch.δ T.ℓ :=
      add_nonneg (add_nonneg (nsmul_nonneg hΔ 5) hℓ) (nsmul_nonneg hδ 9)
    show sch.ℓempty ≤ Lempty sch.Δ sch.δ + sch.Δ + Lchorus sch.Δ sch.δ T.ℓ
    rw [add_assoc]
    exact le_add_of_nonneg_right (add_nonneg hΔ hL)

end Concrete

/-! ## At the system's MVBA -/

section AtMvba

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
  {time : Type} [LinearOrder time] [AddCommMonoid time] [IsOrderedCancelAddMonoid time]
  [Archimedean time]
  {is_proposer : Fin n → Bool} {well_encoded : merkle_root → Bool}
  {mvba_init_state : Mvba.State (Mvba.FieldAbstractType (Fin n) (ByzNSet n) (MetaBlock (Fin n) merkle_root) (Fin n → Option merkle_root) view)}
  {mvalid : MetaBlock (Fin n) merkle_root → Bool} {mleader : view → Fin n → Bool}

/-- The Chorus configuration at the system's instantiation. -/
local notation "thC" => Cadence.chorusTheory (slot := slot) (Phase := Phase) (PathChoice := PathChoice)
  is_proposer well_encoded mvba_init_state

/-- The MVBA configuration at the system's instantiation. -/
local notation "thMC" => Cadence.mvbaTheory (nodeset := ByzNSet n) mvalid mleader

/-- **Λ-finalization at the system's MVBA**: `FinalizationClaimAtMvba`, the
claim at `T := Mvba.mvbaTemporal` with the MVBA's timing premise its own two
clauses only (`SyncAtMvba`), as `timed_termination_atMvba` is for
ℓ-termination. `ℓ_MVBA` is `Mvba.Schedule.ℓ`, which is non-negative
(`mvbaSchedule_ℓ_nonneg`), so the claim takes of the MVBA instance the view
order's enumeration and (A-leader-rotation-k) only. -/
theorem timed_finalization_atMvba (sch : Schedule view time)
    (vfin : ViewOrderEnum view vord)
    (hrot : Mvba.LeaderRotation (nset := byzNodeSetFin n f hf is_byz hbyz) vfin sch.mvba.k thMC) :
    FinalizationClaimAtMvba (nset := byzNodeSetFin n f hf is_byz hbyz) sch vfin thC thMC :=
  fun r hs hbr hsp hab hC2 t ht j hj =>
    timed_finalization n f hf is_byz hbyz sch _ (mvbaSchedule_ℓ_nonneg sch.mvba vfin) r
      (sync_of_syncAtMvba (nset := byzNodeSetFin n f hf is_byz hbyz)
        (cnt := Cadence.byzNodeSetFin_counting n f hf is_byz hbyz)
        (hqeFin n f hf is_byz hbyz) sch vfin hrot hs hbr) hbr hsp hab hC2 t ht j hj

end AtMvba

end Chorus

/-! ## The pinned trust base

The standard Lean trio and nothing else — no `sorryAx`. -/

/--
info: 'Chorus.within_empty_commit_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_empty_commit_cast

/--
info: 'Chorus.within_committed_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.within_committed_empty

/--
info: 'Chorus.timed_empty_termination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_empty_termination

/--
info: 'Chorus.timed_finalization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_finalization

/--
info: 'Chorus.timed_finalization_atMvba' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.timed_finalization_atMvba

