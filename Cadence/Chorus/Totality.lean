import Cadence.Chorus.Schedule

/-! # Chorus/Totality — `d_tot`-totality, proven

[Bounds.md](../../docs/Bounds.md) §6.4.4, stage S3. The first of the two
timed claims of [Schedule.lean](Schedule.lean), proven in the
tolerance-parametric form R7 stated (F3):

**`Chorus.totality`** — `TotalityClaim sch d`, at every schedule and every
participation tolerance `d`: under (Δδ-justice), participation and declining
synchronized within `d`, and no abandonment before finalizing (C1), if a correct
validator finalizes at an index whose clock reads `c`, every correct
validator finalizes by `max(c, GST) + max(Δ, d) + 2δ` (`Ltot`).

**`Chorus.totality_paper`** — the paper's Proposition 4 (`prop:chorus-totality`) read off
it: at `δ = 0` and the paper's tolerance `d = Δ`, every correct validator
finalizes by `max(c, GST) + Δ`, which is `d_tot = Δ`. The `δ > 0`
degradation stays parametric (F3, C3); the composed system on a fixed
schedule takes it at `δ = 0` ([Premises.md](../../docs/Premises.md) §0.2).

## The route, which is the paper's

The finalizer's commitment proof is on the network from its finalization on
(`proofs_of_finalized`: it committed an entry for every proposer, and its
finalization re-broadcast the proof). For another correct validator `j`:

* **the gate.** The finalizer participates or has declined at its
  finalization (the invariant `committed_participating_or_declined`). If it
  participates, `j` participates by `max(c, GST) + d` (synchronized
  participation). If it does not, it has declined, and `j` participates or
  has declined by `max(c, GST) + d` (synchronized declining). If `j`
  abandons, it has already finalized (C1). So whenever `j` has not
  finalized, its gate is open from that index on: `Active j` in the first
  case, `Gated j` in the second;
* **the assignments**, one per proposer, in parallel: `commit_assign_*` is
  at most a `Δ`-row (a `δ`-row on `j`'s own proof, `rcvHop`) whose message
  part — the proof the finalizer re-broadcast, from a correct sender — holds
  from the finalization, and whose gate opens by
  `max(c, GST) + d`. (Δδ-justice) fires it by
  `max(max(c, GST) + Δ, max(c, GST) + d + δ) ≤ max(c, GST) + max(Δ, d) + δ`.
  A finalizer that does not participate committed `⊥` for every proposer,
  each on a fast commit certificate it re-broadcast
  (`committed_pos_participating`, `committed_neg_fast_cert`), and the route
  that reads one, `commit_assign_neg_fast`, is a rule a validator that
  declined runs too ([FixedSchedule.md](../../docs/FixedSchedule.md) §2.2);
* **the finalization**, a `δ`-row gated on `Gated j`: a further `δ`.

The proof never needs `δ ≤ Δ`, the phase timers, the MVBA or the bridge,
which is why `TotalityClaim` does not take them. Payload recovery
(Algorithm 6, line 14 (`line:da-recover-slot`)), half of the paper's proof, has no counterpart: the
model's `finalized` is the committed entry vector ([Bounds.md](../../docs/Bounds.md) §6.4.4).

## How it is built

Each link is one (Δδ-justice) clause through `TLRun.withinFrom_of_bufferedFair`
below, the buffered twin of `Mvba`'s `withinFrom_of_boundedFair`: if every
firing establishes the goal, and wherever the goal does not yet hold inside
the window the step is owed, enabled when its gate is open, and its gate is
open from the second index on, then the goal holds within the window. The
assignments are collapsed into one index by `TLRun.withinFrom_forall` over a
finite validator set (`[Fintype node]`, the convention of the MVBA leg's
contract-level results, §6.2.8). -/

/-! ## The buffered link, generic -/

namespace Cadence

open Veil

section

variable {ρ σ lbl : Type} {sys : RelationalTransitionSystem ρ σ lbl} {th : ρ}
variable {time : Type} [LinearOrder time]

namespace TLRun

variable {r : TLRun sys th time}

/-- **One buffered link.** The shape of every timed link of the Chorus leg:
if every firing of `l` establishes `P`; wherever `P` does not yet hold inside
the window from `N`, the step is owed (`C`) and enabled when its gate is
open; and wherever `P` does not yet hold from `N'` on, the gate is open —
then `P` holds within the buffered window, widened to any `B` above it.

A lapse of an anti-monotone guard can be made part of `P`, which is how a
link reads "the guard fails only by the progress wanted". -/
theorem withinFrom_of_bufferedFair [Add time] {D δ : time} {C gate : σ → Prop} {l : lbl}
    (hbf : BufferedFair r D δ C gate l) {N N' : Nat} (hNN : N ≤ N') {B : time}
    (hB : r.bufWindow N N' D δ ≤ B) {P : σ → Prop}
    (heff : ∀ st st', sys.tr th st l st' → P st')
    (hen : ∀ n, N ≤ n → r.clk n ≤ B → ¬ P (r.at' n) →
      C (r.at' n) ∧ (gate (r.at' n) → Enabled sys th (r.at' n) l))
    (hg : ∀ n, N' ≤ n → r.clk n ≤ B → ¬ P (r.at' n) → gate (r.at' n)) :
    r.WithinFrom N B P := by
  by_cases hP : ∃ n, N ≤ n ∧ r.clk n ≤ r.bufWindow N N' D δ ∧ P (r.at' n)
  · obtain ⟨n, hn, hc, hp⟩ := hP
    exact ⟨n, hn, le_trans hc hB, hp⟩
  · push Not at hP
    obtain ⟨k, hk, hl, hc⟩ := hbf N N' hNN
      (fun n hn hc => hen n hn (le_trans hc hB) (hP n hn hc))
      (fun n hn hc => hg n hn (le_trans hc hB) (hP n (le_trans hNN hn) hc))
    exact ⟨k + 1, Nat.le_succ_of_le hk, le_trans hc hB, heff _ _ (hl ▸ r.steps k)⟩

/-- **One buffered link, for a family**: as `withinFrom_of_bufferedFair`, with
some member of the family enabled where the gate is open, and every member's
firing establishing `P`. -/
theorem withinFrom_of_bufferedFairFamily [Add time] {D δ : time} {C gate : σ → Prop}
    {S : lbl → Prop}
    (hbf : BufferedFairFamily r D δ C gate S) {N N' : Nat} (hNN : N ≤ N') {B : time}
    (hB : r.bufWindow N N' D δ ≤ B) {P : σ → Prop}
    (heff : ∀ l, S l → ∀ st st', sys.tr th st l st' → P st')
    (hen : ∀ n, N ≤ n → r.clk n ≤ B → ¬ P (r.at' n) →
      C (r.at' n) ∧ (gate (r.at' n) → ∃ l, S l ∧ Enabled sys th (r.at' n) l))
    (hg : ∀ n, N' ≤ n → r.clk n ≤ B → ¬ P (r.at' n) → gate (r.at' n)) :
    r.WithinFrom N B P := by
  by_cases hP : ∃ n, N ≤ n ∧ r.clk n ≤ r.bufWindow N N' D δ ∧ P (r.at' n)
  · obtain ⟨n, hn, hc, hp⟩ := hP
    exact ⟨n, hn, le_trans hc hB, hp⟩
  · push Not at hP
    obtain ⟨k, hk, hS, hc⟩ := hbf N N' hNN
      (fun n hn hc => hen n hn (le_trans hc hB) (hP n hn hc))
      (fun n hn hc => hg n hn (le_trans hc hB) (hP n (le_trans hNN hn) hc))
    exact ⟨k + 1, Nat.le_succ_of_le hk, le_trans hc hB, heff _ hS _ _ (r.steps k)⟩

/-- A buffered window is bounded by a bound on each of its two parts. -/
theorem bufWindow_le [Add time] {N N' : Nat} {D δ B : time}
    (h₁ : r.ref N + D ≤ B) (h₂ : r.ref N' + δ ≤ B) : r.bufWindow N N' D δ ≤ B :=
  max_le h₁ h₂

/-- The clock at the later of two indices is at most a bound on both. -/
theorem clk_max_le' {m n : Nat} {t : time} (hm : r.clk m ≤ t) (hn : r.clk n ≤ t) :
    r.clk (max m n) ≤ t := by
  rcases le_total m n with h | h
  · rw [max_eq_right h]; exact hn
  · rw [max_eq_left h]; exact hm

end TLRun

end

end Cadence

namespace Chorus

open Cadence
open scoped Cadence.Timed

/-! ## Totality -/

section Totality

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

/-- `j` has an entry for proposer `J`, or has finalized: the goal of one
assignment link, monotone along every run. -/
def AssignedOrDone
    (st : StateAtMvba slot node nodeset merkle_root view Phase PathChoice) (j J : node) : Prop :=
  (∃ m, st.local_committed_pos j J m = true) ∨ st.local_committed_neg j J = true ∨
    st.local_committed j = true

omit [AddCommMonoid time] [IsOrderedAddMonoid time] in
theorem AssignedOrDone.step {r : TChorusRun thS thM time} {n : Nat} {j J : node}
    (h : AssignedOrDone (r.at' n) j J) : AssignedOrDone (r.at' (n + 1)) j J := by
  mvba_inst
  rcases h with ⟨m, hm⟩ | hm | hm
  · exact Or.inl ⟨m, Chorus.local_committed_pos.mono (r.steps n) j J m hm⟩
  · exact Or.inr (Or.inl (Chorus.local_committed_neg.mono (r.steps n) j J hm))
  · exact Or.inr (Or.inr (Chorus.local_committed.mono (r.steps n) j hm))

omit [IsOrderedAddMonoid time] in
/-- **The assignment link on a fast `⊥` certificate**
(`commit_assign_neg_fast`, a `rcvHop`-row): from an index `N` at which the
correct `c` has sent a fast commit certificate for `⊥` at proposer `J`, and
an index `P` at which `j` participates or has declined, `j` has an entry
for `J` — or has finalized — by any `B` that bounds both parts of the
buffered window. This is the one assignment route a validator that declined
runs ([FixedSchedule.md](../../docs/FixedSchedule.md) §2.2), so its gate is
`Gated`. -/
theorem within_assigned_neg_fast (sch : Schedule view time) {r : TChorusRun thS thM time}
    (hTJ : TimedJustice sch r) (hab : NoAbandonBeforeFinalizing r.toLRun)
    {j : node} (hj : ¬ nset.is_byz j = true) {J : node} (hJ : thS.is_proposer J = true)
    {N P : Nat} {c : node} (hc : ¬ nset.is_byz c = true)
    (hq : (r.at' N).msg_commitqc_neg c J = true)
    (hP : (r.at' P).participating j = true ∨ (r.at' P).declined j = true) {B : time}
    (hB : r.bufWindow N (max N P) (sch.bound (rcvHop j c)) sch.δ ≤ B) :
    r.WithinFrom N B (fun st => AssignedOrDone st j J) := by
  mvba_inst
  have hq' := r.mono (P := fun st => st.msg_commitqc_neg c J = true)
    (fun k h => Chorus.msg_commitqc_neg.mono (r.steps k) c J h) hq
  exact r.withinFrom_of_bufferedFair
    (hTJ.rows (.commit_assign_neg_fast j J c) (rcvHop j c) rfl (fun h => h)) (le_max_left _ _) hB
    (fun _ _ h => Or.inr (Or.inl (commit_assign_neg_fast_effect h).1))
    (fun n hn _ hnot => ⟨hc, fun hg => enabled_commit_assign_neg_fast hj hg
      (fun h => hnot (Or.inr (Or.inr h))) hJ (hq' n hn)
      (fun m' h => hnot (Or.inl ⟨m', h⟩)) (fun h => hnot (Or.inr (Or.inl h)))⟩)
    (fun n hn _ hnot => ⟨r.mono (P := fun st => st.participating j = true ∨ st.declined j = true)
        (fun k hk => hk.imp (Chorus.participating.mono (r.steps k) j)
          (Chorus.declined.mono (r.steps k) j)) hP n (by omega),
      fun h => hnot (Or.inr (Or.inr (hab j hj n h)))⟩)

omit [IsOrderedAddMonoid time] in
/-- **The assignment link, from one sender** (`commit_assign_*`, a
`rcvHop`-row): from an index `N` at which `j`'s entry for proposer `J` has a
commitment proof sent by the correct `c`, and an index `P` at which `j`
participates, `j` has an entry for `J` — or has finalized — by any `B` that
bounds both parts of the buffered window: `ref N` plus the proof's hop (`Δ`
from another validator, `δ` when `c = j`, its own certificate) and
`ref (max N P) + δ` (the gate). The route is the one that reads the proof's
form. -/
theorem within_assigned_from (sch : Schedule view time) {r : TChorusRun thS thM time}
    (hTJ : TimedJustice sch r) (hab : NoAbandonBeforeFinalizing r.toLRun)
    {j : node} (hj : ¬ nset.is_byz j = true) {J : node} (hJ : thS.is_proposer J = true)
    {N P : Nat} {c : node} (hc : ¬ nset.is_byz c = true)
    (hproof : (∃ m, CertPos (mvba := Mvba.mvbaSafety thM) thS (r.at' N) c J m) ∨
      CertNeg (mvba := Mvba.mvbaSafety thM) thS (r.at' N) c J)
    (hP : (r.at' P).participating j = true) {B : time}
    (hB : r.bufWindow N (max N P) (sch.bound (rcvHop j c)) sch.δ ≤ B) :
    r.WithinFrom N B (fun st => AssignedOrDone st j J) := by
  mvba_inst
  have hact : ∀ n, max N P ≤ n → ¬ AssignedOrDone (r.at' n) j J → Active (r.at' n) j :=
    fun n hn hnot => ⟨r.mono (P := fun st => st.participating j = true)
        (fun k hk => Chorus.participating.mono (r.steps k) j hk) hP n (by omega),
      fun h => hnot (Or.inr (Or.inr (hab j hj n h)))⟩
  have hnc : ∀ n, ¬ AssignedOrDone (r.at' n) j J → ¬ (r.at' n).local_committed j = true :=
    fun _ hnot h => hnot (Or.inr (Or.inr h))
  have hnp : ∀ n, ¬ AssignedOrDone (r.at' n) j J → ∀ m', ¬ (r.at' n).local_committed_pos j J m' = true :=
    fun _ hnot m' h => hnot (Or.inl ⟨m', h⟩)
  have hnn : ∀ n, ¬ AssignedOrDone (r.at' n) j J → ¬ (r.at' n).local_committed_neg j J = true :=
    fun _ hnot h => hnot (Or.inr (Or.inl h))
  rcases hproof with ⟨m, hq | ⟨e, he, hme⟩ | ⟨cc, v, hmsg, hcert, hv, hb⟩⟩ |
      (hq | ⟨e, he, hme⟩ | ⟨cc, v, hmsg, hcert, hv, hb⟩)
  · have hq' := r.mono (P := fun st => st.msg_commitqc_pos c J m = true)
      (fun k h => Chorus.msg_commitqc_pos.mono (r.steps k) c J m h) hq
    exact r.withinFrom_of_bufferedFair
      (hTJ.rows (.commit_assign_pos_fast j J m c) (rcvHop j c) rfl (fun h => h)) (le_max_left _ _) hB
      (fun _ _ h => Or.inl ⟨m, (commit_assign_pos_fast_effect h).1⟩)
      (fun n hn _ hnot => ⟨hc, fun hg => enabled_commit_assign_pos_fast hj hg (hnc n hnot) hJ
        (hq' n hn) (hnp n hnot) (hnn n hnot)⟩)
      (fun n hn _ hnot => hact n hn hnot)
  · have he' := r.mono (P := fun st => st.msg_fbcommitqc c e = true)
      (fun k h => Chorus.msg_fbcommitqc.mono (r.steps k) c e h) he
    exact r.withinFrom_of_bufferedFair
      (hTJ.rows (.commit_assign_pos_fb j J m c e) (rcvHop j c) rfl (fun h => h)) (le_max_left _ _) hB
      (fun _ _ h => Or.inl ⟨m, (commit_assign_pos_fb_effect h).1⟩)
      (fun n hn _ hnot => ⟨hc, fun hg => enabled_commit_assign_pos_fb hj hg (hnc n hnot) hJ
        (he' n hn) hme (hnp n hnot) (hnn n hnot)⟩)
      (fun n hn _ hnot => hact n hn hnot)
  · have hall := r.mono (P := fun st => st.msg_mvba_cert c cc = true ∧
        (Mvba.mvbaSafety thM).certifies st.mvba_st j cc (thM.ent v) ∧
        ((¬ thS.mval_fb v J = true ∧ Chorus.vote_quorum_pos (nset := nset) (mvba := Mvba.mvbaSafety thM) J m thS st) ∨
          (thS.mval_fb v J = true ∧ Chorus.fb_quorum_pos (nset := nset) (mvba := Mvba.mvbaSafety thM) J m thS st ∧
            Chorus.fbcert (nset := nset) (mvba := Mvba.mvbaSafety thM) thS st)))
      (fun k ⟨h1, h2, h3⟩ => ⟨Chorus.msg_mvba_cert.mono (r.steps k) c cc h1,
        certifies_step (r.steps k) h2, bridge_pos_step (r.steps k) h3⟩) ⟨hmsg, Mvba.certifies_transfer thM _ c j cc _ hcert, hb⟩
    exact r.withinFrom_of_bufferedFair
      (hTJ.rows (.commit_assign_pos_mvba j J m c cc v) (rcvHop j c) rfl (fun h => h)) (le_max_left _ _) hB
      (fun _ _ h => Or.inl ⟨m, (commit_assign_pos_mvba_effect h).1⟩)
      (fun n hn _ hnot => ⟨hc, fun hg => enabled_commit_assign_pos_mvba hj hg (hnc n hnot) hJ
        (hall n hn).1 (hall n hn).2.1 hv (hall n hn).2.2 (hnp n hnot) (hnn n hnot)⟩)
      (fun n hn _ hnot => hact n hn hnot)
  · exact within_assigned_neg_fast sch hTJ hab hj hJ hc hq (Or.inl hP) hB
  · have he' := r.mono (P := fun st => st.msg_fbcommitqc c e = true)
      (fun k h => Chorus.msg_fbcommitqc.mono (r.steps k) c e h) he
    exact r.withinFrom_of_bufferedFair
      (hTJ.rows (.commit_assign_neg_fb j J c e) (rcvHop j c) rfl (fun h => h)) (le_max_left _ _) hB
      (fun _ _ h => Or.inr (Or.inl (commit_assign_neg_fb_effect h).1))
      (fun n hn _ hnot => ⟨hc, fun hg => enabled_commit_assign_neg_fb hj hg (hnc n hnot) hJ
        (he' n hn) hme (hnp n hnot) (hnn n hnot)⟩)
      (fun n hn _ hnot => hact n hn hnot)
  · have hall := r.mono (P := fun st => st.msg_mvba_cert c cc = true ∧
        (Mvba.mvbaSafety thM).certifies st.mvba_st j cc (thM.ent v) ∧
        (Chorus.vote_quorum_neg (nset := nset) (mvba := Mvba.mvbaSafety thM) J thS st ∨
          ((Chorus.fb_quorum_neg (nset := nset) (mvba := Mvba.mvbaSafety thM) J thS st ∨
            Chorus.equiv_evidence (nset := nset) (mvba := Mvba.mvbaSafety thM) J thS st) ∧
            Chorus.fbcert (nset := nset) (mvba := Mvba.mvbaSafety thM) thS st)))
      (fun k ⟨h1, h2, h3⟩ => ⟨Chorus.msg_mvba_cert.mono (r.steps k) c cc h1,
        certifies_step (r.steps k) h2, bridge_neg_step (r.steps k) h3⟩) ⟨hmsg, Mvba.certifies_transfer thM _ c j cc _ hcert, hb⟩
    exact r.withinFrom_of_bufferedFair
      (hTJ.rows (.commit_assign_neg_mvba j J c cc v) (rcvHop j c) rfl (fun h => h)) (le_max_left _ _) hB
      (fun _ _ h => Or.inr (Or.inl (commit_assign_neg_mvba_effect h).1))
      (fun n hn _ hnot => ⟨hc, fun hg => enabled_commit_assign_neg_mvba hj hg (hnc n hnot) hJ
        (hall n hn).1 (hall n hn).2.1 hv (hall n hn).2.2 (hnp n hnot) (hnn n hnot)⟩)
      (fun n hn _ hnot => hact n hn hnot)

/-- **The assignment link** (`commit_assign_*`, at most a `Δ`-row): as
`within_assigned_from`, from a proof of any correct sender, by any `B` that
bounds `ref N + Δ` (the proof's delivery) and `ref (max N P) + δ` (the
gate). -/
theorem within_assigned (sch : Schedule view time) {r : TChorusRun thS thM time}
    (hTJ : TimedJustice sch r) (hab : NoAbandonBeforeFinalizing r.toLRun)
    {j : node} (hj : ¬ nset.is_byz j = true) {J : node} (hJ : thS.is_proposer J = true)
    {N P : Nat}
    (hproof : (∃ m c, ¬ nset.is_byz c = true ∧
        CertPos (mvba := Mvba.mvbaSafety thM) thS (r.at' N) c J m) ∨
      (∃ c, ¬ nset.is_byz c = true ∧ CertNeg (mvba := Mvba.mvbaSafety thM) thS (r.at' N) c J))
    (hP : (r.at' P).participating j = true) {B : time}
    (hB : r.bufWindow N (max N P) sch.Δ sch.δ ≤ B) :
    r.WithinFrom N B (fun st => AssignedOrDone st j J) := by
  have hB' : ∀ c : node, r.bufWindow N (max N P) (sch.bound (rcvHop j c)) sch.δ ≤ B := fun c =>
    le_trans (max_le_max (add_le_add le_rfl (sch.bound_le_Δ _)) le_rfl) hB
  rcases hproof with ⟨m, c, hc, h⟩ | ⟨c, hc, h⟩
  · exact within_assigned_from sch hTJ hab hj hJ hc (Or.inl ⟨m, h⟩) hP (hB' c)
  · exact within_assigned_from sch hTJ hab hj hJ hc (Or.inr h) hP (hB' c)

omit [IsOrderedAddMonoid time] in
/-- **The finalization link** (`finalize_commit`, a `δ`-row): from an index
`N` at which `j` has an entry for every proposer, and an index `P` at which
it participates or has declined, `j` has finalized by any `B` bounding the
buffered window. -/
theorem within_finalized (sch : Schedule view time) {r : TChorusRun thS thM time}
    (hTJ : TimedJustice sch r) (hab : NoAbandonBeforeFinalizing r.toLRun)
    {j : node} (hj : ¬ nset.is_byz j = true) {N P : Nat}
    (hall : ∀ J, thS.is_proposer J = true →
      (∃ m, (r.at' N).local_committed_pos j J m = true) ∨ (r.at' N).local_committed_neg j J = true)
    (hP : (r.at' P).participating j = true ∨ (r.at' P).declined j = true) {B : time}
    (hB : r.bufWindow N (max N P) sch.δ sch.δ ≤ B) :
    r.WithinFrom N B (fun st => st.local_committed j = true) := by
  mvba_inst
  have hall' : ∀ n, N ≤ n → ∀ J, thS.is_proposer J = true →
      (∃ m, (r.at' n).local_committed_pos j J m = true) ∨ (r.at' n).local_committed_neg j J = true :=
    r.mono (P := fun st => ∀ J, thS.is_proposer J = true →
        (∃ m, st.local_committed_pos j J m = true) ∨ st.local_committed_neg j J = true)
      (fun k h J hJ => (h J hJ).imp (fun ⟨m, hm⟩ => ⟨m, Chorus.local_committed_pos.mono (r.steps k) j J m hm⟩)
        (Chorus.local_committed_neg.mono (r.steps k) j J)) hall
  refine r.withinFrom_of_bufferedFair
    (hTJ.rows (.finalize_commit j) .loc rfl (fun h => h)) (le_max_left _ _) hB
    (fun _ _ h => finalize_commit_effect h)
    (fun n hn _ hnot => ⟨trivial, fun hg => enabled_finalize_commit hj hg hnot (hall' n hn)⟩)
    (fun n hn _ hnot => ⟨r.mono (P := fun st => st.participating j = true ∨ st.declined j = true)
        (fun k hk => hk.imp (Chorus.participating.mono (r.steps k) j)
          (Chorus.declined.mono (r.steps k) j)) hP n (by omega),
      fun h => hnot (hab j hj n h)⟩)

/-- **Totality, from the gate.** A correct `i` has finalized at index `n`,
and at an index `P` the correct `j` participates — or `j` has declined and
`i` does not participate at `n`. With `u` a bound on `max(clk n, GST)`,
`Δ ≤ e` and `clk P ≤ u + e`, `j` finalizes by `u + e + 2δ`.

Every proposer's entry has a commitment proof from `n` on. If `j`
participates, each assignment fires on the proof of its form
(`proofs_of_finalized`, `within_assigned`). If `i` does not participate, it
committed `⊥` for every proposer on a fast commit certificate it
re-broadcast (`committed_pos_participating`, `committed_neg_fast_cert`),
and `j` takes each by `commit_assign_neg_fast`, the route a validator that
declined runs (`within_assigned_neg_fast`). Either way by `u + e + δ`, all
at one index (`withinFrom_forall`); then `finalize_commit` by `u + e + 2δ`
(`within_finalized`). At every step, a `j` that has already finalized is
done; otherwise it has not abandoned (C1), so its gate is open. -/
theorem totality_from [Fintype node] (sch : Schedule view time) {r : TChorusRun thS thM time}
    (hTJ : TimedJustice sch r) (hab : NoAbandonBeforeFinalizing r.toLRun)
    {n : Nat} {i : node} (hi : ¬ nset.is_byz i = true)
    (hci : (r.at' n).local_committed i = true)
    {j : node} (hj : ¬ nset.is_byz j = true) {P : Nat} {u e : time}
    (hu : r.ref n ≤ u) (he : sch.Δ ≤ e) (hPc : r.clk P ≤ u + e)
    (hP : (r.at' P).participating j = true ∨
      ((r.at' P).declined j = true ∧ ¬ (r.at' n).participating i = true)) :
    ∃ m, r.clk m ≤ u + e + sch.δ + sch.δ ∧ (r.at' m).local_committed j = true := by
  mvba_inst
  have hδ : 0 ≤ sch.δ := sch.mvba.δ_nonneg
  have he0 : 0 ≤ e := le_trans sch.mvba.Δ_pos.le he
  have hue : u ≤ u + e := le_add_of_nonneg_right he0
  have hgu : r.gst ≤ u := le_trans (r.gst_le_ref n) hu
  have hcu : r.clk n ≤ u := le_trans (r.clk_le_ref n) hu
  have hB1 : u + e ≤ u + e + sch.δ := le_add_of_nonneg_right hδ
  have hrefP : r.ref (max n P) ≤ u + e :=
    r.ref_le (r.clk_max_le' (le_trans hcu hue) hPc) (le_trans hgu hue)
  have hgate : (r.at' P).participating j = true ∨ (r.at' P).declined j = true :=
    hP.imp id And.left
  -- Every proposer's entry assigned (or `j` done) by `u + e + δ`.
  obtain ⟨N2, hN2, hc2, hall⟩ := r.withinFrom_forall
    (fun J st => thS.is_proposer J = true → AssignedOrDone st j J)
    (fun J k h hJ => (h hJ).step) n (u + e + sch.δ) (le_trans hcu (le_trans hue hB1))
    (Finset.univ : Finset node).toList
    (fun J _ => by
      by_cases hJ : thS.is_proposer J = true
      · have hk : r.WithinFrom n (u + e + sch.δ) (fun st => AssignedOrDone st j J) := by
          rcases hP with hP | ⟨hd, hnp⟩
          · exact within_assigned sch hTJ hab hj hJ
              (proofs_of_finalized r.toLRun hi hci J hJ) hP
              (r.bufWindow_le (le_trans (add_le_add hu he) hB1) (by gcongr))
          · have hneg : (r.at' n).msg_commitqc_neg i J = true := by
              rcases Chorus.reachable_local_committed_complete (r.reachable n) i ⟨hi, hci⟩ J hJ
                with ⟨M, hM⟩ | hN
              · exact absurd (Chorus.reachable_committed_pos_participating (r.reachable n)
                  i J M ⟨hi, hM⟩) hnp
              · exact (Chorus.reachable_committed_neg_fast_cert (r.reachable n) i J
                  ⟨hi, hN⟩).resolve_left hnp
            exact within_assigned_neg_fast sch hTJ hab hj hJ hi hneg (Or.inr hd)
              (r.bufWindow_le
                (le_trans (add_le_add hu (le_trans (sch.bound_le_Δ _) he)) hB1) (by gcongr))
        obtain ⟨k, hk, hck, hk'⟩ := hk
        exact ⟨k, hk, hck, fun _ => hk'⟩
      · exact ⟨n, le_rfl, le_trans hcu (le_trans hue hB1), fun h => absurd h hJ⟩)
  have hB2 : u + e + sch.δ ≤ u + e + sch.δ + sch.δ := le_add_of_nonneg_right hδ
  by_cases hdone : (r.at' N2).local_committed j = true
  · exact ⟨N2, le_trans hc2 hB2, hdone⟩
  · have hall2 : ∀ J, thS.is_proposer J = true →
        (∃ m, (r.at' N2).local_committed_pos j J m = true) ∨
          (r.at' N2).local_committed_neg j J = true := fun J hJ => by
      rcases hall J (by simp) hJ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hdone
    have hrefN2 : r.ref N2 ≤ u + e + sch.δ := r.ref_le hc2 (le_trans hgu (le_trans hue hB1))
    have hrefN2P : r.ref (max N2 P) ≤ u + e + sch.δ :=
      r.ref_le (r.clk_max_le' hc2 (le_trans hPc hB1)) (le_trans hgu (le_trans hue hB1))
    obtain ⟨k, -, hck, hk⟩ := within_finalized sch hTJ hab hj hall2 hgate
      (B := u + e + sch.δ + sch.δ)
      (r.bufWindow_le (by gcongr) (by gcongr))
    exact ⟨k, hck, hk⟩

/-- **`d_tot`-totality** (Proposition 4 (`prop:chorus-totality`)), in the tolerance-parametric
form: `TotalityClaim sch d` at every schedule and every tolerance `d`, over a
finite validator set. If a correct validator `i` finalizes at index `n`,
every correct validator `j` finalizes by `max(clk n, GST) + max(Δ, d) + 2δ`.

Write `u = max(clk n, GST)` and `e = max(Δ, d)`. `i` participates or has
declined at `n` (`committed_participating_or_declined`). If it participates,
`j` participates at some `P` with clock at most `u + d ≤ u + e`
(synchronized participation). If it does not, it has declined, and `j`
participates or has declined at such a `P` (synchronized declining). Either
way `totality_from` at the base `u`. -/
theorem totality [Fintype node] (sch : Schedule view time) (d : time) :
    TotalityClaim (nset := nset) sch d thS thM := by
  mvba_inst
  intro r hTJ hsync hdecl hab n i hi hci j hj
  set u := r.ref n with hu
  set e := max sch.Δ d with he
  have hbound : u + e + sch.δ + sch.δ = max (r.clk n) r.gst + sch.dtot d := by
    simp only [hu, he, Schedule.dtot, Ltot, TLRun.ref, two_nsmul, add_assoc]
  have key : ∃ P, r.clk P ≤ u + e ∧ ((r.at' P).participating j = true ∨
      ((r.at' P).declined j = true ∧ ¬ (r.at' n).participating i = true)) := by
    by_cases hpi : (r.at' n).participating i = true
    · obtain ⟨P, hPc, hP⟩ := hsync n i hi hpi j hj
      exact ⟨P, le_trans hPc (add_le_add_right (le_max_right _ _) _), Or.inl hP⟩
    · obtain ⟨P, hPc, hP⟩ := hdecl n i hi
        ((Chorus.reachable_committed_participating_or_declined (r.reachable n) i
          ⟨hi, hci⟩).resolve_left hpi) j hj
      exact ⟨P, le_trans hPc (add_le_add_right (le_max_right _ _) _),
        hP.imp id (fun h => ⟨h, hpi⟩)⟩
  obtain ⟨P, hPc, hP⟩ := key
  obtain ⟨m, hm, hc⟩ := totality_from sch hTJ hab hi hci hj le_rfl (le_max_left _ _) hPc hP
  exact ⟨m, by rw [← hbound]; exact hm, hc⟩

/-- **The paper's `d_tot = Δ`** (Proposition 4 (`prop:chorus-totality`)): at `δ = 0` and the
paper's tolerance `d = Δ` (Δ-synchronized participation and declining), once a correct
validator finalizes at clock `c`, every correct validator finalizes by
`max(c, GST) + Δ`. `totality` at `d = Δ`, read through `Ltot_paper`. -/
theorem totality_paper [Fintype node] (sch : Schedule view time) (hδ0 : sch.δ = 0)
    (r : TChorusRun thS thM time) (hTJ : TimedJustice sch r)
    (hsync : SyncParticipationWithin sch.Δ r) (hdecl : SyncDecliningWithin sch.Δ r)
    (hab : NoAbandonBeforeFinalizing r.toLRun)
    (n : Nat) (i : node) (hi : ¬ nset.is_byz i = true) (hc : (r.at' n).local_committed i = true)
    (j : node) (hj : ¬ nset.is_byz j = true) :
    ∃ m, r.clk m ≤ max (r.clk n) r.gst + sch.Δ ∧ (r.at' m).local_committed j = true := by
  have h := totality (nset := nset) sch sch.Δ r hTJ hsync hdecl hab n i hi hc j hj
  have hd : sch.dtot sch.Δ = sch.Δ := by
    simp only [Schedule.dtot]; rw [hδ0]; exact Ltot_paper sch.Δ
  rwa [hd] at h

end Totality

end Chorus

/-! ## The pinned trust base

The standard Lean trio and nothing else — no `sorryAx`. -/

/--
info: 'Cadence.TLRun.withinFrom_of_bufferedFair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cadence.TLRun.withinFrom_of_bufferedFair

/--
info: 'Chorus.totality_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.totality_from

/--
info: 'Chorus.totality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.totality

/--
info: 'Chorus.totality_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Chorus.totality_paper
