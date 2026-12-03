import Cadence.Chorus
import Cadence.ProofPrelude

/-! # `Chorus` proofs — action `decline`

Scaffolded by `#gen_proof_files Chorus`; yours to edit. Proves every
registered VC of `decline` cross-file from the module's persisted VC registry
(`veil.gen.vcRegistry`), persists them as kernel-checked theorems in this
file's olean, and emits the per-action preservation lemma consumed by
[Certify.lean](../Certify.lean)'s `#gen_composition`.

Manual cells go on `#prove_vc Chorus decline <property> by <tac>` lines
*before* the `#prove_action` — it consumes them as-is after a statement
check. Solver options are read in this file at tactic runtime (no
`#gen_spec` capture applies on the cross-file path); `veil.smt.trust
false` is written out below, and the shared blocks from
[ProofPrelude.lean](../../ProofPrelude.lean) record what each of the other options is
for. -/

open Veil Chorus

-- The no-trusted-solver rule ([README.md](../../../README.md)) stays written out per proof file so
-- it remains greppable; the shared blocks below are defined and documented
-- in [ProofPrelude.lean](../../ProofPrelude.lean).
set_option veil.smt.trust false
veil_proof_options
veil_large_clump_budgets

namespace Chorus.Proofs

/- Written out: the solver took over 10 s on this cell locally, and `vote`'s
cell for the same property varies up to the budget on CI's runner
([Vote.lean](Vote.lean)). `decline` signs only `⊥` entries, so the
post-state's premise `no_equivocation` gives the pre-state's, and the
pre-state invariant is the goal: no positive signature changes. -/
#prove_vc Chorus decline fb_neg_qv_no_pos_quorum by
  unveil_local
  veil_inv_have h_old := fb_neg_qv_no_pos_quorum
  intro _hbyz _hpart _hab _hph _hnv hne1 hne2 hne3 hnie R J QV q M hR haux hq
  have hne2' : ∀ r j m, st.msg_vote_pos_sig r j m = true → st.msg_vote_neg_sig r j = false := by
    intro r j m h
    have hn := hne2 r j m h
    cases hneg : st.msg_vote_neg_sig r j
    · rfl
    · exfalso; apply hn; split
      · rename_i hir; subst hir; exact Or.inl hneg
      · exact hneg
  exact h_old hne1 hne2' hne3 hnie R J QV q M hR haux hq

#prove_action Chorus decline

end Chorus.Proofs
