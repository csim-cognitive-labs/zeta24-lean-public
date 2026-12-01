/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round26B1ATGrammarPartition

/-!
# Tour 26-B2/B3 (M.55) — décomposition cobord de `aT`

Mission M.55 §7. `docs/Strategie_Fondatrice_Recherche_RH.md` §7.2 (as corrected) is the
mathematical authority for the scope of this file.

The Tour 19 identity `transformation_conditioned_increment_decomposition` already proves,
for every `n ≥ 2`, that `Tmode (n+1) − Tmode n` decomposes EXACTLY into an arithmetic
innovation term (lift, cross term, `-log p_n`) plus a grammatical coboundary
`φ(s_{n+1}) − φ(s_n)` bounded in `[0,1]`. Since `Tmode (n+1) − Tmode n = aT n`
(`T_increment_eq_gap_residual`), this is EXACTLY the requested rewriting of `aT`: no new
grammar, no new decomposition, only a restatement in terms of `aT` and an isolation of the
non-coboundary residual as the sole carrier of unbounded growth.
-/

noncomputable section

namespace RhGap

/-! ## 1. `aT` rewritten as complete innovation plus bounded grammatical coboundary -/

/-- **`aT_eq_completeInnovation_add_coboundary` (mission §7 target).** For `n ≥ 2`, `aT n`
decomposes exactly as the arithmetic innovation `6k + 3·cross(τ) − log p_n` (lift `k`,
cross term, `-log p_n`, the realized transformation `τ`) plus the bounded grammatical
coboundary `φ(s_{n+1}) − φ(s_n)` (`φ = grammarPotentialV2 ∈ {0,1}`). Direct transport of
`transformation_conditioned_increment_decomposition` (Tour 19) via
`T_increment_eq_gap_residual` (`Tmode (n+1) − Tmode n = aT n`) — no new decomposition. -/
theorem aT_eq_completeInnovation_add_coboundary {n : ℕ} (hn : 2 ≤ n) :
    ∃ (τ : Transform6) (k : ℤ),
      transformOf (p n % 6) (p (n + 1) % 6) = τ ∧
      aT n =
        (6 * (k : ℝ) + 3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) - Real.log (p n))
          + ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) - (grammarPotentialV2 (p n % 6) : ℝ)) := by
  obtain ⟨τ, k, hτ, heq⟩ := transformation_conditioned_increment_decomposition hn
  refine ⟨τ, k, hτ, ?_⟩
  have hT : Tmode (n + 1) - Tmode n = aT n := by
    unfold aT; exact T_increment_eq_gap_residual (by omega)
  rw [← hT]
  exact heq

/-- The bounded coboundary factor alone, isolated as its own named quantity for reuse:
`grammarPotentialV2 (p n % 6)`, always in `[0,1]`. -/
theorem grammarPotentialV2_prime_mem_zero_one (n : ℕ) :
    (0 : ℝ) ≤ (grammarPotentialV2 (p n % 6) : ℝ) ∧ (grammarPotentialV2 (p n % 6) : ℝ) ≤ 1 := by
  unfold grammarPotentialV2
  split_ifs <;> norm_num

/-- **The non-coboundary residual isolated (§7 target, `identification du résidu
non-cobord`).** For `n ≥ 2`, `aT n` minus the bounded coboundary term is EXACTLY the
arithmetic innovation `6k + 3·cross(τ) − log p_n`: the unique quantity that can carry
unbounded growth, since the coboundary itself is bounded by `path_coboundary_bound_v2`
along any finite path. -/
theorem aT_sub_coboundary_eq_innovation {n : ℕ} (hn : 2 ≤ n) :
    ∃ (τ : Transform6) (k : ℤ),
      transformOf (p n % 6) (p (n + 1) % 6) = τ ∧
      aT n - ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) - (grammarPotentialV2 (p n % 6) : ℝ))
        = 6 * (k : ℝ) + 3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) - Real.log (p n) := by
  obtain ⟨τ, k, hτ, heq⟩ := aT_eq_completeInnovation_add_coboundary hn
  exact ⟨τ, k, hτ, by linarith [heq]⟩

end RhGap

#print axioms RhGap.aT_eq_completeInnovation_add_coboundary
#print axioms RhGap.grammarPotentialV2_prime_mem_zero_one
#print axioms RhGap.aT_sub_coboundary_eq_innovation
