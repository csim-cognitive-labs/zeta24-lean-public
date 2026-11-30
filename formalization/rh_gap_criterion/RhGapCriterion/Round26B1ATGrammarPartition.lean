/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round26ACorrectedBridge

/-!
# Tour 26-B1 (M.55) — partition grammaticale exacte de l'énergie d'injection `aT`

Mission M.55 §6. `docs/Strategie_Fondatrice_Recherche_RH.md` §7.2 (as corrected) is the
mathematical authority for the scope of this file.

`normalizedATWindowEnergy` is a plain weighted sum of squares (not the bilinear
`VTkernel`/`energyTerm` Gram form that `normalizedRWindowEnergy` uses), so its grammar
partition is by the single realized `Transform6` state at each index — not by a pair of
states. This reuses `transformOf` (Tour 19, `TransformDecomposition.lean`) verbatim: no new
grammar, no new classifier.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## 1. Single-state grammar classifier for the `aT`-window energy -/

/-- **Grammar class contribution to `normalizedATWindowEnergy` (§6 target).** The same
per-piece sum as `normalizedATWindowEnergy`, restricted to indices `j` whose realized
transition `transformOf (p (j+1) % 6) (p (j+2) % 6)` lies in a single `Transform6` fiber. -/
noncomputable def normalizedATClassEnergy (r U : ℝ) (τ : Transform6) : ℝ :=
  Real.exp (-2 * U) *
    ∑ j ∈ (Finset.range (canonicalTHorizon U)).filter
        (fun j => transformOf (p (j + 1) % 6) (p (j + 1 + 1) % 6) = τ),
      gramWindowWeight r U j * (aT (j + 1)) ^ 2

/-- **`normalizedATWindowEnergy_eq_sum_grammar_classes` (§6 terminal).** Exact partition of
the normalized `aT`-window energy into the sum, over the four `Transform6` grammar classes,
of the class energy. Direct instance of `Finset.sum_fiberwise` (no new classifier, no new
grammar, no cross-term introduced). -/
theorem normalizedATWindowEnergy_eq_sum_grammar_classes (r U : ℝ) :
    ∑ τ : Transform6, normalizedATClassEnergy r U τ = normalizedATWindowEnergy r U := by
  unfold normalizedATClassEnergy normalizedATWindowEnergy
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_fiberwise (Finset.range (canonicalTHorizon U))
    (fun j => transformOf (p (j + 1) % 6) (p (j + 1 + 1) % 6))
    (fun j => gramWindowWeight r U j * (aT (j + 1)) ^ 2)

theorem normalizedATClassEnergy_nonneg {r : ℝ} (hr : 1 ≤ r) (U : ℝ) (τ : Transform6) :
    0 ≤ normalizedATClassEnergy r U τ := by
  unfold normalizedATClassEnergy
  apply mul_nonneg (Real.exp_pos _).le
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (gramWindowWeight_nonneg hr U j) (sq_nonneg _)

end RhGap

#print axioms RhGap.normalizedATWindowEnergy_eq_sum_grammar_classes
#print axioms RhGap.normalizedATClassEnergy_nonneg
