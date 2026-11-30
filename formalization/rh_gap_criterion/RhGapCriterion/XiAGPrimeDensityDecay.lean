/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.XiAGBudgetAndDensityBridge
import Mathlib.NumberTheory.Chebyshev

/-!
# Rigorous prime-density decay for the Xi A/G bridge

Mathlib's Chebyshev upper bound is already sufficient to prove that the concrete real-valued
density `π(⌊x⌋₊) / x` tends to zero from above.  No claim about pointwise prime-gap monotonicity
is made, and no connection from this density to an A/G boundary degree is asserted here.
-/

noncomputable section

namespace RhGap

/-- The concrete prime-density function used by the abstract decay interface. -/
def primeDensity (x : ℝ) : ℝ :=
  (Nat.primeCounting ⌊x⌋₊ : ℝ) / x

/-- Chebyshev's asymptotic upper bound implies `π(⌊x⌋₊) / x → 0` in the one-sided epsilon
form required by `DecaysToZeroAtInfinity`. -/
theorem primeDensity_decaysToZeroAtInfinity :
    DecaysToZeroAtInfinity primeDensity := by
  intro ε hε
  let K : ℝ := Real.log 4 + 1
  have hK : 0 < K := by
    dsimp [K]
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hcount : ∀ᶠ x : ℝ in Filter.atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ K * x / Real.log x := by
    simpa [K] using (Chebyshev.eventually_primeCounting_le (ε := (1 : ℝ)) (by norm_num))
  have hlog : ∀ᶠ x : ℝ in Filter.atTop, K / ε < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (K / ε))
  have hevent : ∀ᶠ x : ℝ in Filter.atTop, primeDensity x < ε := by
    filter_upwards [hcount, hlog, Filter.eventually_gt_atTop (1 : ℝ)] with x hxcount hxlog hxone
    have hxpos : 0 < x := lt_trans (by norm_num) hxone
    have hlogpos : 0 < Real.log x := Real.log_pos hxone
    have hdensity_le : primeDensity x ≤ K / Real.log x := by
      rw [primeDensity, div_le_iff₀ hxpos]
      calc
        (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ K * x / Real.log x := hxcount
        _ = (K / Real.log x) * x := by ring
    have hKlog_lt : K / Real.log x < ε := by
      rw [div_lt_iff₀ hlogpos]
      have hmul := mul_lt_mul_of_pos_left hxlog hε
      calc
        K = ε * (K / ε) := by field_simp
        _ < ε * Real.log x := hmul
    exact lt_of_le_of_lt hdensity_le hKlog_lt
  rcases (Filter.eventually_atTop.1 hevent) with ⟨X, hX⟩
  exact ⟨X, fun x hx => hX x hx⟩

/-- The abstract scaling theorem instantiated with the rigorous concrete prime density. -/
theorem scaled_primeDensity_eventually_lt_one
    (C : ℝ) (hC : 0 < C) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → C * primeDensity x < 1 :=
  scaled_density_eventually_lt_one primeDensity C hC primeDensity_decaysToZeroAtInfinity

#print axioms RhGap.primeDensity_decaysToZeroAtInfinity
#print axioms RhGap.scaled_primeDensity_eventually_lt_one

end RhGap
