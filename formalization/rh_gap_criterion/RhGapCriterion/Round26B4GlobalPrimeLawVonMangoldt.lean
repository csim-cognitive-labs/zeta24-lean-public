/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ExplicitFormulaBridge
import RhGapCriterion.Round26B4GlobalPrimeLawRecursiveLaguerre

namespace RhGapCriterion

noncomputable section

/-!
# Concrete finite von Mangoldt score

This module replaces the abstract weights and positions by the exact prime-side
objects used in the Tour 10Q arithmetic formula:

* weight `Λ(m) / m`;
* position `log m`;
* all integers `1 ≤ m ≤ N`, with automatic support on prime powers.
-/

/-- Exact normalized von Mangoldt weight. -/
def primeLaguerreWeight (m : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt m / (m : ℝ)

/-- Exact logarithmic position of an integer event. -/
def primeLaguerrePosition (m : ℕ) : ℝ :=
  Real.log (m : ℝ)

/-- The normalized von Mangoldt weights are nonnegative. -/
theorem primeLaguerreWeight_nonneg (m : ℕ) : 0 ≤ primeLaguerreWeight m := by
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg m)

/-- Finite global score on the complete von Mangoldt history through `N`. -/
def finitePrimeLaguerreScore (trend : ℕ → ℝ) (n N : ℕ) : ℝ :=
  finiteRegularizedScore (Finset.Icc 1 N)
    primeLaguerreWeight primeLaguerrePosition trend
    recursiveLaguerreP recursiveLaguerreL n (Real.log (N : ℝ))

/-- Definition expanded as the exact finite arithmetic expression. -/
theorem finitePrimeLaguerreScore_eq (trend : ℕ → ℝ) (n N : ℕ) :
    finitePrimeLaguerreScore trend n N
      = trend n -
        (Finset.sum (Finset.Icc 1 N) (fun m =>
            primeLaguerreWeight m *
              recursiveLaguerreP n (primeLaguerrePosition m))
          + recursiveLaguerreL n (Real.log (N : ℝ)) - 1) := by
  rfl

/-- Terms outside the prime powers vanish exactly; no prime-power correction is omitted. -/
theorem finitePrimeLaguerreSum_eq_primePower_filter (n N : ℕ) :
    Finset.sum (Finset.Icc 1 N) (fun m =>
        primeLaguerreWeight m * recursiveLaguerreP n (primeLaguerrePosition m))
      = Finset.sum ((Finset.Icc 1 N).filter IsPrimePow) (fun m =>
        primeLaguerreWeight m * recursiveLaguerreP n (primeLaguerrePosition m)) := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro m hm hnot
  have hpp : ¬ IsPrimePow m := by
    intro hp
    exact hnot (Finset.mem_filter.mpr ⟨hm, hp⟩)
  rw [primeLaguerreWeight,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  simp

/-- Exact increment formula for the concrete finite prime-side score. -/
theorem finitePrimeLaguerreScore_succ_sub (trend : ℕ → ℝ) (n N : ℕ) :
    finitePrimeLaguerreScore trend (n + 1) N
        - finitePrimeLaguerreScore trend n N
      = (trend (n + 1) - trend n)
        - Finset.sum (Finset.Icc 1 N) (fun m =>
            primeLaguerreWeight m *
              recursiveLaguerreL n (primeLaguerrePosition m))
        + Real.log (N : ℝ) / ((n + 1 : ℕ) : ℝ) *
            recursiveLaguerreP (n + 1) (Real.log (N : ℝ)) := by
  exact recursiveLaguerreScore_succ_sub
    (Finset.Icc 1 N) primeLaguerreWeight primeLaguerrePosition
    trend n (Real.log (N : ℝ))

/-- The one exact inequality whose proof would establish finite monotonicity at `(n,N)`. -/
theorem finitePrimeLaguerreScore_mono_of_domination
    (trend : ℕ → ℝ) (n N : ℕ)
    (hdom :
      Finset.sum (Finset.Icc 1 N) (fun m =>
          primeLaguerreWeight m *
            recursiveLaguerreL n (primeLaguerrePosition m))
        ≤ (trend (n + 1) - trend n)
          + Real.log (N : ℝ) / ((n + 1 : ℕ) : ℝ) *
              recursiveLaguerreP (n + 1) (Real.log (N : ℝ))) :
    finitePrimeLaguerreScore trend n N
      ≤ finitePrimeLaguerreScore trend (n + 1) N := by
  exact recursiveLaguerreScore_mono_of_domination
    (Finset.Icc 1 N) primeLaguerreWeight primeLaguerrePosition
    trend n (Real.log (N : ℝ)) hdom

/-- Abstract closure for all indices at least four, stated on the concrete prime
score. The finite inequalities are required only from cutoff `N = 2`, which is
exactly the domain surviving the exhaustive finite audit. -/
theorem primeLaguerreLimit_nonneg_from_base_four_and_domination
    (trend a : ℕ → ℝ)
    (hfour : ∀ N, 2 ≤ N → 0 ≤ finitePrimeLaguerreScore trend 4 N)
    (hdom : ∀ N n, 2 ≤ N → 4 ≤ n →
      Finset.sum (Finset.Icc 1 N) (fun m =>
          primeLaguerreWeight m *
            recursiveLaguerreL n (primeLaguerrePosition m))
        ≤ (trend (n + 1) - trend n)
          + Real.log (N : ℝ) / ((n + 1 : ℕ) : ℝ) *
              recursiveLaguerreP (n + 1) (Real.log (N : ℝ)))
    (hlim : ∀ n, Filter.Tendsto
      (fun N => finitePrimeLaguerreScore trend n N)
      Filter.atTop (nhds (a n))) :
    ∀ n, 4 ≤ n → 0 ≤ a n := by
  apply limit_nonneg_from_eventual_finite_four_and_mono
    (fun n N => finitePrimeLaguerreScore trend n N) a
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    exact hfour N hN
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    intro n hn
    exact finitePrimeLaguerreScore_mono_of_domination trend n N
      (hdom N n hN hn)
  · exact hlim

end

end RhGapCriterion
