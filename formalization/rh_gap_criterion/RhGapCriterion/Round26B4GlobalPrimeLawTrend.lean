/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import RhGapCriterion.Round26B4GlobalPrimeLawVonMangoldt

namespace RhGapCriterion

noncomputable section

/-!
# Exact archimedean trend for the finite Li/Laguerre route

This is the finite expression audited numerically in Tour 10Q. It contains only
standard constants and zeta values at positive integers. No RH hypothesis is
used in its definition.
-/

/-- The exact finite trend accompanying the regularized von Mangoldt sum. -/
def liArchimedeanTrend (n : ℕ) : ℝ :=
  1 - (n : ℝ) / 2 *
      (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant)
    + Finset.sum (Finset.Icc 2 n) (fun j =>
        (-1 : ℝ) ^ j * (n.choose j : ℝ)
          * (1 - ((2 : ℝ)⁻¹) ^ j)
          * (riemannZeta (j : ℂ)).re)

/-- Fully concrete finite prime-side score. -/
def canonicalFinitePrimeLaguerreScore (n N : ℕ) : ℝ :=
  finitePrimeLaguerreScore liArchimedeanTrend n N

/-- Exact expansion of the fully concrete score. -/
theorem canonicalFinitePrimeLaguerreScore_eq (n N : ℕ) :
    canonicalFinitePrimeLaguerreScore n N
      = liArchimedeanTrend n -
        (Finset.sum (Finset.Icc 1 N) (fun m =>
            primeLaguerreWeight m *
              recursiveLaguerreP n (primeLaguerrePosition m))
          + recursiveLaguerreL n (Real.log (N : ℝ)) - 1) := by
  exact finitePrimeLaguerreScore_eq liArchimedeanTrend n N

/-- Exact successive-index identity with no abstract parameter remaining. -/
theorem canonicalFinitePrimeLaguerreScore_succ_sub (n N : ℕ) :
    canonicalFinitePrimeLaguerreScore (n + 1) N
        - canonicalFinitePrimeLaguerreScore n N
      = (liArchimedeanTrend (n + 1) - liArchimedeanTrend n)
        - Finset.sum (Finset.Icc 1 N) (fun m =>
            primeLaguerreWeight m *
              recursiveLaguerreL n (primeLaguerrePosition m))
        + Real.log (N : ℝ) / ((n + 1 : ℕ) : ℝ) *
            recursiveLaguerreP (n + 1) (Real.log (N : ℝ)) := by
  exact finitePrimeLaguerreScore_succ_sub liArchimedeanTrend n N

/-- First exact universal obligation observed by the finite campaign. -/
def PrimeLaguerreBaseFour : Prop :=
  ∀ N, 2 ≤ N → 0 ≤ canonicalFinitePrimeLaguerreScore 4 N

/-- Second exact universal obligation observed by the finite campaign. -/
def PrimeLaguerreDomination : Prop :=
  ∀ N n, 2 ≤ N → 4 ≤ n →
    Finset.sum (Finset.Icc 1 N) (fun m =>
        primeLaguerreWeight m *
          recursiveLaguerreL n (primeLaguerrePosition m))
      ≤ (liArchimedeanTrend (n + 1) - liArchimedeanTrend n)
        + Real.log (N : ℝ) / ((n + 1 : ℕ) : ℝ) *
            recursiveLaguerreP (n + 1) (Real.log (N : ℝ))

/-- The two finite obligations plus the independently required limit identity
imply nonnegativity of every limiting coefficient from index four onward. -/
theorem canonicalPrimeLaguerreLimit_nonneg
    (a : ℕ → ℝ)
    (hfour : PrimeLaguerreBaseFour)
    (hdom : PrimeLaguerreDomination)
    (hlim : ∀ n, Filter.Tendsto
      (fun N => canonicalFinitePrimeLaguerreScore n N)
      Filter.atTop (nhds (a n))) :
    ∀ n, 4 ≤ n → 0 ≤ a n := by
  exact primeLaguerreLimit_nonneg_from_base_four_and_domination
    liArchimedeanTrend a hfour hdom hlim

end

end RhGapCriterion
