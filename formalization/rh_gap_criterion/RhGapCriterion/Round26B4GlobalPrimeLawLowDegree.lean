/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26B4GlobalPrimeLawVonMangoldt

namespace RhGapCriterion

noncomputable section

/-!
# Low-degree expansion of the finite prime-side route

The numerical candidate uses index four as its finite base. This module removes
all recursive notation from that base and exposes the exact cubic and quartic
polynomials that must be controlled.
-/

@[simp] theorem recursiveLaguerreL_two (x : ℝ) :
    recursiveLaguerreL 2 x = 1 - 2 * x + x ^ 2 / 2 := by
  simp [recursiveLaguerreL, recursiveLaguerreState]
  ring

@[simp] theorem recursiveLaguerreP_three (x : ℝ) :
    recursiveLaguerreP 3 x = 3 - 3 * x + x ^ 2 / 2 := by
  simp [recursiveLaguerreP, recursiveLaguerreL, recursiveLaguerreState]
  ring

@[simp] theorem recursiveLaguerreL_three (x : ℝ) :
    recursiveLaguerreL 3 x =
      1 - 3 * x + (3 / 2 : ℝ) * x ^ 2 - x ^ 3 / 6 := by
  simp [recursiveLaguerreL, recursiveLaguerreP, recursiveLaguerreState]
  ring

@[simp] theorem recursiveLaguerreP_four (x : ℝ) :
    recursiveLaguerreP 4 x =
      4 - 6 * x + 2 * x ^ 2 - x ^ 3 / 6 := by
  simp [recursiveLaguerreP, recursiveLaguerreL, recursiveLaguerreState]
  ring

@[simp] theorem recursiveLaguerreL_four (x : ℝ) :
    recursiveLaguerreL 4 x =
      1 - 4 * x + 3 * x ^ 2 - (2 / 3 : ℝ) * x ^ 3 + x ^ 4 / 24 := by
  simp [recursiveLaguerreL, recursiveLaguerreP, recursiveLaguerreState]
  ring

/-- Exact expanded formula for the finite index-four von Mangoldt score. -/
theorem finitePrimeLaguerreScore_four_eq (trend : ℕ → ℝ) (N : ℕ) :
    finitePrimeLaguerreScore trend 4 N
      = trend 4 -
        (Finset.sum (Finset.Icc 1 N) (fun m =>
          primeLaguerreWeight m *
            (4 - 6 * primeLaguerrePosition m
              + 2 * primeLaguerrePosition m ^ 2
              - primeLaguerrePosition m ^ 3 / 6))
          + (1 - 4 * Real.log (N : ℝ)
              + 3 * Real.log (N : ℝ) ^ 2
              - (2 / 3 : ℝ) * Real.log (N : ℝ) ^ 3
              + Real.log (N : ℝ) ^ 4 / 24)
          - 1) := by
  rw [finitePrimeLaguerreScore_eq]
  simp [primeLaguerrePosition]

/-- Exact expanded kernel in the monotonicity step starting at index four. -/
theorem finitePrimeLaguerreScore_five_sub_four (trend : ℕ → ℝ) (N : ℕ) :
    finitePrimeLaguerreScore trend 5 N
        - finitePrimeLaguerreScore trend 4 N
      = (trend 5 - trend 4)
        - Finset.sum (Finset.Icc 1 N) (fun m =>
            primeLaguerreWeight m *
              (1 - 4 * primeLaguerrePosition m
                + 3 * primeLaguerrePosition m ^ 2
                - (2 / 3 : ℝ) * primeLaguerrePosition m ^ 3
                + primeLaguerrePosition m ^ 4 / 24))
        + Real.log (N : ℝ) / 5 *
            recursiveLaguerreP 5 (Real.log (N : ℝ)) := by
  rw [finitePrimeLaguerreScore_succ_sub]
  simp

/-- The base-four obligation is exactly one explicit cubic von Mangoldt sum plus
one explicit quartic boundary polynomial. -/
theorem finitePrimeLaguerreScore_four_nonneg_iff (trend : ℕ → ℝ) (N : ℕ) :
    0 ≤ finitePrimeLaguerreScore trend 4 N ↔
      Finset.sum (Finset.Icc 1 N) (fun m =>
          primeLaguerreWeight m *
            (4 - 6 * primeLaguerrePosition m
              + 2 * primeLaguerrePosition m ^ 2
              - primeLaguerrePosition m ^ 3 / 6))
        + (1 - 4 * Real.log (N : ℝ)
            + 3 * Real.log (N : ℝ) ^ 2
            - (2 / 3 : ℝ) * Real.log (N : ℝ) ^ 3
            + Real.log (N : ℝ) ^ 4 / 24)
        - 1 ≤ trend 4 := by
  rw [finitePrimeLaguerreScore_four_eq]
  exact sub_nonneg

end

end RhGapCriterion
