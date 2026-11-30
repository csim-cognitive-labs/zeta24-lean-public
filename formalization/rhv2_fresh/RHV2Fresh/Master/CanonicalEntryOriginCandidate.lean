/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Tower.Core

/-!
# RHV2 Fresh — origin-normalized entry candidate

STATUS = CANDIDATE / NOT_ACTIVE_ROUTE
SCIENTIFIC_PURPOSE = test the mathematical refinement §49.1
MASTER_EQUALITY_PROVED = false

This module studies the zero-only normalization A = 1 on the positive
algebraic axis. It does not define the canonical RHV2 occurrence and it says
nothing about the terminal span m.

Because 0 < phi(rho) < pi, address -1 lies to the left of x = 1 and address 0
lies to its right. Hence 0 is the least integer address whose incidence is
strictly greater than 1.

This is a geometric theorem, not a hard-coded selector. Whether this
normalization is the master's actual entry event must still be checked against
the complete state, Delta kappa, and the zero-only terminal criterion.
-/

namespace RHV2Fresh

/-- The incidence immediately before address 0 lies left of the multiplicative
origin x = 1. -/
theorem thm_originCandidate_incidence_negOne_lt_one
    (zZero : TUpperNonTrivialZetaZero) :
    rTowerIncidence zZero (-1) < 1 := by
  rw [rTowerIncidence, ← Real.exp_zero, Real.exp_lt_exp]
  rw [rTowerLogIncidence, div_lt_iff₀ (thm_towerHeight_positive zZero)]
  norm_num
  exact thm_rTowerPhase_lt_pi zZero

/-- Address 0 lies strictly right of the multiplicative origin x = 1. -/
theorem thm_originCandidate_one_lt_incidence_zero
    (zZero : TUpperNonTrivialZetaZero) :
    1 < rTowerIncidence zZero 0 := by
  rw [rTowerIncidence, ← Real.exp_zero, Real.exp_lt_exp]
  rw [rTowerLogIncidence]
  norm_num
  exact div_pos (thm_rTowerPhase_positive zZero)
    (thm_towerHeight_positive zZero)

/-- Any address whose incidence lies strictly right of 1 is nonnegative. -/
theorem thm_originCandidate_nonnegative_of_one_lt_incidence
    (zZero : TUpperNonTrivialZetaZero) (k : ℤ)
    (hInc : 1 < rTowerIncidence zZero k) :
    0 ≤ k := by
  by_contra hNot
  have hkNeg : k < 0 := lt_of_not_ge hNot
  have hkLe : k ≤ -1 := by omega
  have hIncLe :
      rTowerIncidence zZero k ≤ rTowerIncidence zZero (-1) := by
    rcases lt_or_eq_of_le hkLe with hLt | hEq
    · exact (thm_rTowerIncidence_strictOrder zZero hLt).le
    · rw [hEq]
  have hBefore := thm_originCandidate_incidence_negOne_lt_one zZero
  linarith

/-- Address 0 is therefore the least integer address strictly to the right of
the intrinsic multiplicative origin x = 1. -/
theorem thm_originCandidate_zero_is_least_address_after_one
    (zZero : TUpperNonTrivialZetaZero) :
    1 < rTowerIncidence zZero 0 ∧
      ∀ k : ℤ, 1 < rTowerIncidence zZero k → 0 ≤ k :=
  ⟨thm_originCandidate_one_lt_incidence_zero zZero,
    thm_originCandidate_nonnegative_of_one_lt_incidence zZero⟩

end RHV2Fresh
