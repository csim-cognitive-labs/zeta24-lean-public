/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Tower.TowerOfTrueZero

/-!
The angular quantum comes from tangent periodicity. The logarithmic quantum
comes from dividing the angular coordinate by the genuine member's height.
This module has no grammatical or pending-premise import.
-/

namespace RHV4Lean
open RHV3Lean

theorem thm_tangent_angular_period (theta : ℝ) :
    Real.tan (theta + Real.pi) = Real.tan theta := Real.tan_add_pi theta

theorem thm_trueTower_angularCoordinate
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    rZeroHeight z.1 * Real.log ((trueTowerOf z).incidence k) =
      (trueTowerOf z).phase + (k : ℝ) * Real.pi := by
  rw [(trueTowerOf z).incidence_eq, Real.log_exp,
    (trueTowerOf z).logIncidence_eq]
  field_simp [ne_of_gt (thm_trueMember_height_positive z)]

theorem thm_trueTower_tangent_contact
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.tan (rZeroHeight z.1 * Real.log ((trueTowerOf z).incidence k)) =
      rZeroHeight z.1 / rZeroRadialPosition z.1 := by
  rw [thm_trueTower_angularCoordinate, Real.tan_add_int_mul_pi,
    thm_trueTower_phase, Real.tan_arctan]

theorem thm_trueTower_logQuantum_to_angularQuantum
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    rZeroHeight z.1 *
      (Real.log ((trueTowerOf z).incidence (k + 1)) -
        Real.log ((trueTowerOf z).incidence k)) = Real.pi := by
  rw [mul_sub, thm_trueTower_angularCoordinate, thm_trueTower_angularCoordinate]
  push_cast
  ring

theorem thm_trueTower_quantum_decreases_with_height
    (z w : TUpperNonTrivialZetaZero)
    (hHeight : rZeroHeight z.1 < rZeroHeight w.1) :
    Real.pi / rZeroHeight w.1 < Real.pi / rZeroHeight z.1 :=
  div_lt_div_of_pos_left Real.pi_pos (thm_trueMember_height_positive z) hHeight

end RHV4Lean
