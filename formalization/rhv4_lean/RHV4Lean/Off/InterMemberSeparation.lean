/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Bridge.InterMemberProgression
import RHV4Lean.Off.ExactMirrorDisplacement

namespace RHV4Lean
open RHV3Lean

theorem thm_sameHeight_interMemberSeparation_exact
    (z w : TUpperNonTrivialZetaZero)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    |(trueTowerOf w).logIncidence k - (trueTowerOf z).logIncidence k| =
      interMemberLogSeparation z w := by
  unfold interMemberLogSeparation
  rw [(trueTowerOf w).logIncidence_eq, (trueTowerOf z).logIncidence_eq,
    (trueTowerOf w).logIncidence_eq, (trueTowerOf z).logIncidence_eq, hHeight]
  congr 1
  ring

theorem thm_sameHeight_interMemberSeparation_lt_halfStep
    (z w : TUpperNonTrivialZetaZero)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1) :
    interMemberLogSeparation z w < Real.pi / (2 * rZeroHeight z.1) := by
  have hz := Real.arctan_pos.mpr (div_pos (thm_trueMember_height_positive z) (thm_zeroRadialPosition_positive z.1))
  have hw := Real.arctan_pos.mpr (div_pos (thm_trueMember_height_positive w) (thm_zeroRadialPosition_positive w.1))
  have hzu := Real.arctan_lt_pi_div_two (rZeroHeight z.1 / rZeroRadialPosition z.1)
  have hwu := Real.arctan_lt_pi_div_two (rZeroHeight w.1 / rZeroRadialPosition w.1)
  rw [hHeight] at hw hwu
  have hband : |Real.arctan (rZeroHeight z.1 / rZeroRadialPosition w.1) -
      Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1)| < Real.pi / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  unfold interMemberLogSeparation
  rw [(trueTowerOf w).logIncidence_eq, (trueTowerOf z).logIncidence_eq,
    thm_trueTower_phase, thm_trueTower_phase, hHeight]
  simp only [Int.cast_zero, zero_mul, add_zero, ← sub_div, abs_div,
    abs_of_pos (thm_trueMember_height_positive z)]
  calc
    _ < (Real.pi / 2) / rZeroHeight z.1 := div_lt_div_of_pos_right hband z.2
    _ = _ := by ring

theorem thm_sameHeight_interMemberSeparation_lt_fullStep
    (z w : TUpperNonTrivialZetaZero)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1) :
    interMemberLogSeparation z w < Real.pi / rZeroHeight z.1 := by
  have h := thm_sameHeight_interMemberSeparation_lt_halfStep z w hHeight
  have hpos := div_pos Real.pi_pos (thm_trueMember_height_positive z)
  have he : Real.pi / (2 * rZeroHeight z.1) = (Real.pi / rZeroHeight z.1) / 2 := by ring
  rw [he] at h
  linarith

theorem thm_mirror_interMemberSeparation (z : TUpperNonTrivialZetaZero) :
    interMemberLogSeparation z (zUpperMirrorZero z) = |mirrorPhaseDisplacement z| := by
  unfold interMemberLogSeparation
  rw [thm_mirror_sameStage_displacement_exact]

end RHV4Lean
