/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.TowerOfTrueZero

/-!
F18: exact displacement of two authentic Towers at the same integer stage.
All proofs below use only the analytic zero/mirror/Tower parents, not a
grammatical bridge. In particular, separation is not a bound on travel.
-/

namespace RHV5Fresh
open RHV3Lean

noncomputable def mirrorPhaseDisplacement (z : TUpperNonTrivialZetaZero) : ℝ :=
  (Real.arctan (rZeroHeight z.1 / (1 - rZeroRadialPosition z.1)) -
    Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1)) / rZeroHeight z.1

theorem thm_mirror_sameStage_displacement_exact
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    (trueTowerOf (zUpperMirrorZero z)).logIncidence k -
      (trueTowerOf z).logIncidence k = mirrorPhaseDisplacement z := by
  rw [(trueTowerOf (zUpperMirrorZero z)).logIncidence_eq,
    (trueTowerOf z).logIncidence_eq,
    thm_trueTower_phase, thm_trueTower_phase]
  change (Real.arctan (rZeroHeight (zMirrorZero z.1) /
      rZeroRadialPosition (zMirrorZero z.1)) + (k : ℝ) * Real.pi) /
      rZeroHeight (zMirrorZero z.1) - _ = _
  rw [thm_mirror_sameHeight, thm_mirror_radialPosition]
  unfold mirrorPhaseDisplacement
  ring

theorem thm_off_mirrorPhaseDisplacement_ne_zero
    (z : TUpperNonTrivialZetaZero)
    (hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    mirrorPhaseDisplacement z ≠ 0 := by
  have hT := thm_trueMember_height_positive z
  have hb := thm_zeroRadialPosition_positive z.1
  have hb' : 0 < 1 - rZeroRadialPosition z.1 :=
    sub_pos.mpr (thm_zeroRadialPosition_lt_one z.1)
  intro h
  have he := (div_eq_zero_iff).mp h
  rcases he with he | he
  · have hr := Real.arctan_inj.mp (sub_eq_zero.mp he)
    have hc := (div_eq_div_iff hb'.ne' hb.ne').mp hr
    have := mul_left_cancel₀ hT.ne' hc
    apply hOff
    linarith
  · exact hT.ne' he

theorem thm_off_mirrorPhaseDisplacement_abs_pos
    (z : TUpperNonTrivialZetaZero)
    (hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    0 < |mirrorPhaseDisplacement z| :=
  abs_pos.mpr (thm_off_mirrorPhaseDisplacement_ne_zero z hOff)

theorem thm_mirrorPhaseDisplacement_abs_lt_halfStep
    (z : TUpperNonTrivialZetaZero) :
    |mirrorPhaseDisplacement z| < Real.pi / (2 * rZeroHeight z.1) := by
  have hT := thm_trueMember_height_positive z
  have hp := Real.arctan_pos.mpr
    (div_pos hT (thm_zeroRadialPosition_positive z.1))
  have hmp := Real.arctan_pos.mpr
    (div_pos hT (sub_pos.mpr (thm_zeroRadialPosition_lt_one z.1)))
  have hu := Real.arctan_lt_pi_div_two
    (rZeroHeight z.1 / rZeroRadialPosition z.1)
  have hmu := Real.arctan_lt_pi_div_two
    (rZeroHeight z.1 / (1 - rZeroRadialPosition z.1))
  have hband : |Real.arctan (rZeroHeight z.1 / (1 - rZeroRadialPosition z.1)) -
      Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1)| < Real.pi / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  unfold mirrorPhaseDisplacement
  rw [abs_div, abs_of_pos hT]
  calc
    _ < (Real.pi / 2) / rZeroHeight z.1 := div_lt_div_of_pos_right hband hT
    _ = _ := by ring

theorem thm_mirrorPhaseDisplacement_lt_fullStep
    (z : TUpperNonTrivialZetaZero) :
    |mirrorPhaseDisplacement z| < Real.pi / rZeroHeight z.1 := by
  have hq : 0 < Real.pi / rZeroHeight z.1 :=
    div_pos Real.pi_pos (thm_trueMember_height_positive z)
  have hhalf := thm_mirrorPhaseDisplacement_abs_lt_halfStep z
  have he : Real.pi / (2 * rZeroHeight z.1) =
      (Real.pi / rZeroHeight z.1) / 2 := by ring
  rw [he] at hhalf
  linarith

theorem thm_off_mirrorPhaseDisplacement_lt_fullStep
    (z : TUpperNonTrivialZetaZero)
    (_hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    |mirrorPhaseDisplacement z| < Real.pi / rZeroHeight z.1 :=
  thm_mirrorPhaseDisplacement_lt_fullStep z

theorem mirrorHeightGapZero (z : TUpperNonTrivialZetaZero) :
    rZeroHeight (zUpperMirrorZero z).1 - rZeroHeight z.1 = 0 := by
  exact sub_eq_zero.mpr (thm_mirror_sameHeight z.1)

/-- The authentic mirror retains its full internal step, even though its
same-stage separation from the source is smaller than half that step. -/
theorem thm_mirror_full_internal_step_and_small_separation
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    (Real.log ((trueTowerOf (zUpperMirrorZero z)).incidence (k + 1)) -
      Real.log ((trueTowerOf (zUpperMirrorZero z)).incidence k) =
        Real.pi / rZeroHeight z.1) ∧
    |mirrorPhaseDisplacement z| < Real.pi / (2 * rZeroHeight z.1) := by
  constructor
  · simpa only [zUpperMirrorZero, thm_mirror_sameHeight] using
      thm_trueTower_consecutive_width (zUpperMirrorZero z) k
  · exact thm_mirrorPhaseDisplacement_abs_lt_halfStep z

/-- A proposed cap of the mirror's internal travel by the same-stage
separation is false. This is an obstruction to that inference, not to RH. -/
theorem thm_mirror_internal_step_not_bounded_by_separation
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    ¬ (Real.log ((trueTowerOf (zUpperMirrorZero z)).incidence (k + 1)) -
      Real.log ((trueTowerOf (zUpperMirrorZero z)).incidence k) ≤
        |mirrorPhaseDisplacement z|) := by
  rw [(thm_mirror_full_internal_step_and_small_separation z k).1]
  exact not_le.mpr (thm_mirrorPhaseDisplacement_lt_fullStep z)

/-- Corresponding mirror cells overlap strictly in logarithmic coordinates.
This statement concerns real intervals only; it has no prime-count conclusion. -/
theorem thm_mirror_sameStage_cells_overlap
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    max ((trueTowerOf z).logIncidence k)
        ((trueTowerOf (zUpperMirrorZero z)).logIncidence k) <
      min ((trueTowerOf z).logIncidence (k + 1))
        ((trueTowerOf (zUpperMirrorZero z)).logIncidence (k + 1)) := by
  have hz := thm_trueTower_consecutive_width z k
  have hm := (thm_mirror_full_internal_step_and_small_separation z k).1
  simp only [(trueTowerOf z).incidence_eq, Real.log_exp] at hz
  simp only [(trueTowerOf (zUpperMirrorZero z)).incidence_eq, Real.log_exp] at hm
  have hd := thm_mirror_sameStage_displacement_exact z k
  have hb := abs_lt.mp (thm_mirrorPhaseDisplacement_lt_fullStep z)
  have hq := div_pos Real.pi_pos (thm_trueMember_height_positive z)
  rw [max_lt_iff, lt_min_iff, lt_min_iff]
  constructor <;> constructor <;> linarith

end RHV5Fresh
