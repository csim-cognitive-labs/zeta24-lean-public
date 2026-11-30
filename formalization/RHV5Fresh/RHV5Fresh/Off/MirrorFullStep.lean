/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.TowerTravel
import RHV3Lean.Objects.OffMirrorDifferenceBands

/-!
# Mirror displacement and the full-step obstruction

This file is purely analytic.  No prime, rank, event, or localization enters
the proof that a mirror displacement equal to a full Tower step is central.
-/

namespace RHV5Fresh

open RHV3Lean

theorem thm_towerPhase_positive
    {beta T : ℝ} (hbeta : 0 < beta) (hT : 0 < T) :
    0 < towerPhase beta T := by
  exact Real.arctan_pos.mpr (div_pos hT hbeta)

theorem thm_towerPhase_lt_piDivTwo (beta T : ℝ) :
    towerPhase beta T < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

theorem thm_offMirror_radialPosition (zOff : TOffCriticalLineUpperZero) :
    rZeroRadialPosition (offMirrorUpperMember zOff).1 =
      1 - rZeroRadialPosition (offOriginalUpperMember zOff).1 := by
  exact thm_mirror_radialPosition (offOriginalUpperMember zOff).1

/-- Historical same-stage formula, now stated directly in RHV4 coordinates. -/
theorem thm_offMirrorSameStage_logShift
    {beta T : ℝ} (k : ℤ) :
    logIncidence (1 - beta) T k - logIncidence beta T k =
      (towerPhase (1 - beta) T - towerPhase beta T) / T := by
  by_cases hT : T = 0
  · subst T
    simp [logIncidence]
  · simpa using thm_sameHeight_generalShift hT k k (beta₁ := beta)
      (beta₂ := 1 - beta)

/-- The existing RHV3 phase-band theorem, transported without the historical
same-stage scientific premise. -/
theorem thm_offMirrorPhaseGap_abs_lt_piDivTwo
    (zOff : TOffCriticalLineUpperZero) :
    |towerPhase (1 - rZeroRadialPosition (offOriginalUpperMember zOff).1)
        (rZeroHeight (offOriginalUpperMember zOff).1) -
      towerPhase (rZeroRadialPosition (offOriginalUpperMember zOff).1)
        (rZeroHeight (offOriginalUpperMember zOff).1)| < Real.pi / 2 := by
  have h := thm_mirrorPhaseGap_abs_lt_piDivTwo zOff
  change
    |towerPhase (rZeroRadialPosition (offMirrorUpperMember zOff).1)
          (rZeroHeight (offMirrorUpperMember zOff).1) -
        towerPhase (rZeroRadialPosition (offOriginalUpperMember zOff).1)
          (rZeroHeight (offOriginalUpperMember zOff).1)| < Real.pi / 2 at h
  rw [thm_offMirror_sameHeight, thm_offMirror_radialPosition] at h
  exact h

theorem thm_offMirrorSameStage_abs_shift_lt_halfStep
    (zOff : TOffCriticalLineUpperZero) (k : ℤ) :
    0 < |logIncidence
          (1 - rZeroRadialPosition (offOriginalUpperMember zOff).1)
          (rZeroHeight (offOriginalUpperMember zOff).1) k -
        logIncidence
          (rZeroRadialPosition (offOriginalUpperMember zOff).1)
          (rZeroHeight (offOriginalUpperMember zOff).1) k| ∧
      |logIncidence
          (1 - rZeroRadialPosition (offOriginalUpperMember zOff).1)
          (rZeroHeight (offOriginalUpperMember zOff).1) k -
        logIncidence
          (rZeroRadialPosition (offOriginalUpperMember zOff).1)
          (rZeroHeight (offOriginalUpperMember zOff).1) k| <
        Real.pi / (2 * rZeroHeight (offOriginalUpperMember zOff).1) := by
  let beta := rZeroRadialPosition (offOriginalUpperMember zOff).1
  let T := rZeroHeight (offOriginalUpperMember zOff).1
  have hT : 0 < T := thm_upperZeroHeight_positive _
  have hPhaseNe : towerPhase (1 - beta) T ≠ towerPhase beta T := by
    have h := Ne.symm (thm_offPhase_ne zOff)
    change towerPhase (rZeroRadialPosition (offMirrorUpperMember zOff).1)
        (rZeroHeight (offMirrorUpperMember zOff).1) ≠
      towerPhase (rZeroRadialPosition (offOriginalUpperMember zOff).1)
        (rZeroHeight (offOriginalUpperMember zOff).1) at h
    rw [thm_offMirror_sameHeight, thm_offMirror_radialPosition] at h
    exact h
  have hPhaseBand : |towerPhase (1 - beta) T - towerPhase beta T| <
      Real.pi / 2 := by
    simpa [beta, T] using thm_offMirrorPhaseGap_abs_lt_piDivTwo zOff
  rw [thm_offMirrorSameStage_logShift (beta := beta) (T := T) k, abs_div,
    abs_of_pos hT]
  constructor
  · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hPhaseNe)) hT
  · calc
      |towerPhase (1 - beta) T - towerPhase beta T| / T <
          (Real.pi / 2) / T := div_lt_div_of_pos_right hPhaseBand hT
      _ = Real.pi / (2 * T) := by ring

/-- A mirror shift can equal one complete Tower step only on the critical
line.  The integer-stage conclusion is forced by the open half-pi phase band. -/
theorem thm_mirrorShift_eq_fullStep_implies_beta_half
    {beta T : ℝ}
    (hbeta0 : 0 < beta)
    (hbeta1 : beta < 1)
    (hT : 0 < T)
    (k kMirror : ℤ)
    (hStep :
      (towerPhase (1 - beta) T - towerPhase beta T +
        (((kMirror - k : ℤ) : ℝ) * Real.pi)) / T =
          Real.pi / T) :
    beta = (1 : ℝ) / 2 := by
  have hOneSub : 0 < 1 - beta := sub_pos.mpr hbeta1
  have hPhaseOrigPos : 0 < towerPhase beta T :=
    thm_towerPhase_positive hbeta0 hT
  have hPhaseMirrorPos : 0 < towerPhase (1 - beta) T :=
    thm_towerPhase_positive hOneSub hT
  have hPhaseOrigLt : towerPhase beta T < Real.pi / 2 :=
    thm_towerPhase_lt_piDivTwo beta T
  have hPhaseMirrorLt : towerPhase (1 - beta) T < Real.pi / 2 :=
    thm_towerPhase_lt_piDivTwo (1 - beta) T
  have hStepNumerator :
      towerPhase (1 - beta) T - towerPhase beta T +
          (((kMirror - k : ℤ) : ℝ) * Real.pi) = Real.pi :=
    (div_left_inj' hT.ne').mp hStep
  have hCastLower : (0 : ℝ) < ((kMirror - k : ℤ) : ℝ) := by
    nlinarith [Real.pi_pos]
  have hCastUpper : ((kMirror - k : ℤ) : ℝ) < 2 := by
    nlinarith [Real.pi_pos]
  have hIntLower : (0 : ℤ) < kMirror - k := by exact_mod_cast hCastLower
  have hIntUpper : kMirror - k < (2 : ℤ) := by exact_mod_cast hCastUpper
  have hAddress : kMirror - k = 1 := by omega
  have hPhaseEq : towerPhase (1 - beta) T = towerPhase beta T := by
    rw [hAddress] at hStepNumerator
    norm_num at hStepNumerator
    linarith
  have hRatioEq : T / (1 - beta) = T / beta := by
    exact Real.arctan_inj.mp hPhaseEq
  have hCross : T * beta = T * (1 - beta) :=
    (div_eq_div_iff hOneSub.ne' hbeta0.ne').mp hRatioEq
  have hBetaEq : beta = 1 - beta :=
    mul_left_cancel₀ hT.ne' hCross
  linarith

theorem thm_offMirrorShift_ne_fullStep
    (zOff : TOffCriticalLineUpperZero) (k kMirror : ℤ) :
    (towerPhase
          (1 - rZeroRadialPosition (offOriginalUpperMember zOff).1)
          (rZeroHeight (offOriginalUpperMember zOff).1) -
        towerPhase
          (rZeroRadialPosition (offOriginalUpperMember zOff).1)
          (rZeroHeight (offOriginalUpperMember zOff).1) +
        (((kMirror - k : ℤ) : ℝ) * Real.pi)) /
          rZeroHeight (offOriginalUpperMember zOff).1 ≠
      Real.pi / rZeroHeight (offOriginalUpperMember zOff).1 := by
  intro hStep
  exact zOff.2 (thm_mirrorShift_eq_fullStep_implies_beta_half
    (thm_zeroRadialPosition_positive _)
    (thm_zeroRadialPosition_lt_one _)
    (thm_upperZeroHeight_positive _)
    k kMirror hStep)

end RHV5Fresh
