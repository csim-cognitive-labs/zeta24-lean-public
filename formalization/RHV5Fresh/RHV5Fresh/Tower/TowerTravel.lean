/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.TrueTowerState

/-!
# RHV4 tower travel

This module is prime-free.  It records the continuous contact coordinates,
the integer address equation, the eliminated travel coordinate, and the
general same-height shift with its phase term left visible.
-/

namespace RHV5Fresh

open RHV3Lean

noncomputable def towerPhase (beta T : ℝ) : ℝ :=
  Real.arctan (T / beta)

noncomputable def logIncidence (beta T : ℝ) (k : ℤ) : ℝ :=
  (towerPhase beta T + (k : ℝ) * Real.pi) / T

noncomputable def fullStepQuantum (T : ℝ) : ℝ := Real.pi / T

structure TowerLogCoordinates where
  logLeft : ℝ
  logRight : ℝ

namespace TowerLogCoordinates

noncomputable def width (S : TowerLogCoordinates) : ℝ :=
  S.logRight - S.logLeft

noncomputable def midpoint (S : TowerLogCoordinates) : ℝ :=
  S.logLeft + S.width / 2

theorem thm_logRight_eq_logLeft_add_width (S : TowerLogCoordinates) :
    S.logRight = S.logLeft + S.width := by
  unfold width
  ring

theorem thm_midpoint_eq_average (S : TowerLogCoordinates) :
    S.midpoint = (S.logLeft + S.logRight) / 2 := by
  unfold midpoint width
  ring

end TowerLogCoordinates

noncomputable def towerLogCoordinates
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    TowerLogCoordinates where
  logLeft := Real.log S.contactMinus
  logRight := Real.log S.contactPlus

theorem thm_authenticCoordinates_width
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    (towerLogCoordinates S).width = Real.pi / rZeroHeight z.1 := by
  exact S.consecutive_width

theorem thm_widthVariation_of_quantum
    {Tearlier Tlater deltaEarlier deltaLater : ℝ}
    (hEarlier : deltaEarlier = Real.pi / Tearlier)
    (hLater : deltaLater = Real.pi / Tlater) :
    deltaLater - deltaEarlier =
      Real.pi * (1 / Tlater - 1 / Tearlier) := by
  rw [hEarlier, hLater]
  ring

theorem thm_midpointVariation
    (earlier later : TowerLogCoordinates) :
    later.midpoint - earlier.midpoint =
      (later.logLeft - earlier.logLeft) +
        (1 / 2 : ℝ) * (later.width - earlier.width) := by
  unfold TowerLogCoordinates.midpoint
  ring

theorem thm_logRightVariation
    (earlier later : TowerLogCoordinates) :
    later.logRight - earlier.logRight =
      (later.logLeft - earlier.logLeft) +
        (later.width - earlier.width) := by
  rw [earlier.thm_logRight_eq_logLeft_add_width,
    later.thm_logRight_eq_logLeft_add_width]
  ring

/-- Eliminating both address equations produces the exact integer travel
coordinate `q = kLater-kEarlier`; no prime occurs in the statement. -/
theorem thm_towerTravel_q_formula
    {betaEarlier TEarlier logCEarlier betaLater TLater logCLater : ℝ}
    (kEarlier kLater : ℤ)
    (hEarlier : TEarlier * logCEarlier - towerPhase betaEarlier TEarlier =
      (kEarlier : ℝ) * Real.pi)
    (hLater : TLater * logCLater - towerPhase betaLater TLater =
      (kLater : ℝ) * Real.pi) :
    (((TLater * logCLater - towerPhase betaLater TLater) -
        (TEarlier * logCEarlier - towerPhase betaEarlier TEarlier)) /
      Real.pi) = ((kLater - kEarlier : ℤ) : ℝ) := by
  rw [hEarlier, hLater]
  push_cast
  field_simp [ne_of_gt Real.pi_pos]

theorem thm_consecutiveTowerIncidence_logDisplacement
    {beta T : ℝ} (hT : T ≠ 0) (k : ℤ) :
    logIncidence beta T (k + 1) - logIncidence beta T k =
      Real.pi / T := by
  unfold logIncidence
  push_cast
  field_simp
  ring

/-- At common height the phase variation is retained.  In particular, the
integer difference being one is not enough to erase this term. -/
theorem thm_sameHeight_generalShift
    {beta₁ beta₂ T : ℝ} (hT : T ≠ 0) (k₁ k₂ : ℤ) :
    logIncidence beta₂ T k₂ - logIncidence beta₁ T k₁ =
      (towerPhase beta₂ T - towerPhase beta₁ T +
        (((k₂ - k₁ : ℤ) : ℝ) * Real.pi)) / T := by
  unfold logIncidence
  push_cast
  field_simp
  ring

end RHV5Fresh
