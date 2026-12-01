/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import RHV2Fresh.Zeta.ZeroDomain

/-!
# RHV2 Fresh: indexed tower orbit

This module constructs the complete zero-only tower orbit of an upper
non-trivial zeta zero.  Integer addresses and natural shifts remain explicit
coordinates throughout.
-/

namespace RHV2Fresh

/-- Tangential phase of the tower carried by an upper non-trivial zeta zero. -/
noncomputable def rTowerPhase (zZero : TUpperNonTrivialZetaZero) : ℝ :=
  Real.arctan (rZeroHeight zZero.1 / rZeroRadialPosition zZero.1)

/-- Tangential phase measured in half-turns. -/
noncomputable def rTowerReducedPhase (zZero : TUpperNonTrivialZetaZero) : ℝ :=
  rTowerPhase zZero / Real.pi

/-- Half-rotation density determined by the height of the source zero. -/
noncomputable def rTowerDensity (zZero : TUpperNonTrivialZetaZero) : ℝ :=
  rZeroHeight zZero.1 / Real.pi

/-- Logarithmic incidence at the explicit integer address `kAddress`. -/
noncomputable def rTowerLogIncidence
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) : ℝ :=
  (rTowerPhase zZero + (kAddress : ℝ) * Real.pi) /
    rZeroHeight zZero.1

/-- Positive real incidence corresponding to an explicit integer address. -/
noncomputable def rTowerIncidence
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) : ℝ :=
  Real.exp (rTowerLogIncidence zZero kAddress)

/-- A tower state contains only its source member and its integer address. -/
structure TTowerState where
  sourceZero : TUpperNonTrivialZetaZero
  address : ℤ

/-- The tower radial coordinate is positive because the source is a genuine
non-trivial zeta zero. -/
theorem thm_towerRadialPosition_positive
    (zZero : TUpperNonTrivialZetaZero) :
    0 < rZeroRadialPosition zZero.1 :=
  lem_nonTrivialZetaZero_realPartPositive zZero.1

/-- The tower height is positive because its source is on the upper branch. -/
theorem thm_towerHeight_positive (zZero : TUpperNonTrivialZetaZero) :
    0 < rZeroHeight zZero.1 :=
  lem_upperNonTrivialZetaZero_heightPositive zZero

/-- The tangential phase is strictly positive. -/
theorem thm_rTowerPhase_positive (zZero : TUpperNonTrivialZetaZero) :
    0 < rTowerPhase zZero := by
  rw [rTowerPhase, Real.arctan_pos]
  exact div_pos (thm_towerHeight_positive zZero)
    (thm_towerRadialPosition_positive zZero)

/-- The tangential phase lies below `π / 2`. -/
theorem thm_rTowerPhase_lt_piDivTwo (zZero : TUpperNonTrivialZetaZero) :
    rTowerPhase zZero < Real.pi / 2 := by
  exact Real.arctan_lt_pi_div_two _

/-- In particular, the tangential phase lies below `π`. -/
theorem thm_rTowerPhase_lt_pi (zZero : TUpperNonTrivialZetaZero) :
    rTowerPhase zZero < Real.pi := by
  linarith [thm_rTowerPhase_lt_piDivTwo zZero, Real.pi_pos]

/-- The half-rotation density is strictly positive. -/
theorem thm_rTowerDensity_positive (zZero : TUpperNonTrivialZetaZero) :
    0 < rTowerDensity zZero := by
  exact div_pos (thm_towerHeight_positive zZero) Real.pi_pos

/-- Exact displacement by an explicit natural number of half-rotations. -/
theorem thm_rTowerLogIncidence_shift
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) (nShift : ℕ) :
    rTowerLogIncidence zZero (kAddress + (nShift : ℤ)) -
        rTowerLogIncidence zZero kAddress =
      (nShift : ℝ) * Real.pi / rZeroHeight zZero.1 := by
  rw [rTowerLogIncidence, rTowerLogIncidence, Int.cast_add, Int.cast_natCast]
  field_simp [(thm_towerHeight_positive zZero).ne']
  ring

/-- A nonzero explicit shift moves strictly forward in logarithmic position. -/
theorem thm_rTowerLogIncidence_shift_positive
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) (nShift : ℕ)
    (hShift : 0 < nShift) :
    0 < rTowerLogIncidence zZero (kAddress + (nShift : ℤ)) -
      rTowerLogIncidence zZero kAddress := by
  rw [thm_rTowerLogIncidence_shift]
  exact div_pos (mul_pos (by exact_mod_cast hShift) Real.pi_pos)
    (thm_towerHeight_positive zZero)

/-- The next integer address is separated by exactly `π / T`. -/
theorem thm_rTowerLogIncidence_successor
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLogIncidence zZero (kAddress + 1) -
        rTowerLogIncidence zZero kAddress =
      Real.pi / rZeroHeight zZero.1 := by
  simpa using thm_rTowerLogIncidence_shift zZero kAddress 1

/-- Logarithmic incidences are strictly ordered by their integer addresses. -/
theorem thm_rTowerLogIncidence_strictOrder
    (zZero : TUpperNonTrivialZetaZero) {kLeft kRight : ℤ}
    (hAddress : kLeft < kRight) :
    rTowerLogIncidence zZero kLeft < rTowerLogIncidence zZero kRight := by
  have hAddressReal : (kLeft : ℝ) < (kRight : ℝ) := by
    exact_mod_cast hAddress
  have hScaled : (kLeft : ℝ) * Real.pi < (kRight : ℝ) * Real.pi :=
    mul_lt_mul_of_pos_right hAddressReal Real.pi_pos
  rw [rTowerLogIncidence, rTowerLogIncidence]
  exact (div_lt_div_iff_of_pos_right (thm_towerHeight_positive zZero)).2
    (by simpa [add_comm] using
      add_lt_add_left hScaled (rTowerPhase zZero))

/-- Every real incidence is strictly positive. -/
theorem thm_rTowerIncidence_positive
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    0 < rTowerIncidence zZero kAddress := by
  exact Real.exp_pos _

/-- Real incidences are strictly ordered by their integer addresses. -/
theorem thm_rTowerIncidence_strictOrder
    (zZero : TUpperNonTrivialZetaZero) {kLeft kRight : ℤ}
    (hAddress : kLeft < kRight) :
    rTowerIncidence zZero kLeft < rTowerIncidence zZero kRight := by
  rw [rTowerIncidence, rTowerIncidence, Real.exp_lt_exp]
  exact thm_rTowerLogIncidence_strictOrder zZero hAddress

/-- Tower states are determined exactly by source member and integer address. -/
@[ext]
theorem TTowerState.ext
    {sLeft sRight : TTowerState}
    (hSource : sLeft.sourceZero = sRight.sourceZero)
    (hAddress : sLeft.address = sRight.address) :
    sLeft = sRight := by
  cases sLeft
  cases sRight
  simp_all

/-- Construct the state at an explicit address of a given source member. -/
def tTowerState (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    TTowerState :=
  ⟨zZero, kAddress⟩

/-- State construction preserves the exact source zero member. -/
theorem thm_tTowerState_sourceZero
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    (tTowerState zZero kAddress).sourceZero = zZero :=
  rfl

/-- State construction preserves the exact integer address. -/
theorem thm_tTowerState_address
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    (tTowerState zZero kAddress).address = kAddress :=
  rfl

end RHV2Fresh
