/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Tower.Geometry

/-!
# RHV2 Fresh: branch-safe inversion of certified tower contacts

The recovered coordinates are computed from the oriented contacts and the
positive span.  The source member is used only to certify that these computed
coordinates are exact.  The integer winding remains explicit until tangent
periodicity is applied.
-/

namespace RHV2Fresh

/-- Height computed from the positive span and the difference of contact logs. -/
noncomputable def TCompositeTowerCell.recoveredHeight
    (cell : TCompositeTowerCell) : ℝ :=
  (cell.span : ℝ) * Real.pi /
    (Real.log cell.right - Real.log cell.left)

/-- Radial position computed from the recovered height and left contact. -/
noncomputable def TCompositeTowerCell.recoveredRadialPosition
    (cell : TCompositeTowerCell) : ℝ :=
  cell.recoveredHeight /
    Real.tan (cell.recoveredHeight * Real.log cell.left)

/-- The logarithm of the left contact is its certified log-incidence. -/
theorem thm_compositeTowerCell_log_left_eq_logIncidence
    (cell : TCompositeTowerCell) :
    Real.log cell.left =
      rTowerLogIncidence cell.sourceZero cell.startAddress := by
  simp [TCompositeTowerCell.left, rTowerIncidence]

/-- The logarithm of the right contact is its shifted log-incidence. -/
theorem thm_compositeTowerCell_log_right_eq_logIncidence
    (cell : TCompositeTowerCell) :
    Real.log cell.right =
      rTowerLogIncidence cell.sourceZero
        (cell.startAddress + (cell.span : ℤ)) := by
  simp [TCompositeTowerCell.right, rTowerIncidence]

/-- The difference of the two contact logs is the logarithmic diameter. -/
theorem thm_compositeTowerCell_log_contact_difference_eq_logDiameter
    (cell : TCompositeTowerCell) :
    Real.log cell.right - Real.log cell.left = cell.logDiameter := by
  rw [TCompositeTowerCell.logDiameter, Real.log_div
    (ne_of_gt (thm_compositeTowerCell_right_positive cell))
    (ne_of_gt (thm_compositeTowerCell_left_positive cell))]

/-- The height denominator is exactly the positive logarithmic diameter. -/
theorem thm_compositeTowerCell_recoveredHeight_denominator_positive
    (cell : TCompositeTowerCell) :
    0 < Real.log cell.right - Real.log cell.left := by
  rw [thm_compositeTowerCell_log_contact_difference_eq_logDiameter]
  exact thm_compositeTowerCell_logDiameter_positive cell

/-- Exact reconstruction of the source height from contacts and span. -/
theorem thm_compositeTowerCell_recoveredHeight_eq_sourceHeight
    (cell : TCompositeTowerCell) :
    cell.recoveredHeight = rZeroHeight cell.sourceZero.1 := by
  rw [TCompositeTowerCell.recoveredHeight,
    thm_compositeTowerCell_log_contact_difference_eq_logDiameter,
    thm_compositeTowerCell_logDiameter_eq_span_pi_over_height]
  have hSpan : (cell.span : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt cell.span_pos)
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hHeight : rZeroHeight cell.sourceZero.1 ≠ 0 :=
    (thm_towerHeight_positive cell.sourceZero).ne'
  field_simp [hSpan, hPi, hHeight]

/-- The source height is the normative difference-of-contact-logs formula. -/
theorem thm_compositeTowerCell_sourceHeight_eq_span_pi_over_logDifference
    (cell : TCompositeTowerCell) :
    rZeroHeight cell.sourceZero.1 =
      (cell.span : ℝ) * Real.pi /
        (Real.log cell.right - Real.log cell.left) := by
  exact (thm_compositeTowerCell_recoveredHeight_eq_sourceHeight cell).symm

/-- The height reconstruction is also the normative ratio-log formula. -/
theorem thm_compositeTowerCell_sourceHeight_eq_span_pi_over_logDiameter
    (cell : TCompositeTowerCell) :
    rZeroHeight cell.sourceZero.1 =
      (cell.span : ℝ) * Real.pi / Real.log (cell.right / cell.left) := by
  rw [Real.log_div
    (ne_of_gt (thm_compositeTowerCell_right_positive cell))
    (ne_of_gt (thm_compositeTowerCell_left_positive cell))]
  exact (thm_compositeTowerCell_recoveredHeight_eq_sourceHeight cell).symm

/-- Recovered height remains strictly positive. -/
theorem thm_compositeTowerCell_recoveredHeight_positive
    (cell : TCompositeTowerCell) : 0 < cell.recoveredHeight := by
  rw [thm_compositeTowerCell_recoveredHeight_eq_sourceHeight]
  exact thm_towerHeight_positive cell.sourceZero

/-- The left contact retains the full integer winding phase equation. -/
theorem thm_compositeTowerCell_leftContact_phaseEquation
    (cell : TCompositeTowerCell) :
    rZeroHeight cell.sourceZero.1 * Real.log cell.left =
      rTowerPhase cell.sourceZero + (cell.startAddress : ℝ) * Real.pi := by
  rw [thm_compositeTowerCell_log_left_eq_logIncidence,
    rTowerLogIncidence]
  field_simp [(thm_towerHeight_positive cell.sourceZero).ne']

/-- Tangent removes an arbitrary certified integer winding, and only here. -/
theorem thm_rTower_tan_periodicity_at_integer_winding
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    Real.tan (rTowerPhase zZero + (kAddress : ℝ) * Real.pi) =
      Real.tan (rTowerPhase zZero) := by
  simpa using Real.tan_add_int_mul_pi (rTowerPhase zZero) kAddress

/-- Tangent of the branch-safe phase is exactly height divided by beta. -/
theorem thm_rTower_tan_phase_eq_height_over_radialPosition
    (zZero : TUpperNonTrivialZetaZero) :
    Real.tan (rTowerPhase zZero) =
      rZeroHeight zZero.1 / rZeroRadialPosition zZero.1 := by
  exact Real.tan_arctan _

/-- Tangent at the left contact reconstructs the same height/beta quotient. -/
theorem thm_compositeTowerCell_tan_leftContact_eq_height_over_radialPosition
    (cell : TCompositeTowerCell) :
    Real.tan
        (rZeroHeight cell.sourceZero.1 * Real.log cell.left) =
      rZeroHeight cell.sourceZero.1 /
        rZeroRadialPosition cell.sourceZero.1 := by
  rw [thm_compositeTowerCell_leftContact_phaseEquation,
    thm_rTower_tan_periodicity_at_integer_winding,
    thm_rTower_tan_phase_eq_height_over_radialPosition]

/-- The tangent denominator used for radial reconstruction is nonzero. -/
theorem thm_compositeTowerCell_tan_leftContact_nonzero
    (cell : TCompositeTowerCell) :
    Real.tan (cell.recoveredHeight * Real.log cell.left) ≠ 0 := by
  rw [thm_compositeTowerCell_recoveredHeight_eq_sourceHeight,
    thm_compositeTowerCell_tan_leftContact_eq_height_over_radialPosition]
  exact (div_pos (thm_towerHeight_positive cell.sourceZero)
    (thm_towerRadialPosition_positive cell.sourceZero)).ne'

/-- Exact reconstruction of the arbitrary source radial position. -/
theorem thm_compositeTowerCell_recoveredRadialPosition_eq_source
    (cell : TCompositeTowerCell) :
    cell.recoveredRadialPosition =
      rZeroRadialPosition cell.sourceZero.1 := by
  rw [TCompositeTowerCell.recoveredRadialPosition,
    thm_compositeTowerCell_recoveredHeight_eq_sourceHeight,
    thm_compositeTowerCell_tan_leftContact_eq_height_over_radialPosition]
  field_simp [(thm_towerHeight_positive cell.sourceZero).ne',
    (thm_towerRadialPosition_positive cell.sourceZero).ne']

/-- Recovered radial position lies above zero. -/
theorem thm_compositeTowerCell_recoveredRadialPosition_positive
    (cell : TCompositeTowerCell) :
    0 < cell.recoveredRadialPosition := by
  rw [thm_compositeTowerCell_recoveredRadialPosition_eq_source]
  exact thm_towerRadialPosition_positive cell.sourceZero

/-- Recovered radial position remains inside the upper critical strip. -/
theorem thm_compositeTowerCell_recoveredRadialPosition_lt_one
    (cell : TCompositeTowerCell) :
    cell.recoveredRadialPosition < 1 := by
  rw [thm_compositeTowerCell_recoveredRadialPosition_eq_source]
  exact lem_nonTrivialZetaZero_realPartLessThanOne cell.sourceZero.1

/-- Contact data simultaneously recover the two source coordinates. -/
theorem thm_compositeTowerCell_contactData_recovers_sourceCoordinates
    (cell : TCompositeTowerCell) :
    cell.recoveredHeight = rZeroHeight cell.sourceZero.1 ∧
      cell.recoveredRadialPosition =
        rZeroRadialPosition cell.sourceZero.1 :=
  ⟨thm_compositeTowerCell_recoveredHeight_eq_sourceHeight cell,
    thm_compositeTowerCell_recoveredRadialPosition_eq_source cell⟩

/-- Equal complete geometric inversion data determine the same source member. -/
theorem thm_sameCertifiedContactData_sameSourceZero
    (a b : TCompositeTowerCell)
    (hSpan : a.span = b.span)
    (hLeft : a.left = b.left)
    (hRight : a.right = b.right) :
    a.sourceZero = b.sourceZero := by
  have hRecoveredHeight : a.recoveredHeight = b.recoveredHeight := by
    simp only [TCompositeTowerCell.recoveredHeight, hSpan, hLeft, hRight]
  have hHeight : rZeroHeight a.sourceZero.1 =
      rZeroHeight b.sourceZero.1 := by
    rw [← thm_compositeTowerCell_recoveredHeight_eq_sourceHeight a,
      ← thm_compositeTowerCell_recoveredHeight_eq_sourceHeight b]
    exact hRecoveredHeight
  have hRecoveredRadial : a.recoveredRadialPosition =
      b.recoveredRadialPosition := by
    simp only [TCompositeTowerCell.recoveredRadialPosition,
      hRecoveredHeight, hLeft]
  have hRadial : rZeroRadialPosition a.sourceZero.1 =
      rZeroRadialPosition b.sourceZero.1 := by
    rw [← thm_compositeTowerCell_recoveredRadialPosition_eq_source a,
      ← thm_compositeTowerCell_recoveredRadialPosition_eq_source b]
    exact hRecoveredRadial
  apply Subtype.ext
  apply Subtype.ext
  apply Complex.ext
  · exact hRadial
  · exact hHeight

/-- The inversion certificate explicitly retains the integer winding. -/
theorem thm_compositeTowerCell_winding_retained_in_certificate
    (cell : TCompositeTowerCell) :
    cell.initialState.address = cell.startAddress := rfl

/-- The inversion certificate explicitly retains its positive span. -/
theorem thm_compositeTowerCell_span_retained_in_certificate
    (cell : TCompositeTowerCell) :
    cell.terminalState.address =
      cell.startAddress + (cell.span : ℤ) := rfl

/-- Both endpoint states retain the exact source provenance. -/
theorem thm_compositeTowerCell_source_provenance_retained
    (cell : TCompositeTowerCell) :
    cell.initialState.sourceZero = cell.sourceZero ∧
      cell.terminalState.sourceZero = cell.sourceZero := ⟨rfl, rfl⟩

end RHV2Fresh
