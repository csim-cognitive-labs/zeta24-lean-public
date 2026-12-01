/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Tower.Inversion
import RHV2Fresh.Zeta.MirrorSystem

/-!
# RHV2 Fresh — radial defect, provenance and non-fusion (M19)

Direct transcription of the closed master.  No aggregate compensation
assumption, no synthetic OFF point and no prime selector appears.
-/

namespace RHV2Fresh

/-- Master radial defect D_m(beta)=m*pi*(1/beta-2). -/
noncomputable def rRadialDefect
    (m : ℕ) (beta : ℝ) : ℝ :=
  (m : ℝ) * Real.pi * (1 / beta - 2)

/-- Equivalent rational form of the radial defect. -/
theorem thm_radialDefect_rationalForm
    (m : ℕ) {beta : ℝ} (hBeta : beta ≠ 0) :
    rRadialDefect m beta =
      (m : ℝ) * Real.pi * ((1 - 2 * beta) / beta) := by
  unfold rRadialDefect
  field_simp [hBeta]

/-- Complete certified contact data are injective in the source member. -/
theorem thm_completeContactData_injective
    {a b : TCompositeTowerCell}
    (hSpan : a.span = b.span)
    (hLeft : a.left = b.left)
    (hRight : a.right = b.right) :
    a.sourceZero = b.sourceZero :=
  thm_sameCertifiedContactData_sameSourceZero a b hSpan hLeft hRight

/-- Distinct genuine members cannot have identical complete certified contact data. -/
theorem thm_distinctMembers_cannotFuse_completeContactData
    {a b : TCompositeTowerCell}
    (hDistinct : a.sourceZero ≠ b.sourceZero) :
    ¬ (a.span = b.span ∧ a.left = b.left ∧ a.right = b.right) := by
  rintro ⟨hSpan, hLeft, hRight⟩
  exact hDistinct
    (thm_completeContactData_injective hSpan hLeft hRight)

/-- A nonzero radial defect cannot occur at beta=1/2. -/
theorem thm_radialDefect_half_eq_zero (m : ℕ) :
    rRadialDefect m (1 / 2 : ℝ) = 0 := by
  unfold rRadialDefect
  norm_num

/-- For positive span and beta in the open critical strip, defect zero is
equivalent to centrality beta=1/2. -/
theorem thm_radialDefect_eq_zero_iff_half
    {m : ℕ} (hm : 0 < m)
    {beta : ℝ} (hBetaPos : 0 < beta) :
    rRadialDefect m beta = 0 ↔ beta = 1 / 2 := by
  constructor
  · intro hZero
    unfold rRadialDefect at hZero
    have hmReal : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
    have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hFactor : 1 / beta - 2 = 0 := by
      rcases mul_eq_zero.mp hZero with hProduct | hFactor
      · rcases mul_eq_zero.mp hProduct with hmZero | hPiZero
        · exact False.elim (hmReal hmZero)
        · exact False.elim (hPi hPiZero)
      · exact hFactor
    have hBetaNe : beta ≠ 0 := ne_of_gt hBetaPos
    field_simp [hBetaNe] at hFactor
    linarith
  · intro hHalf
    subst hHalf
    exact thm_radialDefect_half_eq_zero m

/-- Exact mirror-defect product formula from the master. -/
theorem thm_radialDefect_mirror_product_formula
    {m n : ℕ} {beta : ℝ}
    (hBeta : beta ≠ 0) (hMirror : 1 - beta ≠ 0) :
    rRadialDefect m beta * rRadialDefect n (1 - beta) =
      -((m : ℝ) * (n : ℝ) * Real.pi^2 *
        ((2 * beta - 1)^2 / (beta * (1 - beta)))) := by
  rw [thm_radialDefect_rationalForm m hBeta,
    thm_radialDefect_rationalForm n hMirror]
  field_simp [hBeta, hMirror]
  ring

/-- OFF mirror members have radial defects of strictly opposite sign. -/
theorem thm_offMirror_radialDefect_product_negative
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {beta : ℝ}
    (hBetaPos : 0 < beta) (hBetaLt : beta < 1)
    (hOff : beta ≠ 1 / 2) :
    rRadialDefect m beta * rRadialDefect n (1 - beta) < 0 := by
  have hBetaNe : beta ≠ 0 := ne_of_gt hBetaPos
  have hMirrorPos : 0 < 1 - beta := sub_pos.mpr hBetaLt
  have hMirrorNe : 1 - beta ≠ 0 := ne_of_gt hMirrorPos
  rw [thm_radialDefect_mirror_product_formula hBetaNe hMirrorNe]
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hPiSq : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  have hSquare : 0 < (2 * beta - 1)^2 := by
    apply sq_pos_of_ne_zero
    intro h
    apply hOff
    linarith
  have hDen : 0 < beta * (1 - beta) :=
    mul_pos hBetaPos hMirrorPos
  have hFrac : 0 < (2 * beta - 1)^2 / (beta * (1 - beta)) :=
    div_pos hSquare hDen
  have hProduct :
      0 < (m : ℝ) * (n : ℝ) * Real.pi ^ 2 *
        ((2 * beta - 1) ^ 2 / (beta * (1 - beta))) :=
    mul_pos (mul_pos (mul_pos hmReal hnReal) hPiSq) hFrac
  linarith

/-- Source provenance is never erased by a Tower state. -/
theorem thm_towerState_distinctSources_ne
    {sLeft sRight : TTowerState}
    (hDistinct : sLeft.sourceZero ≠ sRight.sourceZero) :
    sLeft ≠ sRight := by
  intro h
  exact hDistinct (congrArg TTowerState.sourceZero h)

/-- Source provenance is never erased by a composite cell. -/
theorem thm_compositeCells_distinctSources_ne
    {a b : TCompositeTowerCell}
    (hDistinct : a.sourceZero ≠ b.sourceZero) :
    a ≠ b := by
  intro h
  exact hDistinct (congrArg TCompositeTowerCell.sourceZero h)

end RHV2Fresh
