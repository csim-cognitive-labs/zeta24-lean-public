/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedIntegerLiftWeld

/-!
# Fully aligned metric-inertia readout

This module does NOT add a new closure hypothesis.  It exposes a consequence already forced by
S8 of the active semantic strategy, inspired by the finite-inertia viewpoint but constructed
entirely from the project's own same-event radial operator.

For a selected real prime block `B` and radial defect `d`, the existing theorem gives

    T_d = [[0, R^(-d)], [R^d, 0]],       R = B.ratio > 1.

The operator itself is not Hermitian off line.  We therefore do not assume Hermitianity,
normality, unitarity, or equality of its two oriented entries.  Instead we form the canonical
metric defect

    M_d := T_dᴴ T_d - I.

It is explicitly diagonal:

    M_d = diag(R^(2d)-1, R^(-2d)-1).

Hence every nonzero radial defect gives two opposite-sign diagonal directions.  This is a
nonterminal, unconditional readout of the SAME selected block.  On a
`FullyAlignedSameEventContext`, `offLine` supplies exactly `d ≠ 0`, so the same true zero and
the same first-return block carry this hyperbolic metric defect.

No Weil positivity, no global compression, no boundary vanishing, no naturality, no
criticality, and no RH-strength premise is used here.
-/

open Complex Matrix

noncomputable section

namespace RhGap

namespace SelectedPrimeBlock

/-- Strict monotonicity of real powers for the actual selected-block ratio. -/
theorem ratio_rpow_lt_rpow_iff (B : SelectedPrimeBlock) {x y : ℝ} :
    B.ratio ^ x < B.ratio ^ y ↔ x < y :=
  Real.rpow_lt_rpow_left_iff B.one_lt_ratio

end SelectedPrimeBlock

/-- Canonical metric defect attached to the selected radial transport. -/
noncomputable def blockRadialMetricDefect (B : SelectedPrimeBlock) (d : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (blockRadialCrossOperator B d)ᴴ * blockRadialCrossOperator B d - 1

/-- Closed form: the metric defect is diagonal and reads the two reciprocal radial distortions. -/
theorem blockRadialMetricDefect_eq (B : SelectedPrimeBlock) (d : ℝ) :
    blockRadialMetricDefect B d
      = !![(((B.ratio ^ (2 * d) : ℝ) - 1 : ℝ) : ℂ), 0;
           0, (((B.ratio ^ (-(2 * d)) : ℝ) - 1 : ℝ) : ℂ)] := by
  rw [blockRadialMetricDefect, blockRadialCrossOperator_conjTranspose_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.sub_apply]

@[simp] theorem blockRadialMetricDefect_zero_zero_re
    (B : SelectedPrimeBlock) (d : ℝ) :
    (blockRadialMetricDefect B d 0 0).re = B.ratio ^ (2 * d) - 1 := by
  rw [blockRadialMetricDefect_eq]
  norm_num

@[simp] theorem blockRadialMetricDefect_one_one_re
    (B : SelectedPrimeBlock) (d : ℝ) :
    (blockRadialMetricDefect B d 1 1).re = B.ratio ^ (-(2 * d)) - 1 := by
  rw [blockRadialMetricDefect_eq]
  norm_num

/-- **Hyperbolic metric readout.**  A nonzero radial defect forces the two canonical diagonal
coordinates of `TᴴT-I` to have opposite signs.  The orientation records the sign of `d`; no
criticality statement is assumed. -/
theorem blockRadialMetricDefect_oppositeSigns
    (B : SelectedPrimeBlock) {d : ℝ} (hd : d ≠ 0) :
    (0 < (blockRadialMetricDefect B d 0 0).re ∧
        (blockRadialMetricDefect B d 1 1).re < 0)
      ∨
    ((blockRadialMetricDefect B d 0 0).re < 0 ∧
        0 < (blockRadialMetricDefect B d 1 1).re) := by
  rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · right
    constructor
    · rw [blockRadialMetricDefect_zero_zero_re]
      apply sub_neg.mpr
      have hexp : 2 * d < (0 : ℝ) := by linarith
      have hpow := (B.ratio_rpow_lt_rpow_iff).2 hexp
      simpa using hpow
    · rw [blockRadialMetricDefect_one_one_re]
      apply sub_pos.mpr
      have hexp : (0 : ℝ) < -(2 * d) := by linarith
      have hpow := (B.ratio_rpow_lt_rpow_iff).2 hexp
      simpa using hpow
  · left
    constructor
    · rw [blockRadialMetricDefect_zero_zero_re]
      apply sub_pos.mpr
      have hexp : (0 : ℝ) < 2 * d := by linarith
      have hpow := (B.ratio_rpow_lt_rpow_iff).2 hexp
      simpa using hpow
    · rw [blockRadialMetricDefect_one_one_re]
      apply sub_neg.mpr
      have hexp : -(2 * d) < (0 : ℝ) := by linarith
      have hpow := (B.ratio_rpow_lt_rpow_iff).2 hexp
      simpa using hpow

namespace SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- Metric defect of the SAME true zero on the SAME selected first-return block. -/
noncomputable def blockMetricDefect : Matrix (Fin 2) (Fin 2) ℂ :=
  RhGap.blockRadialMetricDefect X.block ((X.zero : ℂ).re - 1 / 2)

/-- The contradiction assumption supplies a genuine nonzero radial parameter. -/
theorem radialDefect_ne_zero : (X.zero : ℂ).re - 1 / 2 ≠ 0 := by
  intro h
  apply X.base.discovery.offLine
  linarith

/-- **Same-event inertia-style readout.**  The actual off-line mirror pair and its actual
first-return prime block force opposite metric signs.  This consumes only facts already in
S0-S8 and preserves the member/block provenance used by S9-S14. -/
theorem blockMetricDefect_oppositeSigns :
    (0 < (X.blockMetricDefect 0 0).re ∧ (X.blockMetricDefect 1 1).re < 0)
      ∨
    ((X.blockMetricDefect 0 0).re < 0 ∧ 0 < (X.blockMetricDefect 1 1).re) := by
  unfold blockMetricDefect
  exact RhGap.blockRadialMetricDefect_oppositeSigns X.block X.radialDefect_ne_zero

end FullyAlignedSameEventContext
end SemanticTransportClosure20260821

#print axioms RhGap.blockRadialMetricDefect_oppositeSigns
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.radialDefect_ne_zero
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.blockMetricDefect_oppositeSigns

end RhGap
