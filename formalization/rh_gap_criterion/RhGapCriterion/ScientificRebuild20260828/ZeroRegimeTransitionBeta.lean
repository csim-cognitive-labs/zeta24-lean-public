/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.ZeroFamilyToolFoundation

/-!
# Beta-aware transition between the trivial and nontrivial zero regimes

This module corrects an important semantic ambiguity in the zero-family prelude.

The interior tangent-contact formula is a valid coordinate chart for genuine nontrivial zeros,
because their height is nonzero.  If that same interior formula is mechanically totalized at
height zero, all contacts collapse to `1`; that collapse is a statement about the DEGENERATE
INTERIOR CHART, not the compactified E44 boundary used by the trivial-zero experiments.

The E44 database uses two distinct charts:

* trivial boundary chart: `gamma = 0`, inverse-width parameter `q = 0`, finite left endpoint
  `L = exp(m / beta)` and compactified right endpoint at infinity;
* nontrivial interior chart: `gamma != 0`, finite positive contact endpoints, and the corrected
  positive-stage inverse law recovers the actual `beta` and `gamma` of the same member.

The actual zeta-zero objects are unchanged:

* trivial member: `trivialZetaZeroAt n`, with `beta = -2(n+1) < 0`;
* nontrivial member: `{z : ℂ // IsNontrivialZetaZero z}`, with `0 < beta < 1`.

Crucially, the regime transition does NOT assume or prove `beta = 1/2` for nontrivial zeros.
It proves only the exact family-domain separation and exact beta recovery in the appropriate
chart.  Criticality remains a later theorem target.
-/

open Complex Real

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-! ## 1. Explicit chart classification -/

inductive E44ZeroChartKind where
  | compactifiedBoundary
  | finiteInterior
  deriving DecidableEq, Repr

/-- The trivial-zero family belongs to the compactified E44 boundary chart. -/
def trivialZeroE44ChartKind (_n : ℕ) : E44ZeroChartKind :=
  .compactifiedBoundary

/-- Genuine nontrivial zeros belong to the finite interior chart. -/
def nontrivialZeroE44ChartKind
    (_rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : E44ZeroChartKind :=
  .finiteInterior

@[simp] theorem trivial_nontrivial_chart_kinds_ne
    (n : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    trivialZeroE44ChartKind n ≠ nontrivialZeroE44ChartKind rho := by
  simp only [trivialZeroE44ChartKind, nontrivialZeroE44ChartKind]
  exact fun h => E44ZeroChartKind.noConfusion h

/-! ## 2. Beta is separated before any critical-line argument -/

/-- Exact trivial-family beta. -/
theorem trivialZero_beta_exact (n : ℕ) :
    (RhGap.trivialZetaZeroAt n).re = -2 * ((n + 1 : ℕ) : ℝ) :=
  trivialZero_re n

/-- Exact nontrivial-family beta domain.  This is the open critical strip, not RH. -/
theorem nontrivialZero_beta_openUnit
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    0 < (rho : ℂ).re ∧ (rho : ℂ).re < 1 := by
  exact RhGap.isNontrivialZetaZero_re_mem_Ioo rho.property

/-- The two beta regimes are disjoint independently of any `beta = 1/2` statement. -/
theorem trivial_nontrivial_beta_regimes_disjoint
    (n : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    (RhGap.trivialZetaZeroAt n).re < 0
      ∧ 0 < (rho : ℂ).re
      ∧ (rho : ℂ).re < 1
      ∧ (RhGap.trivialZetaZeroAt n).re ≠ (rho : ℂ).re := by
  have ht : (RhGap.trivialZetaZeroAt n).re < 0 := trivialZero_re_lt_zero n
  have hn := nontrivialZero_beta_openUnit rho
  exact ⟨ht, hn.1, hn.2, ne_of_lt (lt_trans ht hn.1)⟩

/-! ## 3. Compactified boundary chart for trivial zeros -/

/-- Finite left endpoint of the compactified E44 boundary chart.
For the database convention `m >= 1`, this is `exp(m / beta_trivial)` and lies below `1`.
The right endpoint is semantically the compactified point at infinity and is intentionally not
forced into the finite `ℝ × ℝ` interior-contact type. -/
noncomputable def trivialBoundaryLeft (n m : ℕ) : ℝ :=
  Real.exp ((m : ℝ) / (RhGap.trivialZetaZeroAt n).re)

/-- Boundary inverse for beta, corresponding to `B_m(L,0) = m / log L`. -/
noncomputable def e44BoundaryRecoveredBeta (L : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) / Real.log L

/-- The compactified boundary chart has exact zero height. -/
theorem trivialBoundary_gamma_eq_zero (n : ℕ) :
    (RhGap.trivialZetaZeroAt n).im = 0 :=
  trivialZero_im n

/-- The boundary inverse recovers the ACTUAL negative beta of every trivial zero.
This is the correct E44 boundary behavior; it must not be confused with the totalized interior
formula whose `gamma = 0` contacts collapse to `1`. -/
theorem trivialBoundary_recovers_actual_beta
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    e44BoundaryRecoveredBeta (trivialBoundaryLeft n m) m
      = (RhGap.trivialZetaZeroAt n).re := by
  unfold e44BoundaryRecoveredBeta trivialBoundaryLeft
  rw [Real.log_exp]
  have hm0_nat : m ≠ 0 := by omega
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0_nat
  have hb0 : (RhGap.trivialZetaZeroAt n).re ≠ 0 :=
    ne_of_lt (trivialZero_re_lt_zero n)
  field_simp

/-- The finite left boundary contact is strictly positive. -/
theorem trivialBoundaryLeft_pos (n m : ℕ) :
    0 < trivialBoundaryLeft n m := by
  unfold trivialBoundaryLeft
  exact Real.exp_pos _

/-! ## 4. Interior chart for genuine nontrivial zeros -/

/-- Nontrivial zeros have nonzero height, so the finite interior contact chart is nondegenerate. -/
theorem nontrivialInterior_gamma_ne_zero
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    (rho : ℂ).im ≠ 0 :=
  RhGap.nontrivial_zeta_zero_im_ne_zero rho.property

/-- In the interior chart the same positive-stage contact pair recovers the ACTUAL beta. -/
theorem nontrivialInterior_recovers_actual_beta
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    RhGap.e44TangentRecoveredBeta
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 m
      = (rho : ℂ).re :=
  nontrivialContactSignature_recoversBeta rho k hm

/-- In the interior chart the same cell also recovers the ACTUAL nonzero height. -/
theorem nontrivialInterior_recovers_actual_gamma
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    RhGap.e44RecoveredGamma
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 m
      = (rho : ℂ).im :=
  nontrivialContactSignature_recoversGamma rho k hm

/-! ## 5. Exact regime-transition packet -/

/-- The actual transition constraint, stated without hiding criticality:

* trivial beta is negative and exact;
* nontrivial beta is in `(0,1)`;
* trivial gamma is zero;
* nontrivial gamma is nonzero;
* the compactified boundary inverse recovers trivial beta;
* the finite interior inverse recovers nontrivial beta and gamma.

There is deliberately NO `rho.re = 1/2` conjunct. -/
theorem zeroRegimeTransition_beta_E44
    (n : ℕ)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (RhGap.trivialZetaZeroAt n).re = -2 * ((n + 1 : ℕ) : ℝ)
      ∧ (RhGap.trivialZetaZeroAt n).re < 0
      ∧ 0 < (rho : ℂ).re
      ∧ (rho : ℂ).re < 1
      ∧ (RhGap.trivialZetaZeroAt n).im = 0
      ∧ (rho : ℂ).im ≠ 0
      ∧ e44BoundaryRecoveredBeta (trivialBoundaryLeft n m) m
          = (RhGap.trivialZetaZeroAt n).re
      ∧ RhGap.e44TangentRecoveredBeta
          (nontrivialContactSignature k m rho).1
          (nontrivialContactSignature k m rho).2 m
          = (rho : ℂ).re
      ∧ RhGap.e44RecoveredGamma
          (nontrivialContactSignature k m rho).1
          (nontrivialContactSignature k m rho).2 m
          = (rho : ℂ).im := by
  have hbeta := trivial_nontrivial_beta_regimes_disjoint n rho
  exact ⟨trivialZero_beta_exact n,
    hbeta.1,
    hbeta.2.1,
    hbeta.2.2.1,
    trivialZero_im n,
    nontrivialInterior_gamma_ne_zero rho,
    trivialBoundary_recovers_actual_beta n hm,
    nontrivialInterior_recovers_actual_beta rho k hm,
    nontrivialInterior_recovers_actual_gamma rho k hm⟩

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.trivial_nontrivial_beta_regimes_disjoint
#print axioms RhGap.ScientificRebuild20260828.trivialBoundary_recovers_actual_beta
#print axioms RhGap.ScientificRebuild20260828.nontrivialInterior_recovers_actual_beta
#print axioms RhGap.ScientificRebuild20260828.zeroRegimeTransition_beta_E44
