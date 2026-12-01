/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FHCentralPrimePivotCarrier

/-!
# Tour 10EJ / Round 26-FL — cellule première générique, sans réglage sur `[5,7,11]`

This module generalizes the radial detector from the fixed block `[p 2,p 3,p 4]` to every
three-prime cell.  The operator is built from `towerCharacter` and only afterwards identified
with its radial matrix.  Thus the radial defect is a theorem, not productive data inserted in
the definition.

The construction is generic in `rho : ℂ`; it does not use zerohood.  Consequently its product
law is a `GENERIC_CONTROL`, while the equality of its two off-diagonal entries is a detector
equivalent to `rho.re = 1/2`, never an unconditional producer for RH.
-/

open Complex Matrix

noncomputable section

namespace RhGap

/-- Boundary ratio of the three-prime cell beginning at rank `n`. -/
noncomputable def primeCellRatio (n : ℕ) : ℝ :=
  (p (n + 2) : ℝ) / (p n : ℝ)

theorem one_lt_primeCellRatio (n : ℕ) : (1 : ℝ) < primeCellRatio n := by
  rw [primeCellRatio]
  apply (one_lt_div (p_pos_real n)).2
  exact_mod_cast p_strictMono (show n < n + 2 by omega)

theorem primeCellRatio_pos (n : ℕ) : (0 : ℝ) < primeCellRatio n :=
  lt_trans zero_lt_one (one_lt_primeCellRatio n)

theorem primeCellRatio_rpow_inj (n : ℕ) {x y : ℝ}
    (h : primeCellRatio n ^ x = primeCellRatio n ^ y) : x = y := by
  exact le_antisymm
    (Real.rpow_le_rpow_left_iff (one_lt_primeCellRatio n) |>.mp h.le)
    (Real.rpow_le_rpow_left_iff (one_lt_primeCellRatio n) |>.mp h.ge)

theorem primeCellRatio_rpow_neg_mul_self (n : ℕ) (d : ℝ) :
    primeCellRatio n ^ (-d) * primeCellRatio n ^ d = 1 := by
  rw [← Real.rpow_add (primeCellRatio_pos n), neg_add_cancel, Real.rpow_zero]

/-- Common height phase of the cell. -/
noncomputable def primeCellHeightPhase (n : ℕ) (gamma : ℝ) : ℂ :=
  Complex.exp (-(gamma * Real.log (primeCellRatio n)) * Complex.I)

theorem primeCellHeightPhase_ne_zero (n : ℕ) (gamma : ℝ) :
    primeCellHeightPhase n gamma ≠ 0 :=
  Complex.exp_ne_zero _

/-- Raw reflected transport, built from the existing tower character. -/
noncomputable def PrimeCellReflectedCrossTransport (n : ℕ) (rho : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, towerCharacter (primeCellRatio n) rho;
     towerCharacter (primeCellRatio n) (1 - (starRingEnd ℂ) rho), 0]

/-- Height-normalized transport.  No radial defect occurs in this definition. -/
noncomputable def PrimeCellReflectedCrossOperator (n : ℕ) (rho : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (primeCellHeightPhase n rho.im)⁻¹ • PrimeCellReflectedCrossTransport n rho

theorem primeCell_towerCharacter_self (n : ℕ) (rho : ℂ) :
    towerCharacter (primeCellRatio n) rho
      = (((primeCellRatio n) ^ (-(rho.re - 1 / 2)) : ℝ) : ℂ)
          * primeCellHeightPhase n rho.im := by
  rw [towerCharacter_eq_modulus_mul_phase (primeCellRatio_pos n), primeCellHeightPhase]

theorem primeCell_towerCharacter_reflected (n : ℕ) (rho : ℂ) :
    towerCharacter (primeCellRatio n) (1 - (starRingEnd ℂ) rho)
      = (((primeCellRatio n) ^ (rho.re - 1 / 2) : ℝ) : ℂ)
          * primeCellHeightPhase n rho.im := by
  rw [towerCharacter_eq_modulus_mul_phase (primeCellRatio_pos n), primeCellHeightPhase]
  congr 2
  · congr 1
    rw [show (1 - (starRingEnd ℂ) rho).re = 1 - rho.re by simp]
    ring
  · rw [show (1 - (starRingEnd ℂ) rho).im = rho.im by simp]

/-- Radial form derived from transport and the common height phase. -/
theorem primeCellReflectedCrossOperator_eq_radial_matrix (n : ℕ) (rho : ℂ) :
    PrimeCellReflectedCrossOperator n rho
      = !![0, ((((primeCellRatio n) ^ (-(rho.re - 1 / 2))) : ℝ) : ℂ);
           ((((primeCellRatio n) ^ (rho.re - 1 / 2)) : ℝ) : ℂ), 0] := by
  have hphase := primeCellHeightPhase_ne_zero n rho.im
  rw [PrimeCellReflectedCrossOperator, PrimeCellReflectedCrossTransport,
    primeCell_towerCharacter_self, primeCell_towerCharacter_reflected]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply] <;>
    field_simp

@[simp] theorem primeCellReflectedCrossOperator_apply_zero_one (n : ℕ) (rho : ℂ) :
    PrimeCellReflectedCrossOperator n rho 0 1
      = ((((primeCellRatio n) ^ (-(rho.re - 1 / 2))) : ℝ) : ℂ) := by
  rw [primeCellReflectedCrossOperator_eq_radial_matrix]
  simp

@[simp] theorem primeCellReflectedCrossOperator_apply_one_zero (n : ℕ) (rho : ℂ) :
    PrimeCellReflectedCrossOperator n rho 1 0
      = ((((primeCellRatio n) ^ (rho.re - 1 / 2)) : ℝ) : ℂ) := by
  rw [primeCellReflectedCrossOperator_eq_radial_matrix]
  simp

/-- Reciprocal entries for every point, independently of zerohood or the grammar signs. -/
theorem primeCellReflectedCrossOperator_offdiag_product_eq_one (n : ℕ) (rho : ℂ) :
    PrimeCellReflectedCrossOperator n rho 0 1
        * PrimeCellReflectedCrossOperator n rho 1 0 = 1 := by
  rw [primeCellReflectedCrossOperator_apply_zero_one,
    primeCellReflectedCrossOperator_apply_one_zero, ← Complex.ofReal_mul,
    primeCellRatio_rpow_neg_mul_self]
  norm_num

/-- The generic detector is unbiased: every prime cell has the same critical-line criterion. -/
theorem primeCellReflectedCrossOperator_offdiag_eq_iff_critical (n : ℕ) (rho : ℂ) :
    PrimeCellReflectedCrossOperator n rho 0 1
        = PrimeCellReflectedCrossOperator n rho 1 0
      ↔ rho.re = 1 / 2 := by
  rw [primeCellReflectedCrossOperator_apply_zero_one,
    primeCellReflectedCrossOperator_apply_one_zero]
  constructor
  · intro h
    have hreal : primeCellRatio n ^ (-(rho.re - 1 / 2))
        = primeCellRatio n ^ (rho.re - 1 / 2) := by
      exact_mod_cast h
    have hexp := primeCellRatio_rpow_inj n hreal
    linarith
  · intro h
    rw [h]
    norm_num

/-- The sign motif identifies exactly the existing `tau51,tau15` transition pair. -/
theorem alternatingPrimeCell_transitionPair {n : ℕ} (hn : 2 ≤ n)
    (h0 : sigma n = -1) (h1 : sigma (n + 1) = 1) (h2 : sigma (n + 2) = -1) :
    grammarTransformIndicator Transform6.tau51 n = 1
      ∧ grammarTransformIndicator Transform6.tau15 (n + 1) = 1 :=
  (sigmaPattern_iff_transitionPair hn).mp ⟨h0, h1, h2⟩

/-- The old `[5,7,11]` ratio is the rank-`2` specialization. -/
theorem primeCellRatio_two : primeCellRatio 2 = crossBlockRatio := by
  rfl

theorem primeCellHeightPhase_two (gamma : ℝ) :
    primeCellHeightPhase 2 gamma = crossHeightPhase gamma := by
  rw [primeCellHeightPhase, crossHeightPhase, primeCellRatio_two]

theorem primeCellReflectedCrossTransport_two (rho : ℂ) :
    PrimeCellReflectedCrossTransport 2 rho = TrueZeroReflectedCrossTransport rho := by
  rw [PrimeCellReflectedCrossTransport, TrueZeroReflectedCrossTransport, primeCellRatio_two]

/-- The old true-zero reflected operator is definitionally recovered at `n=2`. -/
theorem primeCellReflectedCrossOperator_two (rho : ℂ) :
    PrimeCellReflectedCrossOperator 2 rho = TrueZeroReflectedCrossOperator rho := by
  rw [PrimeCellReflectedCrossOperator, TrueZeroReflectedCrossOperator,
    primeCellHeightPhase_two, primeCellReflectedCrossTransport_two]

#print axioms RhGap.one_lt_primeCellRatio
#print axioms RhGap.primeCellReflectedCrossOperator_eq_radial_matrix
#print axioms RhGap.primeCellReflectedCrossOperator_offdiag_product_eq_one
#print axioms RhGap.primeCellReflectedCrossOperator_offdiag_eq_iff_critical
#print axioms RhGap.alternatingPrimeCell_transitionPair
#print axioms RhGap.primeCellReflectedCrossOperator_two

end RhGap
