/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedFirstReturnCurlFourPoint

/-!
# C9 exact Perron closed form and edge factorization

This module substitutes the exact complex Perron formula into the four-point C9 datum.  It then
factors each positive-scale edge through its own scale ratio.  No norm, phase, orientation, or
return equality is introduced: the two ratios remain visibly independent.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap

/-- Exact complex formula for every vertex of the reflected Perron difference. -/
theorem reflectedResidueDifference_eq_coeff_mul_cpow
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (x : ℝ) :
    reflectedResidueDifference rho x =
      reflectedRowCoeff rho * (x : ℂ) ^ (rho : ℂ) -
        reflectedRowCoeff (reflectConjZero rho) *
          (x : ℂ) ^ ((reflectConjZero rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) := by
  unfold reflectedResidueDifference
  rw [nontrivialZeroResidueTerm_eq_coeff_mul_cpow,
    nontrivialZeroResidueTerm_eq_coeff_mul_cpow]

/-- For positive real scales `a < b`, the exact complex Perron edge factors through the ratio
`b/a`.  The statement preserves the full complex phase. -/
theorem nontrivialZeroResidueTerm_edge_factorization
    (rho : {z : ℂ // IsNontrivialZetaZero z}) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    nontrivialZeroResidueTerm b rho - nontrivialZeroResidueTerm a rho =
      nontrivialZeroResidueTerm a rho * (((b / a : ℝ) : ℂ) ^ (rho : ℂ) - 1) := by
  have hb : 0 < b := lt_trans ha hab
  have hratio : 0 ≤ b / a := (div_pos hb ha).le
  have hscale : b = a * (b / a) := by field_simp
  have hpow : (b : ℂ) ^ (rho : ℂ) =
      (a : ℂ) ^ (rho : ℂ) * ((b / a : ℝ) : ℂ) ^ (rho : ℂ) := by
    conv_lhs => rw [hscale]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le hratio]
  rw [nontrivialZeroResidueTerm_eq_coeff_mul_cpow,
    nontrivialZeroResidueTerm_eq_coeff_mul_cpow, hpow]
  ring

/-- The mirror-row edge factorization is the same identity instantiated on the true functional
mirror, with no equality between the two row coefficients assumed. -/
theorem mirrorResidueTerm_edge_factorization
    (rho : {z : ℂ // IsNontrivialZetaZero z}) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    nontrivialZeroResidueTerm b (reflectConjZero rho) -
        nontrivialZeroResidueTerm a (reflectConjZero rho) =
      nontrivialZeroResidueTerm a (reflectConjZero rho) *
        (((b / a : ℝ) : ℂ) ^
          ((reflectConjZero rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) - 1) :=
  nontrivialZeroResidueTerm_edge_factorization (reflectConjZero rho) ha hab

/-- Exact factorization of one reflected-difference edge into the two row-sensitive factors. -/
theorem reflectedResidueDifference_edge_factorization
    (rho : {z : ℂ // IsNontrivialZetaZero z}) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    reflectedResidueDifference rho b - reflectedResidueDifference rho a =
      nontrivialZeroResidueTerm a rho * (((b / a : ℝ) : ℂ) ^ (rho : ℂ) - 1) -
      nontrivialZeroResidueTerm a (reflectConjZero rho) *
        (((b / a : ℝ) : ℂ) ^
          ((reflectConjZero rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) - 1) := by
  have hrow := nontrivialZeroResidueTerm_edge_factorization rho ha hab
  have hmirror := mirrorResidueTerm_edge_factorization rho ha hab
  unfold reflectedResidueDifference
  linear_combination hrow - hmirror

namespace SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

private theorem primeScale_pos (n : ℕ) : (0 : ℝ) < (RhGap.p n : ℝ) := by
  exact_mod_cast (RhGap.p_prime n).pos

private theorem primeScale_step_lt (n : ℕ) :
    (RhGap.p n : ℝ) < (RhGap.p (n + 1) : ℝ) := by
  exact_mod_cast RhGap.p_strictMono (Nat.lt_succ_self n)

/-- **C9-C.** Full complex four-vertex substitution.  All coefficients, exponents, scales and
phases remain present. -/
theorem firstReturnTotalCurl_eq_perron_complex_closedForm :
    X.firstReturnTotalCurl =
      ((RhGap.reflectedRowCoeff X.zero *
            ((RhGap.p (X.start + 1) : ℝ) : ℂ) ^ (X.zero : ℂ) -
          RhGap.reflectedRowCoeff X.mirror *
            ((RhGap.p (X.start + 1) : ℝ) : ℂ) ^ (X.mirror : ℂ)) -
        (RhGap.reflectedRowCoeff X.zero *
            ((RhGap.p X.start : ℝ) : ℂ) ^ (X.zero : ℂ) -
          RhGap.reflectedRowCoeff X.mirror *
            ((RhGap.p X.start : ℝ) : ℂ) ^ (X.mirror : ℂ))) -
      ((RhGap.reflectedRowCoeff X.zero *
            ((RhGap.p X.finish : ℝ) : ℂ) ^ (X.zero : ℂ) -
          RhGap.reflectedRowCoeff X.mirror *
            ((RhGap.p X.finish : ℝ) : ℂ) ^ (X.mirror : ℂ)) -
        (RhGap.reflectedRowCoeff X.zero *
            ((RhGap.p X.last : ℝ) : ℂ) ^ (X.zero : ℂ) -
          RhGap.reflectedRowCoeff X.mirror *
            ((RhGap.p X.last : ℝ) : ℂ) ^ (X.mirror : ℂ))) := by
  rw [X.firstReturnTotalCurl_eq_reflectedDifference_fourPoint]
  simp only [RhGap.reflectedResidueDifference_eq_coeff_mul_cpow]

/-- **C9-D.** The two endpoint increments factored independently by the first and last prime
ratios.  The theorem does not identify those ratios or the two increments. -/
theorem firstReturnTotalCurl_eq_endpoint_ratio_factorization :
    X.firstReturnTotalCurl =
      (RhGap.nontrivialZeroResidueTerm (RhGap.p X.start : ℝ) X.zero *
          ((((RhGap.p (X.start + 1) : ℝ) / (RhGap.p X.start : ℝ) : ℝ) : ℂ) ^
              (X.zero : ℂ) - 1) -
        RhGap.nontrivialZeroResidueTerm (RhGap.p X.start : ℝ) X.mirror *
          ((((RhGap.p (X.start + 1) : ℝ) / (RhGap.p X.start : ℝ) : ℝ) : ℂ) ^
              (X.mirror : ℂ) - 1)) -
      (RhGap.nontrivialZeroResidueTerm (RhGap.p X.last : ℝ) X.zero *
          ((((RhGap.p X.finish : ℝ) / (RhGap.p X.last : ℝ) : ℝ) : ℂ) ^
              (X.zero : ℂ) - 1) -
        RhGap.nontrivialZeroResidueTerm (RhGap.p X.last : ℝ) X.mirror *
          ((((RhGap.p X.finish : ℝ) / (RhGap.p X.last : ℝ) : ℝ) : ℂ) ^
              (X.mirror : ℂ) - 1)) := by
  rw [X.firstReturnTotalCurl_eq_reflectedDifference_fourPoint,
    RhGap.reflectedResidueDifference_edge_factorization X.zero
      (primeScale_pos X.start) (primeScale_step_lt X.start)]
  have hlast : (RhGap.p X.last : ℝ) < (RhGap.p X.finish : ℝ) := by
    rw [← X.last_succ_eq_finish]
    exact primeScale_step_lt X.last
  rw [RhGap.reflectedResidueDifference_edge_factorization X.zero
    (primeScale_pos X.last) hlast]

#print axioms RhGap.reflectedResidueDifference_eq_coeff_mul_cpow
#print axioms RhGap.nontrivialZeroResidueTerm_edge_factorization
#print axioms RhGap.mirrorResidueTerm_edge_factorization
#print axioms RhGap.reflectedResidueDifference_edge_factorization
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.firstReturnTotalCurl_eq_perron_complex_closedForm
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.firstReturnTotalCurl_eq_endpoint_ratio_factorization

end FullyAlignedSameEventContext
end SemanticTransportClosure20260821
end RhGap
