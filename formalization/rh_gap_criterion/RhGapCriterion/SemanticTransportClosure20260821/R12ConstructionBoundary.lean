/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ActualGrammarReversalNaturality
import RhGapCriterion.Round26FJSingleLockComposition

/-!
# R12 construction boundary — normalization/base-change form

This module prevents a historical route from being rediscovered under a new name.
For a true zero `rho`, compare at each prime base `M` the accumulation normalization of the
reflected carrier with that of the direct carrier.  The ratio is

    A_ref(M) / A(M).

Equality of this reflection ratio at two distinct bases is EXACTLY equality of the two block
holonomies.  On `[2,4)` that is exactly equality of the two reflected-cross transport entries,
hence exactly the matrix R12 commutator and criticality.

Therefore any future argument called "common normalization", "same factor", "base-independent
reflection weld" or equivalent must not be counted as an independent producer unless it is
proved from genuinely earlier mathematics: as a bare property it is another exact readout of
R12/RH.
-/

open Complex Matrix

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- Ratio between reflected and direct accumulation normalizations at one real prime base. -/
def reflectionAccumulationRatio
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (M : ℕ) : ℂ :=
  (RhGap.canonicalCarrier (RhGap.reflectConjZero rho)).accumulationConstant M
    / (RhGap.canonicalCarrier rho).accumulationConstant M

/-- The historical FJ calculation gives the exact value of the reflection-normalization
ratio.  Its source factor is base-independent; all base dependence is in the tower modulus
factor. -/
theorem reflectionAccumulationRatio_exact
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (M : ℕ) :
    reflectionAccumulationRatio rho M
      = (RhGap.canonicalCarrier rho).reflectedSource
          / (RhGap.canonicalCarrier rho).source
          * (RhGap.towerCharacter (RhGap.p M : ℝ) (rho : ℂ)
            * (starRingEnd ℂ) (RhGap.towerCharacter (RhGap.p M : ℝ) (rho : ℂ))) := by
  exact RhGap.accumulationConstant_reflection_ratio_exact rho M

/-- Pure base-change algebra: equality of reflection-normalization ratios at `M,N` is
exactly equality of the direct and reflected block holonomies on `[M,N)`. -/
theorem reflectionAccumulationRatio_eq_iff_blockHolonomy_eq
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    {M N : ℕ} (hMN : M ≤ N) :
    reflectionAccumulationRatio rho M = reflectionAccumulationRatio rho N
      ↔
    (RhGap.canonicalCarrier rho).toBlockHolonomy M N
      = (RhGap.canonicalCarrier (RhGap.reflectConjZero rho)).toBlockHolonomy M N := by
  rw [RhGap.canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio rho hMN,
    RhGap.canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio
      (RhGap.reflectConjZero rho) hMN]
  unfold reflectionAccumulationRatio
  have hAM := RhGap.canonicalCarrier_accumulationConstant_ne_zero_at rho M
  have hAN := RhGap.canonicalCarrier_accumulationConstant_ne_zero_at rho N
  have hBM := RhGap.canonicalCarrier_accumulationConstant_ne_zero_at
    (RhGap.reflectConjZero rho) M
  have hBN := RhGap.canonicalCarrier_accumulationConstant_ne_zero_at
    (RhGap.reflectConjZero rho) N
  constructor
  · intro h
    have hcross := (div_eq_div_iff hAM hAN).mp h
    apply (div_eq_div_iff hAN hBN).mpr
    calc
      (RhGap.canonicalCarrier rho).accumulationConstant M
          * (RhGap.canonicalCarrier (RhGap.reflectConjZero rho)).accumulationConstant N
          = (RhGap.canonicalCarrier (RhGap.reflectConjZero rho)).accumulationConstant N
              * (RhGap.canonicalCarrier rho).accumulationConstant M := by ring
      _ = (RhGap.canonicalCarrier (RhGap.reflectConjZero rho)).accumulationConstant M
              * (RhGap.canonicalCarrier rho).accumulationConstant N := hcross.symm
  · intro h
    have hcross := (div_eq_div_iff hAN hBN).mp h
    apply (div_eq_div_iff hAM hAN).mpr
    calc
      (RhGap.canonicalCarrier (RhGap.reflectConjZero rho)).accumulationConstant M
          * (RhGap.canonicalCarrier rho).accumulationConstant N
          = (RhGap.canonicalCarrier rho).accumulationConstant M
              * (RhGap.canonicalCarrier (RhGap.reflectConjZero rho)).accumulationConstant N :=
            hcross.symm
      _ = (RhGap.canonicalCarrier (RhGap.reflectConjZero rho)).accumulationConstant N
              * (RhGap.canonicalCarrier rho).accumulationConstant M := by ring

/-- On the actual historical return block `[2,4)`, the preceding construction statement is
exactly equality of the two real cross-transport directions. -/
theorem reflectionAccumulationRatio_two_eq_four_iff_crossTransport_entries
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    reflectionAccumulationRatio rho 2 = reflectionAccumulationRatio rho 4
      ↔ RhGap.TrueZeroReflectedCrossTransport (rho : ℂ) 0 1
          = RhGap.TrueZeroReflectedCrossTransport (rho : ℂ) 1 0 := by
  rw [reflectionAccumulationRatio_eq_iff_blockHolonomy_eq rho (by norm_num : 2 ≤ 4),
    RhGap.canonicalCarrier_toBlockHolonomy_eq_crossTransport_zero_one,
    RhGap.canonicalCarrier_reflected_toBlockHolonomy_eq_crossTransport_one_zero]

/-- Removing the common nonzero height phase is reversible: transport-entry equality and
operator-entry equality carry exactly the same force. -/
theorem crossTransport_entries_eq_iff_crossOperator_entries (rho : ℂ) :
    RhGap.TrueZeroReflectedCrossTransport rho 0 1
        = RhGap.TrueZeroReflectedCrossTransport rho 1 0
      ↔
    RhGap.TrueZeroReflectedCrossOperator rho 0 1
        = RhGap.TrueZeroReflectedCrossOperator rho 1 0 := by
  constructor
  · intro h
    simp only [RhGap.TrueZeroReflectedCrossOperator, Matrix.smul_apply]
    exact congrArg (fun z : ℂ => (RhGap.crossHeightPhase rho.im)⁻¹ * z) h
  · intro h
    simp only [RhGap.TrueZeroReflectedCrossOperator, Matrix.smul_apply] at h
    exact mul_left_cancel₀ (inv_ne_zero (RhGap.crossHeightPhase_ne_zero rho.im)) h

/-- Hence base-independence of the reflected/direct normalization ratio on `[2,4)` is already
exactly criticality.  It is a readout, not a producer. -/
theorem reflectionAccumulationRatio_two_eq_four_iff_critical
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    reflectionAccumulationRatio rho 2 = reflectionAccumulationRatio rho 4
      ↔ (rho : ℂ).re = 1 / 2 := by
  rw [reflectionAccumulationRatio_two_eq_four_iff_crossTransport_entries,
    crossTransport_entries_eq_iff_crossOperator_entries,
    RhGap.orientedFidelity_at_rho_iff_critical]

namespace MasterOffLineSemanticCase

variable {T : ℝ} (C : MasterOffLineSemanticCase T)

/-- On the exact master semantic case, matrix R12 is equivalent to the historical
base-independent reflection-normalization weld.  This closes the aliasing between the new
semantic vocabulary and the old common-factor family. -/
theorem R12MatrixNaturality_iff_reflectionAccumulationRatio_baseIndependent :
    C.R12MatrixNaturality
      ↔ reflectionAccumulationRatio C.zero 2 = reflectionAccumulationRatio C.zero 4 := by
  rw [C.R12MatrixNaturality_iff_critical,
    reflectionAccumulationRatio_two_eq_four_iff_critical]

end MasterOffLineSemanticCase

#print axioms RhGap.SemanticTransportClosure20260821.reflectionAccumulationRatio_exact
#print axioms RhGap.SemanticTransportClosure20260821.reflectionAccumulationRatio_eq_iff_blockHolonomy_eq
#print axioms RhGap.SemanticTransportClosure20260821.reflectionAccumulationRatio_two_eq_four_iff_critical
#print axioms RhGap.SemanticTransportClosure20260821.MasterOffLineSemanticCase.R12MatrixNaturality_iff_reflectionAccumulationRatio_baseIndependent

end RhGap.SemanticTransportClosure20260821
