/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FEAccumulatedCarrierResidueRealization
import RhGapCriterion.Round26FDPerronCarrierHolonomy
import RhGapCriterion.Round26FIPivotReflectionCovarianceAudit

/-!
# Tour 10EH / Round 26-FJ — single-lock composition

This module composes the reflected-zero multiplicity infrastructure with the oriented
Laurent datum, and the canonical two-edge prime pivot with carrier holonomy.  Every result is
unconditional.  No result assumes oriented fidelity, a critical real part, normality,
unitarity, or an external conjecture.
-/

open Complex

noncomputable section

namespace RhGap

/-! ## P2 — the common reflected singular datum -/

/-- `NONTERMINAL_COMPOSITION`: reflection preserves the actual oriented singular datum, not
only its multiplicity.  This remains valid for a hypothetical off-critical true zero. -/
theorem carrierOrientedResidue_reflect
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    carrierOrientedResidue (reflectConjZero rho) = carrierOrientedResidue rho := by
  unfold carrierOrientedResidue
  rw [reflectConjZero_multiplicity]

/-- `NONTERMINAL_COMPOSITION`: after substituting the common singular datum, the reflected
base Laurent datum differs only through the reflected accumulation constant. -/
theorem carrierBaseLaurentDatum_reflect_eq_common_residue
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) :
    carrierBaseLaurentDatum (reflectConjZero rho) M
      = (canonicalCarrier (reflectConjZero rho)).accumulationConstant M
          * carrierOrientedResidue rho := by
  rw [carrierBaseLaurentDatum, carrierOrientedResidue_reflect]

/-- `NONTERMINAL_COMPOSITION`: exact isolation of all remaining reflection dependence at one
base.  The common nonzero singular datum cancels; no equality of accumulation constants is
assumed. -/
theorem carrierBaseLaurentDatum_reflection_ratio_eq_accumulation_ratio
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) :
    carrierBaseLaurentDatum (reflectConjZero rho) M / carrierBaseLaurentDatum rho M
      = (canonicalCarrier (reflectConjZero rho)).accumulationConstant M
          / (canonicalCarrier rho).accumulationConstant M := by
  rw [carrierBaseLaurentDatum_reflect_eq_common_residue, carrierBaseLaurentDatum]
  have hR := carrierOrientedResidue_ne_zero rho
  have hA := canonicalCarrier_accumulationConstant_ne_zero_at rho M
  field_simp

/-- `NONTERMINAL_COMPOSITION`: expanded form of the remaining dependence.  It consists of
the already-audited reflected/source ratio and the squared-modulus factor of the tower
character at the chosen base.  Neither factor is asserted to be one. -/
theorem accumulationConstant_reflection_ratio_exact
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) :
    (canonicalCarrier (reflectConjZero rho)).accumulationConstant M
        / (canonicalCarrier rho).accumulationConstant M
      = (canonicalCarrier rho).reflectedSource / (canonicalCarrier rho).source
          * (towerCharacter (p M : ℝ) (rho : ℂ)
            * (starRingEnd ℂ) (towerCharacter (p M : ℝ) (rho : ℂ))) := by
  unfold CanonicalTrueZeroTransformedGrammarCarrier.accumulationConstant
  simp only [canonicalCarrier_source, canonicalCarrier_reflectedSource,
    canonicalCarrier_basePoint, reflectConjZero_coe]
  rw [towerCharacter_reflect (p_pos_real M)]
  have hSource := reflectedRowCoeff_ne_zero rho
  have hReflectSource := reflectedRowCoeff_ne_zero (reflectConjZero rho)
  have hQ := towerCharacter_ne_zero (p_pos_real M) (rho : ℂ)
  have hConjQ : (starRingEnd ℂ) (towerCharacter (p M : ℝ) (rho : ℂ)) ≠ 0 := by
    change star (towerCharacter (p M : ℝ) (rho : ℂ)) ≠ 0
    exact star_ne_zero.mpr hQ
  field_simp

/-- `NONTERMINAL_COMPOSITION`: final P2 formula for the reflected Laurent data themselves.
The common singular datum has disappeared completely; precisely the source ratio and the
radial squared-modulus factor remain. -/
theorem carrierBaseLaurentDatum_reflection_ratio_exact
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) :
    carrierBaseLaurentDatum (reflectConjZero rho) M / carrierBaseLaurentDatum rho M
      = (canonicalCarrier rho).reflectedSource / (canonicalCarrier rho).source
          * (towerCharacter (p M : ℝ) (rho : ℂ)
            * (starRingEnd ℂ) (towerCharacter (p M : ℝ) (rho : ℂ))) := by
  rw [carrierBaseLaurentDatum_reflection_ratio_eq_accumulation_ratio,
    accumulationConstant_reflection_ratio_exact]

/-! ## P3 — the exact two-incidence block law around the pivot -/

/-- `IDENTITY`: carrier holonomy composes at every intermediate prime index. -/
theorem canonicalCarrier_toBlockHolonomy_comp
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    {M K N : ℕ} (hMK : M ≤ K) (hKN : K ≤ N) :
    (canonicalCarrier rho).toBlockHolonomy M N
      = (canonicalCarrier rho).toBlockHolonomy M K
          * (canonicalCarrier rho).toBlockHolonomy K N := by
  rw [canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio rho (hMK.trans hKN),
    canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio rho hMK,
    canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio rho hKN]
  have hqM := towerCharacter_ne_zero (p_pos_real M) (rho : ℂ)
  have hqK := towerCharacter_ne_zero (p_pos_real K) (rho : ℂ)
  field_simp

/-- `IDENTITY`: reflection sends every carrier block holonomy to the inverse of its complex
conjugate.  This is reciprocal-conjugate covariance, not oriented fidelity. -/
theorem canonicalCarrier_toBlockHolonomy_reflect
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    {M N : ℕ} (hMN : M ≤ N) :
    (canonicalCarrier (reflectConjZero rho)).toBlockHolonomy M N
      = ((starRingEnd ℂ) ((canonicalCarrier rho).toBlockHolonomy M N))⁻¹ := by
  rw [canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio _ hMN,
    canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio rho hMN,
    reflectConjZero_coe, towerCharacter_reflect (p_pos_real N),
    towerCharacter_reflect (p_pos_real M), map_div₀]
  rw [inv_div_inv, inv_div]

/-- `NONTERMINAL_COMPOSITION`: on the canonical grammatical cell, the `tau51` incoming edge
and `tau15` outgoing edge compose through the pivot `p 3`, while reflection acts on each
incidence by reciprocal conjugation.  The formula remains valid off the critical line. -/
theorem canonical_tau51_tau15_reflected_blockHolonomy_relation
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    transformOf (p 2 % 6) (p 3 % 6) = Transform6.tau51
      ∧ transformOf (p 3 % 6) (p 4 % 6) = Transform6.tau15
      ∧ (canonicalCarrier (reflectConjZero rho)).toBlockHolonomy 2 4
          = ((starRingEnd ℂ) ((canonicalCarrier rho).toBlockHolonomy 2 3))⁻¹
              * ((starRingEnd ℂ) ((canonicalCarrier rho).toBlockHolonomy 3 4))⁻¹ := by
  refine ⟨canonical_pivot_edges.1, canonical_pivot_edges.2, ?_⟩
  rw [canonicalCarrier_toBlockHolonomy_comp (reflectConjZero rho) (K := 3)
      (by norm_num) (by norm_num),
    canonicalCarrier_toBlockHolonomy_reflect rho (by norm_num : 2 ≤ 3),
    canonicalCarrier_toBlockHolonomy_reflect rho (by norm_num : 3 ≤ 4)]

/-! ## P4 — exact reflection/orientation continuation commutator -/

/-- `IDENTITY`: the exact correction to reflection exchanging `tau15` and `tau51`.  It is a
generic algebraic identity for an arbitrary correlation continuation `Corr`; no functional
equation for `Corr` is assumed.  Thus the commutator vanishes exactly when the displayed
cross/coboundary correction vanishes, a condition not proved here. -/
theorem orientedTau_reflection_orientation_commutator
    (Corr : ℂ → ℂ) (s : ℂ) :
    orientedTau15Cont Corr (1 - (starRingEnd ℂ) s)
        - (starRingEnd ℂ) (orientedTau51Cont Corr s)
      = (1 / 2 : ℂ) *
          ((crossChannelContinuation Corr (1 - (starRingEnd ℂ) s)
              - (starRingEnd ℂ) (crossChannelContinuation Corr s))
            + (coboundaryChannelLimit (1 - (starRingEnd ℂ) s)
              + (starRingEnd ℂ) (coboundaryChannelLimit s))) := by
  unfold orientedTau15Cont orientedTau51Cont
  rw [map_div₀, map_sub, Complex.conj_ofNat]
  ring

end RhGap

#check @RhGap.carrierOrientedResidue_reflect
#check @RhGap.carrierBaseLaurentDatum_reflect_eq_common_residue
#check @RhGap.carrierBaseLaurentDatum_reflection_ratio_eq_accumulation_ratio
#check @RhGap.accumulationConstant_reflection_ratio_exact
#check @RhGap.carrierBaseLaurentDatum_reflection_ratio_exact
#check @RhGap.canonicalCarrier_toBlockHolonomy_comp
#check @RhGap.canonicalCarrier_toBlockHolonomy_reflect
#check @RhGap.canonical_tau51_tau15_reflected_blockHolonomy_relation
#check @RhGap.orientedTau_reflection_orientation_commutator

#print axioms RhGap.carrierOrientedResidue_reflect
#print axioms RhGap.carrierBaseLaurentDatum_reflect_eq_common_residue
#print axioms RhGap.carrierBaseLaurentDatum_reflection_ratio_eq_accumulation_ratio
#print axioms RhGap.accumulationConstant_reflection_ratio_exact
#print axioms RhGap.carrierBaseLaurentDatum_reflection_ratio_exact
#print axioms RhGap.canonicalCarrier_toBlockHolonomy_comp
#print axioms RhGap.canonicalCarrier_toBlockHolonomy_reflect
#print axioms RhGap.canonical_tau51_tau15_reflected_blockHolonomy_relation
#print axioms RhGap.orientedTau_reflection_orientation_commutator
