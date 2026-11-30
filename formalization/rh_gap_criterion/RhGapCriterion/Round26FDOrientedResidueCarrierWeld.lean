/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FCGlobalLaurentProvenance

/-!
# Round 26-FD — oriented true-zero residue and canonical carrier base-change weld

This module does not assume oriented fidelity.  It carries the already-proved true-zero
singular datum through the canonical ET decomposition and then uses EX's exact base-change
identity.  The output is a canonical analytic-to-holonomy weld: the block holonomy is the
ratio of the same nonzero oriented Laurent datum expressed at two carrier bases.

The last reflected-fiber equality is deliberately not assumed here.
-/

open Complex Filter
open scoped Topology

noncomputable section

namespace RhGap

private theorem tendsto_centered_factor_zero (ρ : ℂ) :
    Tendsto (fun w : ℂ => w - ρ) (𝓝[≠] ρ) (𝓝 0) := by
  have h : Tendsto (fun w : ℂ => w - ρ) (𝓝 ρ) (𝓝 (ρ - ρ)) :=
    ((continuous_id.sub continuous_const).tendsto ρ)
  simpa using h.mono_left nhdsWithin_le_nhds

/-- The entire finite correction does not alter the true-zero residue of the global tail. -/
theorem tendsto_mul_globalTailContinuation_zero
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    Tendsto (fun w : ℂ => (w - ρ) * globalTailContinuation w) (𝓝[≠] ρ)
      (𝓝 (-(zetaZeroMultiplicity ρ : ℂ))) := by
  have hmain := tendsto_mul_primeGrammarChannelContinuation_zero hρ hre
  have hcorrCont : ContinuousAt crossInitialCorrection ρ :=
    (crossInitialCorrection_differentiable.analyticAt ρ).continuousAt
  have hcorrZero :
      Tendsto (fun w : ℂ => (w - ρ) * crossInitialCorrection w) (𝓝[≠] ρ) (𝓝 0) := by
    simpa using (tendsto_centered_factor_zero ρ).mul
      (hcorrCont.tendsto.mono_left nhdsWithin_le_nhds)
  have hsub := hmain.sub hcorrZero
  rw [show (-(zetaZeroMultiplicity ρ : ℂ))
      = (-(zetaZeroMultiplicity ρ : ℂ)) - 0 from by ring]
  apply hsub.congr'
  filter_upwards [] with w
  unfold globalTailContinuation
  ring

/-- The cross continuation carries one half of the global true-zero residue whenever the
adjacent-correlation continuation is analytic at the zero. -/
theorem tendsto_mul_crossChannelContinuation_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ)
    (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    Tendsto (fun w : ℂ => (w - ρ) * crossChannelContinuation Corr w) (𝓝[≠] ρ)
      (𝓝 ((1 / 2 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)))) := by
  have hG := tendsto_mul_globalTailContinuation_zero hρ hre
  have hCorrZero :
      Tendsto (fun w : ℂ => (w - ρ) * Corr w) (𝓝[≠] ρ) (𝓝 0) := by
    simpa using (tendsto_centered_factor_zero ρ).mul
      (hCorrAna.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hGhalf :
      Tendsto (fun w : ℂ => (1 / 2 : ℂ) * ((w - ρ) * globalTailContinuation w))
        (𝓝[≠] ρ) (𝓝 ((1 / 2 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)))) :=
    tendsto_const_nhds.mul hG
  have hChalf :
      Tendsto (fun w : ℂ => (1 / 2 : ℂ) * ((w - ρ) * Corr w))
        (𝓝[≠] ρ) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hCorrZero
  have hsub := hGhalf.sub hChalf
  rw [show (1 / 2 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ))
      = (1 / 2 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)) - 0 from by ring]
  apply hsub.congr'
  filter_upwards [] with w
  unfold crossChannelContinuation
  ring

/-- The holomorphic coboundary contributes zero to the true-zero residue. -/
theorem tendsto_mul_coboundaryChannelLimit_zero
    {ρ : ℂ} (hre : (1 : ℝ) / 2 < ρ.re) :
    Tendsto (fun w : ℂ => (w - ρ) * coboundaryChannelLimit w) (𝓝[≠] ρ) (𝓝 0) := by
  have hzpos : 0 < ρ.re := lt_trans (by norm_num) hre
  have hCob := (coboundaryChannelLimit_analyticAt hzpos).continuousAt
  simpa using (tendsto_centered_factor_zero ρ).mul
    (hCob.tendsto.mono_left nhdsWithin_le_nhds)

/-- Exact true-zero residue datum in the `tau15` orientation. -/
theorem tendsto_mul_orientedTau15Cont_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ)
    (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    Tendsto (fun w : ℂ => (w - ρ) * orientedTau15Cont Corr w) (𝓝[≠] ρ)
      (𝓝 ((1 / 4 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)))) := by
  have hCross := tendsto_mul_crossChannelContinuation_zero hCorrAna hρ hre
  have hCob := tendsto_mul_coboundaryChannelLimit_zero hre
  have hadd := hCross.add hCob
  have hhalf :
      Tendsto
        (fun w : ℂ => (1 / 2 : ℂ) *
          ((w - ρ) * crossChannelContinuation Corr w
            + (w - ρ) * coboundaryChannelLimit w))
        (𝓝[≠] ρ)
        (𝓝 ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)) + 0))) :=
    tendsto_const_nhds.mul hadd
  rw [show (1 / 4 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ))
      = (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)) + 0) from by ring]
  apply hhalf.congr'
  filter_upwards [] with w
  unfold orientedTau15Cont
  ring

/-- Exact true-zero residue datum in the `tau51` orientation. -/
theorem tendsto_mul_orientedTau51Cont_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ)
    (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    Tendsto (fun w : ℂ => (w - ρ) * orientedTau51Cont Corr w) (𝓝[≠] ρ)
      (𝓝 ((1 / 4 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)))) := by
  have hCross := tendsto_mul_crossChannelContinuation_zero hCorrAna hρ hre
  have hCob := tendsto_mul_coboundaryChannelLimit_zero hre
  have hsub := hCross.sub hCob
  have hhalf :
      Tendsto
        (fun w : ℂ => (1 / 2 : ℂ) *
          ((w - ρ) * crossChannelContinuation Corr w
            - (w - ρ) * coboundaryChannelLimit w))
        (𝓝[≠] ρ)
        (𝓝 ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)) - 0))) :=
    tendsto_const_nhds.mul hsub
  rw [show (1 / 4 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ))
      = (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)) - 0) from by ring]
  apply hhalf.congr'
  filter_upwards [] with w
  unfold orientedTau51Cont
  ring

/-- Port-Perron residue of the first oriented continuation. -/
theorem residue_orientedTau15Cont_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ)
    (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    residue (orientedTau15Cont Corr) ρ
      = (1 / 4 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)) :=
  residue_eq_of_tendsto (tendsto_mul_orientedTau15Cont_zero hCorrAna hρ hre)

/-- Port-Perron residue of the second oriented continuation. -/
theorem residue_orientedTau51Cont_zero
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ)
    (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    residue (orientedTau51Cont Corr) ρ
      = (1 / 4 : ℂ) * (-(zetaZeroMultiplicity ρ : ℂ)) :=
  residue_eq_of_tendsto (tendsto_mul_orientedTau51Cont_zero hCorrAna hρ hre)

/-- The residue-zero coboundary implication is now realized on the actual oriented pair. -/
theorem residue_orientedTau15_eq_tau51
    {Corr : ℂ → ℂ} {ρ : ℂ}
    (hCorrAna : AnalyticAt ℂ Corr ρ)
    (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    residue (orientedTau15Cont Corr) ρ = residue (orientedTau51Cont Corr) ρ := by
  rw [residue_orientedTau15Cont_zero hCorrAna hρ hre,
    residue_orientedTau51Cont_zero hCorrAna hρ hre]

/-- The common oriented true-zero residue is nonzero. -/
theorem residue_orientedTau15Cont_ne_zero
    {Corr : ℂ → ℂ} (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hCorrAna : AnalyticAt ℂ Corr (ρ : ℂ)) (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue (orientedTau15Cont Corr) (ρ : ℂ) ≠ 0 := by
  rw [residue_orientedTau15Cont_zero hCorrAna ρ.property.1 hre]
  apply mul_ne_zero
  · norm_num
  · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (zetaZeroMultiplicity_pos ρ.property.1).ne')

/-- Canonical common oriented singular datum, independent of a free normalization. -/
noncomputable def carrierOrientedResidue
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ :=
  (1 / 4 : ℂ) * (-(zetaZeroMultiplicity (ρ : ℂ) : ℂ))

/-- The same singular datum expressed at a carrier base `M`. -/
noncomputable def carrierBaseLaurentDatum
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) : ℂ :=
  (canonicalCarrier ρ).accumulationConstant M * carrierOrientedResidue ρ

theorem carrierOrientedResidue_ne_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) : carrierOrientedResidue ρ ≠ 0 := by
  unfold carrierOrientedResidue
  apply mul_ne_zero
  · norm_num
  · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (zetaZeroMultiplicity_pos ρ.property.1).ne')

theorem canonicalCarrier_accumulationConstant_ne_zero_at
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) :
    (canonicalCarrier ρ).accumulationConstant M ≠ 0 := by
  unfold CanonicalTrueZeroTransformedGrammarCarrier.accumulationConstant
  simp only [canonicalCarrier_source, canonicalCarrier_basePoint]
  exact div_ne_zero (reflectedRowCoeff_ne_zero ρ)
    (towerCharacter_ne_zero (p_pos_real M) (ρ : ℂ))

/-- **Canonical analytic-to-holonomy weld.**  The block holonomy is the ratio of the SAME
nonzero true-zero Laurent datum expressed at the two accumulation bases. -/
theorem carrierBaseLaurentDatum_ratio_eq_blockHolonomy
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) {M N : ℕ} (hMN : M ≤ N) :
    carrierBaseLaurentDatum ρ M / carrierBaseLaurentDatum ρ N
      = (canonicalCarrier ρ).toBlockHolonomy M N := by
  rw [canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio ρ hMN]
  unfold carrierBaseLaurentDatum
  have hR := carrierOrientedResidue_ne_zero ρ
  have hAM := canonicalCarrier_accumulationConstant_ne_zero_at ρ M
  have hAN := canonicalCarrier_accumulationConstant_ne_zero_at ρ N
  field_simp

/-- The `[2,4)` analytic base-change ratio is exactly the `(0,1)` reflected-cross transport
entry. -/
theorem carrierBaseLaurentDatum_ratio_eq_crossTransport_zero_one
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    carrierBaseLaurentDatum ρ 2 / carrierBaseLaurentDatum ρ 4
      = TrueZeroReflectedCrossTransport (ρ : ℂ) 0 1 := by
  rw [carrierBaseLaurentDatum_ratio_eq_blockHolonomy ρ (by norm_num),
    canonicalCarrier_toBlockHolonomy_eq_crossTransport_zero_one]

/-- The reflected point uses the same multiplicity datum, but a reflected accumulation
normalization.  Its `[2,4)` ratio is exactly the `(1,0)` transport entry. -/
theorem carrierBaseLaurentDatum_reflected_ratio_eq_crossTransport_one_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    carrierBaseLaurentDatum (reflectConjZero ρ) 2
        / carrierBaseLaurentDatum (reflectConjZero ρ) 4
      = TrueZeroReflectedCrossTransport (ρ : ℂ) 1 0 := by
  rw [carrierBaseLaurentDatum_ratio_eq_blockHolonomy (reflectConjZero ρ) (by norm_num),
    canonicalCarrier_reflected_toBlockHolonomy_eq_crossTransport_one_zero]

end RhGap

#check @RhGap.tendsto_mul_globalTailContinuation_zero
#check @RhGap.tendsto_mul_crossChannelContinuation_zero
#check @RhGap.tendsto_mul_coboundaryChannelLimit_zero
#check @RhGap.tendsto_mul_orientedTau15Cont_zero
#check @RhGap.tendsto_mul_orientedTau51Cont_zero
#check @RhGap.residue_orientedTau15Cont_zero
#check @RhGap.residue_orientedTau51Cont_zero
#check @RhGap.residue_orientedTau15_eq_tau51
#check @RhGap.residue_orientedTau15Cont_ne_zero
#check @RhGap.carrierBaseLaurentDatum_ratio_eq_blockHolonomy
#check @RhGap.carrierBaseLaurentDatum_ratio_eq_crossTransport_zero_one
#check @RhGap.carrierBaseLaurentDatum_reflected_ratio_eq_crossTransport_one_zero

#print axioms RhGap.tendsto_mul_globalTailContinuation_zero
#print axioms RhGap.tendsto_mul_crossChannelContinuation_zero
#print axioms RhGap.tendsto_mul_coboundaryChannelLimit_zero
#print axioms RhGap.tendsto_mul_orientedTau15Cont_zero
#print axioms RhGap.tendsto_mul_orientedTau51Cont_zero
#print axioms RhGap.residue_orientedTau15Cont_zero
#print axioms RhGap.residue_orientedTau51Cont_zero
#print axioms RhGap.residue_orientedTau15_eq_tau51
#print axioms RhGap.residue_orientedTau15Cont_ne_zero
#print axioms RhGap.carrierBaseLaurentDatum_ratio_eq_blockHolonomy
#print axioms RhGap.carrierBaseLaurentDatum_ratio_eq_crossTransport_zero_one
#print axioms RhGap.carrierBaseLaurentDatum_reflected_ratio_eq_crossTransport_one_zero
