/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FDOrientedResidueCarrierWeld

/-!
# Round 26-FE — the carrier base datum is an actual transformed-channel residue

FD defined `carrierBaseLaurentDatum` and showed that ratios of those data are the block
holonomies.  This module closes the remaining realization gap: the datum at base `M` is
literally the residue, at the common transformed coordinate `1/2`, of the accumulated carrier
continuation obtained by translating the canonical oriented continuation by `rho - 1/2` and
multiplying by the carrier accumulation constant.

No fidelity or reflected equality is assumed.
-/

open Complex Filter Set
open scoped Topology

noncomputable section

namespace RhGap

private theorem tendsto_carrier_shift_punctured (ρ : ℂ) :
    Tendsto (fun s : ℂ => s + (ρ - 1 / 2)) (𝓝[≠] (1 / 2 : ℂ)) (𝓝[≠] ρ) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto (fun s : ℂ => s + (ρ - 1 / 2)) (𝓝 (1 / 2 : ℂ))
        (𝓝 ((1 / 2 : ℂ) + (ρ - 1 / 2))) :=
      (continuous_id.add continuous_const).tendsto (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) + (ρ - 1 / 2) = ρ from by ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [mem_compl_iff, mem_singleton_iff] at hs ⊢
    intro hEq
    apply hs
    linear_combination hEq

/-- Accumulated transformed `tau15` continuation at carrier base `M`. -/
noncomputable def carrierAccumulatedTau15Cont
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (Corr : ℂ → ℂ) (M : ℕ) (s : ℂ) : ℂ :=
  (canonicalCarrier ρ).accumulationConstant M
    * orientedTau15Cont Corr (s + ((ρ : ℂ) - 1 / 2))

/-- Accumulated transformed `tau51` continuation at carrier base `M`. -/
noncomputable def carrierAccumulatedTau51Cont
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (Corr : ℂ → ℂ) (M : ℕ) (s : ℂ) : ℂ :=
  (canonicalCarrier ρ).accumulationConstant M
    * orientedTau51Cont Corr (s + ((ρ : ℂ) - 1 / 2))

/-- The shifted `tau15` pole is transported from `rho` to the common carrier coordinate `1/2`.
Its residue is exactly the base-dependent carrier Laurent datum. -/
theorem tendsto_mul_carrierAccumulatedTau15Cont_half
    {Corr : ℂ → ℂ} (ρ : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ)
    (hCorrAna : AnalyticAt ℂ Corr (ρ : ℂ))
    (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    Tendsto
      (fun s : ℂ => (s - (1 / 2 : ℂ)) * carrierAccumulatedTau15Cont ρ Corr M s)
      (𝓝[≠] (1 / 2 : ℂ))
      (𝓝 (carrierBaseLaurentDatum ρ M)) := by
  have hOld := tendsto_mul_orientedTau15Cont_zero hCorrAna ρ.property.1 hre
  have hShift := hOld.comp (tendsto_carrier_shift_punctured (ρ : ℂ))
  have hShift' :
      Tendsto
        (fun s : ℂ => (s - (1 / 2 : ℂ))
          * orientedTau15Cont Corr (s + ((ρ : ℂ) - 1 / 2)))
        (𝓝[≠] (1 / 2 : ℂ))
        (𝓝 (carrierOrientedResidue ρ)) := by
    rw [carrierOrientedResidue]
    apply hShift.congr'
    filter_upwards [] with s
    simp only [Function.comp_apply]
    ring
  have hMul :=
    (tendsto_const_nhds (x := (canonicalCarrier ρ).accumulationConstant M)
      (f := (𝓝[≠] (1 / 2 : ℂ)))).mul hShift'
  rw [carrierBaseLaurentDatum]
  apply hMul.congr'
  filter_upwards [] with s
  unfold carrierAccumulatedTau15Cont
  ring

/-- Same realization for `tau51`. -/
theorem tendsto_mul_carrierAccumulatedTau51Cont_half
    {Corr : ℂ → ℂ} (ρ : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ)
    (hCorrAna : AnalyticAt ℂ Corr (ρ : ℂ))
    (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    Tendsto
      (fun s : ℂ => (s - (1 / 2 : ℂ)) * carrierAccumulatedTau51Cont ρ Corr M s)
      (𝓝[≠] (1 / 2 : ℂ))
      (𝓝 (carrierBaseLaurentDatum ρ M)) := by
  have hOld := tendsto_mul_orientedTau51Cont_zero hCorrAna ρ.property.1 hre
  have hShift := hOld.comp (tendsto_carrier_shift_punctured (ρ : ℂ))
  have hShift' :
      Tendsto
        (fun s : ℂ => (s - (1 / 2 : ℂ))
          * orientedTau51Cont Corr (s + ((ρ : ℂ) - 1 / 2)))
        (𝓝[≠] (1 / 2 : ℂ))
        (𝓝 (carrierOrientedResidue ρ)) := by
    rw [carrierOrientedResidue]
    apply hShift.congr'
    filter_upwards [] with s
    simp only [Function.comp_apply]
    ring
  have hMul :=
    (tendsto_const_nhds (x := (canonicalCarrier ρ).accumulationConstant M)
      (f := (𝓝[≠] (1 / 2 : ℂ)))).mul hShift'
  rw [carrierBaseLaurentDatum]
  apply hMul.congr'
  filter_upwards [] with s
  unfold carrierAccumulatedTau51Cont
  ring

/-- Actual residue realization of the base datum, `tau15`. -/
theorem residue_carrierAccumulatedTau15Cont_half
    {Corr : ℂ → ℂ} (ρ : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ)
    (hCorrAna : AnalyticAt ℂ Corr (ρ : ℂ))
    (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue (carrierAccumulatedTau15Cont ρ Corr M) (1 / 2 : ℂ)
      = carrierBaseLaurentDatum ρ M :=
  residue_eq_of_tendsto (tendsto_mul_carrierAccumulatedTau15Cont_half ρ M hCorrAna hre)

/-- Actual residue realization of the base datum, `tau51`. -/
theorem residue_carrierAccumulatedTau51Cont_half
    {Corr : ℂ → ℂ} (ρ : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ)
    (hCorrAna : AnalyticAt ℂ Corr (ρ : ℂ))
    (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue (carrierAccumulatedTau51Cont ρ Corr M) (1 / 2 : ℂ)
      = carrierBaseLaurentDatum ρ M :=
  residue_eq_of_tendsto (tendsto_mul_carrierAccumulatedTau51Cont_half ρ M hCorrAna hre)

/-- **Real analytic-to-holonomy weld.**  The ratio of residues of the same transformed
`tau15` channel expressed at two accumulation bases is exactly the carrier block holonomy. -/
theorem residue_carrierAccumulatedTau15_ratio_eq_blockHolonomy
    {Corr : ℂ → ℂ} (ρ : {z : ℂ // IsNontrivialZetaZero z}) {M N : ℕ} (hMN : M ≤ N)
    (hCorrAna : AnalyticAt ℂ Corr (ρ : ℂ))
    (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue (carrierAccumulatedTau15Cont ρ Corr M) (1 / 2 : ℂ)
        / residue (carrierAccumulatedTau15Cont ρ Corr N) (1 / 2 : ℂ)
      = (canonicalCarrier ρ).toBlockHolonomy M N := by
  rw [residue_carrierAccumulatedTau15Cont_half ρ M hCorrAna hre,
    residue_carrierAccumulatedTau15Cont_half ρ N hCorrAna hre,
    carrierBaseLaurentDatum_ratio_eq_blockHolonomy ρ hMN]

/-- Same weld for `tau51`; both orientations carry the same nonzero true-zero singular datum. -/
theorem residue_carrierAccumulatedTau51_ratio_eq_blockHolonomy
    {Corr : ℂ → ℂ} (ρ : {z : ℂ // IsNontrivialZetaZero z}) {M N : ℕ} (hMN : M ≤ N)
    (hCorrAna : AnalyticAt ℂ Corr (ρ : ℂ))
    (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue (carrierAccumulatedTau51Cont ρ Corr M) (1 / 2 : ℂ)
        / residue (carrierAccumulatedTau51Cont ρ Corr N) (1 / 2 : ℂ)
      = (canonicalCarrier ρ).toBlockHolonomy M N := by
  rw [residue_carrierAccumulatedTau51Cont_half ρ M hCorrAna hre,
    residue_carrierAccumulatedTau51Cont_half ρ N hCorrAna hre,
    carrierBaseLaurentDatum_ratio_eq_blockHolonomy ρ hMN]

/-- On the certified block `[2,4)`, the analytically realized residue ratio is exactly the
`(0,1)` reflected-cross transport entry. -/
theorem residue_carrierAccumulatedTau15_ratio_eq_crossTransport_zero_one
    {Corr : ℂ → ℂ} (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hCorrAna : AnalyticAt ℂ Corr (ρ : ℂ))
    (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue (carrierAccumulatedTau15Cont ρ Corr 2) (1 / 2 : ℂ)
        / residue (carrierAccumulatedTau15Cont ρ Corr 4) (1 / 2 : ℂ)
      = TrueZeroReflectedCrossTransport (ρ : ℂ) 0 1 := by
  rw [residue_carrierAccumulatedTau15_ratio_eq_blockHolonomy ρ (by norm_num) hCorrAna hre,
    canonicalCarrier_toBlockHolonomy_eq_crossTransport_zero_one]

end RhGap

#check @RhGap.tendsto_mul_carrierAccumulatedTau15Cont_half
#check @RhGap.tendsto_mul_carrierAccumulatedTau51Cont_half
#check @RhGap.residue_carrierAccumulatedTau15Cont_half
#check @RhGap.residue_carrierAccumulatedTau51Cont_half
#check @RhGap.residue_carrierAccumulatedTau15_ratio_eq_blockHolonomy
#check @RhGap.residue_carrierAccumulatedTau51_ratio_eq_blockHolonomy
#check @RhGap.residue_carrierAccumulatedTau15_ratio_eq_crossTransport_zero_one

#print axioms RhGap.tendsto_mul_carrierAccumulatedTau15Cont_half
#print axioms RhGap.tendsto_mul_carrierAccumulatedTau51Cont_half
#print axioms RhGap.residue_carrierAccumulatedTau15Cont_half
#print axioms RhGap.residue_carrierAccumulatedTau51Cont_half
#print axioms RhGap.residue_carrierAccumulatedTau15_ratio_eq_blockHolonomy
#print axioms RhGap.residue_carrierAccumulatedTau51_ratio_eq_blockHolonomy
#print axioms RhGap.residue_carrierAccumulatedTau15_ratio_eq_crossTransport_zero_one
