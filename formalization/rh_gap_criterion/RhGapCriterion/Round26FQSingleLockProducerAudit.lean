/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FPRegularPartFirstJet
import RhGapCriterion.Round26FJSingleLockComposition
import RhGapCriterion.Round26FKCanonicalCorrelationReflection
import RhGapCriterion.Round26FLGenericPrimeCell
import RhGapCriterion.Round26EVPartialSumHolomorphyCriterion

/-!
# Tour 10EL / Round 26-FQ — exhaustive single-lock producer audit

This module carries the canonical regular value and first jet through the accumulated carrier
normalization.  Both projections exist canonically, but their base dependence is exactly the
already-known scalar `accumulationConstant`; it is independent of orientation and supplies no
relation between a true zero and its reflected partner.

The module also records the exact barriers met by the remaining routes: eliminating the free
correlation from the oriented difference leaves only the connected coboundary, equality on any
generic prime cell is terminal-equivalent to criticality, and the adjacent-correlation estimate
available in the repository gives exponent `1`, whereas continuation into the critical strip
requires an exponent strictly below `1`.

No result assumes oriented fidelity, RH, a free normalization, or an external conjecture.
-/

open Complex Filter Set
open scoped Topology

noncomputable section

namespace RhGap

/-! ## H1 — canonical regular value at an arbitrary carrier base -/

/-- The unique finite part of the genuine prime channel at a right-half true zero. -/
noncomputable def primeGrammarChannelRegularDatum
    (rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ :=
  zetaLogDerivRegularDatum rho -
    (rho : ℂ) * primePowerCorrectionMellin (rho : ℂ)

/-- The actual removable extension whose value is `primeGrammarChannelRegularDatum`. -/
noncomputable def primeGrammarChannelRegularized
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) : ℂ :=
  zetaLogDerivRegularized rho s - s * primePowerCorrectionMellin s

@[simp] theorem primeGrammarChannelRegularized_apply_zero
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    primeGrammarChannelRegularized rho (rho : ℂ) = primeGrammarChannelRegularDatum rho := by
  simp [primeGrammarChannelRegularized, primeGrammarChannelRegularDatum]

theorem analyticAt_primeGrammarChannelRegularized
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hre : (1 : ℝ) / 2 < ((rho : ℂ)).re) :
    AnalyticAt ℂ (primeGrammarChannelRegularized rho) (rho : ℂ) := by
  exact (analyticAt_zetaLogDerivRegularized rho).sub
    (analyticAt_primePowerCorrectionTerm hre)

/-- Accumulated continuation at base `M`, shifted to the common coordinate `1/2`. -/
noncomputable def carrierAccumulatedPrimeContinuation
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) (s : ℂ) : ℂ :=
  (canonicalCarrier rho).accumulationConstant M *
    primeGrammarChannelContinuation (s + ((rho : ℂ) - 1 / 2))

/-- Canonical regular datum of the accumulated prime channel at base `M`. -/
noncomputable def carrierPrimeRegularDatum
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) : ℂ :=
  (canonicalCarrier rho).accumulationConstant M * primeGrammarChannelRegularDatum rho

private theorem tendsto_carrier_regular_shift_punctured (rho : ℂ) :
    Tendsto (fun s : ℂ => s + (rho - 1 / 2))
      (𝓝[≠] (1 / 2 : ℂ)) (𝓝[≠] rho) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto (fun s : ℂ => s + (rho - 1 / 2)) (𝓝 (1 / 2 : ℂ))
        (𝓝 ((1 / 2 : ℂ) + (rho - 1 / 2))) :=
      (continuous_id.add continuous_const).tendsto (1 / 2 : ℂ)
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [mem_compl_iff, mem_singleton_iff] at hs ⊢
    intro hEq
    apply hs
    linear_combination hEq

/-- H1 existence: after subtracting the exact shifted principal part, the accumulated channel
has a canonical finite limit at `1/2` for every carrier base. -/
theorem tendsto_carrierAccumulatedPrimeContinuation_regularized_half
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ)
    (hre : (1 : ℝ) / 2 < ((rho : ℂ)).re) :
    Tendsto
      (fun s : ℂ => carrierAccumulatedPrimeContinuation rho M s +
        (canonicalCarrier rho).accumulationConstant M *
          (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (1 / 2 : ℂ)))
      (𝓝[≠] (1 / 2 : ℂ))
      (𝓝 (carrierPrimeRegularDatum rho M)) := by
  have hOld := (tendsto_primeGrammarChannel_regularized rho hre).comp
    (tendsto_carrier_regular_shift_punctured (rho : ℂ))
  have hMul :=
    (tendsto_const_nhds
      (x := (canonicalCarrier rho).accumulationConstant M)
      (f := (𝓝[≠] (1 / 2 : ℂ)))).mul hOld
  apply hMul.congr'
  filter_upwards [] with s
  unfold carrierAccumulatedPrimeContinuation
  simp only [Function.comp_apply]
  ring

/-- H1 uniqueness is proved before the datum is used. -/
theorem existsUnique_carrierPrimeRegularDatum
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ)
    (hre : (1 : ℝ) / 2 < ((rho : ℂ)).re) :
    ∃! c : ℂ,
      Tendsto
        (fun s : ℂ => carrierAccumulatedPrimeContinuation rho M s +
          (canonicalCarrier rho).accumulationConstant M *
            (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (1 / 2 : ℂ)))
        (𝓝[≠] (1 / 2 : ℂ)) (𝓝 c) := by
  refine ⟨carrierPrimeRegularDatum rho M,
    tendsto_carrierAccumulatedPrimeContinuation_regularized_half rho M hre, ?_⟩
  intro c hc
  exact tendsto_nhds_unique hc
    (tendsto_carrierAccumulatedPrimeContinuation_regularized_half rho M hre)

/-- Exact base dependence: the same regular datum is merely rescaled at every base. -/
theorem carrierPrimeRegularDatum_base_change
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M N : ℕ) :
    carrierPrimeRegularDatum rho M *
        (canonicalCarrier rho).accumulationConstant N =
      carrierPrimeRegularDatum rho N *
        (canonicalCarrier rho).accumulationConstant M := by
  unfold carrierPrimeRegularDatum
  ring

/-- If the common regular value is nonzero, its ratio recovers the already-known block
holonomy.  The nonzero premise is not known and the conclusion remains within one branch. -/
theorem carrierPrimeRegularDatum_ratio_eq_blockHolonomy
    (rho : {z : ℂ // IsNontrivialZetaZero z}) {M N : ℕ} (hMN : M ≤ N)
    (hregular : primeGrammarChannelRegularDatum rho ≠ 0) :
    carrierPrimeRegularDatum rho M / carrierPrimeRegularDatum rho N =
      (canonicalCarrier rho).toBlockHolonomy M N := by
  rw [canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio rho hMN]
  unfold carrierPrimeRegularDatum
  have hM := canonicalCarrier_accumulationConstant_ne_zero_at rho M
  have hN := canonicalCarrier_accumulationConstant_ne_zero_at rho N
  field_simp

/-- Reflection of the H1 value is explicit, but it is an affine functional-equation correction,
not equality of the two carrier normalizations. -/
theorem primeGrammarChannelRegularDatum_reflect_exact
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    primeGrammarChannelRegularDatum (reflectConjZero rho) =
      -(starRingEnd ℂ) (zetaLogDerivRegularDatum rho) -
        zetaArchimedeanLogDeriv ((starRingEnd ℂ) (rho : ℂ)) -
        zetaArchimedeanLogDeriv (reflectConjZero rho : ℂ) -
        (reflectConjZero rho : ℂ) *
          primePowerCorrectionMellin (reflectConjZero rho : ℂ) := by
  rw [primeGrammarChannelRegularDatum, zetaLogDerivRegularDatum_reflectConj]

/-! ## H2 — first jet through the same base normalization -/

/-- Canonical first jet of the genuine prime-channel removable extension. -/
noncomputable def primeGrammarChannelFirstRegularJet
    (rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ :=
  deriv (primeGrammarChannelRegularized rho) (rho : ℂ)

/-- First derivative of the analytic prime-power correction. -/
noncomputable def primePowerCorrectionFirstJet
    (rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ :=
  deriv (fun s : ℂ => s * primePowerCorrectionMellin s) (rho : ℂ)

theorem hasDerivAt_primeGrammarChannelRegularized
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hre : (1 : ℝ) / 2 < ((rho : ℂ)).re) :
    HasDerivAt (primeGrammarChannelRegularized rho)
      (primeGrammarChannelFirstRegularJet rho) (rho : ℂ) :=
  (analyticAt_primeGrammarChannelRegularized rho hre).differentiableAt.hasDerivAt

/-- Exact decomposition of the genuine prime-channel jet into the zeta jet and the analytic
prime-power correction. -/
theorem primeGrammarChannelFirstRegularJet_eq
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hre : (1 : ℝ) / 2 < ((rho : ℂ)).re) :
    primeGrammarChannelFirstRegularJet rho =
      zetaLogDerivFirstRegularJet rho - primePowerCorrectionFirstJet rho := by
  have hcorr : HasDerivAt (fun s : ℂ => s * primePowerCorrectionMellin s)
      (primePowerCorrectionFirstJet rho) (rho : ℂ) :=
    (analyticAt_primePowerCorrectionTerm hre).differentiableAt.hasDerivAt
  have hsub := (hasDerivAt_zetaLogDerivRegularized rho).sub hcorr
  have hcanonical := hasDerivAt_primeGrammarChannelRegularized rho hre
  exact hcanonical.unique hsub

/-- The same first jet expressed at carrier base `M`. -/
noncomputable def carrierPrimeFirstJetDatum
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) : ℂ :=
  (canonicalCarrier rho).accumulationConstant M * primeGrammarChannelFirstRegularJet rho

/-- The accumulated removable extension to which the same first derivative is applied. -/
noncomputable def carrierAccumulatedPrimeRegularized
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) (s : ℂ) : ℂ :=
  (canonicalCarrier rho).accumulationConstant M *
    primeGrammarChannelRegularized rho (s + ((rho : ℂ) - 1 / 2))

/-- H2 realization: differentiating the same accumulated identity produces exactly the base
constant times the genuine prime-channel first jet. -/
theorem hasDerivAt_carrierAccumulatedPrimeRegularized_half
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ)
    (hre : (1 : ℝ) / 2 < ((rho : ℂ)).re) :
    HasDerivAt (carrierAccumulatedPrimeRegularized rho M)
      (carrierPrimeFirstJetDatum rho M) (1 / 2 : ℂ) := by
  have hshift : HasDerivAt (fun s : ℂ => s + ((rho : ℂ) - 1 / 2)) 1 (1 / 2 : ℂ) :=
    (hasDerivAt_id (1 / 2 : ℂ)).add_const ((rho : ℂ) - 1 / 2)
  have hbase : HasDerivAt (primeGrammarChannelRegularized rho)
      (primeGrammarChannelFirstRegularJet rho)
      ((1 / 2 : ℂ) + ((rho : ℂ) - 1 / 2)) := by
    convert hasDerivAt_primeGrammarChannelRegularized rho hre using 1
    ring
  have hcomp := hbase.comp (1 / 2 : ℂ) hshift
  have hmul := hcomp.const_mul ((canonicalCarrier rho).accumulationConstant M)
  change HasDerivAt
    (fun s : ℂ => (canonicalCarrier rho).accumulationConstant M *
      primeGrammarChannelRegularized rho (s + ((rho : ℂ) - 1 / 2)))
    ((canonicalCarrier rho).accumulationConstant M * primeGrammarChannelFirstRegularJet rho)
    (1 / 2 : ℂ)
  simpa only [Function.comp_apply, mul_one] using hmul

theorem deriv_carrierAccumulatedPrimeRegularized_half
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ)
    (hre : (1 : ℝ) / 2 < ((rho : ℂ)).re) :
    deriv (carrierAccumulatedPrimeRegularized rho M) (1 / 2 : ℂ) =
      carrierPrimeFirstJetDatum rho M :=
  (hasDerivAt_carrierAccumulatedPrimeRegularized_half rho M hre).deriv

/-- H2 has exactly the same orientation-blind base dependence as H1. -/
theorem carrierPrimeFirstJetDatum_base_change
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (M N : ℕ) :
    carrierPrimeFirstJetDatum rho M *
        (canonicalCarrier rho).accumulationConstant N =
      carrierPrimeFirstJetDatum rho N *
        (canonicalCarrier rho).accumulationConstant M := by
  unfold carrierPrimeFirstJetDatum
  ring

/-- Under a nonzero-jet premise, the base ratio again recovers only the existing holonomy. -/
theorem carrierPrimeFirstJetDatum_ratio_eq_blockHolonomy
    (rho : {z : ℂ // IsNontrivialZetaZero z}) {M N : ℕ} (hMN : M ≤ N)
    (hjet : primeGrammarChannelFirstRegularJet rho ≠ 0) :
    carrierPrimeFirstJetDatum rho M / carrierPrimeFirstJetDatum rho N =
      (canonicalCarrier rho).toBlockHolonomy M N := by
  rw [canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio rho hMN]
  unfold carrierPrimeFirstJetDatum
  have hM := canonicalCarrier_accumulationConstant_ne_zero_at rho M
  have hN := canonicalCarrier_accumulationConstant_ne_zero_at rho N
  field_simp

/-! ## H3 — exact algebraic elimination and the first missing connected datum -/

/-- Subtracting the two oriented continuations eliminates `Corr`, but leaves only the already
connected coboundary channel. -/
theorem orientedTau15Cont_sub_tau51Cont
    (Corr : ℂ → ℂ) (s : ℂ) :
    orientedTau15Cont Corr s - orientedTau51Cont Corr s = coboundaryChannelLimit s := by
  unfold orientedTau15Cont orientedTau51Cont
  ring

/-- Adding the orientations retains the cross channel and therefore the free `Corr`. -/
theorem orientedTau15Cont_add_tau51Cont
    (Corr : ℂ → ℂ) (s : ℂ) :
    orientedTau15Cont Corr s + orientedTau51Cont Corr s = crossChannelContinuation Corr s := by
  unfold orientedTau15Cont orientedTau51Cont
  ring

/-- Exact type of an admissible connected continuation of the real adjacent-correlation
channel.  No inhabitant is asserted. -/
def IsConnectedAdjacentCorrelationContinuation (Corr : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 1 < s.re → Corr s = consecutivePrimeCharacterCorrelationDirichlet s) ∧
    DifferentiableOn ℂ Corr {s : ℂ | (1 : ℝ) / 2 < s.re}

/-! ## H4 — generic return cells are detectors, not producers -/

/-- On every prime cell, equality of the two orientations is already exactly criticality. -/
theorem genericPrimeCell_oriented_equality_iff_critical (n : ℕ) (rho : ℂ) :
    PrimeCellReflectedCrossOperator n rho 0 1 =
        PrimeCellReflectedCrossOperator n rho 1 0 ↔
      rho.re = 1 / 2 :=
  primeCellReflectedCrossOperator_offdiag_eq_iff_critical n rho

/-! ## H5 — the available bound has exponent one -/

/-- Coefficients of the actual adjacent character-correlation tail. -/
def adjacentChi3Coefficient (n : ℕ) : ℝ :=
  grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3)

theorem adjacentChi3Coefficient_sum_eq (N : ℕ) :
    ∑ n ∈ Finset.range N, adjacentChi3Coefficient n = adjacentChi3CoeffSum N := rfl

/-- The repository's trivial estimate instantiates the generic criterion only at exponent `1`. -/
theorem adjacentChi3Coefficient_coeffPartialSumBound_one :
    coeffPartialSumBound adjacentChi3Coefficient 1 1 := by
  intro N
  rw [adjacentChi3Coefficient_sum_eq, one_mul, Real.rpow_one]
  exact (abs_adjacentChi3CoeffSum_le N).trans (by exact_mod_cast le_p N)

/-- Exact power-saving input required to move the connected adjacent channel into the strip.
No inhabitant is asserted in this module or elsewhere in the repository. -/
def AdjacentCorrelationPowerSaving : Prop :=
  ∃ C theta : ℝ,
    0 ≤ C ∧ 0 ≤ theta ∧ theta < 1 ∧
      coeffPartialSumBound adjacentChi3Coefficient C theta

end RhGap

#check @RhGap.tendsto_carrierAccumulatedPrimeContinuation_regularized_half
#check @RhGap.existsUnique_carrierPrimeRegularDatum
#check @RhGap.carrierPrimeRegularDatum_base_change
#check @RhGap.carrierPrimeRegularDatum_ratio_eq_blockHolonomy
#check @RhGap.primeGrammarChannelRegularDatum_reflect_exact
#check @RhGap.hasDerivAt_carrierAccumulatedPrimeRegularized_half
#check @RhGap.primeGrammarChannelFirstRegularJet_eq
#check @RhGap.carrierPrimeFirstJetDatum_base_change
#check @RhGap.carrierPrimeFirstJetDatum_ratio_eq_blockHolonomy
#check @RhGap.orientedTau15Cont_sub_tau51Cont
#check @RhGap.IsConnectedAdjacentCorrelationContinuation
#check @RhGap.genericPrimeCell_oriented_equality_iff_critical
#check @RhGap.adjacentChi3Coefficient_coeffPartialSumBound_one
#check @RhGap.AdjacentCorrelationPowerSaving

#print axioms RhGap.tendsto_carrierAccumulatedPrimeContinuation_regularized_half
#print axioms RhGap.existsUnique_carrierPrimeRegularDatum
#print axioms RhGap.carrierPrimeRegularDatum_base_change
#print axioms RhGap.carrierPrimeRegularDatum_ratio_eq_blockHolonomy
#print axioms RhGap.primeGrammarChannelRegularDatum_reflect_exact
#print axioms RhGap.hasDerivAt_carrierAccumulatedPrimeRegularized_half
#print axioms RhGap.primeGrammarChannelFirstRegularJet_eq
#print axioms RhGap.carrierPrimeFirstJetDatum_base_change
#print axioms RhGap.carrierPrimeFirstJetDatum_ratio_eq_blockHolonomy
#print axioms RhGap.orientedTau15Cont_sub_tau51Cont
#print axioms RhGap.genericPrimeCell_oriented_equality_iff_critical
#print axioms RhGap.adjacentChi3Coefficient_coeffPartialSumBound_one
