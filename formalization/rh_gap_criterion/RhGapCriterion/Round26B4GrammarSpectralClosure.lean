/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26B4GrammarSpectralSectors
import RhGapCriterion.Round26Round27RHClosure

/-!
# Round 26-B4 grammar spectral closure attack

This module records the corrective Tour 26 lock attack.  It does not replace the terminal
rigidity theorem by a subexponential zero-mode statement.  The compiled lemmas below compose
the exact scale-four reindexing/class-partition identity with the endpoint polarization
identity already available on `fullATCumulative`.

Attempted terminal theorem:

```lean
theorem round26_grammar_spectral_scale_rigidity
    (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    ρ.re ≤ 1 / 2 := by
  by_contra h
  have hoff : 1 / 2 < ρ.re := by linarith
  ...
```

The available exact arithmetic source after composing the present file is a scale-four
identity for the canonical `Transform6 × Transform6` pair-class partition of
`scaleBlockInnovationSum x * scaleBlockInnovationSum (x / 4)`.  The zero orbit must meet
that source through the linear `theta` scale-four signal, with the modal projector applied
before any square or energy identity.  Reducing the goal to `Subexponential
(grammarZeroModeEnergy ...)`, boundedness of the zero-mode orbit, an identity between a
single zero-orbit energy and the global grammar energy, or `‖4^(ρ-1/2)‖ ≤ 1` is
deliberately avoided: those are terminal forms or invalid global/orbit conflations, not
arithmetic input.

Current compiled chain in this file:

```text
P5 selected zero
→ correctedTAtPrime
→ R
→ fullATCumulative at prime heights
→ zero-reconstructed normalized R grammar partition
→ scale-four endpoint polarization
```

The canonical theta residue projector is now reduced to the compact interval theorem
`continuousAt_psiScaleFourBoundaryOneToFour` and the exact residue theorem
`residue_scaleFourThetaMellinContinuation`.  The remaining terminal work is the quantitative
scale-four `Q` recurrence for the same projected `R/fullATCumulative` state.  Exact
non-circular arithmetic target:

```text
∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
  scaleStateQ (x / 4) ≤ scaleStateQ x + C
```
-/

noncomputable section

open Finset MeasureTheory Real Filter Complex
open scoped BigOperators Interval Topology

namespace RhGap

/-! ## 0. Generic weighted Gram coercivity tools -/

/-- Active indices of an M.49 Gram window: zero-weight coordinates are removed before
weighted dual estimates are applied. -/
noncomputable def activeGramWindow (r U : ℝ) : Finset ℕ :=
  (Finset.range (canonicalTHorizon U)).filter
    (fun j => gramWindowWeight r U j ≠ 0)

theorem mem_activeGramWindow_iff {r U : ℝ} {j : ℕ} :
    j ∈ activeGramWindow r U
      ↔ j < canonicalTHorizon U ∧ gramWindowWeight r U j ≠ 0 := by
  simp [activeGramWindow]

theorem gramWindowWeight_pos_of_mem_active {r U : ℝ} (hr : 1 ≤ r) {j : ℕ}
    (hj : j ∈ activeGramWindow r U) :
    0 < gramWindowWeight r U j := by
  rcases mem_activeGramWindow_iff.mp hj with ⟨_, hjnz⟩
  exact lt_of_le_of_ne (gramWindowWeight_nonneg hr U j) (Ne.symm hjnz)

/-- Finite weighted Cauchy-Schwarz for a complex linear functional on a positive Gram
support.  This is purely functional analysis on a finite support; the arithmetic input is
only the positivity of the supplied weights. -/
theorem weighted_cauchy_schwarz_gram
    {ι : Type*}
    (D : Finset ι)
    (w : ι → ℝ)
    (c y : ι → ℂ)
    (hw : ∀ i ∈ D, 0 < w i) :
    ‖∑ i ∈ D, c i * y i‖ ^ 2
      ≤
    (∑ i ∈ D, ‖c i‖ ^ 2 / w i)
      *
    (∑ i ∈ D, w i * ‖y i‖ ^ 2) := by
  classical
  have htri :
      ‖∑ i ∈ D, c i * y i‖
        ≤ ∑ i ∈ D, ‖c i‖ * ‖y i‖ := by
    calc
      ‖∑ i ∈ D, c i * y i‖
          ≤ ∑ i ∈ D, ‖c i * y i‖ := norm_sum_le _ _
      _ = ∑ i ∈ D, ‖c i‖ * ‖y i‖ := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [norm_mul]
  have hsum_nonneg : 0 ≤ ∑ i ∈ D, ‖c i‖ * ‖y i‖ :=
    Finset.sum_nonneg
      (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hnorm_sq :
      ‖∑ i ∈ D, c i * y i‖ ^ 2
        ≤ (∑ i ∈ D, ‖c i‖ * ‖y i‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ i ∈ D, c i * y i), hsum_nonneg, htri]
  set f : ι → ℝ := fun i => ‖c i‖ / Real.sqrt (w i)
  set g : ι → ℝ := fun i => Real.sqrt (w i) * ‖y i‖
  have hfg : ∀ i ∈ D, f i * g i = ‖c i‖ * ‖y i‖ := by
    intro i hi
    have hsqrt_ne : Real.sqrt (w i) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (hw i hi))
    dsimp [f, g]
    field_simp [hsqrt_ne]
  have hf_sq : ∀ i ∈ D, f i ^ 2 = ‖c i‖ ^ 2 / w i := by
    intro i hi
    have hwi_nonneg : 0 ≤ w i := (hw i hi).le
    have hsqrt_sq : Real.sqrt (w i) ^ 2 = w i := by
      simpa [sq] using Real.sq_sqrt hwi_nonneg
    dsimp [f]
    rw [div_pow, hsqrt_sq]
  have hg_sq : ∀ i ∈ D, g i ^ 2 = w i * ‖y i‖ ^ 2 := by
    intro i hi
    have hwi_nonneg : 0 ≤ w i := (hw i hi).le
    have hsqrt_sq : Real.sqrt (w i) ^ 2 = w i := by
      simpa [sq] using Real.sq_sqrt hwi_nonneg
    dsimp [g]
    rw [mul_pow, hsqrt_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq D f g
  have hleft :
      (∑ i ∈ D, f i * g i) ^ 2
        =
      (∑ i ∈ D, ‖c i‖ * ‖y i‖) ^ 2 := by
    congr 1
    exact Finset.sum_congr rfl hfg
  have hright :
      (∑ i ∈ D, f i ^ 2) * ∑ i ∈ D, g i ^ 2
        =
      (∑ i ∈ D, ‖c i‖ ^ 2 / w i)
        * (∑ i ∈ D, w i * ‖y i‖ ^ 2) := by
    have hfsum : (∑ i ∈ D, f i ^ 2) = ∑ i ∈ D, ‖c i‖ ^ 2 / w i :=
      Finset.sum_congr rfl hf_sq
    have hgsum : (∑ i ∈ D, g i ^ 2) = ∑ i ∈ D, w i * ‖y i‖ ^ 2 :=
      Finset.sum_congr rfl hg_sq
    rw [hfsum, hgsum]
  rw [hleft, hright] at hcs
  exact le_trans hnorm_sq hcs

/-! ## 1. Linear zero-orbit/rest scale-four theta decomposition -/

/-- Orbit part of the same scale-four `theta` signal, still linear and before squaring. -/
noncomputable def offlineOrbitThetaScaleFourPart
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ)
    (t : ℝ) : ℝ :=
  offlineOrbitThetaPart hzero t - offlineOrbitThetaPart hzero (t / 4)

/-- Rest part of the same scale-four `theta` signal, still linear and before squaring. -/
noncomputable def offlineRestThetaScaleFourPart
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ)
    (t : ℝ) : ℝ :=
  offlineRestThetaPart hzero t - offlineRestThetaPart hzero (t / 4)

/-- Exact scale-four decomposition of the true `theta` defect into affine, zero-orbit, and
rest parts.  This is the linear bridge to project before any quadratic energy is formed. -/
theorem thetaScaleFourDefectReal_eq_affine_sub_orbit_rest_thetaScaleFour
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ)
    {t : ℝ}
    (ht : 2 ≤ t)
    (ht4 : 2 ≤ t / 4) :
    thetaScaleFourDefectReal t
      =
    3 * t / 4
      -
    offlineOrbitThetaScaleFourPart hzero t
      -
    offlineRestThetaScaleFourPart hzero t := by
  have htheta :
      Chebyshev.theta t
        =
      offlineOrbitThetaPart hzero t
        +
      offlineRestThetaPart hzero t := by
    have h := chebyshev_theta_orbit_rest_decomposition hzero ht
    simpa [chebyshevθ_floor_eq_theta] using h
  have htheta4 :
      Chebyshev.theta (t / 4)
        =
      offlineOrbitThetaPart hzero (t / 4)
        +
      offlineRestThetaPart hzero (t / 4) := by
    have h := chebyshev_theta_orbit_rest_decomposition hzero ht4
    simpa [chebyshevθ_floor_eq_theta] using h
  rw [thetaScaleFourDefectReal, thetaErrorReal_eq, thetaErrorReal_eq,
    htheta, htheta4]
  unfold offlineOrbitThetaScaleFourPart offlineRestThetaScaleFourPart
  ring

/-! ## 2. Individual P5 zero contribution inside the canonical `R` signal -/

/-- A selected nontrivial zero's P5 orbit contribution is already present in the canonical
`R` signal, up to the already-isolated rest term and Chebyshev correction. -/
theorem R_eq_P5_orbit_add_rest_sub_correction
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (m : ℕ)
    (hm : 1 ≤ m) :
    R m =
      orbitTContributionFromP5 ρ hρ m
        + restTContribution hρ m
        - RChebyshevCorrection m := by
  have hP5 :=
    corrected_T_at_prime_P5_orbit_rest_decomposition hρ m hm
  have hR :=
    correctedTAtPrime_eq_R_add_RChebyshevCorrection m hm
  linarith

/-- The same P5 bridge written in the canonical cumulative meta-pattern coordinate. -/
theorem fullATCumulative_at_prime_eq_P5_orbit_add_rest_sub_correction
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (m : ℕ)
    (hm : 1 ≤ m) :
    fullATCumulative (p m : ℝ) =
      orbitTContributionFromP5 ρ hρ m
        + restTContribution hρ m
        - RChebyshevCorrection m := by
  rw [fullATCumulative_at_prime_eq_R,
    R_eq_P5_orbit_add_rest_sub_correction hρ m hm]

/-- The natural scale-four endpoint difference at a prime height contains the selected
P5 orbit contribution before any quadratic grammar form is applied. -/
theorem delta4_fullATCumulative_at_prime_eq_P5_orbit_add_rest_sub_correction
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (m : ℕ)
    (hm : 1 ≤ m) :
    fullATCumulative (p m : ℝ) - fullATCumulative ((p m : ℝ) / 4) =
      orbitTContributionFromP5 ρ hρ m
        + restTContribution hρ m
        - RChebyshevCorrection m
        - fullATCumulative ((p m : ℝ) / 4) := by
  rw [fullATCumulative_at_prime_eq_P5_orbit_add_rest_sub_correction hρ m hm]

/-- The compiled square used by the terminal lock: the selected P5 contribution is in `R`,
and the same `R` window energy is the zero-reconstructed grammar-pair partition. -/
theorem P5_R_bridge_and_zero_reconstructed_grammar_partition
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (m : ℕ)
    (hm : 1 ≤ m)
    {r : ℝ}
    (hr : 1 ≤ r)
    (U : ℝ) :
    R m =
        orbitTContributionFromP5 ρ hρ m
          + restTContribution hρ m
          - RChebyshevCorrection m
      ∧
    (∑ k : Transform6 × Transform6,
        zeroReconstructedNormalizedGrammarClassEnergy r U k)
      =
    normalizedRWindowEnergy r U := by
  exact ⟨R_eq_P5_orbit_add_rest_sub_correction hρ m hm,
    zero_reconstructed_normalized_R_window_energy_grammar_partition_eq hr U⟩

/-! ## 2a. Canonical Perron/P5 projector restatements before Gram coercivity -/

/-- The P5 channel used in the terminal bridge is exactly the local Perron residue
projector.  This is a naming restatement of the existing definition, included so later
Gram-functional work can target the canonical projector rather than a new projection. -/
theorem explicitFormulaProjectedChannel_eq_perronResidueProjection
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    explicitFormulaProjectedChannel ρ U
      =
    perronResidueProjection unsmoothedZetaPerronIntegrand (ρ : ℂ) U := by
  rfl

/-- The Perron residue projector is the exact P5 zero mode already compiled in P5. -/
theorem perronResidueProjection_eq_P5_zeroMode
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    perronResidueProjection unsmoothedZetaPerronIntegrand (ρ : ℂ) U
      =
    zeroMode (ρ : ℂ) (explicitFormulaZeroModeAmplitude ρ) U := by
  rw [← explicitFormulaProjectedChannel_eq_perronResidueProjection ρ U]
  exact exact_modal_projection_from_explicit_formula ρ U

/-! ## 3. Canonical theta residue projector diagnostic -/

/-- The compact `[1,4]` boundary term in the scale-four `psi` change of variables is
continuous in the Mellin parameter.  The proof is a direct dominated-convergence argument on
the interval integral form, using the existing linear Chebyshev-error bound on `Ioi 1`. -/
theorem continuousAt_psiScaleFourBoundaryOneToFour
    (ρ : ℂ) :
    ContinuousAt psiScaleFourBoundaryOneToFour ρ := by
  let C : ℝ := Real.log 4 + 5
  let F : ℂ → ℝ → ℂ := fun s t =>
    (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)
  let bound : ℝ → ℝ := fun t => C * t * t ^ (-ρ.re)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hnhd : {s : ℂ | ρ.re - 1 < s.re} ∈ 𝓝 ρ := by
    refine (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_
    dsimp
    linarith
  have hmeas : ∀ᶠ s in 𝓝 ρ,
      AEStronglyMeasurable (F s)
        (MeasureTheory.volume.restrict (Ι (1 : ℝ) 4)) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    have hbase := psiErrorMellinIntegrand_aestronglyMeasurable_restrict_Ioi_one s
    have hle_measure : MeasureTheory.volume.restrict (Ι (1 : ℝ) 4)
        ≤ MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)) := by
      apply MeasureTheory.Measure.restrict_mono
      · intro t ht
        have htIoc : t ∈ Set.Ioc (1 : ℝ) 4 := by
          simpa [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 4)] using ht
        exact htIoc.1
      · exact le_rfl
    simpa [F] using hbase.mono_measure hle_measure
  have hbound : ∀ᶠ s in 𝓝 ρ,
      ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι (1 : ℝ) 4 → ‖F s t‖ ≤ bound t := by
    filter_upwards [hnhd] with s hs
    refine MeasureTheory.ae_of_all MeasureTheory.volume ?_
    intro t htI
    have htIoc : t ∈ Set.Ioc (1 : ℝ) 4 := by
      simpa [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 4)] using htI
    have htpos : 0 < t := lt_trans zero_lt_one htIoc.1
    have hpsi := psiErrorReal_linear_bound_on_Ioi_one t htIoc.1
    have hnorm : ‖F s t‖ = |psiErrorReal t| * t ^ (-s.re - 1) := by
      dsimp [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_cpow_neg_s_sub_one htpos s]
    rw [hnorm]
    have hpow_nonneg : 0 ≤ t ^ (-s.re - 1) :=
      (Real.rpow_pos_of_pos htpos _).le
    have hpowmono : t ^ (-s.re - 1) ≤ t ^ (-ρ.re) := by
      apply Real.rpow_le_rpow_of_exponent_le (le_of_lt htIoc.1)
      linarith
    calc
      |psiErrorReal t| * t ^ (-s.re - 1)
          ≤ (C * t) * t ^ (-s.re - 1) := by
            exact mul_le_mul_of_nonneg_right (by simpa [C] using hpsi) hpow_nonneg
      _ ≤ (C * t) * t ^ (-ρ.re) := by
            exact mul_le_mul_of_nonneg_left hpowmono (mul_nonneg hCnonneg htpos.le)
      _ = bound t := by
            dsimp [bound]
  have hbound_integrable : IntervalIntegrable bound MeasureTheory.volume (1 : ℝ) 4 := by
    have hcont : ContinuousOn bound (Set.Icc (1 : ℝ) 4) := by
      dsimp [bound]
      have hpow : ContinuousOn (fun t : ℝ => t ^ (-ρ.re)) (Set.Icc (1 : ℝ) 4) := by
        exact continuousOn_id.rpow_const
          (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)))
      exact (continuousOn_const.mul continuousOn_id).mul hpow
    exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (1 : ℝ) ≤ 4) hcont
  have hcont : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Ι (1 : ℝ) 4 → ContinuousAt (fun s => F s t) ρ := by
    refine MeasureTheory.ae_of_all MeasureTheory.volume ?_
    intro t htI
    have htIoc : t ∈ Set.Ioc (1 : ℝ) 4 := by
      simpa [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 4)] using htI
    have htpos : 0 < t := lt_trans zero_lt_one htIoc.1
    have hbase : ContinuousAt (fun z : ℂ => (t : ℂ) ^ z) (-ρ - (1 : ℂ)) :=
      (analyticAt_const_cpow_of_pos htpos (-ρ - (1 : ℂ))).continuousAt
    have haff : ContinuousAt (fun s : ℂ => -s - (1 : ℂ)) ρ :=
      continuousAt_id.neg.sub continuousAt_const
    have hcpow :
        ContinuousAt
          ((fun z : ℂ => (t : ℂ) ^ z) ∘ fun s : ℂ => -s - (1 : ℂ)) ρ :=
      ContinuousAt.comp (f := fun s : ℂ => -s - (1 : ℂ))
        (g := fun z : ℂ => (t : ℂ) ^ z) hbase haff
    have hconst : ContinuousAt (fun _ : ℂ => (psiErrorReal t : ℂ)) ρ :=
      continuousAt_const
    have hmul := hconst.mul hcpow
    convert hmul using 1
    ext s
    simp [F, Function.comp_def]
  have hinterval : ContinuousAt (fun s : ℂ => ∫ t in (1 : ℝ)..4, F s t) ρ :=
    intervalIntegral.continuousAt_of_dominated_interval
      (μ := MeasureTheory.volume) hmeas hbound hbound_integrable hcont
  change ContinuousAt
    (fun s : ℂ => ∫ t in Set.Ioc (1 : ℝ) 4,
      (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)) ρ
  simpa [F, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 4)] using hinterval

/-- A compact boundary term has zero residue at `ρ` as soon as its local continuity is
available.  The remaining uncompiled analytic step is the continuity of
`psiScaleFourBoundaryOneToFour`, not any new spectral hypothesis. -/
theorem psiScaleFourBoundaryOneToFour_residue_zero_of_continuousAt
    {ρ : ℂ}
    (hcont : ContinuousAt psiScaleFourBoundaryOneToFour ρ) :
    Tendsto
      (fun z : ℂ => (z - ρ) * psiScaleFourBoundaryOneToFour z)
      (𝓝[≠] ρ)
      (𝓝 0) := by
  have hsub0 :
      Tendsto (fun z : ℂ => z - ρ) (𝓝[≠] ρ) (𝓝 0) := by
    simpa using
      ((continuous_id.sub continuous_const).continuousAt.continuousWithinAt.tendsto :
        Tendsto (fun z : ℂ => z - ρ) (𝓝[≠] ρ) (𝓝 (ρ - ρ)))
  simpa using hsub0.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-- The exact canonical theta residue follows from the already-proved moving principal part
once the compact `[1,4]` boundary term is known to have zero residue at `ρ`.  This theorem
records the precise remaining analytic identity; it is not used as a terminal rigidity
hypothesis. -/
theorem residue_scaleFourThetaMellinContinuation_of_boundary_vanishing
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (hhalf : (1 / 2 : ℝ) < ρ.re)
    (hboundary :
      Tendsto
        (fun z : ℂ => (z - ρ) * psiScaleFourBoundaryOneToFour z)
        (𝓝[≠] ρ)
        (𝓝 0)) :
    residue scaleFourThetaMellinContinuation ρ
      =
    canonicalScaleFourThetaZeroAmplitude ρ := by
  apply residue_eq_of_tendsto
  have hsub0 :
      Tendsto (fun z : ℂ => z - ρ) (𝓝[≠] ρ) (𝓝 0) := by
    simpa using
      ((continuous_id.sub continuous_const).continuousAt.continuousWithinAt.tendsto :
        Tendsto (fun z : ℂ => z - ρ) (𝓝[≠] ρ) (𝓝 (ρ - ρ)))
  have hprincipal := tendsto_mul_logDeriv_riemannZeta_zero hρ.1
  have hgcont :
      ContinuousAt (fun z : ℂ => (1 - (4 : ℂ) ^ (-z)) / z) ρ := by
    have hpow : ContinuousAt (fun z : ℂ => (4 : ℂ) ^ (-z)) ρ := by
      have hbase4 : ContinuousAt (fun z : ℂ => (4 : ℂ) ^ z) (-ρ) :=
        (analyticAt_const_cpow_of_pos
          (by norm_num : (0 : ℝ) < 4) (-ρ)).continuousAt
      exact hbase4.comp continuousAt_id.neg
    exact (continuousAt_const.sub hpow).div continuousAt_id
      (zetaZero_ne_zero hρ.1)
  have hlogpart :
      Tendsto
        (fun z : ℂ =>
          (z - ρ)
            * (((1 - (4 : ℂ) ^ (-z)) / z) * logDeriv riemannZeta z))
        (𝓝[≠] ρ)
        (𝓝 (canonicalScaleFourThetaZeroAmplitude ρ)) := by
    have hmul := (hgcont.tendsto.mono_left nhdsWithin_le_nhds).mul hprincipal
    convert hmul using 1
    · ext z
      ring_nf
    · unfold canonicalScaleFourThetaZeroAmplitude
      ring_nf
  have honepart :
      Tendsto
        (fun z : ℂ =>
          (z - ρ) * ((1 - (4 : ℂ) ^ (-z)) * (1 / (z - 1))))
        (𝓝[≠] ρ)
        (𝓝 0) := by
    have hcont :
        ContinuousAt
          (fun z : ℂ => (1 - (4 : ℂ) ^ (-z)) * (1 / (z - 1))) ρ := by
      have hpow : ContinuousAt (fun z : ℂ => (4 : ℂ) ^ (-z)) ρ := by
        have hbase4 : ContinuousAt (fun z : ℂ => (4 : ℂ) ^ z) (-ρ) :=
          (analyticAt_const_cpow_of_pos
            (by norm_num : (0 : ℝ) < 4) (-ρ)).continuousAt
        exact hbase4.comp continuousAt_id.neg
      have hden : ContinuousAt (fun z : ℂ => z - 1) ρ :=
        continuousAt_id.sub continuousAt_const
      exact (continuousAt_const.sub hpow).mul
        (continuousAt_const.div hden (sub_ne_zero.mpr (zetaZero_ne_one hρ.1)))
    simpa using hsub0.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hcorr :
      Tendsto
        (fun z : ℂ =>
          (z - ρ) * primePowerScaleFourCorrectionMellinAboveFour z)
        (𝓝[≠] ρ)
        (𝓝 0) := by
    have hcont :=
      (analyticAt_primePowerScaleFourCorrectionMellinAboveFour
        (s := ρ) hhalf).continuousAt
    simpa using hsub0.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hsum :
      Tendsto
        (fun z : ℂ =>
          (z - ρ)
              * (((1 - (4 : ℂ) ^ (-z)) / z) * logDeriv riemannZeta z)
            + (z - ρ) * ((1 - (4 : ℂ) ^ (-z)) * (1 / (z - 1)))
            - (z - ρ) * psiScaleFourBoundaryOneToFour z
            + (z - ρ) * primePowerScaleFourCorrectionMellinAboveFour z)
        (𝓝[≠] ρ)
        (𝓝 (canonicalScaleFourThetaZeroAmplitude ρ + 0 - 0 + 0)) := by
    exact ((hlogpart.add honepart).sub hboundary).add hcorr
  convert hsum using 1
  · ext z
    unfold scaleFourThetaMellinContinuation scaleFourPsiMellinContinuation
    ring_nf
  · ring_nf

/-- Exact canonical residue of the scale-four `theta` Mellin continuation at a nontrivial
zero in the right half of the critical strip.  The compact boundary has already been killed
by dominated convergence; the moving principal part is the previously compiled theorem. -/
theorem residue_scaleFourThetaMellinContinuation
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (hhalf : (1 / 2 : ℝ) < ρ.re) :
    residue scaleFourThetaMellinContinuation ρ
      =
    canonicalScaleFourThetaZeroAmplitude ρ := by
  exact
    residue_scaleFourThetaMellinContinuation_of_boundary_vanishing hρ hhalf
      (psiScaleFourBoundaryOneToFour_residue_zero_of_continuousAt
        (continuousAt_psiScaleFourBoundaryOneToFour ρ))

/-- The exact theta residue carries the same P5 amplitude already present in `R`. -/
theorem residue_scaleFourThetaMellinContinuation_eq_factor_mul_P5
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (hhalf : (1 / 2 : ℝ) < ρ.re) :
    residue scaleFourThetaMellinContinuation ρ
      =
    -(1 - (4 : ℂ) ^ (-ρ))
      * explicitFormulaZeroModeAmplitude ⟨ρ, hρ⟩ := by
  rw [residue_scaleFourThetaMellinContinuation hρ hhalf,
    canonicalScaleFourThetaZeroAmplitude_eq_factor_mul_P5 hρ]

/-- Transparent notation for the canonical theta zero mode coming from the exact residue. -/
noncomputable def canonicalThetaZeroMode (ρ : ℂ) (U : ℝ) : ℂ :=
  zeroMode ρ (canonicalScaleFourThetaZeroAmplitude ρ) U

theorem exp_log_four_eigenvalue (ρ : ℂ) :
    Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (Real.log 4 : ℂ))
      =
    (4 : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0)]
  have hlog : Complex.log (4 : ℂ) = (Real.log 4 : ℂ) := by
    exact (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)).symm
  rw [hlog]
  congr 1
  ring

/-- The canonical theta residue mode has the expected exact scale-four eigenvalue. -/
theorem canonicalThetaZeroMode_scale_four
    (ρ : ℂ) (U : ℝ) :
    canonicalThetaZeroMode ρ (U + Real.log 4)
      =
    (4 : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ))
      * canonicalThetaZeroMode ρ U := by
  unfold canonicalThetaZeroMode zeroMode
  rw [show (((U + Real.log 4 : ℝ) : ℂ)
      = (U : ℂ) + (Real.log 4 : ℂ)) by push_cast; ring]
  rw [mul_add, Complex.exp_add]
  rw [exp_log_four_eigenvalue]
  ring

/-! ## 4. The real scale-four state before quadratic closure -/

/-- The actual scale-four difference of the canonical cumulative meta-pattern signal. -/
noncomputable def delta4FullATCumulative (x : ℝ) : ℝ :=
  fullATCumulative x - fullATCumulative (x / 4)

/-- Critical `U`-normalization of the scale-four cumulative signal.  This is the
`sqrt(exp U)` normalization required by the spectral dictionary. -/
noncomputable def criticalDelta4U (U : ℝ) : ℝ :=
  Real.exp (-U / 2) * delta4FullATCumulative (Real.exp U)

/-- Two-coordinate critical scale-four working quadratic.  It is only a transparent
wrapper around the normalized `delta4FullATCumulative` signal. -/
noncomputable def criticalScaleStateQ (U : ℝ) : ℝ :=
  criticalDelta4U U ^ 2
    + criticalDelta4U (U - Real.log 4) ^ 2

theorem criticalDelta4U_shift_log_four (U : ℝ) :
    criticalDelta4U (U - Real.log 4)
      =
    Real.exp (-(U - Real.log 4) / 2)
      * delta4FullATCumulative (Real.exp U / 4) := by
  unfold criticalDelta4U
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)]

/-- The minimal two-coordinate arithmetic state transported by `x ↦ x/4`. -/
noncomputable def scaleFourState (x : ℝ) : ℝ × ℝ :=
  (delta4FullATCumulative x, delta4FullATCumulative (x / 4))

/-- The positive quadratic form naturally attached to the two consecutive scale-four
differences. -/
noncomputable def scaleStateQ (x : ℝ) : ℝ :=
  (delta4FullATCumulative x) ^ 2 + (delta4FullATCumulative (x / 4)) ^ 2

theorem scaleFourState_shift (x : ℝ) :
    scaleFourState (x / 4)
      =
    (delta4FullATCumulative (x / 4), delta4FullATCumulative (x / 16)) := by
  unfold scaleFourState
  congr 1
  ring_nf

theorem scaleStateQ_shift (x : ℝ) :
    scaleStateQ (x / 4)
      =
    (delta4FullATCumulative (x / 4)) ^ 2
      + (delta4FullATCumulative (x / 16)) ^ 2 := by
  unfold scaleStateQ
  congr 1
  ring_nf

theorem delta4FullATCumulative_add_next (x : ℝ) :
    fullATCumulative x - fullATCumulative (x / 16)
      =
    delta4FullATCumulative x + delta4FullATCumulative (x / 4) := by
  unfold delta4FullATCumulative
  ring_nf

/-! ## 4. Scale-four grammar cross terms and endpoint polarization -/

/-- The canonical grammar pair partition, after exact scale-four reindexing, is the
same arithmetic product that is later polarized into endpoint `fullATCumulative` terms.
This composes the existing reindexing theorem with the canonical `Transform6 × Transform6`
fiber partition, without introducing a new grammar operator. -/
theorem scale_four_canonical_grammar_pair_cross_reindexed
    (x : ℝ) :
    (∑ κ : Transform6 × Transform6,
        ∑ mn ∈
          ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x) ×ˢ
            (Finset.range (Nat.floor (x / 4) + 1)).filter
              (scaleBlockIndex (x / 4))).filter
              (fun mn => canonicalGrammarPairClass mn = κ),
          innovationJ mn.1 * innovationJ mn.2)
      =
      scaleBlockInnovationSum x * scaleBlockInnovationSum (x / 4) := by
  exact scale_block_cross_term_reindexed_class_partition x canonicalGrammarPairClass

/-- Exact arithmetic scale-four recurrence source now available in the grammar lock:
the canonical `Transform6 × Transform6` class-partitioned cross term equals the
polarized `fullATCumulative` endpoint expression, with the two explicit bounded endpoint
terms supplied by the existing arithmetic decomposition. -/
theorem scale_four_canonical_grammar_pair_cross_eq_polarized_endpoints
    (x : ℝ) (hx0 : 0 ≤ x) :
    ∃ boundary boundaryPrevious : ℝ,
      |boundary| ≤ 1 ∧ |boundaryPrevious| ≤ 1 ∧
      (∑ κ : Transform6 × Transform6,
          ∑ mn ∈
            ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x) ×ˢ
              (Finset.range (Nat.floor (x / 4) + 1)).filter
                (scaleBlockIndex (x / 4))).filter
                (fun mn => canonicalGrammarPairClass mn = κ),
            innovationJ mn.1 * innovationJ mn.2)
        =
        (1 / 2) *
          ((fullATCumulative x - fullATCumulative (x / 16)) ^ 2
            - (fullATCumulative x - fullATCumulative (x / 4)) ^ 2
            - (fullATCumulative (x / 4) - fullATCumulative (x / 16)) ^ 2)
          - boundaryPrevious * (fullATCumulative x - fullATCumulative (x / 4))
          - boundary * (fullATCumulative (x / 4) - fullATCumulative (x / 16))
          + boundary * boundaryPrevious := by
  obtain ⟨boundary, boundaryPrevious, hboundary, hboundaryPrevious, hpolarized⟩ :=
    scaleBlockInnovationProduct_eq_polarized_cumulative_with_boundaries x hx0
  refine ⟨boundary, boundaryPrevious, hboundary, hboundaryPrevious, ?_⟩
  rw [scale_four_canonical_grammar_pair_cross_reindexed x]
  exact hpolarized

/-- The same endpoint polarization, expressed on the actual two-coordinate scale-four
state `S(x) = (Δ4F(x), Δ4F(x/4))`.  This is the arithmetic source that must be iterated to
obtain the terminal `Q` growth bound. -/
theorem scale_four_canonical_grammar_pair_cross_eq_delta4_state
    (x : ℝ) (hx0 : 0 ≤ x) :
    ∃ boundary boundaryPrevious : ℝ,
      |boundary| ≤ 1 ∧ |boundaryPrevious| ≤ 1 ∧
      (∑ κ : Transform6 × Transform6,
          ∑ mn ∈
            ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x) ×ˢ
              (Finset.range (Nat.floor (x / 4) + 1)).filter
                (scaleBlockIndex (x / 4))).filter
                (fun mn => canonicalGrammarPairClass mn = κ),
            innovationJ mn.1 * innovationJ mn.2)
        =
        (1 / 2) *
          ((delta4FullATCumulative x + delta4FullATCumulative (x / 4)) ^ 2
            - (delta4FullATCumulative x) ^ 2
            - (delta4FullATCumulative (x / 4)) ^ 2)
          - boundaryPrevious * delta4FullATCumulative x
          - boundary * delta4FullATCumulative (x / 4)
          + boundary * boundaryPrevious := by
  obtain ⟨boundary, boundaryPrevious, hb, hbp, h⟩ :=
    scale_four_canonical_grammar_pair_cross_eq_polarized_endpoints x hx0
  refine ⟨boundary, boundaryPrevious, hb, hbp, ?_⟩
  rw [h]
  unfold delta4FullATCumulative
  ring_nf

/-- The normalized M49 windowed cross term is exactly a finite VT-kernel polarization.
This is the compiled scale-four support/polarization identity available for any arithmetic
signal triple.  It is intentionally not specialized to a zero-mode growth assertion. -/
theorem scale_four_m49_cross_term_eq_normalized_vtkernel_polarization
    (a b c : ℕ → ℝ) (U : ℝ) :
    Real.exp (-2 * (U + Real.log 2)) *
      (∑ j ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        gramWindowWeight 2 (U + Real.log 2) j *
          (((∑ m ∈ Finset.range (j + 1), a m)
              - (∑ m ∈ Finset.range (j + 1), b m))
            *
            ((∑ m ∈ Finset.range (j + 1), b m)
              - (∑ m ∈ Finset.range (j + 1), c m))))
      =
      ((1 / 4) * Real.exp (-2 * U)) *
        ((1 / 2) *
          ((VTkernel (fun m => a m - c m) (Real.exp (U + Real.log 2))
              (canonicalTHorizon (U + Real.log 2))
            - VTkernel (fun m => a m - b m) (Real.exp (U + Real.log 2))
              (canonicalTHorizon (U + Real.log 2))
            - VTkernel (fun m => b m - c m) (Real.exp (U + Real.log 2))
              (canonicalTHorizon (U + Real.log 2)))
            -
            (VTkernel (fun m => a m - c m) (Real.exp (U + Real.log 2) / 2)
                (canonicalTHorizon (U + Real.log 2))
              - VTkernel (fun m => a m - b m) (Real.exp (U + Real.log 2) / 2)
                (canonicalTHorizon (U + Real.log 2))
              - VTkernel (fun m => b m - c m) (Real.exp (U + Real.log 2) / 2)
                (canonicalTHorizon (U + Real.log 2))))) := by
  exact weighted_cross_term_gramWindow_identity_normalized a b c U

end RhGap
