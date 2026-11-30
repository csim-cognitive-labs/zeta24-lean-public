/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaUnsmoothedPerronTransformP5

/-!
# P5.4 — exact modal projection by local residue
-/

open Complex Filter
open scoped Topology

noncomputable section

namespace RhGap

/-- The individual zero-mode amplitude obtained after the independent residue
projector has been defined. Multiplicity is preserved. -/
noncomputable def explicitFormulaZeroModeAmplitude
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ℂ :=
  -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) / (ρ : ℂ)

theorem explicit_formula_zero_mode_amplitude_ne_zero
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    explicitFormulaZeroModeAmplitude ρ ≠ 0 := by
  have hm_nat : zetaZeroMultiplicity (ρ : ℂ) ≠ 0 :=
    (zetaZeroMultiplicity_pos ρ.property.1).ne'
  have hm : (zetaZeroMultiplicity (ρ : ℂ) : ℂ) ≠ 0 := by
    exact_mod_cast hm_nat
  have hρ0 : (ρ : ℂ) ≠ 0 := by
    intro hzero
    have hstrip := isNontrivialZetaZero_re_mem_Ioo ρ.property
    have hre : (ρ : ℂ).re = 0 := by simp [hzero]
    linarith [hstrip.1, hre]
  have hdiv : (zetaZeroMultiplicity (ρ : ℂ) : ℂ) / (ρ : ℂ) ≠ 0 :=
    div_ne_zero hm hρ0
  simpa [explicitFormulaZeroModeAmplitude] using neg_ne_zero.mpr hdiv

theorem residue_unsmoothedZetaPerronIntegrand_at_zero
    {x : ℝ}
    (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    residue
      (unsmoothedZetaPerronIntegrand x)
      (ρ : ℂ)
      =
    -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) *
      ((x : ℂ) ^ (ρ : ℂ) / (ρ : ℂ)) := by
  apply residue_eq_of_tendsto
  have hρ0 : (ρ : ℂ) ≠ 0 := zetaZero_ne_zero ρ.property.1
  have hρneg : (ρ : ℂ) ≠ -1 := zetaZero_ne_negOne ρ.property.1
  have hlog :=
    tendsto_mul_neg_logDeriv_riemannZeta_zero ρ.property.1
  have hkernel_cont : ContinuousAt (fun s : ℂ => (x : ℂ) ^ s / s) (ρ : ℂ) :=
    (analyticAt_const_cpow_of_pos hx (ρ : ℂ)).continuousAt.div
      continuousAt_id hρ0
  have hkernel :
      Tendsto
        (fun s : ℂ => (s + 1) * Perron.f x s)
        (𝓝[≠] (ρ : ℂ))
        (𝓝 ((x : ℂ) ^ (ρ : ℂ) / (ρ : ℂ))) := by
    refine (hkernel_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards
      [nhdsWithin_le_nhds (continuousAt_id.eventually_ne hρneg)]
      with s hsneg
    have hsadd : s + 1 ≠ 0 := by
      intro h
      apply hsneg
      calc
        s = (s + 1) - 1 := by ring
        _ = -1 := by rw [h]; ring
    field_simp [Perron.f, hsadd]
  have hprod := hlog.mul hkernel
  have hmain :
      Tendsto
        (fun s : ℂ => (s - (ρ : ℂ)) * unsmoothedZetaPerronIntegrand x s)
        (𝓝[≠] (ρ : ℂ))
        (𝓝 (-(zetaZeroMultiplicity (ρ : ℂ) : ℂ) *
          ((x : ℂ) ^ (ρ : ℂ) / (ρ : ℂ)))) := by
    refine hprod.congr' ?_
    filter_upwards with s
    unfold unsmoothedZetaPerronIntegrand zetaPerronIntegrand
    ring
  exact hmain

theorem exp_cpow_zero_mode_identity
    (ρ : ℂ)
    (U : ℝ) :
    (Real.exp (-U / 2) : ℂ) *
        ((Real.exp U : ℂ) ^ ρ)
      =
    Complex.exp
      ((ρ - ((1 / 2 : ℝ) : ℂ)) * (U : ℂ)) := by
  have hne : (Real.exp U : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.exp_pos U).ne'
  rw [Complex.ofReal_exp]
  rw [Complex.cpow_def_of_ne_zero hne]
  rw [← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log (le_of_lt (Real.exp_pos U)), Real.log_exp]
  push_cast
  ring

theorem explicit_formula_zero_mode
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    perronResidueProjection
        unsmoothedZetaPerronIntegrand
        (ρ : ℂ)
        U
      =
    zeroMode
      (ρ : ℂ)
      (explicitFormulaZeroModeAmplitude ρ)
      U := by
  have hx : 0 < Real.exp U := Real.exp_pos U
  rw [perronResidueProjection,
    residue_unsmoothedZetaPerronIntegrand_at_zero (x := Real.exp U) hx ρ]
  rw [zeroMode, explicitFormulaZeroModeAmplitude]
  calc
    (Real.exp (-U / 2) : ℂ) *
        (-(zetaZeroMultiplicity (ρ : ℂ) : ℂ) *
          ((Real.exp U : ℂ) ^ (ρ : ℂ) / (ρ : ℂ)))
        =
      (-(zetaZeroMultiplicity (ρ : ℂ) : ℂ) / (ρ : ℂ)) *
        ((Real.exp (-U / 2) : ℂ) * ((Real.exp U : ℂ) ^ (ρ : ℂ))) := by
          ring
    _ =
      (-(zetaZeroMultiplicity (ρ : ℂ) : ℂ) / (ρ : ℂ)) *
        Complex.exp (((ρ : ℂ) - ((1 / 2 : ℝ) : ℂ)) * (U : ℂ)) := by
          rw [exp_cpow_zero_mode_identity]

/-- The channel projected from the recovered unsmoothed Perron transform. -/
noncomputable def explicitFormulaProjectedChannel
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    ℂ :=
  perronResidueProjection
    unsmoothedZetaPerronIntegrand
    (ρ : ℂ)
    U

theorem exact_modal_projection_from_explicit_formula
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    explicitFormulaProjectedChannel ρ U
      =
    zeroMode
      (ρ : ℂ)
      (explicitFormulaZeroModeAmplitude ρ)
      U := by
  unfold explicitFormulaProjectedChannel
  exact explicit_formula_zero_mode ρ U

end RhGap
