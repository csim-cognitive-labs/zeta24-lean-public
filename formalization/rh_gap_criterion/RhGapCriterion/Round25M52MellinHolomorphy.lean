/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude
-/
import RhGapCriterion.Round25M52MellinBlocks
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Mission M.52 §9 — convergence normale et holomorphie de la transformée de Mellin de `ψ`

Ce fichier établit que chaque bloc dyadique `psiMellinBlock n` est entier (dérivation sous le
signe intégrale sur un intervalle compact fixe), puis que la série `psiErrorMellin` converge
normalement sur tout demi-plan `{σK < Re s}` (`σK > 1/2`) sous l'hypothèse
`Subexponential psiMellinLocalEnergy`, ce qui donne l'holomorphie de `psiErrorMellin` sur le
demi-plan droit ouvert `{1/2 < Re s}` par recollement local (chaque point admet un tel demi-plan
comme voisinage ouvert).

Statut à l'issue de ce fichier : `MELLIN_HOLOMORPHIC_RIGHT_HALF_PLANE_PROVED = true`.
-/

open MeasureTheory Real Finset Complex
open scoped Interval

namespace RhGap

/-! ## 9.0. Briques d'intégrabilité et de continuité complexes -/

/-- Analogue complexe de `bounded_measurable_intervalIntegrable`. -/
theorem bounded_measurable_intervalIntegrable_complex
    {h : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hh : Measurable h) (hbound : ∀ t ∈ Set.Icc a b, ‖h t‖ ≤ M) :
    IntervalIntegrable h MeasureTheory.volume a b := by
  have hae : AEStronglyMeasurable h (MeasureTheory.volume.restrict (Ι a b)) :=
    hh.aestronglyMeasurable
  refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const hae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have htIcc : t ∈ Set.Icc a b := by
    rw [Set.uIoc_of_le hab] at ht
    exact ⟨ht.1.le, ht.2⟩
  exact hbound t htIcc

/-- Continuité en `t` (base réelle positive) du noyau de Mellin complexe `t^{-s-1}`, pour `s`
fixé, sur tout intervalle `[a,b]` avec `a > 0`. -/
theorem continuousOn_cpow_kernel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
  apply ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  have htpos : 0 < t := lt_of_lt_of_le ha ht.1
  left
  simpa using htpos

/-- Intégrabilité complexe de l'intégrande du bloc de Mellin, pour tout `s`. -/
theorem psiMellinBlock_integrand_intervalIntegrable (n : ℕ) (s : ℂ) :
    IntervalIntegrable (fun t => (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1))
      MeasureTheory.volume (Real.exp (mellinDyadicU n)) (2 * Real.exp (mellinDyadicU n)) := by
  have hUnn : 0 ≤ mellinDyadicU n := mellinDyadicU_nonneg n
  have hapos : 0 < Real.exp (mellinDyadicU n) := Real.exp_pos _
  have hab : Real.exp (mellinDyadicU n) ≤ 2 * Real.exp (mellinDyadicU n) := by linarith
  have hψCmeas : Measurable (fun t : ℝ => (psiErrorReal t : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp psiErrorReal_measurable
  have hψCint : IntervalIntegrable (fun t => (psiErrorReal t : ℂ)) MeasureTheory.volume
      (Real.exp (mellinDyadicU n)) (2 * Real.exp (mellinDyadicU n)) := by
    apply bounded_measurable_intervalIntegrable_complex hab hψCmeas
      (M := 2 * (Real.log 4 + 4) * Real.exp (mellinDyadicU n))
    intro t ht
    rw [Complex.norm_real]
    exact psiErrorReal_bound_on_window hUnn t ht
  exact hψCint.mul_continuousOn (continuousOn_cpow_kernel hapos hab s)

/-! ## 9.1. Chaque bloc est entier -/

/-- Dérivée ponctuelle du noyau `t^{-s-1}` par rapport à `s`, pour `t > 0` fixé. -/
theorem hasDerivAt_cpow_kernel {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-w - 1))
      ((t : ℂ) ^ (-s - 1) * Complex.log t * (-1)) s := by
  have hf : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) s := (hasDerivAt_id s).neg.sub_const 1
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  exact hf.const_cpow (Or.inl htne)

/-- **Le bloc de Mellin `psiMellinBlock n` est holomorphe sur `ℂ` tout entier**, par dérivation
sous le signe intégrale (intervalle `[a_n, b_n]` fixe, indépendant de `s`). Réutilise
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` (Mathlib). -/
theorem hasDerivAt_psiMellinBlock (n : ℕ) (x₀ : ℂ) :
    HasDerivAt (fun s => psiMellinBlock n s)
      (∫ t in Real.exp (mellinDyadicU n)..(2 * Real.exp (mellinDyadicU n)),
        (psiErrorReal t : ℂ) * ((t : ℂ) ^ (-x₀ - 1) * Complex.log t * (-1))) x₀ := by
  set a := Real.exp (mellinDyadicU n) with hadef
  set b := 2 * Real.exp (mellinDyadicU n) with hbdef
  have hUnn : 0 ≤ mellinDyadicU n := mellinDyadicU_nonneg n
  have hapos : 0 < a := Real.exp_pos _
  have hab : a ≤ b := by rw [hadef, hbdef]; linarith
  set L : ℝ := max |Real.log a| |Real.log b| with hLdef
  have hLnonneg : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
  set Y : ℝ := |x₀.re| + 2 with hYdef
  set M1 : ℝ := Real.exp (Y * L) with hM1def
  set Cw : ℝ := 2 * (Real.log 4 + 4) * a with hCwdef
  have hCwnonneg : 0 ≤ Cw := by
    rw [hCwdef]
    have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  set boundConst : ℝ := Cw * (M1 * L) with hbcdef
  have hboundConst_nonneg : 0 ≤ boundConst := by rw [hbcdef]; positivity
  -- exponent uniformly bounded on the unit ball around `x₀`
  have hexp_bound : ∀ x ∈ Metric.ball x₀ 1, |(-x.re - 1 : ℝ)| ≤ Y := by
    intro x hx
    have hxball : ‖x - x₀‖ < 1 := by
      have := Metric.mem_ball.mp hx
      rwa [dist_eq_norm] at this
    have hxre : |x.re - x₀.re| ≤ ‖x - x₀‖ := by
      rw [← Complex.sub_re]; exact abs_re_le_norm _
    have hxre' : |x.re - x₀.re| < 1 := lt_of_le_of_lt hxre hxball
    have h1 : |x.re| ≤ |x₀.re| + |x.re - x₀.re| := by
      calc |x.re| = |x₀.re + (x.re - x₀.re)| := by ring_nf
        _ ≤ |x₀.re| + |x.re - x₀.re| := abs_add_le _ _
    have h2 : |(-x.re - 1 : ℝ)| ≤ |x.re| + 1 := by
      calc |(-x.re - 1 : ℝ)| = |x.re + 1| := by
            rw [show (-x.re - 1 : ℝ) = -(x.re + 1) by ring, abs_neg]
        _ ≤ |x.re| + |(1:ℝ)| := abs_add_le _ _
        _ = |x.re| + 1 := by rw [abs_one]
    rw [hYdef]; linarith
  have hlog_bound : ∀ t ∈ Set.Icc a b, |Real.log t| ≤ L := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1
    rcases le_total 1 t with ht1 | ht1
    · have hlognn : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hmono : Real.log t ≤ Real.log b := Real.log_le_log htpos ht.2
      rw [abs_of_nonneg hlognn]
      calc Real.log t ≤ Real.log b := hmono
        _ ≤ |Real.log b| := le_abs_self _
        _ ≤ L := le_max_right _ _
    · have hlognp : Real.log t ≤ 0 := Real.log_nonpos htpos.le ht1
      have hmono : Real.log a ≤ Real.log t := Real.log_le_log hapos ht.1
      rw [abs_of_nonpos hlognp]
      calc -Real.log t ≤ -Real.log a := by linarith
        _ ≤ |Real.log a| := neg_le_abs _
        _ ≤ L := le_max_left _ _
  have hcpow_bound : ∀ t ∈ Set.Icc a b, ∀ x ∈ Metric.ball x₀ 1, ‖(t : ℂ) ^ (-x - 1)‖ ≤ M1 := by
    intro t ht x hx
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hexp_eq : (-x - 1).re = -x.re - 1 := by simp
    rw [hexp_eq, Real.rpow_def_of_pos htpos, hM1def, Real.exp_le_exp]
    have hb1 := hlog_bound t ht
    have hb2 := hexp_bound x hx
    calc Real.log t * (-x.re - 1) ≤ |Real.log t * (-x.re - 1)| := le_abs_self _
      _ = |Real.log t| * |(-x.re - 1)| := abs_mul _ _
      _ ≤ L * Y := mul_le_mul hb1 hb2 (abs_nonneg _) hLnonneg
      _ = Y * L := by ring
  have hF_meas : ∀ᶠ x : ℂ in nhds x₀,
      AEStronglyMeasurable (fun t => (psiErrorReal t : ℂ) * (t : ℂ) ^ (-x - 1))
        (MeasureTheory.volume.restrict (Ι a b)) := by
    apply Filter.Eventually.of_forall
    intro x
    rw [Set.uIoc_of_le hab]
    exact (psiMellinBlock_integrand_intervalIntegrable n x).1.aestronglyMeasurable
  have hF_int : IntervalIntegrable
      (fun t => (psiErrorReal t : ℂ) * (t : ℂ) ^ (-x₀ - 1)) MeasureTheory.volume a b :=
    psiMellinBlock_integrand_intervalIntegrable n x₀
  have hψCmeas : Measurable (fun t : ℝ => (psiErrorReal t : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp psiErrorReal_measurable
  have hψCint : IntervalIntegrable (fun t => (psiErrorReal t : ℂ)) MeasureTheory.volume a b := by
    apply bounded_measurable_intervalIntegrable_complex hab hψCmeas (M := Cw)
    intro t ht
    rw [Complex.norm_real]
    exact psiErrorReal_bound_on_window hUnn t ht
  have hcontlog : ContinuousOn (fun t : ℝ => Complex.log (t : ℂ)) (Set.uIcc a b) := by
    apply Complex.continuous_ofReal.continuousOn.clog
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    left
    simpa using (lt_of_lt_of_le hapos ht.1)
  have hF'_meas : AEStronglyMeasurable
      (fun t => (psiErrorReal t : ℂ) * ((t : ℂ) ^ (-x₀ - 1) * Complex.log t * (-1)))
      (MeasureTheory.volume.restrict (Ι a b)) := by
    have hcont : ContinuousOn (fun t : ℝ => ((t : ℂ) ^ (-x₀ - 1) * Complex.log t * (-1)))
        (Set.uIcc a b) :=
      ((continuousOn_cpow_kernel hapos hab x₀).mul hcontlog).mul continuousOn_const
    rw [Set.uIoc_of_le hab]
    exact (hψCint.mul_continuousOn hcont).1.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι a b → ∀ x ∈ Metric.ball x₀ 1,
      ‖(psiErrorReal t : ℂ) * ((t : ℂ) ^ (-x - 1) * Complex.log t * (-1))‖ ≤ boundConst := by
    apply Filter.Eventually.of_forall
    intro t ht x hx
    rw [Set.uIoc_of_le hab] at ht
    have htIcc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1.le
    have hψbound : |psiErrorReal t| ≤ Cw := by
      rw [hCwdef]; exact psiErrorReal_bound_on_window hUnn t htIcc
    have hcpowb := hcpow_bound t htIcc x hx
    have hlogb := hlog_bound t htIcc
    have hlogCeq : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log htpos.le).symm
    have hlogCnorm : ‖Complex.log (t : ℂ)‖ = |Real.log t| := by
      rw [hlogCeq, Complex.norm_real, Real.norm_eq_abs]
    have hnormeq : ‖(psiErrorReal t : ℂ) * ((t : ℂ) ^ (-x - 1) * Complex.log t * (-1))‖
        = |psiErrorReal t| * (‖(t : ℂ) ^ (-x - 1)‖ * |Real.log t|) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, hlogCnorm, norm_neg,
        norm_one, mul_one]
    rw [hnormeq]
    calc |psiErrorReal t| * (‖(t : ℂ) ^ (-x - 1)‖ * |Real.log t|)
        ≤ Cw * (M1 * L) :=
          mul_le_mul hψbound (mul_le_mul hcpowb hlogb (abs_nonneg _) (Real.exp_pos _).le)
            (by positivity) hCwnonneg
      _ = boundConst := by rw [hbcdef]
  have h_diff : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι a b → ∀ x ∈ Metric.ball x₀ 1,
      HasDerivAt (fun x => (psiErrorReal t : ℂ) * (t : ℂ) ^ (-x - 1))
        ((psiErrorReal t : ℂ) * ((t : ℂ) ^ (-x - 1) * Complex.log t * (-1))) x := by
    apply Filter.Eventually.of_forall
    intro t ht x _hx
    rw [Set.uIoc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1.le
    exact (hasDerivAt_cpow_kernel htpos x).const_mul _
  have main := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => (psiErrorReal t : ℂ) * (t : ℂ) ^ (-x - 1))
    (F' := fun x t => (psiErrorReal t : ℂ) * ((t : ℂ) ^ (-x - 1) * Complex.log t * (-1)))
    (bound := fun _ : ℝ => boundConst)
    (Metric.ball_mem_nhds x₀ one_pos) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff
  simpa [psiMellinBlock, hadef, hbdef] using main.2

/-- `psiMellinBlock n` est différentiable (donc analytique) sur `ℂ` tout entier. -/
theorem differentiable_psiMellinBlock (n : ℕ) : Differentiable ℂ (fun s => psiMellinBlock n s) :=
  fun x₀ => (hasDerivAt_psiMellinBlock n x₀).differentiableAt

/-! ## 9.2. Majorant uniforme sur un demi-plan fermé `{σK ≤ Re s}` -/

/-- **Majorant uniforme (indépendant de `s`) des blocs de Mellin sur tout demi-plan
`{σK ≤ Re s}`**, pour `σK > 1/2` et `ε` admissible pour `σK`. Combine `norm_psiMellinBlock_le`
(valable pour tout `s` avec `1/2 < Re s`) avec la monotonie de l'exponentielle en `Re s`. -/
theorem norm_psiMellinBlock_le_uniform
    (hsub : Subexponential psiMellinLocalEnergy)
    {σK ε : ℝ} (hσK : 1 / 2 < σK) (hε : 0 < ε) (hεlt : ε < 2 * σK - 1) :
    ∃ C > 0, ∃ r ∈ Set.Ico (0:ℝ) 1, ∀ (n : ℕ) (s : ℂ), σK ≤ s.re →
      ‖psiMellinBlock n s‖ ≤ C * r ^ n := by
  obtain ⟨Cε, hCε, hEb⟩ := hsub ε hε
  set r : ℝ := Real.exp ((ε + 1 - 2 * σK) / 2 * Real.log 2) with hrdef
  have hrate_neg : (ε + 1 - 2 * σK) / 2 < 0 := mellin_block_exponent_negative σK ε hεlt
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hrdef, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos hrate_neg hlog2pos
  refine ⟨Real.sqrt Cε, Real.sqrt_pos.mpr hCε, r, ⟨hr0.le, hr1⟩, ?_⟩
  intro n s hσs
  have hs : (1:ℝ) / 2 < s.re := lt_of_lt_of_le hσK hσs
  have hUnonneg : 0 ≤ mellinDyadicU n := mellinDyadicU_nonneg n
  have hE := hEb (mellinDyadicU n) hUnonneg
  have hstep1 : Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
      ≤ Real.sqrt Cε * Real.exp (ε * mellinDyadicU n / 2) := by
    have hle : Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
        ≤ Real.sqrt (Cε * Real.exp (ε * mellinDyadicU n)) := Real.sqrt_le_sqrt hE
    rwa [Real.sqrt_mul hCε.le, sqrt_exp] at hle
  have hstep2 : Real.sqrt ((Real.exp (mellinDyadicU n)) ^ (1 - 2 * s.re))
      = Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, sqrt_exp]
    congr 1
    ring
  have hmain := norm_psiMellinBlock_le n hs
  rw [hstep2] at hmain
  have hrate_mono : (1 - 2 * s.re) ≤ (1 - 2 * σK) := by linarith
  have hmul : (1 - 2 * s.re) * mellinDyadicU n ≤ (1 - 2 * σK) * mellinDyadicU n :=
    mul_le_mul_of_nonneg_right hrate_mono hUnonneg
  have hexp_mono : Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2)
      ≤ Real.exp ((1 - 2 * σK) * mellinDyadicU n / 2) :=
    Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mpr hmul)
  have hcomb : Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
      * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2)
      ≤ (Real.sqrt Cε * Real.exp (ε * mellinDyadicU n / 2))
        * Real.exp ((1 - 2 * σK) * mellinDyadicU n / 2) := by
    calc Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
          * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2)
        ≤ Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
          * Real.exp ((1 - 2 * σK) * mellinDyadicU n / 2) :=
          mul_le_mul_of_nonneg_left hexp_mono (Real.sqrt_nonneg _)
      _ ≤ (Real.sqrt Cε * Real.exp (ε * mellinDyadicU n / 2))
          * Real.exp ((1 - 2 * σK) * mellinDyadicU n / 2) :=
          mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
  have hexp_comb : Real.exp (ε * mellinDyadicU n / 2)
      * Real.exp ((1 - 2 * σK) * mellinDyadicU n / 2)
      = Real.exp ((ε + 1 - 2 * σK) / 2 * mellinDyadicU n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpow : Real.exp ((ε + 1 - 2 * σK) / 2 * mellinDyadicU n) = r ^ n := by
    rw [hrdef, ← Real.exp_nat_mul]
    congr 1
    unfold mellinDyadicU
    ring
  calc ‖psiMellinBlock n s‖
      ≤ Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
        * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2) := hmain
    _ ≤ (Real.sqrt Cε * Real.exp (ε * mellinDyadicU n / 2))
        * Real.exp ((1 - 2 * σK) * mellinDyadicU n / 2) := hcomb
    _ = Real.sqrt Cε * (Real.exp (ε * mellinDyadicU n / 2)
        * Real.exp ((1 - 2 * σK) * mellinDyadicU n / 2)) := by ring
    _ = Real.sqrt Cε * Real.exp ((ε + 1 - 2 * σK) / 2 * mellinDyadicU n) := by rw [hexp_comb]
    _ = Real.sqrt Cε * r ^ n := by rw [hpow]

/-! ## 9.3. Somme de Mellin de `ψ`, convergence normale et holomorphie -/

/-- **Transformée de Mellin complète du signal d'erreur `ψ`.** -/
noncomputable def psiErrorMellin (s : ℂ) : ℂ := ∑' n : ℕ, psiMellinBlock n s

/-- Convergence normale (majorant sommable indépendant de `s`) et holomorphie de
`psiErrorMellin` sur tout demi-plan ouvert `{σK < Re s}`, `σK > 1/2`. -/
theorem differentiableOn_psiErrorMellin_of_ge
    (hsub : Subexponential psiMellinLocalEnergy) {σK : ℝ} (hσK : 1 / 2 < σK) :
    DifferentiableOn ℂ psiErrorMellin {s : ℂ | σK < s.re} := by
  obtain ⟨ε, hε, hεlt⟩ := exists_admissible_mellin_epsilon σK hσK
  obtain ⟨C, _hCpos, r, hr, hbound⟩ := norm_psiMellinBlock_le_uniform hsub hσK hε hεlt
  have hgeom : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr.1 hr.2).mul_left _
  unfold psiErrorMellin
  apply differentiableOn_tsum_of_summable_norm hgeom
    (fun n => (differentiable_psiMellinBlock n).differentiableOn)
    (isOpen_lt continuous_const Complex.continuous_re)
  intro n w hw
  exact hbound n w hw.le

/-- **Holomorphie terminale de `psiErrorMellin` sur le demi-plan droit `Re s > 1/2`.**
Théorème terminal de la mission M.52 §9 : recollement local, chaque point du demi-plan admet un
sous-demi-plan `{σK < Re s}` (`σK > 1/2`) comme voisinage ouvert sur lequel `psiErrorMellin` est
différentiable. -/
theorem psiErrorMellin_analyticOn_right_half_plane
    (hsub : Subexponential psiMellinLocalEnergy) :
    AnalyticOnNhd ℂ psiErrorMellin {s : ℂ | 1 / 2 < s.re} := by
  intro z hz
  have hz' : (1:ℝ) / 2 < z.re := hz
  set σK : ℝ := (1 / 2 + z.re) / 2 with hσKdef
  have hσK : 1 / 2 < σK := by rw [hσKdef]; linarith
  have hσKz : σK < z.re := by rw [hσKdef]; linarith
  have hd := differentiableOn_psiErrorMellin_of_ge hsub hσK
  have hUopen : IsOpen {s : ℂ | σK < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact hd.analyticAt (hUopen.mem_nhds hσKz)

end RhGap

#print axioms RhGap.psiErrorMellin_analyticOn_right_half_plane
