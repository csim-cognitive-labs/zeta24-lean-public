/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude
-/
import RhGapCriterion.Round25M50TerminalMellinEnergy
import RhGapCriterion.Mellin

/-!
# Mission M.52 §4-8 — blocs dyadiques de Mellin, décroissance de Cauchy–Schwarz, sommabilité

Ce fichier ouvre la continuation directe de M.50/M.51 : le bloc canonique de Mellin
`psiMellinBlock n s` sur la fenêtre dyadique `[e^{U_n}, 2 e^{U_n}]` avec `U_n = n·log 2`,
sa majoration par Cauchy–Schwarz élémentaire en termes de l'énergie locale
`psiMellinLocalEnergy` déjà construite en M.50, et la sommabilité absolue de la série des
blocs sur `Re s > 1/2` sous l'hypothèse `Subexponential psiMellinLocalEnergy`.

Statut à l'issue de ce fichier : `MELLIN_BLOCK_ABSOLUTE_CONVERGENCE_PROVED = true`.
-/

open MeasureTheory Real Finset
open scoped Interval

namespace RhGap

/-! ## 4. Échelle dyadique -/

/-- Échelle dyadique canonique `U_n = n·log 2`, alignée exactement sur M.50 : `e^{U_n} = 2^n`. -/
noncomputable def mellinDyadicU (n : ℕ) : ℝ := (n : ℝ) * Real.log 2

theorem mellinDyadicU_nonneg (n : ℕ) : 0 ≤ mellinDyadicU n := by
  unfold mellinDyadicU
  have : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- Identité de fenêtre exacte : `e^{U_n} = 2^n`. -/
theorem exp_mellinDyadicU (n : ℕ) : Real.exp (mellinDyadicU n) = 2 ^ n := by
  unfold mellinDyadicU
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]

/-! ## 5. Bloc canonique de Mellin -/

/-- **Bloc de Mellin canonique.** Intégrale de Mellin du signal d'erreur `ψ` sur la fenêtre
dyadique `[e^{U_n}, 2 e^{U_n}]`. Utilise la puissance complexe canonique Mathlib `(t : ℂ) ^ w`
pour base réelle positive. -/
noncomputable def psiMellinBlock (n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Real.exp (mellinDyadicU n)..(2 * Real.exp (mellinDyadicU n)),
    (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)

/-! ## 6. Cauchy–Schwarz dyadique élémentaire -/

/-- **Cauchy–Schwarz élémentaire pour les intégrales de segment réelles.**
Preuve directe par discriminant : `∫(f-rg)² ≥ 0` pour `r = P/B` donne `E·B ≥ P²`. Aucune
brique Mathlib de Cauchy–Schwarz intégrale générique n'est requise. -/
theorem intervalIntegral_mul_le_sqrt_mul_sqrt
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf2 : IntervalIntegrable (fun t => (f t) ^ 2) MeasureTheory.volume a b)
    (hg2 : IntervalIntegrable (fun t => (g t) ^ 2) MeasureTheory.volume a b)
    (hfg : IntervalIntegrable (fun t => f t * g t) MeasureTheory.volume a b)
    (hB : 0 < ∫ t in a..b, (g t) ^ 2) :
    (∫ t in a..b, f t * g t)
      ≤ Real.sqrt (∫ t in a..b, (f t) ^ 2) * Real.sqrt (∫ t in a..b, (g t) ^ 2) := by
  have hE_nonneg : 0 ≤ ∫ t in a..b, (f t) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  set E := ∫ t in a..b, (f t) ^ 2 with hEdef
  set B := ∫ t in a..b, (g t) ^ 2 with hBdef
  set P := ∫ t in a..b, f t * g t with hPdef
  have hB0 : B ≠ 0 := hB.ne'
  have heq : (fun t => (f t - (P / B) * g t) ^ 2)
      = fun t => (f t) ^ 2 - (2 * (P / B)) * (f t * g t) + (P / B) ^ 2 * (g t) ^ 2 := by
    funext t; ring
  have hnonneg : 0 ≤ ∫ t in a..b, (f t - (P / B) * g t) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have hexpand : (∫ t in a..b, (f t - (P / B) * g t) ^ 2) = E - P ^ 2 / B := by
    rw [heq, intervalIntegral.integral_add (hf2.sub (hfg.const_mul (2 * (P / B))))
        (hg2.const_mul ((P / B) ^ 2)),
      intervalIntegral.integral_sub hf2 (hfg.const_mul (2 * (P / B))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← hEdef, ← hBdef, ← hPdef]
    field_simp
    ring
  rw [hexpand] at hnonneg
  have hdiv : P ^ 2 / B ≤ E := by linarith
  have hPsq : P ^ 2 ≤ E * B := (div_le_iff₀ hB).mp hdiv
  have habsP : |P| ≤ Real.sqrt E * Real.sqrt B := by
    have hEB : Real.sqrt (P ^ 2) ≤ Real.sqrt (E * B) := Real.sqrt_le_sqrt hPsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hE_nonneg] at hEB
  calc P ≤ |P| := le_abs_self P
    _ ≤ Real.sqrt E * Real.sqrt B := habsP

/-- `sqrt(exp t) = exp(t/2)`, brique de recombinaison des deux facteurs de Cauchy–Schwarz. -/
theorem sqrt_exp (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

/-! ## 7. Majorant explicite du second facteur (borne géométrique de puissance) -/

/-- Sur `[a, 2a]` avec `a > 0` et `σ > 0`, `∫ x^{-2σ} dx ≤ a^{1-2σ}` : monotonie ponctuelle
`x^{-2σ} ≤ a^{-2σ}` combinée à `b - a = a`. -/
theorem integral_rpow_neg_two_sigma_le
    {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (∫ x in a..(2 * a), x ^ (-2 * σ)) ≤ a ^ (1 - 2 * σ) := by
  have hab : a ≤ 2 * a := by linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-2 * σ)) (Set.uIcc a (2 * a)) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx
    left
    rw [Set.uIcc_of_le hab] at hx
    exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hintble : IntervalIntegrable (fun x : ℝ => x ^ (-2 * σ)) MeasureTheory.volume a (2 * a) :=
    hcont.intervalIntegrable
  have hbound : ∀ x ∈ Set.Icc a (2 * a), x ^ (-2 * σ) ≤ a ^ (-2 * σ) := by
    intro x hx
    apply Real.rpow_le_rpow_of_nonpos ha hx.1
    linarith
  have hle : (∫ x in a..(2 * a), x ^ (-2 * σ)) ≤ ∫ _x in a..(2 * a), a ^ (-2 * σ) :=
    intervalIntegral.integral_mono_on hab hintble intervalIntegrable_const hbound
  have heval : (∫ _x in a..(2 * a), a ^ (-2 * σ)) = a * a ^ (-2 * σ) := by
    rw [intervalIntegral.integral_const]
    ring
  rw [heval] at hle
  have hcomb : a * a ^ (-2 * σ) = a ^ (1 - 2 * σ) := by
    rw [show (1:ℝ) - 2 * σ = 1 + (-2 * σ) by ring, Real.rpow_add ha, Real.rpow_one]
  rwa [hcomb] at hle

/-! ## 8. Majorant explicite du bloc de Mellin et sommabilité absolue -/

/-- Générique : mesurable + borné sur `[a,b]` (`a ≤ b`) ⟹ interval-intégrable. Brique commune
réutilisée pour `f` et `f²`. -/
theorem bounded_measurable_intervalIntegrable
    {h : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hh : Measurable h) (hbound : ∀ t ∈ Set.Icc a b, |h t| ≤ M) :
    IntervalIntegrable h MeasureTheory.volume a b := by
  have hae : AEStronglyMeasurable h (MeasureTheory.volume.restrict (Ι a b)) :=
    hh.aestronglyMeasurable
  refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const hae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have htIcc : t ∈ Set.Icc a b := by
    rw [Set.uIoc_of_le hab] at ht
    exact ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs]
  exact hbound t htIcc

/-- Norme du noyau de Mellin `t^{-s-1}` sur base réelle positive : `‖t^{-s-1}‖ = t^{-σ-1}`. -/
theorem norm_cpow_neg_s_sub_one {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (-s - 1)‖ = t ^ (-s.re - 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
  congr 1

/-- **Majorant Cauchy–Schwarz du bloc de Mellin, en termes de l'énergie locale `ψ`.**
`‖psiMellinBlock n s‖ ≤ sqrt(psiMellinLocalEnergy U_n) · sqrt(a_n^{1-2σ})`, avec
`a_n = e^{U_n}`. Réutilise `psiMellinLocalEnergy`, aucune nouvelle énergie concurrente. -/
theorem norm_psiMellinBlock_le (n : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖psiMellinBlock n s‖
      ≤ Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
        * Real.sqrt ((Real.exp (mellinDyadicU n)) ^ (1 - 2 * s.re)) := by
  set U := mellinDyadicU n with hUdef
  set a := Real.exp U with hadef
  have haU : 0 ≤ U := mellinDyadicU_nonneg n
  have hapos : 0 < a := Real.exp_pos U
  have hab : a ≤ 2 * a := by linarith
  set σ := s.re with hσdef
  have hσpos : 0 < σ := by rw [hσdef]; linarith
  set f : ℝ → ℝ := fun t => |psiErrorReal t| / t with hfdef
  set g : ℝ → ℝ := fun t => t ^ (-σ) with hgdef
  -- (a) domination ponctuelle du noyau complexe par le produit réel `f·g`, puis passage à la norme
  have hnorm_int : ‖psiMellinBlock n s‖
      ≤ ∫ t in a..(2 * a), ‖(psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)‖ := by
    unfold psiMellinBlock
    rw [← hUdef, ← hadef]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hnorm_eq : ∀ t ∈ Set.Icc a (2 * a),
      ‖(psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)‖ = f t * g t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1
    rw [norm_mul, norm_cpow_neg_s_sub_one htpos s]
    have hreal : ‖(psiErrorReal t : ℂ)‖ = |psiErrorReal t| := Complex.norm_real _
    rw [hreal, hfdef, hgdef, ← hσdef]
    show |psiErrorReal t| * t ^ (-σ - 1) = |psiErrorReal t| / t * t ^ (-σ)
    rw [show (-σ - 1 : ℝ) = -σ + (-1) by ring, Real.rpow_add htpos, Real.rpow_neg_one]
    ring
  have hcongr : (∫ t in a..(2 * a), ‖(psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)‖)
      = ∫ t in a..(2 * a), f t * g t :=
    intervalIntegral.integral_congr (fun t ht => hnorm_eq t (by rwa [Set.uIcc_of_le hab] at ht))
  -- (b) intégrabilité réelle de `f`, `g`, `f²`, `g²`, `f·g` sur `[a,2a]`
  have hCbound : ∀ t ∈ Set.Icc a (2 * a), |psiErrorReal t| ≤ 2 * (Real.log 4 + 4) * a := by
    intro t ht
    exact psiErrorReal_bound_on_window haU t ht
  set C : ℝ := 2 * (Real.log 4 + 4) * a with hCdef
  have hCnonneg : 0 ≤ C := by
    rw [hCdef]
    have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hfmeas : Measurable f := by
    rw [hfdef]
    exact (psiErrorReal_measurable.abs).div measurable_id
  have hfbound : ∀ t ∈ Set.Icc a (2 * a), |f t| ≤ C / a := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1
    have hb : |psiErrorReal t| ≤ C := hCbound t ht
    have hfnonneg : 0 ≤ f t := by rw [hfdef]; positivity
    rw [abs_of_nonneg hfnonneg, hfdef]
    show |psiErrorReal t| / t ≤ C / a
    rw [div_le_div_iff₀ htpos hapos]
    exact mul_le_mul hb ht.1 hapos.le hCnonneg
  have hfint : IntervalIntegrable f MeasureTheory.volume a (2 * a) :=
    bounded_measurable_intervalIntegrable hab hfmeas hfbound
  have hgcont : ContinuousOn g (Set.uIcc a (2 * a)) := by
    rw [hgdef]
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx
    left
    rw [Set.uIcc_of_le hab] at hx
    exact ne_of_gt (lt_of_lt_of_le hapos hx.1)
  have hgint : IntervalIntegrable g MeasureTheory.volume a (2 * a) := hgcont.intervalIntegrable
  have hg2cont : ContinuousOn (fun t => (g t) ^ 2) (Set.uIcc a (2 * a)) := hgcont.pow 2
  have hg2int : IntervalIntegrable (fun t => (g t) ^ 2) MeasureTheory.volume a (2 * a) :=
    hg2cont.intervalIntegrable
  have hf2int : IntervalIntegrable (fun t => (f t) ^ 2) MeasureTheory.volume a (2 * a) := by
    apply bounded_measurable_intervalIntegrable hab (hfmeas.pow_const 2) (M := (C / a) ^ 2)
    intro t ht
    have hb := hfbound t ht
    rw [abs_of_nonneg (sq_nonneg _)]
    calc (f t) ^ 2 ≤ |f t| ^ 2 := by rw [sq_abs]
      _ ≤ (C / a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hfgint : IntervalIntegrable (fun t => f t * g t) MeasureTheory.volume a (2 * a) :=
    hfint.mul_continuousOn hgcont
  -- (c) identification à l'énergie locale `ψ`, positivité du second facteur, Cauchy–Schwarz
  have hf2eq : (∫ t in a..(2 * a), (f t) ^ 2) = psiMellinLocalEnergy U := by
    unfold psiMellinLocalEnergy
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1
    rw [hfdef]
    show (|psiErrorReal t| / t) ^ 2 = (psiErrorReal t) ^ 2 / t ^ 2
    rw [div_pow, sq_abs]
  have hg2eq_integral : (∫ t in a..(2 * a), (g t) ^ 2) = ∫ t in a..(2 * a), t ^ (-2 * σ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1
    rw [hgdef]
    show (t ^ (-σ)) ^ 2 = t ^ (-2 * σ)
    rw [sq, ← Real.rpow_add htpos, show (-σ + -σ : ℝ) = -2 * σ from by ring]
  have hg2B : 0 < ∫ t in a..(2 * a), (g t) ^ 2 := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hg2int _ (by linarith)
    intro t ht
    have htpos : 0 < t := lt_trans hapos ht.1
    rw [hgdef]
    show 0 < (t ^ (-σ)) ^ 2
    have hpos : (0:ℝ) < t ^ (-σ) := Real.rpow_pos_of_pos htpos _
    positivity
  have hCS := intervalIntegral_mul_le_sqrt_mul_sqrt hab hf2int hg2int hfgint hg2B
  rw [hf2eq, hg2eq_integral] at hCS
  calc ‖psiMellinBlock n s‖
      ≤ ∫ t in a..(2 * a), ‖(psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)‖ := hnorm_int
    _ = ∫ t in a..(2 * a), f t * g t := hcongr
    _ ≤ Real.sqrt (psiMellinLocalEnergy U) * Real.sqrt (∫ t in a..(2 * a), t ^ (-2 * σ)) := hCS
    _ ≤ Real.sqrt (psiMellinLocalEnergy U) * Real.sqrt (a ^ (1 - 2 * σ)) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (integral_rpow_neg_two_sigma_le hapos hσpos))
          (Real.sqrt_nonneg _)

/-! ## 8b. Sommabilité absolue -/

/-- **Sommabilité absolue de la série des blocs de Mellin, sous sous-exponentialité de
l'énergie `ψ`.** Première porte mathématique obligatoire de M.52 (§8). -/
theorem psiErrorMellin_summable
    (hsub : Subexponential psiMellinLocalEnergy)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n : ℕ => psiMellinBlock n s) := by
  obtain ⟨ε, hε, hεlt⟩ := exists_admissible_mellin_epsilon s.re hs
  obtain ⟨Cε, hCε, hEb⟩ := hsub ε hε
  set r : ℝ := Real.exp ((ε + 1 - 2 * s.re) / 2 * Real.log 2) with hrdef
  have hrate_neg : (ε + 1 - 2 * s.re) / 2 < 0 := mellin_block_exponent_negative s.re ε hεlt
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hrdef, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos hrate_neg hlog2pos
  have hsqrtCε : 0 ≤ Real.sqrt Cε := Real.sqrt_nonneg _
  have hbound : ∀ n : ℕ, ‖psiMellinBlock n s‖ ≤ Real.sqrt Cε * r ^ n := by
    intro n
    have hUnonneg : 0 ≤ mellinDyadicU n := mellinDyadicU_nonneg n
    have hE := hEb (mellinDyadicU n) hUnonneg
    have hE_nonneg : 0 ≤ psiMellinLocalEnergy (mellinDyadicU n) :=
      psiMellinLocalEnergy_nonneg hUnonneg
    have hstep1 : Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
        ≤ Real.sqrt Cε * Real.exp (ε * mellinDyadicU n / 2) := by
      have : Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
          ≤ Real.sqrt (Cε * Real.exp (ε * mellinDyadicU n)) := Real.sqrt_le_sqrt hE
      rwa [Real.sqrt_mul hCε.le, sqrt_exp] at this
    have hstep2 : Real.sqrt ((Real.exp (mellinDyadicU n)) ^ (1 - 2 * s.re))
        = Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, sqrt_exp]
      congr 1
      ring
    have hmain := norm_psiMellinBlock_le n hs
    rw [hstep2] at hmain
    have hcomb : Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
        * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2)
        ≤ (Real.sqrt Cε * Real.exp (ε * mellinDyadicU n / 2))
          * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2) :=
      mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
    have hexp_comb : Real.exp (ε * mellinDyadicU n / 2) * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2)
        = Real.exp ((ε + 1 - 2 * s.re) / 2 * mellinDyadicU n) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpow : Real.exp ((ε + 1 - 2 * s.re) / 2 * mellinDyadicU n) = r ^ n := by
      rw [hrdef, ← Real.exp_nat_mul]
      congr 1
      unfold mellinDyadicU
      ring
    calc ‖psiMellinBlock n s‖
        ≤ Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
          * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2) := hmain
      _ ≤ (Real.sqrt Cε * Real.exp (ε * mellinDyadicU n / 2))
          * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2) := hcomb
      _ = Real.sqrt Cε * (Real.exp (ε * mellinDyadicU n / 2)
          * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2)) := by ring
      _ = Real.sqrt Cε * Real.exp ((ε + 1 - 2 * s.re) / 2 * mellinDyadicU n) := by rw [hexp_comb]
      _ = Real.sqrt Cε * r ^ n := by rw [hpow]
  have hgeom : Summable (fun n : ℕ => Real.sqrt Cε * r ^ n) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  exact Summable.of_norm_bounded hgeom hbound

end RhGap

#print axioms RhGap.mellinDyadicU_nonneg
#print axioms RhGap.exp_mellinDyadicU
#print axioms RhGap.intervalIntegral_mul_le_sqrt_mul_sqrt
#print axioms RhGap.sqrt_exp
#print axioms RhGap.integral_rpow_neg_two_sigma_le
#print axioms RhGap.bounded_measurable_intervalIntegrable
#print axioms RhGap.norm_cpow_neg_s_sub_one
#print axioms RhGap.norm_psiMellinBlock_le
#print axioms RhGap.psiErrorMellin_summable
