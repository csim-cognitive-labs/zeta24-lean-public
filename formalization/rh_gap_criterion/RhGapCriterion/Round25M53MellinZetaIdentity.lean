/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude
-/
import RhGapCriterion.Round25M52MellinZetaIdentity

/-!
# Mission M.53 — clôture de `psiErrorMellin_eq_zeta_logDeriv` (Tour 25 / §25-A)

Ce fichier poursuit `Round25M52MellinZetaIdentity.lean` et prouve la chaîne complète 25-A1 → 25-A4 :

* 25-A1/25-A2 : la somme dyadique `psiErrorMellin` s'identifie à l'intégrale impropre
  `∫ x in Ioi 1, psiErrorReal x · x^{-s-1}`, par recollement exact des fenêtres dyadiques
  `Ioc (2^n) (2^{n+1})` (disjointes, d'union exactement `Ioi 1`).
* 25-A3 : `∫ x in Ioi 1, ψ(x) · x^{-s-1} = LSeries Λ s / s`, par la décomposition en couches
  (« layer cake ») de `ψ(x) = ∑_{n≤x} Λ(n)` en indicatrices `Ici n`.
* 25-A4 : combinaison algébrique donnant `psiErrorMellin_eq_zeta_logDeriv`.
-/

open MeasureTheory Real Finset Complex Set Function ArithmeticFunction LSeries.notation Filter
open scoped Interval

namespace RhGap

/-! ## 25-A1a. Fenêtres dyadiques : partition exacte de `Ioi 1` -/

/-- Les fenêtres dyadiques `Ioc (2^n) (2^{n+1})` sont deux à deux disjointes. -/
theorem mellinDyadicWindow_disjoint {n m : ℕ} (hnm : n < m) :
    Disjoint (Set.Ioc ((2:ℝ)^n) (2^(n+1))) (Set.Ioc ((2:ℝ)^m) (2^(m+1))) := by
  apply Set.disjoint_left.mpr
  intro x hx1 hx2
  have h1 : x ≤ (2:ℝ)^(n+1) := hx1.2
  have h2 : (2:ℝ)^m < x := hx2.1
  have hmono : (2:ℝ)^(n+1) ≤ (2:ℝ)^m :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
  linarith

/-- Version `Pairwise` de la disjonction des fenêtres dyadiques. -/
theorem mellinDyadicWindow_pairwise :
    Pairwise (Disjoint on fun n : ℕ => Set.Ioc ((2:ℝ)^n) (2^(n+1))) := by
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact mellinDyadicWindow_disjoint h
  · exact (mellinDyadicWindow_disjoint h).symm

/-- **Recollement exact** : l'union de toutes les fenêtres dyadiques `Ioc (2^n) (2^{n+1})`
(`n : ℕ`) est exactement `Ioi 1`, sans aucune correction de mesure nulle. -/
theorem iUnion_mellinDyadicWindow_eq_Ioi_one :
    (⋃ n : ℕ, Set.Ioc ((2:ℝ)^n) (2^(n+1))) = Set.Ioi (1:ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨n, hn1, _⟩
    calc (1:ℝ) = 2^0 := by norm_num
      _ ≤ 2^n := pow_le_pow_right₀ (by norm_num) (Nat.zero_le n)
      _ < x := hn1
  · intro hx1
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1.le (by norm_num : (1:ℝ) < 2)
    rcases eq_or_lt_of_le hn1 with heq | hlt
    · have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exfalso; rw [h0] at heq; simp at heq; linarith [hx1]
        · exact h0
      refine ⟨n - 1, ?_, ?_⟩
      · have hlt : (2:ℝ) ^ (n - 1) < 2 ^ n :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        rwa [heq] at hlt
      · have hcast : n - 1 + 1 = n := by omega
        rw [hcast]
        exact le_of_eq heq.symm
    · exact ⟨n, hlt, hn2.le⟩

/-! ## 25-A1b. Réécriture des blocs comme intégrales d'ensemble -/

/-- Le bloc de Mellin `psiMellinBlock n s` coïncide avec l'intégrale d'ensemble sur la fenêtre
`Ioc (2^n) (2^{n+1})` (réécriture exacte de `intervalIntegral` en `setIntegral`, via
`exp_mellinDyadicU`). -/
theorem psiMellinBlock_eq_setIntegral (n : ℕ) (s : ℂ) :
    psiMellinBlock n s
      = ∫ t in Set.Ioc ((2:ℝ)^n) (2^(n+1)), (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  unfold psiMellinBlock
  have hab : Real.exp (mellinDyadicU n) ≤ 2 * Real.exp (mellinDyadicU n) := by
    nlinarith [Real.exp_pos (mellinDyadicU n)]
  rw [intervalIntegral.integral_of_le hab, exp_mellinDyadicU, pow_succ']

/-! ## 25-A1c. Majorant L1 dyadique (identique au majorant Cauchy–Schwarz de M.52) -/

/-- **Majorant L1 du bloc de Mellin.** Même bilan Cauchy–Schwarz que `norm_psiMellinBlock_le`,
mais appliqué directement à l'intégrale de la norme (et non à la norme de l'intégrale). C'est
exactement l'étape intermédiaire `hnorm_int`/`hCS` de M.52 §8, isolée ici pour 25-A1. -/
theorem integral_norm_psiMellinBlock_le (n : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) :
    (∫ t in Set.Ioc ((2:ℝ)^n) (2^(n+1)), ‖(psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)‖)
      ≤ Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
        * Real.sqrt ((Real.exp (mellinDyadicU n)) ^ (1 - 2 * s.re)) := by
  have hpow : ((2:ℝ)^n) = Real.exp (mellinDyadicU n) := (exp_mellinDyadicU n).symm
  have hpow1 : ((2:ℝ)^(n+1)) = 2 * Real.exp (mellinDyadicU n) := by
    rw [pow_succ', hpow]
  rw [hpow, hpow1]
  set U := mellinDyadicU n with hUdef
  set a := Real.exp U with hadef
  have haU : 0 ≤ U := mellinDyadicU_nonneg n
  have hapos : 0 < a := Real.exp_pos U
  have hab : a ≤ 2 * a := by linarith
  set σ := s.re with hσdef
  have hσpos : 0 < σ := by rw [hσdef]; linarith
  set f : ℝ → ℝ := fun t => |psiErrorReal t| / t with hfdef
  set g : ℝ → ℝ := fun t => t ^ (-σ) with hgdef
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
  have hcongr : (∫ t in Set.Ioc a (2 * a),
      ‖(psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)‖)
      = ∫ t in Set.Ioc a (2 * a), f t * g t := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact hnorm_eq t ⟨ht.1.le, ht.2⟩
  rw [hcongr]
  -- passage à l'intervalIntegral pour réutiliser les briques M.52
  have hsetToInterval : (∫ t in Set.Ioc a (2 * a), f t * g t)
      = ∫ t in a..(2 * a), f t * g t := (intervalIntegral.integral_of_le hab).symm
  rw [hsetToInterval]
  -- intégrabilité réelle de `f`, `g`, `f²`, `g²`, `f·g` sur `[a,2a]` (identique à M.52)
  have hCbound : ∀ t ∈ Set.Icc a (2 * a), |psiErrorReal t| ≤ 2 * (Real.log 4 + 4) * a :=
    fun t ht => psiErrorReal_bound_on_window haU t ht
  set C : ℝ := 2 * (Real.log 4 + 4) * a with hCdef
  have hCnonneg : 0 ≤ C := by
    rw [hCdef]; have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity
  have hfmeas : Measurable f := by
    rw [hfdef]; exact (psiErrorReal_measurable.abs).div measurable_id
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
    left; rw [Set.uIcc_of_le hab] at hx; exact ne_of_gt (lt_of_lt_of_le hapos hx.1)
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
  have hf2eq : (∫ t in a..(2 * a), (f t) ^ 2) = psiMellinLocalEnergy U := by
    unfold psiMellinLocalEnergy
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1
    rw [hfdef]; show (|psiErrorReal t| / t) ^ 2 = (psiErrorReal t) ^ 2 / t ^ 2
    rw [div_pow, sq_abs]
  have hg2eq_integral : (∫ t in a..(2 * a), (g t) ^ 2) = ∫ t in a..(2 * a), t ^ (-2 * σ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le hapos ht.1
    rw [hgdef]; show (t ^ (-σ)) ^ 2 = t ^ (-2 * σ)
    rw [sq, ← Real.rpow_add htpos, show (-σ + -σ : ℝ) = -2 * σ from by ring]
  have hg2B : 0 < ∫ t in a..(2 * a), (g t) ^ 2 := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hg2int _ (by linarith)
    intro t ht
    have htpos : 0 < t := lt_trans hapos ht.1
    rw [hgdef]; show 0 < (t ^ (-σ)) ^ 2
    have hpos : (0:ℝ) < t ^ (-σ) := Real.rpow_pos_of_pos htpos _
    positivity
  have hCS := intervalIntegral_mul_le_sqrt_mul_sqrt hab hf2int hg2int hfgint hg2B
  rw [hf2eq, hg2eq_integral] at hCS
  calc (∫ t in a..(2 * a), f t * g t)
      ≤ Real.sqrt (psiMellinLocalEnergy U) * Real.sqrt (∫ t in a..(2 * a), t ^ (-2 * σ)) := hCS
    _ ≤ Real.sqrt (psiMellinLocalEnergy U) * Real.sqrt (a ^ (1 - 2 * σ)) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (integral_rpow_neg_two_sigma_le hapos hσpos))
          (Real.sqrt_nonneg _)

/-! ## 25-A1d. Sommabilité de la série des normes L1 dyadiques -/

/-- **Sommabilité L1 dyadique** (mission M.53, §5, obligation 25-A1). Même argument
géométrique que `psiErrorMellin_summable`, appliqué à `integral_norm_psiMellinBlock_le`
(intégrale de la norme au lieu de la norme de l'intégrale). -/
theorem summable_integral_norm_psiMellinBlock
    (hsub : Subexponential psiMellinLocalEnergy) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n : ℕ => ∫ t in Set.Ioc ((2:ℝ)^n) (2^(n+1)),
      ‖(psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)‖) := by
  obtain ⟨ε, hε, hεlt⟩ := exists_admissible_mellin_epsilon s.re hs
  obtain ⟨Cε, hCε, hEb⟩ := hsub ε hε
  set r : ℝ := Real.exp ((ε + 1 - 2 * s.re) / 2 * Real.log 2) with hrdef
  have hrate_neg : (ε + 1 - 2 * s.re) / 2 < 0 := mellin_block_exponent_negative s.re ε hεlt
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hrdef, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos hrate_neg hlog2pos
  have hbound : ∀ n : ℕ,
      (∫ t in Set.Ioc ((2:ℝ)^n) (2^(n+1)), ‖(psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)‖)
        ≤ Real.sqrt Cε * r ^ n := by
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
      congr 1; ring
    have hmain := integral_norm_psiMellinBlock_le n hs
    rw [hstep2] at hmain
    have hcomb : Real.sqrt (psiMellinLocalEnergy (mellinDyadicU n))
        * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2)
        ≤ (Real.sqrt Cε * Real.exp (ε * mellinDyadicU n / 2))
          * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2) :=
      mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
    have hexp_comb : Real.exp (ε * mellinDyadicU n / 2)
        * Real.exp ((1 - 2 * s.re) * mellinDyadicU n / 2)
        = Real.exp ((ε + 1 - 2 * s.re) / 2 * mellinDyadicU n) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : Real.exp ((ε + 1 - 2 * s.re) / 2 * mellinDyadicU n) = r ^ n := by
      rw [hrdef, ← Real.exp_nat_mul]; congr 1; unfold mellinDyadicU; ring
    calc (∫ t in Set.Ioc ((2:ℝ)^n) (2^(n+1)), ‖(psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)‖)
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
  exact Summable.of_nonneg_of_le
    (fun n => integral_nonneg (fun t => norm_nonneg _)) hbound hgeom

/-! ## 25-A2. `psiErrorMellin` comme intégrale impropre sur `Ioi 1` -/

/-- Intégrabilité de chaque bloc dyadique, forme `IntegrableOn` (nécessaire pour
`integrableOn_iUnion_of_summable_integral_norm` et `hasSum_integral_iUnion`). -/
theorem psiErrorMellinIntegrand_integrableOn_window (n : ℕ) (s : ℂ) :
    IntegrableOn (fun t => (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioc ((2:ℝ)^n) (2^(n+1))) MeasureTheory.volume := by
  have hpow : ((2:ℝ)^n) = Real.exp (mellinDyadicU n) := (exp_mellinDyadicU n).symm
  have hpow1 : ((2:ℝ)^(n+1)) = 2 * Real.exp (mellinDyadicU n) := by rw [pow_succ', hpow]
  rw [hpow, hpow1]
  have hab : Real.exp (mellinDyadicU n) ≤ 2 * Real.exp (mellinDyadicU n) := by
    nlinarith [Real.exp_pos (mellinDyadicU n)]
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact psiMellinBlock_integrand_intervalIntegrable n s

/-- **Intégrabilité globale sur `Ioi 1`** (sous sous-exponentialité), via recollement des
blocs dyadiques (`integrableOn_iUnion_of_summable_integral_norm`, aucune disjonction requise
pour cette brique). -/
theorem psiErrorMellinIntegrand_integrableOn_Ioi_one
    (hsub : Subexponential psiMellinLocalEnergy) {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun x => (psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1:ℝ)) MeasureTheory.volume := by
  rw [← iUnion_mellinDyadicWindow_eq_Ioi_one]
  exact integrableOn_iUnion_of_summable_integral_norm
    (fun n => psiErrorMellinIntegrand_integrableOn_window n s)
    (summable_integral_norm_psiMellinBlock hsub hs)

/-- **Terminal 25-A2.** `psiErrorMellin` (somme dyadique) coïncide avec l'intégrale impropre sur
`Ioi 1`, par recollement exact des blocs (`hasSum_integral_iUnion` sur les fenêtres disjointes
dont l'union est exactement `Ioi 1`, combiné à l'unicité de la limite d'une série convergente
dans l'espace séparé `ℂ`). -/
theorem psiErrorMellin_eq_integral_Ioi
    (hsub : Subexponential psiMellinLocalEnergy) {s : ℂ} (hs : 1 / 2 < s.re) :
    psiErrorMellin s = ∫ x in Set.Ioi (1:ℝ), (psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hIntegrableUnion := psiErrorMellinIntegrand_integrableOn_Ioi_one hsub hs
  rw [← iUnion_mellinDyadicWindow_eq_Ioi_one] at hIntegrableUnion
  have hHasSumWindows := hasSum_integral_iUnion
    (fun n => measurableSet_Ioc) mellinDyadicWindow_pairwise hIntegrableUnion
  rw [iUnion_mellinDyadicWindow_eq_Ioi_one] at hHasSumWindows
  have hHasSumBlocks : HasSum (fun n : ℕ => psiMellinBlock n s)
      (∫ x in Set.Ioi (1:ℝ), (psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1)) := by
    have hcongr : (fun n : ℕ => ∫ t in Set.Ioc ((2:ℝ)^n) (2^(n+1)),
        (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1))
        = fun n : ℕ => psiMellinBlock n s :=
      funext (fun n => (psiMellinBlock_eq_setIntegral n s).symm)
    rwa [hcongr] at hHasSumWindows
  have hHasSumTsum : HasSum (fun n : ℕ => psiMellinBlock n s) (psiErrorMellin s) :=
    (psiErrorMellin_summable hsub hs).hasSum
  exact (hHasSumTsum.unique hHasSumBlocks)

/-! ## 25-A3. Terme de von Mangoldt : `∫ x in Ioi 1, ψ(x)·x^{-s-1} = LSeries Λ s / s` -/

/-- Terme de la décomposition en couches (« layer cake ») de `ψ` : `Λ(n)·x^{-s-1}` sur
`Ici n`, `0` ailleurs. -/
private noncomputable def vonMangoldtMellinTerm (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  if (n:ℝ) ≤ x then (Λ n : ℂ) * (x : ℂ) ^ (-s - 1) else 0

/-- `ψ(x) = ∑_{n≤x} Λ(n)` comme `HasSum` d'une indicatrice (support fini, donc trivialement
sommable). -/
theorem hasSum_indicator_vonMangoldt_eq_psi {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => if (n:ℝ) ≤ x then (Λ n : ℂ) else 0) (Chebyshev.psi x : ℂ) := by
  have hpsi : (Chebyshev.psi x : ℂ)
      = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (if (n:ℝ) ≤ x then (Λ n : ℂ) else 0) := by
    rw [Chebyshev.psi_eq_sum_Icc x, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.mem_Icc] at hn
    have hnx : (n:ℝ) ≤ x := (Nat.le_floor_iff hx).mp hn.2
    simp [hnx]
  rw [hpsi]
  have hzero : ∀ n ∉ Finset.Icc 0 ⌊x⌋₊, (if (n:ℝ) ≤ x then (Λ n : ℂ) else 0) = 0 := by
    intro n hn
    simp only [Finset.mem_Icc, Nat.zero_le, true_and, not_le] at hn
    have hxn : x < (n:ℝ) := (Nat.floor_lt hx).mp hn
    simp [not_le.mpr hxn]
  exact (hasSum_sum_of_ne_finset_zero hzero : HasSum _ _ (SummationFilter.unconditional ℕ))

/-- Version « couches » ponctuelle : `∑ᵢ vonMangoldtMellinTerm s i x = ψ(x)·x^{-s-1}`. -/
theorem hasSum_vonMangoldtMellinTerm (s : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => vonMangoldtMellinTerm s n x)
      ((Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1)) := by
  have hbase := (hasSum_indicator_vonMangoldt_eq_psi hx).mul_right ((x:ℂ) ^ (-s - 1))
  have hfun_eq : (fun n : ℕ => vonMangoldtMellinTerm s n x)
      = fun n : ℕ => (if (n:ℝ) ≤ x then (Λ n : ℂ) else 0) * (x:ℂ) ^ (-s - 1) := by
    funext n
    unfold vonMangoldtMellinTerm
    by_cases h : (n:ℝ) ≤ x <;> simp [h]
  rw [hfun_eq]
  exact hbase

/-- Valeur classique de `∫ x in Ioi c, x^{-s-1} dx = c^{-s}/s` pour `Re s > 0`, `c > 0`
(wrapper de `integral_Ioi_cpow_of_lt`, exposant décalé de `1` par rapport à
`integral_Ioi_one_cpow_neg`). -/
theorem integral_Ioi_cpow_neg_s_sub_one {s : ℂ} (hs : 0 < s.re) {c : ℝ} (hc : 0 < c) :
    (∫ x in Set.Ioi c, (x : ℂ) ^ (-s - 1)) = (c : ℂ) ^ (-s) / s := by
  have ha : (-s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
  have hkey := integral_Ioi_cpow_of_lt ha hc
  rw [hkey, show (-s - 1 + 1 : ℂ) = -s by ring, neg_div_neg_eq]

/-- Analogue réel : `∫ x in Ioi c, x^{-σ-1} dx = c^{-σ}/σ` pour `σ > 0`, `c > 0`. -/
theorem integral_Ioi_rpow_neg_sigma_sub_one {σ : ℝ} (hσ : 0 < σ) {c : ℝ} (hc : 0 < c) :
    (∫ x in Set.Ioi c, x ^ (-σ - 1)) = c ^ (-σ) / σ := by
  have ha : (-σ - 1) < -1 := by linarith
  have hkey := integral_Ioi_rpow_of_lt ha hc
  rw [hkey, show (-σ - 1 + 1 : ℝ) = -σ by ring, neg_div_neg_eq]

/-- Intégrabilité de chaque terme sur `Ioi 1` : réécriture en indicatrice de `Ici n`, puis
intégrabilité globale de `x^{-s-1}` sur `Ioi 1` restreinte à un sous-ensemble. -/
theorem vonMangoldtMellinTerm_integrableOn (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (vonMangoldtMellinTerm s n) (Set.Ioi (1:ℝ)) MeasureTheory.volume := by
  have heq : vonMangoldtMellinTerm s n
      = Set.indicator (Set.Ici (n:ℝ)) (fun x => (Λ n : ℂ) * (x : ℂ) ^ (-s - 1)) := by
    funext x
    unfold vonMangoldtMellinTerm
    by_cases h : (n:ℝ) ≤ x <;> simp [Set.indicator, h, Set.mem_Ici]
  rw [heq, integrableOn_indicator_iff measurableSet_Ici]
  have hlt : (-s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
  have hglobal : IntegrableOn (fun x : ℝ => (x:ℂ) ^ (-s - 1)) (Set.Ioi (1:ℝ)) MeasureTheory.volume :=
    integrableOn_Ioi_cpow_of_lt hlt one_pos
  have hglobal' : IntegrableOn (fun x : ℝ => (Λ n : ℂ) * (x:ℂ) ^ (-s - 1)) (Set.Ioi (1:ℝ))
      MeasureTheory.volume := hglobal.const_mul (Λ n : ℂ)
  exact IntegrableOn.mono_set hglobal' Set.inter_subset_right

/-- Norme ponctuelle du terme, en fonction de l'exposant réel `-σ-1` (pour `x > 0`). -/
theorem norm_vonMangoldtMellinTerm (n : ℕ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖vonMangoldtMellinTerm s n x‖ = if (n:ℝ) ≤ x then Λ n * x ^ (-s.re - 1) else 0 := by
  unfold vonMangoldtMellinTerm
  by_cases h : (n:ℝ) ≤ x
  · simp only [if_pos h, norm_mul, norm_cpow_neg_s_sub_one hx s]
    congr 1
    rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  · simp [if_neg h]

/-- **Valeur exacte de l'intégrale du terme sur `Ioi 1`.** Recollement `Ici n ∩ Ioi 1` avec
`Ioi (max n 1)` (différence de mesure nulle, `Ioi_ae_eq_Ici`), puis évaluation classique. -/
theorem integral_vonMangoldtMellinTerm (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1:ℝ), vonMangoldtMellinTerm s n x) = LSeries.term ↗Λ s n / s := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hz : vonMangoldtMellinTerm s 0 = fun _ : ℝ => (0:ℂ) := by
      funext x
      unfold vonMangoldtMellinTerm
      simp [ArithmeticFunction.map_zero]
    rw [hz]
    simp [LSeries.term]
  · have heq : vonMangoldtMellinTerm s n
        = Set.indicator (Set.Ici (n:ℝ)) (fun x => (Λ n : ℂ) * (x : ℂ) ^ (-s - 1)) := by
      funext x
      unfold vonMangoldtMellinTerm
      by_cases h : (n:ℝ) ≤ x <;> simp [Set.indicator, h, Set.mem_Ici]
    rw [heq, setIntegral_indicator measurableSet_Ici]
    have hsetcongr : ((Set.Ioi (1:ℝ) ∩ Set.Ici (n:ℝ) : Set ℝ))
        =ᵐ[MeasureTheory.volume] ((Set.Ioi (1:ℝ) ∩ Set.Ioi (n:ℝ) : Set ℝ)) :=
      Filter.EventuallyEq.inter (ae_eq_refl _) Ioi_ae_eq_Ici.symm
    rw [setIntegral_congr_set hsetcongr, Set.Ioi_inter_Ioi, max_comm]
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnpos
    rw [max_eq_left hn1, integral_const_mul,
      integral_Ioi_cpow_neg_s_sub_one (by linarith : (0:ℝ) < s.re) (by linarith : (0:ℝ) < (n:ℝ)),
      LSeries.term_of_ne_zero hnpos.ne']
    rw [Complex.cpow_neg]
    push_cast
    ring

/-- Valeur exacte de la norme intégrée sur `Ioi 1` (analogue réel du lemme précédent). -/
theorem integral_norm_vonMangoldtMellinTerm (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1:ℝ), ‖vonMangoldtMellinTerm s n x‖) = Λ n * (max (n:ℝ) 1) ^ (-s.re) / s.re := by
  have hcongr : (∫ x in Set.Ioi (1:ℝ), ‖vonMangoldtMellinTerm s n x‖)
      = ∫ x in Set.Ioi (1:ℝ), (if (n:ℝ) ≤ x then Λ n * x ^ (-s.re - 1) else 0) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact norm_vonMangoldtMellinTerm n s (lt_trans one_pos hx)
  rw [hcongr]
  have heq : (fun x : ℝ => if (n:ℝ) ≤ x then Λ n * x ^ (-s.re - 1) else 0)
      = Set.indicator (Set.Ici (n:ℝ)) (fun x => Λ n * x ^ (-s.re - 1)) := by
    funext x
    by_cases h : (n:ℝ) ≤ x <;> simp [Set.indicator, h, Set.mem_Ici]
  rw [heq, setIntegral_indicator measurableSet_Ici]
  have hsetcongr : ((Set.Ioi (1:ℝ) ∩ Set.Ici (n:ℝ) : Set ℝ))
      =ᵐ[MeasureTheory.volume] ((Set.Ioi (1:ℝ) ∩ Set.Ioi (n:ℝ) : Set ℝ)) :=
    Filter.EventuallyEq.inter (ae_eq_refl _) Ioi_ae_eq_Ici.symm
  rw [setIntegral_congr_set hsetcongr, Set.Ioi_inter_Ioi, max_comm, integral_const_mul,
    integral_Ioi_rpow_neg_sigma_sub_one (by linarith : (0:ℝ) < s.re)
      (lt_of_lt_of_le one_pos (le_max_right _ _))]
  ring

/-- **Sommabilité L1 de la série des termes de von Mangoldt** sur `Ioi 1`. -/
theorem summable_integral_norm_vonMangoldtMellinTerm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ∫ x in Set.Ioi (1:ℝ), ‖vonMangoldtMellinTerm s n x‖) := by
  have heq : (fun n : ℕ => ∫ x in Set.Ioi (1:ℝ), ‖vonMangoldtMellinTerm s n x‖)
      = fun n : ℕ => Λ n * (max (n:ℝ) 1) ^ (-s.re) / s.re :=
    funext (fun n => integral_norm_vonMangoldtMellinTerm n hs)
  rw [heq]
  have hbound : ∀ n : ℕ, 1 ≤ n → Λ n * (max (n:ℝ) 1) ^ (-s.re) / s.re
      = ‖LSeries.term ↗Λ (s.re : ℂ) n‖ / s.re := by
    intro n hn
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    rw [max_eq_left hn1, LSeries.term_of_ne_zero (by omega : n ≠ 0)]
    have hnorm : ‖(Λ n : ℂ) / (n:ℂ) ^ (s.re : ℂ)‖ = Λ n / (n:ℝ) ^ s.re := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      congr 1
      have hnpos : (0:ℝ) < (n:ℝ) := by linarith
      rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hnpos,
        Complex.ofReal_re]
    rw [hnorm, Real.rpow_neg (by linarith : (0:ℝ) ≤ (n:ℝ))]
    field_simp
  have hsum0 : (fun n : ℕ => Λ n * (max (n:ℝ) 1) ^ (-s.re) / s.re) 0
      = ‖LSeries.term ↗Λ (s.re : ℂ) 0‖ / s.re := by
    simp [ArithmeticFunction.map_zero, LSeries.term]
  have hsummable_norm : Summable (fun n : ℕ => ‖LSeries.term ↗Λ (s.re : ℂ) n‖ / s.re) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs)).norm.div_const _
  apply hsummable_norm.congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hsum0.symm
  · exact (hbound n hn).symm

/-- **Terminal 25-A3.** `∫ x in Ioi 1, ψ(x)·x^{-s-1} dx = LSeries Λ s / s` pour `Re s > 1`,
par recollement en couches (`hasSum_integral_of_summable_integral_norm`) et unicité de la
limite `HasSum`. -/
theorem integral_psi_Ioi_one_eq {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1:ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1))
      = LSeries ↗Λ s / s := by
  have hInt : ∀ n : ℕ,
      Integrable (vonMangoldtMellinTerm s n) (MeasureTheory.volume.restrict (Set.Ioi (1:ℝ))) :=
    fun n => vonMangoldtMellinTerm_integrableOn n hs
  have hSummableNorm : Summable (fun n : ℕ =>
      ∫ x, ‖vonMangoldtMellinTerm s n x‖ ∂(MeasureTheory.volume.restrict (Set.Ioi (1:ℝ)))) :=
    summable_integral_norm_vonMangoldtMellinTerm hs
  have hmain := hasSum_integral_of_summable_integral_norm hInt hSummableNorm
  have hcongr : (∫ x in Set.Ioi (1:ℝ), (∑' n : ℕ, vonMangoldtMellinTerm s n x))
      = ∫ x in Set.Ioi (1:ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact (hasSum_vonMangoldtMellinTerm s (le_of_lt (lt_trans one_pos hx))).tsum_eq
  rw [hcongr] at hmain
  have hterm_eq : (fun n : ℕ => ∫ x in Set.Ioi (1:ℝ), vonMangoldtMellinTerm s n x)
      = fun n : ℕ => LSeries.term ↗Λ s n / s :=
    funext (fun n => integral_vonMangoldtMellinTerm n hs)
  rw [hterm_eq] at hmain
  have hLSeries : HasSum (fun n : ℕ => LSeries.term ↗Λ s n / s) (LSeries ↗Λ s / s) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum.div_const s
  exact hmain.unique hLSeries

/-! ## 25-A4. Identité terminale `psiErrorMellin = 1/(s-1) + ζ'/ζ · 1/s` -/

/-- **Terminal 25-A4 (mission M.53).** Combine 25-A2, 25-A3, `integral_Ioi_one_cpow_neg` et
`negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt` pour clore l'identité de Mellin. -/
theorem psiErrorMellin_eq_zeta_logDeriv
    (hsub : Subexponential psiMellinLocalEnergy) {s : ℂ} (hs : 1 < s.re) :
    psiErrorMellin s = 1 / (s - 1) + logDeriv riemannZeta s / s := by
  have h12 : (1:ℝ) / 2 < s.re := by linarith
  have hstep2 := psiErrorMellin_eq_integral_Ioi hsub h12
  have hsplit : ∀ x : ℝ, x ∈ Set.Ioi (1:ℝ) → (psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1)
      = (x : ℂ) ^ (-s) - (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1) := by
    intro x hx1
    have hx0 : x ≠ 0 := by
      have : (0:ℝ) < x := lt_trans one_pos hx1
      linarith
    have hkey : (x:ℂ) ^ (-s) = (x:ℂ) * (x:ℂ) ^ (-s - 1) := by
      have hadd := Complex.cpow_add (1:ℂ) (-s - 1) (Complex.ofReal_ne_zero.mpr hx0)
      rw [Complex.cpow_one] at hadd
      rw [← hadd]
      congr 1
      ring
    unfold psiErrorReal
    rw [hkey]
    push_cast
    ring
  have hxpow_integrableOn : IntegrableOn (fun x : ℝ => (x:ℂ) ^ (-s)) (Set.Ioi (1:ℝ))
      MeasureTheory.volume := by
    have hlt : (-s).re < -1 := by simp; linarith
    exact integrableOn_Ioi_cpow_of_lt hlt one_pos
  have hpsierr_integrableOn := psiErrorMellinIntegrand_integrableOn_Ioi_one hsub h12
  have hpsi_integrableOn : IntegrableOn
      (fun x : ℝ => (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi (1:ℝ))
      MeasureTheory.volume := by
    have hsub_int : IntegrableOn
        (fun x : ℝ => (x:ℂ) ^ (-s) - (psiErrorReal x : ℂ) * (x:ℂ) ^ (-s - 1))
        (Set.Ioi (1:ℝ)) MeasureTheory.volume := hxpow_integrableOn.sub hpsierr_integrableOn
    refine IntegrableOn.congr_fun hsub_int (fun x hx => ?_) measurableSet_Ioi
    rw [hsplit x hx]
    ring
  rw [hstep2, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hsplit,
    MeasureTheory.integral_sub hxpow_integrableOn hpsi_integrableOn,
    integral_Ioi_one_cpow_neg s hs, integral_psi_Ioi_one_eq hs,
    ← negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt hs]
  ring

/-! ## 25-B. Continuation analytique sans quotient : `G'=(sF-1)G` sur `Re(s)>1/2` -/

/-- `zetaPoleFactor` est différentiable en tout point `s ≠ 0` : le seul pôle explicite de sa
formule est le terme `(s-1)/s` ; `completedRiemannZeta₀` et `(Gammaℝ ·)⁻¹` sont entiers
(`differentiable_completedZeta₀`, `differentiable_Gammaℝ_inv`). -/
theorem differentiableAt_zetaPoleFactor {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ zetaPoleFactor s := by
  unfold zetaPoleFactor
  have h₁ : DifferentiableAt ℂ (fun s : ℂ => (s - 1) * completedRiemannZeta₀ s) s :=
    (differentiableAt_id.sub_const 1).mul differentiable_completedZeta₀.differentiableAt
  have h₂ : DifferentiableAt ℂ (fun s : ℂ => (s - 1) / s) s :=
    (differentiableAt_id.sub_const 1).div differentiableAt_id hs
  have h₃ : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) s :=
    differentiable_Gammaℝ_inv.differentiableAt
  exact ((h₁.sub h₂).add (differentiableAt_const 1)).mul h₃

theorem differentiableOn_zetaPoleFactor_right_half_plane :
    DifferentiableOn ℂ zetaPoleFactor {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp only [Set.mem_setOf_eq, Complex.zero_re] at hs
    linarith
  exact (differentiableAt_zetaPoleFactor hsne).differentiableWithinAt

/-- `zetaPoleFactor` est analytique sur le demi-plan `Re(s)>1/2`. -/
theorem analyticOnNhd_zetaPoleFactor_right_half_plane :
    AnalyticOnNhd ℂ zetaPoleFactor {s : ℂ | 1 / 2 < s.re} :=
  differentiableOn_zetaPoleFactor_right_half_plane.analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

/-- Le membre droit `(s·F(s)-1)·G(s)` est analytique sur `Re(s)>1/2` (produit/somme de
`psiErrorMellin`, analytique par M.52, et de `zetaPoleFactor`). -/
theorem analyticOnNhd_mellinPoleRHS (hsub : Subexponential psiMellinLocalEnergy) :
    AnalyticOnNhd ℂ (fun s => (s * psiErrorMellin s - 1) * zetaPoleFactor s)
      {s : ℂ | 1 / 2 < s.re} := by
  have hpsi := psiErrorMellin_analyticOn_right_half_plane hsub
  have hG := analyticOnNhd_zetaPoleFactor_right_half_plane
  intro s hs
  exact ((analyticAt_id.mul (hpsi s hs)).sub analyticAt_const).mul (hG s hs)

/-- `zetaPoleFactor s = (s-1)·ζ(s)` pour `s ∉ {0,1}` (réarrangement de
`riemannZeta_eq_zetaPoleFactor_div`). -/
theorem zetaPoleFactor_eq_sub_one_mul_zeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    zetaPoleFactor s = (s - 1) * riemannZeta s := by
  have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_zetaPoleFactor_div hs0 hs1, mul_div_cancel₀ _ hsub1]

/-- **Identité algébrique 25-B sur `Re(s)>1`.** Combine `psiErrorMellin_eq_zeta_logDeriv`, la
règle du produit pour `zetaPoleFactor = (·-1)·ζ`, et la non-annulation `ζ(s)≠0`. -/
theorem zetaPoleFactor_deriv_eq_mellin_mul_on_gt_one
    (hsub : Subexponential psiMellinLocalEnergy) {s : ℂ} (hs : 1 < s.re) :
    deriv zetaPoleFactor s = (s * psiErrorMellin s - 1) * zetaPoleFactor s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hopen : IsOpen {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
    have heq : {w : ℂ | w ≠ 0 ∧ w ≠ 1} = {(0:ℂ)}ᶜ ∩ {(1:ℂ)}ᶜ := by ext w; simp
    rw [heq]
    exact isOpen_compl_singleton.inter isOpen_compl_singleton
  have hEq : zetaPoleFactor =ᶠ[nhds s] (fun w => (w - 1) * riemannZeta w) := by
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with w hw
    exact zetaPoleFactor_eq_sub_one_mul_zeta hw.1 hw.2
  have hderiv_eq : deriv zetaPoleFactor s = deriv (fun w => (w - 1) * riemannZeta w) s :=
    hEq.deriv_eq
  rw [hderiv_eq]
  have hzeta_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hw1 : HasDerivAt (fun w : ℂ => w - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hderiv_prod : deriv (fun w => (w - 1) * riemannZeta w) s
      = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    have hz : HasDerivAt riemannZeta (deriv riemannZeta s) s := hzeta_diff.hasDerivAt
    exact (hw1.mul hz).deriv
  rw [hderiv_prod, one_mul]
  have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hlogderiv : deriv riemannZeta s = logDeriv riemannZeta s * riemannZeta s := by
    rw [logDeriv_apply]
    field_simp
  rw [hlogderiv, zetaPoleFactor_eq_sub_one_mul_zeta hs0 hs1,
    psiErrorMellin_eq_zeta_logDeriv hsub hs]
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

/-- **Terminal 25-B.** Extension de l'identité précédente à tout le demi-plan `Re(s)>1/2`, par
le théorème d'identité analytique (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) : les
deux membres sont analytiques sur le demi-plan ouvert convexe `Re(s)>1/2`, et coïncident sur le
sous-ensemble ouvert non vide `Re(s)>1`. -/
theorem zetaPoleFactor_deriv_eq_mellin_mul
    (hsub : Subexponential psiMellinLocalEnergy) {s : ℂ} (hs : 1 / 2 < s.re) :
    deriv zetaPoleFactor s = (s * psiErrorMellin s - 1) * zetaPoleFactor s := by
  have hLHS : AnalyticOnNhd ℂ (deriv zetaPoleFactor) {s : ℂ | 1 / 2 < s.re} :=
    analyticOnNhd_zetaPoleFactor_right_half_plane.deriv
  have hRHS := analyticOnNhd_mellinPoleRHS hsub
  have hconn : IsPreconnected {s : ℂ | 1 / 2 < s.re} :=
    (convex_halfSpace_re_gt (1/2)).isPreconnected
  have hz0mem : (2 : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by
    simp only [Set.mem_setOf_eq]; norm_num
  have hopenGt1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz0memGt1 : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by
    simp only [Set.mem_setOf_eq]; norm_num
  have heq_nbhd : deriv zetaPoleFactor
      =ᶠ[nhds (2:ℂ)] (fun s => (s * psiErrorMellin s - 1) * zetaPoleFactor s) := by
    filter_upwards [hopenGt1.mem_nhds hz0memGt1] with w hw
    exact zetaPoleFactor_deriv_eq_mellin_mul_on_gt_one hsub hw
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hLHS hRHS hconn hz0mem heq_nbhd hs

/-- **Identité-cœur sans division.** Conséquence purement algébrique de
`zetaPoleFactor_deriv_eq_mellin_mul` et de la règle du produit pour `G=(·-1)ζ`, valable pour
tout `s` avec `Re s > 1/2` et `s ≠ 1` — sans jamais diviser par `ζ(s)`. Brique de 25-C. -/
theorem riemannZeta_add_sub_one_mul_deriv_eq
    (hsub : Subexponential psiMellinLocalEnergy) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s + (s - 1) * deriv riemannZeta s
      = (s * psiErrorMellin s - 1) * ((s - 1) * riemannZeta s) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp only [Complex.zero_re] at hs
    linarith
  have hG_eq : zetaPoleFactor s = (s - 1) * riemannZeta s :=
    zetaPoleFactor_eq_sub_one_mul_zeta hs0 hs1
  have hderiv := zetaPoleFactor_deriv_eq_mellin_mul hsub hs
  have hzeta_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hopen : IsOpen {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
    have heq : {w : ℂ | w ≠ 0 ∧ w ≠ 1} = {(0:ℂ)}ᶜ ∩ {(1:ℂ)}ᶜ := by ext w; simp
    rw [heq]
    exact isOpen_compl_singleton.inter isOpen_compl_singleton
  have hEq2 : zetaPoleFactor =ᶠ[nhds s] (fun w => (w - 1) * riemannZeta w) := by
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with w hw
    exact zetaPoleFactor_eq_sub_one_mul_zeta hw.1 hw.2
  have hderiv_eq2 : deriv zetaPoleFactor s = deriv (fun w => (w - 1) * riemannZeta w) s :=
    hEq2.deriv_eq
  have hw1 : HasDerivAt (fun w : ℂ => w - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hz : HasDerivAt riemannZeta (deriv riemannZeta s) s := hzeta_diff.hasDerivAt
  have hderiv_prod : deriv (fun w => (w - 1) * riemannZeta w) s
      = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := (hw1.mul hz).deriv
  rw [hderiv_eq2, hderiv_prod, one_mul, hG_eq] at hderiv
  exact hderiv

/-! ## 25-C. Contradiction multiplicité-sûre à tout zéro `Re(ρ)>1/2` -/

/-- **Terminal 25-C (mission M.53).** Aucun zéro non trivial de ζ ne peut avoir `Re(ρ) > 1/2`
sous `Subexponential psiMellinLocalEnergy`. Aucune hypothèse de simplicité : la contradiction
utilise l'ordre analytique général (`tendsto_mul_logDeriv_riemannZeta_zero`,
`zetaZeroMultiplicity_pos`) contre la limite nulle donnée par l'identité-cœur 25-B/25-C. -/
theorem psi_mellin_subexponential_excludes_right_nontrivial_zeros
    (hsub : Subexponential psiMellinLocalEnergy) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re ≤ 1 / 2 := by
  intro ρ hzero
  by_contra hcon
  push_neg at hcon
  obtain ⟨hρ0, _, hρ1⟩ := hzero
  have hUopen : IsOpen ({s : ℂ | 1 / 2 < s.re} \ {(1:ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hρU : ρ ∈ ({s : ℂ | 1 / 2 < s.re} \ {(1:ℂ)}) := ⟨hcon, by simp [hρ1]⟩
  have hnotzero_locally : ¬ (∀ᶠ z in nhds ρ, riemannZeta z = 0) := fun h =>
    riemannZeta_analyticOrderAt_ne_top hρ0 (analyticOrderAt_eq_top.mpr h)
  have heventually_ne : ∀ᶠ w in nhdsWithin ρ {ρ}ᶜ, riemannZeta w ≠ 0 := by
    rcases (analyticAt_riemannZeta_of_zero hρ0).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h hnotzero_locally
    · exact h
  -- (a) sur un voisinage épointé de ρ, identité explicite pour `(w-ρ)·logDeriv ζ(w)`
  have hU_ev : ∀ᶠ w in nhds ρ, w ∈ ({s : ℂ | 1 / 2 < s.re} \ {(1:ℂ)}) := hUopen.mem_nhds hρU
  have heq_nbhd : ∀ᶠ w in nhdsWithin ρ {ρ}ᶜ, (w - ρ) * logDeriv riemannZeta w
      = (w - ρ) * ((w * psiErrorMellin w - 1) * (w - 1) - 1) / (w - 1) := by
    filter_upwards [heventually_ne, hU_ev.filter_mono nhdsWithin_le_nhds] with w hζne hwU
    obtain ⟨hwRe, hw1mem⟩ := hwU
    have hw1 : w ≠ 1 := by simpa using hw1mem
    have hcore := riemannZeta_add_sub_one_mul_deriv_eq hsub hwRe hw1
    have hw1ne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have hstep1 : (w - 1) * deriv riemannZeta w
        = riemannZeta w * ((w * psiErrorMellin w - 1) * (w - 1) - 1) := by
      linear_combination hcore
    have hderiv_eq : deriv riemannZeta w
        = riemannZeta w * ((w * psiErrorMellin w - 1) * (w - 1) - 1) / (w - 1) := by
      rw [eq_div_iff hw1ne]
      linear_combination hstep1
    rw [logDeriv_apply, hderiv_eq]
    field_simp
  -- (b) le membre droit tend vers 0 (facteur `(w-ρ)→0` fois une fonction continue en ρ)
  have hcontBracket : ContinuousAt (fun w : ℂ => (w * psiErrorMellin w - 1) * (w - 1) - 1) ρ := by
    have hFcont : ContinuousAt psiErrorMellin ρ :=
      (psiErrorMellin_analyticOn_right_half_plane hsub ρ hcon).continuousAt
    exact (((continuousAt_id.mul hFcont).sub continuousAt_const).mul
      (continuousAt_id.sub continuousAt_const)).sub continuousAt_const
  have hdenom_ne : (ρ - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hρ1
  have hcontDenom : ContinuousAt (fun w : ℂ => (w : ℂ) - 1) ρ :=
    continuousAt_id.sub continuousAt_const
  have hRHS_tendsto : Tendsto
      (fun w : ℂ => (w - ρ) * ((w * psiErrorMellin w - 1) * (w - 1) - 1) / (w - 1))
      (nhds ρ) (nhds 0) := by
    have hfactor : ContinuousAt (fun w : ℂ => w - ρ) ρ := continuousAt_id.sub continuousAt_const
    have hWhole : ContinuousAt
        (fun w : ℂ => (w - ρ) * ((w * psiErrorMellin w - 1) * (w - 1) - 1) / (w - 1)) ρ :=
      (hfactor.mul hcontBracket).div hcontDenom hdenom_ne
    have hval : (fun w : ℂ => (w - ρ) * ((w * psiErrorMellin w - 1) * (w - 1) - 1) / (w - 1)) ρ
        = 0 := by simp
    rw [← hval]
    exact hWhole.tendsto
  have heq_nbhd' : ∀ᶠ w in nhdsWithin ρ {ρ}ᶜ,
      (w - ρ) * ((w * psiErrorMellin w - 1) * (w - 1) - 1) / (w - 1)
        = (w - ρ) * logDeriv riemannZeta w :=
    heq_nbhd.mono (fun w h => h.symm)
  have hlim0 : Tendsto (fun w => (w - ρ) * logDeriv riemannZeta w)
      (nhdsWithin ρ {ρ}ᶜ) (nhds 0) := by
    have hRHS_tendsto' : Tendsto
        (fun w : ℂ => (w - ρ) * ((w * psiErrorMellin w - 1) * (w - 1) - 1) / (w - 1))
        (nhdsWithin ρ {ρ}ᶜ) (nhds 0) := hRHS_tendsto.mono_left nhdsWithin_le_nhds
    exact hRHS_tendsto'.congr' heq_nbhd'
  -- (c) mais la brique multiplicité-sûre donne une limite égale à la multiplicité, `≠ 0`
  have hlimMult : Tendsto (fun w => (w - ρ) * logDeriv riemannZeta w)
      (nhdsWithin ρ {ρ}ᶜ) (nhds (zetaZeroMultiplicity ρ : ℂ)) :=
    tendsto_mul_logDeriv_riemannZeta_zero hρ0
  have huniq : (0:ℂ) = (zetaZeroMultiplicity ρ : ℂ) := tendsto_nhds_unique hlim0 hlimMult
  have hmul_pos := zetaZeroMultiplicity_pos hρ0
  have hne : (zetaZeroMultiplicity ρ : ℂ) ≠ 0 := by exact_mod_cast hmul_pos.ne'
  exact hne huniq.symm

/-- **Terminal θ (mission M.53, Tour 25 clôturé).** Compose `theta_energy_subexponential_implies_psi_energy_subexponential`
(M.50) avec `psi_mellin_subexponential_excludes_right_nontrivial_zeros` : sous
`Subexponential thetaMellinLocalEnergy`, aucun zéro non trivial de ζ n'a `Re > 1/2`. -/
theorem theta_mellin_subexponential_excludes_right_nontrivial_zeros
    (hsub : Subexponential thetaMellinLocalEnergy) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re ≤ 1 / 2 :=
  psi_mellin_subexponential_excludes_right_nontrivial_zeros
    (theta_energy_subexponential_implies_psi_energy_subexponential hsub)

end RhGap

#print axioms RhGap.psiErrorMellin_eq_zeta_logDeriv
#print axioms RhGap.zetaPoleFactor_deriv_eq_mellin_mul
#print axioms RhGap.riemannZeta_add_sub_one_mul_deriv_eq
#print axioms RhGap.psi_mellin_subexponential_excludes_right_nontrivial_zeros
#print axioms RhGap.theta_mellin_subexponential_excludes_right_nontrivial_zeros
