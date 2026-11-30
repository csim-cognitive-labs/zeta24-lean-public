/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DWResidueThresholdBridge
import RhGapCriterion.Round26DZChebyshevFamilyClosure
import RhGapCriterion.Round26ECTerminalSocketClassification

/-!
# Tour 10DM / Round 26-EG — le pont Chebyshev / Mellin

Mission unique : prouver `ChebyshevExponentGivesLogDerivBound θ` pour `1/2 < θ`.
Aucune autre route, aucun budget, aucun nouveau prédicat terminal.

Ce fichier construit la chaîne dans l'ordre de la mission. Chaque étape réutilise les
objets existants (`chebyshevError`, `mellinChebyshevError`, `chebyshevError_mellin_majorant`,
`negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt`, `zetaPoleFactor`).
-/

open MeasureTheory Set Filter Asymptotics Finset ArithmeticFunction LSeries.notation
open scoped Topology ArithmeticFunction

noncomputable section

namespace RhGap

/-! ## §1 — ÉTAPE 1A : convergence absolue de `mellinChebyshevError` sur `Re s > θ` -/

/-- L'intégrande de Mellin de l'erreur est mesurable sur `Ioi 1`. -/
theorem mellinErrorIntegrand_aestronglyMeasurable (s : ℂ) :
    AEStronglyMeasurable
      (fun x : ℝ => ((chebyshevError x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      (volume.restrict (Ioi (1 : ℝ))) := by
  refine AEStronglyMeasurable.mul ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    exact Complex.measurable_ofReal.comp
      ((Chebyshev.psi_mono.measurable).sub measurable_id)
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (lt_trans zero_lt_one ht).ne')).continuousWithinAt

/-- **ÉTAPE 1A — convergence absolue.**

Sous un exposant de Chebyshev `θ`, l'intégrande de Mellin de l'erreur est absolument
intégrable sur `[1,∞)` dès que `θ < Re s`. La domination est exactement le majorant déjà
compilé `chebyshevError_mellin_majorant`, et `x ^ (θ - Re s - 1)` est intégrable puisque
`θ - Re s - 1 < -1`. -/
theorem integrableOn_mellinErrorIntegrand
    {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn
      (fun x : ℝ => ((chebyshevError x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := hE
  have hdom : IntegrableOn (fun x : ℝ => C * x ^ (θ - s.re - 1)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  refine Integrable.mono' hdom (mellinErrorIntegrand_aestronglyMeasurable s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact chebyshevError_mellin_majorant hC s (le_of_lt hx)

/-! ## §2 — ÉTAPE 2 : l'identité de Mellin sur `Re s > 1` -/

/-- La somme partielle `∑_{k ∈ Icc 1 ⌊t⌋} Λ k` est exactement `ψ t`. -/
theorem sum_Icc_one_vonMangoldt_eq_psi (t : ℝ) :
    ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (Λ k : ℂ) = ((Chebyshev.psi t : ℝ) : ℂ) := by
  have hset : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Nat.zero_le, true_and]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Icc 1 ⌊t⌋₊ := by simp
  rw [Chebyshev.psi_eq_sum_Icc, hset, Finset.sum_insert hnot]
  push_cast
  simp

/-- Les sommes partielles de von Mangoldt sont `O(n)` — c'est la borne de Chebyshev
`Chebyshev.psi_le_const_mul_self` de Mathlib. -/
theorem isBigO_sum_Icc_vonMangoldt :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (Λ k : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
  filter_upwards [eventually_ge_atTop 0] with n _
  have hpsi : ∑ k ∈ Finset.Icc 1 n, (Λ k : ℝ) = Chebyshev.psi n := by
    have := sum_Icc_one_vonMangoldt_eq_psi (n : ℝ)
    rw [Nat.floor_natCast] at this
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [hpsi, Real.rpow_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _),
    abs_of_nonneg hn0]
  exact Chebyshev.psi_le_const_mul_self hn0

/-- Représentation intégrale de la série de Dirichlet de von Mangoldt, sur `Re s > 1`.
C'est `Mathlib.LSeries_eq_mul_integral_of_nonneg` instancié en `Λ`, avec `r = 1`. -/
theorem LSeries_vonMangoldt_eq_mul_integral {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗Λ s
      = s * ∫ t in Ioi (1 : ℝ), ((Chebyshev.psi t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have h := LSeries_eq_mul_integral_of_nonneg (fun n : ℕ => (Λ n : ℝ)) zero_le_one hs
    isBigO_sum_Icc_vonMangoldt (fun n => ArithmeticFunction.vonMangoldt_nonneg)
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  rw [sum_Icc_one_vonMangoldt_eq_psi t]

/-- Découpage `ψ(t) = t + E(t)` sous l'intégrale, avec les deux morceaux intégrables. -/
theorem integral_psi_split {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ}
    (hs : 1 < s.re) (hθs : θ < s.re) :
    (∫ t in Ioi (1 : ℝ), ((Chebyshev.psi t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      = (1 : ℂ) / (s - 1) + mellinChebyshevError s := by
  have hEint := integrableOn_mellinErrorIntegrand hE hθs
  have hmain : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := by
    refine integrableOn_Ioi_cpow_of_lt ?_ zero_lt_one
    simp only [Complex.neg_re]
    linarith
  have hsplit : ∀ t ∈ Ioi (1 : ℝ),
      ((Chebyshev.psi t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
        = (t : ℂ) ^ (-s) + ((chebyshevError t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hpow : (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_sub _ _ htc, Complex.cpow_one]
      field_simp
    have hpsi : ((Chebyshev.psi t : ℝ) : ℂ) = (t : ℂ) + ((chebyshevError t : ℝ) : ℂ) := by
      unfold chebyshevError
      push_cast
      ring
    rw [hpsi, show (-(s + 1) : ℂ) = -s - 1 by ring, add_mul, hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_add hmain hEint, integral_Ioi_cpow_of_lt (by simpa using by linarith : (-s).re < -1)
      zero_lt_one]
  congr 1
  · rw [show (-s + 1 : ℂ) = -(s - 1) by ring, Complex.ofReal_one, Complex.one_cpow]
    field_simp

/-! ## §3 — ÉTAPE 1B : analyticité de `mellinChebyshevError` sur `Re s > θ` -/

/-- L'erreur de Chebyshev prolongée par `0` sous `1` : c'est exactement la fonction dont
`mellinChebyshevError` est la transformée de Mellin. -/
def chebyshevErrorTail (x : ℝ) : ℂ :=
  if 1 ≤ x then ((chebyshevError x : ℝ) : ℂ) else 0

theorem measurable_chebyshevErrorTail : Measurable chebyshevErrorTail := by
  unfold chebyshevErrorTail
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact Complex.measurable_ofReal.comp ((Chebyshev.psi_mono.measurable).sub measurable_id)

/-- `mellinChebyshevError s` est la transformée de Mellin de la queue, évaluée en `-s`. -/
theorem mellinChebyshevError_eq_mellin (s : ℂ) :
    mellinChebyshevError s = mellin chebyshevErrorTail (-s) := by
  unfold mellinChebyshevError mellin
  have hne : ∀ᵐ x : ℝ, x ≠ 1 := by
    rw [ae_iff]
    simp
  have key : (fun x : ℝ => ((x : ℂ) ^ ((-s) - 1)) • chebyshevErrorTail x)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioi (1 : ℝ)).indicator
        (fun y : ℝ => ((chebyshevError y : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1)) := by
    filter_upwards [ae_restrict_of_ae hne] with x hx
    by_cases h : 1 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), chebyshevErrorTail,
        if_pos (le_of_lt h), smul_eq_mul, mul_comm]
    · have hx1 : ¬ (1 : ℝ) ≤ x := by
        rcases lt_or_eq_of_le (not_lt.mp h) with h' | h'
        · exact not_le.mpr h'
        · exact absurd h' hx
      rw [Set.indicator_of_notMem (by simpa using h), chebyshevErrorTail, if_neg hx1,
        smul_zero]
  rw [eq_comm, integral_congr_ae key, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi]
  norm_num

/-- La queue est localement intégrable sur `Ioi 0` : `ψ` est monotone, `id` continue. -/
theorem locallyIntegrableOn_chebyshevErrorTail :
    LocallyIntegrableOn chebyshevErrorTail (Ioi (0 : ℝ)) := by
  have hpsi : LocallyIntegrable (fun x : ℝ => Chebyshev.psi x) :=
    Chebyshev.psi_mono.locallyIntegrable
  have hid : LocallyIntegrable (fun x : ℝ => x) := continuous_id.locallyIntegrable
  have hreal : LocallyIntegrable (fun x : ℝ => chebyshevError x) := hpsi.sub hid
  have hCx : LocallyIntegrable (fun x : ℝ => ((chebyshevError x : ℝ) : ℂ)) := by
    intro x
    obtain ⟨u, hu, hint⟩ := hreal x
    exact ⟨u, hu, hint.ofReal⟩
  have heq : chebyshevErrorTail
      = (Ici (1 : ℝ)).indicator (fun x : ℝ => ((chebyshevError x : ℝ) : ℂ)) := by
    funext x
    unfold chebyshevErrorTail
    by_cases h : (1 : ℝ) ≤ x <;> simp [Set.indicator, h]
  rw [heq]
  exact (hCx.indicator measurableSet_Ici).locallyIntegrableOn _

/-- **ÉTAPE 1B — analyticité.** Sous un exposant de Chebyshev `θ`, la transformée de Mellin
de l'erreur est différentiable en tout point du demi-plan `Re s > θ`. -/
theorem differentiableAt_mellinChebyshevError
    {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ mellinChebyshevError s := by
  obtain ⟨C, hC⟩ := hE
  have htop : chebyshevErrorTail =O[atTop] fun t : ℝ => t ^ (-(-θ)) := by
    refine Asymptotics.IsBigO.of_bound |C| ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    rw [chebyshevErrorTail, if_pos hx, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, neg_neg, abs_of_pos (Real.rpow_pos_of_pos hxpos θ)]
    exact le_trans (hC x hx)
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hxpos.le θ))
  have hbot : chebyshevErrorTail =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-(-s.re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx
    rw [chebyshevErrorTail, if_neg (not_le.mpr hx)]
    simp
  have hmain : DifferentiableAt ℂ (mellin chebyshevErrorTail) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow locallyIntegrableOn_chebyshevErrorTail
      htop ?_ hbot ?_ <;> simp only [Complex.neg_re] <;> linarith
  have hcomp : DifferentiableAt ℂ (fun z : ℂ => mellin chebyshevErrorTail (-z)) s :=
    hmain.comp s differentiable_neg.differentiableAt
  exact hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => mellinChebyshevError_eq_mellin z)

/-- **ÉTAPE 2 — l'identité de Mellin, sur `Re s > 1`.**

```text
-ζ'/ζ(s) = LSeries Λ s = s·∫₁^∞ ψ(x)x^(-s-1) dx = s/(s-1) + s·M_E(s).
```

Aucune hypothèse nouvelle : le premier maillon est
`negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt` (produit eulérien), le deuxième est
`Mathlib.LSeries_eq_mul_integral_of_nonneg` (sommation d'Abel), le troisième le découpage
`ψ = id + E`. -/
theorem negLogDeriv_eq_pole_add_mellinError
    {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ} (hs : 1 < s.re) (hθs : θ < s.re) :
    -logDeriv riemannZeta s = s / (s - 1) + s * mellinChebyshevError s := by
  rw [negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt hs,
    LSeries_vonMangoldt_eq_mul_integral hs, integral_psi_split hE hs hθs]
  ring

/-- **P1 est prouvée sous un exposant de Chebyshev quelconque `θ < 1`.**

`Round26DW.P1_MellinIdentity` quitte donc la liste des prémisses ouvertes dès qu'un
exposant existe. -/
theorem p1_mellinIdentity_of_chebyshevExponent
    {θ : ℝ} (hθ1 : θ < 1) (hE : ChebyshevErrorExponent θ) : P1_MellinIdentity :=
  fun _ hs => negLogDeriv_eq_pole_add_mellinError hE hs (lt_trans hθ1 hs)


/-! ## §4 — ÉTAPE 3 : l'EDO régularisée sur `Re s > 1` -/

theorem re_pos_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s ≠ 0 := by
  intro h; rw [h] at hs; simp at hs; linarith

theorem ne_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s ≠ 1 := by
  intro h; rw [h] at hs; simp at hs

/-- `zetaPoleFactor w = (w-1)·ζ(w)` hors de `{0,1}`. -/
theorem zetaPoleFactor_eq_mul {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    zetaPoleFactor w = (w - 1) * riemannZeta w := by
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  rw [riemannZeta_eq_zetaPoleFactor_div hw0 hw1]
  field_simp

/-- `zetaPoleFactor` est analytique partout sauf en `0`. -/
theorem analyticAt_zetaPoleFactor {s : ℂ} (hs : s ≠ 0) : AnalyticAt ℂ zetaPoleFactor s := by
  unfold zetaPoleFactor
  have h₁ : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) * completedRiemannZeta₀ w) s :=
    (analyticAt_id.sub analyticAt_const).mul (differentiable_completedZeta₀.analyticAt s)
  have h₂ : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) / w) s :=
    AnalyticAt.div (analyticAt_id.sub analyticAt_const) analyticAt_id hs
  have h₃ : AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gammaℝ w)⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv.analyticAt s
  exact ((h₁.sub h₂).add analyticAt_const).mul h₃

theorem zetaPoleFactor_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : zetaPoleFactor s ≠ 0 := by
  rw [zetaPoleFactor_eq_mul (re_pos_of_one_lt_re hs) (ne_one_of_one_lt_re hs)]
  exact mul_ne_zero (sub_ne_zero.mpr (ne_one_of_one_lt_re hs))
    (riemannZeta_ne_zero_of_one_lt_re hs)

/-- La dérivée logarithmique de `G` vaut `-1 - s·M_E(s)` sur `Re s > 1`. -/
theorem logDeriv_zetaPoleFactor_eq {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ}
    (hs : 1 < s.re) (hθs : θ < s.re) :
    logDeriv zetaPoleFactor s = -(1 + s * mellinChebyshevError s) := by
  have hs0 := re_pos_of_one_lt_re hs
  have hs1 := ne_one_of_one_lt_re hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have heq : zetaPoleFactor =ᶠ[𝓝 s] fun w : ℂ ↦ (w - 1) * riemannZeta w := by
    filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hs0,
      (isOpen_ne (x := (1 : ℂ))).mem_nhds hs1] with w hw0 hw1
    exact zetaPoleFactor_eq_mul hw0 hw1
  have hcongr : logDeriv zetaPoleFactor s = logDeriv (fun w : ℂ ↦ (w - 1) * riemannZeta w) s := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.self_of_nhds]
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) s :=
    (differentiable_id.sub_const 1).differentiableAt
  have hd2 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hmul := logDeriv_mul (f := fun w : ℂ ↦ w - 1) (g := riemannZeta) s hsub hz hd1 hd2
  have hzeta : logDeriv riemannZeta s = -(s / (s - 1) + s * mellinChebyshevError s) := by
    have := negLogDeriv_eq_pole_add_mellinError hE hs hθs
    linear_combination -this
  rw [hcongr, hmul, logDeriv_sub_const, hzeta]
  field_simp
  ring

/-- **ÉTAPE 3 — l'EDO régularisée.** Elle ne divise ni par `ζ` ni par `G`. -/
theorem deriv_zetaPoleFactor_eq_of_mellin {θ : ℝ} (hE : ChebyshevErrorExponent θ) {s : ℂ}
    (hs : 1 < s.re) (hθs : θ < s.re) :
    deriv zetaPoleFactor s = -(1 + s * mellinChebyshevError s) * zetaPoleFactor s := by
  have hG := zetaPoleFactor_ne_zero_of_one_lt_re hs
  have h := logDeriv_zetaPoleFactor_eq hE hs hθs
  rw [logDeriv_apply, div_eq_iff hG] at h
  rw [h]

/-! ## §5 — ÉTAPE 4 : prolongement de l'EDO à `Re s > θ`, sans division -/

/-- Le demi-plan ouvert `Re s > θ` est ouvert. -/
theorem isOpen_rightHalfPlane (θ : ℝ) : IsOpen {s : ℂ | θ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Il est convexe, donc préconnexe. -/
theorem isPreconnected_rightHalfPlane (θ : ℝ) : IsPreconnected {s : ℂ | θ < s.re} :=
  (convex_halfSpace_re_gt θ).isPreconnected

/-- **ÉTAPE 4 — l'EDO se prolonge à tout le demi-plan `Re s > θ`.**

Les deux membres sont analytiques sur `{Re s > θ}` (avec `1/2 < θ`, donc `0 ∉` ce
demi-plan), ils coïncident sur `{Re s > 1}` par l'ÉTAPE 3, et le demi-plan est convexe donc
préconnexe. Le théorème d'identité conclut. Aucune division n'intervient : l'identité reste
valide en un point où l'on supposerait un zéro. -/
theorem deriv_zetaPoleFactor_eq_continued {θ : ℝ} (hθ : 1 / 2 < θ) (hθ1 : θ < 1)
    (hE : ChebyshevErrorExponent θ) {s : ℂ} (hs : θ < s.re) :
    deriv zetaPoleFactor s = -(1 + s * mellinChebyshevError s) * zetaPoleFactor s := by
  set U : Set ℂ := {w : ℂ | θ < w.re} with hU
  have hUopen : IsOpen U := isOpen_rightHalfPlane θ
  have hne0 : ∀ w ∈ U, w ≠ 0 := by
    intro w hw h
    rw [h] at hw
    simp only [hU, Set.mem_setOf_eq, Complex.zero_re] at hw
    linarith
  have hGana : AnalyticOnNhd ℂ zetaPoleFactor U := fun w hw => analyticAt_zetaPoleFactor (hne0 w hw)
  have hMana : AnalyticOnNhd ℂ mellinChebyshevError U :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (differentiableAt_mellinChebyshevError hE hw).differentiableWithinAt) hUopen
  have hf : AnalyticOnNhd ℂ (deriv zetaPoleFactor) U := fun w hw => (hGana w hw).deriv
  have hg : AnalyticOnNhd ℂ
      (fun w : ℂ => -(1 + w * mellinChebyshevError w) * zetaPoleFactor w) U := by
    intro w hw
    exact (((analyticAt_const.add (analyticAt_id.mul (hMana w hw))).neg).mul (hGana w hw))
  have h2U : (2 : ℂ) ∈ U := by
    simp only [hU, Set.mem_setOf_eq, Complex.re_ofNat]
    linarith
  have hlocal : deriv zetaPoleFactor
      =ᶠ[𝓝 (2 : ℂ)] fun w : ℂ => -(1 + w * mellinChebyshevError w) * zetaPoleFactor w := by
    filter_upwards [(isOpen_rightHalfPlane 1).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by simp)] with w hw
    exact deriv_zetaPoleFactor_eq_of_mellin hE hw (lt_trans hθ1 hw)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (isPreconnected_rightHalfPlane θ) h2U hlocal hs

/-! ## §6 — ÉTAPE 5 : exclusion du zéro de `G` par multiplicité -/

/-- **ÉTAPE 5.** Sur `Re s > θ`, `zetaPoleFactor` ne s'annule pas.

Si `G ρ = 0` d'ordre `m ≥ 1`, alors `(w-ρ)·logDeriv G w → m`. Mais l'EDO prolongée donne
`logDeriv G w = -(1 + w·M_E(w))` là où `G w ≠ 0`, quantité bornée près de `ρ`, donc la
même limite vaut `0`. D'où `m = 0`, contradiction. -/
theorem zetaPoleFactor_ne_zero_of_lt_re {θ : ℝ} (hθ : 1 / 2 < θ) (hθ1 : θ < 1)
    (hE : ChebyshevErrorExponent θ) {ρ : ℂ} (hρ : θ < ρ.re) : zetaPoleFactor ρ ≠ 0 := by
  intro hG0
  have hUopen : IsOpen {w : ℂ | θ < w.re} := isOpen_rightHalfPlane θ
  have hne0 : ρ ≠ 0 := by intro h; rw [h] at hρ; simp at hρ; linarith
  have hana : AnalyticAt ℂ zetaPoleFactor ρ := analyticAt_zetaPoleFactor hne0
  -- l'ordre est fini : G n'est pas identiquement nul près de ρ
  have hnottop : analyticOrderAt zetaPoleFactor ρ ≠ ⊤ := by
    intro htop
    have hzero : ∀ᶠ w in 𝓝 ρ, zetaPoleFactor w = 0 := analyticOrderAt_eq_top.mp htop
    -- alors G est nulle sur tout le demi-plan connexe, ce qui contredit G(2) ≠ 0
    have hGana : AnalyticOnNhd ℂ zetaPoleFactor {w : ℂ | θ < w.re} := fun w hw =>
      analyticAt_zetaPoleFactor (by
        intro h; rw [h] at hw; simp only [Set.mem_setOf_eq, Complex.zero_re] at hw; linarith)
    have h2U : (2 : ℂ) ∈ {w : ℂ | θ < w.re} := by
      simp only [Set.mem_setOf_eq, Complex.re_ofNat]; linarith
    have hEq : Set.EqOn zetaPoleFactor (fun _ => 0) {w : ℂ | θ < w.re} :=
      hGana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (isPreconnected_rightHalfPlane θ) hρ hzero
    have : zetaPoleFactor 2 = 0 := hEq h2U
    exact zetaPoleFactor_ne_zero_of_one_lt_re (by norm_num) this
  -- la limite par la multiplicité
  have hlim1 := tendsto_mul_logDeriv_analyticOrder hana hnottop
  -- la limite par l'EDO : logDeriv G w = -(1 + w M_E w) là où G w ≠ 0
  have hlim2 : Tendsto (fun w => (w - ρ) * logDeriv zetaPoleFactor w) (𝓝[≠] ρ) (𝓝 0) := by
    have hMcont : ContinuousAt (fun w : ℂ => -(1 + w * mellinChebyshevError w)) ρ := by
      have := (differentiableAt_mellinChebyshevError hE hρ).continuousAt
      fun_prop
    have hbound : ∀ᶠ w in 𝓝[≠] ρ,
        (w - ρ) * logDeriv zetaPoleFactor w
          = (w - ρ) * -(1 + w * mellinChebyshevError w) := by
      have hGne : ∀ᶠ w in 𝓝 ρ, w ≠ ρ → zetaPoleFactor w ≠ 0 := by
        obtain ⟨g, hg, hgx, hfg⟩ := (hana.analyticOrderAt_ne_top).mp hnottop
        have hg_ne : ∀ᶠ w in 𝓝 ρ, g w ≠ 0 := hg.continuousAt.eventually_ne hgx
        filter_upwards [hg_ne, hfg.eventually_nhds] with w hgw hfgw hwne
        rw [hfgw.self_of_nhds]
        exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hwne)) hgw
      filter_upwards [nhdsWithin_le_nhds hGne,
        nhdsWithin_le_nhds (hUopen.mem_nhds hρ), self_mem_nhdsWithin] with w hGw hwU hwne
      have hGw' : zetaPoleFactor w ≠ 0 := hGw hwne
      congr 1
      rw [logDeriv_apply, deriv_zetaPoleFactor_eq_continued hθ hθ1 hE hwU,
        mul_div_assoc, div_self hGw', mul_one]
    refine Tendsto.congr' (hbound.mono fun w hw => hw.symm) ?_
    have h0 : Tendsto (fun w : ℂ => w - ρ) (𝓝[≠] ρ) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ => w - ρ) := continuous_id.sub continuous_const
      have h := hc.tendsto ρ
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa using h0.mul (hMcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hm : (analyticOrderNatAt zetaPoleFactor ρ : ℂ) = 0 :=
    tendsto_nhds_unique hlim1 hlim2
  have hmnat : analyticOrderNatAt zetaPoleFactor ρ = 0 := by exact_mod_cast hm
  have hord_ne : analyticOrderAt zetaPoleFactor ρ ≠ 0 := hana.analyticOrderAt_ne_zero.mpr hG0
  rw [analyticOrderNatAt, ENat.toNat_eq_zero] at hmnat
  rcases hmnat with h | h
  · exact hord_ne h
  · exact hnottop h

/-! ## §7 — ÉTAPE 6 : `LogDerivBoundedNear`, puis le pont -/

/-- Une fonction continue en un point y est localement bornée. -/
theorem exists_bound_of_continuousAt {g : ℂ → ℂ} {ρ : ℂ} (hg : ContinuousAt g ρ) :
    ∃ C r : ℝ, 0 < r ∧ ∀ w : ℂ, ‖w - ρ‖ < r → ‖g w‖ ≤ C := by
  obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.mp (hg (Metric.ball_mem_nhds (g ρ) one_pos))
  refine ⟨‖g ρ‖ + 1, t, ht, fun w hw => ?_⟩
  have hmem : w ∈ Metric.ball ρ t := by simpa [Complex.dist_eq] using hw
  have hd : ‖g w - g ρ‖ < 1 := by
    simpa [Complex.dist_eq] using Metric.mem_ball.mp (hsub hmem)
  calc ‖g w‖ = ‖g ρ + (g w - g ρ)‖ := by rw [add_sub_cancel]
    _ ≤ ‖g ρ‖ + ‖g w - g ρ‖ := norm_add_le _ _
    _ ≤ ‖g ρ‖ + 1 := by linarith [hd.le]

/-- `ζ` est analytique hors de `1`. -/
theorem analyticAt_riemannZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  DifferentiableOn.analyticOnNhd
    (fun _ hw => (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne s hs

/-- Cas facile : à droite de `1`, `−ζ'/ζ` est analytique donc localement bornée. -/
theorem logDerivBoundedNear_of_one_lt_re {ρ : ℂ} (hρ : 1 < ρ.re) : LogDerivBoundedNear ρ := by
  have hne1 : ρ ≠ 1 := ne_one_of_one_lt_re hρ
  have hana : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta_of_ne_one hne1
  have hz : riemannZeta ρ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hρ
  have hcont : ContinuousAt (fun w : ℂ => -logDeriv riemannZeta w) ρ := by
    have h1 : ContinuousAt (deriv riemannZeta) ρ := hana.deriv.continuousAt
    have h2 : ContinuousAt riemannZeta ρ := hana.continuousAt
    exact (h1.div h2 hz).neg
  obtain ⟨C, r, hr, hb⟩ := exists_bound_of_continuousAt hcont
  exact ⟨C, r, hr, fun w _ hw => hb w hw⟩

/-- **ÉTAPE 6 — le pont, pour `1/2 < θ < 1`.** -/
theorem chebyshevExponentGivesLogDerivBound_of_lt_one
    {θ : ℝ} (hθ : 1 / 2 < θ) (hθ1 : θ < 1) : ChebyshevExponentGivesLogDerivBound θ := by
  intro hE ρ hρ h1
  have hUopen : IsOpen {w : ℂ | θ < w.re} := isOpen_rightHalfPlane θ
  -- borne de continuité pour le membre analytique
  have hcont : ContinuousAt (fun w : ℂ => -(1 + w * mellinChebyshevError w)) ρ := by
    have hM : ContinuousAt mellinChebyshevError ρ :=
      (differentiableAt_mellinChebyshevError hE hρ).continuousAt
    fun_prop
  obtain ⟨C₀, r₀, hr₀, hb₀⟩ := exists_bound_of_continuousAt hcont
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hUopen ρ hρ
  set d : ℝ := ‖ρ - 1‖ with hd
  have hdpos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  refine ⟨C₀ + 2 / d, min r₀ (min r₁ (d / 2)), by positivity, ?_⟩
  intro w hwne hwlt
  have hw₀ : ‖w - ρ‖ < r₀ := lt_of_lt_of_le hwlt (min_le_left _ _)
  have hw₁ : ‖w - ρ‖ < r₁ :=
    lt_of_lt_of_le hwlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hwd : ‖w - ρ‖ < d / 2 :=
    lt_of_lt_of_le hwlt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hwU : w ∈ {z : ℂ | θ < z.re} := hball (by simpa [Complex.dist_eq] using hw₁)
  -- `w` reste loin de `1`
  have hlow : d / 2 < ‖w - 1‖ := by
    have hsplit : ρ - 1 = (ρ - w) + (w - 1) := by ring
    have htri : d ≤ ‖ρ - w‖ + ‖w - 1‖ := by
      rw [hd, hsplit]; exact norm_add_le _ _
    rw [norm_sub_rev ρ w] at htri
    linarith
  have hwne1 : w ≠ 1 := by
    intro h
    rw [h] at hlow
    simp at hlow
    linarith
  have hwne0 : w ≠ 0 := by
    intro h
    rw [h] at hwU
    simp only [Set.mem_setOf_eq, Complex.zero_re] at hwU
    linarith
  have hsubw : w - 1 ≠ 0 := sub_ne_zero.mpr hwne1
  have hGw : zetaPoleFactor w ≠ 0 := zetaPoleFactor_ne_zero_of_lt_re hθ hθ1 hE hwU
  have hζw : riemannZeta w ≠ 0 := by
    rw [riemannZeta_eq_zetaPoleFactor_div hwne0 hwne1]
    exact div_ne_zero hGw hsubw
  -- `logDeriv G = -(1 + w·M_E)` et `logDeriv G = 1/(w-1) + logDeriv ζ`
  have hlogG : logDeriv zetaPoleFactor w = -(1 + w * mellinChebyshevError w) := by
    rw [logDeriv_apply, deriv_zetaPoleFactor_eq_continued hθ hθ1 hE hwU,
      mul_div_assoc, div_self hGw, mul_one]
  have heqw : zetaPoleFactor =ᶠ[𝓝 w] fun z : ℂ ↦ (z - 1) * riemannZeta z := by
    filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hwne0,
      (isOpen_ne (x := (1 : ℂ))).mem_nhds hwne1] with z hz0 hz1
    exact zetaPoleFactor_eq_mul hz0 hz1
  have hcongrw : logDeriv zetaPoleFactor w
      = logDeriv (fun z : ℂ ↦ (z - 1) * riemannZeta z) w := by
    rw [logDeriv_apply, logDeriv_apply, heqw.deriv_eq, heqw.self_of_nhds]
  have hmulw := logDeriv_mul (f := fun z : ℂ ↦ z - 1) (g := riemannZeta) w hsubw hζw
    ((differentiable_id.sub_const 1).differentiableAt) (differentiableAt_riemannZeta hwne1)
  have hfinal : -logDeriv riemannZeta w
      = (1 + w * mellinChebyshevError w) + 1 / (w - 1) := by
    have hh := hcongrw.symm.trans hlogG
    rw [hmulw, logDeriv_sub_const] at hh
    linear_combination -hh
  rw [hfinal]
  have hb1 : ‖(1 : ℂ) + w * mellinChebyshevError w‖ ≤ C₀ := by
    have hb := hb₀ w hw₀
    rwa [norm_neg] at hb
  have hb2 : ‖(1 : ℂ) / (w - 1)‖ ≤ 2 / d := by
    rw [norm_div, norm_one]
    calc 1 / ‖w - 1‖ ≤ 1 / (d / 2) :=
          one_div_le_one_div_of_le (by positivity) hlow.le
      _ = 2 / d := by field_simp
  calc ‖(1 + w * mellinChebyshevError w) + 1 / (w - 1)‖
      ≤ ‖(1 : ℂ) + w * mellinChebyshevError w‖ + ‖(1 : ℂ) / (w - 1)‖ := norm_add_le _ _
    _ ≤ C₀ + 2 / d := by gcongr

/-- **LE THÉORÈME TERMINAL DU TOUR.** -/
theorem chebyshevExponentGivesLogDerivBound_of_half_lt
    (θ : ℝ) (hθ : 1 / 2 < θ) : ChebyshevExponentGivesLogDerivBound θ := by
  by_cases hθ1 : θ < 1
  · exact chebyshevExponentGivesLogDerivBound_of_lt_one hθ hθ1
  · intro _ ρ hρ _
    exact logDerivBoundedNear_of_one_lt_re (by have := not_lt.mp hθ1; linarith)

/-! ## §8 — Décharge de `hbridge` et réduction terminale

Le paramètre `hbridge` de `Round26DZ.riemannHypothesis_of_chebyshevFamily` est désormais
DÉMONTRÉ. Le fait de bande l'était déjà (`Round26EC.nontrivialZeroInStrip_holds`). Il ne
reste donc qu'UNE seule prémisse dans toute la chaîne. -/

/-- **`hbridge` est déchargé.** -/
theorem hbridge_proved : ∀ θ : ℝ, 1 / 2 < θ → ChebyshevExponentGivesLogDerivBound θ :=
  chebyshevExponentGivesLogDerivBound_of_half_lt

/-- **La famille de budgets est déchargée depuis la seule source première.** -/
theorem budgetFamily_of_chebyshevFamily_unconditional
    (hsrc : ChebyshevExponentFamily) : PrimeChannelRegularityBudgetFamily :=
  budgetFamily_of_chebyshevFamily hbridge_proved hsrc

/-- **RÉDUCTION TERMINALE.**

`RiemannHypothesis` suit de `ChebyshevExponentFamily` SEULE. Tous les autres maillons du
programme — pont de Mellin, convergence absolue, analyticité, EDO régularisée,
prolongement analytique, exclusion du zéro, borne locale, fait de bande, réflexion,
amplification — sont démontrés.

`ChebyshevExponentFamily` est `ψ(x) − x = O(x^θ)` pour tout `θ > 1/2`, c'est-à-dire la
forme classique de l'hypothèse de Riemann elle-même. Ce théorème ne la démontre donc PAS :
il établit que le programme s'est réduit à exactement cet énoncé et à rien d'autre.

`RIEMANN_HYPOTHESIS_PROVED = false`. -/
theorem riemannHypothesis_of_chebyshevFamily_only
    (hsrc : ChebyshevExponentFamily) : RiemannHypothesis :=
  riemannHypothesis_of_chebyshevFamily hbridge_proved hsrc nontrivialZeroInStrip_holds

end RhGap

end

section Certification

#check @RhGap.integrableOn_mellinErrorIntegrand
#check @RhGap.mellinChebyshevError_eq_mellin
#check @RhGap.locallyIntegrableOn_chebyshevErrorTail
#check @RhGap.differentiableAt_mellinChebyshevError
#check @RhGap.sum_Icc_one_vonMangoldt_eq_psi
#check @RhGap.isBigO_sum_Icc_vonMangoldt
#check @RhGap.LSeries_vonMangoldt_eq_mul_integral
#check @RhGap.integral_psi_split
#check @RhGap.negLogDeriv_eq_pole_add_mellinError
#check @RhGap.p1_mellinIdentity_of_chebyshevExponent

#check @RhGap.deriv_zetaPoleFactor_eq_of_mellin
#check @RhGap.deriv_zetaPoleFactor_eq_continued
#check @RhGap.zetaPoleFactor_ne_zero_of_lt_re
#check @RhGap.chebyshevExponentGivesLogDerivBound_of_half_lt
#check @RhGap.hbridge_proved
#check @RhGap.riemannHypothesis_of_chebyshevFamily_only

#print axioms RhGap.differentiableAt_mellinChebyshevError
#print axioms RhGap.deriv_zetaPoleFactor_eq_of_mellin
#print axioms RhGap.deriv_zetaPoleFactor_eq_continued
#print axioms RhGap.zetaPoleFactor_ne_zero_of_lt_re
#print axioms RhGap.chebyshevExponentGivesLogDerivBound_of_half_lt
#print axioms RhGap.riemannHypothesis_of_chebyshevFamily_only
#print axioms RhGap.integrableOn_mellinErrorIntegrand
#print axioms RhGap.LSeries_vonMangoldt_eq_mul_integral
#print axioms RhGap.negLogDeriv_eq_pole_add_mellinError
#print axioms RhGap.p1_mellinIdentity_of_chebyshevExponent

end Certification
