/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26M57ScaleInjectionEnergy
import RhGapCriterion.Round26ADiscreteMellinBridge
import RhGapCriterion.Round26Round27RHClosure

/-!
# Tour 10D §3.2 — l'équivalence scale-four, PROMUE dans le graphe racine

## Objet sémantique réalisé

L'objet sémantique est le **défaut d'échelle** : la voix lue à l'échelle `t` comparée à la
même voix lue à l'échelle `t/4`. Ce fichier établit que **mesurer le défaut d'échelle ne coûte
ni ne rapporte rien** par rapport à mesurer directement l'erreur de la voix : les deux énergies
appartiennent à la même classe sous-exponentielle.

## Ce que ce fichier prouve (inconditionnel, sans `sorry`/`admit`/nouvel axiome)

La récurrence miroir
```text
B4(U) ≤ 2·E(U) + (1/2)·E(U − log 4)
```
puis, avec la récurrence déjà compilée `thetaMellinLocalEnergy_scale_four_recurrence`
(sens inverse), l'ÉQUIVALENCE
```text
Subexponential thetaScaleFourMellinEnergy ↔ Subexponential thetaMellinLocalEnergy.
```

## PORTÉE NORMATIVE — À NE PAS SUR-LIRE

```text
Subexponential thetaScaleFourMellinEnergy est une REFORMULATION SANS PERTE
de la cible theta-Mellin, PAS une hypothèse plus faible.
```

Le dispositif cellulaire scale-four est donc **sans perte** — et par conséquent **sans gain
d'exposant**. Les deux membres de l'équivalence sont de force RH ; aucun n'est prouvé ici, ni
nulle part dans ce dépôt. Ce fichier ne ferme rien : il **grave le diagnostic** pour qu'aucun
tour ultérieur ne puisse présenter la cible scale-four comme un affaiblissement de la cible
classique.

Contenu antérieurement compilé dans `Round26B4TerminalArithmeticClosurePrototype.lean`
(HORS du graphe racine). Promotion vérifiée déclaration par déclaration ; aucune définition
concurrente n'est introduite ; `thetaScaleFourMellinEnergy`, `thetaMellinLocalEnergy`,
`thetaScaleFourDefectReal` et `thetaErrorReal` sont ceux, canoniques, des modules importés.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## 1. Borne globale élémentaire sur le défaut d'échelle -/

/-- **Borne de Chebyshev globale sur le défaut scale-four.** `|D(t)| ≤ (5/4)(1+log 4)·t`,
pour tout `t ≥ 0`. Entrée purement élémentaire (`thetaErrorReal_bound_global`), utilisée
uniquement pour couvrir la fenêtre compacte `0 ≤ U < log 4` ; elle ne peut PAS améliorer
l'exposant, qui reste `1`. -/
theorem thetaScaleFourDefectReal_bound_global {t : ℝ} (ht : 0 ≤ t) :
    |thetaScaleFourDefectReal t| ≤ (5 / 4) * (1 + Real.log 4) * t := by
  have h1 := thetaErrorReal_bound_global ht
  have h2 := thetaErrorReal_bound_global (by linarith : (0:ℝ) ≤ t / 4)
  unfold thetaScaleFourDefectReal
  calc |thetaErrorReal t - thetaErrorReal (t / 4)|
      ≤ |thetaErrorReal t| + |thetaErrorReal (t / 4)| := abs_sub _ _
    _ ≤ (1 + Real.log 4) * t + (1 + Real.log 4) * (t / 4) := add_le_add h1 h2
    _ = (5 / 4) * (1 + Real.log 4) * t := by ring

/-- **Intégrabilité du défaut sur tout le domaine `0 ≤ U`.** Généralise
`thetaScaleFourDefectReal_intervalIntegrable` (qui exige `log 4 ≤ U`) à la fenêtre compacte
restante, avec la même borne globale. -/
theorem thetaScaleFourDefectReal_intervalIntegrable_of_nonneg {U : ℝ} (hU : 0 ≤ U) :
    IntervalIntegrable (fun t => (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) := by
  apply bounded_measurable_sq_div_sq_intervalIntegrable (Real.exp_pos U)
    (by nlinarith [Real.exp_pos U]) thetaScaleFourDefectReal_measurable
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos U) ht.1
  have hb := thetaScaleFourDefectReal_bound_global htpos.le
  have ht2 : t ≤ 2 * Real.exp U := ht.2
  have hcoeff : (0:ℝ) ≤ (5 / 4) * (1 + Real.log 4) := by positivity
  calc |thetaScaleFourDefectReal t| ≤ (5 / 4) * (1 + Real.log 4) * t := hb
    _ ≤ (5 / 4) * (1 + Real.log 4) * (2 * Real.exp U) :=
        mul_le_mul_of_nonneg_left ht2 hcoeff
    _ = (5 / 2) * (1 + Real.log 4) * Real.exp U := by ring

/-- **Borne brute de taux `1` sur tout le domaine `0 ≤ U`.** C'est la LIGNE DE BASE, pas un
progrès : aucune estimation de Chebyshev élémentaire ne descend sous le taux `1`. -/
theorem thetaScaleFourMellinEnergy_le_crude_of_nonneg {U : ℝ} (hU : 0 ≤ U) :
    thetaScaleFourMellinEnergy U
      ≤ (25 / 16) * (1 + Real.log 4) ^ 2 * Real.exp U := by
  unfold thetaScaleFourMellinEnergy
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  have hIf : IntervalIntegrable (fun t => (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
    thetaScaleFourDefectReal_intervalIntegrable_of_nonneg hU
  have hIg : IntervalIntegrable (fun _ : ℝ => (25 / 16) * (1 + Real.log 4) ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) := intervalIntegrable_const
  have hpt : ∀ t ∈ Set.Ioo (Real.exp U) (2 * Real.exp U),
      (thetaScaleFourDefectReal t) ^ 2 / t ^ 2 ≤ (25 / 16) * (1 + Real.log 4) ^ 2 := by
    intro t ht
    have htpos : 0 < t := lt_trans (Real.exp_pos U) ht.1
    have hb := thetaScaleFourDefectReal_bound_global htpos.le
    rw [div_le_iff₀ (by positivity)]
    have h1 : (thetaScaleFourDefectReal t) ^ 2 ≤ ((5 / 4) * (1 + Real.log 4) * t) ^ 2 := by
      nlinarith [sq_abs (thetaScaleFourDefectReal t), hb,
        abs_nonneg (thetaScaleFourDefectReal t)]
    nlinarith [h1]
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hIf hIg hpt
  rw [intervalIntegral.integral_const] at hmono
  calc (∫ t in Real.exp U..(2 * Real.exp U), (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      ≤ (2 * Real.exp U - Real.exp U) • ((25 / 16) * (1 + Real.log 4) ^ 2) := hmono
    _ = (25 / 16) * (1 + Real.log 4) ^ 2 * Real.exp U := by rw [smul_eq_mul]; ring

/-! ## 2. La récurrence MIROIR -/

/-- **Récurrence miroir.** `B4(U) ≤ 2·E(U) + (1/2)·E(U − log 4)`, exact miroir de
`thetaMellinLocalEnergy_scale_four_recurrence`. Élémentaire : `(a−b)² ≤ 2a² + 2b²` appliqué à
`θerr(t) = D₄(t) + θerr(t/4)`. -/
theorem thetaScaleFourMellinEnergy_le_two_thetaMellin_plus_half
    {U : ℝ} (hU : Real.log 4 ≤ U) :
    thetaScaleFourMellinEnergy U
      ≤ 2 * thetaMellinLocalEnergy U + (1 / 2) * thetaMellinLocalEnergy (U - Real.log 4) := by
  have hU0 : (0:ℝ) ≤ U := le_trans (Real.log_nonneg (by norm_num)) hU
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  have h1 := thetaErrorReal_intervalIntegrable hU0
  have h2 := thetaErrorReal_shift_intervalIntegrable hU
  have hD := thetaScaleFourDefectReal_intervalIntegrable hU
  have hmaj : IntervalIntegrable
      (fun t => 2 * ((thetaErrorReal t) ^ 2 / t ^ 2)
        + 2 * ((thetaErrorReal (t / 4)) ^ 2 / t ^ 2))
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
    (h1.const_mul 2).add (h2.const_mul 2)
  have hpt : ∀ t ∈ Set.Ioo (Real.exp U) (2 * Real.exp U),
      (thetaScaleFourDefectReal t) ^ 2 / t ^ 2
        ≤ 2 * ((thetaErrorReal t) ^ 2 / t ^ 2)
          + 2 * ((thetaErrorReal (t / 4)) ^ 2 / t ^ 2) := by
    intro t ht
    have htpos : 0 < t := lt_trans (Real.exp_pos U) ht.1
    have ht2 : (0:ℝ) < t ^ 2 := by positivity
    have key : (thetaScaleFourDefectReal t) ^ 2
        ≤ 2 * (thetaErrorReal t) ^ 2 + 2 * (thetaErrorReal (t / 4)) ^ 2 := by
      unfold thetaScaleFourDefectReal
      nlinarith [sq_nonneg (thetaErrorReal t + thetaErrorReal (t / 4))]
    have hrw : 2 * ((thetaErrorReal t) ^ 2 / t ^ 2)
        + 2 * ((thetaErrorReal (t / 4)) ^ 2 / t ^ 2)
        = (2 * (thetaErrorReal t) ^ 2 + 2 * (thetaErrorReal (t / 4)) ^ 2) / t ^ 2 := by
      ring
    rw [hrw]
    gcongr
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hD hmaj hpt
  have hsplit : (∫ t in Real.exp U..(2 * Real.exp U),
      (2 * ((thetaErrorReal t) ^ 2 / t ^ 2)
        + 2 * ((thetaErrorReal (t / 4)) ^ 2 / t ^ 2)))
      = 2 * (∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2)
        + 2 * (∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal (t / 4)) ^ 2 / t ^ 2) := by
    rw [intervalIntegral.integral_add (h1.const_mul 2) (h2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hshift2 := thetaErrorReal_shift_integral_eq_quarter_mellin U
  unfold thetaScaleFourMellinEnergy thetaMellinLocalEnergy
  unfold thetaMellinLocalEnergy at hshift2
  rw [hsplit, hshift2] at hmono
  linarith [hmono]

/-! ## 3. L'équivalence -/

/-- **Sens inverse de l'équivalence sous-exponentielle.** L'hypothèse
`Subexponential thetaMellinLocalEnergy` est de force RH ; rien ici ne l'affaiblit. -/
theorem subexponential_scale_four_of_subexponential_thetaMellin
    (hE : Subexponential thetaMellinLocalEnergy) :
    Subexponential thetaScaleFourMellinEnergy := by
  intro ε hε
  obtain ⟨C, hC, hCbound⟩ := hE ε hε
  set A : ℝ := (5 / 2) * C with hAdef
  set B : ℝ := (25 / 16) * (1 + Real.log 4) ^ 2 * 4 with hBdef
  have hA : (0:ℝ) ≤ A := by rw [hAdef]; positivity
  have hB : (0:ℝ) ≤ B := by rw [hBdef]; positivity
  refine ⟨A + B, by positivity, ?_⟩
  intro U hU
  have hlog4pos : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hexpge1 : (1:ℝ) ≤ Real.exp (ε * U) := by
    rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_le_exp.mpr (by positivity)
  by_cases hcase : Real.log 4 ≤ U
  · have hmir := thetaScaleFourMellinEnergy_le_two_thetaMellin_plus_half hcase
    have hUlog4nonneg : (0:ℝ) ≤ U - Real.log 4 := by linarith
    have hb1 := hCbound U hU
    have hb2 := hCbound (U - Real.log 4) hUlog4nonneg
    have hexpdiff : Real.exp (ε * (U - Real.log 4)) ≤ Real.exp (ε * U) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hlog4pos, hε]
    have hstep1 : 2 * thetaMellinLocalEnergy U + (1 / 2) * thetaMellinLocalEnergy (U - Real.log 4)
        ≤ 2 * (C * Real.exp (ε * U)) + (1 / 2) * (C * Real.exp (ε * (U - Real.log 4))) := by
      gcongr
    have hstep2 : 2 * (C * Real.exp (ε * U)) + (1 / 2) * (C * Real.exp (ε * (U - Real.log 4)))
        ≤ 2 * (C * Real.exp (ε * U)) + (1 / 2) * (C * Real.exp (ε * U)) := by
      gcongr
    have hBE : (0:ℝ) ≤ B * Real.exp (ε * U) := by positivity
    calc thetaScaleFourMellinEnergy U
        ≤ 2 * thetaMellinLocalEnergy U + (1 / 2) * thetaMellinLocalEnergy (U - Real.log 4) := hmir
      _ ≤ 2 * (C * Real.exp (ε * U)) + (1 / 2) * (C * Real.exp (ε * (U - Real.log 4))) := hstep1
      _ ≤ 2 * (C * Real.exp (ε * U)) + (1 / 2) * (C * Real.exp (ε * U)) := hstep2
      _ = A * Real.exp (ε * U) := by rw [hAdef]; ring
      _ ≤ A * Real.exp (ε * U) + B * Real.exp (ε * U) := by linarith [hBE]
      _ = (A + B) * Real.exp (ε * U) := by ring
  · push_neg at hcase
    have hcrude := thetaScaleFourMellinEnergy_le_crude_of_nonneg hU
    have hexp4 : Real.exp U < 4 := by
      have h := Real.exp_lt_exp.mpr hcase
      rwa [Real.exp_log (by norm_num : (0:ℝ) < 4)] at h
    have hpos : (0:ℝ) ≤ (25 / 16) * (1 + Real.log 4) ^ 2 := by positivity
    have hstep : (25 / 16) * (1 + Real.log 4) ^ 2 * Real.exp U ≤ B := by
      rw [hBdef]
      exact mul_le_mul_of_nonneg_left hexp4.le hpos
    have hBE : B ≤ B * Real.exp (ε * U) := by
      nth_rewrite 1 [show B = B * 1 from (mul_one B).symm]
      exact mul_le_mul_of_nonneg_left hexpge1 hB
    have hAE : (0:ℝ) ≤ A * Real.exp (ε * U) := by positivity
    calc thetaScaleFourMellinEnergy U
        ≤ (25 / 16) * (1 + Real.log 4) ^ 2 * Real.exp U := hcrude
      _ ≤ B := hstep
      _ ≤ B * Real.exp (ε * U) := hBE
      _ ≤ A * Real.exp (ε * U) + B * Real.exp (ε * U) := by linarith [hAE]
      _ = (A + B) * Real.exp (ε * U) := by ring

/-- **L'ÉQUIVALENCE, forme normative.** La cible scale-four `B4` et le carré moyen dyadique
classique de l'erreur de Chebyshev appartiennent à la MÊME classe sous-exponentielle.

INTERDICTION PERMANENTE : ne jamais présenter `Subexponential thetaScaleFourMellinEnergy`
comme une hypothèse plus faible que `Subexponential thetaMellinLocalEnergy`. C'est une
reformulation SANS PERTE, donc SANS GAIN D'EXPOSANT. -/
theorem subexponential_scale_four_iff_subexponential_thetaMellin :
    Subexponential thetaScaleFourMellinEnergy ↔ Subexponential thetaMellinLocalEnergy :=
  ⟨theta_scale_four_energy_subexponential_implies_theta_mellin,
    subexponential_scale_four_of_subexponential_thetaMellin⟩

/-! ## 4. L'identité bilinéaire centrée EXACTE (Tour 10E — promue du prototype)

`D₄(t) = θerr(t) − θerr(t/4)` est une DIFFÉRENCE à deux échelles. Développer son carré expose
l'objet arithmétique qu'une simple borne sur `|D₄|` détruit : la corrélation à deux échelles.
Rien ici n'est une estimation. Cette corrélation n'est bornée NULLE PART dans ce dépôt : c'est
elle qui porte tout le contenu arithmétique de B4. -/

/-! ### T2 — the first unconditional bound on the full B4 energy, rate 1.
    Purely elementary Chebyshev input; makes `B4_OUTPUT_EXPONENT = 1` a theorem. This is the
    baseline, not a progress step: no elementary Chebyshev estimate can improve the exponent
    below 1 (Mathlib's `|θ(x) - x| = O(x)` never gives better than rate 1, for any constant). -/

theorem thetaScaleFourMellinEnergy_le_crude {U : ℝ} (hU : Real.log 4 ≤ U) :
    thetaScaleFourMellinEnergy U
      ≤ (25 / 16) * (1 + Real.log 4) ^ 2 * Real.exp U := by
  unfold thetaScaleFourMellinEnergy
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  have hIf : IntervalIntegrable (fun t => (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
    thetaScaleFourDefectReal_intervalIntegrable hU
  have hIg : IntervalIntegrable (fun _ : ℝ => (25 / 16) * (1 + Real.log 4) ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) := intervalIntegrable_const
  have hpt : ∀ t ∈ Set.Ioo (Real.exp U) (2 * Real.exp U),
      (thetaScaleFourDefectReal t) ^ 2 / t ^ 2 ≤ (25 / 16) * (1 + Real.log 4) ^ 2 := by
    intro t ht
    have htpos : 0 < t := lt_trans (Real.exp_pos U) ht.1
    have hb := thetaScaleFourDefectReal_bound_global htpos.le
    rw [div_le_iff₀ (by positivity)]
    have h1 : (thetaScaleFourDefectReal t) ^ 2 ≤ ((5 / 4) * (1 + Real.log 4) * t) ^ 2 := by
      nlinarith [sq_abs (thetaScaleFourDefectReal t), hb,
        abs_nonneg (thetaScaleFourDefectReal t)]
    nlinarith [h1]
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hIf hIg hpt
  rw [intervalIntegral.integral_const] at hmono
  calc (∫ t in Real.exp U..(2 * Real.exp U), (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      ≤ (2 * Real.exp U - Real.exp U) • ((25 / 16) * (1 + Real.log 4) ^ 2) := hmono
    _ = (25 / 16) * (1 + Real.log 4) ^ 2 * Real.exp U := by rw [smul_eq_mul]; ring

/-! ### T3–T5 — the exact centered bilinear identity.

`D(t) = θerr(t) - θerr(t/4)` is a two-scale DIFFERENCE. Expanding its square exposes the
arithmetic object that a mere bound on `|D|` destroys: the two-scale correlation

    C(U) := ∫_{e^U}^{2e^U} θerr(t) · θerr(t/4) · dt/t².

Nothing here is an estimate. -/

/-- T3. The exact two-scale Chebyshev correlation on the dyadic window. -/
noncomputable def thetaTwoScaleCorrelation (U : ℝ) : ℝ :=
  ∫ t in Real.exp U..(2 * Real.exp U), thetaErrorReal t * thetaErrorReal (t / 4) / t ^ 2

/-- Pointwise polarization: the cross term is a linear combination of the three squares. -/
theorem thetaTwoScaleCorrelation_cross_pointwise (t : ℝ) :
    thetaErrorReal t * thetaErrorReal (t / 4) / t ^ 2
      = (1 / 2) * ((thetaErrorReal t) ^ 2 / t ^ 2
          + (thetaErrorReal (t / 4)) ^ 2 / t ^ 2
          - (thetaScaleFourDefectReal t) ^ 2 / t ^ 2) := by
  unfold thetaScaleFourDefectReal
  ring

/-- T4. The cross term is interval-integrable, as a linear combination of integrable squares. -/
theorem thetaTwoScaleCorrelation_intervalIntegrable {U : ℝ} (hU : Real.log 4 ≤ U) :
    IntervalIntegrable (fun t => thetaErrorReal t * thetaErrorReal (t / 4) / t ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) := by
  have hU0 : (0:ℝ) ≤ U := le_trans (Real.log_nonneg (by norm_num)) hU
  have h1 := thetaErrorReal_intervalIntegrable hU0
  have h2 := thetaErrorReal_shift_intervalIntegrable hU
  have h3 := thetaScaleFourDefectReal_intervalIntegrable hU
  have heq : (fun t => thetaErrorReal t * thetaErrorReal (t / 4) / t ^ 2)
      = (fun t => (1 / 2 : ℝ) * ((thetaErrorReal t) ^ 2 / t ^ 2
          + (thetaErrorReal (t / 4)) ^ 2 / t ^ 2
          - (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)) :=
    funext thetaTwoScaleCorrelation_cross_pointwise
  rw [heq]
  exact ((h1.add h2).sub h3).const_mul (1 / 2 : ℝ)

/-- T5. **THE EXACT CENTERED BILINEAR IDENTITY.**
`B4(U) = E(U) + (1/4)·E(U - log 4) - 2·C(U)`, with `C` the two-scale correlation.
No estimate: the whole arithmetic content of B4 is now carried by `C`, which is bounded
nowhere in this development. The exponent remains 1. -/
theorem thetaScaleFourMellinEnergy_eq_bilinear {U : ℝ} (hU : Real.log 4 ≤ U) :
    thetaScaleFourMellinEnergy U
      = thetaMellinLocalEnergy U
        + (1 / 4) * thetaMellinLocalEnergy (U - Real.log 4)
        - 2 * thetaTwoScaleCorrelation U := by
  have hU0 : (0:ℝ) ≤ U := le_trans (Real.log_nonneg (by norm_num)) hU
  have h1 := thetaErrorReal_intervalIntegrable hU0
  have h2 := thetaErrorReal_shift_intervalIntegrable hU
  have hcross := thetaTwoScaleCorrelation_intervalIntegrable hU
  have hshift := thetaErrorReal_shift_integral_eq_quarter_mellin U
  unfold thetaScaleFourMellinEnergy thetaTwoScaleCorrelation thetaMellinLocalEnergy
  have hpt : ∀ t : ℝ, (thetaScaleFourDefectReal t) ^ 2 / t ^ 2
      = (thetaErrorReal t) ^ 2 / t ^ 2 + (thetaErrorReal (t / 4)) ^ 2 / t ^ 2
        - 2 * (thetaErrorReal t * thetaErrorReal (t / 4) / t ^ 2) := by
    intro t; unfold thetaScaleFourDefectReal; ring
  rw [intervalIntegral.integral_congr (g := fun t =>
        (thetaErrorReal t) ^ 2 / t ^ 2 + (thetaErrorReal (t / 4)) ^ 2 / t ^ 2
          - 2 * (thetaErrorReal t * thetaErrorReal (t / 4) / t ^ 2))
        (fun t _ => hpt t)]
  rw [intervalIntegral.integral_sub (h1.add h2) (hcross.const_mul 2),
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul]
  unfold thetaMellinLocalEnergy at hshift
  rw [hshift]

/-! ## T5 — terminal composition: NOT ATTEMPTED HERE.

`riemann_hypothesis_from_scale_four_subexponential` lives in `Round26Round27RHClosure.lean`,
which this file does NOT import (and which does not import this file either — the two are
siblings, both importing `Round26M57ScaleInjectionEnergy.lean`). Composing T4 with it would
require a new `import`, which is forbidden for this mission. T5 is therefore reported as
INACCESSIBLE WITHOUT A NEW IMPORT and is not attempted in this file. -/

/-- **Terminal composition (checkpoint 30).** The programme's requirement expressed directly
in classical terms: subexponentiality of the dyadic Mellin mean square of the Chebyshev error
suffices for RH.

This is a CONDITIONAL theorem and nothing more. `Subexponential thetaMellinLocalEnergy` is an
RH-strength hypothesis; it is neither proved here nor anywhere in this repository, and this
statement is NOT a proof of RH nor a closure of B4. Its value is that, combined with
`subexponential_scale_four_iff_subexponential_thetaMellin`, it shows the CELL/staircase
construction is LOSSLESS: B4 is neither weaker nor stronger than the classical mean square. -/
theorem riemann_hypothesis_from_thetaMellin_subexponential
    (hE : Subexponential thetaMellinLocalEnergy) : RiemannHypothesis :=
  riemann_hypothesis_from_scale_four_subexponential
    (subexponential_scale_four_iff_subexponential_thetaMellin.mpr hE)

end RhGap

/-!
## Audit d'axiomes — Tour 10D §3.2
-/

#print axioms RhGap.thetaScaleFourDefectReal_bound_global
#print axioms RhGap.thetaScaleFourDefectReal_intervalIntegrable_of_nonneg
#print axioms RhGap.thetaScaleFourMellinEnergy_le_crude_of_nonneg
#print axioms RhGap.thetaScaleFourMellinEnergy_le_two_thetaMellin_plus_half
#print axioms RhGap.subexponential_scale_four_of_subexponential_thetaMellin
#print axioms RhGap.subexponential_scale_four_iff_subexponential_thetaMellin
#print axioms RhGap.thetaScaleFourMellinEnergy_le_crude
#print axioms RhGap.thetaTwoScaleCorrelation_cross_pointwise
#print axioms RhGap.thetaScaleFourMellinEnergy_eq_bilinear
#print axioms RhGap.riemann_hypothesis_from_thetaMellin_subexponential
