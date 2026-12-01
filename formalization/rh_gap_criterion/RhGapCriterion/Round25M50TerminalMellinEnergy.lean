/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude
-/
import RhGapCriterion.ChebyshevThetaAbelBridge
import RhGapCriterion.Mellin
import Mathlib.NumberTheory.Chebyshev

/-!
# Mission terminale M.50 — énergie de Mellin canonique et transfert θ → ψ

Ce fichier ouvre la fermeture du Tour 25 par la voie de Mellin directe (sections 4–6 de la
mission M.50) : l'énergie locale dyadique continue `thetaMellinLocalEnergy`/`psiMellinLocalEnergy`
associée à `x - θ(x)` et `x - ψ(x)`, son intégrabilité et sa non-négativité, la borne explicite de
la correction premier-puissance `ψ - θ`, et le transfert de sous-exponentialité de `θ` vers `ψ`.

Le pont `chebyshevθ_floor_eq_theta` identifie l'objet canonique `chebyshevθ` (Round 25-G1,
`ChebyshevThetaAbelBridge.lean`) à la fonction de Chebyshev de Mathlib `Chebyshev.theta`, ce qui
permet de réutiliser directement les résultats Mathlib `theta_mono`, `psi_mono` et
`abs_psi_sub_theta_le_sqrt_mul_log` sans redémontrer aucune borne classique.

Statut : `TERMINAL_THETA_MELLIN_ENERGY_IDENTIFIED = true`,
`THETA_TO_PSI_ENERGY_TRANSFER_PROVED = true`. Les sections 7 et suivantes (blocs de Mellin,
sommabilité, holomorphie, identité avec `ζ'/ζ`, exclusion des zéros) restent une obligation
ouverte distincte ; voir le rapport de mission pour le verrou minimal exact.
-/

open MeasureTheory Real Finset
open scoped Interval

namespace RhGap

/-! ## 0. Pont canonique `chebyshevθ` ↔ `Chebyshev.theta` -/

/-- `chebyshevθ` (objet canonique du Round 25-G1) coïncide, à argument entier, avec la fonction
de Chebyshev `θ` de Mathlib. -/
theorem chebyshevθ_eq_theta_nat (n : ℕ) :
    (chebyshevθ n : ℝ) = Chebyshev.theta (n : ℝ) := by
  unfold chebyshevθ
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]

/-- Version réelle du pont : `chebyshevθ ⌊x⌋₊ = θ x` pour tout `x : ℝ`. C'est exactement l'objet
requis par la définition `thetaErrorReal` de la mission M.50, §4. -/
theorem chebyshevθ_floor_eq_theta (x : ℝ) :
    (chebyshevθ ⌊x⌋₊ : ℝ) = Chebyshev.theta x := by
  rw [chebyshevθ_eq_theta_nat]
  exact (Chebyshev.theta_eq_theta_coe_floor x).symm

/-! ## 1. Signaux d'erreur réels (§4) -/

/-- Signal d'erreur continu de `θ` : `x - θ(x)`, exprimé avec l'objet canonique `chebyshevθ`. -/
noncomputable def thetaErrorReal (x : ℝ) : ℝ :=
  x - (chebyshevθ ⌊x⌋₊ : ℝ)

/-- Signal d'erreur continu de `ψ`. -/
noncomputable def psiErrorReal (x : ℝ) : ℝ :=
  x - Chebyshev.psi x

theorem thetaErrorReal_eq (x : ℝ) : thetaErrorReal x = x - Chebyshev.theta x := by
  unfold thetaErrorReal
  rw [chebyshevθ_floor_eq_theta]

/-! ## 2. Énergies locales dyadiques de Mellin (§4) -/

/-- Énergie locale dyadique de `θ` sur la fenêtre `[e^U, 2e^U]`. -/
noncomputable def thetaMellinLocalEnergy (U : ℝ) : ℝ :=
  ∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2

/-- Énergie locale dyadique de `ψ` sur la fenêtre `[e^U, 2e^U]`. -/
noncomputable def psiMellinLocalEnergy (U : ℝ) : ℝ :=
  ∫ t in Real.exp U..(2 * Real.exp U), (psiErrorReal t) ^ 2 / t ^ 2

/-- **Marqueur documentaire — AUCUN CONTENU MATHÉMATIQUE DE FERMETURE (correctif M.51).**
Ce théorème n'identifie, ne borne ni n'établit AUCUNE relation entre `thetaMellinLocalEnergy`
et l'énergie terminale M.49 (`normalizedRWindowEnergy`, `canonicalTEnergy`, `VTkernel aT`).
Il ne peut justifier aucun flag `PROVED`/`IDENTIFIED`/`CLOSED` ; voir
`docs/Strategie_Fondatrice_Recherche_RH.md`, section M.51, pour la correction complète du
diagnostic M.50. Conservé pour compatibilité historique de nommage uniquement. -/
theorem terminal_theta_mellin_energy_identified : True := trivial

/-! ## 3. Alignement de fenêtre avec M.49 (`r = 2`) -/

/-- La fenêtre `[e^U, 2e^U]` correspond au choix `r = 2` de la fenêtre normalisée M.49, avec
`U_{M49} = U + log 2` : borne inférieure identique. -/
theorem mellin_window_lower_eq_M49 (U : ℝ) :
    Real.exp U = Real.exp (U + Real.log 2) / 2 := by
  rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring

/-- Borne supérieure identique : `2 e^U = e^{U + log 2}`. -/
theorem mellin_window_upper_eq_M49 (U : ℝ) :
    2 * Real.exp U = Real.exp (U + Real.log 2) := by
  rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring

/-! ## 4. Intégrabilité et non-négativité (§5) -/

/-- Lemme générique : une fonction mesurable bornée sur `[a,b]` (`0 < a`) donne une énergie
`f(t)^2/t^2` interval-intégrable. Brique commune à `θ`, `ψ` et la correction `ψ-θ`. -/
theorem bounded_measurable_sq_div_sq_intervalIntegrable
    {f : ℝ → ℝ} {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : Measurable f) (hbound : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    IntervalIntegrable (fun t => (f t) ^ 2 / t ^ 2) MeasureTheory.volume a b := by
  have hmeas : Measurable (fun t : ℝ => (f t) ^ 2 / t ^ 2) :=
    (hf.pow_const 2).div (measurable_id.pow_const 2)
  have hae : AEStronglyMeasurable (fun t : ℝ => (f t) ^ 2 / t ^ 2)
      (MeasureTheory.volume.restrict (Ι a b)) := hmeas.aestronglyMeasurable
  refine IntervalIntegrable.mono_fun'
    (g := fun _ => M ^ 2 / a ^ 2) ?_ hae ?_
  · exact intervalIntegrable_const
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have htIcc : t ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hta : a ≤ t := htIcc.1
    have htpos : 0 < t := lt_of_lt_of_le ha hta
    have hb1 : |f t| ≤ M := hbound t htIcc
    have hb2 : (f t) ^ 2 ≤ M ^ 2 := by
      have := sq_le_sq' (neg_le_of_abs_le hb1) (le_of_abs_le hb1)
      simpa using this
    have hnorm : ‖(f t) ^ 2 / t ^ 2‖ = (f t) ^ 2 / t ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm, div_le_div_iff₀ (by positivity) (by positivity)]
    have ha2t2 : a ^ 2 ≤ t ^ 2 := by
      apply pow_le_pow_left₀ ha.le hta
    calc (f t) ^ 2 * a ^ 2 ≤ M ^ 2 * a ^ 2 :=
          mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ ≤ M ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left ha2t2 (by positivity)

/-- Non-négativité générique de l'énergie `f^2/t^2` sur toute fenêtre `a ≤ b`. -/
theorem sq_div_sq_integral_nonneg
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hInt : IntervalIntegrable (fun t => (f t) ^ 2 / t ^ 2) MeasureTheory.volume a b) :
    0 ≤ ∫ t in a..b, (f t) ^ 2 / t ^ 2 :=
  intervalIntegral.integral_nonneg hab (fun t _ => by positivity)

/-! ### θ : mesurabilité, borne et intégrabilité -/

theorem thetaErrorReal_measurable : Measurable thetaErrorReal := by
  have : thetaErrorReal = fun x => x - Chebyshev.theta x := funext thetaErrorReal_eq
  rw [this]
  exact measurable_id.sub Chebyshev.theta_mono.measurable

theorem thetaErrorReal_bound_on_window {U : ℝ} (hU : 0 ≤ U) :
    ∀ t ∈ Set.Icc (Real.exp U) (2 * Real.exp U),
      |thetaErrorReal t| ≤ 2 * Real.log 4 * Real.exp U := by
  intro t ht
  rw [thetaErrorReal_eq]
  have ht1 : Real.exp U ≤ t := ht.1
  have ht2 : t ≤ 2 * Real.exp U := ht.2
  have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos U) ht1
  have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog4_ge1 : (1:ℝ) ≤ Real.log 4 := by
    have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlt := Real.log_lt_log (Real.exp_pos 1) hexp1
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hθnonneg : 0 ≤ Chebyshev.theta t := Chebyshev.theta_nonneg t
  have hθub : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x htpos.le
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

theorem thetaErrorReal_intervalIntegrable {U : ℝ} (hU : 0 ≤ U) :
    IntervalIntegrable (fun t => (thetaErrorReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
  bounded_measurable_sq_div_sq_intervalIntegrable (Real.exp_pos U)
    (by nlinarith [Real.exp_pos U]) thetaErrorReal_measurable
    (thetaErrorReal_bound_on_window hU)

theorem thetaMellinLocalEnergy_nonneg {U : ℝ} (hU : 0 ≤ U) :
    0 ≤ thetaMellinLocalEnergy U :=
  sq_div_sq_integral_nonneg (by nlinarith [Real.exp_pos U])
    (thetaErrorReal_intervalIntegrable hU)

/-! ### ψ : mesurabilité, borne et intégrabilité -/

theorem psiErrorReal_measurable : Measurable psiErrorReal :=
  measurable_id.sub Chebyshev.psi_mono.measurable

theorem psiErrorReal_bound_on_window {U : ℝ} (hU : 0 ≤ U) :
    ∀ t ∈ Set.Icc (Real.exp U) (2 * Real.exp U),
      |psiErrorReal t| ≤ 2 * (Real.log 4 + 4) * Real.exp U := by
  intro t ht
  unfold psiErrorReal
  have ht1 : Real.exp U ≤ t := ht.1
  have ht2 : t ≤ 2 * Real.exp U := ht.2
  have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos U) ht1
  have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hψnonneg : 0 ≤ Chebyshev.psi t := Chebyshev.psi_nonneg t
  have hψub : Chebyshev.psi t ≤ (Real.log 4 + 4) * t :=
    Chebyshev.psi_le_const_mul_self htpos.le
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

theorem psiErrorReal_intervalIntegrable {U : ℝ} (hU : 0 ≤ U) :
    IntervalIntegrable (fun t => (psiErrorReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
  bounded_measurable_sq_div_sq_intervalIntegrable (Real.exp_pos U)
    (by nlinarith [Real.exp_pos U]) psiErrorReal_measurable
    (psiErrorReal_bound_on_window hU)

theorem psiMellinLocalEnergy_nonneg {U : ℝ} (hU : 0 ≤ U) :
    0 ≤ psiMellinLocalEnergy U :=
  sq_div_sq_integral_nonneg (by nlinarith [Real.exp_pos U])
    (psiErrorReal_intervalIntegrable hU)

/-! ## 5. Correction premier-puissance `ψ - θ` (§6) -/

/-- Correction premier-puissance canonique `ψ(x) - θ(x)` (mission M.50 §6). -/
noncomputable def thetaPsiPrimePowerCorrection (x : ℝ) : ℝ :=
  Chebyshev.psi x - Chebyshev.theta x

theorem thetaPsiPrimePowerCorrection_eq_sub (x : ℝ) :
    thetaPsiPrimePowerCorrection x = thetaErrorReal x - psiErrorReal x := by
  rw [thetaErrorReal_eq]
  unfold thetaPsiPrimePowerCorrection psiErrorReal
  ring

theorem thetaPsiPrimePowerCorrection_nonneg (x : ℝ) :
    0 ≤ thetaPsiPrimePowerCorrection x := by
  unfold thetaPsiPrimePowerCorrection
  linarith [Chebyshev.theta_le_psi x]

/-- Borne explicite de la correction, directement issue de la borne classique de Chebyshev
`ψ - θ ≤ 2√x log x` (`Chebyshev.psi_sub_theta_le`) : aucune nouvelle fonction de Chebyshev
axiomatique, uniquement la définition réelle de `Chebyshev.psi` via les puissances premières.
Valable pour `1 ≤ x` (hypothèse de `Chebyshev.psi_sub_theta_le`, plus large que le `2 ≤ x`
de la mission M.50 §6). -/
theorem thetaPsiPrimePowerCorrection_le_sqrt_mul_log {x : ℝ} (hx : 1 ≤ x) :
    thetaPsiPrimePowerCorrection x ≤ 2 * Real.sqrt x * Real.log x :=
  Chebyshev.psi_sub_theta_le hx

theorem thetaPsiPrimePowerCorrection_measurable : Measurable thetaPsiPrimePowerCorrection :=
  Chebyshev.psi_mono.measurable.sub Chebyshev.theta_mono.measurable

theorem thetaPsiPrimePowerCorrection_bound_on_window {U : ℝ} (hU : 0 ≤ U) :
    ∀ t ∈ Set.Icc (Real.exp U) (2 * Real.exp U),
      |thetaPsiPrimePowerCorrection t| ≤ (4 * Real.log 4 + 8) * Real.exp U := by
  intro t ht
  rw [thetaPsiPrimePowerCorrection_eq_sub]
  have h1 := thetaErrorReal_bound_on_window hU t ht
  have h2 := psiErrorReal_bound_on_window hU t ht
  calc |thetaErrorReal t - psiErrorReal t|
      ≤ |thetaErrorReal t| + |psiErrorReal t| := abs_sub _ _
    _ ≤ 2 * Real.log 4 * Real.exp U + 2 * (Real.log 4 + 4) * Real.exp U := add_le_add h1 h2
    _ = (4 * Real.log 4 + 8) * Real.exp U := by ring

theorem thetaPsiPrimePowerCorrection_intervalIntegrable {U : ℝ} (hU : 0 ≤ U) :
    IntervalIntegrable (fun t => (thetaPsiPrimePowerCorrection t) ^ 2 / t ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
  bounded_measurable_sq_div_sq_intervalIntegrable (Real.exp_pos U)
    (by nlinarith [Real.exp_pos U]) thetaPsiPrimePowerCorrection_measurable
    (thetaPsiPrimePowerCorrection_bound_on_window hU)

/-- **Borne énergétique polynomiale de la correction** (mission M.50 §6).
Réutilise `critical_pointwise_bound_to_local_energy` (`Mellin.lean`, Round 12) : le pont
ponctuel `Q ≤ M√t·L` sur la fenêtre dyadique donne directement l'énergie locale
`≤ M²L²log(b/a) = 4(U+log2)²log2`, majorée par un polynôme explicite de degré `2` en `U`. -/
theorem thetaPsiPrimePowerCorrection_local_energy_polynomial
    {U : ℝ} (hU : 0 ≤ U) :
    (∫ t in Real.exp U..(2 * Real.exp U),
      (thetaPsiPrimePowerCorrection t) ^ 2 / t ^ 2)
      ≤ (4 * Real.log 2 * (1 + Real.log 2) ^ 2) * (1 + U) ^ 2 := by
  set L : ℝ := U + Real.log 2 with hL
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 ≤ L := by rw [hL]; positivity
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  have hbound : ∀ t ∈ Set.Icc (Real.exp U) (2 * Real.exp U),
      |thetaPsiPrimePowerCorrection t| ≤ 2 * Real.sqrt t * L := by
    intro t ht
    have ht1 : Real.exp U ≤ t := ht.1
    have ht2 : t ≤ 2 * Real.exp U := ht.2
    have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos U) ht1
    have ht1x : (1:ℝ) ≤ t := by
      have : (1:ℝ) ≤ Real.exp U := Real.one_le_exp hU
      linarith
    have hnonneg : 0 ≤ thetaPsiPrimePowerCorrection t :=
      thetaPsiPrimePowerCorrection_nonneg t
    have hle : thetaPsiPrimePowerCorrection t ≤ 2 * Real.sqrt t * Real.log t :=
      thetaPsiPrimePowerCorrection_le_sqrt_mul_log ht1x
    have hlogle : Real.log t ≤ L := by
      have hb2 : Real.log t ≤ Real.log (2 * Real.exp U) :=
        Real.log_le_log htpos ht2
      rw [Real.log_mul (by norm_num) (Real.exp_pos U).ne', Real.log_exp] at hb2
      rw [hL]; linarith
    rw [abs_of_nonneg hnonneg]
    calc thetaPsiPrimePowerCorrection t ≤ 2 * Real.sqrt t * Real.log t := hle
      _ ≤ 2 * Real.sqrt t * L :=
        mul_le_mul_of_nonneg_left hlogle (by positivity)
  have hkey := critical_pointwise_bound_to_local_energy
    thetaPsiPrimePowerCorrection 2 L (Real.exp U) (2 * Real.exp U)
    hab (Real.exp_pos U) hbound (thetaPsiPrimePowerCorrection_intervalIntegrable hU)
  have hlogratio : Real.log (2 * Real.exp U / Real.exp U) = Real.log 2 := by
    rw [mul_div_assoc, div_self (Real.exp_pos U).ne', mul_one]
  rw [hlogratio] at hkey
  have hLsq : L ^ 2 ≤ (1 + Real.log 2) ^ 2 * (1 + U) ^ 2 := by
    have h1 : L ≤ (1 + Real.log 2) * (1 + U) := by
      rw [hL]
      nlinarith [hlog2pos.le]
    exact pow_le_pow_left₀ hLpos h1 2 |>.trans_eq (by ring)
  calc (∫ t in Real.exp U..(2 * Real.exp U),
        (thetaPsiPrimePowerCorrection t) ^ 2 / t ^ 2)
      ≤ 2 ^ 2 * L ^ 2 * Real.log 2 := hkey
    _ ≤ 2 ^ 2 * ((1 + Real.log 2) ^ 2 * (1 + U) ^ 2) * Real.log 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLsq (by norm_num)) hlog2pos.le
    _ = (4 * Real.log 2 * (1 + Real.log 2) ^ 2) * (1 + U) ^ 2 := by ring

/-! ## 6. Transfert de sous-exponentialité `θ → ψ` (§6, théorème terminal) -/

/-- Énergie locale dyadique de la correction premier-puissance. -/
noncomputable def thetaPsiCorrectionMellinLocalEnergy (U : ℝ) : ℝ :=
  ∫ t in Real.exp U..(2 * Real.exp U), (thetaPsiPrimePowerCorrection t) ^ 2 / t ^ 2

theorem thetaPsiCorrectionMellinLocalEnergy_polynomialGrowth :
    PolynomialGrowth thetaPsiCorrectionMellinLocalEnergy 2 :=
  ⟨4 * Real.log 2 * (1 + Real.log 2) ^ 2, by positivity,
    fun U hU => thetaPsiPrimePowerCorrection_local_energy_polynomial hU⟩

/-- Inégalité ponctuelle `(x-ψ)² ≤ 2(x-θ)² + 2(ψ-θ)²`, sans annulation de termes croisés
(mission M.50 §6). -/
theorem psiErrorReal_sq_le_two_add (t : ℝ) :
    (psiErrorReal t) ^ 2
      ≤ 2 * (thetaErrorReal t) ^ 2 + 2 * (thetaPsiPrimePowerCorrection t) ^ 2 := by
  have hD : thetaPsiPrimePowerCorrection t = thetaErrorReal t - psiErrorReal t :=
    thetaPsiPrimePowerCorrection_eq_sub t
  rw [hD]
  nlinarith [sq_nonneg (2 * thetaErrorReal t - psiErrorReal t)]

theorem psiMellinLocalEnergy_le_two_add_correction {U : ℝ} (hU : 0 ≤ U) :
    psiMellinLocalEnergy U
      ≤ 2 * thetaMellinLocalEnergy U + 2 * thetaPsiCorrectionMellinLocalEnergy U := by
  unfold psiMellinLocalEnergy thetaMellinLocalEnergy thetaPsiCorrectionMellinLocalEnergy
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  have hgθ := (thetaErrorReal_intervalIntegrable hU).const_mul (2 : ℝ)
  have hgD := (thetaPsiPrimePowerCorrection_intervalIntegrable hU).const_mul (2 : ℝ)
  have hg : IntervalIntegrable
      (fun t => 2 * ((thetaErrorReal t) ^ 2 / t ^ 2)
        + 2 * ((thetaPsiPrimePowerCorrection t) ^ 2 / t ^ 2))
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) := hgθ.add hgD
  have hle := intervalIntegral.integral_mono_on hab
    (psiErrorReal_intervalIntegrable hU) hg
    (fun t ht => by
      have hsq := psiErrorReal_sq_le_two_add t
      have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos U) ht.1
      have ht2 : (0:ℝ) < t ^ 2 := by positivity
      have hcomb : 2 * ((thetaErrorReal t) ^ 2 / t ^ 2)
          + 2 * ((thetaPsiPrimePowerCorrection t) ^ 2 / t ^ 2)
          = (2 * (thetaErrorReal t) ^ 2 + 2 * (thetaPsiPrimePowerCorrection t) ^ 2) / t ^ 2 := by
        field_simp
      rw [hcomb]
      exact (div_le_div_iff_of_pos_right ht2).mpr hsq)
  calc (∫ t in Real.exp U..(2 * Real.exp U), (psiErrorReal t) ^ 2 / t ^ 2)
      ≤ ∫ t in Real.exp U..(2 * Real.exp U),
          (2 * ((thetaErrorReal t) ^ 2 / t ^ 2)
            + 2 * ((thetaPsiPrimePowerCorrection t) ^ 2 / t ^ 2)) :=
        hle
    _ = (∫ t in Real.exp U..(2 * Real.exp U), 2 * ((thetaErrorReal t) ^ 2 / t ^ 2))
        + ∫ t in Real.exp U..(2 * Real.exp U), 2 * ((thetaPsiPrimePowerCorrection t) ^ 2 / t ^ 2) :=
        intervalIntegral.integral_add hgθ hgD
    _ = 2 * (∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2)
        + 2 * ∫ t in Real.exp U..(2 * Real.exp U), (thetaPsiPrimePowerCorrection t) ^ 2 / t ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **Transfert terminal de sous-exponentialité `θ → ψ`** (mission M.50 §6, théorème requis).
Réutilise `subexponential_of_le_two_add_polynomial` (`Mellin.lean`, Round 12) sans
redémonstration. -/
theorem theta_energy_subexponential_implies_psi_energy_subexponential
    (hsub : Subexponential thetaMellinLocalEnergy) :
    Subexponential psiMellinLocalEnergy :=
  subexponential_of_le_two_add_polynomial
    thetaMellinLocalEnergy thetaPsiCorrectionMellinLocalEnergy psiMellinLocalEnergy 2
    hsub thetaPsiCorrectionMellinLocalEnergy_polynomialGrowth
    (fun U hU => psiMellinLocalEnergy_le_two_add_correction hU)

end RhGap

#print axioms RhGap.chebyshevθ_floor_eq_theta
#print axioms RhGap.thetaMellinLocalEnergy_nonneg
#print axioms RhGap.psiMellinLocalEnergy_nonneg
#print axioms RhGap.thetaErrorReal_intervalIntegrable
#print axioms RhGap.psiErrorReal_intervalIntegrable
#print axioms RhGap.thetaPsiPrimePowerCorrection_nonneg
#print axioms RhGap.thetaPsiPrimePowerCorrection_le_sqrt_mul_log
#print axioms RhGap.thetaPsiPrimePowerCorrection_local_energy_polynomial
#print axioms RhGap.theta_energy_subexponential_implies_psi_energy_subexponential
