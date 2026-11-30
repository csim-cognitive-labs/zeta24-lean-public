/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import Mathlib.Algebra.Order.Chebyshev
import RhGapCriterion.Round25G2CNormalizedWindowEnergy

/-!
# Tour 10D §3.3 — outils de prototype PROMUS, et rien d'autre

## Objet sémantique réalisé

Ces lemmes réalisent deux objets sémantiques déjà nommés :

* le **transfert de charge d'un porteur vers un autre** (Chasles d'énergie entre fenêtres
  d'échelle adjacentes, alignées sur un horizon commun) ;
* la **répartition d'une voix entre son bord et son intérieur** (décomposition bord/centre,
  puis Young paramétré).

## Ce que ce fichier promeut

Uniquement les théorèmes vérifiés, non dupliqués dans le graphe racine, et réellement utiles :

```text
canonicalTHorizon_monotone            (utilitaire, requis par Chasles)
rawRWindowEnergy_scale_chasles        transfert de charge entre fenêtres adjacentes
Rseq_sub_eq_sum_dR                    (utilitaire, télescopage générique)
centered_R_sq_le_card_mul_sum_dR_sq   Poincaré discret centré, générique
R_succ_sub_R_eq_aT                    (utilitaire, une ligne)
centered_R_sq_le_card_mul_sum_aT_sq   spécialisation à R/aT
R_sq_le_card_mul_sum_aT_sq            corollaire sans bord
R_eq_centered_add_boundary            décomposition bord/centre exacte
young_param_upper                     Young paramétré, sens majorant
young_param_reverse                   Young paramétré, sens coercif
```

## CE QUI N'EST PAS PROMU, ET POURQUOI

Les routes de récurrence du prototype (`R_sq_single_step_recurrence`,
`R_sq_iterated_bound`, `lambda_forcing_tradeoff_exact`) ont un multiplicateur
`1 + 1/η` PROUVÉ strictement supérieur à `1` (`geometric_multiplier_gt_one`) : itérées, elles
divergent. Elles ne peuvent produire aucune contraction et ne sont PAS promues.

## Portée

La constante de Poincaré est `(k − m)`, la LONGUEUR de la fenêtre — elle croît avec la
fenêtre. Ce n'est pas une constante universelle ; aucun gain d'exposant ne peut en être tiré.
Le paramètre `η` de Young ne fait qu'échanger les deux coefficients : `η → 0` rend le
coefficient de `c²` proche de `1` au prix d'un facteur `1/η` sur `a²`.

Inconditionnel, sans `sorry`/`admit`/nouvel axiome.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## 1. Utilitaire d'horizon -/

/-- **Monotonie de l'horizon canonique.** `canonicalTHorizon = ⌈exp ·⌉₊` est monotone. -/
theorem canonicalTHorizon_monotone : Monotone canonicalTHorizon := by
  intro a b hab
  unfold canonicalTHorizon
  exact Nat.ceil_mono (Real.exp_le_exp.mpr hab)

/-! ## 2. Transfert de charge : Chasles d'énergie entre fenêtres adjacentes -/

/-- **Chasles d'incrément d'énergie.**
`rawRWindowEnergy r (U + log r) + rawRWindowEnergy r U = rawRWindowEnergy (r²) (U + log r)`.

Les deux sommands sont les incréments `[exp(U+log r) − exp U]` et `[exp U − exp(U−log r)]` ;
leur somme est EXACTEMENT l'incrément à deux échelles d'écart. Composition additive exacte,
sans approximation, à horizon commun. -/
theorem rawRWindowEnergy_scale_chasles {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    rawRWindowEnergy r (U + Real.log r) + rawRWindowEnergy r U
      = rawRWindowEnergy (r ^ 2) (U + Real.log r) := by
  have hrpos : 0 < r := lt_of_lt_of_le one_pos hr
  have hlogr_nonneg : 0 ≤ Real.log r := Real.log_nonneg hr
  set N3 := canonicalTHorizon (U + Real.log r) with hN3
  set N2 := canonicalTHorizon U with hN2
  have hN23 : N2 ≤ N3 := canonicalTHorizon_monotone (by linarith)
  have hdomN2_expU : Real.exp U ≤ (p (N2 + 1) : ℝ) := hN2 ▸ canonicalTHorizon_dominates U
  have hdomN2_expUsubr : Real.exp (U - Real.log r) ≤ (p (N2 + 1) : ℝ) := by
    have : Real.exp (U - Real.log r) ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hexp_eq1 : Real.exp (U + Real.log r) / r = Real.exp U := by
    rw [Real.exp_add, Real.exp_log hrpos]; field_simp
  have hexp_eq2 : Real.exp U / r = Real.exp (U - Real.log r) := by
    rw [Real.exp_sub, Real.exp_log hrpos]
  have hexp_eq3 : Real.exp (U + Real.log r) / r ^ 2 = Real.exp (U - Real.log r) := by
    rw [Real.exp_add, Real.exp_log hrpos,
      show Real.exp U * r / r ^ 2 = Real.exp U / r by field_simp]
    exact hexp_eq2
  have hVT_expU_N2N3 : VTkernel aT (Real.exp U) N2 = VTkernel aT (Real.exp U) N3 :=
    (VTkernel_eq_of_ge_horizon aT (Real.exp U) N2 hdomN2_expU N3 hN23).symm
  have hVT_expUsubr_N2N3 : VTkernel aT (Real.exp (U - Real.log r)) N2
      = VTkernel aT (Real.exp (U - Real.log r)) N3 :=
    (VTkernel_eq_of_ge_horizon aT (Real.exp (U - Real.log r)) N2 hdomN2_expUsubr N3 hN23).symm
  have hraw1 : rawRWindowEnergy r (U + Real.log r)
      = VTkernel aT (Real.exp (U + Real.log r)) N3 - VTkernel aT (Real.exp U) N3 := by
    unfold rawRWindowEnergy
    rw [← hN3, hexp_eq1]
  have hraw2 : rawRWindowEnergy r U
      = VTkernel aT (Real.exp U) N3 - VTkernel aT (Real.exp (U - Real.log r)) N3 := by
    unfold rawRWindowEnergy
    rw [← hN2, hexp_eq2, hVT_expU_N2N3, hVT_expUsubr_N2N3]
  have hraw3 : rawRWindowEnergy (r ^ 2) (U + Real.log r)
      = VTkernel aT (Real.exp (U + Real.log r)) N3
        - VTkernel aT (Real.exp (U - Real.log r)) N3 := by
    unfold rawRWindowEnergy
    rw [← hN3, hexp_eq3]
  rw [hraw1, hraw2, hraw3]
  ring

/-! ## 3. Poincaré discret centré, générique -/

/-- **Télescopage générique.** `Rseq k − Rseq m` est exactement la somme des incréments. -/
theorem Rseq_sub_eq_sum_dR (Rseq : ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    Rseq k - Rseq m = ∑ j ∈ Finset.Ico m k, (Rseq (j + 1) - Rseq j) := by
  rw [Finset.sum_Ico_eq_sub (fun j => Rseq (j + 1) - Rseq j) hmk,
    Finset.sum_range_sub Rseq k, Finset.sum_range_sub Rseq m]
  ring

/-- **Poincaré/Hardy discret centré au bord, générique.** L'énergie centrée en `k`, relative
à la valeur de bord `Rseq m`, est contrôlée par `(k − m)` fois l'énergie de gradient sur la
MÊME plage. La constante `(k − m)` est la LONGUEUR de la fenêtre, pas une constante
universelle. Le mode constant reste dans le terme de bord, jamais dans l'énergie contrôlée. -/
theorem centered_R_sq_le_card_mul_sum_dR_sq (Rseq : ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    (Rseq k - Rseq m) ^ 2
      ≤ ((k - m : ℕ) : ℝ) * ∑ j ∈ Finset.Ico m k, (Rseq (j + 1) - Rseq j) ^ 2 := by
  rw [Rseq_sub_eq_sum_dR Rseq hmk]
  have hcs : (∑ j ∈ Finset.Ico m k, (Rseq (j + 1) - Rseq j)) ^ 2
      ≤ ((Finset.Ico m k).card : ℝ) * ∑ j ∈ Finset.Ico m k, (Rseq (j + 1) - Rseq j) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rwa [Nat.card_Ico] at hcs

/-! ## 4. Spécialisation à `R` / `aT` -/

/-- **`R (n+1) − R n = aT n`.** Conséquence d'une ligne de la définition de `R` comme somme
préfixe sur `Finset.range`. -/
theorem R_succ_sub_R_eq_aT (n : ℕ) : R (n + 1) - R n = aT n := by
  unfold R aT
  rw [Finset.sum_range_succ]
  ring

/-- **Poincaré centré, spécialisé à `R`/`aT`.** -/
theorem centered_R_sq_le_card_mul_sum_aT_sq {m k : ℕ} (hmk : m ≤ k) :
    (R k - R m) ^ 2 ≤ ((k - m : ℕ) : ℝ) * ∑ j ∈ Finset.Ico m k, (aT j) ^ 2 := by
  have h := centered_R_sq_le_card_mul_sum_dR_sq R hmk
  simp_rw [R_succ_sub_R_eq_aT] at h
  exact h

/-- **Corollaire sans bord.** `R 0 = 0` (somme vide), donc `m = 0` élimine entièrement le
terme de bord. -/
theorem R_sq_le_card_mul_sum_aT_sq (k : ℕ) :
    (R k) ^ 2 ≤ (k : ℝ) * ∑ j ∈ Finset.range k, (aT j) ^ 2 := by
  have h := centered_R_sq_le_card_mul_sum_aT_sq (m := 0) (k := k) (Nat.zero_le k)
  have hR0 : R 0 = 0 := by unfold R; simp
  rw [← Finset.range_eq_Ico] at h
  simpa [hR0] using h

/-! ## 5. Décomposition bord/centre et Young paramétré -/

/-- **Décomposition bord/centre, exacte.** -/
theorem R_eq_centered_add_boundary (m k : ℕ) : R k = (R k - R m) + R m := by ring

/-- **Young paramétré, sens majorant.** Pour tout `η > 0`, `(a+b)² ≤ (1+η)a² + (1+1/η)b²`.
Exact : la différence est `(ηa − b)²/η ≥ 0`. `η = 1` redonne exactement `2a² + 2b²`. -/
theorem young_param_upper {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 := by
  have hη' : η ≠ 0 := ne_of_gt hη
  rw [← sub_nonneg]
  have heq : (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 - (a + b) ^ 2 = (η * a - b) ^ 2 / η := by
    field_simp; ring
  rw [heq]; positivity

/-- **Young paramétré, sens coercif.** Pour tout `η > 0`,
`(1−η)c² − (1/η − 1)a² ≤ (a+c)²`. Exact : la différence est `(a + ηc)²/η ≥ 0`.
`η → 1` dégénère en `0 ≤ (a+c)²` ; `η → 0` rend le coefficient de `c²` proche de `1` au prix
d'une correction en `1/η` sur `a²`. -/
theorem young_param_reverse {η : ℝ} (hη : 0 < η) (a c : ℝ) :
    (1 - η) * c ^ 2 - (1 / η - 1) * a ^ 2 ≤ (a + c) ^ 2 := by
  have hη' : η ≠ 0 := ne_of_gt hη
  rw [← sub_nonneg]
  have heq : (a + c) ^ 2 - ((1 - η) * c ^ 2 - (1 / η - 1) * a ^ 2) = (a + η * c) ^ 2 / η := by
    field_simp; ring
  rw [heq]; positivity

end RhGap

/-!
## Audit d'axiomes — Tour 10D §3.3
-/

#print axioms RhGap.canonicalTHorizon_monotone
#print axioms RhGap.rawRWindowEnergy_scale_chasles
#print axioms RhGap.Rseq_sub_eq_sum_dR
#print axioms RhGap.centered_R_sq_le_card_mul_sum_dR_sq
#print axioms RhGap.R_succ_sub_R_eq_aT
#print axioms RhGap.centered_R_sq_le_card_mul_sum_aT_sq
#print axioms RhGap.R_sq_le_card_mul_sum_aT_sq
#print axioms RhGap.R_eq_centered_add_boundary
#print axioms RhGap.young_param_upper
#print axioms RhGap.young_param_reverse
