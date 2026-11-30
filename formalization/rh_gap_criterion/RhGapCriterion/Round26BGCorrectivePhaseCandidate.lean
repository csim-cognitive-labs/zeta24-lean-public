/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26BGRealProgressionFloorAudit

/-!
# Tour 10BG CORRECTIF — stricte positivité du plancher par la phase des amplitudes

Le plancher `reflectedFloor ρ = 2√(AB) + 2C` est déjà prouvé `≥ 0`
(`reflectedFloor_nonneg`).  Ce module décide quand il est **strictement** positif.

L'identité de départ est

```text
reflectedFloor ρ = 2 (‖z‖ - Re z),   z = aρ · conj bρ,
aρ = reflectedRowCoeff ρ,  bρ = reflectedRowCoeff (reflectConjZero ρ).
```

Donc `reflectedFloor ρ > 0` dès que `z` n'est pas un réel `≥ 0`, et en particulier dès que
`Im z ≠ 0`.

Le calcul exact de cette partie imaginaire est fait ici.  Avec `ρ = β + iγ` et
`σ = reflectConjZero ρ = (1-β) + iγ`, en notant `u = ρ(ρ+1)` et `v = σ(σ+1)` :

```text
Im (u · conj v) = 2 γ (2β - 1) (β² - β - γ² - 1).
```

Dans la bande `0 < β < 1` le dernier facteur est **strictement négatif**
(`β² - β ≤ 0` et `-γ² - 1 < 0`).  Le produit s'annule donc exactement lorsque `γ = 0` ou
`β = 1/2`.

Comme `nontrivial_zeta_zero_im_ne_zero` est déjà compilé et INCONDITIONNEL pour tout zéro non
trivial, la hauteur ne s'annule jamais, et l'on obtient sans hypothèse supplémentaire :

```text
Re ρ ≠ 1/2  ⇒  reflectedFloor ρ > 0.
```

## Portée — à ne pas dépasser

Ce résultat est un **détecteur**, pas une loi côté premier.  Le plancher `reflectedFloor ρ`
est construit à partir de `ρ` seul ; rien ici ne le borne inférieurement uniformément en `ρ`,
et rien ici n'est démontré depuis l'histoire première.  En particulier ce module ne ferme ni
H-A, ni H-B, ni H-C, ni H-D, et n'élimine aucune route.
-/

noncomputable section

open Complex

namespace RhGap

/-! ## BGC-1 — le critère scalaire -/

/-- **`norm_mul_sub_re_pos_of_cross_im_ne_zero`.**  Un complexe de partie imaginaire non nulle
a sa partie réelle strictement inférieure à son module. -/
theorem norm_mul_sub_re_pos_of_cross_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z.re < ‖z‖ := by
  have him : 0 < z.im * z.im := mul_self_pos.mpr hz
  have hsq : z.re ^ 2 < ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg z]

/-! ## BGC-2 — du critère scalaire au plancher -/

/-- Le produit de phase canonique des deux amplitudes réfléchies. -/
noncomputable def reflectedPhaseProduct (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ :=
  reflectedRowCoeff ρ * (starRingEnd ℂ) (reflectedRowCoeff (reflectConjZero ρ))

/-- Le plancher est exactement `2 (‖z‖ - Re z)` pour `z` le produit de phase. -/
theorem reflectedFloor_eq_norm_sub_re (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedFloor ρ = 2 * (‖reflectedPhaseProduct ρ‖ - (reflectedPhaseProduct ρ).re) := by
  have hsq : Real.sqrt (reflectedCoeffA ρ * reflectedCoeffB ρ)
      = ‖reflectedPhaseProduct ρ‖ := by
    unfold reflectedCoeffA reflectedCoeffB reflectedPhaseProduct
    rw [norm_mul, Complex.norm_conj,
      show ‖reflectedRowCoeff ρ‖ ^ 2 * ‖reflectedRowCoeff (reflectConjZero ρ)‖ ^ 2
        = (‖reflectedRowCoeff ρ‖ * ‖reflectedRowCoeff (reflectConjZero ρ)‖) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  unfold reflectedFloor reflectedCoeffC reflectedPhaseProduct at *
  rw [hsq]
  ring

/-- **`reflectedFloor_pos_of_phase_product_im_ne_zero`.**  Si le produit de phase des deux
amplitudes n'est pas réel, le plancher est strictement positif. -/
theorem reflectedFloor_pos_of_phase_product_im_ne_zero
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (h : (reflectedPhaseProduct ρ).im ≠ 0) :
    0 < reflectedFloor ρ := by
  rw [reflectedFloor_eq_norm_sub_re]
  have := norm_mul_sub_re_pos_of_cross_im_ne_zero h
  linarith

/-! ## BGC-3 — le calcul exact de la partie imaginaire -/

/-- Le produit des deux facteurs de pôles de Perron, `u · conj v`. -/
noncomputable def reflectedPoleProduct (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ :=
  ((ρ : ℂ) * ((ρ : ℂ) + 1)) *
    (starRingEnd ℂ)
      (((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) *
        (((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) + 1))

/-- **L'identité de phase exacte.**  `Im (u conj v) = 2 γ (2β-1) (β² - β - γ² - 1)`. -/
theorem im_reflectedPoleProduct (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (reflectedPoleProduct ρ).im
      = 2 * (ρ : ℂ).im * (2 * (ρ : ℂ).re - 1) *
          ((ρ : ℂ).re ^ 2 - (ρ : ℂ).re - (ρ : ℂ).im ^ 2 - 1) := by
  unfold reflectedPoleProduct
  rw [reflectConjZero_coe]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Dans la bande critique le dernier facteur est strictement négatif : il ne peut jamais
annuler le produit. -/
theorem reflectedPoleProduct_last_factor_neg (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (ρ : ℂ).re ^ 2 - (ρ : ℂ).re - (ρ : ℂ).im ^ 2 - 1 < 0 := by
  obtain ⟨hlo, hhi⟩ := isNontrivialZetaZero_re_mem_Ioo ρ.property
  nlinarith [sq_nonneg ((ρ : ℂ).im), sq_nonneg ((ρ : ℂ).re - 1 / 2)]

/-- Hors ligne, la partie imaginaire du produit de pôles est non nulle.  La hauteur non nulle
est fournie INCONDITIONNELLEMENT par `nontrivial_zeta_zero_im_ne_zero` : ce verrou n'est pas
masqué, il est déjà acquis dans le corpus. -/
theorem im_reflectedPoleProduct_ne_zero
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (reflectedPoleProduct ρ).im ≠ 0 := by
  rw [im_reflectedPoleProduct]
  have him : (ρ : ℂ).im ≠ 0 := nontrivial_zeta_zero_im_ne_zero ρ.property
  have hbeta : 2 * (ρ : ℂ).re - 1 ≠ 0 := by
    intro h; apply hoff; linarith
  have hlast := reflectedPoleProduct_last_factor_neg ρ
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero him) hbeta) (ne_of_lt hlast)

/-! ## BGC-4 — transport du produit de pôles au produit de phase -/

/-- Le produit de phase est le quotient d'un réel strictement positif par le produit de
pôles. -/
theorem reflectedPhaseProduct_eq_div (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedPhaseProduct ρ
      = ((zetaZeroMultiplicity (ρ : ℂ) : ℂ) *
          (zetaZeroMultiplicity ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) : ℂ))
        / reflectedPoleProduct ρ := by
  have hu : (ρ : ℂ) * ((ρ : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (nontrivialZero_ne_zero ρ) (nontrivialZero_add_one_ne_zero ρ)
  have hv : ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) *
      (((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (nontrivialZero_ne_zero (reflectConjZero ρ))
      (nontrivialZero_add_one_ne_zero (reflectConjZero ρ))
  unfold reflectedPhaseProduct reflectedRowCoeff reflectedPoleProduct
  rw [map_div₀, map_neg, Complex.conj_natCast]
  field_simp

/-- **Hors ligne, le produit de phase n'est pas réel.** -/
theorem im_reflectedPhaseProduct_ne_zero
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (reflectedPhaseProduct ρ).im ≠ 0 := by
  have hpole := im_reflectedPoleProduct_ne_zero ρ hoff
  have hpne : reflectedPoleProduct ρ ≠ 0 := by
    intro h; rw [h] at hpole; simp at hpole
  have hnspos : 0 < Complex.normSq (reflectedPoleProduct ρ) := Complex.normSq_pos.mpr hpne
  have hm1 : (0 : ℝ) < (zetaZeroMultiplicity (ρ : ℂ) : ℝ) := by
    exact_mod_cast zetaZeroMultiplicity_pos ρ.property.1
  have hm2 : (0 : ℝ) < (zetaZeroMultiplicity
      ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) : ℝ) := by
    exact_mod_cast zetaZeroMultiplicity_pos (reflectConjZero ρ).property.1
  rw [reflectedPhaseProduct_eq_div, Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_im, Complex.natCast_re,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, zero_div]
  -- the numerator is real, so only the `- re * im / normSq` term survives
  rw [neg_ne_zero]
  apply div_ne_zero _ (ne_of_gt hnspos)
  exact mul_ne_zero (by positivity) hpole

/-! ## BGC-5 — la conclusion, et sa portée exacte -/

/-- **`reflectedFloor_pos_of_offline`.**  Hors ligne critique, le plancher canonique du défaut
réfléchi normalisé est STRICTEMENT positif.  Inconditionnel : la hauteur non nulle vient de
`nontrivial_zeta_zero_im_ne_zero`, déjà compilé pour tout zéro non trivial. -/
theorem reflectedFloor_pos_of_offline
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    0 < reflectedFloor ρ :=
  reflectedFloor_pos_of_phase_product_im_ne_zero ρ (im_reflectedPhaseProduct_ne_zero ρ hoff)

/-- Conséquence à TOUTE échelle strictement positive, donc en particulier à toute vraie
colonne première `p n` : le carré du défaut réfléchi y est minoré par une quantité
strictement positive d'ordre critique.

**Portée.**  C'est un renforcement quantitatif de `strong_change_family_defect_proved`, qui ne
donnait qu'une colonne d'existence.  Ce n'est PAS une loi côté premier : la constante
`reflectedFloor ρ` dépend de `ρ` et n'est ici bornée inférieurement par aucune quantité
déterminée par l'histoire première.  Aucune fermeture n'en découle. -/
theorem reflectedDefect_pos_at_every_prime_column
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hoff : (ρ : ℂ).re ≠ 1 / 2) (n : ℕ) :
    0 < reflectedFloor ρ * (p n : ℝ) ∧
      reflectedFloor ρ * (p n : ℝ) ≤ ‖reflectedResidueDifference ρ (p n : ℝ)‖ ^ 2 := by
  have hp : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast (p_prime n).pos
  refine ⟨mul_pos (reflectedFloor_pos_of_offline ρ hoff) hp, ?_⟩
  rw [norm_reflectedResidueDifference_sq hp ρ]
  exact reflectedNormSqProfile_ge_floor hp ρ

end RhGap

/-!
## Axiom audit targets
-/

#print axioms RhGap.norm_mul_sub_re_pos_of_cross_im_ne_zero
#print axioms RhGap.reflectedFloor_eq_norm_sub_re
#print axioms RhGap.reflectedFloor_pos_of_phase_product_im_ne_zero
#print axioms RhGap.im_reflectedPoleProduct
#print axioms RhGap.reflectedPoleProduct_last_factor_neg
#print axioms RhGap.im_reflectedPoleProduct_ne_zero
#print axioms RhGap.reflectedPhaseProduct_eq_div
#print axioms RhGap.im_reflectedPhaseProduct_ne_zero
#print axioms RhGap.reflectedFloor_pos_of_offline
#print axioms RhGap.reflectedDefect_pos_at_every_prime_column
