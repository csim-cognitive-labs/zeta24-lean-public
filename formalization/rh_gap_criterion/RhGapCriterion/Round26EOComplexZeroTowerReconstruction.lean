/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm
import RhGapCriterion.Round26AMPrimeScaleCharacterFaithfulness
import RhGapCriterion.Round26CXTowerCarrierBridge

/-!
# Tour 10DV / Round 26-EO — reconstruction complexe de la tour, NORMALISÉE PAR ÉTAGE

Le Tour 10DU a montré que les 32 surfaces séparées sont INSUFFISANTES (leur conjonction est
habitée inconditionnellement).  Ce module revient à la formule COMPLÈTE et COMPLEXE du terme
individuel du vrai zéro, AVANT `Complex.re`, AVANT toute norme et AVANT toute sommation, et
exécute dix attaques indépendantes.

## Correctif appliqué : normalisation PAR ÉTAGE

L'étage harmonique `m` n'est PAS normalisé par la ligne globale `x^(1/2)` mais par sa
ligne propre `x^(1/(2m))`.  La primitive complexe est

```text
floorTowerPrimitive z m u = exp (-(z - 1/2) * u / m)
```

cohérente avec `towerCharacter` par construction, et le défaut `Re z − 1/2` reste explicite :
il n'est jamais supposé nul.

## Le fait dérivé, valable pour TOUT `z`

```text
floorTowerPrimitive z m (m * log P) = towerCharacter P z        (m > 0, P > 0, z quelconque)
```

L'indice `m` disparaît **pour tout `z`**, pas seulement sur la ligne critique
(`floorTowerPrimitive_at_primePower`).  Sont conservés simultanément :

```text
module ↔ Re z − 1/2      phase ↔ Im z      floor ↔ m      prime ↔ P
```

## Résultat négatif principal, compilé

Toutes ces relations valent pour un `z : ℂ` ARBITRAIRE : elles ne portent aucune zerohood.
Le défaut du carré de commutation réflexion/tour vaut exactement `P^(-2d)` — RÉEL POSITIF,
sans phase, indépendant de `γ` et de l'étage.  Aucune information de phase ne peut donc
atteindre le rapport orienté.

Aucune prémisse `Re ρ = 1/2`, `‖towerCharacter‖ = 1`, normalité, `orientedFidelity` ou RH
n'est utilisée nulle part.  `RH_FOUND = false`.
-/

open Complex

noncomputable section

namespace RhGap

/-! ## §0 — la primitive complexe NORMALISÉE PAR ÉTAGE -/

/-- Réécriture de base pour `x = exp u`. -/
theorem cpow_realExp_eq_exp (u : ℝ) (z : ℂ) :
    ((Real.exp u : ℝ) : ℂ) ^ z = Complex.exp ((u : ℂ) * z) := by
  rw [cpow_ofReal_pos_eq_exp (Real.exp_pos u), Real.log_exp]

/-- **LA PRIMITIVE DE TOUR À ÉTAGE `m`.**

`T(z, m, u) = exp(-(z − 1/2) · (u/m))` : la coordonnée logarithmique propre de l'étage `m`
est `u/m`, et la normalisation est la ligne PROPRE de l'étage, `x^(1/(2m))`.  Le défaut
`Re z − 1/2` reste explicite et n'est jamais supposé nul.

Helper purement formulaire : aucun champ, aucune hypothèse, aucune conclusion terminale. -/
def floorTowerPrimitive (z : ℂ) (m : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (((u / m : ℝ) : ℂ) * (-(z - 1 / 2)))

/-- La primitive d'étage est l'inverse du caractère d'échelle lu à la coordonnée dilatée
`u/m` : raccord exact avec `voiceScaleCharacter` du dépôt. -/
theorem floorTowerPrimitive_eq_inv_voiceScaleCharacter (z : ℂ) (m : ℕ) (u : ℝ) :
    floorTowerPrimitive z m u = (voiceScaleCharacter z (u / m))⁻¹ := by
  rw [floorTowerPrimitive, voiceScaleCharacter, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem floorTowerPrimitive_ne_zero (z : ℂ) (m : ℕ) (u : ℝ) :
    floorTowerPrimitive z m u ≠ 0 := Complex.exp_ne_zero _

/-- **LE FAIT DÉRIVÉ, POUR TOUT `z`.**  Au point premier-puissance `u = m · log P`, la
primitive d'étage devient EXACTEMENT le caractère de tour, et l'indice `m` DISPARAÎT — sans
aucune hypothèse sur `z`, en particulier sans supposer `Re z = 1/2`. -/
theorem floorTowerPrimitive_at_primePower {P : ℝ} (hP : 0 < P) (z : ℂ) {m : ℕ} (hm : 0 < m) :
    floorTowerPrimitive z m ((m : ℝ) * Real.log P) = towerCharacter P z := by
  have hmR : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [floorTowerPrimitive, mul_div_cancel_left₀ _ hmR, towerCharacter,
    cpow_ofReal_pos_eq_exp hP]

/-- **L'indice d'étage n'est pas une variable cachée** : deux étages QUELCONQUES lus chacun à
sa propre coordonnée premier-puissance donnent la MÊME valeur complexe, pour tout `z`. -/
theorem floorTowerPrimitive_floor_independent_at_primePower {P : ℝ} (hP : 0 < P) (z : ℂ)
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    floorTowerPrimitive z m ((m : ℝ) * Real.log P)
      = floorTowerPrimitive z k ((k : ℝ) * Real.log P) := by
  rw [floorTowerPrimitive_at_primePower hP z hm, floorTowerPrimitive_at_primePower hP z hk]

/-! ### Module et phase, séparés, à étage fixé -/

/-- **Le module de la primitive d'étage lit `Re z − 1/2`, l'étage `m` et l'échelle `u`.** -/
theorem norm_floorTowerPrimitive (z : ℂ) (m : ℕ) (u : ℝ) :
    ‖floorTowerPrimitive z m u‖ = Real.exp ((u / m) * (-(z.re - 1 / 2))) := by
  rw [floorTowerPrimitive, Complex.norm_exp, Complex.re_ofReal_mul]
  congr 2
  simp

/-- **La factorisation exacte module × phase, à étage fixé.**  Le module porte `Re z − 1/2`,
la phase porte `Im z` ; les deux dimensions ne se mélangent jamais. -/
theorem floorTowerPrimitive_eq_modulus_mul_phase (z : ℂ) (m : ℕ) (u : ℝ) :
    floorTowerPrimitive z m u
      = ((Real.exp ((u / m) * (-(z.re - 1 / 2))) : ℝ) : ℂ)
          * Complex.exp (((u / m) * (-z.im) : ℝ) * Complex.I) := by
  rw [floorTowerPrimitive, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im]

/-! ## §1 — la LIGNE COMPLEXE du vrai zéro, normalisée par l'étage -/

/-- **Le terme individuel du vrai zéro, COMPLEXE, à l'étage `m`, normalisé par la ligne
PROPRE de l'étage `x^(1/(2m))`.**  Réduction exacte de la formule déjà présente au dépôt. -/
def floorNormalizedZeroRow (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (m : ℕ) (u : ℝ) : ℂ :=
  nontrivialZeroResidueTerm (Real.exp (u / m)) ρ / ((Real.exp (u / (2 * m)) : ℝ) : ℂ)

/-- **La forme fermée par étage.**  Amplitude propre du membre × INVERSE de la primitive
d'étage.  Le défaut `Re ρ − 1/2` n'est jamais annulé. -/
theorem floorNormalizedZeroRow_eq (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (m : ℕ) (u : ℝ) :
    floorNormalizedZeroRow ρ m u
      = reflectedRowCoeff ρ * (floorTowerPrimitive (ρ : ℂ) m u)⁻¹ := by
  rw [floorNormalizedZeroRow, nontrivialZeroResidueTerm_eq_coeff_mul_cpow,
    cpow_realExp_eq_exp, floorTowerPrimitive, ← Complex.exp_neg, Complex.ofReal_exp,
    mul_div_assoc, ← Complex.exp_sub]
  congr 2
  push_cast
  ring

/-- **IDENTITÉ MAÎTRESSE (PRIORITÉ 1), normalisée par étage.**  Au point premier-puissance
`u = m · log P`, la ligne complexe du vrai zéro à l'étage `m` vaut

```text
amplitude propre du membre × (towerCharacter P ρ)⁻¹
```

INDÉPENDAMMENT de `m`, et sans aucune hypothèse sur `ρ`.  Une seule équation portant
simultanément : amplitude et phase propres du membre, défaut `β − 1/2`, hauteur `γ`, premier
`P`, étage `m`. -/
theorem floorNormalizedZeroRow_at_primePower
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P : ℝ} (hP : 0 < P) {m : ℕ} (hm : 0 < m) :
    floorNormalizedZeroRow ρ m ((m : ℝ) * Real.log P)
      = reflectedRowCoeff ρ * (towerCharacter P (ρ : ℂ))⁻¹ := by
  rw [floorNormalizedZeroRow_eq, floorTowerPrimitive_at_primePower hP _ hm]

/-- **Tous les étages supportés par un même premier lisent LA MÊME signature complexe
individuelle du zéro** (hypothèse C1 : VRAIE, et vraie pour tout `ρ`). -/
theorem floorNormalizedZeroRow_floor_independent_at_primePower
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P : ℝ} (hP : 0 < P) {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) :
    floorNormalizedZeroRow ρ m ((m : ℝ) * Real.log P)
      = floorNormalizedZeroRow ρ k ((k : ℝ) * Real.log P) := by
  rw [floorNormalizedZeroRow_at_primePower ρ hP hm,
    floorNormalizedZeroRow_at_primePower ρ hP hk]

/-- **ATTAQUE B — DUALITÉ EXACTE DES DEUX PARAMÉTRISATIONS.**  À l'étage `1`, la marche
spectrale jusqu'à `m · log P` est la puissance `m`-ième du pas de base ; à l'étage `m`, la
normalisation propre ramène au pas de base lui-même.  La dilatation divise l'exposant par
`m`, la marche le multiplie par `m` : les deux descriptions sont duales, pas concurrentes. -/
theorem floorOne_walk_is_power_of_floorM_step {P : ℝ} (hP : 0 < P) (z : ℂ) {m : ℕ}
    (hm : 0 < m) :
    floorTowerPrimitive z 1 ((m : ℝ) * Real.log P)
      = (floorTowerPrimitive z m ((m : ℝ) * Real.log P)) ^ m := by
  rw [floorTowerPrimitive_at_primePower hP z hm, floorTowerPrimitive,
    ← towerCharacter_pow hP]
  congr 1
  push_cast
  ring

/-- La projection réelle de 10DU se retrouve à l'étage `1` : les 32 surfaces sont bien des
ombres de la ligne complexe. -/
theorem re_floorNormalizedZeroRow_one_eq_towerMode
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (u : ℝ) :
    (floorNormalizedZeroRow ρ 1 u).re
      = towerMode ‖reflectedRowCoeff ρ‖ (ρ : ℂ).re (ρ : ℂ).im
          (Complex.arg (reflectedRowCoeff ρ)) 1 u := by
  rw [towerMode_eq_normalized_zeroRow, floorNormalizedZeroRow, Complex.div_ofReal_re]
  norm_num

/-! ## §2 — ATTAQUE A : le carré de commutation COMPLEXE réflexion / tour, par étage

On calcule le défaut EXACT, sans le remplacer par sa norme. -/

/-- **LE DÉFAUT EXACT DU CARRÉ DE COMMUTATION, à étage quelconque.**  Le rapport de la
primitive d'étage au point et à son réfléchi est un RÉEL POSITIF : il ne porte AUCUNE phase,
donc aucune information de hauteur. -/
theorem floorTowerPrimitive_reflect_ratio (z : ℂ) (m : ℕ) (u : ℝ) :
    floorTowerPrimitive z m u / floorTowerPrimitive (1 - (starRingEnd ℂ) z) m u
      = ((Real.exp ((u / m) * (-(2 * (z.re - 1 / 2)))) : ℝ) : ℂ) := by
  rw [floorTowerPrimitive, floorTowerPrimitive, ← Complex.exp_sub, Complex.ofReal_exp]
  congr 1
  apply Complex.ext <;>
    (simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]; try ring)

/-- **Au point premier-puissance, le défaut est exactement `P^(-2d)` — sans étage.** -/
theorem floorTowerPrimitive_reflect_ratio_at_primePower {P : ℝ} (hP : 0 < P) (z : ℂ)
    {m : ℕ} (hm : 0 < m) :
    floorTowerPrimitive z m ((m : ℝ) * Real.log P)
        / floorTowerPrimitive (1 - (starRingEnd ℂ) z) m ((m : ℝ) * Real.log P)
      = ((P ^ (-(2 * (z.re - 1 / 2))) : ℝ) : ℂ) := by
  have hmR : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [floorTowerPrimitive_reflect_ratio, mul_div_cancel_left₀ _ hmR,
    Real.rpow_def_of_pos hP]

/-- **A_EXACT_DEFECT est γ-LIBRE ET ÉTAGE-LIBRE.**  Deux points de MÊME position radiale, de
hauteurs quelconques, lus à des étages quelconques, portent EXACTEMENT le même défaut de
commutation : ni la hauteur ni l'étage n'y entrent. -/
theorem floorTowerPrimitive_reflect_ratio_gamma_and_floor_free {P : ℝ} (hP : 0 < P)
    {z w : ℂ} (hre : z.re = w.re) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    floorTowerPrimitive z m ((m : ℝ) * Real.log P)
        / floorTowerPrimitive (1 - (starRingEnd ℂ) z) m ((m : ℝ) * Real.log P)
      = floorTowerPrimitive w k ((k : ℝ) * Real.log P)
        / floorTowerPrimitive (1 - (starRingEnd ℂ) w) k ((k : ℝ) * Real.log P) := by
  rw [floorTowerPrimitive_reflect_ratio_at_primePower hP z hm,
    floorTowerPrimitive_reflect_ratio_at_primePower hP w hk, hre]

/-- **Le carré commute exactement SI ET SEULEMENT SI `Re z = 1/2`.**  Énoncé comme
équivalence : `Re z = 1/2` n'est jamais posé en prémisse. -/
theorem floorTowerPrimitive_reflect_ratio_eq_one_iff {P : ℝ} (hP : 1 < P) (z : ℂ)
    {m : ℕ} (hm : 0 < m) :
    floorTowerPrimitive z m ((m : ℝ) * Real.log P)
        / floorTowerPrimitive (1 - (starRingEnd ℂ) z) m ((m : ℝ) * Real.log P) = 1
      ↔ z.re = 1 / 2 := by
  have hP0 : (0 : ℝ) < P := lt_trans zero_lt_one hP
  rw [floorTowerPrimitive_reflect_ratio_at_primePower hP0 z hm]
  constructor
  · intro h
    have hr : (P ^ (-(2 * (z.re - 1 / 2))) : ℝ) = 1 := by exact_mod_cast h
    rw [Real.rpow_def_of_pos hP0, Real.exp_eq_one_iff] at hr
    have hlog : Real.log P ≠ 0 := ne_of_gt (Real.log_pos hP)
    rcases mul_eq_zero.mp hr with h' | h'
    · exact absurd h' hlog
    · linarith [neg_eq_zero.mp h']
  · intro h
    rw [h]
    norm_num

/-! ## §3 — ATTAQUE F : la paire réfléchie à MÊME hauteur, avant sommation

Même `γ` donc même fréquence ; parties réelles réfléchies donc enveloppes opposées. -/

/-- **RÉCIPROCITÉ CONJUGUÉE, à tout étage et toute échelle.** -/
theorem floorTowerPrimitive_reflect (z : ℂ) (m : ℕ) (u : ℝ) :
    floorTowerPrimitive (1 - (starRingEnd ℂ) z) m u
      = ((starRingEnd ℂ) (floorTowerPrimitive z m u))⁻¹ := by
  rw [floorTowerPrimitive, floorTowerPrimitive, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  apply Complex.ext <;>
    (simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]; try ring)

/-- **F : la paire réfléchie livre le PRODUIT, jamais le rapport.**  Inconditionnel, à tout
étage. -/
theorem floorTowerPrimitive_reflect_product (z : ℂ) (m : ℕ) (u : ℝ) :
    floorTowerPrimitive z m u
        * (starRingEnd ℂ) (floorTowerPrimitive (1 - (starRingEnd ℂ) z) m u) = 1 := by
  rw [floorTowerPrimitive_reflect, map_inv₀, Complex.conj_conj]
  exact mul_inv_cancel₀ (floorTowerPrimitive_ne_zero z m u)

/-! ## §4 — ATTAQUE E : deux échelles premières, et le contrôle négatif obligatoire -/

/-- **E : la structure première est LOAD-BEARING.**  Si un point et son réfléchi portaient la
même primitive de tour à DEUX échelles premières distinctes (à l'étage `1`), ils seraient LE
MÊME point, ce qui équivaut à `Re z = 1/2`.

L'hypothèse n'est PAS produite par ce tour : c'est la mise en place de
`voiceScaleCharacter_two_prime_scales_injective` sur la paire réfléchie. -/
theorem two_prime_scale_agreement_reflect_forces_critical {a b : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hab : a ≠ b) (z : ℂ)
    (h₁ : floorTowerPrimitive z 1 (Real.log a)
      = floorTowerPrimitive (1 - (starRingEnd ℂ) z) 1 (Real.log a))
    (h₂ : floorTowerPrimitive z 1 (Real.log b)
      = floorTowerPrimitive (1 - (starRingEnd ℂ) z) 1 (Real.log b)) :
    z.re = 1 / 2 := by
  have hcast : ∀ w : ℂ, ∀ u : ℝ,
      floorTowerPrimitive w 1 u = (voiceScaleCharacter w u)⁻¹ := by
    intro w u
    rw [floorTowerPrimitive_eq_inv_voiceScaleCharacter w 1 u]
    norm_num
  rw [hcast, hcast] at h₁ h₂
  have h₁' : voiceScaleCharacter z (Real.log a)
      = voiceScaleCharacter (1 - (starRingEnd ℂ) z) (Real.log a) :=
    inv_injective h₁
  have h₂' : voiceScaleCharacter z (Real.log b)
      = voiceScaleCharacter (1 - (starRingEnd ℂ) z) (Real.log b) :=
    inv_injective h₂
  have heq : z = 1 - (starRingEnd ℂ) z :=
    voiceScaleCharacter_two_prime_scales_injective ha hb hab h₁' h₂'
  have hre : z.re = (1 - (starRingEnd ℂ) z).re := by rw [← heq]
  simp at hre
  linarith

/-- **CONTRÔLE NÉGATIF OBLIGATOIRE.**  Deux échelles MULTIPLICATIVEMENT DÉPENDANTES ne
suffisent pas : à `u` et `2u` on exhibe deux points DISTINCTS portant la même primitive.
La rigidité de `two_prime_scales` vient bien de la factorisation unique, non de la
répétition d'échelles. -/
theorem two_dependent_scales_not_faithful {u : ℝ} (hu : 0 < u) :
    ∃ z w : ℂ, z ≠ w
      ∧ floorTowerPrimitive z 1 u = floorTowerPrimitive w 1 u
      ∧ floorTowerPrimitive z 1 (2 * u) = floorTowerPrimitive w 1 (2 * u) := by
  refine ⟨0, (2 * Real.pi / u : ℝ) * Complex.I, ?_, ?_, ?_⟩
  · intro h
    have him : (2 * Real.pi / u : ℝ) = 0 := by
      have hh : ((2 * Real.pi / u : ℝ) * Complex.I).im = (0 : ℂ).im := by rw [← h]
      simpa using hh
    have hpos : (0 : ℝ) < 2 * Real.pi / u := by positivity
    exact absurd him hpos.ne'
  · rw [floorTowerPrimitive, floorTowerPrimitive, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    push_cast
    field_simp
    ring
  · rw [floorTowerPrimitive, floorTowerPrimitive, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨2, ?_⟩
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    push_cast
    field_simp
    ring

/-! ## §5 — ATTAQUE I : réplique différentielle vrai zéro / point complexe arbitraire -/

/-- **LA ZEROHOOD S'ANNULE DANS LE QUOTIENT DE RETOUR.**  Le rapport de la ligne complexe à
deux échelles est exactement un rapport de primitives d'étage : l'amplitude propre du membre
— l'UNIQUE donnée qui consomme la zerohood — disparaît.

C'est le diagnostic exact du tour : tout ce que les 32 surfaces manipulent est un quotient,
donc zerohood-libre. -/
theorem floorNormalizedZeroRow_return_quotient
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (m : ℕ) (u v : ℝ) :
    floorNormalizedZeroRow ρ m u / floorNormalizedZeroRow ρ m v
      = floorTowerPrimitive (ρ : ℂ) m v / floorTowerPrimitive (ρ : ℂ) m u := by
  have hC := reflectedRowCoeff_ne_zero ρ
  have hu := floorTowerPrimitive_ne_zero (ρ : ℂ) m u
  have hv := floorTowerPrimitive_ne_zero (ρ : ℂ) m v
  rw [floorNormalizedZeroRow_eq, floorNormalizedZeroRow_eq]
  field_simp

/-- **LE CONTRE-MODÈLE DIFFÉRENTIEL, COMPILÉ.**  Toutes les relations complexes établies
ci-dessus — disparition de l'étage au point premier-puissance, dualité des paramétrisations,
réciprocité réfléchie, quotient de retour — valent pour un `z : ℂ` ARBITRAIRE, sans aucune
zerohood.  Elles ne peuvent donc pas, à elles seules, forcer `Re z = 1/2`. -/
theorem all_floor_tower_relations_hold_for_arbitrary_point (z : ℂ) :
    (∀ (P : ℝ) (_ : 0 < P) (m : ℕ) (_ : 0 < m),
        floorTowerPrimitive z m ((m : ℝ) * Real.log P) = towerCharacter P z)
      ∧ (∀ (m : ℕ) (u : ℝ), floorTowerPrimitive z m u
          * (starRingEnd ℂ) (floorTowerPrimitive (1 - (starRingEnd ℂ) z) m u) = 1)
      ∧ (∀ (m : ℕ) (u v : ℝ), floorTowerPrimitive z m u * floorTowerPrimitive z m v
          = floorTowerPrimitive z m (u + v)) := by
  refine ⟨fun P hP m hm => floorTowerPrimitive_at_primePower hP z hm,
    fun m u => floorTowerPrimitive_reflect_product z m u, ?_⟩
  intro m u v
  rw [floorTowerPrimitive, floorTowerPrimitive, floorTowerPrimitive, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **ATTAQUE D — la déformation hors ligne SURVIT à toutes ces relations.**  Pour tout défaut
`d ≠ 0` et toute hauteur `γ` fixée, le point `1/2 + d + iγ` satisfait la TOTALITÉ des
relations complexes ci-dessus tout en étant hors de la ligne critique.

`OFFLINE_DEFORMATION_SURVIVES_ALL_RELATIONS = true`. -/
theorem offline_deformation_survives_all_floor_relations (d γ : ℝ) (hd : d ≠ 0) :
    ∃ z : ℂ, z.re ≠ 1 / 2 ∧ z.im = γ
      ∧ ((∀ (P : ℝ) (_ : 0 < P) (m : ℕ) (_ : 0 < m),
            floorTowerPrimitive z m ((m : ℝ) * Real.log P) = towerCharacter P z)
        ∧ (∀ (m : ℕ) (u : ℝ), floorTowerPrimitive z m u
            * (starRingEnd ℂ) (floorTowerPrimitive (1 - (starRingEnd ℂ) z) m u) = 1)
        ∧ (∀ (m : ℕ) (u v : ℝ), floorTowerPrimitive z m u * floorTowerPrimitive z m v
            = floorTowerPrimitive z m (u + v))) := by
  refine ⟨⟨1 / 2 + d, γ⟩, ?_, rfl, all_floor_tower_relations_hold_for_arbitrary_point _⟩
  intro h
  exact hd (by simpa using h)

/-! ## §6 — ATTAQUE H : cycles multiples, plusieurs blocs premiers -/

/-- **Les cycles multiples ne se sur-déterminent pas.**  Pour tout défaut et toute base
`P > 0`, le défaut de commutation `P^(-2d)` est réalisé SIMULTANÉMENT par le même `d` : deux
blocs premiers distincts n'imposent jamais deux valeurs incompatibles.  La sous-piste
« plusieurs cycles grammaticaux » est fermée. -/
theorem multiple_prime_cycles_are_simultaneously_consistent (z : ℂ) {m : ℕ} (hm : 0 < m) :
    ∀ P : ℝ, 0 < P →
      floorTowerPrimitive z m ((m : ℝ) * Real.log P)
          / floorTowerPrimitive (1 - (starRingEnd ℂ) z) m ((m : ℝ) * Real.log P)
        = ((P ^ (-(2 * (z.re - 1 / 2))) : ℝ) : ℂ) :=
  fun _P hP => floorTowerPrimitive_reflect_ratio_at_primePower hP z hm

/-- Deux blocs distincts portent EXACTEMENT la même information `d`, jamais deux informations
indépendantes : chaque défaut vaut `1` sous la même condition. -/
theorem two_block_defects_carry_the_same_information {P : ℝ} (hP : 0 < P) (z : ℂ) :
    ((P ^ (-(2 * (z.re - 1 / 2))) : ℝ) : ℂ) = 1 ↔ z.re = 1 / 2 ∨ P = 1 := by
  constructor
  · intro h
    have hr : (P ^ (-(2 * (z.re - 1 / 2))) : ℝ) = 1 := by exact_mod_cast h
    rw [Real.rpow_def_of_pos hP, Real.exp_eq_one_iff] at hr
    rcases mul_eq_zero.mp hr with h' | h'
    · refine Or.inr ?_
      have hlp := Real.exp_log hP
      rw [h'] at hlp
      simpa using hlp.symm
    · exact Or.inl (by linarith [neg_eq_zero.mp h'])
  · rintro (h | h)
    · rw [h]; norm_num
    · rw [h]; norm_num

/-! ## §7 — ATTAQUE J : ce que les 32 projections ont détruit -/

/-- **RECONSTRUCTION.**  L'entrée `(0,1)` du transport opératoriel de 10DS EST l'identité
maîtresse au bloc certifié `[2,4)`, à l'étage `1` : le quotient de retour de la ligne complexe
entre les échelles `log p₂` et `log p₄`. -/
theorem trueZeroReflectedCrossTransport_from_floorNormalizedZeroRow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    TrueZeroReflectedCrossTransport (ρ : ℂ) 0 1
      = floorNormalizedZeroRow ρ 1 (Real.log (p 2 : ℝ))
          / floorNormalizedZeroRow ρ 1 (Real.log (p 4 : ℝ)) := by
  rw [floorNormalizedZeroRow_return_quotient ρ 1, TrueZeroReflectedCrossTransport]
  simp only [Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.of_apply]
  rw [floorTowerPrimitive, floorTowerPrimitive, ← Complex.exp_sub, towerCharacter,
    crossBlockRatio, cpow_ofReal_pos_eq_exp (div_pos (p_pos_real 4) (p_pos_real 2))]
  congr 1
  rw [Real.log_div (p_pos_real 4).ne' (p_pos_real 2).ne']
  push_cast
  ring

/-- **LA RELATION PERDUE, énoncée.**  Les 32 surfaces ne conservent l'identité maîtresse
qu'à `P = p₄/p₂` et `m = 1`.  L'identité complète relie TOUT étage `m` et TOUT premier `P` au
MÊME couple `(β, γ)` par la MÊME amplitude de membre — c'est cette quantification croisée qui
est détruite par la séparation en champs indépendants. -/
theorem master_identity_couples_all_floors_and_primes
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ∀ (P : ℝ) (_ : 0 < P) (m : ℕ) (_ : 0 < m),
      floorNormalizedZeroRow ρ m ((m : ℝ) * Real.log P)
        = reflectedRowCoeff ρ * (towerCharacter P (ρ : ℂ))⁻¹ :=
  fun _P hP _m hm => floorNormalizedZeroRow_at_primePower ρ hP hm

/-! ## §8 — le verdict exact du tour -/

/-- **LE DIAGNOSTIC DU TOUR, en un seul énoncé compilé.**

1. au point premier-puissance, l'étage `m` disparaît POUR TOUT `z` ;
2. module et phase restent séparés : `Re z − 1/2` d'un côté, `Im z` de l'autre ;
3. le défaut du carré de commutation est un RÉEL positif, γ-libre et étage-libre ;
4. il vaut `1` exactement sur la ligne critique ;
5. et la réflexion ne livre que le PRODUIT, jamais le rapport.

Aucune hypothèse `Re z = 1/2`, `‖towerCharacter‖ = 1`, normalité, fidélité orientée ou RH. -/
theorem tour10DV_exact_diagnosis {P : ℝ} (hP : 1 < P) (z : ℂ) {m : ℕ} (hm : 0 < m) :
    floorTowerPrimitive z m ((m : ℝ) * Real.log P) = towerCharacter P z
      ∧ ‖floorTowerPrimitive z m ((m : ℝ) * Real.log P)‖
          = Real.exp (Real.log P * (-(z.re - 1 / 2)))
      ∧ floorTowerPrimitive z m ((m : ℝ) * Real.log P)
          / floorTowerPrimitive (1 - (starRingEnd ℂ) z) m ((m : ℝ) * Real.log P)
          = ((P ^ (-(2 * (z.re - 1 / 2))) : ℝ) : ℂ)
      ∧ (floorTowerPrimitive z m ((m : ℝ) * Real.log P)
            / floorTowerPrimitive (1 - (starRingEnd ℂ) z) m ((m : ℝ) * Real.log P) = 1
          ↔ z.re = 1 / 2)
      ∧ (∀ u : ℝ, floorTowerPrimitive z m u
          * (starRingEnd ℂ) (floorTowerPrimitive (1 - (starRingEnd ℂ) z) m u) = 1) := by
  have hP0 : (0 : ℝ) < P := lt_trans zero_lt_one hP
  have hmR : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨floorTowerPrimitive_at_primePower hP0 z hm, ?_,
    floorTowerPrimitive_reflect_ratio_at_primePower hP0 z hm,
    floorTowerPrimitive_reflect_ratio_eq_one_iff hP z hm,
    fun u => floorTowerPrimitive_reflect_product z m u⟩
  rw [norm_floorTowerPrimitive, mul_div_cancel_left₀ _ hmR]

end RhGap

section Certification

#check RhGap.floorTowerPrimitive
#check RhGap.floorNormalizedZeroRow
#check @RhGap.floorTowerPrimitive_at_primePower
#check @RhGap.floorTowerPrimitive_floor_independent_at_primePower
#check @RhGap.norm_floorTowerPrimitive
#check @RhGap.floorTowerPrimitive_eq_modulus_mul_phase
#check @RhGap.floorNormalizedZeroRow_eq
#check @RhGap.floorNormalizedZeroRow_at_primePower
#check @RhGap.floorNormalizedZeroRow_floor_independent_at_primePower
#check @RhGap.floorOne_walk_is_power_of_floorM_step
#check @RhGap.re_floorNormalizedZeroRow_one_eq_towerMode
#check @RhGap.floorTowerPrimitive_reflect_ratio_at_primePower
#check @RhGap.floorTowerPrimitive_reflect_ratio_gamma_and_floor_free
#check @RhGap.floorTowerPrimitive_reflect_ratio_eq_one_iff
#check @RhGap.floorTowerPrimitive_reflect_product
#check @RhGap.two_prime_scale_agreement_reflect_forces_critical
#check @RhGap.two_dependent_scales_not_faithful
#check @RhGap.floorNormalizedZeroRow_return_quotient
#check @RhGap.all_floor_tower_relations_hold_for_arbitrary_point
#check @RhGap.offline_deformation_survives_all_floor_relations
#check @RhGap.trueZeroReflectedCrossTransport_from_floorNormalizedZeroRow
#check @RhGap.tour10DV_exact_diagnosis

#print axioms RhGap.floorTowerPrimitive_at_primePower
#print axioms RhGap.floorNormalizedZeroRow_at_primePower
#print axioms RhGap.floorTowerPrimitive_reflect_ratio_at_primePower
#print axioms RhGap.all_floor_tower_relations_hold_for_arbitrary_point
#print axioms RhGap.offline_deformation_survives_all_floor_relations
#print axioms RhGap.tour10DV_exact_diagnosis

end Certification
