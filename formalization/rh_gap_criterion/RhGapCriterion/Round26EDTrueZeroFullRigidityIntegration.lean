/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EATrueZeroGrammarHolonomyTarget
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm
import RhGapCriterion.Round26DRReflectedPairEnergy
import RhGapCriterion.ExplicitFormulaBridge

/-!
# Tour 10DJ / Round 26-ED — expérience terminale INTÉGRÉE du transport de vrai zéro

Module d'intégration UNIQUE. Aucun nouvel objet abstrait, aucun budget, aucune nouvelle
reformulation de RH, aucune borne asymptotique ajoutée pour faire compiler un raccord.

Tous les objets déjà compilés susceptibles de porter la rigidité RH sont instanciés
SIMULTANÉMENT sur les MÊMES données `(ρ, M, N, p M, p N, m)` :

```text
§1  Zρ, Cρ, Returnρ, Grammar, QReturnρ        (AV + DH + DF + DN)
§2  matrice de compatibilité                   (A..G du protocole)
§3  étages p^m et formule explicite            (DH + ExplicitFormulaBridge)
§4  réflexion et énergie réfléchie             (DH + DN + DR)
§5  instanciation de IntrinsicZeroTransportCore et de la cible EA
§6  cas CRITICAL / OFF-LINE simultanés, y compris la décomposition de Chebyshev
§7  contre-modèles : ce qui est identité algébrique et ce qui ne l'est pas
```

**Résultat central.** Le carrier canonique `IntrinsicZeroTransportCore` EST constructible
depuis le vrai zéro (`trueZeroCarrier`, §5), et la soudure de module à la tour harmonique
`RealizesHarmonicTowerModulus` est PROUVÉE inconditionnellement. La seule clause restante
de `TrueZeroPrimePowerIntervalRealization` — la réalisation de l'holonomie première À PHASE
UNITAIRE PRÈS — est démontrée ici exactement équivalente à `Re ρ = 1/2`
(`trueZeroCarrier_realizesPrimeHolonomy_iff`). La flèche manquante est donc localisée dans
un unique conjoint, et n'est pas une borne à ajouter.

**Cause structurelle, prouvée et non postulée.** Le coefficient canonique de provenance
`Cρ = reflectedRowCoeff ρ` — SEUL point de toute la chaîne où `IsNontrivialZetaZero ρ`
intervient réellement, via `zetaZeroMultiplicity` — s'annule exactement dans le quotient de
retour (`trueZeroReturnTransport_eq`). Tout ce qui vit en aval est une fonction de la
VALEUR `(ρ : ℂ)` seule : §7 le certifie en rejouant l'intégralité du système sur un point
arbitraire du plan.

`RIEMANN_HYPOTHESIS_PROVED = false`.
-/

open Complex Finset ArithmeticFunction
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ## §1 — L'objet intégré unique

`Zρ(x) = nontrivialZeroResidueTerm x ρ / x^(1/2)`, puis le quotient de retour entre deux
positions premières, puis la grammaire télescopée, puis le bloc `Q`. -/

/-- **`Zρ`** — la ligne de Perron du VRAI zéro, recentrée sur la ligne critique. Aucun
coefficient n'est supprimé. -/
noncomputable def centeredTrueZeroRow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (x : ℝ) : ℂ :=
  nontrivialZeroResidueTerm x ρ / (x : ℂ) ^ ((1 : ℂ) / 2)

/-- **A — forme fermée de `Zρ`**, dérivée de
`Round26AV.nontrivialZeroResidueTerm_eq_coeff_mul_cpow`. Le coefficient canonique
`Cρ = reflectedRowCoeff ρ` est CONSERVÉ. -/
theorem centeredTrueZeroRow_eq {x : ℝ} (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    centeredTrueZeroRow ρ x = reflectedRowCoeff ρ * (x : ℂ) ^ ((ρ : ℂ) - 1 / 2) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [centeredTrueZeroRow, nontrivialZeroResidueTerm_eq_coeff_mul_cpow,
    Complex.cpow_sub _ _ hx0, mul_div_assoc]

/-- Au point de base `x = 1`, la ligne centrée vaut exactement le coefficient canonique de
provenance `Cρ`. -/
theorem centeredTrueZeroRow_one (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    centeredTrueZeroRow ρ 1 = reflectedRowCoeff ρ := by
  rw [centeredTrueZeroRow_eq one_pos]
  simp

/-- **A — non-dégénérescence.** `Cρ ≠ 0` par `Round26AV.reflectedRowCoeff_ne_zero`. -/
theorem centeredTrueZeroRow_ne_zero {x : ℝ} (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : centeredTrueZeroRow ρ x ≠ 0 := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [centeredTrueZeroRow_eq hx]
  refine mul_ne_zero (reflectedRowCoeff_ne_zero ρ) ?_
  simp [Complex.cpow_eq_zero_iff, hx0]

/-- **`Returnρ(M,N)`** — le quotient de retour entre deux positions premières de la MÊME
ligne de vrai zéro. -/
noncomputable def trueZeroReturnTransport
    (M N : ℕ) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ :=
  centeredTrueZeroRow ρ (p M : ℝ) / centeredTrueZeroRow ρ (p N : ℝ)

/-- **LE TEST PRINCIPAL.**

Le coefficient canonique de provenance `Cρ` s'annule exactement dans le quotient de retour,
et ce qui reste est EXACTEMENT le caractère de tour harmonique de `Round26DH`. La preuve
consomme `reflectedRowCoeff_ne_zero` : la simplification est légitime, la définition n'est
pas rendue triviale.

C'est aussi le certificat de ZEROHOOD-FREEDOM : le membre de droite est défini pour tout
point du plan. -/
theorem trueZeroReturnTransport_eq (M N : ℕ)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    trueZeroReturnTransport M N ρ
      = towerCharacter ((p N : ℝ) / (p M : ℝ)) (ρ : ℂ) := by
  have hM : (0 : ℝ) < (p M : ℝ) := p_pos_real M
  have hN : (0 : ℝ) < (p N : ℝ) := p_pos_real N
  have hMc : ((p M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hNc : ((p N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : reflectedRowCoeff ρ ≠ 0 := reflectedRowCoeff_ne_zero ρ
  have hMn : p M ≠ 0 := (p_prime M).ne_zero
  have hNn : p N ≠ 0 := (p_prime N).ne_zero
  have hA : ((p M : ℝ) : ℂ) ^ ((ρ : ℂ) - 1 / 2) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, hMn]
  have hB : ((p N : ℝ) : ℂ) ^ ((ρ : ℂ) - 1 / 2) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, hNn]
  rw [trueZeroReturnTransport, centeredTrueZeroRow_eq hM, centeredTrueZeroRow_eq hN,
    towerCharacter_div hN hM]
  unfold towerCharacter
  rw [Complex.cpow_neg, Complex.cpow_neg, inv_div_inv]
  field_simp

/-- Le transport de retour ne dépend plus que de la VALEUR `(ρ : ℂ)`. -/
theorem trueZeroReturnTransport_factors_through_value (M N : ℕ)
    (ρ ρ' : {ρ : ℂ // IsNontrivialZetaZero ρ}) (h : (ρ : ℂ) = (ρ' : ℂ)) :
    trueZeroReturnTransport M N ρ = trueZeroReturnTransport M N ρ' := by
  rw [trueZeroReturnTransport_eq, trueZeroReturnTransport_eq, h]

/-- **`QReturnρ(M,N)`** — la grammaire télescopée de `Round26DF` appliquée au vrai transport
de retour. -/
noncomputable def trueZeroQReturn
    (M N : ℕ) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ :=
  ((∏ n ∈ Finset.Ico M N, (1 - 2 * cross n) : ℝ) : ℂ) * trueZeroReturnTransport M N ρ

/-- **LA SOUDURE COMPLÈTE** :
`VRAI ZÉRO → ligne de Perron → ligne centrée → quotient de retour → tour harmonique
→ holonomie grammaticale → bloc Q`.

Ce n'est PAS une propriété supposée sur `Q` : le membre de gauche est construit depuis le
résidu de Perron du vrai zéro et le produit grammatical, et l'égalité est obtenue par
composition avec `Round26DF.prod_one_sub_two_cross` et `Round26DN.twistedTower_ratio`. -/
theorem trueZeroQReturn_eq {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    trueZeroQReturn M N ρ
      = twistedTowerCharacter N (ρ : ℂ) / twistedTowerCharacter M (ρ : ℂ) := by
  rw [trueZeroQReturn, trueZeroReturnTransport_eq, twistedTower_ratio,
    prod_one_sub_two_cross hM hMN]

theorem trueZeroQReturn_ne_zero {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : trueZeroQReturn M N ρ ≠ 0 := by
  rw [trueZeroQReturn_eq hM hMN]
  exact div_ne_zero (twistedTowerCharacter_ne_zero N _) (twistedTowerCharacter_ne_zero M _)

/-! ## §2 — Matrice de compatibilité : tous les objets sur les MÊMES données

Chaque item du protocole (A..G) est instancié sur `(ρ, M, N)` et relié aux autres par un
théorème DÉJÀ COMPILÉ, cité explicitement. -/

/-- **B/C/D simultanés — le module.** `‖QReturnρ‖` ne lit que le défaut horizontal : la
grammaire télescopée, de module `1` par `Round26DF.abs_prod_one_sub_two_cross`, y est
invisible (`Round26DN.norm_twistedTower_ratio`). -/
theorem norm_trueZeroQReturn {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ‖trueZeroQReturn M N ρ‖
      = ((p N : ℝ) / (p M : ℝ)) ^ (-((ρ : ℂ).re - 1 / 2)) := by
  rw [trueZeroQReturn_eq hM hMN, norm_twistedTower_ratio]

/-- **D — le facteur grammatical du bloc, sur les mêmes données.** Il est exactement
`σ M · σ N`, de valeur absolue `1`, et il n'intervient jamais dans le module. -/
theorem trueZeroQReturn_grammar_factor {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    (∏ n ∈ Finset.Ico M N, (1 - 2 * cross n)) = sigma M * sigma N
      ∧ |∏ n ∈ Finset.Ico M N, (1 - 2 * cross n)| = 1 :=
  ⟨prod_one_sub_two_cross hM hMN, abs_prod_one_sub_two_cross hM hMN⟩

/-- **B — module/phase sur les mêmes données.** Le retour se sépare exactement en
(module = défaut horizontal) × (phase = hauteur), par
`Round26DH.towerCharacter_eq_modulus_mul_phase`. -/
theorem trueZeroReturnTransport_modulus_phase (M N : ℕ)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    trueZeroReturnTransport M N ρ
      = ((((p N : ℝ) / (p M : ℝ)) ^ (-((ρ : ℂ).re - 1 / 2)) : ℝ) : ℂ)
          * Complex.exp (-((ρ : ℂ).im * Real.log ((p N : ℝ) / (p M : ℝ))) * Complex.I) := by
  rw [trueZeroReturnTransport_eq,
    towerCharacter_eq_modulus_mul_phase (div_pos (p_pos_real N) (p_pos_real M))]

/-- **C — la transition adjacente, sur les mêmes données.** Le pas `n → n+1` du bloc est
exactement le canal grammatical `1 - 2·cross n` fois le retour adjacent
(`Round26DN.twistedTowerCharacter_succ`). -/
theorem trueZeroQReturn_adjacent_step {n : ℕ} (hn : 2 ≤ n)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    twistedTowerCharacter (n + 1) (ρ : ℂ)
      = ((1 - 2 * cross n : ℝ) : ℂ) * trueZeroReturnTransport n (n + 1) ρ
          * twistedTowerCharacter n (ρ : ℂ) := by
  rw [trueZeroReturnTransport_eq]
  exact twistedTowerCharacter_succ hn (ρ : ℂ)

/-! ## §3 — Étages `p^m` et raccord à la formule explicite -/

/-- La ligne centrée du vrai zéro, spécialisée à l'étage `x = p^m` : la rigidité entière
`u = m·log p` du côté premier devient l'indice harmonique du côté spectral
(`Round26DH.towerCharacter_pow`). -/
theorem centeredTrueZeroRow_primePow (n m : ℕ)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    centeredTrueZeroRow ρ ((p n : ℝ) ^ m)
      = reflectedRowCoeff ρ * ((towerCharacter (p n : ℝ) (ρ : ℂ)) ^ m)⁻¹ := by
  have hp0 : (0 : ℝ) < (p n : ℝ) := p_pos_real n
  have hPm : (0 : ℝ) < (p n : ℝ) ^ m := pow_pos hp0 m
  have hX : ((((p n : ℝ) ^ m : ℝ)) : ℂ) ^ ((ρ : ℂ) - 1 / 2)
      = ((towerCharacter (p n : ℝ) (ρ : ℂ)) ^ m)⁻¹ := by
    rw [← towerCharacter_pow hp0, cpow_ofReal_pos_eq_exp hPm, ← Complex.exp_neg]
    congr 1
    rw [Real.log_pow]
    push_cast
    ring
  rw [centeredTrueZeroRow_eq hPm, hX]

/-- **F — les étages sont réellement transportés.** Le quotient entre l'étage de base et
l'étage `m` de la MÊME ligne de vrai zéro est exactement la puissance `m`-ième du caractère
de tour. C'est la structure d'intervalle de puissances de premiers que `Round26EA`
annonçait sans la réaliser. -/
theorem trueZeroLevelReturn (n m : ℕ) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    centeredTrueZeroRow ρ 1 / centeredTrueZeroRow ρ ((p n : ℝ) ^ m)
      = (towerCharacter (p n : ℝ) (ρ : ℂ)) ^ m := by
  have hp0 : (0 : ℝ) < (p n : ℝ) := p_pos_real n
  have hc : reflectedRowCoeff ρ ≠ 0 := reflectedRowCoeff_ne_zero ρ
  have hY : (towerCharacter (p n : ℝ) (ρ : ℂ)) ^ m ≠ 0 :=
    pow_ne_zero _ (towerCharacter_ne_zero hp0 _)
  rw [centeredTrueZeroRow_one, centeredTrueZeroRow_primePow]
  field_simp

/-- Module de l'étage `m` : le défaut horizontal y est amplifié LINÉAIREMENT en `m`
(`Round26DH.norm_towerCharacter_pow`). -/
theorem norm_trueZeroLevelReturn (n m : ℕ) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ‖centeredTrueZeroRow ρ 1 / centeredTrueZeroRow ρ ((p n : ℝ) ^ m)‖
      = (p n : ℝ) ^ (-((m : ℝ) * ((ρ : ℂ).re - 1 / 2))) := by
  rw [trueZeroLevelReturn, norm_towerCharacter_pow (p_pos_real n)]

/-- Le point `p n ^ m` (`m ≠ 0`) est un point du support de von Mangoldt, de poids
`log (p n)`. -/
theorem vonMangoldt_p_pow {n m : ℕ} (hm : m ≠ 0) :
    ArithmeticFunction.vonMangoldt ((p n) ^ m) = Real.log (p n : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hm,
    ArithmeticFunction.vonMangoldt_apply_prime (p_prime n)]

/-- Le poids atomique de `ExplicitFormulaBridge` sur l'étage `p^m` vaut exactement `1/m` :
l'indice harmonique de l'étage, celui-là même que `trueZeroLevelReturn` produit en exposant
du caractère de tour. -/
theorem primePowerWeight_p_pow {n m : ℕ} (hm : m ≠ 0) :
    primePowerWeight ((p n) ^ m) = 1 / (m : ℝ) := by
  have hpRpos : (0 : ℝ) < ((p n : ℕ) : ℝ) := p_pos_real n
  have hpRne : ((p n : ℕ) : ℝ) ≠ 1 := by exact_mod_cast (p_prime n).ne_one
  have hlog : Real.log ((p n : ℕ) : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hpRpos hpRne
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold primePowerWeight
  rw [vonMangoldt_p_pow hm]
  push_cast
  rw [Real.log_pow]
  field_simp

/-- **F — le raccord exact `PRIME_POWER_INTERVAL`, sans hypothèse asymptotique.**

Sur le vrai support arithmétique `p^m` de la formule explicite, quatre faits déjà compilés
valent simultanément sur les mêmes données :

* le retour de la ligne de vrai zéro y vaut `q(p n, ρ)^m` ;
* le poids de von Mangoldt y vaut `log (p n)` ;
* le poids atomique de Riemann y vaut `1/m` (l'indice harmonique de l'étage) ;
* la relation `log · poids = Λ` de `ExplicitFormulaBridge.log_mul_primePowerWeight` y est
  vérifiée.

La structure d'étages annoncée par `Round26EA` existe donc réellement dans les objets
historiques du dépôt. -/
theorem trueZeroPrimePowerIntervalWeld (n m : ℕ) (hm : m ≠ 0)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    centeredTrueZeroRow ρ 1 / centeredTrueZeroRow ρ ((p n : ℝ) ^ m)
        = (towerCharacter (p n : ℝ) (ρ : ℂ)) ^ m
      ∧ ArithmeticFunction.vonMangoldt ((p n) ^ m) = Real.log (p n : ℝ)
      ∧ primePowerWeight ((p n) ^ m) = 1 / (m : ℝ)
      ∧ Real.log (((p n) ^ m : ℕ) : ℝ) * primePowerWeight ((p n) ^ m)
          = ArithmeticFunction.vonMangoldt ((p n) ^ m) :=
  ⟨trueZeroLevelReturn n m ρ, vonMangoldt_p_pow hm, primePowerWeight_p_pow hm,
    log_mul_primePowerWeight _⟩

/-- **F — le pont d'Abel `ψ ↔ Π`, instancié sur la MÊME position première `p n`.**
Aucun nouvel objet : c'est `ExplicitFormulaBridge.psi_eq_PiMangoldt_abel_raw` et
`PiMangoldt_eq_PiWeighted` évalués au point de tour utilisé par le transport. -/
theorem explicitFormulaBridge_at_p (n : ℕ) :
    Chebyshev.psi (p n : ℝ)
        = Real.log (p n : ℝ) * PiMangoldt (p n : ℝ)
          - ∫ t in (2 : ℝ)..(p n : ℝ), t⁻¹ * PiMangoldt t
      ∧ PiMangoldt (p n : ℝ)
          = PiWeighted (p n : ℝ) ⌊Real.log (p n : ℝ) / Real.log 2⌋₊ := by
  have hx : (2 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast two_le_p n
  exact ⟨psi_eq_PiMangoldt_abel_raw hx, PiMangoldt_eq_PiWeighted hx⟩

/-! ## §4 — Réflexion et énergie réfléchie, sur les MÊMES données -/

/-- **G — réflexion, forme complexe.** Le transport de retour du partenaire fonctionnel
`ρ⋆ = 1 - conj ρ` est exactement l'inverse conjugué de celui de `ρ` : la grammaire traverse
la réflexion sans la voir (`Round26DN.twistedTowerCharacter_reflect`). -/
theorem trueZeroQReturn_reflect {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    trueZeroQReturn M N (reflectConjZero ρ)
      = ((starRingEnd ℂ) (trueZeroQReturn M N ρ))⁻¹ := by
  rw [trueZeroQReturn_eq hM hMN, trueZeroQReturn_eq hM hMN, reflectConjZero_coe,
    twistedTowerCharacter_reflect, twistedTowerCharacter_reflect, inv_div_inv, map_div₀,
    inv_div]

/-- **G — rayons réciproques.** Les deux membres de la paire fonctionnelle ont des modules
exactement réciproques : le produit vaut identiquement `1`, sur tout bloc. Les deux membres
ont la MÊME provenance (une vraie ligne de Perron chacun), la MÊME grammaire et la MÊME
hauteur. -/
theorem norm_trueZeroQReturn_mul_reflect {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ‖trueZeroQReturn M N ρ‖ * ‖trueZeroQReturn M N (reflectConjZero ρ)‖ = 1 := by
  have hne : trueZeroQReturn M N ρ ≠ 0 := trueZeroQReturn_ne_zero hM hMN ρ
  rw [trueZeroQReturn_reflect hM hMN, norm_inv, Complex.norm_conj]
  exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne)

/-- **G — l'observable de `Round26DR`, calculée sur le transport CONCRÈTEMENT construit.**
Aucun budget global n'est défini ni supposé. -/
noncomputable def trueZeroBlockEnergy
    (M N : ℕ) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℝ :=
  ‖trueZeroQReturn M N ρ‖ + ‖trueZeroQReturn M N (reflectConjZero ρ)‖ - 2

/-- Forme exacte « carré divisé par le rayon », identique à
`Round26DR.reflectedPairEnergy_eq_sq_div`. -/
theorem trueZeroBlockEnergy_eq_sq_div {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    trueZeroBlockEnergy M N ρ
      = (‖trueZeroQReturn M N ρ‖ - 1) ^ 2 / ‖trueZeroQReturn M N ρ‖ := by
  have hne : trueZeroQReturn M N ρ ≠ 0 := trueZeroQReturn_ne_zero hM hMN ρ
  have hpos : (0 : ℝ) < ‖trueZeroQReturn M N ρ‖ := norm_pos_iff.mpr hne
  have hinv : ‖trueZeroQReturn M N (reflectConjZero ρ)‖ = ‖trueZeroQReturn M N ρ‖⁻¹ := by
    rw [trueZeroQReturn_reflect hM hMN, norm_inv, Complex.norm_conj]
  rw [trueZeroBlockEnergy, hinv]
  field_simp
  ring

theorem trueZeroBlockEnergy_nonneg {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : 0 ≤ trueZeroBlockEnergy M N ρ := by
  rw [trueZeroBlockEnergy_eq_sq_div hM hMN]
  exact div_nonneg (sq_nonneg _) (norm_nonneg _)

/-- L'énergie du transport de retour s'annule exactement quand le rayon vaut `1`,
c'est-à-dire exactement sur la ligne critique. -/
theorem trueZeroBlockEnergy_eq_zero_iff {M N : ℕ} (hM : 2 ≤ M) (hMN : M < N)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    trueZeroBlockEnergy M N ρ = 0 ↔ (ρ : ℂ).re = 1 / 2 := by
  have hne : trueZeroQReturn M N ρ ≠ 0 := trueZeroQReturn_ne_zero hM hMN.le ρ
  have hpos : (0 : ℝ) < ‖trueZeroQReturn M N ρ‖ := norm_pos_iff.mpr hne
  have hiff : ‖trueZeroQReturn M N ρ‖ = 1 ↔ (ρ : ℂ).re = 1 / 2 := by
    rw [trueZeroQReturn_eq hM hMN.le]
    exact norm_twistedTower_ratio_eq_one_iff hMN _
  rw [trueZeroBlockEnergy_eq_sq_div hM hMN.le, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · refine hiff.mp ?_
      nlinarith [sq_nonneg (‖trueZeroQReturn M N ρ‖ - 1)]
    · exact absurd h (ne_of_gt hpos)
  · intro h
    left
    rw [hiff.mpr h]
    ring

/-- Hors ligne, l'énergie du transport construit est strictement positive. -/
theorem trueZeroBlockEnergy_pos_of_off_line {M N : ℕ} (hM : 2 ≤ M) (hMN : M < N)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hρ : (ρ : ℂ).re ≠ 1 / 2) :
    0 < trueZeroBlockEnergy M N ρ :=
  lt_of_le_of_ne (trueZeroBlockEnergy_nonneg hM hMN.le ρ)
    (fun h => hρ ((trueZeroBlockEnergy_eq_zero_iff hM hMN ρ).mp h.symm))

/-! ## §5 — `IntrinsicZeroTransportCore` instancié depuis le VRAI zéro,
et contenu exact de la cible `TRUE_ZERO_PRIME_POWER_INTERVAL_REALIZATION`

Le carrier n'est PAS posé comme `Tr.T := twistedTowerCharacter`. Il est défini comme le
quotient de retour entre le point de base `x = 1` et l'étage `x = p n` de la vraie ligne de
Perron, tordu par le signe grammatical `σ n` de `Round26DF`. Son égalité à la tour tordue
est un THÉORÈME (`trueZeroCarrier_eq`), pas une définition. -/

/-- **Le carrier construit depuis le vrai zéro.**
`T n = σ n · Zρ(1) / Zρ(p n)`. -/
noncomputable def trueZeroCarrier
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) : ℂ :=
  (sigma n : ℂ) * (centeredTrueZeroRow ρ 1 / centeredTrueZeroRow ρ (p n : ℝ))

/-- **Le carrier de vrai zéro EST la tour tordue.** Théorème, obtenu par
`trueZeroLevelReturn` à l'étage `m = 1`. -/
theorem trueZeroCarrier_eq (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) :
    trueZeroCarrier ρ n = twistedTowerCharacter n (ρ : ℂ) := by
  have h := trueZeroLevelReturn n 1 ρ
  rw [pow_one] at h
  rw [trueZeroCarrier, twistedTowerCharacter]
  congr 1
  simpa using h

theorem trueZeroCarrier_ne_zero (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) :
    trueZeroCarrier ρ n ≠ 0 := by
  rw [trueZeroCarrier_eq]
  exact twistedTowerCharacter_ne_zero n _

/-- **`IntrinsicZeroTransportCore` EXHIBÉ depuis le vrai zéro.** C'est le point que
`Round26EA` laissait ouvert : le carrier existe, inconditionnellement. -/
noncomputable def trueZeroTransportCore
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : IntrinsicZeroTransportCore where
  T := trueZeroCarrier ρ
  ne_zero := trueZeroCarrier_ne_zero ρ

/-- **La soudure de module à la tour harmonique est PROUVÉE, inconditionnellement.**
La moitié « `RealizesHarmonicTowerModulus` » de la cible canonique est donc acquise pour
tout vrai zéro non trivial. -/
theorem trueZeroCarrier_realizes_harmonic_tower_modulus
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    RealizesHarmonicTowerModulus (trueZeroTransportCore ρ) (ρ : ℂ) := by
  intro n
  change ‖trueZeroCarrier ρ n‖ = ‖twistedTowerCharacter n (ρ : ℂ)‖
  rw [trueZeroCarrier_eq]

/-- **LA FLÈCHE MANQUANTE, LOCALISÉE EXACTEMENT.**

La seconde clause de la cible — la réalisation de l'holonomie première À PHASE UNITAIRE
PRÈS par le carrier CONSTRUIT — est démontrée ici exactement équivalente à `Re ρ = 1/2`.

Ce n'est pas une borne manquante ni un budget : c'est la seule information que le quotient
de retour ne transporte pas, parce que `reflectedRowCoeff ρ` s'y annule
(`trueZeroReturnTransport_eq`). -/
theorem trueZeroCarrier_realizesPrimeHolonomy_iff
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    RealizesPrimeHolonomyUpToUnitPhase (trueZeroTransportCore ρ) primeGrammarSigmaAsset.H
      ↔ (ρ : ℂ).re = 1 / 2 := by
  constructor
  · rintro ⟨u, hu, hT⟩
    have h0 : ‖trueZeroCarrier ρ 0‖ = 1 := by
      have : (trueZeroTransportCore ρ).T 0 = u 0 * primeGrammarSigmaAsset.H 0 := hT 0
      have h1 : trueZeroCarrier ρ 0 = u 0 * (sigma 0 : ℂ) := this
      rw [h1, norm_mul, hu 0, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sigma]
    rw [trueZeroCarrier_eq] at h0
    exact (norm_twistedTowerCharacter_eq_one_iff (one_lt_p_nat 0) _).mp h0
  · intro hρ
    refine ⟨fun n => towerCharacter (p n : ℝ) (ρ : ℂ), fun n => ?_, fun n => ?_⟩
    · rw [norm_towerCharacter (p_pos_real n), hρ]
      simp
    · change trueZeroCarrier ρ n
          = towerCharacter (p n : ℝ) (ρ : ℂ) * primeGrammarSigmaAsset.H n
      rw [trueZeroCarrier_eq, twistedTowerCharacter, primeGrammarSigmaAsset_H]
      ring

/-- **Contenu exact de la cible, recalculé sur le carrier CONSTRUIT.**

`TrueZeroPrimePowerIntervalRealization primeGrammarSigmaAsset` reste équivalent à RH — ce
n'est pas une réfutation (cf. `Round26EA`), mais ici l'équivalence est certifiée avec le
carrier réellement exhibé depuis les vrais zéros, et non avec un carrier hypothétique. -/
theorem trueZeroTarget_content (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (RealizesPrimeHolonomyUpToUnitPhase (trueZeroTransportCore ρ) primeGrammarSigmaAsset.H
        ∧ RealizesHarmonicTowerModulus (trueZeroTransportCore ρ) (ρ : ℂ))
      ↔ (ρ : ℂ).re = 1 / 2 := by
  constructor
  · rintro ⟨h, -⟩
    exact (trueZeroCarrier_realizesPrimeHolonomy_iff ρ).mp h
  · intro h
    exact ⟨(trueZeroCarrier_realizesPrimeHolonomy_iff ρ).mpr h,
      trueZeroCarrier_realizes_harmonic_tower_modulus ρ⟩

/-! ## §6 — Les deux cas testés simultanément

`CASE CRITICAL` et `CASE OFF-LINE` sont instanciés sur les mêmes `(ρ, M, N, m)`, avec
toutes les conséquences compilées, y compris la décomposition de Chebyshev de `Round26DF`
qui n'est définie que hors ligne. -/

/-- **CASE CRITICAL.** Toutes les observables du système intégré prennent simultanément
leur valeur de bord. -/
theorem case_critical {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hρ : (ρ : ℂ).re = 1 / 2) (m : ℕ) :
    ‖trueZeroReturnTransport M N ρ‖ = 1
      ∧ ‖trueZeroQReturn M N ρ‖ = 1
      ∧ ‖(towerCharacter (p N : ℝ) (ρ : ℂ)) ^ m‖ = 1
      ∧ trueZeroBlockEnergy M N ρ = 0
      ∧ TowerTransportBounded (trueZeroTransportCore ρ).T := by
  have h1 : ‖trueZeroReturnTransport M N ρ‖ = 1 := by
    rw [trueZeroReturnTransport_eq, norm_towerCharacter (div_pos (p_pos_real N) (p_pos_real M)),
      hρ]
    simp
  have h2 : ‖trueZeroQReturn M N ρ‖ = 1 := by
    rw [norm_trueZeroQReturn hM hMN, hρ]
    simp
  refine ⟨h1, h2, norm_towerCharacter_pow_eq_one_of_critical (p_pos_real N) hρ m, ?_, ?_⟩
  · rw [trueZeroBlockEnergy_eq_sq_div hM hMN, h2]
    norm_num
  · refine ⟨1, one_pos, fun n => ?_⟩
    have : ‖(trueZeroTransportCore ρ).T n‖ = 1 := by
      change ‖trueZeroCarrier ρ n‖ = 1
      rw [trueZeroCarrier_eq]
      exact (norm_twistedTowerCharacter_eq_one_iff (one_lt_p_nat n) _).mpr hρ
    rw [this]
    exact ⟨le_refl 1, by norm_num⟩

/-- **CASE OFF-LINE — configuration complète, y compris Chebyshev.**

Toutes les conséquences compilées d'un vrai zéro hors ligne, sur les mêmes données :
rayon du bloc ≠ 1, énergie réfléchie strictement positive à chaque étage
(`Round26DR.reflectedPairEnergy_pos_of_off_line`, sans compensation possible), amplification
géométrique des étages `p^m` (`Round26DH.tendsto_norm_towerCharacter_pow_*` via le module),
et la SECONDE décomposition, côté zéros, de la même erreur de Chebyshev au point milieu
(`Round26DF.primeGapMidpointError_eq_left_right_rest`).

Aucune contradiction n'en sort : voir le rapport de tour. -/
theorem case_off_line {M N : ℕ} (hM : 2 ≤ M) (hMN : M < N)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hρ : (ρ : ℂ).re ≠ 1 / 2) (j m : ℕ) :
    ‖trueZeroQReturn M N ρ‖ ≠ 1
      ∧ 0 < trueZeroBlockEnergy M N ρ
      ∧ 0 < reflectedPairEnergy N (ρ : ℂ)
      ∧ ‖(towerCharacter (p N : ℝ) (ρ : ℂ)) ^ m‖
          = (p N : ℝ) ^ (-((m : ℝ) * ((ρ : ℂ).re - 1 / 2)))
      ∧ primeGapMidpointError j
          = ((p j : ℝ) + (p (j + 1) : ℝ)) / 2
            - (primitiveThetaPart (reflectedPairLeftPrimitive ρ) (p j : ℝ)
                + primitiveThetaPart (reflectedPairRightPrimitive ρ) (p j : ℝ)
                + primitiveThetaPart (reflectedPairRestPrimitive ρ) (p j : ℝ)) := by
  refine ⟨?_, trueZeroBlockEnergy_pos_of_off_line hM hMN hρ,
    reflectedPairEnergy_pos_of_off_line hρ N,
    norm_towerCharacter_pow (p_pos_real N) _ m,
    primeGapMidpointError_eq_left_right_rest j hρ⟩
  intro h
  rw [trueZeroQReturn_eq hM hMN.le] at h
  exact hρ ((norm_twistedTower_ratio_eq_one_iff hMN _).mp h)

/-! ## §7 — Contre-modèles : séparer identité algébrique et propriété de vrai zéro

Chaque loi du système intégré est rejouée sur un point ARBITRAIRE `z` du plan. Ce ne sont
PAS des zéros : ce sont des contre-modèles locaux aux rigidités prétendues. -/

/-- **Le système intégré tout entier est une IDENTITÉ ALGÉBRIQUE.**

Pour un point arbitraire `z : ℂ` — y compris `z = 1/2 + δ + iγ` avec `δ ≠ 0`, qui n'est pas
un zéro — le bloc grammatical, la loi de rayon, la réciprocité sous réflexion, le
comportement en `m` et l'énergie réfléchie valent tous à l'identique.

Aucune de ces lois ne peut donc contraindre `Re z`, et aucune n'est spécifique aux vrais
zéros. -/
theorem integrated_system_is_zerohood_free {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) (z : ℂ)
    (m : ℕ) :
    ((∏ n ∈ Finset.Ico M N, (1 - 2 * cross n) : ℝ) : ℂ)
          * towerCharacter ((p N : ℝ) / (p M : ℝ)) z
        = twistedTowerCharacter N z / twistedTowerCharacter M z
      ∧ ‖twistedTowerCharacter N z / twistedTowerCharacter M z‖
          = ((p N : ℝ) / (p M : ℝ)) ^ (-(z.re - 1 / 2))
      ∧ twistedTowerCharacter N (1 - (starRingEnd ℂ) z)
          = ((starRingEnd ℂ) (twistedTowerCharacter N z))⁻¹
      ∧ ‖(towerCharacter (p N : ℝ) z) ^ m‖
          = (p N : ℝ) ^ (-((m : ℝ) * (z.re - 1 / 2)))
      ∧ 0 ≤ reflectedPairEnergy N z := by
  refine ⟨?_, norm_twistedTower_ratio z, twistedTowerCharacter_reflect N z,
    norm_towerCharacter_pow (p_pos_real N) z m, reflectedPairEnergy_nonneg N z⟩
  rw [twistedTower_ratio, prod_one_sub_two_cross hM hMN]

/-- **Contre-modèle explicite hors ligne.** Pour tout `δ ≠ 0` et toute hauteur `γ`, le point
`z = 1/2 + δ + iγ` — qui n'est PAS déclaré zéro — satisfait toutes les identités ci-dessus
et a un rayon de bloc `≠ 1`. La seule chose que le corpus compilé en déduit est
`Re z ≠ 1/2`, ce qui est l'hypothèse elle-même. -/
theorem off_line_countermodel {M N : ℕ} (hMN : M < N) (δ γ : ℝ) (hδ : δ ≠ 0) :
    ‖twistedTowerCharacter N (((1 / 2 + δ : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
        / twistedTowerCharacter M (((1 / 2 + δ : ℝ) : ℂ) + (γ : ℂ) * Complex.I)‖ ≠ 1 := by
  intro h
  have hre := (norm_twistedTower_ratio_eq_one_iff hMN
    (((1 / 2 + δ : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).mp h
  have hz : (((1 / 2 + δ : ℝ) : ℂ) + (γ : ℂ) * Complex.I).re = 1 / 2 + δ := by simp
  rw [hz] at hre
  exact hδ (by linarith)

/-- **Contre-modèle sur la ligne.** Pour toute hauteur `γ`, le point `z = 1/2 + iγ` réalise
le rayon `1` sur tous les blocs, sans être un zéro. Le lieu `‖Q_N/Q_M‖ = 1` n'est donc pas
un lieu arithmétique : il est purement radial. -/
theorem critical_countermodel {M N : ℕ} (hMN : M < N) (γ : ℝ) :
    ‖twistedTowerCharacter N (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
        / twistedTowerCharacter M (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)‖ = 1 := by
  refine (norm_twistedTower_ratio_eq_one_iff hMN _).mpr ?_
  simp

/-- **La seule information réellement spécifique aux vrais zéros dans toute la chaîne.**

`reflectedRowCoeff ρ ≠ 0` consomme `zetaZeroMultiplicity_pos`, donc la zérohood. C'est le
seul endroit. Et c'est exactement le facteur qui disparaît dans le quotient de retour. -/
theorem only_zerohood_input (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedRowCoeff ρ ≠ 0 ∧
      ∀ M N : ℕ, trueZeroReturnTransport M N ρ
        = towerCharacter ((p N : ℝ) / (p M : ℝ)) (ρ : ℂ) :=
  ⟨reflectedRowCoeff_ne_zero ρ, fun M N => trueZeroReturnTransport_eq M N ρ⟩

end RhGap

end

section Certification

#check @RhGap.centeredTrueZeroRow_eq
#check @RhGap.centeredTrueZeroRow_ne_zero
#check @RhGap.trueZeroReturnTransport_eq
#check @RhGap.trueZeroReturnTransport_factors_through_value
#check @RhGap.trueZeroQReturn_eq
#check @RhGap.norm_trueZeroQReturn
#check @RhGap.trueZeroQReturn_grammar_factor
#check @RhGap.trueZeroReturnTransport_modulus_phase
#check @RhGap.trueZeroQReturn_adjacent_step
#check @RhGap.centeredTrueZeroRow_primePow
#check @RhGap.trueZeroLevelReturn
#check @RhGap.norm_trueZeroLevelReturn
#check @RhGap.vonMangoldt_p_pow
#check @RhGap.primePowerWeight_p_pow
#check @RhGap.trueZeroPrimePowerIntervalWeld
#check @RhGap.explicitFormulaBridge_at_p
#check @RhGap.trueZeroQReturn_reflect
#check @RhGap.norm_trueZeroQReturn_mul_reflect
#check @RhGap.trueZeroBlockEnergy_eq_sq_div
#check @RhGap.trueZeroBlockEnergy_nonneg
#check @RhGap.trueZeroBlockEnergy_eq_zero_iff
#check @RhGap.trueZeroBlockEnergy_pos_of_off_line
#check @RhGap.trueZeroCarrier_eq
#check @RhGap.trueZeroTransportCore
#check @RhGap.trueZeroCarrier_realizes_harmonic_tower_modulus
#check @RhGap.trueZeroCarrier_realizesPrimeHolonomy_iff
#check @RhGap.trueZeroTarget_content
#check @RhGap.case_critical
#check @RhGap.case_off_line
#check @RhGap.integrated_system_is_zerohood_free
#check @RhGap.off_line_countermodel
#check @RhGap.critical_countermodel
#check @RhGap.only_zerohood_input

#print axioms RhGap.trueZeroReturnTransport_eq
#print axioms RhGap.trueZeroQReturn_eq
#print axioms RhGap.trueZeroLevelReturn
#print axioms RhGap.trueZeroPrimePowerIntervalWeld
#print axioms RhGap.trueZeroQReturn_reflect
#print axioms RhGap.trueZeroBlockEnergy_eq_zero_iff
#print axioms RhGap.trueZeroCarrier_eq
#print axioms RhGap.trueZeroCarrier_realizes_harmonic_tower_modulus
#print axioms RhGap.trueZeroCarrier_realizesPrimeHolonomy_iff
#print axioms RhGap.trueZeroTarget_content
#print axioms RhGap.case_critical
#print axioms RhGap.case_off_line
#print axioms RhGap.integrated_system_is_zerohood_free

end Certification
