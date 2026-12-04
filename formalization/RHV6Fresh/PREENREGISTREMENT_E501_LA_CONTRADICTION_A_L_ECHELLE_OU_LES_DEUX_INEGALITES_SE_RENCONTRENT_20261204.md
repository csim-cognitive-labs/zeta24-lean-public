# Pré-enregistrement E501 : la contradiction à l'échelle où plafond et dépassement se rencontrent, lue au premier partagé (2026-12-04)

Écrit avant compilation. Suite d'E500, dépôt privé, `main` `046a64ca`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0). Les définitions `lambdaClass`, `lambdaSum`, `primeError`, `entireL`, `chiK` sont les leurs.

## Ordre de l'auteur

1. Conserver la fenêtre lointaine d'Alpöge (`t = 10⁶ log y`, `log y₁ ∈ [t, t²]`) dans le plafond. Relever les
   dépendances externes du plafond et celles du choix de `d`.
2. Distinguer le premier partagé `m` du porteur OFF, le témoin `x`, le dernier point de poids `p ≤ x`.
   Vérifier le poids exact de `m` dans la somme filtrée, traiter le poids nul d'E496.
3. Exposer la contradiction à l'échelle où les deux inégalités se rencontrent, avec quantificateurs et
   constantes. Si la comparaison passe par la valeur et la pente sortante en `m`, donner la borne exacte sur
   cette pente.
4. Si seul un dépassement en aval est démontrable, donner le premier lemme de transport qui bloque.

## Vérifications faites à la lecture, avant compilation

**Fenêtre.** `two_scale_chain_core` (`StepZ`) : pour tout `x` assez grand il existe des données `D` avec
`D.x = x`, `D.logX₁ ∈ [10⁶ log x, (10⁶ log x)²]`, donc `x₁ ≥ x^{10⁶}`, la fenêtre
`R_{N₀}(x₁) − (deg/#thick)·R₁(x₁) ≤ e^{−10⁶ log x}`, le reste exact à deux échelles et (⋆). Les quantificateurs
sont ceux demandés. La fenêtre vient de `isPolar_primeError` et `IsPolar.exists_window_sub_mul_le`, externes.
Le plafond dépend donc de la structure polaire externe, que le critère d'E500 n'utilise plus.

**L'identité valeur-pente ne demande aucun poids au point de départ.** AG1 à AG3 (E498) ont pour seule
hypothèse l'absence de poids sur `]p, x]`. Elles s'appliquent à `p = m` que le poids de `m` soit nul ou non.
Le poids non nul de `m` n'est donc pas nécessaire pour lire le dépassement en `m`. Ce qui est nécessaire :
aucun poids sur `]m, x]`.

**Exposants et constantes.** AM2 (E500) rend un exposant `θ < 0` non précisé. Le plafond vaut à l'exposant
`8ε − 1/2 > −1/2`. Sans exposant commun les deux inégalités ne se confrontent pas. E501 redonne le dépassement
à exposant choisi : pour tout `1/2 < β' < β < Re ρ` (`ρ` : membre miroir du porteur), toute constante `C`.
Le plafond partout (AF3) a une constante `C₀`. Le dépassement à la constante `C₀` et au même exposant s'obtient
en prenant `β' = 8ε + 1/2`.

## Énoncés visés

`StepAQ.lean` (imports `Bridge.StepAM`, `Bridge.StepAN`). Notation des tableaux : `m = fnPrimeAtRank (K.n + 1)`,
`R = primeError d 18480`, `S₁ = lambdaSum d 18480 1`, `φ = φ(18480)`.

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AQ1 | `lambdaClass_prime_exact` | `m` premier ⟹ `lambdaClass d M m = if (m : ZMod M) = 1 then Real.log m * (1 - chiK d m) else 0` | compilé |
| AQ1b | `lambdaClass_prime_ne_zero_iff` | `m` premier ⟹ `lambdaClass d M m ≠ 0 ↔ (m : ZMod M) = 1 ∧ chiK d m ≠ 1` | compilé |
| AQ2 | `ceiling_iff_outgoing_slope_bound` | `0 < p ≤ x`, aucun poids sur `]p, x]` ⟹ `primeError d M x ≤ B ↔ (1 − p/x)·lambdaSum d M 1 p ≤ B − primeError d M p + log(x/p)/φ(M)` | compilé |
| AQ3 | `offCarrier_excess_own_at_exponent` | porteur OFF `K`, `1/2 < β' < β < Re ρ` ⟹ il existe un premier `d` de la classe tel que pour tous `C > 0`, `X` il existe `x ≥ X` avec `C·x^(β'−1) < R(x)` | compilé |
| AQ4 | `no_off_carrier_by_own_criterion` | `∀ _ : RHV6Fresh.OffCarrier, False`, par AQ3 et `classCeiling_by_own_assembly` | compilé |
| AQ5 | `offCarrier_contradiction_at_meeting_scale` | porteur OFF `K` ⟹ il existe `θ < 0`, `d` de la classe, `C₀ > 0` avec : plafond `R(y) ≤ C₀·y^θ` pour tout `y ≥ 1` ; un `x ≥ m` avec `C₀·x^θ < R(x)` et `R(x) ≤ C₀·x^θ` ; et l'alternative (a) aucun poids sur `]m, x]`, `C₀·x^θ < R(m) + (1 − m/x)(S₁(m) − 1/φ)` et `(1 − m/x)·S₁(m) ≤ C₀·x^θ − R(m) + log(x/m)/φ`, ou (b) un point de poids `p` avec `m < p ≤ x`, puissance de premier, `p ≡ 1 mod 18480`, aucun poids sur `]p, x]`, et les deux mêmes inégalités écrites en `p` | compilé |

AQ3 reprend la preuve d'AM2 avec `β`, `β'` quantifiés. AQ5 est obtenu par AQ3 (constante `C₀`, seuil
`X = max(m, 1, exp(|κ|·φ))`), AF3, AN4b, AN2, AG3, AQ2.

Contrôles : `#print axioms` sur les six ; `assert_avoids`
* AQ1, AQ1b, AQ2 : `New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le` ;
* AQ3 : `isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly RHClosure.offCarrier_forces_excess_beyond_junction` ;
* AQ4, AQ5 : `IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly RHClosure.offCarrier_forces_excess_beyond_junction`
  (`isPolar_primeError` n'y figure pas : la fenêtre du plafond l'utilise).

Audit : `audit_external` sur `RHClosure.ceiling_by_own_assembly` (plafond), `RHClosure.own_twist_class`
(choix de `d`), AQ3, AQ4, AQ5.

Au plus deux essais de compilation. Un énoncé qui bloque au second essai est retiré et consigné non compilé avec
ses erreurs.

## Règles de lecture, écrites d'avance

* AQ5 contient à la même échelle `x` les deux inégalités opposées. Sa conclusion est contradictoire : c'est
  l'exposition de la contradiction, pas un fait sur un objet existant. AQ4 en est la conséquence.
* L'échelle de rencontre des deux inégalités est le témoin `x`, pas `m`. Le plafond s'applique en `m` (E497) et
  en `x`. Le dépassement n'est donné qu'en `x`.
* Branche (a) : la contradiction se lit en `m` sur la valeur `R(m)` et la pente sortante `S₁(m)`. La borne
  exacte sur la pente est celle d'AQ2 ; elle équivaut au plafond en `x`. Elle n'a pas à être établie à part.
* Branche (b) : la contradiction se lit en un point de poids `p` strictement en aval de `m`.
* Aucun énoncé ne décide entre (a) et (b). Landau donne l'existence du témoin, pas sa position.
* AQ1b donne les deux conditions du poids non nul de `m` : `m ≡ 1 mod 18480` et `chiK d m ≠ 1`. Rien dans
  `OffCarrier` ne les impose. Le lemme « `m` a un poids non nul » n'est ni posé ni tenté.
* AQ4 remplace dans `no_off_carrier_by_own_assembly` le critère d'exclusion externe par celui d'E500. Il dépend
  toujours de la preuve externe : plafond (reste exact, fenêtre, (⋆), structure polaire) et choix de `d`
  (`exists_entireL_quadTwist_ne_zero`). Fermeture indépendante : non obtenue par E501, quel que soit le résultat.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
