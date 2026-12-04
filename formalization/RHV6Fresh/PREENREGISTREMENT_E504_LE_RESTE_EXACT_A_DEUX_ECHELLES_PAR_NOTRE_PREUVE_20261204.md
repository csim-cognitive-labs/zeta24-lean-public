# Pré-enregistrement E504 : le reste exact à deux échelles par notre preuve (2026-12-04)

Écrit avant compilation. Suite d'E503, dépôt privé, `main` `52e9d971`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0).

## Objet

Premier maillon de la chaîne d'Alpöge et Claude : `rem = a·(#thick·(R_{N₀}(x) − R_{N₀}(x₁)) + #tops·R₁(x₁))`.
E504 le redémontre par notre preuve, avec leur méthode (les tops parcourus rencontrent chaque place épaisse si
`ν ≡ 1 mod N₀`, aucune sinon ; les sommes sur les premiers sont des restes plus des termes principaux ;
`mainAsk` est la moyenne des mêmes termes principaux).

**Gardé, déclaré d'avance.** Leurs définitions : `Data`, `Parameters`, `Data.remainder`, `Data.primeSum`,
`Data.mainAsk`, `Data.nominalWeight`, `Data.tops`, `Data.thick`, `placeOfInt`, `placeClass`,
`chowlaSelbergConst`, `primeError`, `logDerivMean`, `entireL`, `quadTwist`. Leurs lemmes de structure sur les
places et les tailles, relevés par E503 : `Data.placeClass_of_thick`, `Parameters.card_placeClass_eq`,
`Parameters.placeClass_placeOfInt_eq_neg_one`, `Parameters.pow_d_ne_neg_one`, `Parameters.card_infinitePlace_E`,
`Data.le_of_hasLogBound` et les instances `HasLogBound`. E503 a montré que la fermeture de tout énoncé sur
`D : Data P` est celle de la définition de `Data` : le compte ne baissera pas.

**Remplacé.** La preuve externe `Data.remainder_eq` et ses deux lemmes d'appui `primeError_eq_sum`,
`re_logDerivMean_one`.

## Énoncés visés

| Module | # | Déclaration | Énoncé | Réussite |
|---|---|---|---|---|
| `StepAW` (import `Bridge.StepAV`) | AW1 | `own_primeError_eq_sum` | énoncé de `primeError_eq_sum` : `0 < z ≤ A` ⟹ `primeError d M z = Σ_{ν ∈ Icc 1 A} lambdaClass d M ν * (A/ν − A/z)⁺ / A − log z/φ(M) − Re logDerivMean d M 1` | compilé |
| `StepAW` | AW2 | `own_re_logDerivMean_one` | énoncé de `re_logDerivMean_one` : `(logDerivMean d 1 1).re = -1 - chowlaSelbergConst d` | compilé |
| `StepAX` (import `StepAW`) | AX1 | `own_remainder_eq` | énoncé de `Data.remainder_eq` | compilé |
| `StepAY` (import `StepAX`) | AY1 | `two_scale_chain_core_own` | énoncé de `two_scale_chain_core`, fenêtre d'E502 et reste exact d'AX1 | compilé |
| `StepAY` | AY2 | `ceiling_by_own_window_and_remainder` | `∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)` | compilé |
| `StepAY` | AY3 | `no_off_carrier_by_own_criterion_window_and_remainder` | `∀ _ : RHV6Fresh.OffCarrier, False` | compilé |

Contrôles : `#print axioms` sur tous. `assert_avoids` :
* AW1, AW2 : `primeError_eq_sum re_logDerivMean_one Data.remainder_eq isPolar_primeError New.grh riemannHypothesis eventually_primeError_le_rpow` ;
* AX1 : `Data.remainder_eq primeError_eq_sum re_logDerivMean_one New.grh riemannHypothesis star_inequality` ;
* AY1, AY2, AY3 : `Data.remainder_eq primeError_eq_sum re_logDerivMean_one isPolar_primeError IsPolar.eventually_moment_le IsPolar.exists_window_sub_mul_le IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.two_scale_chain_core RHClosure.ceiling_by_own_assembly RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly`.

Audit : `audit_external` sur AX1 et AY2.

Au plus deux essais de compilation par module. Un énoncé qui bloque au second essai est retiré et consigné non
compilé avec ses erreurs ; les modules en aval qui en dépendent ne sont alors pas tentés.

## Règles de lecture, écrites d'avance

* AX1, s'il compile, est le reste exact par notre preuve sur leurs définitions et leurs lemmes de structure des
  places. Ce n'est pas une construction indépendante des données.
* AY2, s'il compile, est le plafond avec trois maillons par notre preuve (reste exact, fenêtre, et l'assemblage)
  et deux externes : l'existence des données (`exists_data`) et (⋆) (`star_inequality`).
* AY3 dépend en plus du choix de `d`, externe.
* Fermeture indépendante : non obtenue par E504, quel que soit le résultat. (⋆) porte 30 104 théorèmes externes.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
