# E30 — Comparaison exacte OFF / ON dans von Mangoldt et la tour

## Protocole

- Pré-enregistrement : commit `4089a56ccb99f592782808d95eb1eab745aa7eb4`.
- 100 vrais premiers, niveaux `1,2,4,8`.
- Quartet OFF, paire ON simple, paire ON critique à multiplicité double.
- Canal premier du logarithme dérivé et contributions zéro individuelles conservés séparément.
- 6 400 lignes brutes comme métadonnée.
- Aucune somme de membres, canaux, premiers ou étages ; aucun flottant ni approximation.

## Contrôle ON correct

Le contrôle principal est `ON_COLLAPSED_DOUBLE_PAIR` : un point critique de multiplicité deux à chaque hauteur. Il représente le collapse des deux points simples réfléchis du scénario OFF.

`ON_SIMPLE_PAIR` ne conserve pas la multiplicité du quartet OFF et reste seulement un contrôle secondaire.

La multiplicité double n’est jamais développée en deux copies de support.

## Canal premier du logarithme dérivé

À hauteur positive, OFF porte les exposants complets `-3m/5` et `-2m/5`. Relativement à l’exposant critique `-m/2`, les déplacements sont `-m/10` et `+m/10`.

ON porte uniquement l’exposant critique `-m/2`; son exposant centré est nul. La multiplicité deux reste un champ du support et ne crée pas deux valeurs radiales.

La tranche négative reproduit les mêmes exposants avec la phase conjuguée.

## Contributions individuelles de la formule explicite

Dans le numérateur individuel `(p^m)^rho`, OFF porte les exposants `3m/5` et `2m/5`. Relativement à `m/2`, les déplacements sont `+m/10` et `-m/10`.

ON porte l’exposant critique `m/2`. Les dénominateurs `rho` et les phases sont conservés symboliquement et séparément ; aucune contribution n’est additionnée.

La direction du split centré est opposée à celle du canal premier parce que l’un utilise une puissance positive du support et l’autre une puissance négative.

## Effet de la tour

À l’étage `m`, chaque déplacement est exactement `m` fois le déplacement du niveau 1. La tour rend le split visible à tous les niveaux et permet d’auditer sa cohérence. Elle n’ajoute pas une seconde équation radiale.

## Comparaison globale sans agrégation

```text
OFF:
  two distinct simple supports per height
  centered VM exponents -m*d and +m*d
  centered explicit numerator exponents +m*d and -m*d

ON multiplicity-matched:
  one critical support of multiplicity two per height
  centered VM exponent 0
  centered explicit numerator exponent 0
```

OFF et ON sont donc exactement distinguables avant toute somme. Cette distinction est un discriminant, pas une contradiction : les lois locales de von Mangoldt et de la tour acceptent chacune des deux configurations conditionnelles.

## Verdicts

```text
H30-A = CONFIRMED_EXACT
H30-B = CONFIRMED_EXACT
H30-C = CONFIRMED_EXACT_STRUCTURAL_CONTROL
H30-D = CONFIRMED_EXACT_REDUNDANCY_NOT_INDEPENDENCE
H30-E = REFUTED_FOR_CURRENT_LAWS
OFF_AND_ON_ARE_EXACTLY_DISTINGUISHABLE = true
DIFFERENCE_IS_PRIME_SPECIFIC_EXCLUSION = false
TOWER_ADDS_INDEPENDENT_CONSTRAINT = false
CONTRADICTION_FOUND = false
RH_PROVED = false
```
