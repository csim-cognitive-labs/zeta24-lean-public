# E082 — deux données distinctes : minimum attendu p_{n+1} et cible constatée au dernier rayon ; les bonds (Odlyzko zeros1, 300 zéros publiés)

## A. Les deux données par zéro

- p_min(z) = p_{n(z)+1} : minimum attendu, fixé par la progression première seule (compilé `expectedMinimumPrime`, `progression_occurrence`).
- q(z) = p_constaté = dernier premier ≤ C⁺(z) : cible effectivement atteinte par le comptage au dernier rayon (compilé `countedPrime`, MATH §6).
- Bond J(z) = rang(q(z)) − (n+1) ≥ 0 : nombre de premiers sautés au-delà du minimum dans la même cellule (= headroom de l'audit du 2026-09-22).

| mesure (300 zéros publiés) | valeur |
|---|---|
| q(z) = p_min(z) (aucun bond, une seule donnée de fait) | 205/300 |
| q(z) > p_min(z) (bond : deux données inégales) | 95/300 |
| premier zéro avec bond | Z19 |
| distribution du bond J | {0: 205, 1: 84, 2: 10, 3: 1} |
| premiers par cellule (min / moyenne / max) | 1 / 1.68 / 4 |
| cellule contenant aussi l'occurrence p_n (C⁻ < p_n) | 88/300 |
| cellule contenant des premiers strictement sous l'occurrence | 9/300 (premier cas Z144) |
| sur les 15 états historiques E071 : cellules à un seul premier, q = p_min | 15/15 |
| q(z) ≥ p_min(z) (le bond va vers l'avant) | 300/300 |

## B. Les cas publiés où les deux données diffèrent (premiers bonds, puis Z100, Z200, Z300)

| zéro | n | k | (C⁻, C⁺] | premiers dans la cellule | p_min | q = p_constaté | bond J |
|---|---|---|---|---|---|---|---|
| Z19 | 18 | 102 | (70.3482, 73.3289] | [71, 73] | 71 | 73 | 1 |
| Z27 | 26 | 140 | (105.9862, 109.5631] | [107, 109] | 107 | 109 | 1 |
| Z34 | 33 | 176 | (147.5321, 151.7662] | [149, 151] | 149 | 151 | 1 |
| Z40 | 39 | 202 | (176.6796, 181.2524] | [179, 181] | 179 | 181 | 1 |
| Z51 | 50 | 254 | (238.9392, 244.1363] | [239, 241] | 239 | 241 | 1 |
| Z56 | 55 | 277 | (266.2266, 271.6383] | [269, 271] | 269 | 271 | 1 |
| Z62 | 61 | 304 | (305.4836, 311.2782] | [307, 311] | 307 | 311 | 1 |
| Z63 | 62 | 308 | (308.4556, 314.2399] | [311, 313] | 311 | 313 | 1 |
| Z64 | 63 | 310 | (311.3700, 317.1806] | [313, 317] | 313 | 317 | 1 |
| Z68 | 67 | 331 | (343.2230, 349.3214] | [347, 349] | 347 | 349 | 1 |
| Z80 | 79 | 386 | (416.9492, 423.5085] | [419, 421] | 419 | 421 | 1 |
| Z84 | 83 | 402 | (437.9100, 444.5773] | [439, 443] | 439 | 443 | 1 |
| Z100 | 99 | 474 | (545.9111, 553.2105] | [547] | 547 | 547 | 0 |
| Z200 | 199 | 897 | (1228.1787, 1237.9515] | [1229, 1231, 1237] | 1229 | 1237 | 2 |
| Z300 | 299 | 1309 | (1983.0385, 1994.5694] | [1987, 1993] | 1993 | 1993 | 0 |

## C. La règle du pivot est aveugle au premier choisi dans la cellule

- Pour tout premier q' de la cellule, ⌈(T log q' − φ)/π⌉ − 1 = k : 300/300 (théorème `pivotCoordinate_eq_of_same_cell`, hors bibliothèque).
- En particulier la règle avec q = p_constaté donne le même k que la règle avec q = p_min : 300/300. Le pivot de la règle n'est pas UN premier, c'est le bloc de premiers de la cellule ; le minimum le fixe, la cible est lue ensuite.

## D. Avance et bonds sur les passages consécutifs publiés Z_j → Z_{j+1}

| passage (299 passages publiés) | valeur |
|---|---|
| Occ(Z_{j+1}) = p_min(Z_j) (avance exacte d'un rang, compilée) | 299/299 |
| p_min(Z_j) atteint par Z_{j+1} | 299/299 |
| q(Z_{j+1}) ≥ q(Z_j) (cible jamais en arrière) | 295/299 |
| q(Z_{j+1}) > q(Z_j) (cible strictement en avant) | 226/299 |
| q(Z_{j+1}) = q(Z_j) (même cible constatée à deux zéros consécutifs) | 69/299 |
| C⁺(Z_{j+1}) > C⁺(Z_j) | 273/299 |

- Les 4 passages où la cible du zéro suivant est SOUS la cible du zéro courant (j, q(Z_j), J(Z_j), q(Z_j+1), J(Z_j+1)) : [(111, 619, 2, 617, 0), (115, 647, 2, 643, 0), (200, 1237, 2, 1231, 0), (285, 1879, 3, 1877, 1)]. Dans chacun, q(Z_j+1) ≥ p_min(Z_j+1) : la cible du suivant n'est jamais sous son propre minimum ; c'est le bond du courant qui dépassait la cible du suivant.
- Exemples de cible constatée identique à deux zéros consécutifs (bond du premier, minimum du second) : [(19, 73), (27, 109), (34, 151), (40, 181), (51, 241), (56, 271), (64, 317), (68, 349)]

## E. Ce que les bonds changent à E081 (révision)

1. E081 affirmait « aucun cas publié où pivot ≠ premier suivant ». C'est faux dès que le pivot est la cible constatée : 95/300 zéros publiés (premier cas Z19) ont q(z) > p_min(z). L'affirmation venait des 15 états historiques, seul régime où la cellule ne contient qu'un premier (largeur log π/T : 0,222 en Z1, 0,048 en Z15, 0,006 en Z300, contre des écarts premiers qui croissent).
2. Les deux données sont distinctes et inégales : le minimum p_{n+1} est imposé par la progression (rigidifiée : n avance de un, l'occurrence avance d'un rang, théorèmes RHV3Lean/RHV6Fresh) ; la cible q(z) est lue au dernier rayon et saute des premiers au-delà du minimum. R₁ = « p_min(z) ≤ C⁺(z) » mesure la non-régression sous le minimum, pas « le pivot est atteint » : ce n'est pas une tautologie, c'est le sens de l'avance ; E081 l'avait confondu parce que sur Z1–Z15 les deux données coïncident.
3. Ce que rigidifient les théorèmes : l'occurrence (avance exacte d'un rang à chaque passage). Ce qui est mesuré, jamais compilé : la cible constatée ne recule pas d'un zéro publié au suivant (295/299) et reste au-dessus du minimum (300/300). Aucun énoncé de maître ne fait de « q(z) ≥ p_min(z) » un théorème ; c'est le constat R₁ lui-même.
4. Au miroir (algèbre compilée, aucun point hors ligne) : V = « C⁺(z*) < p_min(z) » équivaut à q(z*) < p_min(z) ≤ Occ(z*) (`lock_imp_counted_lt_occurrence`) : la cible constatée du miroir doit être STRICTEMENT SOUS SA PROPRE OCCURRENCE, alors que chez tout zéro publié la cible est au-dessus du minimum, donc au-dessus de l'occurrence. V est donc exactement un bond en arrière du miroir par rapport à sa propre occurrence. La rigidité compilée porte sur l'occurrence, non sur la cible ; V reste NON_PRODUIT, ni réfuté ni prouvé par les bonds.
5. Ce qui manque n'est pas « quel pivot » : c'est la cible constatée d'un vrai zéro depuis (β, T), c'est-à-dire le dernier rayon C⁺ lui-même (trueTowerOf). Les bonds montrent que cette cible n'est pas déterminée par le minimum : la même cellule porte 1 à 4 premiers.

```text
TWO_DATA_DISTINCT          = TRUE : q(z) > p_min(z) sur 95/300 zéros publiés (premier cas Z19) ; = sur 205/300 ; E071 15/15 coïncidence
JUMPS_FORWARD_MEASURED     = q(z) ≥ p_min(z) 300/300 ; q(Z_j+1) ≥ q(Z_j) 295/299 ; jamais compilé (rigidité compilée = occurrence seule)
OCCURRENCE_RIGID_COMPILED  = Occ(Z_j+1) = p_min(Z_j) 299/299 (progression_occurrence)
PIVOT_RULE_BLIND_IN_CELL   = 300/300 (même k pour tout premier de la cellule ; pivotCoordinate_eq_of_same_cell)
E081_CLAIM_NO_PUBLISHED_CASE = FALSE (rectifié)
R1_MEANING                 = non-régression sous le minimum, distincte de « pivot atteint » ; pas une tautologie
V_MEANING                  = cible constatée du miroir < Occ(z*) (bond en arrière) ; NON_PRODUIT
MASTERS_MODIFIED           = FALSE
STATUS                     = VERIFICATION
```
