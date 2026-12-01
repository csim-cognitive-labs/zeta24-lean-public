# E371 — Anatomie de l'Archétype B (séjours internes mod 6)

Commande : `python3 -I e371_dwell_anatomy.py .` (Python 3 + numpy, graine 20261025). Durée mesurée : 4 s pour les deux horizons
(10^6 et 10^7) avec 100 permutations chacun. Toutes les assertions passent (`ALL ASSERTIONS PASSED`).
Sorties : `e371_results.json`, `e371_prefix_D.csv` (X = 10^7, une ligne par 1000 transitions ; `e371_prefix_D_X*.csv` par horizon),
`e371_dwell_lengths.csv` (distribution des longueurs de blocs maximaux par état et horizon).

Convention : premiers p > 3, état = p mod 6 ∈ {1, 5}, transition = deux premiers consécutifs. `O = N1• − N5•` (indices de départ).

## Identités (vérifiées à chaque préfixe par assertion ; démontrées dans `RHV6Fresh/Terminal/GrammarDwellDecomposition.lean`)
* `D = N11 − N55 = O − (N15 − N51)` et `|N15 − N51| ≤ 1` à tout préfixe ; donc `|D − O| ≤ 1`.
* `N11 = Σ_{blocs maximaux en état 1} (longueur − 1)` (A3 numérique, vérifié ; non démontré en Lean).

## Résultats (observations)
| X | transitions | N11 | N15 | N51 | N55 | D | O | max abs D | changements de signe de D | plus longue excursion sans retour à 0 |
|---|---|---|---|---|---|---|---|---|---|---|
| 10^5 | 9 589 | 1 915 | 2 868 | 2 869 | 1 937 | −22 | −23 | | | |
| 10^6 | 78 495 | 16 394 | 22 837 | 22 837 | 16 427 | −33 | −33 | 135 | 0 | 78 447 |
| 10^7 | 664 576 | 142 910 | 189 283 | 189 284 | 143 099 | −189 | −190 | 362 | 0 | 664 528 |

* D est négatif de façon persistante (aucun changement de signe, 18 retours à 0 seulement, tous au début) : sa dérive suit
  celle de O (biais de Chebyshev entre classes 1 et 5 mod 6) ; |D| reste très inférieur au nombre de transitions
  (0,28 % à 10^6, 0,03 % à 10^7) mais n'est PAS borné sur ces horizons (max |D| 135 puis 362). Observation, pas une loi.
* Blocs : longueur moyenne 1,718 (état 1) / 1,719 (état 5) à 10^6 ; 1,755 / 1,756 à 10^7 ; longueur maximale 11/10 puis 13/12.
* Sommes pondérées par type à 10^7 (g = q − p) : 11 : 2 378 538 ; 15 : 2 777 272 ; 51 : 2 476 528 ; 55 : 2 367 648. Par
  `log q − log p` : 2,897 ; 4,778 ; 3,791 ; 3,044.

## Témoin : permutation des g à transition fixée (100 tirages)
Préservé exactement (assertions) : N11, N15, N51, N55, D, O, la suite des classes, les sommes de g par type. NON préservé :
positions des premiers, sommes de `log q − log p` par type (positions reconstruites par somme cumulée depuis p0), extremum
préfixe de `D_g = Σ_{11} g − Σ_{55} g`. Rang du réel (fraction des tirages ≤ réel) à 10^7 : dlog11 1,00 ; dlog15 0,74 ;
dlog51 0,04 ; dlog55 0,96 ; dlog(11)−dlog(55) 0,65 ; max |D_g| préfixe 0,20. Les sommes `dlog` des types 11, 55 (haut) et 51 (bas)
sortent du centre du témoin ; avec 100 tirages et 5 statistiques testées, sans correction de tests multiples : à lire comme
indication descriptive, non comme effet démontré. Le témoin ne dit rien sur la causalité.

## Chiffre de référence de la mission (extrémité droite ≤ 1 132 490,66)
Attendu 18 415 / 25 572 / 25 571 / 18 497 (88 055 transitions). Obtenu 18 415 / 25 573 / 25 573 / 18 497 (88 058 transitions,
dernier premier 1 132 487). **N11 et N55 coïncident exactement (D = −82 reproduit)** ; N15, N51 diffèrent de +1 et +2.
Explication établie : le chiffre de référence N15 − N51 = +1 est impossible pour un préfixe de premiers consécutifs > 3 (le
premier est 5, état 5, d'où N15 − N51 ∈ {0, −1} par télescopage) ; il l'est pour un préfixe commençant à 7 (état 1), mais
aucun préfixe (> 3 ni > 5) ne reproduit les quatre nombres exactement (scan des préfixes autour de 88 055). La sélection de la
mission (par borne arithmétique associée aux hauteurs de zéros) n'est donc pas un préfixe contigu de la suite des premiers
sous cette convention ; l'écart exact (convention d'extrémité ou de départ) n'est pas identifié ici.
