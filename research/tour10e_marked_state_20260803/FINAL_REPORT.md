# Tour 10E — vérification numérique CIBLÉE de la chaîne d'état marqué

```text
STATUT      = INFORMATIF ET EXPLORATOIRE
              NON NORMATIF
              AUCUNE PRÉMISSE DE PREUVE
CE N'EST PAS L'EXPÉRIMENTATION GLOBALE FINALE.
DATE        = 2026-08-03
SCRIPT      = run_marked_state_check.py
SORTIE      = RESULTS.json
CENSUS      = 1 000 000 premiers (p_max = 15 485 863), non recalculé par régime
DÉTERMINISME= vérifié
VERDICT     = PASS
```

## Portée

Chaque test compare **les deux côtés** d'un théorème compilé dans
`Round26M58MarkedState{Geometry,CumulativeOperator,Energy,Gram,B4Comparison}.lean`.
Les cellules dégénérées contribuent exactement `0` à toutes les sommes (convention Lean
`x/0 = 0`, et les trois formes s'annulent en `a = b`) : seules les cellules non dégénérées
sont énumérées, ce qui rend accessible la grille jusqu'à `e^U = 10^5`.

## Résultats — six régimes

| `e^U` | cellules | `B4` | `CM` (centrée) | `GEO` | `MS` (état marqué) | `L` | `L²e^{−U}` | %CM | %GEO |
|---|---|---|---|---|---|---|---|---|---|
| 200 | 43 | 0.3675 | 0.3596 | 0.0079 | 0.2257 | 14 | 0.980 | 36.0 | 0.8 |
| 600 | 115 | 0.2886 | 0.2861 | 0.0024 | 0.2162 | 19 | 0.602 | 28.6 | 0.2 |
| 1 500 | 250 | 0.2732 | 0.2715 | 0.0017 | 0.2190 | 27 | 0.486 | 27.2 | 0.2 |
| 5 000 | 724 | 0.3009 | 0.3001 | 0.0008 | 0.2598 | 34 | 0.231 | 30.0 | 0.1 |
| 20 000 | 2 502 | 0.2584 | 0.2581 | 0.0003 | 0.2363 | 56 | 0.157 | 25.8 | 0.0 |
| 100 000 | 10 764 | 0.2524 | 0.2523 | 0.0001 | 0.2410 | 70 | 0.049 | 25.2 | 0.0 |

### Identités exactes — toutes vérifiées

| Identité | Théorème Lean | Résidu relatif max |
|---|---|---|
| `B4 = Σd²/w + ΣG/w` | `thetaScaleFourMellinEnergy_eq_global_mean_variance_sum` | 1.3e−13 |
| `Σd²/w = MS + croisé + dérive` | `centeredMeanEnergy_eq_global_weighted_state_energy` | 2.5e−15 |
| `état = (3/4)a + C` | `cellAffineState_eq_affine` | 1.5e−11 (absolu) |

### Bornes prouvées — toutes respectées

`geometricContribution_sum_le_exp` (`GEO ≤ (9/16)e^U`),
`geometricContribution_sum_le_of_maxCellLength` et `driftContribution_sum_le_of_maxCellLength`
(`≤ (9/64)L²e^{−U}`), et les **deux** comparaisons bidirectionnelles
`thetaScaleFourMellinEnergy_le_two_weighted_plus_remainder` /
`weightedMarkedStateEnergy_le_two_B4_plus_remainder`.

### Contrôle négatif

Constante de cellule décalée d'un indice premier : l'identité affine `ID3` casse (erreur 7.09).

**Portée exacte du contrôle** : `ID1` (décomposition moyenne/variance) **ne casse pas**, et c'est
correct — c'est une identité purement algébrique en `(a,b,C)`, valable pour **tout** `C`. Elle
n'est donc **pas** discriminante sur le contenu arithmétique. Seule `ID3` l'est.

## Exposants empiriques

| `e^U` | `log B4/U` | `log L/U` | `log(L²e^{−U})/U` |
|---|---|---|---|
| 200 | −0.189 | 0.498 | −0.004 |
| 1 500 | −0.177 | 0.451 | −0.099 |
| 20 000 | −0.137 | 0.406 | −0.187 |
| 100 000 | −0.120 | 0.369 | −0.262 |

`B4` et `MS` sont **stables** (≈ 0.25 et ≈ 0.24), la contribution géométrique s'effondre, et
`L²e^{−U}` **décroît** empiriquement. **Aucune de ces observations n'est une preuve** : la
borne compilée sur `L` reste `L ≲ e^U` (Bertrand), ce qui laisse `L²e^{−U}` de taux `1`.

## Réconciliation §7 — le majorant du Tour 10D est STRICTEMENT PLUS FAIBLE

| `e^U` | majorant pondéré 10D | `MS` | majorant / `MS` | majorant / `B4` |
|---|---|---|---|---|
| 200 | 129.7 | 0.2257 | 575 | 130 |
| 600 | 393.6 | 0.2162 | 1 821 | 394 |
| 1 500 | 801.9 | 0.2190 | 3 662 | 802 |

Le majorant du Tour 10D **croît** ; l'énergie d'état marqué est **stable**. Le rapport passe de
575 à 3 662. La route pondérée à deux blocs du Tour 10D est donc, sur cette grille,
**strictement plus faible** que la route d'état marqué.

## Ce que cette expérience NE dit PAS

```text
- elle ne prouve RIEN ; une expérimentation finie ne prouve pas RH ;
- aucune extrapolation asymptotique n'est autorisée ;
- la décroissance observée de L²e^{−U} n'est PAS une borne :
  la seule borne compilée sur les écarts premiers est de type Bertrand ;
- la stabilité de MS n'est PAS une bornitude : sur cette fenêtre,
  |θ(x) − x| se comporte comme √x, ce qui est précisément le régime
  que la conclusion cherchée doit établir — pas le supposer.
```
