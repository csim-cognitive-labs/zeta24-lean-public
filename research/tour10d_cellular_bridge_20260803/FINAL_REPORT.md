# Tour 10D — vérification numérique BORNÉE du pont cellulaire

```text
STATUT      = INFORMATIF ET EXPLORATOIRE
              NON NORMATIF
              AUCUNE PRÉMISSE DE PREUVE
              UTILISABLE POUR CLASSER LES TESTS
CE N'EST PAS L'EXPÉRIMENTATION GLOBALE FINALE.
DATE        = 2026-08-03
SCRIPT      = run_cellular_bridge_check.py
SORTIE      = RESULTS.json
DÉTERMINISME= vérifié (re-run identique)
VERDICT     = PASS
```

## Portée exacte

Chaque test compare **les deux côtés** d'un théorème **réellement compilé** dans
`Round26M58DynamicCellTwoBlockBridge.lean`. Aucun ratio n'est publié sans inégalité prouvée
correspondante. Aucune conclusion asymptotique n'est tirée de cette grille finie.

Les définitions Python reproduisent à l'identique `p`, `g`, `aT`, `phiOf`, `innovationJ`,
`windowBreak`, `scaleSubBreak`, `canonicalTHorizon`, `blockKernelWeight`, `energyTerm`,
`scaleBlockPairEnergy`. Les énergies de bloc sont calculées par la **somme double exacte**,
jamais via les sommes partielles `P(k)` — le chemin de calcul est donc indépendant de celui
des théorèmes testés.

## Régimes couverts

| `e^U` | `N` | `M` | cellules | non dégénérées | T1 err. rel. | poids min | T5 ratio | T7 `Σw·e^U` |
|---|---|---|---|---|---|---|---|---|
| 60 | 120 | 60 | 7 200 | 18 | 5.6e−17 | 0.0 | 0.0212 | 0.0881 |
| 200 | 400 | 200 | 80 000 | 43 | 5.6e−17 | 0.0 | 0.0102 | 0.0521 |
| 600 | 1 200 | 600 | 720 000 | 115 | 5.6e−17 | 0.0 | 0.0024 | 0.0184 |
| 1 500 | 3 000 | 1 500 | 4 500 000 | 250 | 1.7e−16 | 0.0 | 0.0013 | 0.0127 |

## Tests positifs — tous PASS sur les quatre régimes

| Test | Théorème Lean testé | Résultat |
|---|---|---|
| T1 | `dynamic_pairwise_innovation_form_eq_cell_sum` — noyau accumulé `J·K·J` vs `Σ w·bloc²` | identité à ≤ 1.7e−16 |
| T1b | `dynamicPairwiseInnovationForm_nonneg` | ≥ 0 partout |
| T2 | `dynamicPairCellWeight_nonneg` | poids min = 0.0, jamais négatif |
| T3a | `dynamic_cell_canonical_endpoints` | 0 violation |
| T3b | `dynamic_cell_scale_block_eq_Ico` | 0 violation |
| T4a | `dynamic_cell_left_endpoint_le` (`hmy` déchargé) | 0 violation |
| T4b | `canonical_extension_left_endpoint_le` (`my' ≤ i`) | 0 violation |
| T4c | `canonical_left_endpoint_mono` | 0 violation |
| T5 | `dynamic_cell_two_block_coercivity` | 0 violation |
| T6 | `dynamicPairwiseInnovationForm_le_weighted_two_block_energy` | vérifié |
| T7a | `dynamicPairCellWeight_row_sum_eq` (télescopage) | 0 violation |
| T7b | `dynamicPairCellWeight_row_sum_le` (multiplicité ≤ `1/e^U`) | 0 violation |

## Contrôles négatifs — cassent comme attendu

| Contrôle | Ce qui est cassé | Effet observé |
|---|---|---|
| NEG-1 | correspondance d'échelle : facteur **3** au lieu de 4 dans `scaleSubBreak` | `T3` endpoints : **47 violations** ; `T3` bloc = `Ico` : **47 violations** ; `T4a` : 47 violations |
| NEG-2 | paramètre étendu **`p(i+1)`** au lieu de `p(i+2)` | `T4a` `hmy` : **10 violations** |
| NEG-3 | déterminisme (re-run) | identique |

Les contrôles négatifs discriminent : le pont n'est pas une tautologie de codage.

## OBSERVATION NÉGATIVE CENTRALE — à ne pas dissimuler

La recomposition pondérée est **compilée et numériquement vérifiée**, mais elle est
**massivement lâche**, et son majorant **croît** :

| `e^U` | LHS `dynamicPairwiseInnovationForm` | RHS pondéré à deux blocs | rapport |
|---|---|---|---|
| 60 | 0.4334 | 54.32 | 125 |
| 200 | 0.3796 | 129.69 | 342 |
| 600 | 0.2920 | 393.64 | 1348 |
| 1 500 | 0.2661 | 801.91 | 3013 |

Le membre de gauche est stable (≈ 0.27–0.43) ; le membre de droite croît approximativement
linéairement en `e^U`. **La recomposition pondérée ne peut donc PAS, telle quelle, produire une
majoration sous-exponentielle.** Elle remplace un objet non contrôlé par une somme d'objets
non contrôlés, plus grande de trois ordres de grandeur à `e^U = 1500`.

C'est cohérent avec le fait, prouvé par ailleurs, qu'aucune contraction de coefficient `< 1`
n'est compilée nulle part.

## Ce que cette expérience NE dit PAS

```text
- elle ne prouve RIEN : une expérimentation finie ne prouve pas RH ;
- elle n'autorise aucune extrapolation asymptotique ;
- elle ne valide aucune étape non testée ;
- le ratio T5 décroissant (0.0212 → 0.0013) N'EST PAS une tendance
  asymptotique : c'est une observation sur quatre points d'une grille finie ;
- la croissance du RHS n'est pas non plus une réfutation formelle :
  c'est une observation numérique bornée.
```
