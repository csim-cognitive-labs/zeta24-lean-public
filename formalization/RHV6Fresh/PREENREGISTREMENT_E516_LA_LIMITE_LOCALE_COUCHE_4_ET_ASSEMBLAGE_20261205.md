# Pré-enregistrement E516 : la limite locale, couche 4 et assemblage sur la couche 3 (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `485680ca`. Même paquet, même Lean, même Mathlib, même révision
du paquet externe (Levent Alpöge avec Claude, Apache 2.0). Mêmes règles qu'E515 (essais libres par ordre de
l'auteur ; pas de `sorry`, d'axiome, de sortie fabriquée ; une transcription n'est pas comptée ; définitions
permises, code Lean non).

## Cibles (un module par agent, en parallèle)

| Module | Cible |
|---|---|
| `Bridge/StepBQ1.lean` | Assemblage : (⋆), le plafond et la limite locale au raccord rebâtis sur la couche 3 (théorèmes A, B, C, dimension de la cible, borne grossière, échelles par nos preuves de `StepBP1`–`BP8`, `StepBM2`, `StepBJ1`), avec la liste exacte des originaux encore dans la fermeture |
| `Bridge/StepBQ2.lean` | `Data.heightLe_liftVolume_ratio` par une vraie dérivation, et ses entrées à portée |
| `Bridge/StepBQ3.lean` | `Data.seesaw` et ses entrées à portée |
| `Bridge/StepBQ4.lean` | `Fits.exists_translate_finrank_comap_le`, `bad_share_le` |
| `Bridge/StepBQ5.lean` | `Data.crude_rows` et ses entrées à portée |
| `Bridge/StepBQ6.lean` | `exists_isTriangle`, `hasSum_inner_triLift`, `CostsSquares.mul`, `CostsSquares.of_norm_sq_eq_mul_card_zpow`, `relIndex_ne_zero_of_isLevel`, `inner_iotaAtLevel`, `stdLevelIndex_lastResLevel_eq` |
| `Bridge/StepBQ7.lean` | `classNumber_le` (Minkowski), `exists_row_for_all_twists`, `denominatorLe_rowBudget` |
| `Bridge/StepBQ8.lean` | `Data.finrank_rows_le_mass`, `Data.normSqAt_goodProjTranslate_le`, `Data.span_short_ramifiedColumns`, `Data.weylNormSq_Bmu_le`, `Data.exists_indexDvd_Bmu_divisible` |

## Règles de lecture

* Aucun module ne donne à lui seul la limite locale indépendante.
* BQ1 : le résultat attendu est un énoncé de la limite locale dont la preuve n'appelle directement aucun des
  nœuds des couches 1 à 3 ; la liste des originaux qui restent dans sa fermeture (par les entrées de la
  couche 4) est rendue telle quelle, sans promesse sur son contenu.
* Un nœud où l'agent ne parvient qu'à une transcription est rendu « non obtenu ».
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
