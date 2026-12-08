# Pré-enregistrement E517 : la limite locale, rebranchement de l'assemblage et couche 5 (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `88b2798c`. Même paquet, même Lean, même Mathlib, même révision
du paquet externe (Levent Alpöge avec Claude, Apache 2.0). Mêmes règles qu'E515 et E516 (essais libres par
ordre de l'auteur ; pas de `sorry`, d'axiome, de sortie fabriquée ; une transcription n'est pas comptée ;
définitions permises, code Lean non).

## Cibles (un module par agent, en parallèle)

| Module | Cible |
|---|---|
| `Bridge/StepBR1.lean` | Rebranchement : limite locale au raccord sur les couches 3 et 4, en levant les sept rentrées mesurées par `StepBQ1` (théorème B sur `StepBP2` ; équation du reste sur notre comparaison d'échelles ; comparaison des volumes sur `StepBP7`/`StepBQ2`/`StepBQ6`) et en branchant `StepBQ2`–`BQ8` ; mesure des originaux restants |
| `Bridge/StepBR2.lean` | Bascule, un niveau plus bas : `exists_isGoodDatum_of_invariant`, `evaluatedDatum_out`, `exists_last_stage_map`, `IsAdmissibleComb.smul/map/pure` |
| `Bridge/StepBR3.lean` | Bascule : `exists_isAdmissibleComb_unfolding`, `exists_stage_cut`, `unfoldStage_even` |
| `Bridge/StepBR4.lean` | Moments : `Filling.re_trace_besselS_le`, `sum_norm_amplitudeSum_le`, `sum_le_of_positive_type`, `amplitudeSum_split`, `amplitudeSum_besselS_one`, `IsCentralProj.self_adjoint` ; `le_totient_mul_log` |
| `Bridge/StepBR5.lean` | Lignes grossières : `hasRoute_succ`, `endPeriod_le`, `exists_mul_endPeriod_mem_embValRing`, `exists_isTidy_integral_eq_gridPeriod`, `hookNumber_le`, `hookNumber_pos`, `innerAt_eq_stdClassSum`, `gramForm_mem_embValRing` |
| `Bridge/StepBR6.lean` | Colonnes : `span_isShort_eq_top`, `finrank_ker_one_sub_centralGen_le`, `Data.weylNormSq_Bmu_le`, `IsCentralProj.sum_norm_conv_le`, `card_stdClasses_le_exp` |
| `Bridge/StepBR7.lean` | Rapport des volumes : `exists_comparison_forms`, `heightLe_inv_heckeValueProd_div`, `exists_auerbach`, `normSqAt_starProjection_le`, `norm_map_inner_le` |
| `Bridge/StepBR8.lean` | Socle : `exists_data` et la définition `Data` — relevé complet des théorèmes qui entrent par les définitions (`Parameters.c`, `Data.N`, instances `HasLogBound`), et redémonstration de ce qui est à portée (`exists_prime_modEq_one_log_mem`, lemmes `hasLogBound_*`) |

## Règles de lecture

* Aucun module ne donne à lui seul la limite locale indépendante.
* BR1 rend le compte d'`audit_external` de la limite locale et la liste des originaux des couches 1 à 4 encore
  présents, tels quels.
* BR8 est d'abord une mesure : combien des ≈ 3 800 théorèmes du socle viennent de preuves logées dans des
  définitions, et lesquelles.
* Un nœud où l'agent ne parvient qu'à une transcription est rendu « non obtenu ».
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
