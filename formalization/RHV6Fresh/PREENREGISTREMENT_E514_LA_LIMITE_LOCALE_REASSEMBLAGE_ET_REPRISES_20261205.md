# Pré-enregistrement E514 : la limite locale, réassemblage sur la couche 2 et reprises (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `7883b9fc`. Même paquet, même Lean, même Mathlib, même révision
du paquet externe (Levent Alpöge avec Claude, Apache 2.0). Ordre de l'auteur du 2026-12-05 : définitions
d'Alpöge permises, ses preuves Lean non ; un échec se reprend.

## Quatre modules, écrits et compilés en parallèle

| Module | Contenu |
|---|---|
| `Bridge/StepBM1.lean` | Les trois lemmes classiques encore appelés par `own_HeightLe_nonneg` (E511) : `own_isAlgebraic_of_padic`, `own_exists_ringEquiv_extend`, `own_mk_complex_eq_mk_padicAlgCl`, mêmes énoncés que les originaux, sur Mathlib seul. Puis `own_HeightLe_nonneg'` : énoncé de `HeightLe.nonneg`, par la preuve de `StepBK1` avec ces trois lemmes. |
| `Bridge/StepBM2.lean` | Reprise de `own_lambdaClass_nonneg_and_abs_le` (retiré en E510, `logs/E510BJ1_retires.txt`), énoncé de `lambdaClass_nonneg_and_abs_le`. Puis `own_sum_allowedLoss_mul_log_le`, énoncé de `Data.sum_allowedLoss_mul_log_le`, par notre dérivation. |
| `Bridge/StepBM3.lean` | Reprise de `own_ramifiedColumns_fill_rows` (retiré en E510, `logs/E510BJ4_retires.txt`) : énoncé de `Data.ramifiedColumns_fill_rows`, par notre dérivation à partir de ses entrées directes, écrite en étapes nommées et non recopiée du script. |
| `Bridge/StepBN.lean` | Réassemblage : `own_star_inequality_layer2` (énoncé de (⋆)) à partir de `own_exists_family_covolumeSq_le`, `own_integral_forms_long`, `own_abs_mainHeight_add_remainder_le`, `own_finrank_rows_ne_zero`, `own_le_of_hasLogBound` (StepBJ1–BJ4), sans aucune des cinq entrées originales ; puis le plafond `ceiling_by_own_star_layer2` et la limite locale `local_ceiling_at_offCarrier_junction_layer2` (énoncés de BI3 et BI5). |

Contrôles : `assert_avoids` de chaque énoncé contre son original ; pour `StepBN`, contre `star_inequality` et
les cinq entrées originales ; `audit_external` ; `#print axioms`.
Au plus deux essais par module, plus une compilation de contrôle après un retrait. Un énoncé qui échoue au
second essai est retiré, consigné, repris ensuite.

## Règles de lecture, écrites d'avance

* BM1 : réussite complète si `own_HeightLe_nonneg'` n'a plus de théorème externe hors ceux portés par les
  définitions gardées (`HeightLe`, `PrimePadicIso`, `complexToCp`) ; ceux-ci sont nommés.
* BN : la limite locale n'appelle alors plus (⋆) ni ses cinq entrées, mais leurs entrées de couche 3 ; le
  compte externe ne baissera presque pas. Ce n'est pas la démonstration indépendante.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
