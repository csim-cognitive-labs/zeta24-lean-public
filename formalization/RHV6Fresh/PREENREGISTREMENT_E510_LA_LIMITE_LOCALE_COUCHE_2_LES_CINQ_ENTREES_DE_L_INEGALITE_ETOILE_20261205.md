# Pré-enregistrement E510 : la limite locale, couche 2, les cinq entrées de l'inégalité (⋆) (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `65fef86b`. Paquet `formalization/RHClosure`, Lean `v4.35.0`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Dépendance GRH : `lsernau/grh-lean`, révision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec Claude, Apache 2.0).

Suite d'E509 sous le même ordre de l'auteur (définitions d'Alpöge permises, ses preuves Lean non ; trouver la
limite locale par notre démonstration ; reprendre en cas d'échec).

## Ce qui est compilé

Quatre modules isolés, écrits et compilés en parallèle, chacun important `Bridge.StepBI` au plus. Dans chacun,
l'énoncé `RHClosure.own_…` a **l'énoncé de l'original** et est démontré **sans appeler l'original**, par notre
dérivation à partir des entrées directes de l'original (les lemmes que sa preuve appelle), qui restent externes
à cette couche et sont listées dans le rapport.

| Module | Énoncés | Original |
|---|---|---|
| `Bridge/StepBJ1.lean` | `own_le_of_hasLogBound`, `own_abs_mainHeight_add_remainder_le`, `own_heightPerRow_le` | `Data.le_of_hasLogBound`, `Data.abs_mainHeight_add_remainder_le`, `Data.heightPerRow_le` |
| `Bridge/StepBJ2.lean` | `own_exists_family_covolumeSq_le` | `Data.exists_family_covolumeSq_le` (théorèmes A et B ensemble) |
| `Bridge/StepBJ3.lean` | `own_integral_forms_long` | `Data.integral_forms_long` (théorème C) |
| `Bridge/StepBJ4.lean` | `own_finrank_rows_ne_zero` | `Data.finrank_rows_ne_zero` |

Pour BJ1, les entrées directes au-dessus du socle de `Data` sont peu nombreuses (E509 : 3, 3 859 et 3 824
théorèmes externes contre un socle de 3 809) : l'agent redémontre aussi ces entrées directes quand elles sont
des faits d'analyse ou d'arithmétique élémentaire, et consigne celles qu'il laisse.

Contrôles dans chaque module : `assert_avoids` de chaque énoncé contre son original et contre
`star_inequality` ; `audit_external` ; `#print axioms`.

Au plus deux essais de compilation par module. Un énoncé qui échoue au second essai est retiré et consigné
avec ses erreurs ; il sera repris par un autre découpage, pas abandonné.

## Règles de lecture, écrites d'avance

* E510 ne donne pas la démonstration indépendante : chaque énoncé appelle encore les entrées de la couche 3.
* Réussite d'un énoncé : compile, évite son original, axiomes ⊆ {`propext`, `Classical.choice`, `Quot.sound`}.
  Le compte externe est rapporté tel quel et comparé à E509. Une baisse est attendue pour BJ1 seulement.
* Le rapport de chaque module donne la liste des entrées de la couche 3 avec la longueur de leurs preuves :
  c'est le plan de la couche suivante.
* Le réassemblage (⋆) à partir des quatre modules est un travail séparé, après E510.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
