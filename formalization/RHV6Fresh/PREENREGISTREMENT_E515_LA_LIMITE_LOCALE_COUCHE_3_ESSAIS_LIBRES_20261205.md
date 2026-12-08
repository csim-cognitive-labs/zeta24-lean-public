# Pré-enregistrement E515 : la limite locale, couche 3, essais libres (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `7915aed5`. Même paquet, même Lean, même Mathlib, même révision
du paquet externe (Levent Alpöge avec Claude, Apache 2.0).

## Changement de règle, par ordre de l'auteur (2026-12-05)

« Tente tous les essais que tu veux. Il faut aboutir. Même des essais libres de toute contrainte. »
La limite de deux compilations par module est levée pour cet objectif. Les agents compilent autant de fois
que nécessaire, y compris sur des fichiers d'essai, et lisent les buts intermédiaires.

Restent en vigueur : aucun `sorry`, `admit`, axiome, `native_decide` dans un énoncé rendu ; aucune sortie
fabriquée ; les échecs sont consignés ; une transcription du script d'Alpöge n'est pas comptée comme notre
preuve (les définitions sont permises, pas le code) ; l'hypothèse de Riemann n'est pas démontrée par ce
travail, la preuve est de Levent Alpöge avec Claude.

Ce qui est consigné par module : le nombre d'essais, la ligne de fin du dernier journal, les contrôles
(`assert_avoids`, `audit_external`, `#print axioms`), et la liste des entrées laissées externes.

## Cibles (un module par agent, en parallèle)

Chaque énoncé `RHClosure.own_…` a l'énoncé de l'original, ne l'appelle pas, et descend aussi loin que l'agent
peut aller : les entrées directes sont redémontrées à leur tour quand elles sont à portée.

| Module | Cible |
|---|---|
| `Bridge/StepBP1.lean` | théorème B : `Data.enough_forms`, `exists_few_translates`, `exists_extend_basis_of_span_eq_top` |
| `Bridge/StepBP2.lean` | remplissage : `Data.ramifiedColumns_fill_rows` par une vraie dérivation (la version de `StepBM3` suit le script de l'original et n'est pas comptée), `Data.finrank_rows_le_mass` |
| `Bridge/StepBP3.lean` | théorème A : `Data.short_forms`, `Data.sum_allowedLoss_mul_log_le`, `IndexDvd.sup`, `Data.N_prime`, `Data.log_N_mem_window` |
| `Bridge/StepBP4.lean` | hauteurs des volumes : `Data.heightLe_volume_ratio_sq`, `Data.heightLe_liftVolume_ratio` |
| `Bridge/StepBP5.lean` | `Data.heightLe_volume_rows`, `norm_map_det_gram_le`, `LevelForm.covolumeSq_le` (sur notre Hadamard), `covolumeSq_elim_le` |
| `Bridge/StepBP6.lean` | branchement du théorème C : `own_integral_forms_long` sans `Data.le_of_hasLogBound` ni `HeightLe.*` originaux, sur nos hauteurs (`StepBK1`, `StepBM1`), instances externes sur `ℂ` retirées comme en E508 |
| `Bridge/StepBP7.lean` | `Data.volume_iota_eq_prod_liftVolume` |
| `Bridge/StepBP8.lean` | `exists_isFitFamily` |

## Règles de lecture

* Aucun de ces modules ne donne à lui seul la limite locale indépendante. Le but mesuré est la baisse du
  compte de théorèmes externes sous chaque nœud et la liste de ce qui reste.
* Un nœud où l'agent ne parvient qu'à une transcription est rendu comme « non obtenu », avec ce qui bloque.
