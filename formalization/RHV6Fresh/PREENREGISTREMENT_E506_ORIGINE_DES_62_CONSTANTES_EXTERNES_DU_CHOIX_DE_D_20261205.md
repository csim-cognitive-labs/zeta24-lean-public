# Pré-enregistrement E506 : origine des 62 théorèmes externes restés dans la fermeture du choix de `d` (2026-12-05)

Écrit avant compilation. Suite d'E505, dépôt privé, `main` `1f2c04af`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0).

## Objet

E505 visait 0 théorème externe dans la fermeture de `RHClosure.own_exists_entireL_quadTwist_ne_zero`.
L'audit en rend 62 (et 21 autres constantes externes). Aucun des 34 théorèmes nommés de la chaîne externe n'y
figure. La lecture « entrée par résolution d'instances » écrite dans `RESULTATS_E505_20261204.md` n'est pas
vérifiée. E506 la vérifie ou la réfute. E506 est une mesure : aucun énoncé mathématique.

## Ce qui est compilé

`Bridge/AuditE506.lean` (import `Bridge.StepBG`), deux commandes et leurs appels.

1. `frontier_external nom` : parcourt la fermeture de `nom` (types et valeurs, comme `audit_external`) et liste
   toutes les arêtes directes `parent → enfant` où `enfant` vient du paquet externe (modules `Lib.*`, `New.*`,
   `Main`, `Statements`, `Challenge`) et `parent` n'en vient pas. Pour chaque arête : le module du parent, et si
   l'enfant apparaît dans le type du parent, dans sa valeur, ou dans les deux. Sortie groupée par enfant, puis
   compte des parents distincts et des enfants distincts.
2. `trace_external nom : cible` : un plus court chemin de dépendance de `nom` à `cible`, chaque constante avec
   son module et sa nature (théorème, définition, instance, autre).

Appels :

* `frontier_external RHClosure.own_exists_entireL_quadTwist_ne_zero` ;
* `trace_external RHClosure.own_exists_entireL_quadTwist_ne_zero : c` pour `c` dans
  `HasGaussianIntegral.integral_exp_eq`, `isAddHaarMeasure_pi`, `map_mulVec_haar`,
  `instSecondCountableTopologyComplex_lib`, `instContinuousAddComplex_lib`, `instFactPrimeValNat_lib`,
  `instHasGaussianIntegralComplexOfNatRealHPowNorm`, `instValuativeArcComplex`, `Place.toPolishSpace`,
  `ValuativeArc.toIsDomain` (noms repris de l'audit d'E505 ; un nom que Lean ne résout pas est corrigé d'après
  le journal `logs/E505BF_essai2.log` et la correction est consignée) ;
* `frontier_external` sur chacun des 29 énoncés `own_…` d'E505, pour dater l'entrée de chaque constante externe.

Au plus deux essais de compilation. Une commande qui bloque au second essai est retirée et consignée avec ses
erreurs.

## Règles de lecture, écrites d'avance

* Cas A : toutes les arêtes de frontière vont vers des définitions externes présentes dans les énoncés
  (`gaussianMonomial`, `gaussianTheta`, `thetaTailIntegral`, `gaussianMellin`, `quadTwist`, `entireL`, `chiK`)
  ou vers des constantes qu'elles engendrent. Alors les 62 théorèmes sont portés par les définitions gardées,
  pas par nos preuves ; les retirer demande nos propres définitions, pas d'autres preuves.
* Cas B : au moins une arête part de la valeur d'un de nos lemmes vers une instance ou un théorème externe qui
  n'est pas dans le type de ce lemme. Alors la constante entre par notre preuve ; le lemme et le pas sont
  nommés ; la retirer demande de réécrire ce pas (instance Mathlib donnée explicitement).
* Les deux cas peuvent coexister ; le compte de chacun est donné.
* E506 ne retire aucune constante. Toute réécriture est un travail séparé, pré-enregistré à part.
* Fermeture indépendante : non obtenue par E506, quel que soit le résultat. (⋆), l'existence des données et les
  lemmes de structure sur les places restent externes.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.

## Note hors E506 : la voie historique du comptage au dernier rayon de la seconde Tour

Relevé de lecture, sans compilation nouvelle, sur `RHV6Fresh/Direct/PairTowers.lean`,
`RHV6Fresh/Terminal/ConsecutiveChainContradiction.lean` et `RHV6Fresh/Terminal/ReadingArithmetic.lean`.

* `mirror_occurrence_reading_contradicts_expected_deficit` prend **deux hypothèses** : la lecture
  (`Occ(z*) ≤ C⁻`) et le déficit (`C⁻ < p_min(z)`). Le déficit y est une hypothèse, pas un théorème.
* Sous consécutivité stricte, `secondTower_verification_iff_not_reads_of_consecutive` : le déficit est
  exactement la négation de la lecture, sur la même seconde Tour.
* `secondTower_reads_occurrence_iff_coordinate_lt` : la lecture équivaut à « `Occ(z*)` et `p_min(z*)` dans deux
  anneaux différents de `z*` ». Condition suffisante compilée : `T·log(p_min(z*)/Occ(z*)) ≥ π`
  (`secondTower_reads_of_gap_ge_pi`).
* Seul fait sans condition au dernier rayon : `C⁻ < p_min(z*)` (`secondTower_cell_contains_own_expected`).

Conséquence : démontrer la lecture obligatoire réfuterait le déficit au lieu de le contredire. Une contradiction
sur ce comptage demande que **les deux** soient établis par deux voies indépendantes ; le corpus n'en établit
aucun des deux pour un porteur OFF. Aucun énoncé n'est posé ici.

## Avenant du 2026-12-05, 10 h 20 UTC, écrit avant le troisième essai

Écart à la règle des deux essais, sur indication de l'auteur (la machine a 8 cœurs et 32 Go, un seul cœur est
occupé).

* Essai 1 : erreur `Std.TreeMap.fold` inconnu (`logs/E506_essai1.log`, `EXIT=1`).
* Essai 2 : lancé à 08 h 05, toujours en cours à 10 h 11 (2 h 06, un cœur à 100 %, 455 Mo de mémoire propre),
  aucune sortie. Il n'est pas arrêté ; s'il termine, son journal est gardé et comparé.
* Essai 3 : mêmes mesures, mêmes cibles, mêmes règles de lecture. Deux changements techniques seulement :
  1. les commandes passent dans `Bridge/AuditE506Core.lean`, avec une table d'arêtes sans recopie de tableau
     à chaque ajout et un test « externe » par module mis en cache ;
  2. les 40 appels sont répartis dans six fichiers `Bridge/AuditE506a.lean` … `AuditE506f.lean`, compilés en
     parallèle par un seul `lake build`.
* Aucun énoncé mathématique n'est ajouté. `Bridge/AuditE506.lean` (essai 2) n'est pas modifié.
* Essai 3 : au plus deux compilations. Un appel qui bloque encore est retiré et consigné.
