# Pré-enregistrement E508 : retrait des instances externes entrées par nos preuves dans le choix de `d` (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `b70a2060`. Paquet `formalization/RHClosure`, Lean `v4.35.0`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Dépendance GRH : `lsernau/grh-lean`, révision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec Claude, Apache 2.0).

## Objet

E506 (`RESULTATS_E506_20261205.md`) : 8 constantes externes entrent dans la fermeture de
`RHClosure.own_exists_entireL_quadTwist_ne_zero` par la valeur de seize de nos lemmes (cas B) :
`complexPlace`, `Place.toPolishSpace`, `instSecondCountableTopologyComplex_lib`,
`instContinuousAddComplex_lib`, `instValuativeArcComplex`, `ValuativeArc.toIsDomain`, `NeZero.ne._simp_1`,
`instFactPrimeValNat_lib`. E508 réécrit ces pas pour que Lean prenne l'instance ou le lemme de Mathlib.

## Ce qui est modifié et compilé

Modification **en place** de nos fichiers `Bridge/StepBA.lean`, `StepBB.lean`, `StepBC.lean`, `StepBC2.lean`,
`StepBD.lean`, `StepBE2.lean`, `StepBF.lean`, dans les seize lemmes nommés par E506 et nulle part ailleurs
sauf nécessité consignée. L'état d'avant reste dans l'historique git (`b70a2060`).

* Aucun énoncé ne change de sens. Les noms et les types restent les mêmes, à une exception annoncée : dans le
  type de `own_exists_entireL_quadTwist_ne_zero`, l'instance `Fact (Nat.Prime …)` passe de
  `instFactPrimeValNat_lib` à celle de Mathlib ou à une hypothèse locale ; c'est la preuve d'une proposition.
  `Bridge/StepBG.lean` doit continuer de compiler **sans modification** ; sinon l'écart est consigné.
* Moyens permis : instance donnée explicitement, `attribute [-instance]` ou `attribute [-simp]` locaux,
  `simp only` à lemmes Mathlib nommés. Aucun théorème du paquet externe n'est appelé.
* Mesure après réécriture, dans un fichier nouveau `Bridge/AuditE508.lean` (import `Bridge.AuditE506Core`) :
  `frontier_external` et `audit_external` sur `own_exists_entireL_quadTwist_ne_zero`, puis `frontier_external`
  sur les trois énoncés de `StepBG`.

Au plus deux essais de compilation de l'ensemble (`lake build Bridge.StepBG Bridge.AuditE508`). Une constante
qui reste au second essai est consignée comme non retirée, avec le lemme où elle reste.

## Règles de lecture, écrites d'avance

* Réussite complète : la frontière de `own_exists_entireL_quadTwist_ne_zero` ne contient plus aucune des 8
  constantes du cas B. Réussite partielle : le compte de celles qui restent est donné, avec les lemmes.
* Les 10 constantes du cas A (définitions gardées et constantes engendrées) restent : attendu, pas un échec.
* Le nombre de théorèmes externes rendu par `audit_external` est rapporté tel quel et comparé aux 62 d'E505.
  Aucune valeur n'est promise : les définitions gardées peuvent en porter.
* Fermeture indépendante : non obtenue par E508. (⋆), `exists_data` et les définitions restent externes.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
