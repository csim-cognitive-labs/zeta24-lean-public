# Pré-enregistrement E503 : mesure des dépendances du reste exact à deux échelles (2026-12-04)

Écrit avant compilation. Suite d'E502, dépôt privé, `main` `c387a03e`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0).

## Ordre de l'auteur

Parmi les maillons encore externes, attaquer celui qui est le plus proche de la logique de la solution et de la
méthode d'Alpöge. Choix : le reste exact à deux échelles (`Data.remainder_eq`), premier maillon de leur chaîne
(reste exact, puis (⋆), fenêtre, Landau). Le choix du premier `d` est un lemme d'appui du critère, pas un maillon
de la chaîne du plafond.

## Objet

Aucun énoncé nouveau. Un module d'audit, `Bridge/AuditE503.lean`, qui applique `audit_external` (fermeture
transitive, E500) à sept constantes externes :

`Data.remainder_eq`, `re_logDerivMean_one`, `primeError_eq_sum`, `exists_data`, `Data.heightPerRow_le`,
`star_inequality`, `exists_entireL_quadTwist_ne_zero`.

Réussite : le module compile et les sept listes sont dans le journal. Au plus deux essais.

## Règles de lecture, écrites d'avance

* La mesure dit combien de théorèmes externes porte chaque maillon. Elle ne démontre rien.
* Le reste exact est une identité entre `Data.remainder` et trois valeurs de `primeError`. Ses définitions
  (`Data`, `primeSum`, `mainAsk`, `tops`, `thick`, `placeOfInt`) sont les leurs et seront gardées, comme
  `primeError` et `entireL` l'ont été en E500.
* La suite (pré-enregistrement séparé) dépendra de la mesure : si la fermeture de `Data.remainder_eq` est petite,
  redémonstration par notre chaîne ; si elle porte la construction des corps et des places, le dire et découper.
