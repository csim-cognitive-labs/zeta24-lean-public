# Pré-enregistrement E512 : inégalité de Hadamard et rationnel à normes prescrites par nos preuves (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `dba10844`. Paquet `formalization/RHClosure`, Lean `v4.35.0`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Dépendance GRH : `lsernau/grh-lean`, révision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec Claude, Apache 2.0).

Couche 3 de la limite locale, deux feuilles classiques relevées par E510 (BJ2) sous les théorèmes A et B.

## Ce qui est compilé : `Bridge/StepBL1.lean`

* `own_hadamard_det_inequality` : énoncé de `hadamard_det_inequality`
  (`Lib/General/LinearAlgebra/ExpSurjective.lean`) : pour `z` semi-définie positive complexe,
  `‖det z‖ ≤ ∏ ‖z i i‖`. Avec, si nécessaire, `own_fischer_det_inequality` (même énoncé que l'original) ou
  toute autre voie sur Mathlib (Cholesky, récurrence par complément de Schur) : la voie est libre, l'énoncé
  est fixé.
* `own_exists_rat_log_eq_and_padic_norm_eq` : énoncé de `exists_rat_log_eq_and_padic_norm_eq`
  (`New/Endgame/ShortAndEnough.lean`) : un rationnel `q > 0` de logarithme `∑ g_l log l` et de norme
  `l`-adique `|l|^{g_l}` à chaque premier.

Aucun théorème du paquet externe n'est appelé ; définitions et notations externes permises.
Contrôles : `assert_avoids` contre l'original ; `audit_external` ; `#print axioms`.
Au plus deux essais. Un énoncé qui échoue au second essai est retiré, consigné, repris ensuite.

## Règles de lecture, écrites d'avance

* Réussite complète d'un énoncé : `audit_external` rend 0 théorème externe. Partielle : il évite son original
  et les théorèmes externes restants sont nommés.
* E512 ne donne pas la limite locale indépendante et ne branche pas ces énoncés dans la chaîne.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
