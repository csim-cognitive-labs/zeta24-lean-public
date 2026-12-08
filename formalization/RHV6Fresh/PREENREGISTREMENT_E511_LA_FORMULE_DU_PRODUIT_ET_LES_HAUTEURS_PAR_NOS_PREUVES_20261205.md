# Pré-enregistrement E511 : la formule du produit et les hauteurs par nos preuves (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `02c0248d`. Paquet `formalization/RHClosure`, Lean `v4.35.0`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Dépendance GRH : `lsernau/grh-lean`, révision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec Claude, Apache 2.0).

Couche 3 de la limite locale, première feuille. E510 (BJ3, compilé) : le théorème C tire sa borne inférieure
de `HeightLe.nonneg` (formule du produit : la hauteur de la famille 1 est ≥ 0) et de
`HeightLe.mono/mul/pow/prod`, puis de `one_determinant`. Ces énoncés sont dans `New/Heights/Heights.lean`
(77 lignes) et `New/Heights/OneDeterminant.lean` (149 lignes) ; E509 compte 50 théorèmes externes dans
`New.Heights` et 20 dans la fermeture de `one_determinant`. C'est de l'arithmétique classique, sur Mathlib.

## Ce qui est compilé

Définitions externes gardées : `PrimePadicIso`, `HeightLe`, et celles de l'énoncé de `one_determinant`.

* `Bridge/StepBK1.lean` : `own_log_product_formula`, `own_HeightLe_mono`, `own_HeightLe_of_le`,
  `own_HeightLe_mul`, `own_HeightLe_prod`, `own_HeightLe_pow`, `own_HeightLe_nonneg`, mêmes énoncés que les
  originaux, démontrés sans appeler aucun théorème du paquet externe quand c'est possible. Les lemmes externes
  que `HeightLe.nonneg` appelle (`exists_ringEquiv_extend`, `mk_complex_eq_mk_padicAlgCl`,
  `isAlgebraic_of_padic`, `PadicAlgCl.norm_extends`) sont redémontrés dans le module si l'agent peut le faire
  de façon sûre ; sinon ils sont appelés et consignés.
* `Bridge/StepBK2.lean` : `own_one_determinant`, même énoncé, et ses lemmes d'appui du même fichier, par nos
  preuves ; les appuis laissés externes sont consignés.

Contrôles : `assert_avoids` de chaque énoncé contre son original ; `audit_external` ; `#print axioms`.
Au plus deux essais par module. Un énoncé qui échoue au second essai est retiré, consigné, et repris ensuite.

## Règles de lecture, écrites d'avance

* Réussite complète d'un énoncé : `audit_external` rend 0 théorème externe (hors champs de structures gardées).
  Réussite partielle : il évite son original, et les théorèmes externes restants sont nommés.
* E511 ne donne pas la limite locale indépendante. Les énoncés ne sont pas encore branchés dans BJ3.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
