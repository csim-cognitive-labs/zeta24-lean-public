# Pré-enregistrement E507 : les lemmes de structure sur les places par nos preuves (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `eaa0677c`. Paquet `formalization/RHClosure`, Lean `v4.35.0`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Dépendance GRH : `lsernau/grh-lean`, révision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec Claude, Apache 2.0).

## Objet

E503 à E505 laissent externes « les lemmes de structure sur les places ». Relevé du 2026-12-05 (lecture seule) :
ce sont, dans `New/Data/Different.lean` et `New/Data/Magnitudes.lean`,

1. `Parameters.expand_towerDeg_cyclotomic` (3 lignes) ;
2. `Parameters.card_infinitePlace_E` (3 lignes) ;
3. `Parameters.card_placeClass_eq` (3 lignes) ;
4. `Parameters.placeClass_placeOfInt` (4 lignes) ;
5. `Parameters.pow_d_ne_neg_one` (4 lignes) ;
6. `Parameters.placeClass_placeOfInt_eq_neg_one` (4 lignes) ;
7. `Data.placeClass_of_thick` (2 lignes ; c'est le champ `thick_eq_neg_one_mod` de `Data`).

## Ce qui est compilé

`Bridge/StepBH.lean`, module isolé. Sept énoncés `RHClosure.own_…`, chacun avec **le même énoncé** que
l'original (définitions externes gardées : `Parameters`, `Data`, `placeClass`, `placeOfInt`, `towerDeg`,
`P.E`), démontré sans appeler aucun théorème du paquet externe : Mathlib et nos lemmes seulement. Un lemme
auxiliaire externe nécessaire (par exemple `lt_d`) est redémontré dans le module, pas appelé.

Contrôles dans le module : `assert_avoids` de chaque énoncé contre les sept originaux ; `audit_external` sur
chacun ; `#print axioms` sur chacun.

Au plus deux essais de compilation. Un énoncé qui échoue au second essai est retiré et consigné avec ses erreurs.

## Règles de lecture, écrites d'avance

* Réussite d'un énoncé : il compile, `assert_avoids` passe, axiomes ⊆ {`propext`, `Classical.choice`,
  `Quot.sound`}. Le nombre de théorèmes externes rendu par `audit_external` est rapporté tel quel ; s'il n'est
  pas nul, les constantes viennent des définitions gardées ou d'instances, et c'est dit.
* L'énoncé 7 est une projection d'un champ de `Data` : sa « preuve » ne peut être que cette projection. Il est
  compté à part et ne vaut pas démonstration nouvelle.
* E507 ne branche pas ces énoncés dans la chaîne (`StepAX` et suivants ne sont pas modifiés). Le branchement
  est un travail séparé.
* Fermeture indépendante : non obtenue par E507. (⋆), `exists_data` et les définitions restent externes.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
