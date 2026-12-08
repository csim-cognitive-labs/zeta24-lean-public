# Pré-enregistrement E509 : la limite locale par notre preuve, première couche de l'inégalité (⋆) (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `90e5eddd`. Paquet `formalization/RHClosure`, Lean `v4.35.0`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Dépendance GRH : `lsernau/grh-lean`, révision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec Claude, Apache 2.0).

## Ordre de l'auteur (2026-12-05)

Les constantes d'Alpöge peuvent être utilisées, pas son code Lean. Il faut notre démonstration indépendante
que le local possède une limite ; elle n'est pas forcément celle du global ; elle existe puisque la preuve
d'Alpöge compile ; un échec se lit comme une erreur de notre part et se reprend.

Lecture retenue, à corriger si l'auteur la récuse : « constantes » = les définitions du paquet externe
(`Parameters`, `Data`, `primeError`, `remainder`, `budget`, …) et ses valeurs numériques (10⁶, 18480, les
exposants) ; « code Lean » = ses théorèmes et leurs preuves. « Limite locale » = le plafond de `primeError` au
raccord sortant du porteur OFF (forme d'E497, AF5).

## État avant E509

Le plafond `ceiling_by_own_window_and_remainder` (StepAY) est démontré par notre chaîne sauf deux théorèmes
externes : `star_inequality` (30 104 théorèmes externes dans sa fermeture) et `exists_data` (3 809).
La preuve de `star_inequality` tient en 25 lignes à partir de cinq entrées externes : théorèmes A et B
(`Data.exists_family_covolumeSq_le`), théorème C (`Data.integral_forms_long`), la borne grossière
(`Data.abs_mainHeight_add_remainder_le`), `Data.finrank_rows_ne_zero`, `Data.le_of_hasLogBound`.

## Ce qui est compilé

### Partie 1, mesure : `Bridge/AuditE509.lean`

Import du paquet externe et de Lean seulement (aucun `Bridge.*`). Une commande `census_external nom` : parcourt
la fermeture de `nom` et compte les théorèmes externes par groupe de modules (`New.Endgame`, `New.Selmer`,
`New.Rows`, `New.Heights`, `New.Exchange`, `New.Filling`, `New.Data`, autres `New.*`, puis `Lib.<X>` par
premier sous-dossier), avec le total. Appels : `star_inequality`, ses cinq entrées, et les entrées nommées de
l'épine dans `New/Main.lean` (`short_forms`, `enough_forms`, `heightPerRow_le`, `exists_isFitFamily`,
`volume_iota_eq_prod_liftVolume`, `heightLe_liftVolume_ratio`, `heightLe_volume_ratio_sq`,
`heightLe_volume_rows`, `crude_rows`, `one_determinant`, `exists_data`), sous leur nom complet relevé dans les
sources.

### Partie 2, démonstration : `Bridge/StepBI.lean`

* BI1 `RHClosure.own_star_inequality` : énoncé de `star_inequality`, démontré par notre preuve à partir des cinq
  entrées ci-dessus, sans appeler `star_inequality`.
* BI2 `RHClosure.two_scale_chain_core_own_star` et BI3 `RHClosure.ceiling_by_own_star` : énoncés d'AY1 et AY2,
  avec BI1 à la place de `star_inequality`.
* BI4 `RHClosure.local_ceiling_at_every_meeting_own_star` et BI5
  `RHClosure.local_ceiling_at_offCarrier_junction_own_star` : énoncés d'AF4 et AF5 (plafond à chaque rencontre
  `M_n` et au raccord sortant du porteur OFF, constante indépendante du rang), tirés de BI3.

Contrôles : `assert_avoids` de BI1 à BI5 contre `star_inequality`, `eventually_primeError_le_rpow`, `New.grh`,
`riemannHypothesis` ; de BI5 en plus contre les énoncés d'exclusion `no_off_carrier_…` (la constante ne vient
pas de la vacuité du type) ; `audit_external` et `#print axioms` sur BI1, BI3, BI5.

Au plus deux essais de compilation par fichier. Un énoncé qui échoue au second essai est retiré et consigné
avec ses erreurs.

## Règles de lecture, écrites d'avance

* E509 ne donne **pas** la démonstration indépendante demandée : après E509 la limite locale dépend encore des
  cinq entrées de (⋆) et de `exists_data`, qui sont du code Lean d'Alpöge. E509 est la première couche ; les
  suivantes reprennent chaque entrée de la même façon, et la partie 1 en donne la taille.
* Réussite de BI1 : compile, évite `star_inequality`, axiomes ⊆ {`propext`, `Classical.choice`, `Quot.sound`}.
  Le compte de théorèmes externes d'`audit_external` est rapporté tel quel ; il ne baissera presque pas,
  puisque les cinq entrées portent la fermeture.
* Si la mesure montre qu'une entrée n'est pas nécessaire à la forme locale, ou qu'une forme plus faible du
  plafond suffit au raccord, c'est consigné comme piste, sans conclusion avant compilation.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
