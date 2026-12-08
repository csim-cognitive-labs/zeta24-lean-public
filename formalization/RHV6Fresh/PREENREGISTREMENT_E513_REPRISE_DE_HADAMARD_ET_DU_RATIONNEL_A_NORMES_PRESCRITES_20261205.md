# Pré-enregistrement E513 : reprise de Hadamard et du rationnel à normes prescrites (2026-12-05)

Écrit avant compilation. Dépôt privé, `main` `f1430cdf`. Même paquet, même Lean, même Mathlib, même révision
du paquet externe que E512 (Levent Alpöge avec Claude, Apache 2.0).

## Pourquoi une reprise

E512 : `Bridge/StepBL1.lean` a échoué deux fois (`E512BL1 essai1 EXIT=1`, `E512BL1 essai2 EXIT=1`). Les deux
énoncés sont retirés et consignés dans `RHClosure/logs/E512BL1_retires.txt` (source, erreurs). Les erreurs du
second essai sont trois défauts d'écriture (étoile d'un `Pi.single` non réduite, instances `DecidableEq`
autour de `Matrix.det_fromBlocks₂₂`, `one_zpow` ambigu sous `open Matrix`) ; lecture non testée. Ordre de
l'auteur du 2026-12-05 : un échec se lit comme une erreur de notre part et se reprend.

## Ce qui est compilé

Les deux énoncés sont séparés pour que l'un ne bloque pas l'autre. Énoncés inchangés par rapport à E512.

* `Bridge/StepBL2.lean` : `own_hadamard_det_inequality` (énoncé de `hadamard_det_inequality`).
* `Bridge/StepBL3.lean` : `own_exists_rat_log_eq_and_padic_norm_eq` (énoncé de
  `exists_rat_log_eq_and_padic_norm_eq`).

Aucun théorème du paquet externe n'est appelé. Contrôles : `assert_avoids` contre l'original (et contre
`fischer_det_inequality` pour BL2) ; `audit_external` ; `#print axioms`.
Au plus deux essais par module. Un énoncé qui échoue au second essai est retiré, consigné, repris ensuite.

## Règles de lecture, écrites d'avance

* Réussite complète : compile, 0 théorème externe, axiomes ⊆ {`propext`, `Classical.choice`, `Quot.sound`}.
* E513 ne donne pas la limite locale indépendante et ne branche pas ces énoncés dans la chaîne.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
