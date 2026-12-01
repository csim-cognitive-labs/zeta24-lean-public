# E309 — Synchronisation écart par écart, refaite sans aucun OFF à la hauteur d'un ON (2026-10-15)

Demande de l'auteur : « refaire toute l'étude de synchronisation ; un OFF ne peut avoir la même hauteur qu'un ON ; la
synchronisation de chaque écart est essentielle, un seul écart raté c'est terminé ; il n'existe pas de compensation ».

## Protocole

- Signal exact du canal de comptage J : contribution d'un zéro et de son conjugué `−2 Re Ei(ρ log x)`, aucune normalisation,
  facteur radial `x^{β−1}` conservé.
- Pour CHAQUE écart premier `[p_n, p_{n+1}]` : demande intérieure des premiers (escalier exact moins le fond `li` et la
  constante) et saut à chaque premier (redémarrage). Domaines `x ≤ 1000` (168 écarts) et `x ≤ 10 000` (1229 écarts).
- Famille authentique : 5000 zéros d'Odlyzko, tous ON. Écart raté = résidu au-delà de l'échelle de troncature (Gibbs) d'une
  somme finie de 5000 zéros.
- Configurations fabriquées : toutes à une hauteur DISTINCTE de toutes les hauteurs de ζ (milieu de deux zéros consécutifs,
  distance minimale 0,623, vérifiée) ; insertion (rien retiré) d'un ON fabriqué ou d'une paire OFF `1/2 ± d` (d = 0,05 ; 0,1 ;
  0,25) aux milieux des rangs 1, 10, 100 ; déplacement du premier zéro vers une paire OFF à une hauteur nouvelle. Aucune
  compensation : les autres zéros ne sont jamais réajustés.

## Résultats (`e309_output.txt`, `e309_configurations.csv`, `figures/e309_per_gap.png` ; 35 PASS, 1 FAIL déclaré, 15 s)

1. Famille authentique : AUCUN écart ni saut raté, 0/168 et 0/168 (`x ≤ 1000`), 0/1229 et 0/1229 (`x ≤ 10 000`) ; rapport
   maximal résidu/échelle 0,70 et 0,56.
2. Résidu par écart décroissant avec le nombre de zéros sur `x ≤ 1000` (0,54 → 0,063). FAIL déclaré sur `x ≤ 10 000` :
   5000 zéros ne suffisent pas à faire décroître la médiane sur ce domaine (0,72 → 0,53, non monotone) ; propriété de la
   troncature.
3. Toute configuration fabriquée, ON ou OFF, a un défaut NON NUL sur chacun des écarts (168/168, 1229/1229). Il dépasse
   l'échelle de troncature sur 6 à 61 écarts et 7 à 30 sauts (`x ≤ 1000`), toujours dès le premier écart `(2, 3)` pour les
   rangs 1 et 10. Pour l'insertion au rang 100 sur `x ≤ 10 000`, il ne dépasse l'échelle qu'à un seul saut : le défaut existe
   partout, mais une liste finie de 5000 zéros ne le rend visible que là.
4. Un ON fabriqué rate les écarts comme un OFF fabriqué (36 contre 39 écarts au rang 1) : c'est la fabrication qui casse la
   synchronisation, quelle que soit la partie réelle. L'écart supplémentaire de l'OFF croît avec `d`.

## Portée

- Conforme au compilé : la synchronisation exacte sur chaque écart par tous les vrais zéros
  (`localSynchronization`), et l'impossibilité de toute insertion ou de tout remplacement dans la famille complète
  (`replacement_not_reconstruct`, `insertTwo_not_reconstruct`) ; une configuration fabriquée est fausse, sans compensation.
- La règle « un OFF ne peut avoir la hauteur d'un ON » est appliquée ici comme règle de protocole. Dans le code, une fibre
  mixte (ON et paire miroir à la même hauteur) n'est exclue par aucun théorème (`mixed_fiber_arrival_low`) : la règle n'est pas
  un théorème compilé.
- Ce qui n'est pas démontré par cette étude : que la famille authentique elle-même soit ON au-delà des hauteurs vérifiées.
  Les tests portent sur des configurations fabriquées ; ils montrent qu'elles sont fausses, pas où sont les vrais zéros
  au-delà de la liste.

## Premier et deuxième zéros (remarque de l'auteur)

Le premier zéro est ON à 14,1347 et le deuxième à 21,0220 ; le troisième est à 25,0109. Dans Lean, les comptages démontrés
donnent une seule hauteur jusqu'à 15, deux jusqu'à 22 et trois jusqu'à 28. Le code démontre aussi que TOUT zéro de hauteur au plus 28
est ON (`first_three_zeros_control`). Aucun OFF ne peut donc se placer sur ces trois points, ni entre eux, ni au-dessous de
28. Les configurations fabriquées à la hauteur 17,578, entre le premier et le deuxième zéro, sont placées dans une région où
le code a déjà démontré qu'il n'y a aucun OFF. Celles des rangs 10 (51,372) et 100 (237,147) sont au-delà de la région
démontrée.

## Expériences antérieures retirées

Voir `e309_inventaire_off_meme_hauteur.csv` : expériences qui plaçaient un OFF à la hauteur d'un ON (remplacement ou paire de
même hauteur). Elles sont retirées comme preuves ou réfutations ; leurs fichiers sont conservés pour l'historique.
