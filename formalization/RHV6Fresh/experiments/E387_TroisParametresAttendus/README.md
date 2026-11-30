# E387 — amplitude, fréquence et calage (rencontres) ATTENDUS du signal suivant, lus sur les écarts premiers réels

Script `e387_trois_parametres.py` (122,5 s). Sortie `e387_results.json`, `e387_run.log`. 25 951 premiers entre 211 et 299 993 ; 5 000 zéros
d'Odlyzko (`data/odlyzko_zeros1_first5000.txt`). **Aucune notion de hauteur** : seulement la fréquence lue, l'amplitude et la position des rencontres.

Méthode : pour chaque rang k, retrait de l'historique (membres 1..k−1, contributions exactes), puis ajustement sur les incréments restants
(la demande de chaque écart) d'un seul signal d'amplitude et de calage LIBRES par bloc (4 blocs de la fenêtre logarithmique), fréquence estimée
à l'aveugle. Comparaison à un membre de position radiale 1/2 : rapport d'amplitude ; décalage du calage, converti en décalage des
rencontres exprimé en fraction de la cellule (la cellule est l'intervalle logarithmique entre deux rencontres).

## 1. Réel contre jumeau déterministe (monde construit par la formule seule, vérité = rapport 1, décalage 0)
Sur les 8 rangs et les 4 blocs, l'écart maximal entre le réel et le jumeau est de 0,002 sur le rapport d'amplitude et de 0,003 rad sur le
calage. Les trois paramètres attendus lus sur les écarts réels sont donc ceux du monde construit par la formule explicite. Tout écart à
(rapport 1, décalage 0) dans le réel est identique dans le jumeau : c'est du mélange avec les membres voisins, pas de la physique.
## 2. Limite de la lecture d'un seul membre
Rapport d'amplitude par bloc : de 0,56 à 1,41 ; pente de l'amplitude en fonction de log x : de −0,05 à +0,08 ; décalage des rencontres : de
−0,13 à +0,24 cellule. Une dérive radiale de l'ordre de 0,05 n'est pas résolue sur les données réelles seules.
## 3. Signature d'un déplacement radial (monde synthétique : membre 4 remplacé par un quadruplet ; PAS un zéro de ζ)
| position radiale | écart à ½ | pente d'amplitude lue | rapports d'amplitude par bloc | décalage des rencontres (cellule) |
|---|---|---|---|---|
| 0,55 | 0,05 | +0,057 | 1,62 ; 2,38 ; 2,58 ; 2,23 | 0,02 ; 0,10 ; 0,06 ; 0,05 |
| 0,65 | 0,15 | +0,155 | 2,50 ; 3,89 ; 5,01 ; 5,86 | −0,01 ; 0,04 ; 0,01 ; 0,00 |
**Lecture** : l'amplitude lit le déplacement radial au premier ordre (0,057 pour 0,05 ; 0,155 pour 0,15) et il s'accumule avec log x. Les
rencontres, elles, ne bougent presque pas (≤ 0,1 cellule) : le déplacement radial n'agit sur leur position qu'à l'ordre un sur le
carré de la fréquence (le dépôt note un décalage de l'ordre de (1−2β)/T², [L]). Le calage est donc quasi aveugle au radial ; l'amplitude est le canal radial.
## 4. Portée
Monde synthétique pour le contrefactuel ; aucun zéro hors ligne réel n'est connu ; fenêtre x ≤ 3·10⁵ ; 8 premiers rangs. Résolution de
la pente d'amplitude sur le réel ≈ 0,05–0,08.
