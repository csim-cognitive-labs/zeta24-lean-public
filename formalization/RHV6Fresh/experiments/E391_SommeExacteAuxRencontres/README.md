# E391 — somme exacte de tous les signaux aux rencontres (fins d'écarts)

Script `e391_somme_exacte.py` (17 s), `e391_results.json`, `e391_run.log`, pré-enregistrement `E391_PREREG.md`. Premiers de 211 à 299 993 ; 5 000 zéros d'Odlyzko. Vérification de la décomposition : les parts exactes des autres zéros sont retirées (leurs hauteurs sont CONNUES ici ; ce n'est pas une lecture de hauteur depuis les écarts). Le balayage de fréquence est centré sur la hauteur connue du membre : la fréquence n'est donc PAS lue à l'aveugle ici (elle l'était en E390) ; ce qui est testé est l'exactitude de la part (amplitude, calage).

## Statuts séparés
- **M1, réel (somme à chaque rencontre)** : erreur relative de la demande reconstruite par N parts, par bloc logarithmique (du bas vers le haut) : N=8 : 0,48 ; 0,64 ; 0,63 ; 0,67 ; N=100 : 0,08 ; 0,23 ; 0,29 ; 0,38 ; N=1 000 : 0,005 ; 0,028 ; 0,091 ; 0,156 ; N=5 000 : 0,0003 ; 0,0031 ; 0,0196 ; 0,0635. Elle décroît avec N dans chaque bloc ; le reliquat augmente avec la position (la queue au-delà de 5 000 pèse plus à grand x).
- **M2, réel (part exacte du membre k+1 après retrait des 4 999 autres)** : rapport d'amplitude entre 0,9995 et 1,0005 aux huit rangs ; décalage de calage entre −0,0041 et +0,0045 radian ; erreur relative du reste contre la part exacte : 0,078 (rang 1) à 0,241 (rang 8) = queue au-delà de 5 000 zéros.
- **M2, jumeau déterministe (queue nulle)** : amplitude 1 et calage 0 à 10⁻¹² ; erreur 10⁻¹³. La décomposition est exacte au bit près.
## Lecture (causes)
La somme des parts de tous les zéros reconstitue chaque écart ; dès que les autres parts sont retirées exactement, le membre restant a son amplitude exacte et son calage exact (au plus 0,005 radian, bruit de la queue). Le décalage de calage de 0,3 à 0,5 radian vu en E390 venait donc du mélange avec les autres membres, non d'une dérive : confirmé. La part exacte de chaque zéro à chaque écart (seconde obligation) est vérifiée numériquement ; l'écart restant est la queue non sommée, qui décroît avec N.
## Portée
Vérification numérique sur 5 000 zéros et x ≤ 3·10⁵, pas une preuve ; aucun zéro hors ligne n'est connu ; aucun Lean modifié.
