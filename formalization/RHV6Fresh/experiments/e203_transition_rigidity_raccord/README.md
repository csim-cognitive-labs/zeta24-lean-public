# E203 — Rigidité des transitions au raccord entre Tours

Script : `../e203_transition_rigidity_raccord.py`. Résultats chiffrés : `e203_output.md` (15 PASS). Tables : `t1_…csv` à `t5_…csv`.

Chaque raccord montre :
- les contacts de la Tour de départ `e` (ON, bleu) et de la Tour d'arrivée `l` (ON, vert, référence) ;
- deux grilles SYNTHÉTIQUES de `l` : `β = 0,2` (rouge) et son miroir `0,8` (violet) ;
- les premiers `Occ(e)`, `M = p_min(e) = Occ(l)` et `p_min(l)` (tiretés) ;
- en titre, les deux transitions composées au raccord.

## Raccords initiaux (passages 1→2, 2→3, 3→4)
![raccords initiaux](fig_raccords_initiaux.png)

## Raccords intermédiaires (150→151, 151→152, 152→153)
![raccords intermédiaires](fig_raccords_intermediaires.png)

## Raccords finaux (297→298, 298→299, 299→300)
![raccords finaux](fig_raccords_finaux.png)

## Trois mesures séparées
Pour chaque `β` synthétique, sur 299 passages :
- contacts déplacés ;
- cellule changée (lecture L2) ;
- violation d'une obligation de raccord.

![trois mesures](fig_trois_mesures.png)
