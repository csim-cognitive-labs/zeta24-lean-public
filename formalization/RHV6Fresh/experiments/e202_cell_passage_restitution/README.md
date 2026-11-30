# E202 — Restitution des cellules et des passages

Script : `../e202_cell_passage_restitution.py`. Résultats chiffrés : `e202_output.md`. Tables : `t1_…csv` à `t11_…csv`.
Profils `β ≠ 1/2` : SYNTHÉTIQUES (jamais de vrais zéros).

## Fenêtre initiale
Passage du début de la liste, 25 événements premiers après `Occ(e)`. Panneaux, de haut en bas :
- poids `Λ(p)` et contacts (bleu : Tour `l` ON ; rouge tireté : grille synthétique `β = 0,3` ; gris : Tour `e`) ;
- magnitudes et transitions (bandes AA bleu, BB rouge, AB orange, BA vert) ;
- reste par canal (lissé, pondéré, comptage `J`) ;
- canal lissé découpé en historique, groupe d'arrivée et complément ;
- variation due au déplacement synthétique (membre + miroir − simple ON) ;
- troncature `|ε_N|/√x` contre la borne de Rosser.

![fenêtre initiale](fig_initiale.png)

## Fenêtre intermédiaire
![fenêtre intermédiaire](fig_intermediaire.png)

## Fenêtre finale
![fenêtre finale](fig_finale.png)

## Ordres des détecteurs et troncature
- À gauche : ordre en `d` des détecteurs continus (synthétique).
- À droite : `|ε_5000|/(TB(5000)·x)` aux bords des cellules.

![ordres et troncature](fig_ordres_et_troncature.png)
