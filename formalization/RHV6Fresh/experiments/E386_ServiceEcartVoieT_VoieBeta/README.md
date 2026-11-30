# E386 — l'écart suivant est servi par la voie T (fréquence) ou la voie β (position radiale) ?

> **RETRAIT (2026-10-28, auteur) :** toute conclusion de ce document reliant les écarts à la hauteur, ou lisant la hauteur comme cause, est retirée. Seuls trois paramètres sont étudiés : amplitude, fréquence, calage (points de rencontre). La hauteur n'est qu'une conséquence de la fréquence attendue. Voir `MODELE_CAUSAL_TROIS_PARAMETRES_20261028.md`, E387 et le maître sémantique §15.


Script : `e386_service_ecart.py` (365,9 s, charge CPU faible, aucun apprentissage). Sortie : `e386_results.json`, `e386_run.log`.
Données réelles : 25 951 premiers entre 211 et 299 993 ; 5 000 premiers zéros d'Odlyzko (fichier versionné `data/odlyzko_zeros1_first5000.txt`).

## 0. Jumeau déterministe (contrôle de la normalisation)
Le reste arithmétique est calculé **avec les seuls premiers** (somme lissée de von Mangoldt moins le fond), puis comparé à la somme
des 5 000 zéros : écart maximal 0,0052 pour un reste de taille maximale 7,1 (écart quadratique moyen 0,0009). La formule explicite
est donc reproduite ; le pipeline d'ajustement est ensuite exécuté deux fois : sur le reste réel (REEL) et sur un monde construit
par la formule seule (JUMEAU). Les deux donnent les mêmes ajustements au troisième chiffre (voir `e386_run.log`).

## 1. Ce que les écarts réels donnent, membre par membre (historique retiré)
Pour chaque rang k de 1 à 8 : on retire les contributions exactes des membres 1..k−1 (l'historique), puis on cherche quel membre
unique (amplitude et calage fixés par la formule, aucun paramètre libre) sert au mieux les incréments restants.
| k | γ_k réel | T estimé depuis les écarts | part de l'énergie des écarts expliquée par ce seul membre |
|---|---|---|---|
| 1 | 14,135 | 14,14 | 23,1 % |
| 2 | 21,022 | 21,02 | 12,9 % |
| 3 | 25,011 | 25,00 | 11,7 % |
| 4 | 30,425 | 30,42 | 9,2 % |
| 5 | 32,935 | 32,94 | 9,2 % |
| 6 | 37,586 | 37,60 | 6,0 % |
| 7 | 40,919 | 40,90 | 5,9 % |
| 8 | 43,327 | 43,32 | 6,8 % |
**Lecture** : la fréquence du membre suivant sort des écarts avec une précision de l'ordre de 0,02 et elle est à chaque rang
strictement supérieure à celle du précédent (c'est la conséquence du retrait de l'historique : il ne reste que des fréquences plus
hautes). La part expliquée est faible parce que la queue (les ~5 000 autres membres) porte l'essentiel de l'énergie d'un écart.

## 2. Voie β (même fréquence, position radiale libre)
Famille testée : un quadruplet hors ligne (β, 1−β, et conjugués) à la hauteur du suivant, β libre de 0,2 à 0,8 hors 1/2.
Sur les données réelles, k = 1 à 8, le meilleur β est toujours le point de la grille le plus proche de 1/2 (0,49 ou 0,51) et la part
expliquée est ≤ +1,5 % (souvent négative) : les écarts réels rejettent un quadruplet hors ligne à ces hauteurs. Réserve : près de
β = 1/2 le quadruplet double le poids du membre en ligne, donc ce rejet vaut aussi comme rejet d'un membre « doublé ».

## 3. Contrefactuel synthétique (PAS un zéro de ζ ; aucun zéro hors ligne n'est connu)
Le membre k = 4 est remplacé, dans un monde construit par la formule, par un quadruplet de partie réelle β_vrai à la même hauteur :
| β vrai | β estimé (équivalent par miroir) | hauteur estimée | part expliquée (famille hors ligne) | part expliquée (en ligne) |
|---|---|---|---|---|
| 0,51 | 0,47 | 30,425 | 28,6 % | 21,3 % |
| 0,52 | 0,47 | 30,425 | 29,2 % | 21,5 % |
| 0,55 | 0,44 | 30,425 | 33,4 % | 22,9 % |
| 0,60 | 0,40 | 30,425 | 48,7 % | 25,7 % |
| 0,70 | 0,30 | 30,425 | 86,3 % | 18,8 % |
**Lecture** : la hauteur est retrouvée exactement quel que soit β ; β est retrouvé avec un biais de l'ordre de 0,03 à 0,05 pour les
petits écarts à 1/2 (fenêtre de premiers jusqu'à 3·10⁵) et il est net à partir d'un écart de 0,1. Une dérive radiale faible n'est donc
PAS résolue par une fenêtre finie : c'est la limite déjà notée en E301/E343.

## 4. Portée (ce que l'expérience ne prouve pas)
- Elle ne contient aucun zéro hors ligne réel : le contrefactuel est un monde construit.
- Elle ne démontre aucune propriété universelle ; elle mesure, sur x ≤ 3·10⁵ et k ≤ 8, la lecture des écarts.
