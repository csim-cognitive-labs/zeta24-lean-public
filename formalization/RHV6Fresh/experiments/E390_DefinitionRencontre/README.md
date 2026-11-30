# E390 — définition du point de rencontre : unique, à la fin de l'écart (auteur, 2026-10-28)

Définition de l'auteur : le point de rencontre d'un écart est UNIQUE ; c'est celui où les signaux des zéros qui s'additionnent ou se soustraient terminent de le faire pour l'écart en cours ; il est à la FIN de l'écart (au premier suivant). S'il n'était pas unique, il provoquerait de fausses sommes ou retraits appartenant à d'autres écarts : un et un seul par écart.
Script `e390_definition.py` (85 s), `e390_results.json`, `e390_run.log`, pré-enregistrement `E390_PREREG.md`. Premiers de 211 à 299 993, 5 000 zéros d'Odlyzko ; hauteur jamais en entrée.

## Statuts séparés
- **Reconstitution (réel)** : erreur relative sur les incréments par écart, parts exactes de N zéros : 0,63 (N=8) ; 0,30 (100) ; 0,11 (1 000) ; 0,039 (5 000). Elle décroît avec N : les écarts sont reconstitués par les parts de tous les zéros ; l'erreur restante est la queue non sommée.
- **Définition A (changements de signe du résidu brut, abandonnée)** : fréquence lue fausse de 24 à 82 %. Elle ne correspond pas à la définition de l'auteur (rencontres aux fins d'écarts).
- **Définition B (valeurs du membre suivant aux fins d'écarts, c'est-à-dire aux rencontres uniques ; fréquence balayée puis affinée)** : erreur de fréquence contre le contrôle a posteriori de 0,01 % à 0,28 % aux huit rangs (jamais plus de 0,3 %).
- **Jumeau déterministe** : identique au réel (fréquence à 0,001 près, rapport d'amplitude et décalage de calage identiques au centième).
- Rapport d'amplitude lu : de 0,92 à 1,07 (position radiale un demi imposée par la formule : aucune dérive). Décalage de calage lu : de −0,27 à +0,49 radian, identique dans le jumeau.
## Causes / limites (pas des échecs de structure)
- Le décalage de calage non nul est le même dans le jumeau : il vient du mélange avec les membres non isolés (le membre suivant n'explique que 6 à 23 % de la demande résiduelle). L'ajustement d'un membre seul ne teste pas la seconde obligation ; elle se teste sur la somme exacte de tous les zéros à chaque rencontre.
- Le reliquat de la part exacte du seul membre suivant (0,89 à 0,98) n'est pas une mesure de la seconde obligation : il contient tous les autres membres. Il n'est pas interprété.
## Suite
E391 : à chaque rencontre (fin d'écart), la somme des parts exactes de tous les zéros jusqu'à N égale la demande de l'écart ; mesurer comment le reliquat décroît avec N, rang par rang, puis lire amplitude et calage du membre suivant sur ces fins d'écarts.
