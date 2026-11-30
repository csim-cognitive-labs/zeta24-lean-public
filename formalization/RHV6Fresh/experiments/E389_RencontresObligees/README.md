> **RETIRÉ (2026-10-28, auteur) :** ce document traitait l'existence et la position des rencontres comme une hypothèse que les données pouvaient mettre en échec, et comparait la fréquence lue à la hauteur comme critère. C'est faux : le théorème de synchronisation (tous les zéros contribuent à tous les écarts, jusqu'à l'infini, chaque contribution étant partielle sur chaque écart) EXIGE des points de rencontre ; aucune dérive n'est possible, sinon les écarts ne seraient pas reconstitués. Un désaccord entre une lecture et ce théorème est un défaut de la lecture, jamais un résultat. Aucune conclusion de ce document n'est retenue. E389b (ci-dessous) est également suspendu.

# E389 — rencontres obligées lues comme changements de signe du résidu : RÉSULTAT NÉGATIF (méthode de lecture insuffisante)

Script `e389_rencontres.py` (41,8 s), pré-enregistrement `E389_PREREG.md` (critères fixés avant exécution, non modifiés). Mêmes données qu'E387
(premiers de 211 à 299 993, 5 000 zéros d'Odlyzko). La hauteur réelle n'est jamais une entrée.

## Statuts séparés
- **Réel (C1)** : la fréquence attendue lue sur les rencontres s'écarte de la hauteur réelle du membre suivant de 24 % (k=0) à 82 % (k=3) ; entre 49 % et 71 % pour k=1..7. **C1 échoue partout.** La fréquence lue est environ une fois et demie à deux fois trop haute.
- **Jumeau déterministe (C2)** : la lecture sur la formule seule coïncide avec le réel à moins de 0,2 % pour 6 rangs sur 8 (3,7 % pour k=3, 0,6 % pour k=7). **C2 tient** : le défaut vient de la méthode de lecture, pas des données réelles.
- **Synthétique (C3)** : variation de l'espacement de 35 % à 61 % au lieu de moins de 2 %. **C3 échoue ; de plus le contrefactuel est mal construit** (voir cause 2) ; les deux positions radiales donnent des résultats identiques par construction de la paire.

## Causes (pas seulement constats)
1. Les changements de signe du résidu brut lisent le mélange de TOUS les membres restants, pas le membre suivant : aucune isolation du membre suivant par sa fréquence. L'espacement lu est celui du mélange. C'est la même limite que celle du maître sémantique §15 (membre isolé par ses voisins en fréquence, pas par bloc).
2. Le contrefactuel ajoute un quadruplet de même hauteur au lieu de remplacer le membre : il double le poids du membre, il ne le déplace pas radialement. À reconstruire (E389b).
3. Un point de rencontre n'est pas un zéro du résidu total : c'est un zéro de la contribution du membre suivant, une fois isolé.

## Suite (E389b, pré-enregistrement `E389b_PREREG.md`, non exécuté)
Lire les rencontres sur le membre suivant isolé (fréquence estimée à l'aveugle comme en E387, puis positions de phase nulle de ce membre seul), puis mesurer à chaque rencontre le reliquat de la somme (seconde obligation : part exacte, sans ajustement après coup).
