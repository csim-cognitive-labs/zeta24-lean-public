# E391 — somme exacte de tous les signaux à chaque rencontre (2026-10-28, avant exécution)

Cadre (auteur) : un point de rencontre est OBLIGATOIRE pour chaque écart, pour TOUS les signaux, jusqu'à l'infini ; il est unique, à la fin de l'écart ; il n'est PAS lié directement à la hauteur. Seconde obligation : chaque zéro apporte la part exacte à chaque écart, sans ajustement après coup. Théorème de synchronisation non réfutable : un désaccord est un défaut de lecture.
Données : premiers de 211 à 299 993, 5 000 zéros d'Odlyzko (vérification de la décomposition : les hauteurs des autres zéros servent à retirer leurs parts exactes ; ce n'est pas une lecture de hauteur depuis les écarts).
Mesures :
 M1 (somme à chaque rencontre) : pour N = 8, 100, 1 000, 5 000, erreur relative de la demande par écart reconstruite par les N parts, en fonction de la position logarithmique de la rencontre (quatre blocs) : doit décroître avec N, à chaque bloc.
 M2 (part exacte du membre k+1, k = 0..7) : retrait des 4 999 autres parts exactes ; le reste aux rencontres = part du membre + queue au-delà de 5 000. Fréquence lue à l'aveugle, rapport d'amplitude, décalage de calage, erreur relative du reste contre la part exacte de la formule. Jumeau déterministe (queue nulle) : doit donner amplitude 1, calage 0 à la précision numérique.
Règle de décision fixée d'avance : le jumeau doit reproduire la formule (amplitude 1, calage 0) ; l'écart du réel au jumeau est la queue, mesurée et rapportée ; aucune conclusion sur la structure : un écart de lecture se traite en affinant la lecture.
