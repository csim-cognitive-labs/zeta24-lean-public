# E390 — trouver la définition du point de rencontre (2026-10-28, avant exécution)

Contexte : le théorème de synchronisation est acquis et non réfutable (CLAUDE.md, règle du 2026-10-28). E389 (changements de signe du résidu brut) dérive de 24 à 82 % : définition abandonnée. Ici on TROUVE la définition qui ne dérive pas.

Données : premiers de 211 à 299 993, 5 000 zéros d'Odlyzko (comme E387). Aucune hauteur en entrée.

Étape 1 (reconstitution, nécessaire) : demande par écart reconstruite par les parts exactes de N zéros (N = 8, 100, 1000, 5000) : erreur relative sur les incréments. Attendu : décroît avec N jusqu'au plancher de la queue.
Étape 2 (définitions candidates du point de rencontre du membre suivant, après retrait exact des k premiers, k = 0..7) :
  A. changements de signe du résidu brut (baseline abandonnée) ;
  B. positions de phase nulle du membre suivant isolé par sa fréquence (amplitude et calage libres, fréquence balayée puis affinée) ;
  C. B + amplitude et calage de la formule imposés (part exacte, sans paramètre libre) à la fréquence lue : reliquat de la demande aux rencontres.
Mesures : fréquence lue contre contrôle a posteriori (hauteur du membre suivant, jamais entrée) ; rapport d'amplitude ; décalage de calage ; reliquat (seconde obligation). Jumeau déterministe (formule tronquée à 5 000 zéros) pour chaque ligne.
Règle de décision fixée d'avance : une définition dont l'erreur de fréquence dépasse 2 % est ABANDONNÉE (pas un résultat sur la structure) ; la définition retenue est celle qui reste sous 2 % à tous les rangs, sinon on affine la méthode (élargir la fenêtre, isoler par voisins) et on réessaie.
