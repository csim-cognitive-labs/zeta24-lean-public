# E146 — flèche de la position d'entrée du premier partagé : hypothèses testées

Zéros : 1001 premières hauteurs publiées (Odlyzko). Contrôle numérique, aucune clôture.

## H1 — la flèche et l'amorce sur les premiers événements (Turing)
- amorce : N(14,2) = 1 ; Z(14,13) = -3.7463e-03, Z(14,14) = +4.1856e-03 → un seul zéro sous 14,2, et il est sur la ligne.
- changement de signe de Z autour de T_n : 1000/1000 (échecs : [])
- comptage N((T_n+T_(n+1))/2) = n : 1000/1000 (échecs : [])
- conclusion numérique : sur les 999 passages entre les 1000 premiers membres, départ en ligne ⟹ arrivée en ligne, et l'amorce tient ; la flèche tient événement par événement à cette hauteur.
- portée : la méthode lit Z (fonction réelle sur la ligne) et le principe de l'argument ; elle ne lit ni Λ ni le produit d'Euler ; elle vérifie une hauteur finie et ne donne aucune loi.

## H2 — l'événement seul fixe-t-il la position d'entrée de M dans sa cellule ?
- u_n = partie fractionnaire de la position de ligne de M = p_n dans la Tour d'arrivée, n = 2..1000
- KS contre uniforme : D = 0.0181, p = 0.898 ; témoin (premier tiré au hasard) : D = 0.0375, p = 0.118
- largeur de la fenêtre radiale autorisée (1/(2πT) + 1/(πT)) : médiane 5.87e-04 cellule
- verdict : H2 RÉFUTÉE — la position d'entrée de M dans sa cellule est équirépartie ; l'événement seul ne la fixe pas, elle est fixée par la hauteur d'arrivée, qui vient de tous les premiers ensemble.

## H3 — le produit d'Euler tronqué à l'événement marque-t-il l'arrivée ?
- log|∏_(p≤M)(1−p^(−ρ))^(−1)| au membre d'arrivée : moyenne -1.364 (écart-type 0.492)
- même quantité entre deux membres (hauteur témoin) : moyenne +0.177 (écart-type 1.068)
- différence appariée : moyenne -1.540 ± 0.028 (erreur type)
- le produit tronqué ne s'annule jamais (compilé : facteur local non nul en tout membre) ; minimum de son module aux arrivées : 2.458e-02
- arrivées au-dessus de la médiane des hauteurs témoins : 0.0 % ; AUC (arrivée plus petite) = 0.902
- z apparié = -55.7 : le produit tronqué à l'événement MARQUE la hauteur d'arrivée (lecture de la hauteur, sur la ligne seulement).
- H3b monde témoin δ = 0.05 (zéros à β = 0.55, hors ligne) : produit tronqué témoin à ses zéros -2.293 contre +0.221 entre eux ; AUC = 0.875
- H3b monde témoin δ = 0.2 (zéros à β = 0.7, hors ligne) : produit tronqué témoin à ses zéros -1.736 contre +0.094 entre eux ; AUC = 0.837
- verdict : H3 VRAIE comme lecture de la hauteur (le produit tronqué à l'événement est petit aux arrivées), RÉFUTÉE comme fixation de la position d'entrée : la même marque tient dans le monde témoin à des zéros hors ligne, elle ne lit pas la composante radiale.

## H4 — le poids exact de l'événement sépare le monde témoin
- δ = 0.01 : poids témoin / Λ(M) ∈ [2.000048, 2.008064] sur les 1000 événements (≥ 2 partout)
- δ = 0.05 : poids témoin / Λ(M) ∈ [2.001201, 2.204872] sur les 1000 événements (≥ 2 partout)
- δ = 0.2 : poids témoin / Λ(M) ∈ [2.019249, 6.187968] sur les 1000 événements (≥ 2 partout)
- le rapport ne dépend que de M, pas de la hauteur d'arrivée : le poids exact sépare chaque événement, mais il ne contient pas T_l ; le passer à la position d'entrée exige le prolongement de tout le produit.

## Bilan
- H1 : la flèche tient sur les premiers événements, l'amorce tient (vérification numérique, sans Λ).
- H2 : un événement seul ne fixe pas la position d'entrée dans la cellule (équirépartition).
- H3 : le produit d'Euler tronqué à l'événement marque la hauteur d'arrivée, aussi dans le monde témoin hors ligne : lecture de hauteur, aveugle au radial.
- H4 : le poids exact sépare les mondes événement par événement, mais sans lire la hauteur d'arrivée.
- Reste exactement : la liaison qui fait passer du poids exact Λ(M) de chaque événement à la position d'entrée de M, à travers le prolongement de tout le produit ; aucune donnée d'un événement isolé ne la porte.

(durée : 36 s)
