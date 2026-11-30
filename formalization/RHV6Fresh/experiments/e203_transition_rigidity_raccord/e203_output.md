# E203 -- rigidite des transitions au raccord

Duree 1 s ; 15/15 PASS. Statuts : membres 1-3 certifies Lean, 4-300 (5000) numeriques ON, profils synthetiques.

- PASS raccord exact sur 299 couples de passages : extremite commune, transition composable, pas d'index un -- 0 ecarts
- PASS raccord exact sur 4999 couples (sensibilite 5000) -- 0 ecarts
- PASS classe = transition (t11, t55 : 0 ; t15 : 4 ; t51 : 2) sur 5000 evenements 
- PASS la classe ne determine pas la magnitude : plusieurs magnitudes par transition -- t11: [1, 2, 3, 4, 5, 6, 7, 9]; t15: [0, 1, 2, 3, 4, 5, 6, 8]; t51: [0, 1, 2, 3, 4, 5, 6, 7]; t55: [1, 2, 3, 4, 5, 6, 7, 8]
- PASS groupes de 2 membres : alternance des changements apres suppression des maintiens -- 299/299, #t15-#t51 dans [-1, 0, 1]
- PASS groupes de 3 membres : alternance des changements apres suppression des maintiens -- 298/298, #t15-#t51 dans [-1, 0, 1]
- PASS groupes de 4 membres : alternance des changements apres suppression des maintiens -- 297/297, #t15-#t51 dans [-1, 0, 1]
- PASS groupes de 10 membres : alternance des changements apres suppression des maintiens -- 291/291, #t15-#t51 dans [-1, 0, 1]
- PASS groupes de 12 membres : alternance des changements apres suppression des maintiens -- 289/289, #t15-#t51 dans [-1, 0, 1]
- PASS fenetres 12/24/36 au premier partage : mots valides et alternants (897) -- 897 fenetres
- PASS reference ON : L1 = L2, aucun changement de cellule, aucune violation (299) 
- PASS profils synthetiques bas et miroirs : aucune violation d'obligation de raccord (L2) -- 4186 lectures
- PASS trois mesures separees : deplacement des contacts >> changement de cellule (L2) ; violation nulle -- deplacement 4186/4186, changement de cellule L2 4/4186, L1 extremite hors cellule ON 4/4186
- PASS petites translations (dps 50) : M ne peut changer de cellule pour aucune beta de ]0,1/2] sur 299 arrivees -- 0 capables ; min marge position - decalage max = 2.098e-03
- PASS charges ponderees = sommes de Lambda sur les evenements, independantes de beta (299 x 3 profils) 

Mot grammatical : raccord exact 299/299 (300) et 4999/4999 (5000) ; alternance dans tous les groupes de 2, 3, 4, 10, 12 membres ; `#t15 - #t51` dans {-1, 0, 1}. Fait de l'arithmetique des premiers (`raccord_exact`, `exists_t51_between`), vrai pour toute position radiale.
Lecture geometrique (299 passages, 7 profils bas + 7 miroirs, SYNTHETIQUES) : deplacement des contacts sur 4186/4186 lectures, changement de cellule authentique (L2) sur 4/4186, extremite hors de sa cellule ON (L1) sur 4/4186, VIOLATION D'OBLIGATION 0. Par profil (changements L2) : bas 0.01: 0/299, bas 0.10: 0/299, bas 0.20: 0/299, bas 0.30: 0/299, bas 0.40: 0/299, bas 0.45: 0/299, bas 0.49: 0/299, miroir 0.51: 0/299, miroir 0.55: 0/299, miroir 0.60: 0/299, miroir 0.70: 1/299, miroir 0.80: 1/299, miroir 0.90: 1/299, miroir 0.99: 1/299.
Canaux tenus separes (t5) : charges ponderees exactes des evenements (independantes de beta), reste lisse R(M) et fond, contribution signee du depart et de l'arrivee (ou de la paire synthetique), complement par DIFFERENCE (jamais une validation).

Obligations testees (absence de violation) : extremite commune M = p_min(e) = Occ(l) ; transition composable (table) ; pas d'index un (aucun evenement omis ni repete) ; ecart d'indices entre extremites lu a un pres ; decalage de cellule d'au plus un. Aucune violation : aucun theoreme acquis n'est contredit ; la rigidite est une propriete des premiers.
