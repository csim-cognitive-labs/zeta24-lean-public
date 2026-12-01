# E202 -- restitution arithmetique des cellules et des passages

Duree 93 s. Controles : 21 PASS, 0 FAIL.

- [PASS] Ei branche principale : scipy = mpmath.ei (rho_1, x = 37) 
- [PASS] borne de queue Rosser coherente : TB(N) >= part connue 2 sum_{N<j<=5000} 1/gamma^2 -- N=300: TB=3.241e-03, connue=2.745e-03; N=600: TB=2.050e-03, connue=1.582e-03; N=1000: TB=1.445e-03, connue=9.855e-04; N=2000: TB=8.867e-04, connue=4.310e-04
- [PASS] charge de cellule = increment du cote premier (pondere : sum Lambda ; comptage : sum 1/k ; masse lissee) -- lisse 4.7e-10; pondere 0.0e+00; comptage 0.0e+00
- [PASS] residu lisse de troncature sous la borne Rosser INDEPENDANTE |eps_5000| <= TB(5000) x (300 cellules, 600 bords) -- rapport max 7.93e-03 (la borne n'est pas atteinte : elle ne contraint pas)
- [PASS] telescopage des cellules sur fenetres 12/24/36 evenements (charge et somme spectrale lissee) -- 897 fenetres ; ecart max charge 2.8e-14, spectral 6.7e-16
- [PASS] deplacement : tout evenement change de cellule d'au plus un rang, vers le bas (indice 0 ou -1) -- 2093 cas
- [PASS] deplacement : variation de charge (controle) = charge des deux portions de bord (identite exacte) 
- [PASS] quatre transitions : alternance stricte AB/BA et |#AB - #BA| <= 1 (299 x 3 fenetres d'evenements) 
- [PASS] deux transitions de maintien distinctes (AA et BB) toutes deux presentes -- AA 3939, BB 3603
- [PASS] raccord : M = p_min(e) = Occ(l) et M dans sa cellule de sortie (Tour e) et d'entree (Tour l) -- 299/299
- [PASS] raccord : aucune omission ni double comptage de M (M dans l'intersection des deux cellules) 
- [PASS] composition : deux fenetres consecutives se recouvrent EXACTEMENT sur la cellule de M dans la Tour du membre intermediaire -- 298 raccords
- [PASS] composition : aucun evenement perdu (charge de l'union = somme - recouvrement), telescopage spectral exact 
- [PASS] petites translations : log lambda et membre seul d'ordre 1 -- pentes 1.000, 1.000
- [PASS] petites translations : paire - double ON d'ordre 2 (parite, `mirrorPairTerm_even`) -- pente 2.000
- [PASS] petites translations : paire - SIMPLE ON d'ordre 0 (ne tend pas vers 0 : tend vers le terme ON) -- pente 0.000
- [PASS] inversion : branche theta = T log C_k - k pi dans ]0, pi/2[ et restitution (T, beta) (300 x 4 profils) -- erreur max 6.4e-07
- [PASS] retrait certifie : 3 contributions signees retirees exactement, identite R - P3 = groupe + suivants -- identite par construction (difference) : non comptee comme validation
- [PASS] sensibilite : residu sous la borne independante a toute coupure 
- [PASS] Hardy Z : aucun changement de signe strictement entre deux zeros consecutifs (299 intervalles) 
- [PASS] comptage complet de la bande (mpmath nzeros, Turing) = nombre de zeros listes sous T_300 -- N(541.95) = 300

## Test 1 -- restitution de chaque cellule authentique (300 cellules pivot, trois canaux)

Residu relatif median |residu| / |cote premier - fond| (residu par difference, N = 5000) : lisse 1.03e-03, pondere 7.10e-02, comptage 7.09e-02.
Borne independante (lisse seul) : |eps_5000| / (TB(5000) x) <= 7.93e-03 ; TB(5000) = 4.541e-04. Canaux pondere et comptage : aucune borne de queue calculee (convergence conditionnelle) ; residu = mesure seule.
Part mediane du membre dans la somme des modules des variations spectrales : lisse 0.000, pondere 0.071, comptage 0.071.

Telescopage : fenetres de m EVENEMENTS premiers (m = 12/24/36, jamais identifiees a des groupes de membres) couvertes par m=12: 7..20 cellules, m=24: 14..28 cellules, m=36: 22..35 cellules de la Tour d'arrivee.

## Test 2 -- deplacement des frontieres (299 passages, 37 evenements apres Occ(e), 7 profils SYNTHETIQUES)

Fraction d'evenements changeant de cellule / prediction |D|/pi : beta=0.499: 0.00000/0.00000, beta=0.49: 0.00000/0.00002, beta=0.45: 0.00009/0.00008, beta=0.4: 0.00009/0.00016, beta=0.3: 0.00027/0.00032, beta=0.2: 0.00054/0.00048, beta=0.1: 0.00081/0.00064.
Evenements susceptibles de changer de cellule pour AU MOINS UNE beta de ]0, 1/2] (fraction de cellule sous le decalage maximal (pi/2 - arctan 2T_l)/pi < 1/(2 pi T_l)) : 9/11063 ; tous les autres ont une appartenance identique pour toute position radiale.
Premier partage M changeant de cellule dans la Tour d'arrivee : beta=0.499: 0/299, beta=0.49: 0/299, beta=0.45: 0/299, beta=0.4: 0/299, beta=0.3: 0/299, beta=0.2: 0/299, beta=0.1: 0/299. Le raccord compile n'impose aucun indice a M (`every_prime_in_every_tower`) : un changement d'appartenance n'est PAS une violation.
Restitution apres deplacement : contre les VRAIS premiers, le profil deplace (membre + miroir) differe du simple ON par un defaut non nul d'ordre zero (median |defaut|/sqrt(x) = 3.776e-07) : c'est le defaut d'insertion compile (`insertTwo_not_reconstruct`), aveugle a la question posee (il teste les zeros numeriques, pas un monde ou la rupture serait reelle).

## Test 3 -- quatre transitions (AA, BB, AB, BA) sur les fenetres d'evenements 12/24/36 de chaque passage

Charges, magnitudes, alternance et avances de phase par canal : fonctions des premiers et de T_l SEULS (exact : aucune variable radiale n'y entre). Le seul acces au profil radial est la phase de lecture accordee phi_beta : variation relative mediane de la lecture accordee entre beta = 1/2 et 0,4 : 2.05e-04 (lecture, pas une obligation : la valeur vraie n'est fixee par aucun enonce acquis independant de la restitution).

## Test 4 -- raccord au premier partage (299 passages)

Occurrence, premier attendu, contacts encadrants et indices calcules : coherents sur 299/299 ; M est dans l'intersection des cellules de sortie et d'entree (aucune omission, aucun double comptage). Position de M dans la cellule d'entree (fraction) : min 0.002, max 0.995. Ces lectures valent pour toute position radiale de l'arrivee (la cellule se translate, `entry_position_window`) : aucune obligation demontree n'est violee par une translation.

## Test 5 -- composition de 2, 3, ..., 20 passages

Raccord exact : la fenetre du passage n se termine a la borne superieure de la cellule de M = p_min(e) dans la Tour de l, la fenetre du passage n+1 commence a sa borne inferieure : recouvrement = une cellule, sans perte ni double comptage apres soustraction. Composition cumulative : avance de hauteur > 0 et contraction du pas cumulee ; ces quantites sont des fonctions des hauteurs, elles ne lisent pas le facteur radial (aucune contrainte cumulative sur lambda n'apparait).

## Test 6 -- petites translations (membre 150, x = p_min, 50 chiffres, d = 1e-1 .. 1e-12, deux cotes)

Pentes log-log (d <= 1e-3, cote bas) : log lambda 1.000, membre seul 1.000, paire - double 2.000, paire - simple 0.000. Detecteurs continus : contacts, phase, membre seul (ordre 1) ; paire contre double (ordre 2) ; paire contre simple : saut d'ordre 0 (et comptage +1). Detecteurs a seuil : appartenance aux cellules, nulle tant que le decalage -D/pi reste sous la position de l'evenement dans sa cellule (`arrival_cell_unchanged_iff`) ; ici la plus petite position des 37 evenements est 2.375e-02, superieure au decalage MAXIMAL possible (pi/2 - arctan 2T)/pi = 4.991e-04 : aucune beta de ]0, 1/2] ne change un indice de cette fenetre (aucun d de la grille 1e-1..1e-12 ne detecte : oui). Lectures entieres (charges, comptages premiers, classes) : jamais.

## Test 7 -- arrivee, miroir, conjugues, autres points de la fibre (canal lisse, coefficients propres)

Portee des obligations : sur UN membre (contacts, enveloppe, phase, facteur radial) ; sur la FIBRE (pas de comptage N(T_l) - N(T_e) = fibre avec multiplicites, `passage_count_step_eq_fiber`) ; sur la SOMME de tous les suivants (budget, queue). Aucune fibre a deux points ni consecutivite immediate du miroir n'est supposee : le miroir est un point de la fibre (`two_le_fiberCount_of_low`) ; un point ON supplementaire de meme hauteur augmente la fibre sans changer lambda (`hDoubleOn`).

## Test 8 -- inversion et facteur radial

Restitution exacte de (T, beta) depuis deux contacts consecutifs (erreur max 6.4e-07), branche ]0, pi/2[ ; amplification |d beta / d log C| ~ 1.000 T^2 (ON) : une lecture a 1e-12 pres des contacts fixe beta a ~T^2 1e-12. Composition avec les contraintes du passage : fenetre 1 <= lambda < e^(1/(2T^2)) admet toute beta de ]0, 1/2] (E200, E201). Aucune lecture arithmetique independante ne fournit les contacts : les premiers ne sont jamais aux contacts (positions denses modulo un tour).

## Test 9 -- retrait exact des trois contributions certifiees (signes et phases conserves)

Quatre lectures distinctes, toutes vraies pour les zeros numeriques ON : domination d'enveloppe (297/297), ordre des contacts k = 1 vers z_1 (297/297), contribution signee (de signe variable : 141 positives), gain dans la restitution collective sur le support des contacts (gain_l <= gain_1 : 258/297). Aucune ne lit le facteur radial d'un membre a une hauteur non certifiee : la domination d'enveloppe est un theoreme pour toute arrivee basse (`lower_member_prisoner`), l'ordre des contacts est entraine par la fenetre (E201), le gain est une identite de produit scalaire sans borne demontree.

## Test 10 -- sensibilite au complement (coupures 300, 600, 1000, 2000, 5000)

Signal du membre en M depassant la borne demontree du complement TB(N) M : N=300: 1/43, N=600: 1/43, N=1000: 1/43, N=2000: 1/43, N=5000: 1/43. Avec le complement conserve a sa meilleure borne disponible (lineaire, forme Lean), tout detecteur fonde sur la valeur d'un membre a une abscisse donnee disparait ; la stabilite 300 -> 5000 du residu mesure est une sensibilite, pas un certificat.

## Test 11 -- fonction reelle de Hardy sur les intervalles entre hauteurs (299 intervalles, 24 points chacun)

Aucun changement de signe interieur (`lineValue_sign_constant_between`) ; un seul extremum interieur sur 299/299 intervalles. Comptage complet de la bande N(T_300 + 0,1) = 300 = 300 changements de signe : saturation N = N0 jusqu'a T_300 (numerique). Un changement de signe ne detecte que les multiplicites impaires ; une paire hors ligne ou un double ON ne change pas le signe de Z : la comparaison au comptage complet est la seule lecture, c'est le pas de comptage (outil conserve, non impose).


## Synthese

Ce que les tests verifient : identites exactes de charge, telescopage, raccord sans omission, recouvrement exact des fenetres consecutives, ordres des detecteurs, inversion, borne independante du complement lisse. Ce qu'ils ne lisent pas : aucune lecture arithmetique (charges, transitions, raccords, comptages premiers) ne depend de beta ; les seules quantites qui en dependent sont les contacts (translation), les contributions spectrales et le comptage des zeros. Aucune obligation acquise, independante de la restitution elle-meme, n'est violee par une premiere rupture synthetique : le defaut de restitution d'un profil deplace contre les vrais premiers est le defaut d'insertion compile, et le seul detecteur a saut (paire contre simple, comptage + 1) est le pas de comptage, qui exige aussi la simplicite.
