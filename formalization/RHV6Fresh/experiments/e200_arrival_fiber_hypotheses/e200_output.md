# E200 -- hypotheses de travail sur la fibre d'arrivee (observation numerique, hors Lean)

Temps d'execution : 3.1 s. Contrôles : 48/48 PASS. Aucune derivation : observations seulement ; zeros Odlyzko (5000), ON numeriquement ; E174 (cite, non rejoue) : exhaustivite et simplicite certifiees sous T_cut=5448.3852.

## Resume PASS/FAIL

| # | contrôle | résultat | détail |
|---|---|---|---|
| 1 | H1.01 rang+1 et premier partage p_min(e)=Occ(l) (299 passages) | PASS | 299/299 |
| 2 | H1.02 idem sur 4999 passages | PASS | 4999/4999 |
| 3 | H1.300 obligation 'pitch_contracted' : 0 violation, toutes grilles (7 beta) | PASS | violations=0 |
| 4 | H1.300 obligation 'phase_window' : 0 violation, toutes grilles (7 beta) | PASS | violations=0 |
| 5 | H1.300 obligation 'lambda_range' : 0 violation, toutes grilles (7 beta) | PASS | violations=0 |
| 6 | H1.300 obligation 'contacts_eq_line_x_lambda' : 0 violation, toutes grilles (7 beta) | PASS | violations=0 |
| 7 | H1.300 emboitement C_k(l)<C_k(e), k=1..200, toutes grilles | PASS | violations=0 |
| 8 | H1.300 inversion restitue (T,beta) a 1e-10 (toutes grilles) | PASS | max|dT|=1.71e-13 max|dbeta|=1.17e-12 (voie lambda 5.86e-14) |
| 9 | H1.300 lambda=1 exactement (log lambda = 0) pour beta=1/2 ; >0 pour les autres | PASS | max|loglam(1/2)|=0.0e+00 |
| 10 | H1.300 log lambda < 1/(2T^2) strictement (rapport max<1) | PASS | rapport max=0.98000 (beta=0.01) |
| 11 | H1.5000 obligation 'pitch_contracted' : 0 violation, toutes grilles (7 beta) | PASS | violations=0 |
| 12 | H1.5000 obligation 'phase_window' : 0 violation, toutes grilles (7 beta) | PASS | violations=0 |
| 13 | H1.5000 obligation 'lambda_range' : 0 violation, toutes grilles (7 beta) | PASS | violations=0 |
| 14 | H1.5000 obligation 'contacts_eq_line_x_lambda' : 0 violation, toutes grilles (7 beta) | PASS | violations=0 |
| 15 | H1.5000 emboitement k=1..200 : ON 0 violation ; violations des grilles decalees seulement aux passages de tres petit dT | PASS | violations par beta={0.5: 0, 0.45: 0, 0.4: 0, 0.3: 0, 0.2: 1, 0.1: 1, 0.01: 3} ; passages concernes (rang n->n+1)=[1496, 3777, 4765] dT=[0.0975, 0.0908, 0.0433] (observe : l'emboitement distingue ces grilles pour de tels dT) |
| 16 | H1.5000 inversion restitue (T,beta) a 1e-10 (toutes grilles) | PASS | max|dT|=1.82e-12 max|dbeta|=1.58e-11 (voie lambda 6.02e-13) |
| 17 | H1.5000 lambda=1 exactement (log lambda = 0) pour beta=1/2 ; >0 pour les autres | PASS | max|loglam(1/2)|=0.0e+00 |
| 18 | H1.5000 log lambda < 1/(2T^2) strictement (rapport max<1) | PASS | rapport max=0.98000 (beta=0.01) |
| 19 | H1.k* seuil d'emboitement numerique = formule exacte k>RHS/coef | PASS | 299 passages x 7 grilles |
| 20 | H1.k* identique pour toutes les grilles (le seuil ne distingue pas ON/decalee) | PASS | ON (min,med,max)=(0, 0.0, 0) ; beta=0.01 (0, 0.0, 0) |
| 21 | H1.q max_beta [atan(T/b)-atan(2T)] = pi/2-atan(2T) < 1/(2T) (T_1,T_10,T_100,T_300, aussi 5000) | PASS | T_1: 0.035359<0.035374; ratio max sur 5000=1.000000 |
| 22 | H1.res beta=0.4 distingue de 1/2 par un ecart de phase = fraction de la largeur de fenetre 1/(2T) | PASS | fraction (min,med,max) sur 300 = 0.1998,0.2000,0.2000 |
| 23 | H1.cells translation T log(lambda)/pi < 1/(2 pi T) : bien en deca d'une cellule | PASS | max=0.00742 cellule |
| 24 | W.H1 temoin : passages verticaux (T_n,.75)->(T_{n+1},.25) satisfont toutes les obligations de contacts (299) | PASS | violations={'pitch_contracted': 0, 'phase_window': 0, 'lambda_range': 0, 'contacts_eq_line_x_lambda': 0, 'nesting_k_ge_1': 0} |
| 25 | W.H1 temoin : passage horizontal (meme hauteur) : pas non contracte (observe, 300/300 non contractes) | PASS | contracte=0/300 |
| 26 | W.H2a temoin : comptage par hauteur saute de 2 a chaque hauteur (300/300) | PASS | sauts uniques={2} |
| 27 | W.H2a temoin : rang avance de 2 par hauteur, rang<->evenement premier injectif (Occ(rang) distincts) | PASS | 600 membres, 600 premiers distincts |
| 28 | W.H1 temoin : premier partage p_min(e)=Occ(l) sur tous les passages consecutifs de membres | PASS | 599 passages |
| 29 | H2a reels : N(T_{n+1})-N(T_n)=1 et rang+1 sur 4999/4999 passages | PASS | coincidences=4999/4999 |
| 30 | H2c histogramme rang-par-hauteur : seule la valeur 1 (4999) | PASS | histogramme={1: 4999} |
| 31 | H2c hauteurs toutes distinctes (aucune fibre a deux points dans les donnees) | PASS | ecart min=0.043254 (rang 4765), mediane=1.0135 |
| 32 | H2c contraction relative du pas pi/T entre passages = dT/T_l >0 (min,med) | PASS | min=8.272e-06 med=3.367e-04 (cellule: pas = pi/T) |
| 33 | H2b paire synthetique 0.4/0.6 a T_{n+1} : comptage saute de 2, rang avance de 2 (deux evenements premiers a une hauteur) | PASS | saut=2, membres 40->41 |
| 34 | H2b grammaire = fonction du rang seul : la suite avec paire = la suite de 41 rangs sans paire (identique apres reindexation, rang+1 apres la paire) | PASS | 41 rangs |
| 35 | H2b grammaire des deux membres de la paire = grammaire de rangs consecutifs n+1,n+2 (aveugle a meme hauteur) | PASS | (31, 37, 4, 'B') ; (37, 41, 2, 'A') |
| 36 | H2b positions de non-alternance stricte des etats (A/B) identiques avec et sans paire (fonction du rang seul) | PASS | 12 positions de repetition d'etat sur 41 rangs, memes des deux cotes (l'alternance stricte des etats n'est pas observee en general) |
| 37 | H2b paire a chaque T_{n+1} (n=1..299) : saut de comptage 2 partout | PASS | 299/299 |
| 38 | H3a 5000 zeros simples numeriquement (ecarts > 0) | PASS | min ecart=0.04325; cite E174 : simplicite certifiee sous 5448.3852 (hors ce script) |
| 39 | H3b double ON : lambda=1 exactement, regime conserve, pas de comptage 2, sous-but N(T_l)<N(T_e)+2 FAUX | PASS | lambda=1.0 |
| 40 | H3b simple ON : lambda=1, sous-but vrai, regime conserve | PASS |  |
| 41 | H3b paire bas/miroir : lambda>1, sous-but faux, regime non conserve | PASS | lambda=1.00000097 |
| 42 | H3b reflexion : {(0.4,T)} seul n'est pas stable par rho->1-conj(rho) ; {(0.4,T),(0.6,T)} l'est ; {(0.5,T)} l'est | PASS | regle de fermeture |
| 43 | H3b sous-but vrai <-> fibre = un point simple parmi les 4 cas sauf double/pair (observation tabulee) | PASS | [True, False, False, True] |
| 44 | H3c amplitude lissee paire(d=0.1) >= double ON sur x in [1e2,1e6], 4 hauteurs | PASS | ratio min/max (T_1)=1.1075/2.1 |
| 45 | H3c ratio ~ cosh(d log x) (courbure 2(cosh-1)) a precision relative 1e-1 pres de T_1 | PASS | ecart rel T_1 = 9.231e-04 ; T_300 6.344e-07 |
| 46 | H3c horizon ou la paire depasse le double de 1%/10% : x<1e2 pour T_1..T_300 (observation) | PASS | x(1%)=4.18, x(10%)=85.40, x(x2)=530112.6 |
| 47 | H3c meme comptage avec multiplicite (2) pour double ON et paire : le comptage ne separe pas ; seule la position radiale | PASS | mult=2, pas=2 des deux cotes |
| 48 | H3c signal signe normalise echantillonne (T_1) : max|paire| > max|double| sur [1e2,1e6] | PASS | max|double|=1.9897e-02 max|paire|=4.1894e-02 (maxima echantillonnes) |

## H1 -- grilles d'arrivee a la hauteur T_{n+1} (300 premiers passages)

| beta | cellules (min/med/max) | rapport log lambda/(1/(2T^2)) (min/med/max) | err T | err beta | k* max | violations (somme) |
|---|---|---|---|---|---|---|
| 0.5 | 0.00e+00/0.00e+00/0.00e+00 | 0.0000/0.0000/0.0000 | 1.7e-13 | 1.1e-12 | 0 | 0 |
| 0.45 | 2.94e-05/4.96e-05/7.57e-04 | 0.0999/0.1000/0.1000 | 1.7e-13 | 1.2e-12 | 0 | 0 |
| 0.4 | 5.87e-05/9.91e-05/1.51e-03 | 0.1999/0.2000/0.2000 | 1.7e-13 | 1.2e-12 | 0 | 0 |
| 0.3 | 1.17e-04/1.98e-04/3.03e-03 | 0.3999/0.4000/0.4000 | 1.7e-13 | 1.1e-12 | 0 | 0 |
| 0.2 | 1.76e-04/2.97e-04/4.54e-03 | 0.5998/0.6000/0.6000 | 1.7e-13 | 1.1e-12 | 0 | 0 |
| 0.1 | 2.35e-04/3.96e-04/6.06e-03 | 0.7998/0.8000/0.8000 | 1.7e-13 | 1.0e-12 | 0 | 0 |
| 0.01 | 2.88e-04/4.86e-04/7.42e-03 | 0.9798/0.9800/0.9800 | 1.7e-13 | 1.1e-12 | 0 | 0 |

Observé (300 passages) : les sept grilles (ON et six décalées) satisfont les mêmes obligations (sur 5000, l'emboîtement k>=1 échoue pour 5 couples grille décalée/passage à dT<0,1 : contrôle 15) ; l'inversion restitue (T, beta) pour chacune (restitution, pas sélection).

### Quantité manquante pi/2-arctan(2T) et arctan(T/beta)-arctan(2T)

| T | T val | max pi/2-atan(2T) | 1/(2T) | q(0.4) | q(0.4)·2T | q(0.2) | q(0.2)·2T |
|---|---|---|---|---|---|---|---|
| T_1 | 14.1347 | 0.035359 | 0.035374 | 0.007068 | 0.1998 | 0.021211 | 0.5996 |
| T_10 | 49.7738 | 0.010045 | 0.010045 | 0.002009 | 0.2000 | 0.006027 | 0.6000 |
| T_100 | 236.5242 | 0.002114 | 0.002114 | 0.000423 | 0.2000 | 0.001268 | 0.6000 |
| T_300 | 541.8474 | 0.000923 | 0.000923 | 0.000185 | 0.2000 | 0.000554 | 0.6000 |

Résolution de phase pour séparer beta=0.4 de 1/2 : fraction de la largeur 1/(2T) = 0.1998 / 0.2000 / 0.2000 (min/méd/max sur 300). Observé.

## H2

- Passages réels : N(T_{n+1})-N(T_n)=1 sur 4999/4999. Écart de hauteur min=0.04325, médiane=1.0135 ; dT/T_l min=8.27e-06, méd=3.37e-04.
- Paire synthétique 0.4/0.6 à T_{n0+1} (n0=10) : saut de comptage 2, rang +2 ; grammaire identique après réindexation : True.
- Témoin W_0.25 : sauts de comptage par hauteur {2}, rang +2 par hauteur ; violations H1 des passages verticaux {'pitch_contracted': 0, 'phase_window': 0, 'lambda_range': 0, 'contacts_eq_line_x_lambda': 0, 'nesting_k_ge_1': 0}.

## H3 -- quatre cas (médiane de lambda sur 299 passages)

| cas | lambda | beta_l | fibre pts | fibre mult. | pas | sous-but N(T_l)<N(T_e)+2 | régime conservé | possible |
|---|---|---|---|---|---|---|---|---|
| simple ON | 1.0000000000 | 0.5 | 1 | 1 | 1 | True | True | True |
| double ON | 1.0000000000 | 0.5 | 1 | 2 | 2 | False | True | True |
| paire bas/miroir (0.4/0.6) | 1.0000009695 | 0.4 | 2 | 2 | 2 | False | False | True |
| simple bas sans miroir | 1.0000009695 | 0.4 | 1 | 1 | 1 | True | False | False |

### Amplitude lissée normalisée : paire d=0.1 contre double ON

| T | ratio min [1e2,1e6] | ratio max | x(>1%) | x(>10%) | x(>×2) |
|---|---|---|---|---|---|
| T_1 | 1.1075 | 2.11 | 4.18 | 85.40 | 530112.6 |
| T_10 | 1.1080 | 2.12 | 4.12 | 84.61 | 525258.9 |
| T_100 | 1.1081 | 2.12 | 4.12 | 84.61 | 525258.9 |
| T_300 | 1.1081 | 2.12 | 4.12 | 84.61 | 525258.9 |

Observé : le double ON et la paire ont le même comptage avec multiplicité (2) ; seule la position radiale les distingue (ratio ≈ cosh(d log x)). Maxima échantillonnés, pas des suprema.

Figures : fig1_loglambda.png, fig2_obligations.png, fig3_four_cases.png, fig4_amplitude.png. CSV : missing_quantity, h1_grids_summary_300, h1_violations_300, h3_four_cases, h3_amplitude_double_vs_pair.
