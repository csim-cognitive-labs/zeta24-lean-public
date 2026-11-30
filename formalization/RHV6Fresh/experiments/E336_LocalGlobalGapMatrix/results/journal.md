# E336 -- journal des controles

**21 PASS, 3 FAIL** sur 24 controles. Criteres predeclares non evalues : aucun.

| id | statut | critere | detail |
|---|---|---|---|
| P1a | PASS | predeclare | identite distributionnelle (reference N=5000) : erreurs bosse[0.5;2.6] 2.5e-13, bosse[1.5;4.5] 3.0e-12, bosse[3;7] 2.3e-12, bosse_modulee[1;5] 2.1e-12 |
| P1b | PASS | predeclare | convergence : bosse[0.5;2.6] N=10 1.2e-05 -> N=1000 1.8e-13, bosse[1.5;4.5] N=10 1.2e-05 -> N=1000 3.0e-12, bosse[3;7] N=10 7.3e-06 -> N=1000 2.0e-12, bosse_modulee[1;5] N=10 1.5e-06 -> N=1000 2.1e-12 |
| P1c | PASS | predeclare | falsifications detectees : signe +1/2 sur les atomes: max 1.17e+01 ; jacobien e^u applique aux atomes: max 1.53e+03 ; densite du fond sans jacobien (b e^{-u}): max 5.81e+00 ; facteur 2 cote spectral (conjugues comptes deux fois): max 4.90e-03 ; normalisation e^{+u/2} cote premier seul: max 9.93e-02 |
| P1d | PASS | predeclare | modes E334 contre reference N=106 : bosse[0.5;2.6] 3.87e-09/4.22e-09, bosse[1.5;4.5] 3.64e-10/3.75e-10, bosse[3;7] 2.13e-11/1.33e-12, bosse_modulee[1;5] 6.11e-12/6.88e-12 |
| P2d | PASS | predeclare | max_n /R_(n,5000)/ sur I1-I5 = 1.384e-03 |
| P2e | PASS | predeclare | max/R/ : N=1 1.508e-01, N=3 1.164e-01, N=10 5.985e-02, N=100 1.831e-02, N=1000 1.887e-03, N=5000 1.384e-03 |
| P2g | PASS | predeclare | modes E334 contre reference N=106 : max/S^E334 - S^ref/ = 4.31e-06 |
| P2a | PASS | predeclare | integrale brute = difference de Ei(rho log x) : ecart max 7.22e-15 sur 80 cas |
| P2b | PASS | predeclare | Re Ei(rho log x) scipy contre mpmath (30 chiffres) : ecart max 2.0e-15 |
| P2c | PASS | predeclare | additivite sur 1->2, 2->2, 2->4, 4->2 : D 0.0e+00, colonnes 2.8e-17, S5000 2.8e-16, R5000 2.9e-16 |
| P2f | PASS | predeclare | a eps = 1e-7 p, le saut w(p) = 1 de C est entierement dans le complement R_N pour tout N <= 5000 (colonnes continues) ; a eps fixe il passe dans S_N quand N croit (P2_jump_complement.csv) |
| P3a | PASS | predeclare | identifiables retrouvees a FWHM/10 : 18/18 (100%) |
| P3b | FAIL | predeclare | groupes fusionnes avec moins de pics que de membres : 10/13 (77%) |
| P3c | PASS | predeclare | hors resolution attribuees a tort : 0/0 (0%) ; critere VIDE : aucune frequence tau <= 60 n'est sous la FWHM dans ces fenetres |
| P3d | PASS | predeclare | pics parasites : 1/61 (2%) |
| P4c | FAIL | predeclare | conjoint <= 2 x independant : 0.262/0.070, 0.294/0.084, 0.299/0.058, 0.249/0.114 |
| P4d | FAIL | predeclare | prediction k -> k+1 <= 2 x independant(k+1) : 1.530/0.084, 1.355/0.058, 1.123/0.114 |
| P4f | PASS | a posteriori | [a posteriori] bande /tau - T/ < FWHM/2 des modes identifiables : mediane indep 1.88e-04, conjoint 6.72e-07, prediction 1.80e-04 ; fusionnes : indep 2.56e-02, conjoint 8.59e-03, prediction 9.76e-01 |
| P4e | PASS | predeclare | etendue de T entre fenetres, modes identifiables (3) : max 4.198e-03 (FWHM/10 = 0.341) |
| P4a | PASS | predeclare | additivite des fenetres pour des modes a parametres fixes (220 colonnes, unions de 2,3,5,10 ecarts) : ecart max 2.2e-16 (telescopage) |
| P4b | PASS | predeclare | rang(elementaires) = 50, rang(elementaires + 184 unions) = 50 : surcroit 0 |
| V0 | PASS | controle de validation | empreinte des criteres predeclares inchangee (a483235506eb3c30...) |
| P6a | PASS | predeclare | AUDIT_E334_REQUALIFICATION.md present ; couvre C5, J1, J2, C1, C2, C3, C4, C6, v1, v2 |
| V1 | PASS | controle de validation | modes E334 apparies a la reference : 106 hauteurs distinctes pour 106 modes ; hauteurs portant plusieurs modes : [] ; modes a plus de 1e-3 :  |

## D_n = S_{n,N} + R_{n,N} sur I1..I5

| fenetre | jeu | N | D_n | S | R | \|S\|/sum\|d\| |
|---|---|---|---|---|---|---|
| I1 [2,3] | reference | 1 | -0.018298 | -0.132593 | +1.14e-01 | 1.0000 |
| I1 [2,3] | reference | 3 | -0.018298 | -0.075672 | +5.74e-02 | 0.1085 |
| I1 [2,3] | reference | 10 | -0.018298 | +0.041553 | -5.99e-02 | 0.0387 |
| I1 [2,3] | reference | 100 | -0.018298 | -0.030155 | +1.19e-02 | 0.0090 |
| I1 [2,3] | reference | 1000 | -0.018298 | -0.016411 | -1.89e-03 | 0.0022 |
| I1 [2,3] | reference | 5000 | -0.018298 | -0.019682 | +1.38e-03 | 0.0017 |
| I1 [2,3] | E334 | 106 | -0.018298 | -0.022426 | +4.13e-03 | 0.0065 |
| I2 [3,5] | reference | 1 | +0.058764 | +0.179454 | -1.21e-01 | 1.0000 |
| I2 [3,5] | reference | 3 | +0.058764 | -0.011411 | +7.02e-02 | 0.0266 |
| I2 [3,5] | reference | 10 | +0.058764 | +0.025798 | +3.30e-02 | 0.0286 |
| I2 [3,5] | reference | 100 | +0.058764 | +0.066275 | -7.51e-03 | 0.0242 |
| I2 [3,5] | reference | 1000 | +0.058764 | +0.060280 | -1.52e-03 | 0.0101 |
| I2 [3,5] | reference | 5000 | +0.058764 | +0.058749 | +1.48e-05 | 0.0064 |
| I2 [3,5] | E334 | 106 | +0.058764 | +0.055585 | +3.18e-03 | 0.0198 |
| I3 [5,7] | reference | 1 | -0.116702 | -0.267453 | +1.51e-01 | 1.0000 |
| I3 [5,7] | reference | 3 | -0.116702 | -0.000337 | -1.16e-01 | 0.0006 |
| I3 [5,7] | reference | 10 | -0.116702 | -0.085783 | -3.09e-02 | 0.0887 |
| I3 [5,7] | reference | 100 | -0.116702 | -0.124651 | +7.95e-03 | 0.0483 |
| I3 [5,7] | reference | 1000 | -0.116702 | -0.117676 | +9.74e-04 | 0.0213 |
| I3 [5,7] | reference | 5000 | -0.116702 | -0.116379 | -3.23e-04 | 0.0137 |
| I3 [5,7] | E334 | 106 | -0.116702 | -0.108550 | -8.15e-03 | 0.0417 |
| I4 [7,11] | reference | 1 | +0.002268 | +0.014214 | -1.19e-02 | 1.0000 |
| I4 [7,11] | reference | 3 | +0.002268 | -0.090947 | +9.32e-02 | 0.7619 |
| I4 [7,11] | reference | 10 | +0.002268 | -0.026568 | +2.88e-02 | 0.0420 |
| I4 [7,11] | reference | 100 | +0.002268 | -0.006086 | +8.35e-03 | 0.0027 |
| I4 [7,11] | reference | 1000 | +0.002268 | +0.002001 | +2.67e-04 | 0.0004 |
| I4 [7,11] | reference | 5000 | +0.002268 | +0.002009 | +2.59e-04 | 0.0002 |
| I4 [7,11] | E334 | 106 | +0.002268 | -0.013829 | +1.61e-02 | 0.0060 |
| I5 [11,13] | reference | 1 | +0.194939 | +0.316532 | -1.22e-01 | 1.0000 |
| I5 [11,13] | reference | 3 | +0.194939 | +0.261861 | -6.69e-02 | 0.4829 |
| I5 [11,13] | reference | 10 | +0.194939 | +0.193129 | +1.81e-03 | 0.2110 |
| I5 [11,13] | reference | 100 | +0.194939 | +0.213246 | -1.83e-02 | 0.0821 |
| I5 [11,13] | reference | 1000 | +0.194939 | +0.193061 | +1.88e-03 | 0.0345 |
| I5 [11,13] | reference | 5000 | +0.194939 | +0.195095 | -1.56e-04 | 0.0227 |
| I5 [11,13] | E334 | 106 | +0.194939 | +0.223563 | -2.86e-02 | 0.0830 |
