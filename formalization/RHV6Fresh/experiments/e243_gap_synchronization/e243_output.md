# E243 -- synchronisation par écart (aucune normalisation)

## T1 formes closes
[PASS] T1 : erreurs relatives max closed_vs_sinh=2.38e-12, closed_vs_quad=1.06e-11, closed_vs_quad_L1=8.57e-14, unit_sinc=6.31e-11

## T2 loi par écart, canal psi : S_N(n) = sum_{j<=N} 2 Re Delta_{rho_j,n}  contre  C_n

Ensemble p<2000 (303 écarts) ; |C_n| médian = 2.632, C_n médian = -0.888, écart g_n médian = 6.0
N | variante | med|S-C| | max|S-C| | med rel | p90 rel
10 | brut | 2.3072 | 16.345 | 0.9440 | 1.8467
10 | Cesàro | 2.5130 | 22.457 | 0.9841 | 1.3299
100 | brut | 1.2553 | 12.400 | 0.6208 | 2.3402
100 | Cesàro | 1.7513 | 11.996 | 0.7454 | 1.5417
1000 | brut | 0.3185 | 2.681 | 0.1511 | 0.6348
1000 | Cesàro | 0.2607 | 4.160 | 0.1279 | 0.5934
5000 | brut | 0.0853 | 1.067 | 0.0410 | 0.1688
5000 | Cesàro | 0.0590 | 0.779 | 0.0308 | 0.1220

Ensemble p<1e4 (1229 écarts) ; |C_n| médian = 3.279, C_n médian = -1.608, écart g_n médian = 6.0
N | variante | med|S-C| | max|S-C| | med rel | p90 rel
10 | brut | 3.1977 | 27.845 | 0.9957 | 1.2873
10 | Cesàro | 3.2295 | 27.672 | 0.9972 | 1.1186
100 | brut | 3.0772 | 25.857 | 0.9269 | 1.8592
100 | Cesàro | 3.2070 | 26.253 | 0.9599 | 1.3977
1000 | brut | 1.4236 | 13.367 | 0.4722 | 1.7952
1000 | Cesàro | 2.1747 | 19.127 | 0.6368 | 1.5557
5000 | brut | 0.4694 | 6.354 | 0.1373 | 0.6264
5000 | Cesàro | 0.5172 | 8.201 | 0.1430 | 0.6749
[PASS] T2 : médiane |S-C| (Cesàro, p<2000) N=10,100,1000,5000 : 2.5130, 1.7513, 0.2607, 0.0590 ; erreur relative médiane à N=5000 : 0.0308 (brut 0.0410) ; critère : décroissance N=10>100>5000 et rel<5 %

## T3 loi par écart, canal J (comptage / li), quadrature de Gauss-Legendre en t
95 écarts p<500 ; C^J médian = -0.0164
N | variante | med|S-C| | max|S-C| | med rel | p90 rel
10 | brut | 0.20826 | 1.0394 | 0.7391 | 6.2509
10 | Cesàro | 0.27593 | 1.2156 | 0.9469 | 2.1574
100 | brut | 0.09628 | 0.5613 | 0.2862 | 1.1745
100 | Cesàro | 0.08579 | 0.6338 | 0.3592 | 1.0142
1000 | brut | 0.01137 | 0.1388 | 0.0432 | 0.3620
1000 | Cesàro | 0.01426 | 0.0916 | 0.0508 | 0.1709
5000 | brut | 0.00441 | 0.0390 | 0.0128 | 0.0763
5000 | Cesàro | 0.00322 | 0.0238 | 0.0132 | 0.0453
[PASS] T3 : médiane |S-C^J| (Cesàro) N=10,100,1000,5000 : 0.27593, 0.08579, 0.01426, 0.00322 ; relatif médian N=5000 : 0.0132 ; critère décroissance + rel<10 %

## T4 filtre sinh/sinc : |Delta| = e^{m/2} 2h |sinh(rho h)/(rho h)|
formule fermée vs mpmath (40 chiffres, 300 entrées) : erreur max relative à l'échelle e^{m/2} 2h du filtre (mêmes abscisses a,b en double) 6.63e-16 ; différence directe en double vs formule fermée : 4.9e-09 (annulation numérique de la différence)
coupure pi/h (~2 pi p/g) : médiane 3727, min 12, max 31196 ; zéros sous la coupure : médiane 3195
fraction de sum_j|Delta_j| venant de T_j<pi/h : médiane 0.864, quartiles 0.622/1.000, min 0.000
poids plat T<0.1/h : |Delta|/(g p^-1/2) médian 0.9992 (5-95 % : 0.998-1.000)
fraction médiane par tranche de p : {'2-100': 0.12470556200385283, '100-1000': 0.4084666196396572, '1000-10000': 0.954499348697935}
[PASS] T4 : formule fermée exacte vs mpmath (6.6e-16) ; fraction de sum|Delta| sous T<pi/h : médiane 0.864 (MESURE) ; poids ~ g p^-1/2 (rapport médian 0.999) sous 0.1/h

## T5a battements : intensité |sum_j Delta_j|^2 = diagonale + termes croisés (N=300, p<2000)
corr(C_n, S_N_lineaire) : Pearson +0.923, Spearman +0.869
corr(C_n, croise) : Pearson +0.310, Spearman -0.403
corr(C_n, diagonale) : Pearson +0.903, Spearman +0.845
corr(C_n, intensite) : Pearson +0.644, Spearman +0.214
régression C_n = a S_N + b : a=0.935, b=-0.006, R^2=0.852
R^2 de C_n sur le terme croisé : 0.096
[PASS] T5a : C_n est linéaire en S_N (Pearson +0.923, R^2=0.852) ; croisé : +0.310, diagonale : +0.903 ; critère : |corr(S)|>0.9 et |corr(croisé)|<|corr(S)|

## T5b contacts C_k(j)=exp((theta_j+k pi)/T_j), theta=arctan(2T) (N=1000, p<2000)
fraction (gap,zéro) avec contact dans l'écart : 0.840 ; part de sum|2Re Delta| sur ces zéros : 0.656 (si aucun lien : ~0.840)
corr(C_n, S_contact) = +0.671 ; corr(C_n, S_sans) = +0.822 ; corr(C_n, S_total) = +0.985
accord de signe avec C_n : contact 0.620, sans 0.802, total 0.987
médiane |S-C| : contact 2.364, sans 1.254, total 0.319
hasard (sous-ensembles aléatoires de même taille, 50 tirages) : corr +0.915±0.008, signe 0.888, med|S-C| 0.796
[MESURE] T5b : contacts dans l'écart : corr(C, S_contact)=+0.671 contre hasard +0.915±0.008 ; signe 0.62 (hasard 0.89) ; la somme complète est nécessaire (corr +0.985) ; contact porte C spécifiquement : NON

## T5c synchronisation distributionnelle : F_X(t)=e^{t/2} sum_j 2cos(T_j t) e^{-T_j^2/2X^2}
X=300: grille 11516 points ; 59 puissances de premiers (log n dans la fenêtre, 41 isolées) ; décalage médian du minimum 0.034/X ; hauteur mesurée/hauteur prédite (RHS complet) médiane 1.000 [1.000,1.000] ; hauteur isolée/(Lambda X/sqrt(2 pi)) médiane 0.9994122833870117 ; résidu RMS rel. hors pics 0.0000, total 0.0000 ; <F/e^t> hors pics 0.9692
X=800: grille 30710 points ; 60 puissances de premiers (log n dans la fenêtre, 60 isolées) ; décalage médian du minimum 0.032/X ; hauteur mesurée/hauteur prédite (RHS complet) médiane 1.000 [1.000,1.000] ; hauteur isolée/(Lambda X/sqrt(2 pi)) médiane 0.9994532292310121 ; résidu RMS rel. hors pics 0.0000, total 0.0000 ; <F/e^t> hors pics 0.9762
X=1500: grille 57580 points ; 60 puissances de premiers (log n dans la fenêtre, 60 isolées) ; décalage médian du minimum 0.038/X ; hauteur mesurée/hauteur prédite (RHS complet) médiane 1.000 [0.999,1.000] ; hauteur isolée/(Lambda X/sqrt(2 pi)) médiane 0.9989964854385122 ; résidu RMS rel. hors pics 0.0015, total 0.0006 ; <F/e^t> hors pics 0.9780
[PASS] T5c : positions des pics à log p^k (décalage médian 0.03/X, 0.03/X, 0.04/X) ; hauteurs mesurées/prédites médianes 1.000, 1.000, 1.000 (X=300,800,1500) ; zéros tronqués à 5000 (T<=5447) ; critère décalage<0.5/X et |rapport-1|<10 %

## T5d biais de Landau : L_X(x)=sum_{T_j<=X} cos(T_j log x)  contre  -(X/2pi) Lambda(x)/sqrt(x)
60 puissances de premiers : pente mesurée/prédite médiane 0.9996, min 0.995, max 1.013
Lambda estimé (= -2 pi sqrt(x) pente) vs Lambda : erreur abs médiane 0.0034, max 0.0223
163 milieux d'écart (non puissances de premiers) : Lambda estimé médiane +0.0020, |.| médiane 0.0398, max |.| 5.1523 (Lambda minimal des puissances de premiers : 0.693)
milieux résolus (distance logarithmique au plus proche p^k >= 2pi/500 = 0.0126) : 35 ; |Lambda estimé| médian 0.0037, max 0.0403
milieux non résolus (queue du noyau de Dirichlet d'un p^k voisin, sin(X u)/u, d'amplitude ~Lambda/(2 pi sqrt(x) u) sur la plage X finie) : 128 ; max |Lambda estimé| 5.152
[PASS] T5d : pente/prédiction médiane 1.000 sur 60 puissances de premiers ; milieux résolus (35) : |Lambda estimé| max 0.040 ; non résolus (128) : max 5.15 (queue du noyau d'un p^k voisin) (critère : médiane à 5 % et max résolus < ln2/2)

## T6 monde témoin W_delta = zeta(s-delta) zeta(s+delta) : zéros rho_j +- delta, poids Lambda(n)(n^d+n^-d)

delta=0.1 : C_n^delta médian -2.197 ; N | variante | med|S-C| | med rel | p90 rel
10 | brut | 5.4505 | 0.9440 | 1.8394
10 | Cesàro | 6.0108 | 0.9841 | 1.3299
100 | brut | 3.0779 | 0.6208 | 2.3403
100 | Cesàro | 4.4047 | 0.7454 | 1.5417
1000 | brut | 0.7891 | 0.1511 | 0.6348
1000 | Cesàro | 0.6490 | 0.1278 | 0.5934
5000 | brut | 0.2095 | 0.0410 | 0.1688
5000 | Cesàro | 0.1438 | 0.0308 | 0.1220
C^d_n / (C_n (m^d + m^-d)), m = milieu géométrique : écart médian à 1 = 5.33e-07 (le poids varie peu sur un écart : même erreur relative que zeta, à O(d g/p))
amplitudes : |x^(rho_j+d-1)|=x^(d-1/2), |x^(rho_j-d-1)|=x^(-d-1/2) ; rapport à x=1000 : 3.98

delta=0.25 : C_n^delta médian -4.866 ; N | variante | med|S-C| | med rel | p90 rel
10 | brut | 12.4464 | 0.9440 | 1.8389
10 | Cesàro | 13.0675 | 0.9841 | 1.3299
100 | brut | 6.8428 | 0.6209 | 2.3406
100 | Cesàro | 9.5416 | 0.7454 | 1.5418
1000 | brut | 1.8032 | 0.1511 | 0.6347
1000 | Cesàro | 1.5214 | 0.1278 | 0.5934
5000 | brut | 0.4703 | 0.0409 | 0.1688
5000 | Cesàro | 0.3176 | 0.0308 | 0.1219
C^d_n / (C_n (m^d + m^-d)), m = milieu géométrique : écart médian à 1 = 2.06e-06 (le poids varie peu sur un écart : même erreur relative que zeta, à O(d g/p))
amplitudes : |x^(rho_j+d-1)|=x^(d-1/2), |x^(rho_j-d-1)|=x^(-d-1/2) ; rapport à x=1000 : 31.62
[PASS] T6 : loi par écart dans W_delta (cible propre) : relatif médian N=5000 Cesàro d=0.1: 0.0308, d=0.25: 0.0308 ; mondes hors ligne, poids Lambda(n)(n^d+n^-d)

## T7 (DIAGNOSTIC, hypothétique, PAS de vrais zéros) : zéro 1 remplacé par la paire 1/2 +- d + iT_1
d=0.05 : défaut d'insertion (poids 1+1 remplace 1) médian |D| = 0.2959 ; défaut de déformation (1/2+1/2) médian = 0.01293 = 5.1710 d^2 ; |C_n| médian 2.632
d=0.1 : défaut d'insertion (poids 1+1 remplace 1) médian |D| = 0.3796 ; défaut de déformation (1/2+1/2) médian = 0.05306 = 5.3058 d^2 ; |C_n| médian 2.632
d=0.2 : défaut d'insertion (poids 1+1 remplace 1) médian |D| = 0.7838 ; défaut de déformation (1/2+1/2) médian = 0.24153 = 6.0383 d^2 ; |C_n| médian 2.632
d=0.1 G= 5 K=  5 : résidu relatif dans les écarts ajustés 3.39e-14 ; hors 20.854 ; max|c_j| 3.10
d=0.1 G= 5 K= 10 : résidu relatif dans les écarts ajustés 1.93e-15 ; hors 2.057 ; max|c_j| 0.21
d=0.1 G= 5 K= 20 : résidu relatif dans les écarts ajustés 1.10e-15 ; hors 1.215 ; max|c_j| 0.05
d=0.1 G= 5 K= 40 : résidu relatif dans les écarts ajustés 1.26e-15 ; hors 1.131 ; max|c_j| 0.05
d=0.1 G= 5 K= 80 : résidu relatif dans les écarts ajustés 1.04e-15 ; hors 1.114 ; max|c_j| 0.04
d=0.1 G= 5 K=160 : résidu relatif dans les écarts ajustés 1.47e-15 ; hors 1.094 ; max|c_j| 0.04
d=0.1 G=10 K=  5 : résidu relatif dans les écarts ajustés 8.12e-01 ; hors 2.753 ; max|c_j| 0.35
d=0.1 G=10 K= 10 : résidu relatif dans les écarts ajustés 1.06e-14 ; hors 24.709 ; max|c_j| 3.26
d=0.1 G=10 K= 20 : résidu relatif dans les écarts ajustés 4.12e-15 ; hors 2.219 ; max|c_j| 0.20
d=0.1 G=10 K= 40 : résidu relatif dans les écarts ajustés 2.86e-15 ; hors 1.522 ; max|c_j| 0.09
d=0.1 G=10 K= 80 : résidu relatif dans les écarts ajustés 1.88e-15 ; hors 1.437 ; max|c_j| 0.08
d=0.1 G=10 K=160 : résidu relatif dans les écarts ajustés 1.70e-15 ; hors 1.383 ; max|c_j| 0.07
d=0.1 G=20 K=  5 : résidu relatif dans les écarts ajustés 8.45e-01 ; hors 1.099 ; max|c_j| 0.06
d=0.1 G=20 K= 10 : résidu relatif dans les écarts ajustés 6.00e-01 ; hors 2.192 ; max|c_j| 0.25
d=0.1 G=20 K= 20 : résidu relatif dans les écarts ajustés 7.49e-13 ; hors 2245.537 ; max|c_j| 348.87
d=0.1 G=20 K= 40 : résidu relatif dans les écarts ajustés 2.64e-15 ; hors 2.410 ; max|c_j| 0.18
d=0.1 G=20 K= 80 : résidu relatif dans les écarts ajustés 1.57e-15 ; hors 2.122 ; max|c_j| 0.16
d=0.1 G=20 K=160 : résidu relatif dans les écarts ajustés 7.57e-15 ; hors 1.995 ; max|c_j| 0.15
d=0.1 G=40 K=  5 : résidu relatif dans les écarts ajustés 9.27e-01 ; hors 1.046 ; max|c_j| 0.04
d=0.1 G=40 K= 10 : résidu relatif dans les écarts ajustés 8.91e-01 ; hors 1.114 ; max|c_j| 0.06
d=0.1 G=40 K= 20 : résidu relatif dans les écarts ajustés 8.17e-01 ; hors 1.707 ; max|c_j| 0.15
d=0.1 G=40 K= 40 : résidu relatif dans les écarts ajustés 3.08e-13 ; hors 997.769 ; max|c_j| 97.63
d=0.1 G=40 K= 80 : résidu relatif dans les écarts ajustés 6.49e-15 ; hors 4.880 ; max|c_j| 0.35
d=0.1 G=40 K=160 : résidu relatif dans les écarts ajustés 5.24e-15 ; hors 3.650 ; max|c_j| 0.27
[DIAGNOSTIC] T7 : K>=G : résidu dans les écarts ajustés <= 9.4e-13 (ajustement exact) ; hors des écarts ajustés : résidu relatif médian 2.07, min 1.09 (échec du transport) ; K<G : résidu médian 0.83 ; hypothétique, pas de vrais zéros

## Résumé
Temps total : 38.7 s
Décompte des statuts : PASS=8, MESURE=1, DIAGNOSTIC=1
- T1 [PASS] erreurs relatives max closed_vs_sinh=2.38e-12, closed_vs_quad=1.06e-11, closed_vs_quad_L1=8.57e-14, unit_sinc=6.31e-11
- T2 [PASS] médiane |S-C| (Cesàro, p<2000) N=10,100,1000,5000 : 2.5130, 1.7513, 0.2607, 0.0590 ; erreur relative médiane à N=5000 : 0.0308 (brut 0.0410) ; critère : décroissance N=10>100>5000 et rel<5 %
- T3 [PASS] médiane |S-C^J| (Cesàro) N=10,100,1000,5000 : 0.27593, 0.08579, 0.01426, 0.00322 ; relatif médian N=5000 : 0.0132 ; critère décroissance + rel<10 %
- T4 [PASS] formule fermée exacte vs mpmath (6.6e-16) ; fraction de sum|Delta| sous T<pi/h : médiane 0.864 (MESURE) ; poids ~ g p^-1/2 (rapport médian 0.999) sous 0.1/h
- T5a [PASS] C_n est linéaire en S_N (Pearson +0.923, R^2=0.852) ; croisé : +0.310, diagonale : +0.903 ; critère : |corr(S)|>0.9 et |corr(croisé)|<|corr(S)|
- T5b [MESURE] contacts dans l'écart : corr(C, S_contact)=+0.671 contre hasard +0.915±0.008 ; signe 0.62 (hasard 0.89) ; la somme complète est nécessaire (corr +0.985) ; contact porte C spécifiquement : NON
- T5c [PASS] positions des pics à log p^k (décalage médian 0.03/X, 0.03/X, 0.04/X) ; hauteurs mesurées/prédites médianes 1.000, 1.000, 1.000 (X=300,800,1500) ; zéros tronqués à 5000 (T<=5447) ; critère décalage<0.5/X et |rapport-1|<10 %
- T5d [PASS] pente/prédiction médiane 1.000 sur 60 puissances de premiers ; milieux résolus (35) : |Lambda estimé| max 0.040 ; non résolus (128) : max 5.15 (queue du noyau d'un p^k voisin) (critère : médiane à 5 % et max résolus < ln2/2)
- T6 [PASS] loi par écart dans W_delta (cible propre) : relatif médian N=5000 Cesàro d=0.1: 0.0308, d=0.25: 0.0308 ; mondes hors ligne, poids Lambda(n)(n^d+n^-d)
- T7 [DIAGNOSTIC] K>=G : résidu dans les écarts ajustés <= 9.4e-13 (ajustement exact) ; hors des écarts ajustés : résidu relatif médian 2.07, min 1.09 (échec du transport) ; K<G : résidu médian 0.83 ; hypothétique, pas de vrais zéros
