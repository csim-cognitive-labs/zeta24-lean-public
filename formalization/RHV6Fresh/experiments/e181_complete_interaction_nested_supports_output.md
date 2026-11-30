# E181 — Interaction complète, supports emboîtés, convention des sauts, quatre canaux

Script : `e181_complete_interaction_nested_supports.py` ; durée 1.9 s ; Python 3.12.3, numpy 2.5.3.
Données : 300 zéros publiés d'Odlyzko (β = 1/2, m_n = 1), premiers ≤ 10⁴ (1229), psi au milieu des sauts. Configuration ENTIÈREMENT ON :
ces mesures étudient les compensations et testent une borne candidate ; elles ne démontrent pas la captivité universelle, et la prémisse
réduite y est vide sous l'ancre ON. Aucun maximum ci-dessous n'est un supremum certifié (grilles finies).

## Contrôles

- PASS — D_n = E_n + 2 I_n (16 premiers, 15 membres) : écart max 6.9e-18
- PASS — reproduction E178/E180 : E_1, I_1, D_1 sur 16 premiers : E_1 = 0.13739, I_1 = -0.02605, D_1 = 0.08528
- PASS — c_n = −A_n cos(T_n log x − φ_n) (β = 1/2, A_n = 2/|ρ_n|) : 15 × 16
- PASS — psi au milieu des sauts : R(p) utilise psi(p) − log(p)/2 : convention exacte aux premiers
- PASS — un point de saut de puissance de premier dans le support : psi_0(8) = psi(8) − log(2)/2 : psi_0(8) = 6.386828
- PASS — identités D = E + 2I sur toutes les combinaisons (K ∈ {15,100,300}) × (support ∈ {16,100,300,1229}) : écart < 1e-9
- PASS — I_n = Σ_{n<j≤N} ⟨c_j, c_n⟩ + ⟨r_N, c_n⟩ pour N = 15, 100, 300 (n ≤ 15) : identité de queue finie (interaction_eq_tail_add)
- PASS — I_1 = ⟨r_1, c_1⟩ = Σ_{j=2}^{300} ⟨c_j, c_1⟩ + ⟨r_300, c_1⟩ : I_1 = 0.369613, part finie 0.372766, résidu -0.003153
- PASS — signe : I_n < I_1 ⟺ 2(I_1 − I_n) > 0 renforce l'avantage du premier dans D_1 − D_n = (E_1 − E_n) + 2(I_1 − I_n) : rangs ≤ 15 où l'interaction renforce le premier : [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
- PASS — convention des sauts : E_n ne dépend pas de la convention (les c_n ne lisent pas psi) : E_n = ‖c_n‖² indépendante de R
- PASS — grammaire g = 6M + a sur les événements du support : 1227 événements p ≥ 5
- PASS — fenêtres de 12 : verrou |#AB − #BA| ≤ 1 : 102 blocs
- PASS — fenêtres de 24 : verrou |#AB − #BA| ≤ 1 : 51 blocs
- PASS — fenêtres de 36 : verrou |#AB − #BA| ≤ 1 : 34 blocs
- PASS — somme des quatre canaux = ⟨c_1, c_n⟩ restreint aux premiers ≥ 5 (support 1229) : découpage exact par transition
- PASS — échantillonné : max_i |c_n(p_i)| / A_1 ≤ A_n/A_1 < 1 sur les 1229 premiers ≤ 10^4 (valeurs ON, enveloppe compilée pairAmplitude_onLine_le_of_height) : max échantillonné 0.6726 (rang 2) ; valeur sur une grille finie, pas un supremum

## Observations (non identités)

- PASS — observation : D_n ≤ D_1 sur toutes les combinaisons : rangs avec D_n > D_1 : aucun
- PASS — observation : E_n ≤ E_1 (énergie propre) sur toutes les combinaisons : rangs avec E_n > E_1 : aucun
- PASS — mesure : part de |résidu ⟨r_300, c_n⟩| dans |part finie| + |résidu| (n ≤ 15) ; aucun seuil posé : médiane 0.05, min 0.01, max 0.69 (rang 6) : petit en médiane, pas uniformément ; une matrice tronquée ne représente pas l'interaction complète
- PASS — observation : signe de D_n − D_1 (n = 2..15, K = 15) stable sur les supports emboîtés de 64 à 1229 premiers : signes identiques à ceux du support 1229
- PASS — mesure : convention du saut aux premiers du support (psi(p−), psi(p) − log p/2, psi(p+)) et premier gain maximal, supports 16/100/300/1229 ; aucun seuil posé : 16/left: D_1 = -0.0275, D_n ≤ D_1 NON [2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15], marge min -0.1313 ; 16/mid: D_1 = 0.0853, D_n ≤ D_1 oui, marge min 0.0491 ; 16/right: D_1 = 0.1981, D_n ≤ D_1 oui, marge min 0.0807 ; 100/left: D_1 = 0.6508, D_n ≤ D_1 oui, marge min 0.3831 ; 100/mid: D_1 = 0.8107, D_n ≤ D_1 oui, marge min 0.4453 ; 100/right: D_1 = 0.9707, D_n ≤ D_1 oui, marge min 0.5076 ; 300/left: D_1 = 3.1703, D_n ≤ D_1 oui, marge min 1.8902 ; 300/mid: D_1 = 3.5970, D_n ≤ D_1 oui, marge min 2.4596 ; 300/right: D_1 = 4.0238, D_n ≤ D_1 oui, marge min 3.0290 ; 1229/left: D_1 = 13.3904, D_n ≤ D_1 oui, marge min 9.3652 ; 1229/mid: D_1 = 13.3765, D_n ≤ D_1 oui, marge min 9.1579 ; 1229/right: D_1 = 13.3627, D_n ≤ D_1 oui, marge min 8.9506
- PASS — observation : premier gain maximal sur les supports entiers (points de saut p^k au milieu, points sans saut compris) : entiers 2..53: 24 puissances de premiers, marge min 0.29355 ; entiers 2..541: 121 puissances de premiers, marge min 1.44817 ; entiers 2..1987: 330 puissances de premiers, marge min 15.86135
- PASS — mesure : rangs n ≤ 15 où les quatre canaux de ⟨c_1, c_n⟩ ont le même signe ; aucun seuil posé : 10 rangs sur 14 : les canaux tendent à partager le signe du produit scalaire ; aucune borne quantitative n'en découle

## A. Nombre de membres × taille du support (D_n ≤ D_1 ? ; marge minimale D_1 − D_n sur n ≥ 2 ; nombre de rangs où I_n < I_1)

| K membres | support (premiers) | p_max | D_n ≤ D_1 | rangs E_n > E_1 | rangs I_n < I_1 | min (D_1 − D_n) | max (E_n − E_1) | E_1 | I_1 | D_1 |
|---|---|---|---|---|---|---|---|---|---|---|
| 15 | 16 | 53 | oui | aucun | 2/14 | 0.04915 | -0.07376 | 0.13739 | -0.02605 | 0.08528 |
| 15 | 100 | 541 | oui | aucun | 0/14 | 0.44535 | -0.50089 | 0.97021 | -0.07974 | 0.81072 |
| 15 | 300 | 1987 | oui | aucun | 14/14 | 2.45960 | -1.45856 | 2.85782 | 0.36961 | 3.59704 |
| 15 | 1229 | 9973 | oui | aucun | 14/14 | 9.15794 | -6.49640 | 12.09308 | 0.64173 | 13.37654 |
| 100 | 16 | 53 | oui | aucun | 2/99 | 0.04915 | -0.07376 | 0.13739 | -0.02605 | 0.08528 |
| 100 | 100 | 541 | oui | aucun | 0/99 | 0.44535 | -0.50089 | 0.97021 | -0.07974 | 0.81072 |
| 100 | 300 | 1987 | oui | aucun | 99/99 | 2.45960 | -1.45856 | 2.85782 | 0.36961 | 3.59704 |
| 100 | 1229 | 9973 | oui | aucun | 99/99 | 9.15794 | -6.49640 | 12.09308 | 0.64173 | 13.37654 |
| 300 | 16 | 53 | oui | aucun | 2/299 | 0.04915 | -0.07376 | 0.13739 | -0.02605 | 0.08528 |
| 300 | 100 | 541 | oui | aucun | 0/299 | 0.44535 | -0.50089 | 0.97021 | -0.07974 | 0.81072 |
| 300 | 300 | 1987 | oui | aucun | 299/299 | 2.45960 | -1.45856 | 2.85782 | 0.36961 | 3.59704 |
| 300 | 1229 | 9973 | oui | aucun | 299/299 | 9.15794 | -6.49640 | 12.09308 | 0.64173 | 13.37654 |

Lecture : à K fixé, la marge minimale croît avec la taille du support (les normes sont des sommes sur le support, non normalisées par m) ;
à reste et support fixés, augmenter la troncature ne change ni E_n, ni E_1, ni l'interaction complète I_n = ⟨r_n, c_n⟩ (r_n = R − Σ_{j≤n} c_j ne dépend pas de la troncature) : les gains des rangs communs restent identiques ; la troncature décompose seulement davantage I_n entre queue explicite Σ_{n<j≤N}⟨c_j,c_n⟩ et résidu ⟨r_N,c_n⟩ (correction de l'auteur, relecture 2026-10-08 ; interaction_tail_decomposition_truncation_invariant).

## B. Interaction complète, K = 300, support 300 premiers (n ≤ 15) : E_n − E_1, 2(I_1 − I_n), D_n − D_1 ; part finie et résidu pour N = 15, 100, 300

| n | T_n | E_n − E_1 | 2(I_1 − I_n) | D_n − D_1 | I_n | fin N=15 | rés N=15 | fin N=100 | rés N=100 | fin N=300 | rés N=300 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 14.135 | +0.00000 | +0.00000 | +0.00000 | +0.36961 | +0.32146 | +0.04816 | +0.34113 | +0.02848 | +0.37277 | -0.00315 |
| 2 | 21.022 | -1.45856 | +1.00104 | -2.45960 | -0.13091 | -0.11070 | -0.02021 | -0.14888 | +0.01797 | -0.12209 | -0.00881 |
| 3 | 25.011 | -1.89152 | +0.87966 | -2.77118 | -0.07022 | -0.07210 | +0.00188 | -0.05949 | -0.01073 | -0.06722 | -0.00300 |
| 4 | 30.425 | -2.17488 | +0.82674 | -3.00162 | -0.04376 | -0.01212 | -0.03164 | -0.03285 | -0.01090 | -0.03761 | -0.00615 |
| 5 | 32.935 | -2.30448 | +1.02714 | -3.33161 | -0.14396 | -0.10382 | -0.04013 | -0.16531 | +0.02135 | -0.14157 | -0.00238 |
| 6 | 37.586 | -2.44734 | +0.74226 | -3.18960 | -0.00152 | +0.02057 | -0.02209 | +0.00315 | -0.00467 | -0.00046 | -0.00106 |
| 7 | 40.919 | -2.49522 | +0.97080 | -3.46602 | -0.11579 | -0.08997 | -0.02581 | -0.11754 | +0.00176 | -0.11683 | +0.00105 |
| 8 | 43.327 | -2.54107 | +0.96001 | -3.50108 | -0.11039 | -0.12100 | +0.01061 | -0.11539 | +0.00500 | -0.10886 | -0.00153 |
| 9 | 48.005 | -2.58785 | +0.53460 | -3.12244 | +0.10232 | +0.12481 | -0.02250 | +0.09995 | +0.00236 | +0.09520 | +0.00711 |
| 10 | 49.774 | -2.61634 | +0.83081 | -3.44715 | -0.04579 | -0.02710 | -0.01869 | -0.05650 | +0.01070 | -0.05007 | +0.00427 |
| 11 | 52.970 | -2.65421 | +0.72386 | -3.37807 | +0.00768 | -0.00835 | +0.01603 | +0.03289 | -0.02521 | +0.00750 | +0.00018 |
| 12 | 56.446 | -2.66650 | +0.70403 | -3.37053 | +0.01760 | +0.00947 | +0.00812 | +0.02577 | -0.00818 | +0.01809 | -0.00049 |
| 13 | 59.347 | -2.67800 | +0.87446 | -3.55245 | -0.06761 | -0.06420 | -0.00341 | -0.05024 | -0.01738 | -0.07175 | +0.00413 |
| 14 | 60.832 | -2.69792 | +0.73683 | -3.43474 | +0.00120 | +0.02598 | -0.02478 | +0.00301 | -0.00181 | +0.00433 | -0.00313 |
| 15 | 65.113 | -2.71811 | +0.70375 | -3.42186 | +0.01774 | +0.00000 | +0.01774 | +0.01900 | -0.00126 | +0.01528 | +0.00246 |

Signe : 2(I_1 − I_n) > 0 (I_n < I_1) RENFORCE l'avantage du premier dans D_1 − D_n = (E_1 − E_n) + 2(I_1 − I_n) ; 2(I_1 − I_n) < 0 l'entame.
Rangs ≤ 15 où l'interaction renforce le premier : [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]. Le résidu ⟨r_N, c_n⟩ reste du même ordre que la part finie même à N = 300
(part médiane de |résidu| : 0.05) : une matrice tronquée d'interactions ne représente pas l'interaction complète.

## C. Supports emboîtés, K = 15 : D_n − D_1 (n = 2..15)

| support | p_max | D_1 | n=2 | n=3 | n=4 | n=5 | n=6 | n=7 | n=8 | n=9 | n=10 | n=11 | n=12 | n=13 | n=14 | n=15 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 16 | 53 | 0.0853 | -0.0817 | -0.0866 | -0.1014 | -0.0491 | -0.0809 | -0.0741 | -0.0873 | -0.0740 | -0.0836 | -0.0912 | -0.0984 | -0.0875 | -0.0774 | -0.0836 |
| 32 | 131 | 0.2959 | -0.1528 | -0.2354 | -0.2668 | -0.2522 | -0.2744 | -0.2667 | -0.2769 | -0.2989 | -0.2973 | -0.3144 | -0.2756 | -0.2843 | -0.2979 | -0.3050 |
| 64 | 311 | 0.6849 | -0.5368 | -0.5414 | -0.6245 | -0.5303 | -0.5370 | -0.5364 | -0.6411 | -0.7230 | -0.6756 | -0.6269 | -0.6731 | -0.6387 | -0.6859 | -0.6855 |
| 128 | 719 | 1.6087 | -0.9490 | -1.2557 | -1.5158 | -1.4814 | -1.4842 | -1.4690 | -1.5579 | -1.5425 | -1.5395 | -1.6035 | -1.5091 | -1.5990 | -1.5729 | -1.5489 |
| 256 | 1619 | 2.6509 | -1.9077 | -1.7903 | -2.1401 | -2.3021 | -2.2718 | -2.4416 | -2.5329 | -2.2784 | -2.5735 | -2.3958 | -2.3492 | -2.6910 | -2.4292 | -2.4096 |
| 512 | 3671 | 5.7785 | -2.6102 | -3.8545 | -4.1911 | -4.8804 | -4.9508 | -4.7705 | -5.0986 | -5.1494 | -5.3715 | -5.4778 | -5.6658 | -5.3739 | -5.4593 | -5.7576 |
| 1229 | 9973 | 13.3765 | -9.1579 | -9.9540 | -12.1931 | -12.2435 | -11.9335 | -12.3748 | -12.2423 | -13.0068 | -12.9078 | -12.1643 | -12.1173 | -11.8376 | -12.5025 | -13.0114 |

Par point du support (D_1/m, min marge/m) : 16: 0.00533, 0.00307 ; 32: 0.00925, 0.00478 ; 64: 0.01070, 0.00829 ; 128: 0.01257, 0.00741 ; 256: 0.01036, 0.00699 ; 512: 0.01129, 0.00510 ; 1229: 0.01088, 0.00745.

## D. Points de saut et convention

Supports entiers (points sans saut, puissances de premiers au milieu du saut) :

- entiers 2..53 : m = 52, 24 puissances de premiers ; D_n ≤ D_1 : oui ; marge min 0.29355 ; E_1 = 0.50522, D_1 = 0.44089
- entiers 2..541 : m = 540, 121 puissances de premiers ; D_n ≤ D_1 : oui ; marge min 1.44817 ; E_1 = 5.21144, D_1 = 3.91721
- entiers 2..1987 : m = 1986, 330 puissances de premiers ; D_n ≤ D_1 : oui ; marge min 15.86135 ; E_1 = 19.18447, D_1 = 23.46096

Trois conventions du saut aux premiers du support (psi(p−), psi(p) − log p/2, psi(p+)) ; E_n inchangée (les c_n ne lisent pas psi) ; K = 15 :

| support | convention | D_1 | I_1 | D_n ≤ D_1 | marge min D_1 − D_n |
|---|---|---|---|---|---|
| 16 | left | -0.02751 | -0.08245 | NON, rangs [2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15] | -0.13134 |
| 16 | mid | 0.08528 | -0.02605 | oui | 0.04915 |
| 16 | right | 0.19806 | 0.03034 | oui | 0.08069 |
| 100 | left | 0.65076 | -0.15973 | oui | 0.38311 |
| 100 | mid | 0.81072 | -0.07974 | oui | 0.44535 |
| 100 | right | 0.97069 | 0.00024 | oui | 0.50759 |
| 300 | left | 3.17033 | 0.15626 | oui | 1.89017 |
| 300 | mid | 3.59704 | 0.36961 | oui | 2.45960 |
| 300 | right | 4.02375 | 0.58297 | oui | 3.02904 |
| 1229 | left | 13.39038 | 0.64865 | oui | 9.36525 |
| 1229 | mid | 13.37654 | 0.64173 | oui | 9.15794 |
| 1229 | right | 13.36270 | 0.63481 | oui | 8.95063 |

Combinaisons où D_n ≤ D_1 est renversé : [(16, 'left', [2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15])]. La convention du milieu des sauts est celle de la définition compilée
(chebyshevMidpoint) ; la limite à gauche sur le petit support renverse l'observation : la mesure sur support fixé lit la convention du saut, elle n'est pas
une propriété du spectre seul. Observation, aucune dérivation.

## E. Quatre canaux : ⟨c_1, c_n⟩ découpé par la transition de l'événement partant de chaque premier du support (1227 événements p ≥ 5, p ≤ 10⁴)

| n | AA | BB | AB | BA | total p ≥ 5 |
|---|---|---|---|---|---|
| 2 | +0.17502 | +0.12413 | +0.21259 | +0.27500 | +0.78674 |
| 3 | -0.06711 | +0.05481 | -0.10345 | -0.09470 | -0.21045 |
| 4 | -0.02974 | -0.08219 | -0.12193 | -0.11551 | -0.34938 |
| 5 | -0.02633 | -0.02253 | -0.01314 | -0.02734 | -0.08935 |
| 6 | +0.04301 | +0.06996 | +0.03023 | +0.00376 | +0.14696 |
| 7 | +0.08625 | +0.02584 | +0.06454 | +0.06258 | +0.23921 |
| 8 | -0.10127 | -0.08312 | -0.01894 | -0.00067 | -0.20400 |
| 9 | -0.01708 | -0.06834 | -0.01606 | -0.00962 | -0.11110 |
| 10 | +0.03758 | +0.00338 | +0.04054 | +0.03010 | +0.11159 |
| 11 | +0.00431 | -0.00984 | +0.00516 | +0.01777 | +0.01740 |
| 12 | -0.02323 | +0.02635 | -0.00583 | +0.00529 | +0.00258 |
| 13 | +0.00664 | +0.05245 | +0.03786 | +0.02239 | +0.11935 |
| 14 | +0.02023 | +0.03520 | +0.02018 | +0.00528 | +0.08089 |
| 15 | +0.02629 | -0.03095 | +0.00444 | +0.01104 | +0.01082 |

Fenêtres : W = 12 : 102 blocs, W = 24 : 51 blocs, W = 36 : 34 blocs ; détail par bloc dans `data/e181_channels_windows.csv`.
Le découpage est exact (somme des canaux = produit scalaire) ; il n'apporte aucune borne quantitative sur les sommes oscillantes : le signe et la taille
de chaque canal varient avec n sans loi lue ici.

## F. Maxima échantillonnés

max_i |c_n(p_i)|/A_1 sur les 1229 premiers ≤ 10⁴, n = 2..15 : 0.6726 au rang 2 ; borné par A_n/A_1 = |ρ_1|/|ρ_n| (ON) ; valeur de grille, pas un supremum.

Figure : `e181_complete_interaction_nested_supports.png`.

## Portée

Observations sur des zéros publiés ON. Aucun théorème ni prémisse modifiés. Non dérivé : borne quantitative des sommes oscillantes, borne du résidu
autre que Cauchy–Schwarz (interaction_abs_le_tail_add_residual), transport du support fixé vers tout l'horizon, captivité universelle.
