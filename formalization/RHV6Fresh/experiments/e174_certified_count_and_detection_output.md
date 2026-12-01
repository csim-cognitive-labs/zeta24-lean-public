# E174 -- comptage certifie, marge d'insertion, marge de detection

## 0. Sources et versions

- python 3.12.3 ; python-flint 0.9.0 (FLINT/Arb) ; mpmath 1.4.1 ; numpy 2.5.3
- hauteurs : `data/odlyzko_zeros1_first300.txt` sha256 894a5320d2e8aa50... ; `data/odlyzko_zeros1_first5000.txt` sha256 4a01cca95a4a55b8...
  (table zeros1 d'A. Odlyzko, 9 decimales ; elles ne servent ici QUE de points d'echantillonnage : la certification ne depend pas de leur exactitude)
- [PASS] les 300 premieres lignes des deux fichiers coincident

## 1. Comptage certifie (Arb, intervalles, methode de Turing ; independant de RH)

### N = 300 : coupure T_cut = (gamma_300 + gamma_301)/2 = 543.085663611

- [PASS] N=300 : signe de Z certifie (boule excluant 0) aux 301 points separateurs -- rayon max des boules 7.9e-35
- [PASS] N=300 : signes strictement alternes entre points consecutifs -- 300 changements de signe certifies sur ]10, T_cut[ => au moins 300 zeros DISTINCTS d'ordre impair sur la ligne
- [PASS] N=300 : comptage total certifie N(T_cut) (multiplicite, bande 0<Re<1) exact -- arb.zeta_nzeros(T_cut) = 300.00000000000000000000000000000000000
- [PASS] N=300 : comptage total = changements de signe = 300 -- donc sous T_cut : 300 zeros, tous simples, tous sur la ligne ; aucun zero hors ligne, aucun zero multiple, aucun zero omis
- [PASS] N=300 : Z(T_cut) != 0 certifie (frontiere superieure hors ordonnee sur la ligne)

### N = 5000 : coupure T_cut = (gamma_5000 + gamma_5001)/2 = 5448.385205794

- [PASS] N=5000 : signe de Z certifie (boule excluant 0) aux 5001 points separateurs -- rayon max des boules 1.8e-33
- [PASS] N=5000 : signes strictement alternes entre points consecutifs -- 5000 changements de signe certifies sur ]10, T_cut[ => au moins 5000 zeros DISTINCTS d'ordre impair sur la ligne
- [PASS] N=5000 : comptage total certifie N(T_cut) (multiplicite, bande 0<Re<1) exact -- arb.zeta_nzeros(T_cut) = 5000.0000000000000000000000000000000000
- [PASS] N=5000 : comptage total = changements de signe = 5000 -- donc sous T_cut : 5000 zeros, tous simples, tous sur la ligne ; aucun zero hors ligne, aucun zero multiple, aucun zero omis
- [PASS] N=5000 : Z(T_cut) != 0 certifie (frontiere superieure hors ordonnee sur la ligne)

Frontiere inferieure : aucun zero dans 0 < Im s <= 10 (compte par zeta_nzeros(10) = 0). Zeros reels de la bande : aucun (classique) ; ils ne sont de toute facon pas comptes (Im > 0).
Temps de la certification : 2.5 s.

- [PASS] hauteurs d'Odlyzko contre zeros isoles par Arb (acb.zeta_zeros, 5000) -- ecart max 2.9e-09 (precision annoncee de la table zeros1 : 3e-9) ; rayon max des boules Arb 2.4e-35 ; partie reelle exactement 1/2 : True
(Temps : 37.7 s.)

Portee : resultat FINI. Il dit : sous T_cut, la liste est exhaustive et certifiee. Il ne dit rien au-dela de T_cut.
Ce n'est pas une preuve compilee en Lean (calcul d'intervalles Arb, methode de Turing avec la borne de l'integrale de S(t) codee dans Arb).

## 2. Question A : le comptage autorise-t-il un zero supplementaire ?

Effet de chaque operation sur les deux comptages certifies, pour une configuration SOUS T_cut (conjugues non comptes, Im > 0) :

| operation | comptage total (multiplicite) | changements de signe de Z (zeros d'ordre impair sur la ligne) | compatible avec total = changements = N ? |
|---|---|---|---|
| ajout d'une paire miroir (1/2 - d + iT, 1/2 + d + iT) | N + 2 | N | non : total != N |
| remplacement d'un zero ON par une paire | N + 1 | N - 1 | non |
| deplacement conservant le total : deux zeros ON fusionnes en une paire | N | N - 2 | non : changements != N |
| un zero ON rendu double (multiplicite 2) en retirant un voisin | N | N - 2 | non |

Verdict A : sous T_cut = 543.085664 (N = 300) et T_cut = 5448.385206 (N = 5000), AUCUNE de ces operations n'est permise par le comptage.
Au-dela de T_cut : le comptage calcule ici ne dit rien. Une configuration perturbee n'est d'ailleurs pas automatiquement le spectre
d'une fonction verifiant les memes identites (produit d'Euler, equation fonctionnelle) ; le comptage l'exclut sans avoir a le savoir.

## 3. Question B : le reste exact detecte-t-il une perturbation, et avec quelle erreur ?

Objet : reste LISSE A(x) (definition en tete). Formule explicite de cet objet : A(x) = -sum_rho m x^rho/(rho(rho+1)), absolument convergente ;
les termes triviaux (-sum x^{-2k}/(2k(2k-1))), la constante -log 2pi et (zeta'/zeta)(-1)/x sont dans le fond ; A est continu (pas de demi-saut).
Reconstruction de reference R_N : les N premiers zeros (certifies simples et en ligne, section 1), conjugues inclus, m = 1.

Erreur CERTIFIEE de la reconstruction : A(x) - R_N(x) = contribution des zeros au-dessus de T_cut, dont rien n'est certifie sauf 0 < beta < 1 ;
donc |A - R_N| <= x * eps_N, eps_N = sum_{gamma > T_cut} 2m/|rho(rho+1)| (majorant inconditionnel, sommation partielle + Rosser 1941).
Une borne en sqrt(x) de cette queue supposerait ses zeros en ligne : c'est la question elle-meme, elle n'est pas utilisee comme certificat.

- N = 300 : eps_N <= 3.2219e-03 (inconditionnel) ; a titre de comparaison, le meme majorant SI la queue etait en ligne serait eps_N * sqrt(x)/x.
- N = 5000 : eps_N <= 4.5393e-04 (inconditionnel) ; a titre de comparaison, le meme majorant SI la queue etait en ligne serait eps_N * sqrt(x)/x.

Grille : 4000 points en log x sur [log 2, log 1e7].

| N | max |A - R_N|/sqrt x (observe) | max |A - R_N|/(x eps_N) (doit etre <= 1) | min de x eps_N / sqrt x sur la grille |
|---|---|---|---|
| 300 | 3.725e-04 | 6.211e-02 | 4.556e-03 |
- [PASS] coherence : |A - R_300| sous le majorant certifie x eps_300 sur toute la grille
| 5000 | 2.867e-05 | 4.466e-02 | 6.420e-04 |
- [PASS] coherence : |A - R_5000| sous le majorant certifie x eps_5000 sur toute la grille

### 3a. Limite de detection, par operation, hauteur, ecart d, horizon (N = 5000, troncature et grille precisees)

Detection CERTIFIEE de la perturbation Q a l'horizon X : il existe x <= X avec |A - R_N - Q| > x eps_N (sinon une queue admissible l'absorbe).
Detection NUMERIQUE (non certifiee) : max |Q| / max |A - R_N| > 1 sur [2, X] (comparaison a un residu OBSERVE).

| operation | indice n | hauteur | d | X | max|Q|/sqrt x | rapport num. max|Q|/max|A-R_N| | detection certifiee ? | max |A-R_N-Q|/(x eps_N) |
|---|---|---|---|---|---|---|---|---|
| add | 1 | 17.578 | 0.1 | 1e4 | 1.86e-02 | 2.93e+03 | OUI | 2.00e+01 |
| add | 1 | 17.578 | 0.1 | 1e7 | 3.34e-02 | 4.61e+03 | OUI | 2.00e+01 |
| add | 10 | 51.372 | 0.02 | 1e4 | 1.54e-03 | 250 | OUI | 2.31e+00 |
| add | 10 | 51.372 | 0.02 | 1e7 | 1.59e-03 | 220 | OUI | 2.31e+00 |
| add | 10 | 51.372 | 0.1 | 1e4 | 2.20e-03 | 356 | OUI | 2.32e+00 |
| add | 10 | 51.372 | 0.1 | 1e7 | 3.93e-03 | 543 | OUI | 2.32e+00 |
| add | 10 | 51.372 | 0.3 | 1e4 | 1.19e-02 | 1.93e+03 | OUI | 2.36e+00 |
| add | 10 | 51.372 | 0.3 | 1e7 | 9.42e-02 | 1.3e+04 | OUI | 2.36e+00 |
| add | 100 | 237.147 | 0.1 | 1e4 | 1.03e-04 | 16.7 | non | 1.08e-01 |
| add | 100 | 237.147 | 0.1 | 1e7 | 1.84e-04 | 25.4 | non | 1.08e-01 |
| add | 1000 | 1419.920 | 0.1 | 1e4 | 2.87e-06 | 0.459 | non | 4.27e-02 |
| add | 1000 | 1419.920 | 0.1 | 1e7 | 5.16e-06 | 0.723 | non | 4.27e-02 |
| add | 4999 | 5447.314 | 0.02 | 1e4 | 1.37e-07 | 0.0222 | non | 4.49e-02 |
| add | 4999 | 5447.314 | 0.02 | 1e7 | 1.42e-07 | 0.0199 | non | 4.49e-02 |
| add | 4999 | 5447.314 | 0.1 | 1e4 | 1.95e-07 | 0.0316 | non | 4.49e-02 |
| add | 4999 | 5447.314 | 0.1 | 1e7 | 3.50e-07 | 0.0491 | non | 4.49e-02 |
| add | 4999 | 5447.314 | 0.3 | 1e4 | 1.06e-06 | 0.171 | non | 4.49e-02 |
| add | 4999 | 5447.314 | 0.3 | 1e7 | 8.46e-06 | 1.19 | non | 4.49e-02 |
| rep | 1 | 14.135 | 0.1 | 1e4 | 1.88e-02 | 2.94e+03 | OUI | 1.42e+01 |
| rep | 1 | 14.135 | 0.1 | 1e7 | 4.12e-02 | 5.45e+03 | OUI | 1.42e+01 |
| rep | 10 | 49.774 | 0.02 | 1e4 | 8.33e-04 | 135 | OUI | 1.24e+00 |
| rep | 10 | 49.774 | 0.02 | 1e7 | 8.90e-04 | 124 | OUI | 1.24e+00 |
| rep | 10 | 49.774 | 0.1 | 1e4 | 1.53e-03 | 249 | OUI | 1.24e+00 |
| rep | 10 | 49.774 | 0.1 | 1e7 | 3.39e-03 | 470 | OUI | 1.24e+00 |
| rep | 10 | 49.774 | 0.3 | 1e4 | 1.18e-02 | 1.95e+03 | OUI | 1.29e+00 |
| rep | 10 | 49.774 | 0.3 | 1e7 | 9.99e-02 | 1.39e+04 | OUI | 1.29e+00 |
| rep | 100 | 236.524 | 0.1 | 1e4 | 6.76e-05 | 11 | non | 9.11e-02 |
| rep | 100 | 236.524 | 0.1 | 1e7 | 1.50e-04 | 20.7 | non | 9.11e-02 |
| rep | 1000 | 1419.422 | 0.1 | 1e4 | 1.89e-06 | 0.306 | non | 4.33e-02 |
| rep | 1000 | 1419.422 | 0.1 | 1e7 | 4.16e-06 | 0.575 | non | 4.33e-02 |
| rep | 4999 | 5446.765 | 0.02 | 1e4 | 6.94e-08 | 0.0115 | non | 4.47e-02 |
| rep | 4999 | 5446.765 | 0.02 | 1e7 | 7.43e-08 | 0.0102 | non | 4.47e-02 |
| rep | 4999 | 5446.765 | 0.1 | 1e4 | 1.28e-07 | 0.0212 | non | 4.47e-02 |
| rep | 4999 | 5446.765 | 0.1 | 1e7 | 2.82e-07 | 0.0389 | non | 4.47e-02 |
| rep | 4999 | 5446.765 | 0.3 | 1e4 | 1.00e-06 | 0.165 | non | 4.47e-02 |
| rep | 4999 | 5446.765 | 0.3 | 1e7 | 8.30e-06 | 1.14 | non | 4.47e-02 |
| mov | 1 | 17.578 | 0.1 | 1e4 | 3.19e-02 | 3.26e+03 | OUI | 3.86e+01 |
| mov | 1 | 17.578 | 0.1 | 1e7 | 4.62e-02 | 5.01e+03 | OUI | 3.86e+01 |
| mov | 10 | 51.372 | 0.02 | 1e4 | 3.04e-03 | 373 | OUI | 2.75e+00 |
| mov | 10 | 51.372 | 0.02 | 1e7 | 3.08e-03 | 147 | OUI | 2.75e+00 |
| mov | 10 | 51.372 | 0.1 | 1e4 | 3.31e-03 | 479 | OUI | 2.77e+00 |
| mov | 10 | 51.372 | 0.1 | 1e7 | 4.72e-03 | 366 | OUI | 2.77e+00 |
| mov | 10 | 51.372 | 0.3 | 1e4 | 1.27e-02 | 2.06e+03 | OUI | 2.93e+00 |
| mov | 10 | 51.372 | 0.3 | 1e7 | 9.30e-02 | 1.28e+04 | OUI | 2.93e+00 |
| mov | 100 | 237.147 | 0.1 | 1e4 | 1.52e-04 | 7.03 | non | 4.99e-02 |
| mov | 100 | 237.147 | 0.1 | 1e7 | 2.45e-04 | 33.4 | non | 4.99e-02 |
| mov | 1000 | 1419.920 | 0.1 | 1e4 | 4.40e-06 | 0.512 | non | 4.45e-02 |
| mov | 1000 | 1419.920 | 0.1 | 1e7 | 5.46e-06 | 0.766 | non | 4.45e-02 |
| mov | 4999 | 5447.314 | 0.02 | 1e4 | 2.70e-07 | 0.0167 | non | 4.47e-02 |
| mov | 4999 | 5447.314 | 0.02 | 1e7 | 2.70e-07 | 0.0356 | non | 4.47e-02 |
| mov | 4999 | 5447.314 | 0.1 | 1e4 | 2.93e-07 | 0.0249 | non | 4.47e-02 |
| mov | 4999 | 5447.314 | 0.1 | 1e7 | 4.62e-07 | 0.0648 | non | 4.47e-02 |
| mov | 4999 | 5447.314 | 0.3 | 1e4 | 1.02e-06 | 0.164 | non | 4.47e-02 |
| mov | 4999 | 5447.314 | 0.3 | 1e7 | 8.57e-06 | 1.2 | non | 4.47e-02 |

Lecture : la detection garantie a lieu aux PETITES abscisses (le majorant x eps_N y est le plus petit) et pour les paires BASSES ;
elle ne grandit pas avec l'horizon (colonne de droite constante en X).

Perturbations AU-DELA de la coupure T_cut (paire ajoutee a T_cut + 1, T_cut + 100, T_cut + 1e4) :

| hauteur | d | max |A-R_N-Q|/(x eps_N) (X = 1e7) | detection garantie ? |
|---|---|---|---|
| 5449.4 | 0.1 | 4.477e-02 | non |
| 5449.4 | 0.3 | 4.477e-02 | non |
| 5449.4 | 0.45 | 4.477e-02 | non |
| 5548.4 | 0.1 | 4.483e-02 | non |
| 5548.4 | 0.3 | 4.484e-02 | non |
| 5548.4 | 0.45 | 4.484e-02 | non |
| 15448.4 | 0.1 | 4.466e-02 | non |
| 15448.4 | 0.3 | 4.466e-02 | non |
| 15448.4 | 0.45 | 4.466e-02 | non |
- [PASS] aucune perturbation AU-DELA de T_cut n'est detectee avec garantie (x <= 1e7) -- la queue admissible (beta < 1 seulement) absorbe toute paire au-dessus de la coupure

### 3c. Seuil de hauteur de la detection garantie (perturbation la plus haute detectee), selon N

| N (coupure) | operation | d = 0 | d = 0,1 | d = 0,3 |
|---|---|---|---|---|
| 300 | add | n <= 3 (T ~ 25.0) | n <= 3 (T ~ 25.0) | n <= 3 (T ~ 25.0) |
| 300 | rep | n <= 1 (T ~ 14.1) | n <= 1 (T ~ 14.1) | n <= 2 (T ~ 21.0) |
| 300 | mov | n <= 5 (T ~ 32.9) | n <= 5 (T ~ 32.9) | n <= 5 (T ~ 32.9) |
| 5000 | add | n <= 19 (T ~ 75.7) | n <= 19 (T ~ 75.7) | n <= 20 (T ~ 77.1) |
| 5000 | rep | n <= 11 (T ~ 53.0) | n <= 11 (T ~ 53.0) | n <= 12 (T ~ 56.4) |
| 5000 | mov | n <= 21 (T ~ 79.3) | n <= 21 (T ~ 79.3) | n <= 25 (T ~ 88.8) |

(d = 0 : remplacement = zero rendu double ; ajout = zero double ajoute ; deplacement = deux zeros fusionnes en un zero double.)
Portee : ces detections portent sur des hauteurs DEJA exclues par le comptage de la section 1 ; elles en sont une seconde lecture,
independante, par les premiers (poids exacts). Garantie = majorant inconditionnel de la queue (Rosser 1941) ; arithmetique flottante
64 bits controlee par mpmath (3b), pas en intervalles.

Limite de detection NUMERIQUE (rapport > 1, non certifiee) : plus petit d detecte, par operation et hauteur (X = 1e7) :

| operation | n=1 | n=10 | n=100 | n=1000 | n=4999 |
|---|---|---|---|---|---|
| add | 0.02 | 0.02 | 0.02 | 0.3 | 0.3 |
| rep | 0.02 | 0.02 | 0.02 | 0.3 | 0.3 |
| mov | 0.02 | 0.02 | 0.02 | 0.3 | 0.3 |

Erreur de ces rapports : ce sont des rapports a un RESIDU OBSERVE (troncature a N = 5000, queue non certifiee) ; leur variation avec N,
la grille et la precision est mesuree en 3b. Les rapports 45 / 3 / 0,2 de E173 S6 sont de ce type : numeriques, non certifies.

### 3b. Sensibilite : troncature, resolution, precision

| quantite | valeur |
|---|---|
| max |A - R_300|/sqrt x | 3.725e-04 |
| max |A - R_1000|/sqrt x | 1.159e-04 |
| max |A - R_5000|/sqrt x | 2.867e-05 |
| max |A - R_5000|/sqrt x, 500 points | 2.867e-05 |
| max |A - R_5000|/sqrt x, 1000 points | 2.867e-05 |
| max |A - R_5000|/sqrt x, 2000 points | 2.867e-05 |
| max |A - R_5000|/sqrt x, 4000 points | 2.867e-05 |
- [PASS] precision flottante de R_300 contre mpmath 30 chiffres (8 abscisses) -- ecart max 2.1e-13

Rapport numerique (remplacement, n = 10, d = 0,1, X = 1e7) selon N = 300, 1000, 5000 : 25 ; 81.8 ; 470
(le rapport depend de la troncature : il n'a pas de valeur de certificat).

## 4. Paire miroir, termes LISSES : terme croise

Pour rho = beta + iT et son miroir 1 - conj(rho) : x^rho/(rho(rho+1)) * conj(x^{1-conj rho}/((1-conj rho)(2-conj rho))) = x / (w (w + 2)), w = rho(1 - rho).
Re(1/(w(w+2))) a le signe de a(a+2) - b^2, a = beta(1-beta) + T^2, b = T(1-2beta) : positif des que 0 <= beta <= 1, T != 0.
- [PASS] identite du terme croise lisse (2000 tirages) -- ecart relatif max 8.3e-16 ; min Re/|.| = 9.804e-01 > 0
Consequence (compilee, Terminal/MirrorPairExactSum.lean) : pour la paire isolee, le module au carre de la somme lissee depasse la somme des carres ;
aucune compensation INTERNE a la paire, en termes lisses comme en termes bruts. Rien sur la somme avec les autres zeros.

## 5. Bilan des controles

17/17 PASS ; duree 43 s.
