# E174b -- queue majoree analytiquement, detection en intervalles, examen complet des indices

python-flint 0.9.0 ; mpmath 1.4.1 ; numpy 2.5.3. E174 et sa sortie sont conserves sans modification.

## 0. Comptage certifie (rappel de E174 section 1, recalcule ici)

- [PASS] N = 300 : N(T_cut) = 300 (multiplicite, bande critique), T_cut = 543.085664
- [PASS] N = 5000 : N(T_cut) = 5000 (multiplicite, bande critique), T_cut = 5448.385206
- [PASS] les 5000 boules ont partie reelle exactement 1/2 (zeros isoles sur la ligne par changement de signe)

Deux proprietes distinctes, toutes deux certifiees sous T_cut (et seulement la) :
- SIMPLICITE (multiplicite) : chaque zero compte une fois ; un zero double en ligne la viole sans creer de second point.
- UNICITE DU POINT DANS LA FIBRE : a chaque hauteur, au plus un zero de la bande ; une paire hors ligne la viole avec deux zeros simples.
Le certificat donne les deux car N changements de signe en N hauteurs distinctes (N points d'ordre impair sur la ligne) et un
comptage total N avec multiplicite ne laissent ni multiplicite > 1 ni point supplementaire. Ce sont deux conclusions, pas une.

## 1. Majorant analytique de la queue (remplace la quadrature x 1.000001 de E174)

| N | T_cut | eps_N analytique (boule Arb) | majorant flottant retenu (borne sup de la boule) | quadrature E174 sans le facteur | ecart relatif |
|---|---|---|---|---|---|
| 300 | 543.0857 | [0.003221902536047308150572008112944893656 +/- 4.90e-40] | 3.2219025360e-03 | 3.2218860544e-03 | 5.12e-06 |
- [PASS] N = 300 : majorant analytique >= quadrature (la seule difference est la majoration de log log t)
| 5000 | 5448.3852 | [0.0004539278199265304154508674664555328570 +/- 5.03e-41] | 4.5392781993e-04 | 4.5392772916e-04 | 2.00e-07 |
- [PASS] N = 5000 : majorant analytique >= quadrature (la seule difference est la majoration de log log t)

Seul ingredient non demontre ici : le theoreme 19 de Rosser (1941), cite (litterature, ni Lean ni Arb).

- [PASS] (zeta'/zeta)(-1) : boule Arb contient la valeur flottante -- [1.985053724405411150567035922913367713 +/- 3.08e-37]
## 2. Coherence certifiee de la reconstruction en quelques abscisses (Arb sur toutes les quantites)

| N | x | A(x) (Arb) | A - R_N (Arb) | x eps_N | |A - R_N| < x eps_N certifie ? |
|---|---|---|---|---|---|
| 300 | 2.5 | [0.014767891 +/- 2.65e-10] | [-1.11636e-5 +/- 3.02e-11] | 8.0548e-03 | oui |
| 300 | 10.5 | [-0.0080450412 +/- 7.33e-12] | [1.20394e-5 +/- 2.41e-11] | 3.3830e-02 | oui |
| 300 | 100.5 | [-0.15310349 +/- 3.01e-9] | [0.000846851 +/- 3.14e-10] | 3.2380e-01 | oui |
| 300 | 1000.5 | [-0.30620657 +/- 2.35e-9] | [-0.000187489 +/- 1.46e-10] | 3.2235e+00 | oui |
| 5000 | 2.5 | [0.014767891 +/- 2.65e-10] | [5.34530e-8 +/- 1.05e-14] | 1.1348e-03 | oui |
| 5000 | 10.5 | [-0.0080450412 +/- 7.33e-12] | [4.62110e-7 +/- 2.94e-13] | 4.7662e-03 | oui |
| 5000 | 100.5 | [-0.15310349 +/- 3.01e-9] | [1.08467e-5 +/- 1.85e-11] | 4.5620e-02 | oui |
| 5000 | 1000.5 | [-0.30620657 +/- 2.35e-9] | [8.60497e-6 +/- 4.13e-12] | 4.5415e-01 | oui |
- [PASS] |A - R_N| < x eps_N certifie aux 8 abscisses (controle du majorant, pas une detection)

## 3. Detection d'une perturbation sous la coupure : examen complet, puis certification en intervalles

Criblage FLOTTANT sur la grille (4000 points en log x, 2 <= x < 1e7) pour TOUS les indices 1 <= n <= N - 1 ;
pour chaque indice crible positif, temoin x* = argmax_grille |A - R_N - Q|/(x eps_N), puis recertification en Arb de
|A(x*) - R_N(x*) - Q(x*)| > x* eps_N (boule entiere au-dessus). Seule la recertification Arb vaut detection garantie.
Un indice non crible positif = TEST NON CONCLUANT sur cette grille (pas « compensation possible » ; entre les points de la
grille et au-dela de 1e7, rien n'est examine).

| N | operation | d | indices cribles positifs (flottant) | certifies en Arb | ensemble = segment initial 1..k ? | plus haut indice certifie (hauteur) |
|---|---|---|---|---|---|---|
| 300 | add | 0.0 | 1-3 (3) | 1-3 (3) | oui | 3 (T ~ 25.0) |
| 300 | add | 0.1 | 1-3 (3) | 1-3 (3) | oui | 3 (T ~ 25.0) |
| 300 | add | 0.3 | 1-3 (3) | 1-3 (3) | oui | 3 (T ~ 25.0) |
| 300 | rep | 0.0 | 1 (1) | 1 (1) | oui | 1 (T ~ 14.1) |
| 300 | rep | 0.1 | 1 (1) | 1 (1) | oui | 1 (T ~ 14.1) |
| 300 | rep | 0.3 | 1-2 (2) | 1-2 (2) | oui | 2 (T ~ 21.0) |
| 300 | mov | 0.0 | 1-3, 5 (4) | 1-3, 5 (4) | non | 5 (T ~ 32.9) |
| 300 | mov | 0.1 | 1-3, 5 (4) | 1-3, 5 (4) | non | 5 (T ~ 32.9) |
| 300 | mov | 0.3 | 1-3, 5 (4) | 1-3, 5 (4) | non | 5 (T ~ 32.9) |
| 5000 | add | 0.0 | 1-19 (19) | 1-19 (19) | oui | 19 (T ~ 75.7) |
| 5000 | add | 0.1 | 1-19 (19) | 1-19 (19) | oui | 19 (T ~ 75.7) |
| 5000 | add | 0.3 | 1-20 (20) | 1-20 (20) | oui | 20 (T ~ 77.1) |
| 5000 | rep | 0.0 | 1-11 (11) | 1-11 (11) | oui | 11 (T ~ 53.0) |
| 5000 | rep | 0.1 | 1-11 (11) | 1-11 (11) | oui | 11 (T ~ 53.0) |
| 5000 | rep | 0.3 | 1-12 (12) | 1-12 (12) | oui | 12 (T ~ 56.4) |
| 5000 | mov | 0.0 | 1-12, 14-18, 21 (18) | 1-12, 14-18, 21 (18) | non | 21 (T ~ 79.3) |
| 5000 | mov | 0.1 | 1-12, 14-18, 21 (18) | 1-12, 14-18, 21 (18) | non | 21 (T ~ 79.3) |
| 5000 | mov | 0.3 | 1-18, 21, 25 (20) | 1-18, 21, 25 (20) | non | 25 (T ~ 88.8) |

Temps du criblage et des certifications : 19 s ; criblages flottants positifs : 173 ; recertifies en Arb : 173 ; non recertifies : 0.
Plus petite borne inferieure certifiee de la marge |A - R_N - Q|(x*) - x* eps_N sur les 173 lignes : 5.106441e-06 (> 0 : chaque detection est un certificat).
Liste complete : `data/e174b_detected_indices.csv` (N, operation, d, n, temoin, rapport flottant, certification Arb, boule |A - R_N - Q|(x*), boule x* eps_N, borne inferieure certifiee de la marge).

Lecture corrigee :
- une detection garantie n'est revendiquee QUE pour les indices de la colonne « certifies en Arb » ;
- E174 parlait d'un « seuil » (dernier indice detecte parmi n < 160) : ce n'est un seuil que si l'ensemble est un segment
  initial ET que tous les indices ont ete examines ; la colonne « segment initial » le dit pour chaque ligne ;
- ces hauteurs sont DEJA exclues par le comptage certifie (section 0) ; la detection n'en est qu'une seconde lecture ;
- le coefficient eps_N utilise N(T_cut) = N ; une configuration hypothetique compterait N' >= N sous T_cut, d'ou eps' <= eps_N :
  le test est conservateur.

## 4. Au-dela de la coupure : test non concluant (flottant)

| hauteur | d | max_grille |A - R_N - Q|/(x eps_N), N = 5000 | lecture |
|---|---|---|---|---|
| 5449.4 | 0.0 | 4.477e-02 | test non concluant |
| 5449.4 | 0.1 | 4.477e-02 | test non concluant |
| 5449.4 | 0.45 | 4.477e-02 | test non concluant |
| 5548.4 | 0.0 | 4.483e-02 | test non concluant |
| 5548.4 | 0.1 | 4.483e-02 | test non concluant |
| 5548.4 | 0.45 | 4.484e-02 | test non concluant |
| 15448.4 | 0.0 | 4.466e-02 | test non concluant |
| 15448.4 | 0.1 | 4.466e-02 | test non concluant |
| 15448.4 | 0.45 | 4.466e-02 | test non concluant |

« Test non concluant » : l'inegalite de detection n'est pas satisfaite sur la grille. Cela ne montre ni qu'une telle paire
existe, ni qu'une compensation la rendrait admissible ; cela montre seulement que CE test, avec CE majorant de queue, ne
decide pas. Une paire au-dessus de T_cut fait partie de la queue que seul beta < 1 controle ici.

## 5. Bilan des controles

7/7 PASS ; duree 59 s.
