# E335 — journal des contrôles

Durée : reconstruction 353 s, validation et partie hypothétique 36 s.

**49 PASS, 5 FAIL** sur 54 contrôles. Les échecs sont conservés.

## Contrôles préalables et non-circularité

| id | statut | détail |
|---|---|---|
| P0 | PASS | critères prédéclarés inchangés depuis leur écriture (sha256 d85492a9cec1f0c6...) |
| NC1 | PASS | aucune occurrence de ['odlyzko', 'zetazero', 'zeta', 'ζ', 'siegel', '14.134', '21.022', '25.010', 'e176', 'e185'] dans ['common_e335.py', 'reconstruct_anchor.py', 'reconstruct_regime.py'] |
| NC2 | PASS | aucune fonction mpmath piégée appelée (9 piégées : ['altzeta', 'grampoint', 'primezeta', 'riemannr', 'secondzeta', 'siegeltheta', 'siegelz', 'zeta', 'zetazero']) |
| NC3 | PASS | 757 fichiers ouverts pendant la reconstruction ; interdits ouverts : aucun |
| NC4 | PASS | empreintes : sha256(premiers <= 1e8) = a7eead5377c738f5..., sha256(atomes) = e1ab0be98391bf36... |
| P1 | PASS | critères prédéclarés inchangés en fin d'exécution |

## Reconstruction (producteur, premiers seuls)

| id | statut | détail |
|---|---|---|
| A0 | PASS | moteur de Taylor contre somme directe (X=1e5) : erreur relative 5.81e-14 |
| A1 | PASS | X=1e8 : premier mode T1=14.1347251417, residu relatif local 1.80e-07 |
| A2 | PASS | etendue de T1 sur 10 variantes (fenetres, X) : max/dT/=2.13e-07 |
| A3 | PASS | m1=1.000000001, psi1=-2.63e-12 |
| A4 | PASS | beta(i-a)=0.4999999999, beta(i-b)=0.5000000000 |
| A5 | PASS | beta(ii-a) brut = 0.4999999989 (erreur type 2.6e-09) |
| A6 | PASS | beta(ii-b) D_n seules = 0.49995612 (erreur type 1.7e-05) |
| X1 | PASS | trois premieres composantes : T1=14.134725142 (res 1.8e-07), T2=21.022039626 (res 4.1e-07), T3=25.010857592 (res 4.2e-07) |
| X2 | PASS | normalise (i-a) contre brut (ii-a) : j=1: 0.500000000 / 0.500000, j=2: 0.500000000 / 0.500000, j=3: 0.500000000 / 0.500000 |
| X4 | PASS | regime initial mesure : d(i-a) = ['-7.6e-11', '4.7e-10', '3.7e-10'], d(ii-a) = ['-1.1e-09', '4.6e-08', '-1.3e-07'] |
| X5 | PASS | arrivee suivante (4e composante) : T4=30.424876127, d(i-a)=1.4e-08, d(ii-a)=1.0e-05 |
| D1 | PASS | T = pi/log(C_(k+1)/C_k) restitue T1 (identite) : 1.1e-14 |
| D2 | PASS | beta par les contacts = T cot theta (identite) : 1.8e-13 |
| D3 | PASS | beta(iii) par la phase brute : X=1e+06: 0.49999228, X=1e+07: 0.49999376 |
| X3 | PASS | /d_j/ j=1..3 : (i-a) 7.6e-11, 4.7e-10, 3.7e-10 ; (ii-a) 1.1e-09, 4.6e-08, 1.3e-07 ; (iii, X=1e7) 6.2e-06, 1.2e-05, 3.2e-06 |
| A7 | PASS | /beta1 - 1/2/ : i-a 7.6e-11, i-b 3.7e-13, ii-a 1.1e-09, iii 6.2e-06 (mesure finie) |
| B1 | PASS | source 5 (signal complet) : horizon 300 |
| B2 | FAIL | source 1 (premiers seuls) : horizon 1000000, biais T a 1e8 = 3.25e-02, beta = 0.484665 |
| B3 | PASS | source 3 (D_n) : horizon 30000, ecart T a 1e8 = -1.25e-03, beta = 0.498448 |
| B4 | PASS | sources 4a/4b (grammaire, rangs) : aucune composante significative pres de T(5) (detections : []) ; hauteur/RMS au maximum le plus proche a 1e8 : 4a 0.00, 4b 0.59 |
| B5 | PASS | source 2 (sans fond) : ecart T a 1e8 = 7.75e-09, beta = 0.500000 |
| C1 | PASS | Delta F par quadrature et par difference de F : 1.5e-13 |
| C2 | PASS | d_1n par Ei(rho log x) et par integrale directe : 5.7e-16 |
| X7 | FAIL | 30 premiers ecarts : /d d_1n/d beta/ < /R_n,K=13/ sur 7% des ecarts (mediane /R///sensibilite/ = 0.17) |
| X6 | FAIL | beta1 brut par classe de transition : 0->0:0.6046, 0->2:0.6850, 0->4:0.4982, 2->0:0.6186, 2->4:0.4740, 4->0:0.5506, 4->2:0.6406 (global D_n : 0.499956) |

## Validation (hauteurs publiées, E176, E185)

| id | statut | détail |
|---|---|---|
| V1 | PASS | T1 - T1(E185) = 2.42e-13 |
| V2 | PASS | /T1 - T1(E185)/ = 2.42e-13 <= 3 x u_T (2.1e-07) + 5.52e-15 |
| V3 | FAIL | T1 dans l'intervalle certifie E185 strict (rayon 5.52e-15) : ecart 2.42e-13 (attendu ECHEC : une mesure n'atteint pas le niveau du certificat) |
| V4 | PASS | T1 - premiere hauteur publiee = -2.65e-10 |
| V5 | PASS | aucune composante entre 8 et T1 ([]) ; T2 - 2e hauteur publiee = -1.33e-08 |
| V6 | PASS | a l'horizon X=300 : T1 = 14.1377 (ecart 3.01e-03) |
| W1 | PASS | T_j - T_j(E176) : 2.42e-13, -1.30e-08, 1.15e-08 ; dans les coupures E176 : True |
| W2 | PASS | composantes entre 8 et 28 hors des trois : [] (mesure ; certificat = comptage Lean N(28) = 3) |
| W3 | PASS | T4 (arrivee suivante) - 4e hauteur publiee = 1.27e-09 |
| V7 | PASS | d_1n reconstruit contre publie sur I1..I5 : max ecart 6.29e-11 |
| W5 | PASS | d_jn (j = 1..3, 30 ecarts) reconstruits contre publies : max ecart 1.67e-08 |
| V8 | PASS | /R_n/ apres 5000 hauteurs publiees sur I1..I5 : 0.0014, 0.0000, -0.0003, 0.0003, -0.0002 |
| W4 | PASS | max /R_n/ apres 5000 sur 30 ecarts : 0.0062 |

## Rupture hypothétique, paramétrique (jamais un zéro)

| id | statut | détail |
|---|---|---|
| H1 | PASS | parite en d de la contribution du quadruplet (identite : meme ensemble) : 0.0e+00 |
| H2 | PASS | ecart a d = 0 d'ordre d^2 : rapport median defaut(2d)/defaut(d) = 4.0071 |
| H3 | PASS | insertion : defaut non nul sur chacun des 1228 ecarts (min /q_n/ = 7.73e-05) ; identite insertTwo_not_reconstruct, pas une contradiction avec une arrivee OFF authentique |
| R1 | PASS | d = 0.1 : RMS(q)/RMS(R_5000) sur I1..I5 = T=29.0: 233.6, T=39.0: 286.9 ; sommes par fenetre jamais nulles (min 6.88e-03) |
| R2 | FAIL | (b) K=20, 10 fenetres : residu dans 1.61e-01, hors 1.32e-01 (defaut non compense hors 8.05e-02) |
| R3 | PASS | (c) K=100, 8 fenetres : 96 equations, 200 inconnues, rang 96, residu dans 8.6e-16 |
| R4 | PASS | (c) hors des fenetres d'ajustement : residu 2.63e-01 contre defaut non compense 8.33e-02 |
| R5 | PASS | C(x) = J0 - F sur [2, 1e4] : sup /S_5000 - C/ = 0.110, avec quadruplet (T=29, d=0.1) non compense 1.648 |
| R6 | PASS | inversion restitue (1/2 +- 0.1, 29) a 4.4e-13 ; contacts distincts de ceux de la ligne a la meme hauteur (ecart min 1.25e-04) |
| R7 | PASS | residu des premiers (X=1e8) pres de T_off contre hauteur d'un membre hypothetique (d = 0.01) : T=29.0: 9.9e-08 / 0.91, T=39.0: 1.1e-07 / 0.91 (mesure ; certificat d'absence sous 28 = comptage Lean) |

