# E175 -- fenetres de 12, 24, 36 transitions

Membres : zeros certifies (E174b section 0 : 300 sous T_cut = 543,0857 ; 5000 sous T_cut = 5448,3852 ; points distincts, simples,
en ligne). Les hauteurs d'Odlyzko (9 decimales) sont les valeurs flottantes de ces zeros (ecart aux boules Arb <= 2,9e-9).
Tout ce qui suit sur la hauteur et la phase est NUMERIQUE (flottant) ; les bornes premieres sont des THEOREMES (section 2).

## 1. Index : membres, occurrences, premiers partages

- [PASS] Occ(k+1) = p_min(k) pour k = 1..4999 (premier partage du raccord)
- [PASS] Occ(1) = 2, Occ(2) = 3, Occ(3) = 5 : Occ(k) > 3 <=> k >= 3
- [PASS] hauteurs strictement croissantes (points distincts : chaque passage certifie avance en hauteur)

## 2. Progression premiere minimale (theoremes compiles, Terminal/WindowProgression.lean) et minima observes

Theoremes (premiers consecutifs > 3, sans alternance supposee) : g_j + g_{j+1} >= 6 ; m pair : p_{n+m} - p_n >= 3m ;
m impair : p_{n+m} - p_n >= 3m - 1 ; L(n, m) = log(p_{n+m}/p_n) >= log(1 + 3m/p_n) (m pair).

- [PASS] g_j + g_{j+1} >= 6 pour tous les premiers consecutifs > 3 jusqu'a 1,2e5 -- minimum observe 6

Ecarts entre premiers consecutifs, de 5 jusqu'au rang 5041 :

| ecart exactement 2 | exactement 4 | >= 6 | classe 0 mod 6 | classe 2 (5 -> 1 mod 6) | classe 4 (1 -> 5 mod 6) |
|---|---|---|---|---|---|
| 688 | 682 | 3668 | 2036 | 1501 | 1501 |
- [PASS] classe d'ecart mod 6 = transition de residus : 2 <=> 5 -> 1, 4 <=> 1 -> 5, 0 <=> meme residu

Une alternance stricte des ecarts 2, 4 n'a pas lieu : les ecarts >= 6 (et de classe 0) sont majoritaires. Ce qui est compile est
l'alternance des CLASSES NON NULLES (gapClass6_alternates) et la borne g_j + g_{j+1} >= 6 qui n'en depend pas.

| N | m | fenetres (Occ(n) > 3) | p_{n+m} - p_n >= 3m (toutes) | minimum observe de p_{n+m} - p_n | min / (3m) | min de L - log(1 + 3m/p_n) | fenetres a classes 2/4 strictement alternees |
|---|---|---|---|---|---|---|---|
- [PASS] N=300, m=12 : borne 3m et borne logarithmique sur toutes les fenetres
| 300 | 12 | 286 | oui | 42 | 1.167 | 1.762e-02 | 9 |
- [PASS] N=300, m=24 : borne 3m et borne logarithmique sur toutes les fenetres
| 300 | 24 | 274 | oui | 98 | 1.361 | 4.655e-02 | 0 |
- [PASS] N=300, m=36 : borne 3m et borne logarithmique sur toutes les fenetres
| 300 | 36 | 262 | oui | 162 | 1.500 | 7.613e-02 | 0 |
- [PASS] N=5000, m=12 : borne 3m et borne logarithmique sur toutes les fenetres
| 5000 | 12 | 4986 | oui | 42 | 1.167 | 7.483e-04 | 16 |
- [PASS] N=5000, m=24 : borne 3m et borne logarithmique sur toutes les fenetres
| 5000 | 24 | 4974 | oui | 98 | 1.361 | 2.632e-03 | 0 |
- [PASS] N=5000, m=36 : borne 3m et borne logarithmique sur toutes les fenetres
| 5000 | 36 | 4962 | oui | 162 | 1.500 | 4.389e-03 | 0 |

Bornes GARANTIES (theoremes) et minima OBSERVES sont separes : le minimum observe depasse la borne ; la borne seule ne
dit rien de la hauteur.

## 3. Hauteur, phase, contacts : fenetres de la liste certifiee (beta = 1/2 partout, certifie)

| N | m | fenetres | ecart de hauteur total (min / med / max) | DeltaT_j min | DeltaT_j max | hauteurs distinctes | H | sum DTheta (med) | sum J (med) | |registre| max | |Abel| max | |J| max err | regle du pivot |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 300 | 12 | 288 | 16.190 / 19.180 / 45.212 | 0.4182 | 6.887 | 13 (toujours m+1) | 0 | 31.63 | 0.145 | 1.9e-12 | 6.8e-13 | 1.4e-13 | True |
| 300 | 24 | 276 | 33.047 / 38.433 / 74.674 | 0.4182 | 6.887 | 25 (toujours m+1) | 0 | 61.14 | 0.290 | 1.3e-12 | 6.8e-13 | 1.4e-13 | True |
| 300 | 36 | 264 | 50.449 / 57.648 / 102.092 | 0.4182 | 6.887 | 37 (toujours m+1) | 0 | 92.74 | 0.462 | 1.1e-12 | 6.3e-13 | 1.4e-13 | True |
| 5000 | 12 | 4988 | 10.297 / 12.236 / 45.212 | 0.0433 | 6.887 | 13 (toujours m+1) | 0 | 16.83 | 0.006 | 2.4e-11 | 1.4e-11 | 1.6e-12 | True |
| 5000 | 24 | 4976 | 21.252 / 24.397 / 74.674 | 0.0433 | 6.887 | 25 (toujours m+1) | 0 | 33.54 | 0.011 | 2.2e-11 | 1.7e-11 | 1.6e-12 | True |
| 5000 | 36 | 4964 | 32.259 / 36.593 / 102.092 | 0.0433 | 6.887 | 37 (toujours m+1) | 0 | 49.87 | 0.016 | 2.7e-11 | 1.9e-11 | 1.6e-12 | True |
- [PASS] sommes telescopiques : registre de chaine (chain_ledger), Abel (grammar_kinematics_abel), J (interTowerExcess_eq), toutes fenetres
- [PASS] regle du pivot C_k < Occ <= C_{k+1}, contacts depuis (beta, T) seuls, tous les membres

Dependance a la hauteur (N = 5000) : ecart de hauteur total median par tranche de hauteur de depart, rapporte a l'ecart moyen
2 pi m / log(T/2pi) (densite de Riemann-von Mangoldt, valeur moyenne, PAS une borne) :

| m | T in [14, 100) | [100, 1000) | [1000, 3000) | [3000, 5448) |
|---|---|---|---|---|
| 12 | 0.916 (min 0.486, max 0.979) | 0.998 (min 0.895, max 1.071) | 0.997 (min 0.898, max 1.109) | 0.997 (min 0.918, max 1.107) |
| 24 | 0.872 (min 0.401, max 0.936) | 0.990 (min 0.911, max 1.040) | 0.999 (min 0.949, max 1.051) | 1.000 (min 0.947, max 1.050) |
| 36 | 0.836 (min 0.366, max 0.909) | 0.989 (min 0.901, max 1.019) | 0.998 (min 0.962, max 1.037) | 1.000 (min 0.957, max 1.030) |

Statut de chaque lien premier / hauteur :

| lien | statut |
|---|---|
| p_{n+m} - p_n >= 3m (m pair), L >= log(1 + 3m/p_n) | theoreme compile (WindowProgression) |
| DTheta_j > 0 meme si DeltaT_j = 0 (passage de meme hauteur) | theoreme compile (progression de PHASE, non de hauteur) |
| sum DTheta >= T_min * log(1 + 3m/p_n) | theoreme compile (T_min = hauteur minimale de la fenetre, parametre ; heights non decroissantes sur une chaine de passages : passage_height_le) |
| registre de chaine, Abel, J = (T_l - T_e) log(p_{r+2}/p_{r+1}) | identites compilees, vraies pour TOUTE suite de hauteurs |
| progression de hauteur minimale exigee par les premiers | aucune : l'identite d'Abel est satisfaite par toute suite de hauteurs, H = m compris (compile : window_abel_any_heights) |
| ecart de hauteur moyen 2 pi m/log(T/2pi) | resultat experimental (densite moyenne) |
| bornes de l'ecart de hauteur d'une fenetre par le comptage | Rosser 1941 (litterature), section 5 ; non compile |
| « en regime ON, les ecarts de premiers ne sont atteints que par la hauteur » (auteur) | obligation ouverte |

## 4. Insertions hors ligne hypothetiques dans une fenetre, rangs et raccords recalcules

Configurations : liste de points (T, beta). Operations : ADD = ajout d'une paire (1/2 - d, 1/2 + d) a la mi-hauteur de deux
membres consecutifs (comptage avec multiplicite + 2) ; MOV = deux membres consecutifs remplaces par une paire a leur mi-hauteur
(comptage avec multiplicite conserve ; changements de signe - 2). d = 0 : la paire devient UN point double (le rang, qui compte
des points, n'avance que de 1). Apres chaque operation la liste est re-triee (hauteur, partie reelle), rangs et premiers
reaffectes (Occ = PRIMES[rang]) : aucune ancienne correspondance premiere n'est conservee. Sous T_cut, toutes ces operations
sont EXCLUES par le comptage certifie ; elles servent de controle du registre, pas de spectre de zeta.

H = passages de meme hauteur DANS la fenetre de m transitions (une insertion poussee hors de la fenetre n'y compte pas).
Deficit = ecart de hauteur de base moins ecart perturbe. Facteur m/(m - H) = avance moyenne que devraient fournir les passages
verticaux restants SI l'ecart de base etait exige ; aucun theoreme ne l'exige (section 3).

| n (debut) | m | operation | positions (decalage dans la fenetre) | d | H | ecart de hauteur base -> perturbe | deficit | facteur m/(m-H) | progression premiere (base = perturbe ?) | |Abel| |
|---|---|---|---|---|---|---|---|---|---|---|
| 100 | 12 | ADD isolee | 6 | 0.1 | 1 | 19.856 -> 16.546 | 3.311 | 1.091 | True | 8.5e-14 |
| 100 | 12 | ADD x2 groupees | 6, 7 | 0.1 | 2 | 19.856 -> 13.049 | 6.807 | 1.200 | True | 2.1e-13 |
| 100 | 12 | ADD x3 groupees | 6, 7, 8 | 0.1 | 2 | 19.856 -> 13.049 | 6.807 | 1.200 | True | 2.1e-13 |
| 100 | 12 | ADD x3 reparties | 1, 6, 10 | 0.1 | 2 | 19.856 -> 13.049 | 6.807 | 1.200 | True | 2.0e-13 |
| 100 | 12 | MOV isolee | 6 | 0.1 | 1 | 19.856 -> 19.856 | 0.000 | 1.091 | True | 1.4e-13 |
| 100 | 12 | MOV x3 reparties | 1, 6, 9 | 0.1 | 3 | 19.856 -> 19.856 | 0.000 | 1.333 | True | 1.4e-13 |
| 100 | 24 | ADD isolee | 12 | 0.1 | 1 | 39.928 -> 36.935 | 2.992 | 1.043 | True | 1.1e-13 |
| 100 | 24 | ADD x2 groupees | 12, 13 | 0.1 | 2 | 39.928 -> 33.446 | 6.482 | 1.091 | True | 5.7e-14 |
| 100 | 24 | ADD x3 groupees | 12, 13, 14 | 0.1 | 3 | 39.928 -> 30.091 | 9.837 | 1.143 | True | 1.1e-13 |
| 100 | 24 | ADD x3 reparties | 1, 12, 22 | 0.1 | 2 | 39.928 -> 33.446 | 6.482 | 1.091 | True | 5.7e-14 |
| 100 | 24 | MOV isolee | 12 | 0.1 | 1 | 39.928 -> 39.928 | 0.000 | 1.043 | True | 5.7e-14 |
| 100 | 24 | MOV x3 reparties | 1, 12, 21 | 0.1 | 3 | 39.928 -> 39.928 | 0.000 | 1.143 | True | 1.1e-13 |
| 100 | 36 | ADD isolee | 18 | 0.1 | 1 | 59.049 -> 57.034 | 2.015 | 1.029 | True | 2.8e-13 |
| 100 | 36 | ADD x2 groupees | 18, 19 | 0.1 | 2 | 59.049 -> 53.056 | 5.993 | 1.059 | True | 1.7e-13 |
| 100 | 36 | ADD x3 groupees | 18, 19, 20 | 0.1 | 3 | 59.049 -> 50.143 | 8.906 | 1.091 | True | 2.3e-13 |
| 100 | 36 | ADD x3 reparties | 1, 18, 34 | 0.1 | 2 | 59.049 -> 53.056 | 5.993 | 1.059 | True | 1.7e-13 |
| 100 | 36 | MOV isolee | 18 | 0.1 | 1 | 59.049 -> 59.049 | 0.000 | 1.029 | True | 2.3e-13 |
| 100 | 36 | MOV x3 reparties | 1, 18, 33 | 0.1 | 3 | 59.049 -> 59.049 | 0.000 | 1.091 | True | 1.7e-13 |
| 3000 | 12 | ADD isolee | 6 | 0.1 | 1 | 12.371 -> 9.994 | 2.377 | 1.091 | True | 2.7e-13 |
| 3000 | 12 | ADD x2 groupees | 6, 7 | 0.1 | 2 | 12.371 -> 8.029 | 4.342 | 1.200 | True | 3.5e-12 |
| 3000 | 12 | ADD x3 groupees | 6, 7, 8 | 0.1 | 2 | 12.371 -> 8.029 | 4.342 | 1.200 | True | 3.5e-12 |
| 3000 | 12 | ADD x3 reparties | 1, 6, 10 | 0.1 | 2 | 12.371 -> 8.029 | 4.342 | 1.200 | True | 3.5e-12 |
| 3000 | 12 | MOV isolee | 6 | 0.1 | 1 | 12.371 -> 12.371 | 0.000 | 1.091 | True | 3.4e-13 |
| 3000 | 12 | MOV x3 reparties | 1, 6, 9 | 0.1 | 3 | 12.371 -> 12.371 | 0.000 | 1.333 | True | 3.4e-13 |
| 3000 | 24 | ADD isolee | 12 | 0.1 | 1 | 24.099 -> 22.206 | 1.893 | 1.043 | True | 3.6e-12 |
| 3000 | 24 | ADD x2 groupees | 12, 13 | 0.1 | 2 | 24.099 -> 20.512 | 3.586 | 1.091 | True | 2.6e-12 |
| 3000 | 24 | ADD x3 groupees | 12, 13, 14 | 0.1 | 3 | 24.099 -> 17.525 | 6.574 | 1.143 | True | 4.3e-12 |
| 3000 | 24 | ADD x3 reparties | 1, 12, 22 | 0.1 | 2 | 24.099 -> 20.512 | 3.586 | 1.091 | True | 2.6e-12 |
| 3000 | 24 | MOV isolee | 12 | 0.1 | 1 | 24.099 -> 24.099 | 0.000 | 1.043 | True | 3.9e-12 |
| 3000 | 24 | MOV x3 reparties | 1, 12, 21 | 0.1 | 3 | 24.099 -> 24.099 | 0.000 | 1.143 | True | 3.9e-12 |
| 3000 | 36 | ADD isolee | 18 | 0.1 | 1 | 36.015 -> 33.588 | 2.426 | 1.029 | True | 6.8e-13 |
| 3000 | 36 | ADD x2 groupees | 18, 19 | 0.1 | 2 | 36.015 -> 32.068 | 3.947 | 1.059 | True | 2.6e-12 |
| 3000 | 36 | ADD x3 groupees | 18, 19, 20 | 0.1 | 3 | 36.015 -> 29.887 | 6.128 | 1.091 | True | 3.5e-12 |
| 3000 | 36 | ADD x3 reparties | 1, 18, 34 | 0.1 | 2 | 36.015 -> 32.068 | 3.947 | 1.059 | True | 2.6e-12 |
| 3000 | 36 | MOV isolee | 18 | 0.1 | 1 | 36.015 -> 36.015 | 0.000 | 1.029 | True | 3.5e-12 |
| 3000 | 36 | MOV x3 reparties | 1, 18, 33 | 0.1 | 3 | 36.015 -> 36.015 | 0.000 | 1.091 | True | 3.5e-12 |
- [PASS] Abel exact sur toutes les configurations perturbees (identite aveugle aux hauteurs)
- [PASS] progression premiere de la fenetre inchangee par toute insertion (fonction du rang seul)

Meme nombre d'insertions (3), repartition differente : le deficit de hauteur depend de la repartition (memes premiers, meme
progression premiere) ; aucune quantite du registre ne fixe un deficit maximal.

### 4b. d -> 0 (aucun ecart minimal suppose) : fenetre n = 100, m = 24, une paire ADD au milieu

| d | points dans la fenetre a la hauteur de la paire | H | deficit de hauteur | raccordShift du passage de meme hauteur | sum raccordShift (fenetre) | cellules de M au raccord de la paire (depart, arrivee) |
|---|---|---|---|---|---|---|
| 0.3 | 2 | 1 | 2.9924 | 2.330e-03 | 237.177050 | (523, 526) |
| 0.1 | 2 | 1 | 2.9924 | 7.767e-04 | 237.177050 | (523, 526) |
| 0.01 | 2 | 1 | 2.9924 | 7.767e-05 | 237.177050 | (523, 526) |
| 0.001 | 2 | 1 | 2.9924 | 7.767e-06 | 237.177050 | (523, 526) |
| 1e-06 | 2 | 1 | 2.9924 | 7.767e-09 | 237.177050 | (523, 526) |
| 0 | 1 | 0 | 0.8646 | nan | 250.908135 | (523, 526) |

Pour tout d > 0 : H = 1 et deficit de hauteur INDEPENDANTS de d. Le raccord du passage de meme hauteur (rotation de phase
arctan(T/(1/2 - d)) - arctan(T/(1/2 + d)) > 0) tend vers 0 avec d. La somme des raccords de la fenetre ne depend pas de d : les
termes radiaux interieurs telescopent (chain_raccordShift_eq), seules les extremites les portent. Les cellules de M ne bougent
pas (decalage de position < 1/(pi T) cellule). A d = 0 la paire est UN point double : H = 0 en points, multiplicite 2, rangs
decales de 1 seulement. Aucun ecart minimal d n'entre dans le registre ; la frontiere d = 0 change le compte des POINTS (rang)
sans changer le comptage avec multiplicite.

## 5. Contrat A / B / C sur les memes objets (comptage de Rosser 1941, litterature, NON compile)

E(t) = 0,137 log t + 0,443 log log t + 1,588 ; |N(t) - F(t)| <= E(t), F(t) = t/2pi log(t/2pi) - t/2pi + 7/8 (N avec multiplicite).
A (progression minimale exigee) : m + 1 points dans [a, b] => N(b) - N(a-) >= m + 1 => b - a >= 2pi (m + 1 - E(a) - E(b))/log(b/2pi).
B (compensation maximale d'un passage vertical) : aucun point strictement entre a et b => b - a <= 2pi (E(a) + E(b))/log(a/2pi).
Fibre : N(T+) - N(T-) <= 2 E(T) => au plus K(T) = floor(2E(T)) points a une meme hauteur.
C (memes objets, meme fenetre) : H passages de meme hauteur, m - H verticaux ; A et B donnent (m - H) * B_max >= A_min, et la fibre
donne H <= (m + 1) - ceil((m + 1)/K).

- [PASS] les fenetres certifiees respectent A et B (coherence du contrat avec les donnees)

| T | m | A_min (ecart total minimal) | B_max (ecart max d'un passage) | K (points max par fibre) | H max par A/B | H max par la fibre | paire isolee (H = 1) exclue ? |
|---|---|---|---|---|---|---|---|
| 100 | 12 | 16.368 | 13.148 | 5 | 10 | 10 | non |
| 100 | 24 | 43.615 | 13.148 | 5 | 20 | 20 | non |
| 100 | 36 | 70.861 | 13.148 | 5 | 30 | 29 | non |
| 543.1 | 12 | 9.114 | 9.203 | 6 | 11 | 10 | non |
| 543.1 | 24 | 26.021 | 9.203 | 6 | 21 | 20 | non |
| 543.1 | 36 | 42.929 | 9.203 | 6 | 31 | 30 | non |
| 5448 | 12 | 5.164 | 6.910 | 7 | 11 | 11 | non |
| 5448 | 24 | 16.309 | 6.910 | 7 | 21 | 21 | non |
| 5448 | 36 | 27.454 | 6.910 | 7 | 32 | 31 | non |
| 1e+05 | 12 | 2.925 | 5.517 | 8 | 11 | 11 | non |
| 1e+05 | 24 | 10.718 | 5.517 | 8 | 22 | 21 | non |
| 1e+05 | 36 | 18.511 | 5.517 | 8 | 32 | 32 | non |
| 1e+10 | 12 | 0.218 | 3.637 | 12 | 11 | 11 | non |
| 1e+10 | 24 | 3.777 | 3.637 | 12 | 22 | 22 | non |
| 1e+10 | 36 | 7.335 | 3.637 | 12 | 33 | 33 | non |
| 1e+20 | 12 | -0.879 | 2.727 | 19 | 12 | 12 | non |
| 1e+20 | 24 | 0.826 | 2.727 | 19 | 23 | 23 | non |
| 1e+20 | 36 | 2.531 | 2.727 | 19 | 35 | 35 | non |

(Approximation T commune aux deux extremites ; A_min <= 0 => A ne contraint pas.) Lecture : le comptage LIMITE LA FREQUENCE des
passages de meme hauteur dans une fenetre (fibres d'au plus K points, H borne), mais H = 1 (une paire isolee) est toujours
permis : aucune insertion isolee n'est exclue au-dela de T_cut. Les insertions REPETEES dans une meme fibre au-dela de K sont
exclues ; des insertions repetees dans des fibres distinctes ne le sont pas (elles conservent le comptage avec multiplicite si
elles remplacent des points en ligne : MOV).
Zeta 23 (compile dans son depot, non integre) : N(t, t + 1] <= 540 000 000 log(|t| + 3) (zeta_local_zero_count_explicit) donne
K <= 5,4e8 log(T + 3), soit 4.65e+09 a T = 5448 : meme nature (frequence), beaucoup plus faible, sans Rosser.

## 6. Bilan des controles

16/16 PASS ; duree 3 s.
