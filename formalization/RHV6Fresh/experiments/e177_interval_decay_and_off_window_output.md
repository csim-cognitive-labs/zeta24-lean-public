# E177 -- decroissance des intervalles de contact, predicteur sans fuite, faisabilite conjointe de la fenetre OFF

python-flint 0.9.0, numpy 2.5.3 ; 5000 zeros publies (Odlyzko), premiers <= 60000.

## 1. Mesures existantes retrouvees (citees, non rejouees)

| experience | objet mesure | donnees | resultat cite |
|---|---|---|---|
| E093 | largeur multiplicative `exp(π/T_n)`, `ΔT_n`, `p_min` | 8 zeros | 1,2489 → 1,0752, decroissance non monotone terme a terme (suit `T`) |
| E112 | `ΔΘ_n = T_n log(p_{n+1}/p_n)` (phase, PAS largeur) | 300 / 5000 | min par bloc 1,24 → 0,55 (300), 0,45 → 0,22 (5000) : aucun quantum |
| E113 | translation miroir / progression suivante | 300, β synthetiques | `R_n < 1` partout, decroissant ; composition de bornes |
| E151 | enroulement a indice fixe, cellule `k = n` | 300 | contact decroit avec `T` a `k` fixe ; lecture de hauteur |
| E165 | raccords successifs ordonnes | 300 | 299/299 ; hierarchie d'energie individuelle |
| E085 | deux Tours de meme hauteur | 300, β synthetiques | memes anneaux, decalage de phase `< 1/(πT)` d'anneau |

Aucune experience anterieure intitulee « decroissance des intervalles » n'a ete trouvee (recherche : `pitch`, `intervalle`,
`largeur`, `retreciss`, `decroiss`, journal git) ; la mesure la plus proche est E093 (8 zeros). Elle est refaite ici sur 300
puis 5000 zeros ; rien n'est reconstruit de memoire.

## 2. Theoremes d'enroulement : inegalites exactes et quantificateurs

| theoreme | enonce exact | quantificateurs | controle |
|---|---|---|---|
| `contactAt_consecutive_logWidth` | `log C_{k+1} − log C_k = π/T` | tout zero, tout `k` | largeur log, hauteur seule |
| `towerPitch_lt_iff` / `vertical_iff_pitch_contracts` | `π/T_l < π/T_e ⟺ T_e < T_l` | tout couple / tout passage | contraction ⟺ hauteur avance (equivalence, aucun cote derive) |
| `windingContact_strictAnti_height` | `T < T'`, `k ≥ 1`, `β > 0` ⟹ `C_k(β,T') < C_k(β,T)` | MEME β | meme indice, meme partie reelle |
| `windingNested_index_of_depth` | `T_e(π/2 + kπ) ≤ T_l kπ` ⟹ `C_k(l) < C_k(e)` | toutes parties reelles, un `k` | seuil `k ≥ T_e/(2ΔT)` |
| `windingNestedAtInfinity_of_precedes`, `towerRoomAtInfinity` | `∃ K, ∀ k ≥ K, C_k(l) < C_k(e)` | toute Tour qui precede | ordre a partir d'un seuil, `K` non uniforme (∝ `T/ΔT`) |
| `WindingNested e l` (objet) | `∀ k ≥ 1, C_k(l) < C_k(e)` | tout indice `k ≥ 1` | NON derive (hypothese de `tower_room_two_sided`) |
| `windingNested_of_onLine` | `β_e = β_l = 1/2`, `T_e < T_l` ⟹ `WindingNested e l` | deux membres EN LIGNE | suppose ON |
| `TowerRoom` / `towerRoom_squeeze` | encadrement par toutes les Tours, `k ≥ 1` | toutes | NON derive (necessaire sous RH) |
| `windingContact_nested_of_gap` (NOUVEAU) | `0<β<1`, `β'>0`, `(T'−T)(π + arctan T) ≥ 1` ⟹ `∀ k ≥ 1, C_k(β',T') < C_k(β,T)` | toutes parties reelles | emboitement uniforme des que l'ecart de hauteur depasse ≈ 0,21 |
| `contact_nested_of_height_gap` (NOUVEAU) | `ΔT ≥ A > 0`, `2kA ≥ T_e` ⟹ `C_k(l) < C_k(e)` | toutes parties reelles | seuil explicite depuis une borne de hauteur |

Aucun de ces enonces ne porte sur les amplitudes ni sur la somme collective ; aucun ne donne une contraction UNIFORME a
chaque passage : la contraction du pas est exactement l'avance de hauteur (`towerPitch_ratio`), et l'avance d'un passage
n'a aucune borne inferieure acquise (passage de meme hauteur admis par les types). L'ordre a l'infini n'entraine pas une
contraction par passage.

## 3. Grandeurs separees par zero et cellule canonique (300 puis 5000)

- [PASS] ℓ = log(C+/C−) = π/T sur 5000 cellules canoniques (identite compilee `contactAt_consecutive_logWidth`) -- ecart relatif max 4.36e-12
- [PASS] phase φ = T log C− − kπ = arctan(2T) (β = 1/2 des zeros certifies) -- ecart max 1.08e-11
- [PASS] contacts de meme indice ordonnes avec les deux voisins (C_k(n+1) < C_k(n) < C_k(n−1), indice canonique de n) -- min ecart log precedent 8.882e-05, suivant 8.882e-05

| bloc | T | k canonique (moy) | ℓ = π/T moy | largeur ordinaire moy | part rétrécissement kπ/T | part translation φ/T | position u moy | amplitude √p/|ρ| moy |
|---|---|---|---|---|---|---|---|---|
| 1..50 | 14.1..143.1 | 130.4 | 0.04808 | 3.3004 | 4.2475 | 0.023856 | 0.566 | 0.1101 |
| 51..100 | 146.0..236.5 | 363.1 | 0.01671 | 6.2532 | 5.9136 | 0.008339 | 0.467 | 0.1021 |
| 101..200 | 237.8..396.4 | 688.2 | 0.01007 | 8.5793 | 6.7452 | 0.005028 | 0.481 | 0.0929 |
| 201..300 | 397.9..541.8 | 1106.4 | 0.00672 | 10.6397 | 7.3634 | 0.003358 | 0.480 | 0.0849 |
| 301..1000 | 544.3..1419.4 | 2698.3 | 0.00339 | 14.9811 | 8.4204 | 0.001695 | 0.494 | 0.0704 |
| 1001..2500 | 1420.4..3031.3 | 6879.6 | 0.00147 | 20.7180 | 9.5749 | 0.000733 | 0.491 | 0.0549 |
| 2501..5000 | 3032.8..5447.9 | 14208.8 | 0.00076 | 25.8242 | 10.4472 | 0.000379 | 0.500 | 0.0443 |

Lecture : `ℓ` ne depend que de `T` (identite) ; la part de translation `φ/T` vaut `arctan(2T)/T ≈ π/(2T)` en ligne et c'est
la SEULE place ou `β` entre dans les contacts ; le rayon (amplitude `p^β/|ρ|`) depend de `β` et du coefficient `1/ρ`, il
n'entre pas dans les contacts. La largeur ordinaire `C_k(e^{π/T} − 1)` CROIT avec `k` (le premier canonique monte) : seule
la largeur logarithmique decroit. La position `u` du premier dans sa cellule n'est pas conservee (equirepartie, E146).

## 4. Rapports de largeurs et fenetres 1 / 12 / 24 / 36 transitions ; ce que le comptage garantit

Identite : `ℓ_{n+m}/ℓ_n = T_n/T_{n+m}` (`towerPitch_ratio`). Borne de COMPTAGE (Rosser, cite) sur une fenetre de `m`
transitions (`m+1` membres comptes avec multiplicite, `a = T_n`, `b = T_{n+m}`) :
`b − a > 2π(m + 1 − E(a) − E(b))/log(b/2π)` (A) et `b − a < 2π(m − 1 + E(a) + E(b))/log(a/2π)` (B, `a > 2π`).
On resout (A) en `b` (le membre de droite decroit en `b`) : `b_min(a, m)` ; contraction GARANTIE `ℓ_{n+m}/ℓ_n ≤ a/b_min`.

| m | zeros | rapport ℓ_{n+m}/ℓ_n min / moy / max observes | contraction garantie (A) : max de a/b_min | fenetres ou (A) garantit une contraction | (A) et (B) respectes |
|---|---|---|---|---|---|
| 1 | 300 | 0.6724 / 0.9883 / 0.9992 | 1.0000 | 0/299 | 299/299 |
| 12 | 300 | 0.2382 / 0.9018 / 0.9697 | 0.9829 | 288/288 | 288/288 |
| 24 | 300 | 0.1592 / 0.8329 / 0.9390 | 0.9511 | 276/276 | 276/276 |
| 36 | 300 | 0.1216 / 0.7750 / 0.9069 | 0.9193 | 264/264 | 264/264 |
| 1 | 5000 | 0.6724 / 0.9988 / 1.0000 | 1.0000 | 0/4999 | 4999/4999 |
| 12 | 5000 | 0.2382 / 0.9888 / 0.9981 | 0.9991 | 4988/4988 | 4988/4988 |
| 24 | 5000 | 0.1592 / 0.9796 / 0.9960 | 0.9970 | 4976/4976 | 4976/4976 |
| 36 | 5000 | 0.1216 / 0.9713 / 0.9940 | 0.9950 | 4964/4964 | 4964/4964 |
- [PASS] les 5000 hauteurs respectent les bornes de fenetre (A) et (B) derivees de Rosser (controle de coherence)

Plus petite longueur de fenetre `m*` pour laquelle (A) garantit une avance de hauteur > 0, donc une contraction du pas :

| T | 14.13 | 100 | 543.086 | 5448.39 | 100000 | 1e+08 |
|---|---|---|---|---|---|---|
| m* | 4 | 5 | 6 | 7 | 8 | 10 |

Lecture : sur UN passage (m = 1), le comptage ne garantit aucune contraction (fibre jusqu'a ⌊2E⌋ points, E176) ; sur une
fenetre de `m ≥ m*(T)` transitions il garantit une contraction strictement positive, et `m*` croit comme `2E(T)`, en
`log T`. C'est une contraction EN MOYENNE DE FENETRE, pas « chaque rang impose une contraction ».

## 5. Riemann–von Mangoldt inverse : encadrement de la hauteur du rang n, puis de ℓ

Rang AVEC multiplicite `n` : `n ≤ N(T_n)` et `N(T) ≤ n − 1` pour `T < T_n`. Avec Rosser : `T_n ∈ [L_n, U_n]`,
`L_n = inf{T ≥ 2 : F + E > n}`, `U_n = inf{T ≥ 2 : F − E ≥ n − 1}`. Le rang du depot (points distincts) est ≤ le rang avec
multiplicite ; ils coincident sous la coupure certifiee (E174), pas au-dela. `ℓ_n ∈ [π/U_n, π/L_n]`.

- [PASS] couverture de l'encadrement de Rosser : T_n ∈ [L_n, U_n] pour les 5000 rangs -- 100.00 %
- [PASS] extremites certifiees en Arb aux rangs 1, 2, 3, 10, 100, 300, 1000, 5000 (marge 1e-6)

| rang n | T_n | [L_n, U_n] | largeur / espacement moyen | ℓ_n | [π/U_n, π/L_n] |
|---|---|---|---|---|---|
| 1 | 14.1347 | [2.000, 25.738] | 3.06 | 0.222261 | [0.122061, 1.570796] |
| 2 | 21.0220 | [6.536, 30.132] | 4.54 | 0.149443 | [0.104263, 0.480677] |
| 3 | 25.0109 | [15.217, 34.110] | 4.15 | 0.125609 | [0.092101, 0.206453] |
| 10 | 49.7738 | [43.371, 56.863] | 4.44 | 0.063117 | [0.055248, 0.072436] |
| 100 | 236.5242 | [231.497, 240.469] | 5.18 | 0.013282 | [0.013064, 0.013571] |
| 300 | 541.8474 | [538.642, 546.438] | 5.53 | 0.005798 | [0.005749, 0.005832] |
| 1000 | 1419.4225 | [1416.086, 1422.949] | 5.92 | 0.002213 | [0.002208, 0.002219] |
| 5000 | 5447.8620 | [5444.843, 5450.825] | 6.44 | 0.000577 | [0.000576, 0.000577] |

Lecture : l'encadrement par le comptage couvre environ `4E(T)` espacements moyens : il donne `ℓ` a quelques espacements
pres, jamais l'ecart individuel au precedent.

## 6. Predicteur sans fuite (entrees : membres precedents certifies, grammaire premiere, bornes de comptage)

Interdits respectes : ni `T_n`, ni `β_n`, ni contacts du membre cible, ni statut ON du cible. Trois predicteurs de hauteur :
- **R** (demontre, Rosser cite) : `[L_n, U_n]` ;
- **RB** (demontre) : `R ∩ [T_{n−1}, T_{n−1} + B]`, `B` resolu de `b − a < 2π(E(a) + E(b))/log(a/2π)` (aucun zero entre) ;
- **FIT** (ajustement predictif, AUCUNE valeur de preuve) : `T_{n−1} + q·2π/log(T_{n−1}/2π)`, quantiles `q` de l'ecart
  normalise appris sur les rangs 2..2500, evalues sur 2501..5000 (et appris sur 2..300, evalues sur 301..5000).
Sortie de phase : region `φ ∈ ]arctan T_lo, π/2[` (`band_phase_region_iff`), donc `β ∈ ]0, 1[` ; si la hauteur avance
strictement, `β ≤ 1/2` (`passage_entry_radial_le_half`), mais le predicteur ne sait pas si elle avance : region `]0, 1[`.

- [PASS] predicteur R : couverture 100 % (consequence du theoreme cite) -- 4998/4998
- [PASS] predicteur RB : couverture 100 % -- 4998/4998
| predicteur | apprentissage | couverture (evaluation) | largeur mediane en T | largeur mediane en ℓ (×1e-4) | statut |
|---|---|---|---|---|---|
| R | aucun | 4998/4998 | 6.321 | 0.022 | demontre (Rosser cite) |
| RB | aucun | 4998/4998 | 4.234 | 0.014 | demontre (Rosser cite) |
| FIT 90 % | rangs 2..2500 | 89.36 % | 1.239 | -- | ajustement, aucune valeur de preuve |
| FIT 99 % | rangs 2..2500 | 98.36 % | 1.806 | -- | ajustement, aucune valeur de preuve |
| FIT 90 % | rangs 2..300 | 86.89 % | 1.203 | -- | ajustement, aucune valeur de preuve |
| FIT 99 % | rangs 2..300 | 96.89 % | 1.679 | -- | ajustement, aucune valeur de preuve |

Sortie de phase : la region de phase a une largeur `π/2 − arctan T_lo < 1/T_lo` (`phase_window_width_lt`) ; elle contient
toutes les parties reelles `]0, 1[` ; aucune entree autorisee ne la reduit a `β = 1/2`. Region admissible rendue :
`(β, T) ∈ ]0, 1[ × [RB_lo, RB_hi]` (CSV `data/e177_predictor.csv`).

## 7. Sensibilite a la precision des contacts

| T | ε relatif sur C± | erreur sur T | erreur sur β | ecart d detectable ≈ erreur sur β |
|---|---|---|---|---|
| 14.13 | 1e-06 | 1.27e-04 | 2.39e-03 | 2.39e-03 |
| 14.13 | 1e-09 | 1.27e-07 | 2.39e-06 | 2.39e-06 |
| 14.13 | 1e-12 | 1.27e-10 | 2.39e-09 | 2.39e-09 |
| 236.52 | 1e-06 | 3.56e-02 | 6.71e-01 | 6.71e-01 |
| 236.52 | 1e-09 | 3.56e-05 | 6.71e-04 | 6.71e-04 |
| 236.52 | 1e-12 | 3.56e-08 | 6.71e-07 | 6.71e-07 |
| 541.85 | 1e-06 | 1.87e-01 | 3.53e+00 | 3.53e+00 |
| 541.85 | 1e-09 | 1.87e-04 | 3.52e-03 | 3.52e-03 |
| 541.85 | 1e-12 | 1.87e-07 | 3.52e-06 | 3.52e-06 |
| 5447.86 | 1e-06 | 1.90e+01 | 3.59e+02 | 3.59e+02 |
| 5447.86 | 1e-09 | 1.89e-02 | 3.56e-01 | 3.56e-01 |
| 5447.86 | 1e-12 | 1.89e-05 | 3.56e-04 | 3.56e-04 |

Lecture : `β = T cot(T log C)` amplifie l'erreur relative de contact d'un facteur mesure ≈ 12·T² (indice k = 5) : a T = 5448 une precision 1e-9
sur les contacts ne separe pas `d` sous ~1e-2. La phase est fixee par `T` a `1/T` pres ; `d` se lit au niveau `d/T²` dans `log C`.

## 8. Faisabilite CONJOINTE de la fenetre  ON e → bas l = (1/2−d, T) → … → miroir m = (1/2+d, T) → suivant b

Structure (compilee) : `l` est atteint par un passage ou la hauteur avance, donc `l` est le membre de PLUS PETITE partie
reelle de sa fibre ; son miroir est le membre de plus GRANDE partie reelle de la fibre (`second_zero_radial_le_mirror` :
tout membre `s` de la fibre verifie `β_l < β_s ≤ 1 − β_l`) ; tout passage quittant `l` garde la hauteur
(`hBelowKeepsHeight`) ; le suivant `b` du miroir est strictement plus haut. La consecutivite `l → m` N'EST PAS demontree :
elle equivaut a « la fibre a exactement deux points ». Membres intercales possibles : un membre en ligne a la hauteur T,
ou d'autres paires `1/2 ∓ d'`, `d' < d`. Traites ci-dessous : configuration I (fibre {l, s ON, m}).

Contraintes imposees SIMULTANEMENT, pour TOUT `d ∈ ]0, 1/2[` (pas une grille : chaque contrainte est monotone en `d`, on
evalue les deux extremites de l'intervalle de phase, `φ_l ∈ ]arctan 2T, π/2[`, `φ_m ∈ ]arctan T, arctan 2T[`) :
(c1) contacts produits depuis (β,T) ; (c2) largeurs log egales dans la paire ; (c3) ecart de phase miroir dans `]0, 1/T[` ;
(c4) rangs successifs et reaffectation des premiers ; (c5) cellules canoniques et raccords (premier partage) ;
(c6) emboitement `C_k(l) < C_k(e)` et `C_k(b) < C_k(m)` a tout `k ≥ 1` ; (c7) comptage de Rosser ; (c8) espace restant acquis
(`towerRoomAtInfinity`, plancher `C_k > 1`).

- [PASS] Rosser respecte par les 5000 zeros ON (controle) -- max N−F−E = -1.832, min N−F+E = 1.929
| configuration | positions | (c1–c3) identites + ecart de phase < 1/T | (c5) cellules canoniques constantes sur tout ]0,1/2[ | (c6) emboitement avec les deux voisins pour tout d | (c7) Rosser (comptage modifie, donnees sous la coupure) | (c8) espace acquis |
|---|---|---|---|---|---|---|
| ajout de paire (+2 au comptage) | 4996 | 4996/4996 | 4995/4996 | 4970/4996 | 4983/4996 | 4996/4996 (vrai pour toute assignation) |
| remplacement de deux zeros ON (comptage conserve hors de l'ecart) | 4996 | 4996/4996 | 4995/4996 | 4996/4996 | 4996/4996 | 4996/4996 (vrai pour toute assignation) |
| paire a la hauteur d'un zero ON (fibre {l, s, m}, intercale) | 4996 | 4996/4996 | 4996/4996 | 4986/4996 | 4983/4996 | 4996/4996 (vrai pour toute assignation) |

- ajout de paire (+2 au comptage) : emboitement dans la limite d → 0 sur 4996/4996 positions ; positions ou (c6) echoue pour d proche de 1/2 mais tient pour d → 0 : 26 ; Rosser viole aux positions j = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
- remplacement de deux zeros ON (comptage conserve hors de l'ecart) : emboitement dans la limite d → 0 sur 4996/4996 positions ; positions ou (c6) echoue pour d proche de 1/2 mais tient pour d → 0 : 0 ; Rosser viole aux positions j = []
- paire a la hauteur d'un zero ON (fibre {l, s, m}, intercale) : emboitement dans la limite d → 0 sur 4996/4996 positions ; positions ou (c6) echoue pour d proche de 1/2 mais tient pour d → 0 : 10 ; Rosser viole aux positions j = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

Cellules non constantes : le premier attendu est a moins de `1/(2πT)` (en position) d'un contact ; meme alors la cellule pour
`d → 0` est la cellule de ligne (limite continue), la selection canonique reste definie pour tout `d` (`every_real_in_unique_cell`).

- [PASS] (c6) emboitement avec les deux voisins pour TOUT d : vrai sur la grande majorite des positions (aucune exclusion uniforme)
- [PASS] (c3) ecart de phase miroir < 1/T pour tout d (`offWindow_parameters_feasible`)

### Ce que chaque contrainte exclut, prise CONJOINTEMENT

- (c1)–(c3), (c5), (c8) : identites ou selections definies pour toute (β,T) ; elles n'excluent aucun `d`.
- (c6) : vraie pour tout `d` des que l'ecart de hauteur avec chaque voisin depasse `1/(π + arctan T)` (theoreme
  `windingContact_nested_of_gap`) ; en deca, l'emboitement a `k = 1` peut echouer pour `d` proche de `1/2` mais tient
  toujours dans la limite `d → 0` sur les positions ou il tient en ligne. Il n'exclut donc jamais les petits ecarts.
- (c7) Rosser, avec le comptage CERTIFIE des zeros ON sous la coupure : l'AJOUT est compatible sur 4983/4996 positions,
  le REMPLACEMENT sur 4996/4996, l'INTERCALATION sur 4983/4996. Rosser est independant de `d`.
- Comptage certifie EXACT (E174, Arb) : `N(T) =` nombre de changements de signe de `Z` sous la coupure ; une paire
  hors ligne compte 2 sans changement de signe : ajout ET remplacement exclus pour TOUT `d > 0` (et la limite `d → 0`,
  zero double en ligne, aussi : il n'est pas simple). C'est la seule contrainte qui vide la region, et seulement sous la
  coupure ; elle est externe (Arb), pas Lean.

## 9. Fenetres 12 / 24 / 36 : les voisins peuvent-ils compenser un passage sans contraction ?

On insere la paire (passage de meme hauteur, contraction nulle) et l'on teste la borne de fenetre (A) sur toutes les
fenetres de m transitions qui la contiennent (rangs recalcules). (A) viole ⟹ exclu par le comptage de Rosser seul.

| m | configuration | fenetres testees | (A) violee | marge min (b − a − borne A) | contraction ℓ_b/ℓ_a max dans les fenetres avec paire |
|---|---|---|---|---|---|
| 12 | ADD | 9139 | 0 | 3.179 | 0.9984 |
| 12 | REPL | 9139 | 0 | 4.740 | 0.9981 |
| 24 | ADD | 17571 | 0 | 2.999 | 0.9964 |
| 24 | REPL | 17571 | 0 | 4.426 | 0.9960 |
| 36 | ADD | 25984 | 0 | 2.879 | 0.9943 |
| 36 | REPL | 25984 | 0 | 4.593 | 0.9940 |

Lecture : un passage sans contraction a l'interieur d'une fenetre est compense par les autres passages : la fenetre
garde l'avance de hauteur que le comptage exige (aucune violation de (A)). Le comptage moyen ne force donc PAS une
contraction a chaque rang ; il force une contraction par fenetre de `m ≥ m*(T)` transitions, que le passage de meme hauteur
respecte.

## 11. Rarefaction premiere integree au systeme conjoint

| enonce | statut | ce qu'il dit | ce qu'il ne dit pas |
|---|---|---|---|
| ecart moyen diverge : `(p_N − 2)/(N − 1) → ∞` (moyenne ~ log p_N) | demontre (Chebyshev / PNT, litterature ; non compile ici) | la moyenne des ecarts croit | rien sur un ecart individuel |
| ecarts arbitrairement grands : `(m+1)! + i` compose, `2 ≤ i ≤ m+1` | COMPILE (`prime_free_run`) | il existe des suites de m composes pour tout m | ni leur position, ni leur frequence |
| borne inferieure uniforme de fenetre : `p_{n+m} − p_n ≥ 3m` (m pair, p_n > 3) | COMPILE (`hPrimeWindow`, E175) | progression premiere minimale | aucune croissance de chaque ecart |
| borne superieure : Bertrand `p_{n+1} < 2 p_n` ⟹ `p_{n+m} < 2^m p_n` | Mathlib (`Nat.exists_prime_lt_and_le_two_mul`) | progression bornee | tres faible |
| progression logarithmique : `log(p_{n+m}/p_n) ≥ log(1 + 3m/p_n)` | COMPILE | → 0 quand p_n → ∞, m fixe | aucun plancher uniforme |
| progression de hauteur des zeros | NON derivee des premiers (`window_abel_all_sameHeight`) ; garantie par fenetre de m ≥ m*(T) par le comptage (Rosser, cite) | | aucune par passage |

Premiers <= 2·10^7 : 1270607.

| m | p_{n+m} − p_n min / moyenne / max | borne compilee 3m | min / (m·log p_n moyen) | log(p_{n+m}/p_n) min (p_n > 10^6) | plancher compile log(1+3m/p_n) au meme n |
|---|---|---|---|---|---|
| 12 | 42 / 188.9 / 464 | 36 | 0.222 | 3.637e-06 | 1.871e-06 |
| 24 | 98 / 377.8 / 746 | 72 | 0.259 | 9.697e-06 | 3.636e-06 |
| 36 | 162 / 566.7 / 1004 | 108 | 0.286 | 1.868e-05 | 5.512e-06 |
| 100 | 558 / 1574.1 / 2210 | 300 | 0.355 | 6.750e-05 | 1.585e-05 |
| 1000 | 7932 / 15743.4 / 17768 | 3000 | 0.504 | 8.091e-04 | 1.516e-04 |
| 10000 | 104756 / 157595.7 / 170028 | 30000 | 0.666 | 8.408e-03 | 1.514e-03 |
| 100000 | 1299758 / 1583661.1 / 1678264 | 300000 | 0.831 | 8.762e-02 | 1.624e-02 |
- [PASS] p_{n+m} − p_n ≥ 3m (m pair, p_n > 3) sur tous les premiers <= 2·10^7 (controle du theoreme compile)

Plus grand ecart sous 2·10^7 : 180 (apres 17051707), alors que la suite compilee `(m+1)! + i` le
garantit seulement pour des entiers de taille factorielle : existence demontree, frequence non.

### Le theoreme qui relie la progression premiere aux contacts

Registre de passage et Abel (`passage_ledger`, `grammar_kinematics_abel`, `window_abel_all_sameHeight`) : la progression
premiere entre dans une Tour par la PHASE `ΔΘ = T·log(p_{j+1}/p_j)`, nombre de demi-tours `ΔΘ/π` traverses par le premier
partage ; elle est strictement positive A HAUTEUR CONSTANTE (`sameHeight_phase_progress`). Aucun theoreme du depot ne relie
cette progression a une contraction du pas : la contraction est `T_e/T_l` (`towerPitch_ratio`), fonction de la hauteur seule.

| zeros | m | demi-tours traverses par les premiers `T_n log(p_{n+m}/p_n)/π` min / moy | avance de hauteur garantie par Rosser, moy | avance observee moy |
|---|---|---|---|---|
| 300 | 12 | 5.85 / 10.10 | 11.73 | 20.71 |
| 300 | 24 | 13.37 / 18.86 | 31.45 | 40.93 |
| 300 | 36 | 17.98 / 26.74 | 50.58 | 60.90 |
| 5000 | 12 | 2.31 / 5.67 | 6.43 | 13.00 |
| 5000 | 24 | 6.71 / 11.21 | 19.35 | 25.96 |
| 5000 | 36 | 10.82 / 16.67 | 32.20 | 38.88 |

### Interdit-elle les passages OFF a hauteur constante, ou borne-t-elle leur frequence ?

Test : on insere une paire a hauteur constante (sections 8–9) et l'on recalcule les rangs. La progression premiere de la
fenetre est inchangee en loi (fonction du rang seul, `pointed_primes_rank_only`) ; la phase traversee sur le passage de meme
hauteur vaut `T log(p_{r+2}/p_{r+1}) > 0`, exactement comme sur un passage ou la hauteur avance. La rarefaction premiere
n'interdit donc rien et ne borne aucune frequence. La frequence est bornee par le COMPTAGE seul : au plus ⌊2E(T)⌋ points par
hauteur, donc au plus ⌊2E(T)⌋ − 1 passages de meme hauteur consecutifs, et dans toute fenetre de m ≥ m*(T) transitions au
moins un passage ou la hauteur avance (section 4).

| T | ⌊2E(T)⌋ (points max par hauteur) | passages de meme hauteur consecutifs max | m*(T) |
|---|---|---|---|
| 100 | 5 | 4 | 5 |
| 543.086 | 6 | 5 | 6 |
| 5448.39 | 7 | 6 | 7 |
| 100000 | 8 | 7 | 8 |
| 1e+08 | 10 | 9 | 10 |

## 10. Verdict

- Largeur reellement predictible : `ℓ = π/T` (identite) ; sans la cible, a `π/L − π/U` pres par le comptage (≈ 4E espacements).
- Borne venant du comptage : encadrement de `T_n` (Rosser inverse) ; contraction garantie seulement par fenetre de
  `m ≥ m*(T) ≈ 2E(T)` transitions ; aucune sur un passage.
- Borne supplementaire venant de l'enroulement : AUCUNE sur la largeur (la contraction du pas EST l'avance de hauteur) ;
  l'enroulement donne l'ordre des contacts a partir d'un indice `T_e/(2ΔT)`, et a tout indice des que `ΔT ≥ 1/(π + arctan T)`,
  pour toutes parties reelles.
- Phase, donc β : contrainte a la bande `]arctan T, π/2[` (largeur `< 1/T`) independamment de RH ; `β` reste libre dans
  `]0, 1[` (`]0, 1/2]` a l'arrivee d'un passage ou la hauteur avance). Aucune contrainte acquise ne fixe `β = 1/2`.
- Rarefaction premiere : progression des premiers compilee (`3m`, plancher log, suites sans premier) ; elle n'entre dans les
  Tours que par la phase, a hauteur constante comprise ; elle n'interdit pas les passages de meme hauteur et n'en borne pas la
  frequence ; seul le comptage la borne.
- Fenetre OFF : la region conjointe des contraintes acquises est NON VIDE pour tout `d ∈ ]0, 1/2[` (Lean :
  `offWindow_parameters_feasible`) ; seul le comptage certifie exact (externe, sous la coupure) la vide.

Controles : 12/12 PASS ; duree 5.5 s.
