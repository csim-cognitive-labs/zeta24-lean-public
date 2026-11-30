# E176 -- inversion tangentielle autour de 2 et 3

python-flint 0.9.0 ; numpy 2.5.3. Aucune valeur publiee de hauteur n'est utilisee avant la section 4.

## 0. Definitions exactes du depot (relevees dans le code)

| objet | definition Lean | fichier |
|---|---|---|
| phase | `arctan(T/β)` (∈ ]0, π/2[ pour β > 0) | `towerMotion_phase`, `Terminal/TowerWinding.lean` (`windingContact`) |
| contactMinusAt z k | `C_k = exp((φ + kπ)/T)` | `Tower/Incidences.lean` |
| contactPlusAt z k | `C_{k+1}` | `Tower/Incidences.lean` |
| authenticContact | ABSENT du code courant (grep) | -- |
| pivot / cellule | `k = ⌈(T log q − φ)/π⌉ − 1`, cellule `(C_k, C_{k+1}]` | `pivotCoordinate`, `Direct/PivotCell.lean` |
| pivotCell z | cellule de `p_min(z)` | `Direct/PivotCell.lean` |
| Occ (occurrence) | `p_{n(z)}`, n(z) = membres superieurs strictement plus bas | `CleanTerminal.lean` |
| expectedMinimumPrime | `p_{n(z)+1}` | `Grammar/ExpectedMinimum.lean` |
| countedPrime | dernier premier `≤ C⁺` | `Direct/StateCount.lean` |

Trois relations distinctes, jamais confondues ici :
- PREMIER DANS UNE CELLULE : `C_k < q ≤ C_{k+1}` ; vrai pour tout q > 0 et un unique k ∈ ℤ, pour TOUTE (β, T) (compile :
  `every_real_in_unique_cell`, `Terminal/TangentialInversion.lean`) ;
- PREMIER EGAL A UN CONTACT : `q = C_k` ; une equation, qui fixe β en fonction de T (compile : `contact_eq_iff_radial`) ;
- PREMIER ASSOCIE PAR LE RANG : `Occ = p_{n}`, `p_min = p_{n+1}` ; fonction du rang seul, aucune donnee de Tour.

## 1. Balayage des cellules k = 0..50 contenant 2 et 3, contacts produits depuis (β, T) seuls

Grille : β ∈ {0.005, …, 0.995} (199 valeurs), T ∈ {0.01, …, 240} (pas 0.01, 24000 valeurs) : 4776000 points.
k est LU par la regle du pivot sur les contacts produits depuis (β, T) ; il n'est pas une donnee ajoutee.

- 2 dans une cellule d'indice 0..50 : 4607838 points (96.48 %) ; 3 : 2912597 (60.98 %).
- k < 0 (C_0 ≥ q) : 2 -> 37021 points, tous a T < 2.26 ; 3 -> 17877 points, tous a T < 1.42.
- k > 50 : 2 -> T > 233.42 ; 3 -> T > 147.27.
- [PASS] chaque point de la grille place 2 et 3 dans exactement une cellule (aucun trou, aucun recouvrement)

Extrait (liste complete : `data/e176_scan_cells.csv`, 102 lignes) :

| q | k | points | aire (β·T) | T min (β ∈ ]0,1[) | T max | intervalle exact à β = 1/2 |
|---|---|---|---|---|---|---|
| 2 | 0 | 96021 | 4.8011 | 1.35 | 6.79 | ]1.8938, 6.6909] |
| 2 | 1 | 91068 | 4.5534 | 6.59 | 11.33 | ]6.6909, 11.2669] |
| 2 | 2 | 90563 | 4.5282 | 11.21 | 15.86 | ]11.2669, 15.8177] |
| 2 | 3 | 90395 | 4.5198 | 15.78 | 20.39 | ]15.8177, 20.3602] |
| 2 | 4 | 90326 | 4.5163 | 20.33 | 24.92 | ]20.3602, 24.8990] |
| 2 | 5 | 90278 | 4.5139 | 24.88 | 29.46 | ]24.8990, 29.4358] |
| 2 | 6 | 90263 | 4.5132 | 29.42 | 33.99 | ]29.4358, 33.9715] |
| 2 | 10 | 90217 | 4.5109 | 47.56 | 52.12 | ]47.5746, 52.1083] |
| 2 | 25 | 90189 | 4.5095 | 115.57 | 120.10 | ]115.5689, 120.1015] |
| 2 | 50 | 90214 | 4.5107 | 228.88 | 233.41 | ]228.8810, 233.4135] |
| 3 | 0 | 65221 | 3.2611 | 0.01 | 4.28 | ]1.0122, 4.1811] |
| 3 | 1 | 57790 | 2.8895 | 4.08 | 7.14 | ]4.1811, 7.0849] |
| 3 | 2 | 57273 | 2.8637 | 7.03 | 10.00 | ]7.0849, 9.9630] |
| 3 | 3 | 57111 | 2.8556 | 9.92 | 12.86 | ]9.9630, 12.8328] |
| 3 | 4 | 57037 | 2.8519 | 12.80 | 15.72 | ]12.8328, 15.6988] |
| 3 | 5 | 56995 | 2.8498 | 15.68 | 18.58 | ]15.6988, 18.5629] |
| 3 | 6 | 56970 | 2.8485 | 18.54 | 21.44 | ]18.5629, 21.4258] |
| 3 | 10 | 56935 | 2.8468 | 30.00 | 32.88 | ]30.0106, 32.8716] |
| 3 | 25 | 56913 | 2.8457 | 72.91 | 75.77 | ]72.9136, 75.7734] |
| 3 | 50 | 56914 | 2.8457 | 144.41 | 147.26 | ]144.4067, 147.2664] |

- [PASS] chaque k = 0..50 est realise pour q = 2 et pour q = 3 (102 bandes non vides)
- [PASS] a β = 1/2, la largeur en T d'une bande tend vers π/log q (bandes regulieres, aucune selection) -- ecart max 1.020e-02
- 2 et 3 dans la MEME cellule : 71800 points (1.503 %), tous a T ≤ 7.14 (il faut π/T ≥ log(3/2), soit T ≤ π/log 1.5 = 7.748).

## 2. Premier EGAL a un contact : fenetres de hauteur, et les deux premiers a la fois

`q = C_j` ⟺ `T log q − jπ = arctan(T/β)` ∈ ]0, π/2[ ; alors `β = T·cot(T log q)` (branche fixee par j). β ∈ ]0, 1[ ⟺
`arctan T < T log q − jπ < π/2`. Fenetre de hauteur de largeur ≈ 1/(T² log q) par indice : condition MINCE.

- q = 2 : 52 fenetres sous T = 240, mesure totale 2.1771 (soit 0.907 % de ]0, 240]) ; premieres : j=0: ]1.3426, 2.2662[, j=1: ]6.5810, 6.7985[, j=2: ]11.2025, 11.3309[, j=3: ]15.7719, 15.8633[
- q = 3 : 51 fenetres sous T = 240, mesure totale 1.2559 (soit 0.523 % de ]0, 240]) ; premieres : j=1: ]4.0701, 4.2894[, j=2: ]7.0202, 7.1490[, j=3: ]9.9171, 10.0086[, j=4: ]12.7972, 12.8682[

Les deux premiers a la fois, `2 = C_j`, `3 = C_{j+m}` : `T = mπ/log(3/2)`, puis β depuis la branche de 2 :

| m | T = mπ/log 1.5 | T log 2 mod π | branche ]0, π/2[ ? | β | β ∈ ]0,1[ ? | |ζ(β + iT)| (boule Arb) |
|---|---|---|---|---|---|---|
| 1 | 7.748121 | 2.228995 | non (β < 0) | -- | -- | -- |
| 2 | 15.496242 | 1.316398 | oui | 4.029519 | non | [0.981772 +/- 2.78e-7] |
| 3 | 23.244363 | 0.403801 | oui | 54.400648 | non | [1.00000 +/- 3e-11] |
| 4 | 30.992483 | 2.632797 | non (β < 0) | -- | -- | -- |
| 5 | 38.740604 | 1.720199 | non (β < 0) | -- | -- | -- |
| 6 | 46.488725 | 0.807602 | oui | 44.468774 | non | [1.00000 +/- 2e-10] |
| 7 | 54.236846 | 3.036598 | non (β < 0) | -- | -- | -- |
| 8 | 61.984967 | 2.124000 | non (β < 0) | -- | -- | -- |
| 9 | 69.733088 | 1.211403 | oui | 26.199427 | non | [1.00000 +/- 4.59e-9] |
| 10 | 77.481208 | 0.298806 | oui | 251.539079 | non | [1.00000 +/- 3e-11] |
| 11 | 85.229329 | 2.527801 | non (β < 0) | -- | -- | -- |
| 12 | 92.977450 | 1.615204 | non (β < 0) | -- | -- | -- |
| 13 | 100.725571 | 0.702607 | oui | 118.954811 | non | [1.00000 +/- 1e-10] |
| 14 | 108.473692 | 2.931603 | non (β < 0) | -- | -- | -- |
| 15 | 116.221813 | 2.019005 | non (β < 0) | -- | -- | -- |
| 16 | 123.969933 | 1.106408 | oui | 62.099765 | non | [1.00000 +/- 3e-11] |
| 17 | 131.718054 | 0.193811 | oui | 671.090342 | non | [1.00000 +/- 3e-11] |
| 18 | 139.466175 | 2.422806 | non (β < 0) | -- | -- | -- |
| 19 | 147.214296 | 1.510209 | oui | 8.930213 | non | [1.00012 +/- 1.45e-6] |
| 20 | 154.962417 | 0.597612 | oui | 227.672658 | non | [1.00000 +/- 3e-11] |
| 21 | 162.710538 | 2.826608 | non (β < 0) | -- | -- | -- |
| 22 | 170.458658 | 1.914010 | non (β < 0) | -- | -- | -- |
| 23 | 178.206779 | 1.001413 | oui | 114.069924 | non | [1.00000 +/- 3e-11] |
| 24 | 185.954900 | 0.088816 | oui | 2088.202682 | non | [1.00000 +/- 3e-11] |
| 25 | 193.703021 | 2.317811 | non (β < 0) | -- | -- | -- |
| 26 | 201.451142 | 1.405214 | oui | 33.664939 | non | [1.00000 +/- 2e-10] |
| 27 | 209.199263 | 0.492617 | oui | 389.748562 | non | [1.00000 +/- 3e-11] |
| 28 | 216.947383 | 2.721612 | non (β < 0) | -- | -- | -- |
| 29 | 224.695504 | 1.809015 | non (β < 0) | -- | -- | -- |
| 30 | 232.443625 | 0.896418 | oui | 185.816674 | non | [1.00000 +/- 3e-11] |

- [PASS] aucune configuration « 2 et 3 tous deux contacts » n'a β ∈ ]0,1[ sous T = 240, et aucune n'est un zero (boule de |ζ| > 0)
Configurations a β ∈ ]0,1[ : 0 (toutes les branches valides donnent β > 1, hors de la bande) ; |ζ| certifie non nul en chacune.

## 3. Inversion `T = π/log(C⁺/C⁻)`, `β = T·cot(T log C⁻)` : validite, branche, recontrole de l'indice

Test d'aller-retour sur des (β, T) ARBITRAIRES de la grille (aucun zero) : contacts produits, puis inversion en Arb.
- [PASS] 400 allers-retours (β, T, k) -> (C_k, C_{k+1}) -> (β, T) exacts en Arb, branche et contact indexe recontroles

Pourquoi l'invariance de la cotangente ne suffit pas : `cot(x + jπ) = cot x` rend LE MEME β pour tout decalage d'indice ;
seule l'egalite `C_k = exp((arctan(T/β) + kπ)/T)` avec le k LU fixe le contact. Contre-exemples :
- indice 7+(-1) : meme β, meme T, contact reconstruit [1.974120345 +/- 8.81e-11] ≠ [2.192062013 +/- 3.11e-11] (facteur e^(-1π/T)).
- indice 7+(1) : meme β, meme T, contact reconstruit [2.434064307 +/- 2.90e-10] ≠ [2.192062013 +/- 3.11e-11] (facteur e^(1π/T)).
- branche hors ]0, π/2[ (T log C⁻ ≡ 3π/4 mod π) : β = T cot = [21.897729 +/- 2.71e-8] < 0, invalide.

Si seul q est ENCADRE (q ∈ (C⁻, C⁺]), C⁻ et C⁺ ne sont pas connus : l'inversion rend une REGION, pas un point.
Exemple du contact attendu grossier : C⁻ ∈ ]Occ, p_min[ = ]2, 3[ et C⁺ ∈ [p_min, p_next[ = [3, 5[ pour la cellule de 3 :
  2826897 points de grille (59.19 %), T de 4.76 a 147.26, β sur tout ]0,1[ (199/199 valeurs).

## 4. Filtres appliques SEPAREMENT, puis condition analytique et certification independante de RH

(a) Comptage de Turing (`arb.zeta_nzeros`, multiplicite, bande 0 < Re < 1) : N(14) = 0, N(15) = 1.0000000000000000000000000000000000000000000000.
- [PASS] N(14) = 0 et N(15) = 1 (Turing)
(b) Methode independante (Backlund, formule exacte de Riemann-von Mangoldt, sans flint.zeta_nzeros) :
    N(T) = θ(T)/π + 1 + S(T) ; si Re ζ(σ + iT) ≠ 0 pour σ ∈ [1/2, 2] (et Re ζ ≥ 2 − ζ(2) > 0 pour σ ≥ 2), alors |S(T)| < 1/2.
    T = 14.0 : Re ζ(σ + iT) certifie > 0 sur [1/2, 2] (4000 boules) ; θ/π + 1 = [0.4324698021 +/- 1.01e-12] ; entier compatible : [0]
    T = 15.0 : Re ζ(σ + iT) certifie > 0 sur [1/2, 2] (4000 boules) ; θ/π + 1 = [0.5655034014 +/- 4.73e-11] ; entier compatible : [1]
- [PASS] Backlund : N(14) = 0 et N(15) = 1, independamment de zeta_nzeros
- [PASS] changement de signe certifie de Z sur [14.1, 14.2] -- Z(14.1) = [-0.027463168 +/- 2.32e-10], Z(14.2) = [0.052045272 +/- 2.85e-10]
(c) Racine isolee par changement de signe : T₁ ∈ [14.13472514173469 +/- 5.52e-15] ; avec N(15) = 1 c'est l'UNIQUE zero de 0 < Im ≤ 15,
    il est simple et sur la ligne (un zero d'ordre impair sur la ligne + total 1 avec multiplicite).
(d) Une petite valeur ne certifie rien : |ζ(1/2 + 14.134725 i)| = [1.12418e-7 +/- 3.51e-13] est une boule NON NULLE (pas une racine) ;
    le certificat est (changement de signe) + (comptage total).

### Amorce certifiee : les trois premiers zeros, separement (certificat EXTERNE, Arb ; aucune preuve Lean)

Quatre coupures c_0 < c_1 < c_2 < c_3 choisies parmi des candidats ; chacune doit passer (i) Turing (`arb.zeta_nzeros`) et
(ii) Backlund (Re ζ(σ + ic) certifie de signe constant > 0 sur [1/2, 2], puis N(c) = unique entier de ]θ(c)/π + 1/2, θ(c)/π + 3/2[) ;
puis Z change de signe (certifie) sur chacun des trois intervalles [c_{i-1}, c_i].

- c_0 = 14.0 : Turing N = 0 ; Backlund : Re ζ(σ + i·14.0) > 0 sur [1/2, 2] (4000 boules), θ/π + 1 = [0.4324698021 +/- 1.01e-12] -> N = 0
- c_1 = 17.0 : Turing N = 1 ; Backlund : Re ζ(σ + i·17.0) > 0 sur [1/2, 2] (4000 boules), θ/π + 1 = [0.8627718386 +/- 4.88e-11] -> N = 1
- c_2 = 23.0 : Turing N = 2 ; Backlund : Re ζ(σ + i·23.0) > 0 sur [1/2, 2] (4000 boules), θ/π + 1 = [1.964734887 +/- 3.71e-10] -> N = 2
- c_3 = 28.0 : Turing N = 3 ; Backlund : Re ζ(σ + i·28.0) > 0 sur [1/2, 2] (4000 boules), θ/π + 1 = [3.078127228 +/- 4.19e-10] -> N = 3
- [PASS] quatre coupures certifiees, comptage total (bande critique, multiplicite) 0, 1, 2, 3 par DEUX methodes
- intervalle [14.0, 17.0] : Z(14.0) = [-0.10562627 +/- 2.23e-9], Z(17.0) = [2.1427122 +/- 1.70e-8] ; changement de signe certifie ; racine isolee T_1 ∈ [14.1347251417347 +/- 1.16e-14]
- [PASS] changement de signe certifie de Z sur [c_0, c_1]
- intervalle [17.0, 23.0] : Z(17.0) = [2.1427122 +/- 1.70e-8], Z(23.0) = [-1.4546250 +/- 2.65e-8] ; changement de signe certifie ; racine isolee T_2 ∈ [21.0220396387716 +/- 4.76e-14]
- [PASS] changement de signe certifie de Z sur [c_1, c_2]
- intervalle [23.0, 28.0] : Z(23.0) = [-1.4546250 +/- 2.65e-8], Z(28.0) = [2.8089374 +/- 4.25e-8] ; changement de signe certifie ; racine isolee T_3 ∈ [25.0108575801457 +/- 1.78e-14]
- [PASS] changement de signe certifie de Z sur [c_2, c_3]

Lecture (ce que l'egalite comptage total = racines ON etablit, sous c_3 seulement) : N(c_i) − N(c_{i−1}) = 1 et au moins une
racine d'ordre IMPAIR sur la ligne dans ]c_{i−1}, c_i[ ; donc exactement un zero (avec multiplicite) dans la tranche, et c'est
cette racine : elle est SIMPLE et ON ; aucun zero hors ligne avant le premier (N(c_0) = 0 et tranche 1 epuisee) ; aucun ne
s'intercale ; aucun autre zero ne partage leurs hauteurs (un second point de meme hauteur porterait le compte de la tranche a 2).
Ce certificat est EXTERNE (Arb, arrondis sortants) ; il n'est pas une preuve Lean ; il ne dit rien au-dela de c_3 ni de la
transmission ON apres la troisieme racine.

Zeta 23 (lu, non integre) : `zeta_local_zero_count_explicit` majore N(t, t+1] par 5,4·10⁸·log(|t| + 3) (≈ 1.53e+09 en t = 14) : majorant explicite local, inutilisable ici ; la forme quadratique (trace, norme de
Frobenius, indice positif ; `lemmaR_tight_two`) ne produit que des proportions sur [T, 2T] au-dela d'un seuil non explicite : 
aucun certificat local supplementaire pour les trois premiers zeros ; sa proportion asymptotique ne remplace pas ce comptage exact.

- [PASS] region T ≤ 240 : N(240) = 102 (Turing) et 102 changements de signe certifies de Z : tous les zeros de la region sont sur la ligne et simples

### Tableau des filtres (grille du balayage, puis zeros certifies de la region)

| contrainte | candidats avant | candidats apres | ce qu'elle elimine reellement | statut Lean |
|---|---|---|---|---|
| domaine 0 < β < 1, 0 < T ≤ 240 | -- | 4776000 (grille) | -- | -- |
| geometrique : 2 et 3 dans des cellules d'indice 0..50 | 4776000 | 2893453 | T trop petit (C_0 ≥ q) ou trop grand (k > 50) ; aucune β | `every_real_in_unique_cell`, `contact_gt_one` [C] |
| selection canonique (regle du pivot) | 2893453 | 2893453 | rien : cellule unique pour toute (β, T) | `pivotCoordinate_unique` [C] |
| correspondance premiere (C⁻ > Occ = 2, C⁺ < p_next = 5 pour la cellule de p_min = 3) | 2893453 | 2826897 | les (β, T) dont la cellule de 3 contient aussi 2 ou atteint 5 ; region 2D restante | rang -> premier [C] ; fenetre : numerique |
| ζ(β + iT) = 0 (certifie : Turing + Backlund + changements de signe) | region continue | 102 points (1/2, T_n) | tout hors des zeros | non compile (Arb, hors Lean) |
| ζ = 0 ET correspondance premiere autour de 2 et 3 | 102 zeros | 51 zeros | les zeros dont la cellule de 3 deborde ]2, 5[ | numerique |

Zeros certifies de la region compatibles avec la cellule de 3 dans ]2, 5[ : 51 sur 102 (rangs : 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51) : la contrainte autour de 2 et 3 ne distingue PAS le premier zero.
- [PASS] le premier zero satisfait tous les filtres autour de 2 et 3
- [PASS] au moins un autre zero certifie satisfait les memes filtres (aucune selection du premier par 2 et 3)

## 5. Question d'amorce

Au premier zero (T₁ certifie ci-dessus, β = 1/2 certifie) : cellule de 3 = k = 4, C⁻ = 2.711959, C⁺ = 3.386957 ; 2 est dans la cellule k = 2.
- position de 2 dans la Tour du premier zero : [2.629878726 +/- 2.47e-10] (partie fractionnaire [0.629879 +/- 2.75e-7], ni 0 ni 1 : 2 n'est PAS un contact).
- position de 3 dans la Tour du premier zero : [4.454156565 +/- 6.70e-11] (partie fractionnaire [0.454157 +/- 4.36e-7], ni 0 ni 1 : 3 n'est PAS un contact).
- a la hauteur T₁, 2 serait un contact pour un β ∈ ]0,1[ ssi T₁ log 2 mod π ∈ ]arctan T₁, π/2[ : T₁ log 2 mod π = [0.37266692 +/- 7.87e-10] -> non.
- a la hauteur T₁, 3 serait un contact pour un β ∈ ]0,1[ ssi T₁ log 3 mod π ∈ ]arctan T₁, π/2[ : T₁ log 3 mod π = [2.9622121 +/- 2.33e-8] -> non.

Reponse : les contraintes autour de 2 et 3 RECONNAISSENT une cellule compatible ; elles ne SELECTIONNENT pas le premier zero :
- 2826897 points (β, T) de la grille et 51 zeros certifies les satisfont ;
- « 3 est le pivot » presuppose que le candidat est de rang 0 (n(z) = 0), donc qu'aucun zero n'est plus bas : c'est le comptage,
  pas la Tour, qui le donne. Utiliser le pivot 3 avant le comptage est CIRCULAIRE (rang suppose) ;
- la selection effective vient uniquement de ζ = 0 ET du comptage certifie (N(14) = 0, N(15) = 1, changement de signe), methodes
  independantes de RH ; la Tour ne fait ensuite que relire (β, T) par l'inversion, exactement (section 3).

| source de circularite possible | utilisee ici ? |
|---|---|
| rang du zero (pivot 3 = p_{n+1} avec n = 0) | seulement APRES le comptage certifie |
| hauteur publiee | non avant la section 4 (balayage et fenetres sans aucun zero) ; les hauteurs viennent de acb.zeta_zeros |
| statut ON | non suppose : certifie par changement de signe + comptage ; le balayage couvre β ∈ ]0,1[ |

## 6. Engagement et transmission : quatre questions separees

1. EXISTENCE DU PREMIER ON : certifiee (section 4), hors Lean, independante de RH.
2. ENGAGEMENT D'UNE PROPRIETE : les proprietes lues par l'inversion au premier zero sont (β, T) eux-memes ; aucune autre
   grandeur de Tour n'est acquise. Candidates testees sur les zeros certifies de la region :
   - position de p_min dans sa cellule (rangs 1..15) : min 0.054, max 0.998 : NON conservee ;
   - fenetre de branche ]arctan T, π/2[ : vraie pour TOUT β ∈ ]0,1[ (compile : `radial_lt_one_iff_branch`), ne lit pas β = 1/2 ;
   - β = 1/2 lui-meme : c'est la propriete a transmettre, pas une propriete acquise par la Tour.
3. CONSERVATION : aucune loi de transport (β_e, T_e) -> (β_l, T_l) n'est derivee ; l'inversion de l lit SEULEMENT les contacts
   de l (compile : `inversion_reads_own_contacts`) ; deux racines successives ne sont pas une racine deplacee.
4. EXCLUSION DU PROCHAIN OFF : sous la coupure, par le comptage certifie (E174) ; au-dela, rien (ouvert, but du build).

## 7. Bornes attribuees a Rosser : derivation explicite

Enonce cite (Rosser 1941, theoreme 19 ; litterature, NI Lean NI Arb) : pour T ≥ 2,
|N(T) − F(T)| < E(T), F(T) = (T/2π) log(T/2π) − T/2π + 7/8, E(T) = 0.137 log T + 0.443 log log T + 1.588,
N(T) = nombre de zeros 0 < Re s < 1, 0 < Im s ≤ T, AVEC multiplicite (convention de Rosser ; a une ordonnee de zero, la
valeur moyenne des limites a gauche et a droite ; F et E continues, donc la borne vaut aussi aux limites N(T±0) avec ≤).

Derivations (aucune autre hypothese ; F'(t) = log(t/2π)/2π croissante pour t > 2π) :
- FIBRE : N(T₀+0) − N(T₀−0) ≤ (F(T₀) + E(T₀)) − (F(T₀) − E(T₀)) = 2E(T₀) : points (avec multiplicite) a la hauteur T₀
  ≤ 2E(T₀), donc ≤ ⌊2E(T₀)⌋ si 2E(T₀) n'est pas entier (inegalite large aux limites). T₀ ≥ 2.
- A (m transitions, m + 1 membres dans [a, b], 2 ≤ a) : m + 1 ≤ N(b+0) − N(a−0) ≤ F(b) − F(a) + E(a) + E(b)
  ≤ (b − a)·log(b/2π)/2π + E(a) + E(b) (b > 2π), d'ou b − a ≥ 2π(m + 1 − E(a) − E(b))/log(b/2π).
- B (aucun zero dans ]a, b[, 2π < a) : 0 = N(b−0) − N(a+0) ≥ F(b) − F(a) − E(a) − E(b) ≥ (b − a)·log(a/2π)/2π − E(a) − E(b),
  d'ou b − a ≤ 2π(E(a) + E(b))/log(a/2π).

| T | E(T) (boule Arb) | 2E(T) | ⌊2E⌋ certifie | ecart max B a T (b ≈ a) | observe (5000 zeros) |
|---|---|---|---|---|---|
| 100 | [2.895448890 +/- 2.87e-10] | [5.7908978 +/- 2.06e-8] | 5 | [13.1483 +/- 3.03e-5] | ecart max sur [0.8T, T] : 3.6828 |
| 543.0857 | [3.265896875 +/- 1.41e-10] | [6.5317938 +/- 4.98e-8] | 6 | [9.20316 +/- 2.20e-6] | ecart max sur [0.8T, T] : 2.8882 |
| 5448.3852 | [3.720010216 +/- 2.00e-10] | [7.4400204 +/- 3.24e-8] | 7 | [6.90993 +/- 2.07e-6] | ecart max sur [0.8T, T] : 2.2794 |

Statuts : borne DEMONTREE = le theoreme de Rosser (cite) et les trois derivations ci-dessus (algebre exacte) ; calcul CERTIFIE =
les colonnes Arb (arrondis sortants, constantes 0.137 / 0.443 / 1.588 lues comme decimales exactes) ; OBSERVE = la derniere colonne.

## 8. Bilan

15/15 PASS ; duree 4 s.
