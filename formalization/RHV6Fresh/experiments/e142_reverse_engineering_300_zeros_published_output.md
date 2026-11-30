# E142 numérique — rétro-ingénierie des 300 premiers zéros

Données : 300 hauteurs publiées (Odlyzko), premiers p_1..p_301. Variables de Tour : φ = arctan(2T), X_T(q) = T·log q − φ. Toutes les hauteurs des données sont en ligne : le résidu de changement lu vaut 0 sur les 299 passages ; la question est ce qui le prédit.

## 1. Balayage aveugle : grammaire première et Tour contre le pas de hauteur

| variable (départ) | corr. avec le pas normalisé ΔT/esp. | p (permutation) | corr. avec l'écart au rang de l'arrivée | p |
|---|---|---|---|---|
| écart g_n = p_{n+1} − p_n | -0.036 | 0.538 | -0.007 | 0.897 |
| g_n mod 6 | -0.024 | 0.694 | +0.027 | 0.641 |
| log(p_{n+1}/p_n) | -0.046 | 0.430 | +0.006 | 0.921 |
| T_n·log(p_{n+1}/p_n) | -0.060 | 0.297 | +0.006 | 0.929 |
| u = frac(X(p_min)/π) | +0.015 | 0.787 | +0.068 | 0.226 |
| cos X(p_min) | +0.101 | 0.075 | +0.098 | 0.098 |
| sin X(p_min) | -0.009 | 0.875 | -0.055 | 0.348 |
| cos X(Occ) | +0.018 | 0.745 | +0.005 | 0.920 |
| sin X(Occ) | -0.053 | 0.362 | -0.091 | 0.132 |

Lecture : seuil 0,05 corrigé pour 18 tests = 0,003.

## 2. Formule 1 — le rang donne la hauteur (terme n = 1)

Formule : θ(T̂_n) = (n − 3/2)·π, θ(T) = (T/2)·log(T/2π) − T/2 − π/8 + 1/(48T). C'est le changement de signe du seul terme n = 1 de la somme, 2·cos θ(T).

- erreur (T_n − T̂_n) en espacements moyens : moyenne -0.001, écart-type 0.239, max |.| 0.646
- |écart au rang| < 1/2 (loi de Gram) : 293/300 ; < 1 : 300/300

## 3. Formule 2 — relation tangentielle des hauteurs (entiers ≤ √(T/2π))

Avec C_N(T) = Σ_{n≤N} n^{-1/2}·cos(T log n), S_N(T) = Σ_{n≤N} n^{-1/2}·sin(T log n), N = ⌊√(T/2π)⌋ :

    membre en ligne à la hauteur T  ⟺  C_N·cos θ(T) + S_N·sin θ(T) + reste = 0  ⟺  tan θ(T) = −C_N(T)/S_N(T) (au reste près)

En variables de Tour : T·log n = X_T(n) + φ(T), tan φ = 2T ; la somme est Σ n^{-1/2}·cos(X_T(n) − κ(T)), κ = θ − φ. Pour T ≤ 542, N ≤ 9 : seuls les entiers 1..9 (premiers 2, 3, 5, 7) entrent.

| termes retenus | racines trouvées dans [10, 543] | appariées aux 300 | erreur médiane (esp.) | erreur max (esp.) |
|---|---|---|---|---|
| n ≤ 1 (troncature fixe) | 300 | 300 | 1.70e-01 | 6.46e-01 |
| n ≤ 2 (troncature fixe) | 300 | 300 | 1.44e-01 | 5.31e-01 |
| n ≤ 3 (troncature fixe) | 262 | 263 | 1.28e-01 | 1.68e+00 |
| n ≤ 5 (troncature fixe) | 256 | 256 | 1.04e-01 | 2.26e+00 |
| n ≤ 7 (troncature fixe) | 254 | 254 | 8.00e-02 | 2.61e+00 |
| n ≤ N(T), sans reste | 296 | 296 | 4.14e-02 | 1.51e+00 |
| n ≤ N(T) + premier terme du reste | 300 | 300 | 8.60e-05 | 1.66e-03 |

Prédicteur du successeur (hauteur) : depuis T_n, la racine suivante de la formule 2 avec reste. 299/299 passages, erreur absolue médiane 1.39e-04, max 7.54e-03.

## 4. Formule 3 — les poids exacts Λ(x) dans les positions (moyenne sur les membres)

Motif détecté : pour x entier fixé, la moyenne sur les 300 membres de cos(T_n·log x) n'est pas nulle quand x est une puissance de premier. Formule (Landau, 1911, littérature) : Σ_{T_n ≤ T} x^{ρ_n} = −(T/2π)·Λ(x) + O(log T), soit en ligne

    moyenne_n cos(T_n log x) ≈ −(T/(2π·N))·Λ(x)/√x,   T/(2π·N) = 0.2875,   moyenne_n sin(T_n log x) ≈ 0

| x | Λ(x) | cos mesuré | cos prédit | sin mesuré |
|---|---|---|---|---|
| 2 | 0.693 | -0.1414 | -0.1409 | -0.0041 |
| 3 | 1.099 | -0.1809 | -0.1823 | -0.0023 |
| 4 | 0.693 | -0.0989 | -0.0996 | +0.0012 |
| 5 | 1.609 | -0.2046 | -0.2069 | -0.0020 |
| 6 | 0.000 | +0.0036 | -0.0000 | +0.0012 |
| 7 | 1.946 | -0.2070 | -0.2114 | +0.0021 |
| 8 | 0.693 | -0.0663 | -0.0704 | -0.0045 |
| 9 | 1.099 | -0.1003 | -0.1053 | -0.0000 |
| 10 | 0.000 | +0.0023 | -0.0000 | +0.0036 |
| 11 | 2.398 | -0.2043 | -0.2078 | +0.0031 |
| 12 | 0.000 | +0.0089 | -0.0000 | -0.0092 |
| 13 | 2.565 | -0.2003 | -0.2045 | -0.0043 |
| 14 | 0.000 | +0.0062 | -0.0000 | -0.0067 |
| 15 | 0.000 | +0.0085 | -0.0000 | +0.0008 |
| 16 | 0.693 | -0.0485 | -0.0498 | +0.0059 |
| 17 | 2.833 | -0.1925 | -0.1975 | +0.0020 |
| 19 | 2.944 | -0.1840 | -0.1942 | -0.0015 |
| 23 | 3.135 | -0.1826 | -0.1879 | -0.0027 |
| 25 | 1.609 | -0.0839 | -0.0925 | -0.0004 |
| 27 | 1.099 | -0.0536 | -0.0608 | -0.0014 |
| 29 | 3.367 | -0.1682 | -0.1797 | +0.0033 |
| 31 | 3.434 | -0.1622 | -0.1773 | -0.0009 |
| 32 | 0.693 | -0.0138 | -0.0352 | -0.0145 |
| 37 | 3.611 | -0.1626 | -0.1706 | +0.0003 |

- corrélation mesuré/prédit sur x = 2..40 : +0.998
- puissances de premiers (19) : moyenne mesurée -0.1398, prédite -0.1460
- autres entiers (20) : moyenne mesurée +0.0081, écart-type 0.0053 (bruit attendu 1/√(2N) = 0.0408)
- en variables de Tour, moyenne de sin X_n(x) pour x = 2, 3, 4, 5, 7 : +0.141, +0.181, +0.099, +0.205, +0.207 (cos(T log x) = −sin X à 1/(2T) près : les puissances de premiers sont décalées vers le milieu de cellule)
- position de l'occurrence propre : longueur résultante de e^(iX_n(p_n)) = 0.036 (p ≈ 0.68), de e^(iX_n(p_(n+1))) = 0.083 (p ≈ 0.12)

## 5. Prédicteur du changement : comptage contre changements de signe

D̂ sur un intervalle de hauteurs = (nombre de membres comptés par le principe de l'argument) − (changements de signe de la fonction réelle sur la ligne). Aucune lecture de β : le comptage lit la fonction sur un contour, les changements de signe lisent la formule 2. Intervalles choisis sans les zéros : points de Gram θ(g_m) = m·π.

- intervalles de Gram : 300 ; membres comptés : 300 ; changements de signe : 300
- intervalles à 1 membre : 286, à 0 : 7, à 2 : 7, à ≥ 3 : 0
- D̂ = 0 sur 300/300 intervalles ; max |D̂| = 0
- intervalles où la loi de Gram manque (indice m de [g_m, g_(m+1))) : [125, 126, 133, 134, 194, 195, 210, 211, 231, 232, 253, 254, 287, 288] ; D̂ y vaut [0]

- contrôle, fonction fixe sans premiers, hauteurs ]0.5, 1.5] : membres 1, changements de signe 1, D̂ = 0
- contrôle, fonction fixe sans premiers, hauteurs ]1.5, 2.5] : membres 2, changements de signe 0, D̂ = 2

## 6. Bilan

| formule | lit | prédit | portée |
|---|---|---|---|
| 1. θ(T̂_n) = (n − 3/2)π | le rang seul | la hauteur à une fraction d'espacement | approchée ; c'est le terme n = 1 |
| 2. tan θ(T) = −C_N(T)/S_N(T) + reste | les entiers ≤ √(T/2π), donc les premiers ≤ √(T/2π) | la hauteur du successeur en ligne | exacte au reste près ; une seule équation réelle : elle ne peut produire que des membres en ligne |
| 3. moyenne cos(T_n log x) = −c·Λ(x)/√x | le poids exact Λ(x) | le biais des positions des puissances de premiers | collective (moyenne sur les membres), pas un membre isolé |
| 4. D̂ = comptage − changements de signe | la fonction sur un contour et sur la ligne | le résidu de changement, sans lire β | exacte pour toute fonction réelle sur la ligne (elle se déclenche dans le contrôle) ; nulle sur les 300 intervalles ; nulle à toute hauteur ⟹ cible |

Ce que les données ne montrent pas : une formule qui donne D̂ = 0 à toute hauteur. La formule 2 localise chaque membre en ligne ; qu'elle les localise tous est l'égalité du comptage et des changements de signe, vérifiée ici intervalle par intervalle, non démontrée en général.
