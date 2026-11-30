# E078 — axe algébrique reconstruit par l'ensemble des zéros : A_Z(z) = inf{x : Π_Z(x) ≥ n(z)+1} (Odlyzko zeros1, 5 000 zéros publiés, β = 1/2)

Statut : VÉRIFICATION. Référence de score uniquement : k_ref = ⌊(T log p_{n+1} − φ)/π⌋ (= K_HIST 15/15). Aucun premier dans A_Z ; convention historique k = ⌊(T log A − φ)/π⌋ (Lean RHV2 : k_after = ⌊·⌋ + 1 = k_hist + 1).

## A. Contrôle des énoncés locaux de l'auteur (W_ρ(x) = x^ρ/ρ, W'_ρ(x) = x^{ρ−1})

- arg W'_ρ(C_k) ≡ φ (mod π) pour tout k : écart maximal 1.01e-12 sur 300 zéros × 5 rayons (k = 0, 1, 2, k_ref, k_ref+1). EXACT : tous les rayons coupent l'axe avec la même inclinaison locale φ.
- Z1 : φ = 1.535437 ; C_{k+1}/C_k = e^{π/T} = 1.248897 (auteur : 1.248897) ; |W(C_{k+1})|/|W(C_k)| = e^{βπ/T} = 1.117541 (auteur : 1.117541).
- Chaque traversée est la dilatée de la précédente (rapport e^{π/T} sur l'axe, e^{βπ/T} sur le module) : la géométrie locale d'une traversée ne distingue pas k. Concordant avec E076 P4 et E077 A.

## B. Reconstruction Π_N depuis les N premiers zéros et événement A_Z^{(N)}(z_n) = inf{x : Π_N(x) ≥ n+1}

- grille : u = log x ∈ [log 1.5, log 2400], pas 0.0001 (73779 points) ; termes de Möbius m ≤ 19 ; temps de reconstruction 10.5 s.
- contrôle Π_5000 aux milieux (p_i + p_{i+1})/2, i ≤ 301 : écart max à i = 0.0635 (reconstruction correcte du compteur jusqu'à 2 000).

| N zéros | T_N | k_Z = k_ref (300) | (15 hist.) | A_Z dans la cellule de p_{n+1} | max n avec k_Z = k_ref pour tout n' ≤ n | médiane |A_Z − p_{n+1}| |
|---|---|---|---|---|---|---|
| 25 | 88.8 | 155/300 | 8/15 | 155/300 | 2 | 3.438 |
| 50 | 143.1 | 188/300 | 10/15 | 188/300 | 2 | 2.620 |
| 100 | 236.5 | 199/300 | 12/15 | 199/300 | 2 | 2.604 |
| 150 | 318.9 | 212/300 | 12/15 | 212/300 | 2 | 2.136 |
| 200 | 396.4 | 220/300 | 13/15 | 220/300 | 2 | 2.128 |
| 300 | 541.8 | 217/300 | 13/15 | 217/300 | 2 | 2.098 |
| 400 | 679.7 | 228/300 | 13/15 | 228/300 | 2 | 1.822 |
| 500 | 811.2 | 240/300 | 14/15 | 240/300 | 2 | 1.550 |
| 700 | 1062.9 | 261/300 | 14/15 | 261/300 | 2 | 1.226 |
| 1000 | 1419.4 | 267/300 | 14/15 | 267/300 | 2 | 1.006 |
| 1500 | 1980.9 | 273/300 | 14/15 | 273/300 | 2 | 0.912 |
| 2000 | 2515.3 | 278/300 | 14/15 | 278/300 | 2 | 0.712 |
| 3000 | 3533.3 | 283/300 | 14/15 | 283/300 | 2 | 0.480 |
| 5000 | 5447.9 | 288/300 | 14/15 | 288/300 | 2 | 0.320 |

- N = 5000 : A_Z pour Z1 = 3.0010 (p_2 = 3), Z15 = 53.0187 (p_16 = 53), Z300 = 1993.7965 (p_301 = 1993) ; k_Z = 4, 81, 1309 ; k_ref = 4, 81, 1309.
- N = 5000 : zéros où k_Z ≠ k_ref : [3, 81, 97, 106, 116, 137, 161, 173, 217, 240, 262, 277]. Tous ont A_Z > p_{n+1} : l'événement inf{x : Π_N(x) ≥ n+1} est atteint en FIN de rampe (biais + largeur/2), et p_{n+1} est proche du bord C⁺ de sa cellule :

| n | p_{n+1} | C⁺_ref − p_{n+1} | A_Z − p_{n+1} | largeur de cellule |
|---|---|---|---|---|
| 3 | 7 | 0.0016 | 0.0025 | 0.826 |
| 81 | 421 | 0.1111 | 0.1391 | 6.483 |
| 97 | 521 | 0.1304 | 0.1709 | 7.032 |
| 106 | 587 | 0.0053 | 0.2063 | 7.415 |
| 116 | 643 | 0.0126 | 0.2291 | 7.619 |
| 137 | 787 | 0.1634 | 0.2960 | 8.255 |
| 161 | 953 | 0.0977 | 0.3252 | 8.848 |
| 173 | 1033 | 0.0582 | 0.4056 | 9.076 |
| 217 | 1361 | 0.2512 | 0.4944 | 10.094 |
| 240 | 1523 | 0.1669 | 0.5492 | 10.450 |
| 262 | 1669 | 0.1781 | 0.5368 | 10.703 |
| 277 | 1789 | 0.5870 | 0.6757 | 10.984 |

Variante centrée A_Z^c = inf{x : Π_N(x) ≥ n + ½} (milieu de la rampe) et loi d'erreur (médiane de |A − p_{n+1}|·T_N/p_{n+1} sur 300 zéros) :

| N zéros | T_N | k_Z^c = k_ref (300) | (15) | médiane |A_Z^c − p| | c (niveau n+1) | c (niveau n+½) |
|---|---|---|---|---|---|---|
| 25 | 88.8 | 226/300 | 13/15 | 1.5514 | 0.46 | 0.214 |
| 50 | 143.1 | 247/300 | 15/15 | 1.2092 | 0.59 | 0.238 |
| 100 | 236.5 | 259/300 | 15/15 | 0.5852 | 0.94 | 0.205 |
| 150 | 318.9 | 266/300 | 15/15 | 0.4664 | 1.16 | 0.194 |
| 200 | 396.4 | 277/300 | 15/15 | 0.3607 | 1.37 | 0.180 |
| 300 | 541.8 | 282/300 | 15/15 | 0.2328 | 1.81 | 0.174 |
| 400 | 679.7 | 281/300 | 15/15 | 0.2018 | 1.87 | 0.186 |
| 500 | 811.2 | 287/300 | 15/15 | 0.1447 | 1.76 | 0.146 |
| 700 | 1062.9 | 291/300 | 15/15 | 0.0730 | 1.84 | 0.107 |
| 1000 | 1419.4 | 297/300 | 15/15 | 0.0497 | 1.87 | 0.092 |
| 1500 | 1980.9 | 296/300 | 15/15 | 0.0240 | 1.95 | 0.061 |
| 2000 | 2515.3 | 298/300 | 15/15 | 0.0132 | 1.91 | 0.048 |
| 3000 | 3533.3 | 300/300 | 15/15 | 0.0094 | 1.97 | 0.040 |
| 5000 | 5447.9 | 299/300 | 15/15 | 0.0035 | 1.93 | 0.022 |

- Loi : |A_Z − p_{n+1}| ≈ c·p_{n+1}/T_N (c ≈ 1 pour le niveau n+1, biais de demi-rampe ; c ≪ 1 pour le niveau centré). k_Z = k_ref exige c·p/T_N < marge de p_{n+1} à son bord de cellule ; la marge est uniforme sur la cellule de largeur ≈ π p/T_n (E075), donc T_N nécessaire ≈ c·T_n/(π·U), U ∈ (0, 1) uniforme : non borné quand le premier s'approche d'un bord.

## C. Loi de résolution : combien de zéros (au-dessus de z) fixent l'entrée de z

- zéros dont k_Z est stable (= k_ref pour tout N ≥ N_min de l'échelle) : 288/300.
- N_min = 25 : 126 zéros ; N_min ≤ n(z) (zéros ≤ z suffisent) : 155 zéros ; N_min > n(z) : 133 zéros.

| n | T_n | p_{n+1} | k_ref | N_min | T_{N_min} | T_{N_min}/T_n | marge de p_{n+1} à sa cellule (min) |
|---|---|---|---|---|---|---|---|
| 1 | 14.13 | 3 | 4 | 25 | 88.8 | 6.28 | 0.288 |
| 2 | 21.02 | 5 | 10 | 25 | 88.8 | 4.22 | 0.203 |
| 5 | 32.94 | 13 | 26 | 25 | 88.8 | 2.70 | 0.480 |
| 10 | 49.77 | 31 | 53 | 200 | 396.4 | 7.96 | 0.177 |
| 15 | 65.11 | 53 | 81 | 100 | 236.5 | 3.63 | 0.538 |
| 20 | 77.14 | 73 | 104 | 150 | 318.9 | 4.13 | 0.422 |
| 30 | 101.32 | 127 | 155 | 100 | 236.5 | 2.33 | 1.072 |
| 50 | 143.11 | 233 | 247 | 300 | 541.8 | 3.79 | 0.937 |
| 75 | 192.03 | 383 | 363 | 25 | 88.8 | 0.46 | 0.428 |
| 100 | 236.52 | 547 | 474 | 50 | 143.1 | 0.61 | 1.089 |
| 150 | 318.85 | 877 | 687 | 25 | 88.8 | 0.28 | 2.381 |
| 200 | 396.38 | 1229 | 897 | 25 | 88.8 | 0.22 | 0.821 |
| 250 | 470.77 | 1597 | 1104 | 3000 | 3533.3 | 7.51 | 2.236 |
| 300 | 541.85 | 1993 | 1309 | 3000 | 3533.3 | 6.52 | 1.569 |

- variante centrée : k_Z^c stable pour 299/300 zéros ; N_min^c ≤ n(z) : 216 ; N_min^c > n(z) : 83 ; 15 historiques : N_min^c = [25, 25, 50, 25, 25, 25, 25, 25, 25, 50, 25, 25, 25, 25, 25].
- zéros exigeant N_min ≥ 1000 (T ≥ 1419) : 31/300 ; N_min ≥ 2000 : 16 ; N_min = 5000 (limite de l'échelle) : 5.
- pour les 15 états historiques : N_min = [25, 25, None, 25, 25, 25, 100, 50, 500, 200, 25, 25, 50, 25, 100] (n(z) = 1..15).

## D. Contrôles : zéros ≤ z seulement, et convention stricte de n(z)

- N = n(z) (les zéros jusqu'à z inclus, aucun au-dessus) : niveau n+1 : k_Z = k_ref 192/300, 5/15, médiane |A_Z − p_{n+1}| = 2.64 ; niveau centré n+½ : 256/300, 13/15, médiane 0.56 (E076 P3 : horizon de résolution, concordant).
- N = 5000, niveau n (convention stricte n(z) = #{Im ρ_j < T} = n − 1, événement p_n) : k_Z = k_ref 96/300, 0/15. La convention compatible avec K_HIST est n(z) = #{Im ρ_j ≤ T} = indice de z (événement p_{n(z)+1}).
- N = 5000, k_after = ⌊·⌋ + 1 (convention Lean RHV2) : 0/300 (décalé de +1 partout : k_after = k_hist + 1).

## E. Germe analytique ζ'(ρ) : candidats A sans constante libre

- ζ'(ρ_n) évalué par mpmath (20 chiffres) aux 300 zéros publiés en 2.7 s ; |ζ'| ∈ [0.7932, 7.7330].
- 1353 candidats (monômes c·T^a·|ζ'|^b, a, b ∈ [−3, 3], 9 constantes structurelles, décalage δ ∈ {−1, 0, 1} ; phases exp((arg ζ' [+φ] + jπ)/T)). Meilleurs :

| score 300 | score 15 | candidat |
|---|---|---|
| 8/300 | 0/15 | A = π·T^1·|ζ'|^0, δ=+0 |
| 5/300 | 1/15 | A = 1/π·T^1·|ζ'|^2, δ=-1 |
| 5/300 | 0/15 | A = e·T^1·|ζ'|^-1, δ=+0 |
| 5/300 | 0/15 | A = e·T^1·|ζ'|^0, δ=-1 |
| 4/300 | 3/15 | A = 1/π·T^1·|ζ'|^1, δ=-1 |
| 4/300 | 2/15 | A = 1/e·T^1·|ζ'|^2, δ=+0 |
| 4/300 | 2/15 | A = 1/2π·T^1·|ζ'|^2, δ=-1 |
| 4/300 | 1/15 | A = 1/2·T^1·|ζ'|^1, δ=+1 |

- meilleur sur les 15 états historiques : 3/15 ; meilleur sur 300 : 8/300. Le germe |ζ'(ρ)| seul ne fixe pas A (concordant avec le premier contrôle de l'auteur : au mieux un cas exact sur 15 pour ses candidats élémentaires).

## F. Conséquence exacte de la règle A_Z pour la Tour miroir (algèbre seule ; aucun point hors ligne évalué)

- Règle : k(w) = ⌊(T log A_Z(w) − φ(w))/π⌋ ⇒ C⁻(w) = C_k(w) ≤ A_Z(w) < C_{k+1}(w) = C⁺(w) (définition de la partie entière, m = 1 ; m > 1 ne fait qu'augmenter C⁺).
- Avec M^Z = M exact (RHV3Lean, compilé) : A_Z(w) = p_{n(w)+1} pour tout zéro w, sur la ligne ou non.
- Couple hors ligne z ≺ z* : n(z*) ≥ n(z) (fibre d'ordonnée), donc A_Z(z*) = p_{n(z*)+1} ≥ p_{n(z)+1} = p_min(z), et C⁺(z*) > A_Z(z*) ≥ p_min(z).
- Donc V = « C⁺(z*) < p_min(z) » est FAUX pour tout couple hors ligne sous cette règle : la Tour miroir atteint p_min(z) par construction (c'est le cas « référence miroir ≥ p_min(z) ⇒ ¬V » de l'algèbre exacte E076 P4). R₁ = « p_min(z) ≤ C⁺(z) » devient en revanche un corollaire trivial de la même règle.
- Constat : la règle A_Z rend la fermeture E ∧ V impossible telle que les maîtres définissent V ; elle produit deux Tours cohérentes (sans collision) pour tout couple hors ligne. Le point n'est pas numérique : il découle de la partie entière et de l'ordre de la fibre.

## G. Constats

1. La reconstruction Π_N depuis les zéros seuls localise l'événement p_{n+1} dans sa cellule : k_Z = k_ref 288/300 et 14/15 avec N = 5000 zéros (T_N ≈ 5448), contre 217/300 avec N = 300 et 192/300 avec les zéros ≤ z seulement (variante centrée n+½ : 299/300, 282/300, 256/300).
2. L'entrée d'un zéro z est fixée par la source des zéros entière, non par (β, T) seul : N_min > n(z) (zéros situés AU-DESSUS de z nécessaires) pour 133/288 zéros stables (niveau n+1) et 83/299 (niveau centré) ; pour les 15 états historiques, tous les N_min de l'échelle sont > 15 ; le zéro 3 (p_4 = 7 à 0.0016 de C⁺) n'est pas résolu par 5 000 zéros au niveau n+1. Loi : erreur ≈ c·p_{n+1}/T_N, hauteur nécessaire ≈ c·T_n/(π·U), non bornée (U = position du premier dans sa cellule).
3. Sous cette règle, A_Z(w) = p_{n(w)+1} pour toute Tour (M^Z = M), donc C⁺(z*) > p_min(z) : le verrou terminal V est faux pour tout couple hors ligne et la fermeture E ∧ V n'est pas atteignable ; le texte des maîtres (CLAUDE.md §3 : « count » parmi les entrées interdites de l'état propre) n'autorise pas non plus cette entrée sans décision de l'auteur.
4. Le germe analytique ζ'(ρ) : 1353 candidats sans constante libre, meilleur 8/300 et 3/15.
5. Énoncés locaux de l'auteur (inclinaison φ commune à tous les rayons, autosimilarité e^{π/T}, e^{βπ/T}) : EXACTS.

```text
TOWER_LOCAL_GEOMETRY   = arg W'(C_k) ≡ φ (mod π) ∀k ; rapports e^{π/T}, e^{βπ/T} : EXACT
A_Z_FROM_ZERO_SET      = k_Z = k_ref 288/300, 14/15 (N = 5000) ; 217/300 (N = 300) ; 192/300 (zéros ≤ z)
ZEROS_ABOVE_Z_REQUIRED = N_min > n(z) pour 133/288 (niveau n+1), 83/299 (centré) ; 15 hist. : tous N_min > 15 ; loi T_N ≈ c·T_n/(π·U) non bornée
A_Z_CENTERED_VARIANT   = k_Z^c = k_ref 299/300, 15/15 (N = 5000) ; 282/300 (N = 300) ; 256/300, 13/15 (zéros ≤ z)
ZETA_PRIME_GERM        = NONE_FOUND (meilleur 8/300, 3/15)
MIRROR_UNDER_A_Z       = C⁺(z*) > p_min(z) exact ⇒ V faux pour tout couple hors ligne
MASTERS_MODIFIED       = FALSE
STATUS                 = VERIFICATION
```
