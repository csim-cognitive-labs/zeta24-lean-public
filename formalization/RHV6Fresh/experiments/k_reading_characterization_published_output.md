# E075 — caractérisation de la coordonnée d'entrée k sur zéros publiés (Odlyzko zeros1, β = 1/2)

Statut : VÉRIFICATION. Référence : k_hist (15 états historiques E071) ; extension aux 300 zéros publiés par l'identité a posteriori k_pivot = ⌊(T log p_{n+1} − φ)/π⌋.

## 0. Contrôle de la référence
- k_pivot = k_hist sur les 15 états historiques : 15/15
- cellules [C⁻, C⁺] (m = 1) contenant p_{n+1} : 300/300 (par construction)
- cellules contenant ≥ 2 premiers : 168/300 ; premier rang où cela arrive : 19
- entrée C⁻ strictement au-dessus de l'occurrence p_n : 212/300
- largeur de cellule en log π/T : Z1 0.2223, Z15 0.0482, Z300 0.0058

## 1. Candidats intrinsèques (aucun premier en entrée) : k_x = ⌊(T log x − φ)/π⌋ pour un rayon-seuil x(T), ou k = f(T) direct

| candidat | = k_hist (15) | = k_pivot (300) | écart k_x − k : min / médian / max (300) |
|---|---|---|---|
| x = T (le rayon atteint la partie imaginaire) | 0/15 | 2/300 | -224 / -103 / 11 |
| x = T/2π | 0/15 | 0/300 | -541 / -289 / -1 |
| x = T/π | 0/15 | 0/300 | -422 / -219 / 2 |
| x = T log T | 0/15 | 0/300 | 11 / 76 / 94 |
| x = N_RvM(T) (comptage lisse des zéros) | 0/15 | 0/300 | -327 / -180 / -5 |
| x = N log N, N = N_RvM(T) | 0/15 | 0/300 | -27 / -16 / -5 |
| x = Cipolla(n+1) (asymptotique de p_{n+1}, n = rang du zéro) | 4/15 | 4/300 | -14 / -4 / 0 |
| x = li⁻¹(n+1) (inverse du logarithme intégral) | 1/15 | 1/300 | -10 / -7 / 0 |
| x = Cipolla(round(N_RvM)+1) (n lissé) | 3/15 | 3/300 | -12 / -5 / 0 |
| k = round(θ_RS(T)/π) | 0/15 | 0/300 | -1011 / -539 / -5 |
| k = round(T log T / π) | 0/15 | 1/300 | -223 / -102 / 12 |
| k = round(T log(T/2π) / π) | 1/15 | 1/300 | -540 / -288 / 0 |
| k = 2n (deux demi-tours par zéro) | 0/15 | 0/300 | -709 / -387 / -2 |
| k = round(5.4 n) | 3/15 | 4/300 | -1 / 123 / 311 |
| k = round(N_RvM(T) · log N_RvM(T) · 2/π)... (T log p / π avec p ~ N log N) | 0/15 | 0/300 | -26 / -15 / -4 |
| k = premier rayon au-dessus de l'occurrence p_n : ⌊(T log p_n − φ)/π⌋ + 1 | 3/15 | 154/300 | -3 / 0 / 1 |
| k = dernier rayon dont le comptage π(C_{k+1}) ≤ n(z) (règle par le comptage) | 15/15 | 300/300 | 0 / 0 / 0 |

## 2. Ce que k suit exactement

| n | T | φ | k | Θ(C⁻) = φ + kπ | T log p_{n+1} | (T log p_{n+1} − φ)/π | C⁻ | p_n | p_{n+1} | C⁺ | premiers dans la cellule |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 14.134725 | 1.535437 | 4 | 14.1018 | 15.5286 | 4.4542 | 2.7120 | 2 | 3 | 3.3870 | 1 |
| 2 | 21.022040 | 1.547016 | 10 | 32.9629 | 33.8337 | 10.2772 | 4.7971 | 3 | 5 | 5.5704 | 1 |
| 3 | 25.010858 | 1.550808 | 14 | 45.5331 | 48.6689 | 14.9981 | 6.1752 | 5 | 7 | 7.0016 | 1 |
| 4 | 30.424876 | 1.554364 | 22 | 70.6694 | 72.9557 | 22.7277 | 10.2037 | 7 | 11 | 11.3136 | 1 |
| 5 | 32.935062 | 1.555616 | 26 | 83.2370 | 84.4768 | 26.3946 | 12.5198 | 11 | 13 | 13.7728 | 1 |
| 6 | 37.586178 | 1.557494 | 33 | 105.2301 | 106.4897 | 33.4009 | 16.4397 | 13 | 17 | 17.8729 | 1 |
| 7 | 40.918719 | 1.558578 | 37 | 117.7975 | 120.4827 | 37.8547 | 17.7932 | 17 | 19 | 19.2131 | 1 |
| 8 | 43.327073 | 1.559257 | 42 | 133.5061 | 135.8518 | 42.7466 | 21.7879 | 19 | 23 | 23.4264 | 1 |
| 9 | 48.005151 | 1.560381 | 50 | 158.6400 | 161.6475 | 50.9573 | 27.2389 | 23 | 29 | 29.0811 | 1 |
| 10 | 49.773832 | 1.560751 | 53 | 168.0652 | 170.9227 | 53.9096 | 29.2704 | 29 | 31 | 31.1774 | 1 |
| 11 | 52.970321 | 1.561357 | 60 | 190.0569 | 191.2715 | 60.3866 | 36.1613 | 31 | 37 | 38.3708 | 1 |
| 12 | 56.446248 | 1.561939 | 66 | 208.9071 | 209.6172 | 66.2260 | 40.4874 | 37 | 41 | 42.8047 | 1 |
| 13 | 59.347044 | 1.562372 | 70 | 221.4739 | 223.2161 | 70.5546 | 41.7560 | 41 | 43 | 44.0259 | 1 |
| 14 | 60.831779 | 1.562577 | 74 | 234.0404 | 234.2113 | 74.0544 | 46.8681 | 43 | 47 | 49.3522 | 1 |
| 15 | 65.112544 | 1.563117 | 81 | 256.0321 | 258.5158 | 81.7906 | 51.0164 | 47 | 53 | 53.5382 | 1 |
| 100 | 236.524230 | 1.568682 | 474 | 1490.6836 | 1491.1549 | 474.1500 | 545.9111 | 541 | 547 | 553.2105 | 1 |
| 200 | 396.381854 | 1.569535 | 897 | 2819.5781 | 2819.8431 | 897.0843 | 1228.1787 | 1223 | 1229 | 1237.9515 | 3 |
| 300 | 541.847437 | 1.569874 | 1309 | 4113.9147 | 4116.6297 | 1309.8642 | 1983.0385 | 1987 | 1993 | 1994.5694 | 2 |

- position fractionnaire de p_{n+1} dans sa cellule (0 = sur C⁻, 1 = sur C⁺) : moyenne 0.492, min 0.001, max 0.999 ; dans le premier tiers 99/300, dernier tiers 98/300
- écart de Cipolla(n+1) à p_{n+1} mesuré en largeurs de cellule π/T : médiane 4.5, max 13.7 cellules
- écart de li⁻¹(n+1) à p_{n+1} mesuré en largeurs de cellule π/T : médiane 6.6, max 9.6 cellules

- sensibilité à la phase : remplacer φ par 0 change k dans 140/300 cas (φ ∈ (π/2 − 1/(2T), π/2) sur ces zéros ; φ/π ≈ 0.5)

## 3. Constats
- k_hist et son extension k_pivot sont la coordonnée de l'unique rayon C_k tel que C_k ≤ p_{n+1} < C_{k+1} : le demi-tour qui amène le rayon de la Tour juste sous le minimum attendu p_{n(z)+1}.
- Aucune caractéristique de la Tour seule (phase, rayon-seuil intrinsèque, largeur, θ de Riemann–Siegel, comptage lisse des zéros) ne reproduit k : voir la table §1.
- Les deux seules règles qui reproduisent k sur 300/300 utilisent p_{n+1} ou le comptage des premiers aux rayons de la Tour jusqu'à n(z) (règle par le comptage), c'est-à-dire l'indice de source n(z) (côté zéro, compilé `nZeroSourceIndex`) et la suite des premiers (canal M^Z = M).
- Les approximations lisses de p_{n+1} depuis n ou depuis T manquent la cellule de plusieurs largeurs : la cellule (π/T en log) est plus étroite que toute erreur d'approximation sans premier.

K_FROM_TOWER_ONLY = NONE_FOUND (15 candidats, 0/15 et 0/300 sauf règles par p_{n+1} / comptage)
K_FROM_ZERO_INDEX_AND_PRIME_SEQUENCE = 300/300 (k = ⌊(T log p_{n(z)+1} − φ)/π⌋ ; règle par le comptage équivalente)
STATUS = VERIFICATION
