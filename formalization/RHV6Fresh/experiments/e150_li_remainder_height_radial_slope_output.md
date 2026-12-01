# E150 — Li / reste / hauteur / pente radiale (auteur, 2026-10-02)

Données : premiers et puissances ≤ 1e+08 (crible), 300 hauteurs publiées d'Odlyzko ; monde témoin W_δ = ζ(s−δ)ζ(s+δ), δ = 0.1 (mêmes hauteurs, β = 1/2 ± δ) ; constante de W calculée par mpmath (c_W = -3.698970).

## A. Le fond Li : taille du reste en quatre unités

| x | π(x) | Li(x) | R = π − Li | |R|/Li | |R| (comptage) | |R|·log x | écart local g | |R|·log x / g | (ψ − x)/√x |
|---|---|---|---|---|---|---|---|---|---|
| 10^2 | 25 | 30.1 | -5.1 | 1.70e-01 | 5.1 | 23.6 | 4 | 5.9 | -0.595 |
| 10^3 | 168 | 177.6 | -9.6 | 5.41e-02 | 9.6 | 66.4 | 12 | 5.5 | -0.105 |
| 10^4 | 1229 | 1246.1 | -17.1 | 1.38e-02 | 17.1 | 157.8 | 34 | 4.6 | +0.134 |
| 10^5 | 9592 | 9629.8 | -37.8 | 3.93e-03 | 37.8 | 435.3 | 12 | 36.3 | +0.163 |
| 10^6 | 78498 | 78627.5 | -129.5 | 1.65e-03 | 129.5 | 1789.8 | 20 | 89.5 | -0.413 |
| 10^7 | 664579 | 664918.4 | -339.4 | 5.10e-04 | 339.4 | 5470.6 | 28 | 195.4 | -0.462 |
| 10^8 | 5761455 | 5762209.4 | -754.4 | 1.31e-04 | 754.4 | 13896.1 | 18 | 772.0 | -0.176 |

Lecture : en relatif le reste s'efface (10⁻¹ → 10⁻⁴) ; en comptage il croît (5 → 754) ; en distance il vaut de 5 à plusieurs centaines d'écarts premiers locaux : Li fixe l'échelle, pas les événements.

## B. Hauteur → résolution : la reconstruction à N membres contre le tamis de la Tour N

| N | T_N | π/T_N | RMS ε_N (comptage, ε/log x) | RMS ε_N/√x | 1er couple non séparé (reconstruction) | log du rapport | 1er couple de premiers dans une même cellule (Tour N) | log du rapport |
|---|---|---|---|---|---|---|---|---|
| 1 | 14.13 | 0.2223 | 1.307 | 0.1923 | (4, 5) | 0.2231 | (17, 19) | 0.1112 |
| 2 | 21.02 | 0.1494 | 1.209 | 0.1794 | (7, 8) | 0.1335 | (29, 31) | 0.0667 |
| 5 | 32.94 | 0.0954 | 1.071 | 0.1580 | (16, 17) | 0.0606 | (41, 43) | 0.0476 |
| 10 | 49.77 | 0.0631 | 0.925 | 0.1398 | (16, 17) | 0.0606 | (59, 61) | 0.0333 |
| 20 | 77.14 | 0.0407 | 0.802 | 0.1205 | (31, 32) | 0.0317 | (71, 73) | 0.0278 |
| 50 | 143.11 | 0.0220 | 0.624 | 0.0960 | (79, 81) | 0.0250 | (197, 199) | 0.0101 |
| 100 | 236.52 | 0.0133 | 0.512 | 0.0786 | (79, 81) | 0.0250 | (179, 181) | 0.0111 |
| 200 | 396.38 | 0.0079 | 0.422 | 0.0635 | (127, 128) | 0.0078 | (419, 421) | 0.0048 |
| 300 | 541.85 | 0.0058 | 0.374 | 0.0556 | (256, 257) | 0.0039 | (641, 643) | 0.0031 |

Pente log-log de RMS ε_N/√x en T_N (N ≥ 5) : -0.376 ; pente du log-rapport du premier couple non séparé en T_N : -0.907 (− 1 = résolution en π/T_N).

## C. Pente radiale lue sur les premiers seuls : amplitude de la fréquence T_n dans le reste normalisé

Reste normalisé F(u) = e^{−u/2}(ψ(e^u) − fond(e^u)), sans aucun zéro. Fenêtre de Hann de largeur L en u, centre u₀ ; A_n(u₀) = |Σ w F e^{−iT_n u}| / Σ w. Prédiction de la formule explicite : A_n ≈ e^{(β_n−1/2)u₀}/|ρ_n| (ζ) ; pour W_δ, A_n ≈ (e^{δu₀} + e^{−δu₀})/|ρ_n|, dont la pente ajustée sur les mêmes centres est δ·⟨tanh δu₀⟩.

Largeur L = 7.0 (17 centres de 6.9 à 14.9). Résolution spectrale ≈ 4π/L = 1.80 en hauteur : un membre n est isolé tant que ses voisins sont à plus de ≈ 1.80.

| n | T_n | écart min aux voisins | isolé | pente ζ (préd. 0) | pente W_δ (préd. 0.0787) |  A_n·|ρ_n| ζ au centre médian (préd. 1) |
|---|---|---|---|---|---|---|
| 1 | 14.135 | 6.887 | oui | +0.0000 | +0.0786 | 1.000 |
| 2 | 21.022 | 3.989 | oui | +0.0000 | +0.0787 | 1.001 |
| 3 | 25.011 | 3.989 | oui | -0.0001 | +0.0786 | 1.001 |
| 4 | 30.425 | 2.510 | oui | +0.0001 | +0.0787 | 1.000 |
| 5 | 32.935 | 2.510 | oui | +0.0002 | +0.0787 | 1.000 |
| 6 | 37.586 | 3.333 | oui | +0.0001 | +0.0788 | 0.999 |
| 8 | 43.327 | 2.408 | oui | +0.0007 | +0.0794 | 1.001 |
| 10 | 49.774 | 1.769 | non | -0.0001 | +0.0787 | 1.001 |
| 15 | 65.113 | 1.967 | oui | +0.0006 | +0.0795 | 1.003 |
| 20 | 77.145 | 1.440 | non | -0.0026 | +0.0711 | 1.016 |
| 30 | 101.318 | 2.408 | oui | +0.0007 | +0.0792 | 0.996 |
| 40 | 122.947 | 1.310 | non | +0.0160 | +0.0941 | 1.035 |
| 50 | 143.112 | 1.988 | oui | +0.0010 | +0.0798 | 1.005 |

Membres isolés : pente ζ moyenne +0.0003 (écart-type 0.0004), pente W_δ moyenne +0.0790 (prédiction δ·⟨tanh δu₀⟩ = 0.0787, δ = 0.1). Membres non isolés : pente ζ +0.0044, W_δ +0.0813.

Contrôle S_δ (arithmétique de ζ, membres placés en 1/2 ± δ aux mêmes hauteurs) : écart à l'arithmétique exacte, max |F_ζ − F_S| par décade :

| décade | max |ψ − reconstruction S_δ|/√x | max |ψ − reconstruction ζ (300)|/√x |
|---|---|---|
| 10^1–10^2 | 0.312 | 0.310 |
| 10^2–10^3 | 0.283 | 0.246 |
| 10^3–10^4 | 0.321 | 0.195 |
| 10^4–10^5 | 0.559 | 0.241 |
| 10^5–10^6 | 0.615 | 0.262 |
| 10^6–10^7 | 0.806 | 0.241 |
| 10^7–10^8 | 1.332 | 0.240 |

Lecture : avec les poids exacts de ζ, la reconstruction par les membres déplacés diverge comme x^δ ; avec les vrais membres elle reste bornée. C'est la lecture de l'unicité (le canal détermine chaque membre), pas une loi.

## D. Croissance du reste et horizon de lecture

| décade | max|R_ζ|/√x | max|R_W|/√x | max|R_W|/x^{1/2+δ} |
|---|---|---|---|
| 10^2–10^3 | 0.647 | 1.488 | 0.867 |
| 10^3–10^4 | 0.754 | 1.923 | 0.930 |
| 10^4–10^5 | 0.717 | 2.390 | 0.810 |
| 10^5–10^6 | 0.698 | 2.662 | 0.754 |
| 10^6–10^7 | 0.658 | 3.105 | 0.689 |
| 10^7–10^8 | 0.747 | 4.395 | 0.770 |

Exposant de croissance ajusté du reste normalisé : ζ +0.004 (préd. 0), W_δ +0.086 (préd. +δ = 0.1).

Horizon : sur x ≤ 1e+08, max|R_ζ|/√x = 0.75. Un membre hors ligne (1/2 + d, T*) ajoute au reste normalisé une oscillation d'amplitude ≈ 2x^d/T* ; il dépasse le reste observé seulement si x ≥ (M·T*/2)^{1/d}.

| d | T* = 10³ | T* = 10⁶ | T* = 10¹² | T* = 10²² |
|---|---|---|---|---|
| 0.01 | 10^258 | 10^558 | 10^1158 | 10^2158 |
| 0.05 | 10^52 | 10^112 | 10^232 | 10^432 |
| 0.1 | 10^26 | 10^56 | 10^116 | 10^216 |
| 0.25 | 10^10 | 10^22 | 10^46 | 10^86 |
## E. Transport radial D entre hauteurs consécutives, lu sur les premiers seuls (E152)

D_{n,n+1} = pente en u₀ de log(A_{n+1}/A_n) (spectre du reste normalisé, même fenêtre). Compilé : D = β_{n+1} − β_n ; le paquet de hauteur (membre + miroir) a l'amplitude x^β + x^{1−β} ≥ 2√x, égalité ⟺ en ligne.

| n → n+1 | isolés | D ζ (préd. 0) | D W_δ (mêmes T_n) | pente absolue W_δ en n |
|---|---|---|---|---|
| 1 → 2 | oui | +0.0000 | +0.0000 | +0.0786 |
| 2 → 3 | oui | -0.0001 | -0.0001 | +0.0787 |
| 3 → 4 | oui | +0.0002 | +0.0001 | +0.0786 |
| 4 → 5 | oui | +0.0000 | -0.0000 | +0.0787 |
| 5 → 6 | oui | -0.0000 | +0.0001 | +0.0787 |
| 6 → 7 | oui | +0.0004 | +0.0005 | +0.0788 |
| 14 → 15 | non | +0.0062 | +0.0095 | +0.0700 |
| 29 → 30 | oui | +0.0004 | +0.0004 | +0.0788 |
| 49 → 50 | non | -0.0100 | -0.0059 | +0.0857 |

Passages isolés : D ζ moyen +0.0001, D W_δ moyen +0.0002 : le transport entre hauteurs est plat dans les deux mondes ; seule la pente absolue (rapportée à √x) sépare W_δ. La platitude entre hauteurs n'ancre pas 1/2 ; l'ancre est l'exposant critique, lu à chaque fréquence par le paquet membre + miroir.


Durée : 30 s.
