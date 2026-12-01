# E163b — trois premiers zéros ON, trois paires OFF hypothétiques aux mêmes hauteurs

T = 14.134725142, 21.022039639, 25.010857580 ; d = 0.1 ; u ∈ [0, 4] ; conventions de E163.

- ON T_1 rayon propre constant : PASS — max |rayon − 1| = 4.4e-16 : cercle, aucune spirale
- ON T_1 vitesse angulaire = T_1 : PASS — T_1 = 14.134725142
- ON T_1 centre (0, 0) : PASS — moyenne sur 8 tours complets = 8.5e-06
- ON T_1 rayon E163 constant : PASS — rayon = |ρ_1|/|ρ_1| = 1.000000, constant sur tout u ∈ [0, 4]
- ON T_2 rayon propre constant : PASS — max |rayon − 1| = 4.4e-16 : cercle, aucune spirale
- ON T_2 vitesse angulaire = T_2 : PASS — T_2 = 21.022039639
- ON T_2 centre (0, 0) : PASS — moyenne sur 13 tours complets = 2.2e-05
- ON T_2 rayon E163 constant : PASS — rayon = |ρ_1|/|ρ_2| = 0.672607, constant sur tout u ∈ [0, 4]
- ON T_3 rayon propre constant : PASS — max |rayon − 1| = 4.4e-16 : cercle, aucune spirale
- ON T_3 vitesse angulaire = T_3 : PASS — T_3 = 25.010857580
- ON T_3 centre (0, 0) : PASS — moyenne sur 15 tours complets = 6.7e-06
- ON T_3 rayon E163 constant : PASS — rayon = |ρ_1|/|ρ_3| = 0.565384, constant sur tout u ∈ [0, 4]
- ON trois Tours = même cercle (normalisation propre) : PASS — les trois rayons propres valent 1 à 1e−12 près et les trois centres sont l'origine : un seul cercle, parcouru à trois vitesses T_1, T_2, T_3
- ON aucune spirale vers l'intérieur : PASS — en normalisation E163, rayons 1.0000, 0.6726, 0.5654 : cercles concentriques de rayon constant ; l'écart entre eux est le seul facteur d'amplitude 1/|ρ|, aucune Tour ne s'enroule vers le centre
- enroulement = contacts plus tôt sur l'axe des premiers : PASS — u_k(T_3) < u_k(T_2) < u_k(T_1) pour k = 1..17 ; c'est la position du contact le long de log x, pas une position dans le plan des valeurs
- OFF T_1 miroir : PASS — ρ₋ = 1 − conj ρ₊ = 1/2 − d + iT
- OFF T_1 ρ₊ même rotation : PASS — vitesse angulaire = T_n, celle du membre ON
- OFF T_1 ρ₊ rayon e^(±du) : PASS — rayon = e^(+0.1u)·|ρ_ON|/|ρ₊| : spirale, pas le cercle ON (sauf d = 0)
- OFF T_1 ρ₋ même rotation : PASS — vitesse angulaire = T_n, celle du membre ON
- OFF T_1 ρ₋ rayon e^(±du) : PASS — rayon = e^(-0.1u)·|ρ_ON|/|ρ₋| : spirale, pas le cercle ON (sauf d = 0)
- OFF T_1 demi-somme ≈ cercle ON × cosh(du) (forme sans dénominateurs ; écart mesuré) : PASS — max ||demi-somme| − cosh(du)| = 1.5e-04 (correction d/T² seulement)
- OFF T_1 même centre : PASS — centre de la demi-somme = origine (0, 0), comme ON ; centre des membres = 1/2 + iT_n, comme ON
- OFF T_1 contacts au même endroit : PASS — décalage des contacts sur l'axe des premiers ≤ 5.0e-04 en log x (< 1/(πT) = 2.3e-02)
- OFF T_2 miroir : PASS — ρ₋ = 1 − conj ρ₊ = 1/2 − d + iT
- OFF T_2 ρ₊ même rotation : PASS — vitesse angulaire = T_n, celle du membre ON
- OFF T_2 ρ₊ rayon e^(±du) : PASS — rayon = e^(+0.1u)·|ρ_ON|/|ρ₊| : spirale, pas le cercle ON (sauf d = 0)
- OFF T_2 ρ₋ même rotation : PASS — vitesse angulaire = T_n, celle du membre ON
- OFF T_2 ρ₋ rayon e^(±du) : PASS — rayon = e^(-0.1u)·|ρ_ON|/|ρ₋| : spirale, pas le cercle ON (sauf d = 0)
- OFF T_2 demi-somme ≈ cercle ON × cosh(du) (forme sans dénominateurs ; écart mesuré) : PASS — max ||demi-somme| − cosh(du)| = 6.9e-05 (correction d/T² seulement)
- OFF T_2 même centre : PASS — centre de la demi-somme = origine (0, 0), comme ON ; centre des membres = 1/2 + iT_n, comme ON
- OFF T_2 contacts au même endroit : PASS — décalage des contacts sur l'axe des premiers ≤ 2.3e-04 en log x (< 1/(πT) = 1.5e-02)
- OFF T_3 miroir : PASS — ρ₋ = 1 − conj ρ₊ = 1/2 − d + iT
- OFF T_3 ρ₊ même rotation : PASS — vitesse angulaire = T_n, celle du membre ON
- OFF T_3 ρ₊ rayon e^(±du) : PASS — rayon = e^(+0.1u)·|ρ_ON|/|ρ₊| : spirale, pas le cercle ON (sauf d = 0)
- OFF T_3 ρ₋ même rotation : PASS — vitesse angulaire = T_n, celle du membre ON
- OFF T_3 ρ₋ rayon e^(±du) : PASS — rayon = e^(-0.1u)·|ρ_ON|/|ρ₋| : spirale, pas le cercle ON (sauf d = 0)
- OFF T_3 demi-somme ≈ cercle ON × cosh(du) (forme sans dénominateurs ; écart mesuré) : PASS — max ||demi-somme| − cosh(du)| = 4.9e-05 (correction d/T² seulement)
- OFF T_3 même centre : PASS — centre de la demi-somme = origine (0, 0), comme ON ; centre des membres = 1/2 + iT_n, comme ON
- OFF T_3 contacts au même endroit : PASS — décalage des contacts sur l'axe des premiers ≤ 1.6e-04 en log x (< 1/(πT) = 1.3e-02)
- horizon d'inaperçu (1 %) : PASS — la demi-somme reste à 1 % du cercle ON tant que u < arccosh(1,01)/d = 1.413, x < 4.11 pour d = 0,1 ; pour d = 0,01 : x < 1.370e+06 ; pour d = 0,001 : x < e^141

| n | T_n | max \|rayon spirale − 1\| | max \|demi-somme − ON\| | cosh(dU) − 1 | décalage max des contacts |
|---|---|---|---|---|---|
| 1 | 14.134725 | 0.4914 | 0.0810 | 0.0811 | 5.0e-04 |
| 2 | 21.022040 | 0.4916 | 0.0810 | 0.0811 | 2.3e-04 |
| 3 | 25.010858 | 0.4917 | 0.0810 | 0.0811 | 1.6e-04 |

Figure : e163b_three_zeros_on_off_towers_corrige.png. Toutes les assertions passent.
