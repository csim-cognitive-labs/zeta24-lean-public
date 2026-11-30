# E222 — sortie

- psi(10^7) − 10^7 conforme à la valeur connue (|·| < 2000) : PASS — -1460.60
- M1 : les 15 premiers pics de |S(T)| sont aux hauteurs publiées (écart < 0,1) : PASS — écart max 0.0094 ; largeur de pic ≈ 4π/(u1 − u0) = 0.910
- M1 : hauteur de pic × |ρ| (ON : constante attendue ≈ 1) : 1.000, 1.000, 1.000, 0.999, 0.999, 1.002, 0.998, 0.997, 0.997, 1.001
- M2 : pente (β − 1/2) estimée : zéro 1 (réel) +0.0000 ± 0.0001 ; zéro 2 (réel) +0.0002 ± 0.0003 ; zéro 3 (réel) +0.0001 ± 0.0004 ; zéro 4 (réel) -0.0002 ± 0.0022 ; zéro 5 (réel) -0.0002 ± 0.0027 ; hyp d=0.002 à T' +0.0266 ± 0.0270 ; hyp d=0.01 à T' +0.0335 ± 0.0251 ; hyp d=0.05 à T' +0.0682 ± 0.0174 ; hyp d=0.1 à T' +0.1131 ± 0.0113
- M2 : zéros réels — pente compatible avec 0 à 3 erreurs-types : PASS — 
- M2 : profil hypothétique d = 0,05 et 0,1 retrouvé (|pente − d| < 0,02) : PASS — 
- M2 : résolution radiale sur u ∈ [log 10, log 10^7] : un décalage d n'est séparé du bruit des autres zéros que si d·(u1 − u0) dépasse l'erreur-type ; d = 0,002 donne +0.0266 (non séparé)
- M3 : exposant dominant mesuré de max|psi − x| proche de 1/2 (observation, pas une borne) : PASS — 0.499
