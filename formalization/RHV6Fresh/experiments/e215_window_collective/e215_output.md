# E215 — sortie

7 PASS, 0 FAIL

rapport d'ordre 2 médian : 0.5239

- PASS (I1) log charge = d·(différence seconde) sur 297 fenêtres × 7 profondeurs (écart < 1e−12)
- PASS (I2) écart des lectures individuelles = 2d·log(q/p), linéaire en d (écart < 1e−9)
- PASS (I3) terme de la paire pair en d (écart < 1e−12)
- PASS (I4) |paire − double| / (d²·|double|·log² q) borné (ordre 2 : 0,25 ≤ rapport ≤ 0,75 pour d ≤ 0,1)
- PASS (I5) comptage : ΔD = 2 pour d > 0, 0 pour le double ON ; ΔN = 4 dans les deux cas (aveugle)
- PASS aucune contrainte sur d : chaque fenêtre satisfait (I1)–(I5) pour toute d ∈ ]0, 1/2[ de la grille
- PASS signe de la charge = signe de la différence seconde des premiers (indépendant de d > 0)
