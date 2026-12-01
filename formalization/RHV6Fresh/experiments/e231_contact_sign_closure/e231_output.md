# E231 — sortie

- identité fermée D_d = G_d − G_0 = −2Re(Δ₊ + Δ₋) + 4Re Δ₀ contre quadrature mpmath (30 chiffres) : PASS — écart relatif max 2.0e-09 sur 1344 écarts
- règle de signe démontrée (gapPairDeformation_nonpos_of_cos_nonneg / _nonneg_of_cos_nonpos) sur chaque segment : PASS — 53712/53712 segments
- ordre en la profondeur : D(2d)/D(d) = 4 à 1 % (déformation paire, d'ordre 2) : PASS — médiane 4.0008
- signe de la déformation contre signe du reste arithmétique requis : non corrélé (fraction de même signe entre 0,2 et 0,8) : PASS — 0.586
- |D_d| / |incrément requis du reste ψ| : médiane 2.66e-02, max 3.31e+01 (d ≤ 0,4)
- segments par écart : 1 (signe fixé par la phase) sur 0.304 des écarts, ≥ 2 (signe mixte) sur 0.696
- contre-modèle : le complément C' = C − D_d restitue exactement chaque écart (aucune contrainte sur C) : PASS — 
- contacts dans [2, 5] : a (ON, T₁) 4, e (1/2−d, T₂) 6, l (1/2+d, T₂) 6, b (ON, T₃) 6
- contacts de e et l : même pas π/T, décalés d'un même facteur (translation rigide), ordre conservé : PASS — 
