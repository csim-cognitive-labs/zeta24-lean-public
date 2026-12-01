# E236 — sortie

- chaîne authentique (300 zéros ON) : tout raccord orienté τ < 1 (hauteur qui avance) : PASS — max τ 0.9992
- produit des trois transports = Π M_i^{Δβ_i} × ‖ρ_a‖/‖ρ_b‖ (identité de transport, toute profondeur) : PASS — 6.7e-16
- raccord central de même hauteur : τ_mid > 1 (renversé) sur toute fenêtre hypothétique (towerRaccord_reverses_of_sameHeight) : PASS — 
- raccords d'entrée et de sortie orientés (τ < 1) : la hauteur avance, toutes profondeurs : PASS — 
- le renversement du raccord central EST la caractérisation du passage de même hauteur ; l'interdire sur tout passage ⟺ RH (no_sameHeight_iff_riemannHypothesis) : non réintroduit
- répartition du défaut additif entre les deux écarts D₁/(D₁ + D₂) : min -3.407, max 1.405 (fixée par (d, T) et les trois premiers, aucune loi de raccord ne la contraint)
- transport de signe Re(M^ρ/ρ) d'un membre au suivant au même premier, chaîne ON : conservé sur 0.512 (≈ 1/2 : aucune loi de signe)
- même test au raccord central hypothétique : conservé sur 1.000 (même hauteur, phase quasi commune) : identique pour un double EN LIGNE à la même hauteur (d = 0) ; lecture de la hauteur, pas de d
- monotonie des transports le long de la chaîne ON : Δτ > 0 sur 0.500 des pas (aucune monotonie)
- aucune conséquence plus faible testée (phase, signe, répartition, monotonie) ne distingue la fenêtre hypothétique de la chaîne ON hors du renversement du raccord central, qui est la caractérisation : PASS — 
