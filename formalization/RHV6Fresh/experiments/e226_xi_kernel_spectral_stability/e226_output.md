# E226 — sortie

- M1 : Xi(z) = 2∫Φ(u)cos(zu)du coïncide avec ½s(s−1)π^{−s/2}Γ(s/2)ζ(s), s = 1/2 + iz (z = 0 ; 3 ; 7,5 ; 10) : PASS — écart relatif max 2.6e-31
- M1 : la transformée du noyau s'annule aux hauteurs publiées T_1..T_3 (rapport à Xi(T + 0,5)) : PASS — 7.2e-10, 6.8e-10, 4.0e-10
- P1 : Φ > 0 sur [0 ; 2,5] (grille) : PASS — min 9.76e-197
- P1 : Φ pair (Φ(−u) = Φ(u), u ≤ 1,5, 30 chiffres ; au-delà la série en −u perd la précision par annulation) : PASS — 0.0e+00
- P1 : Φ strictement décroissante sur ]0 ; 2,5] (grille) : PASS — 
- M3 : noyau e^{−u²}(1 + ½cos 6u) > 0, pair ; sa transformée s'annule en z = (2/b)(arccosh C + iπ(2k+1)), NON réels : PASS — zéros 3.462+1.047i, 3.462+3.142i, 3.462+5.236i ; |F|/|√π e^(−z²/4)| 1.3e-18
- M3 : transformée > 0 sur l'axe réel (aucun zéro réel, tous ses zéros sont non réels) : PASS — 
- M4 : noyau K_δ = (Φe^{δu}) ∗ (Φe^{−δu}) > 0 et pair (δ = 1/4) : PASS — 
- M4 : transformée de K_δ = Xi(z − iδ)Xi(z + iδ) (z = 5, quadrature) : PASS — 7.617903e-02 contre 7.617903e-02
- M4 : zéros de la transformée en γ₁ ± iδ, c'est-à-dire s = 1/2 ∓ δ + iγ₁ (hors de la ligne) : PASS — 
