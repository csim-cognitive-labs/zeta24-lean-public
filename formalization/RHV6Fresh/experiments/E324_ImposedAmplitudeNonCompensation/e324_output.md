- E0 formule explicite lue : R(p) − Σ_{5000 zéros} c_j(p), ζ (écart quadratique, queue au-delà de T = 5448 incluse) : PASS — rms 1.528e-03 pour rms(R) = 6.262e+00
- E0' même identité, témoin ζ(s−δ)ζ(s+δ), δ = 0,1 (zéros 1/2 ± δ + iT_j) : PASS — rms 6.169e-03 pour rms(R_W) = 2.551e+01
- M1 résidu relatif PAR ÉCART (rms(I_k − Δc_k)/rms(Δc_k)) : MESURE — k=1 : 1.15e-01 ; max sur k=1..20 : 6.30e-01 ; médiane 4.18e-01 (la queue au-delà de T = 5448 est amplifiée par la fréquence dans un incrément)
- M1 résidu relatif au NIVEAU (cumul des écarts : c_k imposé − c_k exact) : MESURE — k=1 : 2.91e-04 ; max : 8.83e-03 ; médiane 3.95e-03
- M1 la série imposée I_k reconstruit le niveau de la contribution exacte du vrai zéro k, résidu < 5 % pour tout k (queue de 5000 zéros) : PASS — max 8.826e-03
- M1' corrélation par écart I_k / Δc_k (seuil non fixé a priori ; la queue haute fréquence est amplifiée dans un incrément) : MESURE — min 0.8462 ; médiane 0.9225
- biais de méthode (entrée = Δc_k exact du vrai zéro, β_glob lu ; non soustrait) : MESURE — k=1 : 0.50000, k=2 : 0.50000, k=5 : 0.50000, k=10 : 0.50000, k=20 : 0.50000
- M2 résolution : incertitude de β̂_k (max jackknife / OLS) < 0,01 pour tout k : PASS — max 0.00071, médiane 0.00035
- M2 aucun β̂_k ne s'écarte de 1/2 de plus de 5 incertitudes (lecture, pas calibration) : PASS — max |β̂−1/2| = 0.00031 ; écart normalisé max 0.67
- M3 besoin constant : pente de ln(rapport des amplitudes consécutives)/(π/T) compatible avec 0 à 4 sem pour tout k : PASS — max |pente| = 0.00327 ; z max = 0.14
- T1 témoin : la procédure lit un exposant > 1/2 (pente de fenêtre moyenne > 0,03 sur k=1..20) : PASS — moyenne 0.0795 (δ = 0.1)
- T2 témoin : la pente lue au rang 1 égale la pente de la paire exacte (δ⟨tanh δu⟩) à 3 sem : PASS — lue 0.0768±0.0007 ; paire exacte lue par la même procédure 0.0768 ; asymptote δ = 0.1
- T3 le même pipeline sépare ζ et témoin : min_k pente témoin − max_k pente ζ > 0 : PASS — min témoin 0.0768 ; max ζ 0.0003

PASS 9 / FAIL 0 ; 89.3s
