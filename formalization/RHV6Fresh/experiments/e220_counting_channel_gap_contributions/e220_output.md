# E220 — sortie

- Ei vectorisé = mpmath.ei : PASS — 
- fond F : li = Ei(log x) conforme à mpmath : PASS — 
- J0 aux premiers : saut demi + demi : PASS — J0(2) = 0.5
- identité écart par écart Delta R = sum Delta b + Delta C_m (m = 1, 3, 300, 5000) : PASS — écart max 1.8e-15 (le complément est défini par différence : vérification arithmétique, pas une borne)
- Delta J0 = 1 + puissances strictement intérieures (9591 écarts) : PASS — écarts contenant une puissance : 103
- troncature (5000 zéros) : RMS de C_5000 aux premiers 0.357, max 1.939 ; RMS de C_300 1.044, de C_3 3.197, de R_J 4.155
- troncature décroissante en m (RMS sur les 9592 premiers) : PASS — 
- par écart : b1 RMS 1.957e-02 signe commun avec ΔR 0.508 corr 0.018 ; b2 RMS 1.894e-02 signe commun avec ΔR 0.507 corr 0.028 ; b3 RMS 1.870e-02 signe commun avec ΔR 0.510 corr 0.011 ; S3 RMS 3.345e-02 signe commun avec ΔR 0.510 corr 0.032 ; S300 RMS 2.279e-01 signe commun avec ΔR 0.576 corr 0.316 ; S5000 RMS 5.742e-01 signe commun avec ΔR 0.768 corr 0.739
- ΔR par écart n'est porté par aucun des trois premiers zéros seuls (|corr| < 0,5) : PASS — 
- la somme de 5000 zéros reproduit ΔR par écart mieux que trois zéros (corrélation) : PASS — 0.032 → 0.739
- |ΔC_5000|/|ΔR| par écart : médiane 0.736, quantile 90 % 2.581 (le complément n'est pas petit écart par écart à cette troncature)
- pi0 = sum mu(k)/k J0(x^{1/k}) aux premiers (milieu des sauts) : PASS — écart 1.8e-12
- canal pi : RMS de R_pi 4.131, du complément C^pi_300 1.046 ; Δ par écart : RMS ΔR_pi 7.528e-01, RMS ΔC^pi_300 7.141e-01
- canal pi : 300 zéros réduisent le reste (RMS) : PASS — 
