fréquences extraites des seuls premiers (axe A, 20000 écarts) : (14.1346, 0.4996), (21.0216, 0.5011), (25.0106, 0.4993), (30.4255, 0.5155), (32.9380, 0.4951)
classe ⟺ transition vérifiée sur 19985 écarts ; fractions τ55 τ51 τ15 τ11 = 0.205, 0.296, 0.296, 0.203
verrou |#τ15 − #τ51| ≤ 1 : 3520/3520 fenêtres ; retour ⟺ Σg ≡ 0 (6) ⟺ #τ15 = #τ51 : 3520/3520
projection à T̂₁ de la mesure Λ(p)p^{-1/2}δ_p restreinte à chaque transition (part du total complexe) : t55: 0.197 (phase +0.26), t51: 0.308 (phase -0.08), t15: 0.314 (phase -0.14), t11: 0.193 (phase +0.09)
pics du canal commun Λ(p)p^-1/2 : [(14.149999999999805, 6.957306777935976), (24.67999999999958, 4.450265793772619), (30.529999999999454, 7.113451029476526), (33.059999999999405, 7.397073947130595), (37.629999999999306, 8.051959566465975), (39.27999999999927, 4.078235858559239)]
pics du canal différentiel Λ(p)χ₃(p)p^-1/2 : [(8.029999999999935, 6.0410418124360925), (11.299999999999866, 5.958126546496295), (15.669999999999773, 6.3053365610665235), (20.43999999999967, 5.636189960701014), (24.079999999999593, 5.659164426307797), (30.73999999999945, 6.285104742814957)]
=== B3 : fenêtres arithmétiques à nombre d'écarts fixé, depuis u = log 50 (une fenêtre par m ; Lu dépend de m ET de la position)
  arith m=12 depuis 50                           n=   1 m~    12 Lu~0.703 β̂ méd 0.0303 marge méd 0.4697 IQR 0.0000
  arith m=24 depuis 50                           n=   1 m~    24 Lu~1.183 β̂ méd 0.3697 marge méd 0.1303 IQR 0.0000
  arith m=36 depuis 50                           n=   1 m~    36 Lu~1.506 β̂ méd 0.4941 marge méd 0.0059 IQR 0.0000
  arith m=64 depuis 50                           n=   1 m~    64 Lu~2.043 β̂ méd 0.4949 marge méd 0.0051 IQR 0.0000
  arith m=128 depuis 50                          n=   1 m~   128 Lu~2.748 β̂ méd 0.4987 marge méd 0.0013 IQR 0.0000
  arith m=256 depuis 50                          n=   1 m~   256 Lu~3.495 β̂ méd 0.4998 marge méd 0.0002 IQR 0.0000
=== B3 : fenêtres de m écarts à trois positions (p ≈ 10², 10³, 10⁴) : la longueur en u s'effondre avec la position
  arith m=128 depuis 100                         n=   1 m~   128 Lu~2.173 β̂ méd 0.5030 marge méd 0.0030 IQR 0.0000
  arith m=128 depuis 1000                        n=   1 m~   128 Lu~0.659 β̂ méd -0.0017 marge méd 0.5017 IQR 0.0000
  arith m=128 depuis 10000                       n=   1 m~   128 Lu~0.116 β̂ méd -15.4697 marge méd 15.9697 IQR 0.0000
  arith m=1024 depuis 1000                       n=   1 m~  1024 Lu~2.259 β̂ méd 0.5031 marge méd 0.0031 IQR 0.0000
  arith m=1024 depuis 10000                      n=   1 m~  1024 Lu~0.689 β̂ méd 1.3204 marge méd 0.8204 IQR 0.0000
=== B3 : à longueur en u APPARIÉE, fenêtres grammaticalement complètes (retour d'état aux deux bornes) contre non-retour
  retour d'état, L≈0.222                         n= 143 m~    81 Lu~0.222 β̂ méd 0.5913 marge méd 1.7869 IQR 3.4693
  non-retour, L≈0.222                            n= 143 m~    83 Lu~0.222 β̂ méd 0.4182 marge méd 1.8542 IQR 3.6551
  retour d'état, L≈0.445                         n=  68 m~   156 Lu~0.446 β̂ méd 0.6285 marge méd 1.0827 IQR 2.0550
  non-retour, L≈0.445                            n=  68 m~   154 Lu~0.445 β̂ méd 0.3658 marge méd 0.8755 IQR 1.9374
  retour d'état, L≈0.912                         n=  29 m~   245 Lu~0.912 β̂ méd 0.4968 marge méd 0.0602 IQR 0.1142
  non-retour, L≈0.912                            n=  29 m~   246 Lu~0.912 β̂ méd 0.4969 marge méd 0.0613 IQR 0.1186
  retour d'état, L≈1.778                         n=  11 m~   325 Lu~1.776 β̂ méd 0.5003 marge méd 0.0009 IQR 0.0027
  non-retour, L≈1.778                            n=  11 m~   328 Lu~1.778 β̂ méd 0.5003 marge méd 0.0011 IQR 0.0027
  retour d'état, L≈2.0                           n=   9 m~   344 Lu~1.998 β̂ méd 0.5000 marge méd 0.0046 IQR 0.0081
  non-retour, L≈2.0                              n=   9 m~   341 Lu~1.999 β̂ méd 0.5000 marge méd 0.0036 IQR 0.0062
=== B3 : cycles de pattern (mot de 2 classes répété en fin), L ≈ 0,445 et 1,778
  cycle de pattern (mot 2), L≈0.445              n=  68 m~   156 Lu~0.451 β̂ méd 0.6246 marge méd 0.8412 IQR 1.6703
  cycle de pattern (mot 2), L≈1.778              n=  11 m~   327 Lu~1.787 β̂ méd 0.5000 marge méd 0.0007 IQR 0.0018
=== B3 : fenêtres spectrales (longueur en u fixée par les modes), consécutives
  spectrale un demi-tour (L=0.222)               n=  35 m~    93 Lu~0.224 β̂ méd 0.7348 marge méd 1.9566 IQR 3.8866
  spectrale un tour (L=0.445)                    n=  17 m~   142 Lu~0.446 β̂ méd 1.0380 marge méd 1.6612 IQR 3.1763
  spectrale 4 demi-tours (L=0.889)               n=   8 m~   254 Lu~0.890 β̂ méd 0.5141 marge méd 0.0648 IQR 0.1328
  spectrale 8 demi-tours (L=1.778)               n=   3 m~   222 Lu~1.779 β̂ méd 0.5006 marge méd 0.0010 IQR 0.0024
  spectrale 16 demi-tours (L=3.556)              n=   1 m~   268 Lu~3.559 β̂ méd 0.4996 marge méd 0.0004 IQR 0.0000
  spectrale battement 1–2 (L=0.912)              n=   8 m~   288 Lu~0.918 β̂ méd 0.4961 marge méd 0.0469 IQR 0.0804
  spectrale battement 1–3 (L=0.578)              n=  13 m~   173 Lu~0.578 β̂ méd 0.7122 marge méd 0.9369 IQR 1.8268
  spectrale 2 battements 1–2 (L=1.825)           n=   3 m~   243 Lu~1.825 β̂ méd 0.5002 marge méd 0.0010 IQR 0.0020
  spectrale 4 battements 1–2 (L=3.649)           n=   1 m~   293 Lu~3.650 β̂ méd 0.4997 marge méd 0.0003 IQR 0.0000
=== B3 : fenêtres spectrales GLISSANTES (pas L/4) : mêmes longueurs, plus d'échantillons
  spectrale glissante un demi-tour (L=0.222)     n= 143 m~    81 Lu~0.222 β̂ méd 0.5269 marge méd 1.9294 IQR 3.7677
  spectrale glissante un tour (L=0.445)          n=  68 m~   153 Lu~0.444 β̂ méd 0.6056 marge méd 1.1422 IQR 2.1415
  spectrale glissante 4 demi-tours (L=0.889)     n=  30 m~   246 Lu~0.889 β̂ méd 0.4848 marge méd 0.0720 IQR 0.1378
  spectrale glissante 8 demi-tours (L=1.778)     n=  11 m~   325 Lu~1.776 β̂ méd 0.5003 marge méd 0.0011 IQR 0.0029
  spectrale glissante 16 demi-tours (L=3.556)    n=   2 m~   424 Lu~3.549 β̂ méd 0.4999 marge méd 0.0002 IQR 0.0002
  spectrale glissante battement 1–2 (L=0.912)    n=  29 m~   244 Lu~0.912 β̂ méd 0.4951 marge méd 0.0592 IQR 0.1148
  spectrale glissante battement 1–3 (L=0.578)    n=  50 m~   180 Lu~0.578 β̂ méd 0.4235 marge méd 0.8074 IQR 1.5832
  spectrale glissante 2 battements 1–2 (L=1.825) n=  11 m~   357 Lu~1.821 β̂ méd 0.4999 marge méd 0.0004 IQR 0.0011
  spectrale glissante 4 battements 1–2 (L=3.649) n=   2 m~   469 Lu~3.631 β̂ méd 0.4997 marge méd 0.0003 IQR 0.0001
=== B3 : fenêtres hybrides
  de contact à contact (un demi-tour, bornes = premiers aux contacts) n=  36 m~    82 Lu~0.222 β̂ méd 0.7049 marge méd 1.6009 IQR 3.0079
  de contact à contact, 8 contacts               n=  11 m~   330 Lu~1.770 β̂ méd 0.5004 marge méd 0.0012 IQR 0.0019
  de contact à contact, 8 contacts ET retour d'état n=   4 m~   408 Lu~1.771 β̂ méd 0.4985 marge méd 0.0015 IQR 0.0022
  de contact à contact, 8 contacts, non-retour   n=   7 m~   224 Lu~1.752 β̂ méd 0.5007 marge méd 0.0012 IQR 0.0014
  équilibre ∫g du ≈ 0 (L ≥ 0,445)                n=  50 m~   329 Lu~1.140 β̂ méd 0.4998 marge méd 0.0511 IQR 0.0745
  commun des battements 1–2 et 1–3 (L=1.825)     n=   3 m~   243 Lu~1.825 β̂ méd 0.5002 marge méd 0.0010 IQR 0.0020
  commun des battements, glissante (L=1.825)     n=  11 m~   357 Lu~1.821 β̂ méd 0.4999 marge méd 0.0004 IQR 0.0011
=== B3 : risque de sélection a posteriori — permutation de l'étiquette retour/non-retour à longueur appariée (L ≈ 0,912, glissantes)
  L≈0.445: retour n=67 marge méd 1.1768 ; non-retour n=68 marge méd 1.0024 ; Δ +0.1744, p = 0.395
  L≈0.912: retour n=28 marge méd 0.0572 ; non-retour n=30 marge méd 0.0638 ; Δ -0.0066, p = 0.339
  L≈1.778: retour n=9 marge méd 0.0010 ; non-retour n=13 marge méd 0.0007 ; Δ +0.0003, p = 0.275
=== B4 : D(W) = ΔR(W) contre Σ modes extraits et contre la grammaire
  m=64, 312 fenêtres : var D 2.660e-01, var Σ5 modes 1.738e-01, var complément 9.871e-02 ; R² D~grammaire 0.003, D~5 modes 0.630, complément~grammaire 0.008
  télescopage Σ D(W) − (R(fin) − R(début)) = 3.89e-16 (identité)
=== B5 (contrefactuel, séparé) : canal R − c₁(T̂₁,1/2) + c₁(T̂₁,1/2+δ) et paire miroir
  δ=0.02: β̂_env zêta 0.4996, contrefactuel 0.5197, paire miroir 0.5030 ; décalage de β̂ (fenêtres retour / non-retour) +0.0127 / +0.0226 ; log λ contacts -1.00e-04
  δ=0.05: β̂_env zêta 0.4996, contrefactuel 0.5497, paire miroir 0.5190 ; décalage de β̂ (fenêtres retour / non-retour) +0.0335 / +0.0569 ; log λ contacts -2.50e-04
  δ=0.1: β̂_env zêta 0.4996, contrefactuel 0.5998, paire miroir 0.5665 ; décalage de β̂ (fenêtres retour / non-retour) +0.0735 / +0.1144 ; log λ contacts -5.00e-04
=== B6 : candidats à une grandeur conservée I(W) sur fenêtres d'un tour (L = 2π/T̂₁), consécutives
  signed_D       moyenne +1.155e-01 σ 1.415e+00 | Δ moy -7.568e-02 σΔ 2.755e+00 | pente/u +3.293e-02
  energy         moyenne +7.238e-05 σ 2.648e-05 | Δ moy +2.005e-06 σΔ 5.204e-05 | pente/u +1.292e-06
  cov_tau_phase  moyenne -1.793e-03 σ 2.533e-02 | Δ moy -2.628e-04 σΔ 4.206e-02 | pente/u +1.073e-03
  flux_logP      moyenne -6.842e+00 σ 4.174e-01 | Δ moy +1.972e-02 σΔ 7.780e-01 | pente/u -1.391e-02
  logenv         moyenne -4.786e+00 σ 2.148e-01 | Δ moy +1.355e-02 σΔ 4.079e-01 | pente/u +7.386e-03
  proj_t15       moyenne +3.565e-02 σ 6.013e-02 | Δ moy -1.307e-02 σΔ 2.883e-02 | pente/u -1.886e-02
  proj_t51       moyenne +3.712e-02 σ 5.374e-02 | Δ moy -8.949e-03 σΔ 2.131e-02 | pente/u -1.882e-02
  proj_t11       moyenne +4.228e-02 σ 6.284e-02 | Δ moy -1.161e-02 σΔ 8.733e-02 | pente/u -1.772e-02
  proj_t55       moyenne +9.689e-02 σ 1.596e-01 | Δ moy -3.119e-02 σΔ 1.004e-01 | pente/u -5.209e-02
=== C : table de croisement (fenêtres d'un tour, glissantes au pas L/4)
  n=68 ; corr(marge, interférence) 0.272 ; R² marge~grammaire 0.062 ; R² interférence~grammaire 0.027 ; R² marge~interférence 0.074 ; corr(marge, Lu) -0.246 ; R² interférence~phase de battement 1–2 0.001 ; R² marge~phase de battement 0.001
